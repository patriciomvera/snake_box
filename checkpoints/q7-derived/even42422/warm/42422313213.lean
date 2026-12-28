import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s529996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224768189) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 878304193596047406) (lf 15369412773) (lf 15369412773)) (node (lf 106115557105825) (lf 7600923344060025405484) (lf 106115557105825) (lf 106115557105825)) (lf 6510338079)) (node (node (lf 1946296331) (lf 141304224751841) (lf 1946296331) (lf 1946296331)) (node (lf 105015105904783) (lf 9297861653864642740240) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311039013061) (lf 7896134304032744914996) (lf 119311039013061) (lf 119311039013061)) (lf 1876069)) (node (node (lf 1204243) (lf 3195197) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 7600977371862391160848) (lf 16711622839) (lf 16711622839)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (lf 2089191)) (node (node (lf 18144022421519) (lf 3285391) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697948) (lf 9298077833243826683932) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076798001593970114710) (lf 1622086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113039213253971786519593014))) (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 1335431) (lf 1335431)) (node (lf 1908901) (lf 963872585778118714) (lf 1908901) (lf 1908901)) (node (lf 46734412161093) (lf 9298086849239174463532) (lf 46734412161093) (lf 46734412161093)) (lf 53332690018385)) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 6641602564839673528336) (lf 11879686289) (lf 11879686289)) (node (lf 15772262603) (lf 8265060179407863906358) (lf 15772262603) (lf 15772262603)) (lf 16577798375)) (node (node (lf 30238247673875) (lf 3195205) (lf 30238247673875) (lf 30238247673875)) (node (lf 138001528610987) (lf 8265105194513416765456) (lf 138001528610987) (lf 138001528610987)) (node (lf 114912858284177) (lf 9150548940839411433544) (lf 114912858284177) (lf 114912858284177)) (lf 2105553)) (node (node (lf 105014032031887) (lf 3424633) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 9371729702649489375262) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865689) (lf 135805189939383))) (node (node (node (lf 1105927) (lf 17114816759) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 963883580894396494) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687899719) (lf 7527109347266800336942) (lf 56630687899719) (lf 56630687899719)) (lf 141302345441489)) (node (node (lf 113810124972175) (lf 3326223) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685090997) (lf 7600842263873569800208) (lf 12685090997) (lf 12685090997)) (node (lf 130306960629957) (lf 9298276005921082507318) (lf 130306960629957) (lf 130306960629957)) (lf 1941739)) (node (node (lf 100615985488007) (lf 3260753) (lf 100615985488007) (lf 100615985488007)) (node (lf 68723839311925) (lf 819754091852234776) (lf 68723839311925) (lf 68723839311925)) (node (lf 16309182611) (lf 9372062994310682837068) (lf 16309182611) (lf 16309182611)) (lf 68727329415253)) (node (node (lf 35736342749201) (lf 878288798419763216) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200686117039) (lf 9150449838557864919070) (lf 140200686117039) (lf 140200686117039)) (lf 761931) (lf 136905775554745))) (node (node (node (lf 9731907719) (lf 70926620958785) (lf 9731907719) (lf 9731907719)) (node (lf 130304812916909) (lf 1144050655733727352) (lf 130304812916909) (lf 130304812916909)) (node (lf 7896134315035445444742) (lf 8265105211006091182126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 942187)) (node (node (lf 5435957263) (lf 3277089) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 9371765723749927010320) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448463) (lf 9371909862027747311674) (lf 14027448463) (lf 14027448463)) (lf 13429788191944442740780)) (node (node (lf 10537361547) (lf 3473761) (lf 10537361547) (lf 10537361547)) (node (lf 103916399665309) (lf 1117005965339246616) (lf 103916399665309) (lf 103916399665309)) (node (lf 122610110881943) (lf 9150593984532266614870) (lf 122610110881943) (lf 122610110881943)) (lf 139104933028021)) (node (node (lf 106113677893777) (lf 123156241842200) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260897) (lf 9372062969021915398174) (lf 35738356260897) (lf 35738356260897)) (lf 1663131) (lf 17114833147)))) (node (node (node (node (lf 90119) (lf 141304224719085) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 927837191689322542) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 9150449846254446313516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15101321431)) (node (node (lf 3020136465) (lf 17249018081) (lf 3020136465) (lf 3020136465)) (node (lf 11745419407) (lf 6862900443329807499280) (lf 11745419407) (lf 11745419407)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (lf 16443580645)) (node (node (lf 1728659) (lf 3326269) (lf 1728659) (lf 1728659)) (node (lf 1116998273120780468) (lf 9150503874056812068880) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12396644407632502292552) (lf 7896125307828606435400) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2089135)) (node (node (lf 86441664234464075638292494) (lf 3228021) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 1998964) (lf 66526426882133) (lf 66526426882133)) (lf 113039213249465437307715638))) (node (node (node (lf 1597579) (lf 14093889002893577470014) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 963875884313002048) (lf 1515657) (lf 1515657)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 70925010280481)) (node (node (lf 81604190059559036492267526) (lf 3350935) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450129) (lf 7379472327789397770256) (lf 1450129) (lf 1450129)) (node (lf 8634004080183119200394) (lf 9150512902146787754038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781959)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150619963546) (lf 9150593946049359642640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14027432137) (lf 9371954905720602493000) (lf 14027432137) (lf 14027432137)) (lf 1153051262549885104)) (node (node (lf 7010483411371519295630) (lf 3416479) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216607263) (lf 7600878300367170224158) (lf 69823216607263) (lf 69823216607263)) (lf 103972048137830297584173128) (lf 9150697582724241866934))) (node (node (node (lf 9597689991) (lf 17114783935) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 1117005970372755534) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98530627489893313900199942) (lf 9297996778346138517550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9445746397716005191888)) (node (node (lf 113811198697611) (lf 3162391) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443220149) (lf 9297942718657935556624) (lf 16443220149) (lf 16443220149)) (node (lf 1062970472298815690) (lf 864793388674187322) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2056427)) (node (node (lf 819742003734659206) (lf 3391829) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723570810925) (lf 100061195714584) (lf 68723570810925) (lf 68723570810925)) (node (lf 12544308438262711230546) (lf 9150548944137946316878) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 66528305913909)) (node (node (lf 53328528777241) (lf 783715955024183312) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866551) (lf 8265060166213724373022) (lf 140200551866551) (lf 140200551866551)) (lf 1810643) (lf 136905775325369))) (node (node (node (lf 13490069641) (lf 14167680482238421270592) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907620) (lf 927820693310210064) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646665) (lf 9298276001523035996206) (lf 1646665) (lf 1646665)) (lf 1892581)) (node (node (lf 88520417992841) (lf 3195179) (lf 88520417992841) (lf 88520417992841)) (node (lf 855785096552431766) (lf 7600896307069098344464) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14966972615) (lf 7527172407557188288576) (lf 14966972615) (lf 14966972615)) (lf 130307900154029)) (node (node (lf 12550627475) (lf 3162467) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138605) (lf 1144031961552699416) (lf 106115557138605) (lf 106115557138605)) (node (lf 135804116164807) (lf 9372062999808240975958) (lf 135804116164807) (lf 135804116164807)) (lf 1135043461982863540)) (node (node (lf 1008894837821505680) (lf 900827138461597726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96718788228421268288241712) (lf 8264925065921484406828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8389369941) (lf 17114816755)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304224522429) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368229) (lf 837769597188259894) (lf 1368229) (lf 1368229)) (node (lf 9445602263833815416992) (lf 9150485875051465343020) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 14967038159)) (node (node (lf 9887652997286160580612) (lf 9482770506747171569856) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 3288719377) (lf 7600770206279531741200) (lf 3288719377) (lf 3288719377)) (node (lf 7969930299079227113608) (lf 9371783759039157452854) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676901)) (node (node (lf 98966516678788) (lf 3277119) (lf 98966516678788) (lf 98966516678788)) (node (lf 4094124075) (lf 7896134284241535614992) (lf 4094124075) (lf 4094124075)) (node (lf 12396644407632502259728) (lf 927851480038883400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114456239)) (node (node (lf 88521357582479) (lf 3162487) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956091) (lf 7527046288075924013086) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348761) (lf 140204444672215))) (node (node (node (lf 1089541) (lf 141304358985975) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 1026932878649893058) (lf 9371954890327439704108) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 123710025179345)) (node (node (lf 81605370723245044590043142) (lf 3260685) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959873555) (lf 7895981161854204739600) (lf 3959873555) (lf 3959873555)) (node (lf 5436448837) (lf 1135007169977679926) (lf 5436448837) (lf 5436448837)) (lf 1908965)) (node (node (lf 84022336846697872777953286) (lf 3260743) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738222026805) (lf 9372062961325334003728) (lf 35738222026805) (lf 35738222026805)) (node (lf 14027432081) (lf 963882476215369804) (lf 14027432081) (lf 14027432081)) (lf 974963)) (node (node (lf 8191210140627843072142) (lf 3441023) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251522628260181950494) (lf 7527109338470707314718) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930391) (lf 70926621139061))) (node (node (node (lf 11208351879) (lf 70927023841401) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 1008923975214694486) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211393167559) (lf 7527172397661583638574) (lf 118211393167559) (lf 118211393167559)) (lf 9445746397715736690848)) (node (node (lf 6420178585566483398790) (lf 3293463) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825655831) (lf 8264952072126085890064) (lf 3825655831) (lf 3825655831)) (node (lf 44535523106831) (lf 7896125300132025040954) (lf 44535523106831) (lf 44535523106831)) (lf 15772246187)) (node (node (lf 7896026205551422750854) (lf 3178841) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919622172) (lf 1144014369366392856) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 65426915254295) (lf 9298167932724164952142) (lf 65426915254295) (lf 65426915254295)) (lf 112434676557187077582389300)) (node (node (lf 87046200935750735069642768) (lf 79170474893328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551768223) (lf 7896134291938117009438) (lf 140200551768223) (lf 140200551768223)) (lf 1827027) (lf 9445854497302812360920))) (node (node (node (lf 352267) (lf 141304359002305) (lf 352267) (lf 352267)) (node (lf 34637770743823) (lf 1116971880478343184) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933703852101) (lf 7896026217641687826484) (lf 48933703852101) (lf 48933703852101)) (lf 1925351)) (node (node (lf 114910844559503) (lf 3326251) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 7896071233846752313360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191291231262545068174) (lf 7896134310629814681664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980484301)) (node (node (lf 4093911069) (lf 3309923) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472877) (lf 7084324429206577840156) (lf 139101174472877) (lf 139101174472877)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 1008911880453062800) (lf 837764099630121004) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421881) (lf 7896026213243641315372) (lf 106115691421881) (lf 106115691421881)) (lf 15101304989) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 9445872513900345131228) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 963870381587324982) (lf 1908903) (lf 1908903)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (lf 14966972575)) (node (node (lf 9887797121271134765060) (lf 3219847) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 12953460911) (lf 9150296708473952649232) (lf 12953460911) (lf 12953460911)) (node (lf 8560262142083443753096) (lf 9150449851752004452406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9003074085041038983332)) (node (node (lf 98966516678788) (lf 3506497) (lf 98966516678788) (lf 98966516678788)) (node (lf 138001528627387) (lf 9371873810140984098832) (lf 138001528627387) (lf 138001528627387)) (node (lf 14027448525) (lf 9298086864632337252424) (lf 14027448525) (lf 14027448525)) (lf 1941713)) (node (node (lf 122606352326799) (lf 3277175) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823350956079) (lf 7527055295275178770462) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769429) (lf 140204310421719))) (node (node (node (lf 13221568645) (lf 141304358953151) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 1008916280780783688) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1026932878448541828) (lf 7896026214343152943150) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 123709890961617)) (node (node (lf 87420906365063) (lf 3211535) (lf 87420906365063) (lf 87420906365063)) (node (lf 1378164162030895122) (lf 9371720687753653223440) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 130306155323595) (lf 9371909859828724056118) (lf 130306155323595) (lf 130306155323595)) (lf 1908937)) (node (node (lf 84023517546408279848181766) (lf 3539279) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 68723570860085) (lf 1134993975837704216) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101206673) (lf 9371909871923351961676) (lf 15101206673) (lf 15101206673)) (lf 16846348531)) (node (node (lf 53328528793629) (lf 3211649) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691372719) (lf 7600923336363444011038) (lf 106115691372719) (lf 106115691372719)) (lf 136354476007638) (lf 113643749955257345633878072))) (node (node (node (lf 13356032135) (lf 70927023808577) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 1117015860944044099) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 9371864819434403758126) (lf 118210990497927) (lf 118210990497927)) (lf 942181)) (node (node (lf 7600842271574581174406) (lf 3522841) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65425170161687) (lf 7600878292670588829712) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912858300559) (lf 7896134307331279798330) (lf 114912858300559) (lf 114912858300559)) (lf 13429788191944845590572)) (node (node (lf 10330573028832560988168) (lf 3342681) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187757) (lf 1117002666804314136) (lf 106115557187757) (lf 106115557187757)) (node (lf 135804250415315) (lf 1135024762163740756) (lf 135804250415315) (lf 135804250415315)) (lf 139104933028083)) (node (node (lf 106113677910173) (lf 1008913528579162128) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 8265105202209998159902) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1728715) (lf 9445854497302006923448))) (node (node (node (lf 13624270987) (lf 17249067233) (lf 13624270987) (lf 13624270987)) (node (lf 12819243183) (lf 6862891436130552741904) (lf 12819243183) (lf 12819243183)) (node (lf 110514274869385) (lf 7379535397975390371892) (lf 110514274869385) (lf 110514274869385)) (lf 1925283)) (node (node (lf 936845489248256136) (lf 3277107) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362543129) (lf 7527172381168909221904) (lf 4362543129) (lf 4362543129)) (node (lf 44535523155985) (lf 8265105220901695832128) (lf 44535523155985) (lf 44535523155985)) (lf 9298226494919463764140)) (node (node (lf 14832378013) (lf 3244397) (lf 14832378013) (lf 14832378013)) (node (lf 139100905971869) (lf 7084387479601361141788) (lf 139100905971869) (lf 139100905971869)) (node (lf 8191327264458147414166) (lf 1392682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440148023)) (node (node (lf 12148121765) (lf 900814494413422636) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389089) (lf 8264979109117012951084) (lf 106115691389089) (lf 106115691389089)) (lf 1135030266232406172) (lf 70926889492541))))) (node (node (node (node (node (lf 90117) (lf 139105067245805) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 864785692092792876) (lf 141300197728417) (lf 141300197728417)) (lf 8523604047)) (node (node (lf 1946296325) (lf 141304224751809) (lf 1946296325) (lf 1946296325)) (node (lf 12819226795) (lf 6346391609265000529936) (lf 12819226795) (lf 12819226795)) (node (lf 128107132035269) (lf 963869282075836468) (lf 128107132035269) (lf 128107132035269)) (lf 7852630117)) (node (node (lf 188435) (lf 3244349) (lf 188435) (lf 188435)) (node (lf 12953526453) (lf 918813494458548240) (lf 12953526453) (lf 12953526453)) (node (lf 44535388905489) (lf 9371954901322555981888) (lf 44535388905489) (lf 44535388905489)) (lf 1892559)) (node (node (lf 34636831121431) (lf 3482023) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401632412) (lf 9150512887853136592924) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1777753) (lf 1704016) (lf 1777753) (lf 1777753)) (lf 113039213253971786519461942))) (node (node (node (lf 1597575) (lf 9445872510601273245884) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 1008908582051905594) (lf 1515697) (lf 1515697)) (node (lf 97926681115943860034904130) (lf 963864884029325356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 70925010329681)) (node (node (lf 43432789811215) (lf 3293443) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450157) (lf 6715389541134645952528) (lf 1450157) (lf 1450157)) (node (lf 13758980235) (lf 9150503894947532996662) (lf 13758980235) (lf 13758980235)) (lf 2023655)) (node (node (lf 47830433718291) (lf 3227973) (lf 47830433718291) (lf 47830433718291)) (node (lf 855787295844155546) (lf 9150548910053085855760) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101206735) (lf 9371909869724328706120) (lf 15101206735) (lf 15101206735)) (lf 2105521)) (node (node (lf 105014031999119) (lf 3449251) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 7527082316872943042590) (lf 69823216705567) (lf 69823216705567)) (lf 53332287234073) (lf 9372063017957968363734))) (node (node (node (lf 1543626759) (lf 140204578889919) (lf 1543626759) (lf 1543626759)) (node (lf 102816082649227) (lf 963883583041880142) (lf 102816082649227) (lf 102816082649227)) (node (lf 56629748359175) (lf 7600896323561772761134) (lf 56629748359175) (lf 56629748359175)) (lf 123709622460577)) (node (node (lf 113811198713999) (lf 3375377) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859493557) (lf 7895990169053459496976) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846266603)) (node (node (lf 118208171532423) (lf 3293521) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723839311917) (lf 918833285130780696) (lf 68723839311917) (lf 68723839311917)) (node (lf 1089988771729391762) (lf 963883575726997582) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727597867093)) (node (node (lf 53330676293663) (lf 774708755769425936) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117023) (lf 9298023791147809767454) (lf 140200686117023) (lf 140200686117023)) (lf 1007709) (lf 141303956299993))) (node (node (node (lf 13490004103) (lf 14167680482238421467232) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884133) (lf 711647907975200784) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486430125394151096454) (lf 9150593962542034059310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 876611)) (node (node (lf 44532435656719) (lf 3293473) (lf 44532435656719) (lf 44532435656719)) (node (lf 135802505322663) (lf 7084387473004291375120) (lf 135802505322663) (lf 135802505322663)) (node (lf 13893198023) (lf 9150593969139103825978) (lf 13893198023) (lf 13893198023)) (lf 16980484331)) (node (node (lf 12550643867) (lf 3490145) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 117653516222488) (lf 103916399599773) (lf 103916399599773)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (lf 139104664461493)) (node (node (lf 123705863938193) (lf 900827138327379996) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862583869) (lf 7084333445201925619756) (lf 70922862583869) (lf 70922862583869)) (lf 2056347) (lf 16980599027)))) (node (node (node (node (lf 155655) (lf 141304224719069) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 927848737299611694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545760) (lf 9298023798844391161900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15101321423)) (node (node (lf 5167620113) (lf 17249018049) (lf 5167620113) (lf 5167620113)) (node (lf 12819226767) (lf 7084261372214724771856) (lf 12819226767) (lf 12819226767)) (node (lf 128107668971721) (lf 9298276004821570879540) (lf 128107668971721) (lf 128107668971721)) (lf 15638241477)) (node (node (lf 10403111059) (lf 3162431) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9298077826646756917264) (lf 1531963) (lf 1531963)) (node (lf 101553310987325458780586000) (lf 8265060189303468556360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1695919)) (node (node (lf 88521357615255) (lf 3277173) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244535) (lf 9150593952646429409308) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106603545) (lf 2015350) (lf 48934106603545) (lf 48934106603545)) (lf 140204444672243))) (node (node (node (lf 1335443) (lf 14093889002893577273406) (lf 1335443) (lf 1335443)) (node (lf 1908921) (lf 963877535526600768) (lf 1908921) (lf 1908921)) (node (lf 97926681115943859833552900) (lf 9371909854331165917228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 70925010214945)) (node (node (lf 81605370651179753903570950) (lf 3178765) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959873589) (lf 7527046280379342618640) (lf 3959873589) (lf 3959873589)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (lf 15503777959)) (node (node (lf 30238247673863) (lf 3162439) (lf 30238247673863) (lf 30238247673863)) (node (lf 1126003273486385306) (lf 9298167898639304491024) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 114912724066449) (lf 9298276015816687157320) (lf 114912724066449) (lf 114912724066449)) (lf 1990771)) (node (node (lf 8191075032088930599054) (lf 3441021) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96111964126363120197550110) (lf 9150404802561591132190) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 103972048137830297584074776) (lf 9372063017957162926262))) (node (node (node (lf 10134560903) (lf 17114587327) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 1144027568137027662) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 98531217785703672605851654) (lf 9371783754641110941742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8302034753247350751392)) (node (node (lf 96217938911367) (lf 3211543) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 7084360451406527102992) (lf 16443154597) (lf 16443154597)) (node (lf 1062970472097464516) (lf 9150449853951027707962) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1925323)) (node (node (lf 963857191810515078) (lf 3424597) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570810909) (lf 963870381587218456) (lf 68723570810909) (lf 68723570810909)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (lf 68727329300565)) (node (node (lf 53328528744465) (lf 918813493921603600) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866527) (lf 9150503881753393463326) (lf 140200551866527) (lf 140200551866527)) (lf 1810635) (lf 141303956283609))) (node (node (node (lf 900799099506311300) (lf 14167680482238152835136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 79170474541072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120453701) (lf 9372080992216517935150) (lf 44535120453701) (lf 44535120453701)) (lf 1925349)) (node (node (lf 114908697059465) (lf 3244331) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 7896044212248988041232) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609439662223) (lf 7896107289032050409536) (lf 122609439662223) (lf 122609439662223)) (lf 16980484325)) (node (node (lf 12550627467) (lf 3195235) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138589) (lf 1117015860944044056) (lf 106115557138589) (lf 106115557138589)) (node (lf 118211661586583) (lf 9372081014206750490710) (lf 118211661586583) (lf 118211661586583)) (lf 1117027414004498612)) (node (node (lf 1008911880453079196) (lf 918841536971112478) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 7084360466799689891884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 6241820701) (lf 17114816699)))) (node (node (node (node (lf 1106053) (lf 139104664527069) (lf 1106053) (lf 1106053)) (node (lf 1450151) (lf 918834390481076278) (lf 1450151) (lf 1450151)) (node (lf 565315) (lf 7600977387255553949740) (lf 565315) (lf 565315)) (lf 17114587351)) (node (node (lf 9887797112474236436484) (lf 3162371) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 4362477613) (lf 711647911599128592) (lf 4362477613) (lf 4362477613)) (node (lf 8560226109437932765320) (lf 7600923349557583544374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547845)) (node (node (lf 10470178948) (lf 3326271) (lf 10470178948) (lf 10470178948)) (node (lf 4228341803) (lf 8265069165716397735952) (lf 4228341803) (lf 4228341803)) (node (lf 12396644407632368042000) (lf 7896134315027861192776) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1144042963649282222)) (node (node (lf 105014166282391) (lf 3211639) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211759) (lf 9297933719155262193694) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882121) (lf 140204444672183))) (node (node (node (lf 73733) (lf 17249067259) (lf 73733) (lf 73733)) (node (lf 32438747504683) (lf 927851485340483656) (lf 32438747504683) (lf 32438747504683)) (node (lf 918844288368394372) (lf 9298276000423524368428) (lf 918844288368394372) (lf 918844288368394372)) (lf 141302345490649)) (node (node (lf 81605370723245044522893318) (lf 3293453) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378133375436881938) (lf 8264916043329066860560) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 7315529805) (lf 8265105215404137693238) (lf 7315529805) (lf 7315529805)) (lf 16712016101)) (node (node (lf 84023517438318590189256710) (lf 3293511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723839311931) (lf 1008892084880637976) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101206729) (lf 8265105227498765598796) (lf 15101206729) (lf 15101206729)) (lf 16577896691)) (node (node (lf 8191210140077751713934) (lf 3506559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405495) (lf 8264979101420431556638) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043081) (lf 66528440393817))) (node (node (node (lf 13355835527) (lf 70927023841377) (lf 13355835527) (lf 13355835527)) (node (lf 7315234859) (lf 1008923970718318659) (lf 7315234859) (lf 7315234859)) (node (lf 127007486189767) (lf 8265042160611307880494) (lf 127007486189767) (lf 127007486189767)) (lf 9445746396616225063072)) (node (node (lf 7600770206283894702214) (lf 3326231) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228309015) (lf 9297969740255699828752) (lf 4228309015) (lf 4228309015)) (node (lf 12322848423588720623630) (lf 8265060181606887161914) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 1941613)) (node (node (lf 48930482233367) (lf 3211609) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714816837451367415836) (lf 963875879145439256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 65426780905495) (lf 9298276019115222040654) (lf 65426780905495) (lf 65426780905495)) (lf 112434676557187077582258228)) (node (node (lf 87046201075363972919820304) (lf 963859940119330832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084410014100092207262) (lf 8265069173412979130398) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1827019) (lf 9445854497302812360888))) (node (node (node (lf 2885804043) (lf 17249067257) (lf 2885804043) (lf 2885804043)) (node (lf 105015240155307) (lf 1134986279256260624) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912455614661) (lf 8264961099116549947444) (lf 114912455614661) (lf 114912455614661)) (lf 1990887)) (node (node (lf 114909770817673) (lf 3162419) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220062870) (lf 8265006115321614434320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1712209) (lf 9150512907644345892928) (lf 1712209) (lf 1712209)) (lf 16980484269)) (node (node (lf 10805813403) (lf 3342691) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472861) (lf 7379472334386467536924) (lf 139101174472861) (lf 139101174472861)) (node (lf 135804653068439) (lf 1163278) (lf 135804653068439) (lf 135804653068439)) (lf 69827109511255)) (node (node (lf 1351843) (lf 864785697394393132) (lf 1351843) (lf 1351843)) (node (lf 106115691421873) (lf 8264961094718503436332) (lf 106115691421873) (lf 106115691421873)) (lf 16980353229) (lf 68727732084845)))) (node (node (node (node (lf 1597573) (lf 9445872513900345131196) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 1008906383028650038) (lf 1450149) (lf 1450149)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (lf 17114587295)) (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702673) (lf 9297870661063897497616) (lf 11879702673) (lf 11879702673)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (lf 1892455)) (node (node (lf 12080873604) (lf 3522881) (lf 12080873604) (lf 12080873604)) (node (lf 103916399583387) (lf 963849490866536464) (lf 103916399583387) (lf 103916399583387)) (node (lf 114912858316945) (lf 9371873840927309676616) (lf 114912858316945) (lf 114912858316945)) (lf 1941681)) (node (node (lf 122608365609119) (lf 3309943) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956063) (lf 7600842271570151194654) (lf 69823350956063) (lf 69823350956063)) (lf 53332287332377) (lf 140204310421687))) (node (node (node (lf 1351813) (lf 17249067231) (lf 1351813) (lf 1351813)) (node (lf 10994736881380184383498) (lf 963882481382768716) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (lf 141302345474265)) (node (node (lf 96216999387271) (lf 3244303) (lf 96216999387271) (lf 96216999387271)) (node (lf 1378164162030911506) (lf 6862972500923845558288) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (lf 16712016073)) (node (node (lf 84023517546408279781031942) (lf 3178833) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 68723570860077) (lf 864785690750451736) (lf 68723570860077) (lf 68723570860077)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (lf 16577880275)) (node (node (lf 18144022437905) (lf 734172510832263184) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372703) (lf 864777995511398430) (lf 106115691372703) (lf 106115691372703)) (lf 136354006221000) (lf 141303956300021))) (node (node (node (lf 7305658333200028598407) (lf 70927023611969) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 1135030262339436640) (lf 103915460059301) (lf 103915460059301)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (lf 827459)) (node (node (lf 7600842271574514024582) (lf 3522847) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015777091735) (lf 7896026197850478526480) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448519) (lf 1116994970223018042) (lf 14027448519) (lf 14027448519)) (lf 13429720636300764741676)) (node (node (lf 10330573028833030774792) (lf 3318163) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 106115557187741) (lf 963882476215304216) (lf 106115557187741) (lf 106115557187741)) (node (lf 119311441748119) (lf 1144031961552699476) (lf 119311441748119) (lf 119311441748119)) (lf 136905641320629)) (node (node (lf 123705863954589) (lf 94568939094040) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588483047582) (lf 9371909846634584522782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2056403) (lf 9445854496202495295672))) (node (node (node (lf 11476885643) (lf 17249067201) (lf 11476885643) (lf 11476885643)) (node (lf 11879702671) (lf 7526974222785304559632) (lf 11879702671) (lf 11879702671)) (node (lf 119311039013063) (lf 7600959377255090946100) (lf 119311039013063) (lf 119311039013063)) (lf 1990851)) (node (node (lf 936845490254913678) (lf 3309875) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639513) (lf 7600959357463881646096) (lf 8120639513) (lf 8120639513)) (node (lf 53331750412361) (lf 9150548936441364922432) (lf 53331750412361) (lf 53331750412361)) (lf 2089195)) (node (node (lf 14832607389) (lf 3260781) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 7896044218846057807900) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076798002144061571222) (lf 1540156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975162455)) (node (node (lf 11611185285) (lf 94568939421740) (lf 11611185285) (lf 11611185285)) (node (lf 106115691323553) (lf 9297996777246626889772) (lf 106115691323553) (lf 106115691323553)) (lf 6510338135) (lf 68727329366077))))) (node (node (node (node (node (lf 155653) (lf 139105067245757) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 900827139535339566) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695649) (lf 7896071249239915102252) (lf 141300197695649) (lf 141300197695649)) (lf 6375989279)) (node (node (lf 3020038149) (lf 17249050849) (lf 3020038149) (lf 3020038149)) (node (lf 11745452175) (lf 6641539514444890226704) (lf 11745452175) (lf 11745452175)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (lf 7315693637)) (node (node (lf 1237139) (lf 3277117) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 7896125277042280857616) (lf 16711622837) (lf 16711622837)) (node (lf 53331750395921) (lf 7600977402648716738632) (lf 53331750395921) (lf 53331750395921)) (lf 1892527)) (node (node (lf 34636831121423) (lf 3178869) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298010295745849426076) (lf 8265105201110486532124) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332287348821) (lf 1769560) (lf 53332287348821) (lf 53332287348821)) (lf 113038991888536552793096246))) (node (node (node (lf 1204363) (lf 2089087) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 900825489529700416) (lf 1450121) (lf 1450121)) (node (lf 97926090784102505085681668) (lf 8265105209906579554348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 70925010280529)) (node (node (lf 43433863553039) (lf 3318163) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953460881) (lf 6862963493724590800912) (lf 12953460881) (lf 12953460881)) (node (lf 15772278987) (lf 9371864823832450269238) (lf 15772278987) (lf 15772278987)) (lf 1892551)) (node (node (lf 17044108140551) (lf 3260741) (lf 17044108140551) (lf 17044108140551)) (node (lf 1126004373065261226) (lf 9298122862643030704144) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14027448465) (lf 9150593976835685220424) (lf 14027448465) (lf 14027448465)) (lf 1712305)) (node (node (lf 122606218043535) (lf 3187075) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216672815) (lf 9297969747952281223198) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769369) (lf 9372063017957968363702))) (node (node (node (lf 4764852231) (lf 17114816703) (lf 4764852231) (lf 4764852231)) (node (lf 8633913991695816810658) (lf 1008919577168183374) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 56630687948871) (lf 8264979110216524578862) (lf 56630687948871) (lf 56630687948871)) (lf 141302345441441)) (node (node (lf 96217938911371) (lf 3457297) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443187381) (lf 8264925050528321617936) (lf 16443187381) (lf 16443187381)) (node (lf 990906280989769924) (lf 9372080996614564446262) (lf 990906280989769924) (lf 990906280989769924)) (lf 15906726091)) (node (node (lf 118209782210711) (lf 3342673) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723839311901) (lf 963869282075574296) (lf 68723839311901) (lf 68723839311901)) (node (lf 64327403610181) (lf 1117005965339295822) (lf 64327403610181) (lf 64327403610181)) (lf 68727597867061)) (node (node (lf 18143888220177) (lf 774698305241579536) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911309487) (lf 9371810767442782191646) (lf 105015911309487) (lf 105015911309487)) (lf 1007711) (lf 141303956299961))) (node (node (node (lf 9731907717) (lf 14167680482238421467200) (lf 9731907717) (lf 9731907717)) (node (lf 846773498580123812) (lf 774698303697911824) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 942147)) (node (node (lf 5436088337) (lf 3326241) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 7379535378184181071888) (lf 135802505322647) (lf 135802505322647)) (node (lf 113813078204559) (lf 9371954898024021098554) (lf 113813078204559) (lf 113813078204559)) (lf 15906726093)) (node (node (lf 10671579275) (lf 3514795) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021037) (lf 1008923970718318616) (lf 139100906021037) (lf 139100906021037)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (lf 1135043461982863588)) (node (node (lf 123708011454621) (lf 1008895937198424092) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583841) (lf 7527055302971760164908) (lf 70922862583841) (lf 70922862583841)) (lf 9224371956932425629850) (lf 16980599019)))) (node (node (node (node (lf 155659) (lf 141304224719037) (lf 155659) (lf 155659)) (node (lf 466993) (lf 1008901984982138926) (lf 466993) (lf 466993)) (node (lf 9445602264933595480224) (lf 9371810775139363586092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17114603743)) (node (node (lf 5167751185) (lf 141303956119745) (lf 5167751185) (lf 5167751185)) (node (lf 7010555477762724118670) (lf 7379409277394614468624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013001) (lf 8264979114614571089974) (lf 119311039013001) (lf 119311039013001)) (lf 16443613413)) (node (node (lf 14161207443) (lf 3211583) (lf 14161207443) (lf 14161207443)) (node (lf 4228358203) (lf 9371864802941729341456) (lf 4228358203) (lf 4228358203)) (node (lf 12396576851988690042896) (lf 9150503904843137646664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114685647)) (node (node (lf 88521357615247) (lf 3309941) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244527) (lf 9372062967922403770396) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287348809) (lf 2097280) (lf 53332287348809) (lf 53332287348809)) (lf 136905775538391))) (node (node (node (lf 1597587) (lf 14093889002893308837950) (lf 1597587) (lf 1597587)) (node (lf 1908873) (lf 1008911880586788928) (lf 1908873) (lf 1908873)) (node (lf 125907840344261) (lf 9150593961442522431532) (lf 125907840344261) (lf 125907840344261)) (lf 106389051217826615441096736)) (node (node (lf 81605370723237347941498886) (lf 3195149) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421715) (lf 7600833256674315042832) (lf 3691421715) (lf 3691421715)) (node (lf 5436448843) (lf 963870381587464246) (lf 5436448843) (lf 5436448843)) (lf 8121032777)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998013082) (lf 9371954874934276915216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101206733) (lf 7896134317226884448332) (lf 15101206733) (lf 15101206733)) (lf 7986913395)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856891438) (lf 9371765731446508404766) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 103972048137830297449857048) (lf 9372058511608756486326))) (node (node (node (lf 13355786375) (lf 9445881521099733975230) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 117653516222531) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9445746397716005191840)) (node (node (lf 113810124955783) (lf 3227927) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 7527082309176361648144) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1062970472298815684) (lf 9298023806540972556346) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1925291)) (node (node (lf 963870386419851410) (lf 3424599) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95507501207548606221221916) (lf 1008906378532012056) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 65426915254343) (lf 9371909873022863589454) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 53330676293657) (lf 918841536031588368) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015642808479) (lf 9298077834343338311710) (lf 105015642808479) (lf 105015642808479)) (lf 2056413) (lf 141303956283577))) (node (node (node (lf 1138699) (lf 14167680481138641207360) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025444) (lf 963849490866044944) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 48933166964805) (lf 7527091336166825705524) (lf 48933166964805) (lf 48933166964805)) (lf 1990885)) (node (node (lf 97317584773263) (lf 3260715) (lf 97317584773263) (lf 97317584773263)) (node (lf 1107989974287310998) (lf 7527136352371890192400) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 13893165199) (lf 8265042170506912530496) (lf 13893165199) (lf 13893165199)) (lf 15906676941)) (node (node (lf 6862900449933387776138) (lf 3228003) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472885) (lf 1135030259721961496) (lf 139101174472885) (lf 139101174472885)) (node (lf 135804116164759) (lf 9298276029010826690656) (lf 135804116164759) (lf 135804116164759)) (lf 1135041812513980596)) (node (node (lf 8265006124671624773776) (lf 1008895937332641822) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 7084369473998944649260) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15101305037) (lf 16846315707)))) (node (node (node (node (lf 1138821) (lf 139104664527037) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 100066497560630) (lf 1515687) (lf 1515687)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (lf 14967038111)) (node (node (lf 9887797121270329458692) (lf 3187075) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 4362477585) (lf 7895918111459421437968) (lf 4362477585) (lf 4362477585)) (node (lf 8560262138234951729288) (lf 7896071254737473241142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547813)) (node (node (lf 12080873618) (lf 3350935) (lf 12080873618) (lf 12080873618)) (node (lf 105016045559979) (lf 9150512881256066826256) (lf 105016045559979) (lf 105016045559979)) (node (lf 114912858317001) (lf 8265069196502723313736) (lf 114912858317001) (lf 114912858317001)) (lf 1941737)) (node (node (lf 122606352326807) (lf 3228023) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956087) (lf 6715398556030482104350) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882073) (lf 136905775440087))) (node (node (node (lf 565253) (lf 141304358985919) (lf 565253) (lf 565253)) (node (lf 10994520702001000833034) (lf 927851487487967304) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8412634141899923931268) (lf 7527091332868290822190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123710025179297)) (node (node (lf 87420906365067) (lf 3326221) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378164162030911540) (lf 9150359758868735950864) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 7315497029) (lf 9150548930943806783542) (lf 7315497029) (lf 7315497029)) (lf 15638241481)) (node (node (lf 84023517546408279848181778) (lf 3342663) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 33539064504365) (lf 963857187447488536) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709085524113) (lf 9150548943038434689100) (lf 123709085524113) (lf 123709085524113)) (lf 16846332147)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 9150422816960100646942) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930377) (lf 70926621139033))) (node (node (node (lf 11208417415) (lf 70927023841345) (lf 11208417415) (lf 11208417415)) (node (lf 7315365933) (lf 1008923977362178134) (lf 7315365933) (lf 7315365933)) (node (lf 113812943986823) (lf 9371846805035894243374) (lf 113812943986823) (lf 113812943986823)) (lf 843877)) (node (node (lf 7600842263877932630150) (lf 3408153) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7986470967) (lf 6863008529720864587792) (lf 7986470967) (lf 7986470967)) (node (lf 12322848423038629232654) (lf 9298077849736501100602) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 68726792478797)) (node (node (lf 48932092846103) (lf 3227993) (lf 48932092846103) (lf 48932092846103)) (node (lf 95509714830349899516968988) (lf 1008911876090232856) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 103367511432038939215151174) (lf 9372062995410194464846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 112434528969722038816768052)) (node (node (lf 87046201075363972919787536) (lf 963849490866397200) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751548590) (lf 9150512888952648220702) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 2056415) (lf 9445854497302812229816))) (node (node (node (lf 10403045515) (lf 141304358969569) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 5829873768000938803216) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502125765) (lf 9297978767246163886132) (lf 119310502125765) (lf 119310502125765)) (lf 1892515)) (node (node (lf 792721505079378056) (lf 3195187) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3825655833) (lf 9298023783451228373008) (lf 3825655833) (lf 3825655833)) (node (lf 44535523156041) (lf 9298086860234290741312) (lf 44535523156041) (lf 44535523156041)) (lf 15906480301)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 9297969746852769595420) (lf 103915996946589) (lf 103915996946589)) (node (lf 135804116066455) (lf 1228822) (lf 135804116066455) (lf 135804116066455)) (lf 69827109511223)) (node (node (lf 1368227) (lf 864785690951942188) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 7084387488397454164012) (lf 106115691421857) (lf 106115691421857)) (lf 14832738461) (lf 70926889558125)))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 1138823) (lf 1138823)) (node (lf 1515685) (lf 1008906378532118582) (lf 1515685) (lf 1515685)) (node (lf 1728707) (lf 7896134299634698403884) (lf 1728707) (lf 1728707)) (lf 9371954918370892693662)) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 1450159) (lf 9371657637358869921808) (lf 1450159) (lf 1450159)) (node (lf 5302231115) (lf 8265042165009354391606) (lf 5302231115) (lf 5302231115)) (lf 7986798663)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 1008885487811330064) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709085573321) (lf 1117002666804412488) (lf 123709085573321) (lf 123709085573321)) (lf 2105577)) (node (node (lf 87421577519247) (lf 3342711) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 783713202218582046) (lf 69823216705591) (lf 69823216705591)) (lf 66526426865737) (lf 135805995245751))) (node (node (node (lf 1613957) (lf 17249067199) (lf 1613957) (lf 1613957)) (node (lf 10994736881380318601226) (lf 1117004868713644108) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 47834058006599) (lf 9371765740242601426990) (lf 47834058006599) (lf 47834058006599)) (lf 123709890961569)) (node (node (lf 113809185431687) (lf 3260687) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 7084333429808762830864) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 9298167919530025418806) (lf 121510062301381) (lf 121510062301381)) (lf 1925227)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738221977645) (lf 963864884028997656) (lf 35738221977645) (lf 35738221977645)) (node (lf 16309215443) (lf 9371954907919625748556) (lf 16309215443) (lf 16309215443)) (lf 1126035163149394130)) (node (node (lf 35736342749209) (lf 734173610343907344) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117047) (lf 7896071241543333707806) (lf 140200686117047) (lf 140200686117047)) (lf 1117015867454570696) (lf 136905775554793))) (node (node (node (lf 1677860873) (lf 70926889590881) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125925) (lf 1144037461594194016) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211393151111) (lf 963865983540953134) (lf 118211393151111) (lf 118211393151111)) (lf 876647)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8264961079325340647440) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858267791) (lf 8265105217603160948794) (lf 114912858267791) (lf 114912858267791)) (lf 13429788191944845393964)) (node (node (lf 2080612379) (lf 3375457) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472891) (lf 1144026463994478616) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110881991) (lf 1117015860944044116) (lf 122610110881991) (lf 122610110881991)) (lf 139104664576181)) (node (node (lf 106113677910161) (lf 100066497314840) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371806279240076607646) (lf 9150593953745941037086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1728667) (lf 8523849851))) (node (node (node (lf 13624500363) (lf 141304358772929) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 7895909104260166680592) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668906183) (lf 918833285667848244) (lf 128107668906183) (lf 128107668906183)) (lf 1990819)) (node (node (lf 7674638256168252850312) (lf 3326259) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 7896107262643771342864) (lf 12416639157) (lf 12416639157)) (node (lf 44535523123217) (lf 9298122889031309770816) (lf 44535523123217) (lf 44535523123217)) (lf 1925327)) (node (node (lf 990895282853224602) (lf 3309933) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7084401006900703232156) (lf 7379562406379015110684) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076770979996205891734) (lf 1556542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975031351)) (node (node (lf 15369347237) (lf 1008900885470511148) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 7379562415175108132908) (lf 141300197744801) (lf 141300197744801)) (lf 6510338127) (lf 114852675792889672658419804))))) (node (node (node (node (node (lf 548869) (lf 139105067180221) (lf 548869) (lf 548869)) (node (lf 11745419399) (lf 918829992434565166) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 8265006130714777223212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523603999)) (node (node (lf 5167521797) (lf 141304224555201) (lf 5167521797) (lf 5167521797)) (node (lf 12819226791) (lf 6715326490739862650896) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906181) (lf 9298122882434240004148) (lf 128107668906181) (lf 128107668906181)) (lf 7852564549)) (node (node (lf 1269907) (lf 3309885) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 8265060158517142978576) (lf 16711688377) (lf 16711688377)) (node (lf 53331750363153) (lf 918844280784126024) (lf 53331750363153) (lf 53331750363153)) (lf 2089167)) (node (node (lf 34636696838159) (lf 3195253) (lf 34636696838159) (lf 34636696838159)) (node (lf 9298023808193998979228) (lf 9298122869240100470812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 48934106603593) (lf 1933420) (lf 48934106603593) (lf 48934106603593)) (lf 113039213253971785714155574))) (node (node (node (lf 1335435) (lf 70927023792191) (lf 1335435) (lf 1335435)) (node (lf 1908913) (lf 900827140743299136) (lf 1908913) (lf 1908913)) (node (lf 97926681079912863791333380) (lf 9150548925446248644652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332287299617)) (node (node (lf 43433863667727) (lf 3326211) (lf 43433863667727) (lf 43433863667727)) (node (lf 1581233) (lf 7084324422609508073488) (lf 1581233) (lf 1581233)) (node (lf 13893197963) (lf 7896134305132256542774) (lf 13893197963) (lf 13893197963)) (lf 1892519)) (node (node (lf 30238650343447) (lf 3293509) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9371909838938003128336) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123709085556937) (lf 9298167929425630068808) (lf 123709085556937) (lf 123709085556937)) (lf 17248919761)) (node (node (lf 122608365592727) (lf 3219847) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672799) (lf 7527091324072197799966) (lf 69823216672799) (lf 69823216672799)) (lf 66526426767385) (lf 9372063017957968232630))) (node (node (node (lf 4764917767) (lf 17114783967) (lf 4764917767) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1008919579315667022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768226848834) (lf 9150422825756193669166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 141302345375905)) (node (node (lf 113810124955787) (lf 3522833) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058213) (lf 9150368766067990708240) (lf 12685058213) (lf 12685058213)) (node (lf 1062963875027697860) (lf 7379562422871689527354) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 15906726059)) (node (node (lf 118209782145159) (lf 3375445) (lf 118209782145159) (lf 118209782145159)) (node (lf 33538661785629) (lf 864791188308672536) (lf 33538661785629) (lf 33538661785629)) (node (lf 12544200349672429731908) (lf 8265105228598277226574) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528306045013)) (node (node (lf 35736342732825) (lf 878296495001272336) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309471) (lf 7527172388865490616350) (lf 105015911309471) (lf 105015911309471)) (lf 1827037) (lf 136905775456473))) (node (node (node (lf 13490004101) (lf 116061638510497148659564608) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 918813493921251344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466157489704943750) (lf 9371954891426951331886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13060808272824844976194)) (node (node (lf 82209907429036952849072136) (lf 3162411) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 7527109330774125920272) (lf 135801968320663) (lf 135801968320663)) (node (lf 13893197967) (lf 9372062984415078187066) (lf 13893197967) (lf 13893197967)) (lf 139104127639757)) (node (node (lf 12550660251) (lf 3539297) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021021) (lf 1135024762163740696) (lf 139100906021021) (lf 139100906021021)) (node (lf 135804250415255) (lf 9298276023513268551766) (lf 135804250415255) (lf 135804250415255)) (lf 9298276040563618513076)) (node (node (lf 864779649745649808) (lf 783715955963707422) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862567457) (lf 7600842279266732589100) (lf 70922862567457) (lf 70922862567457)) (lf 6510321749) (lf 16980598971)))) (node (node (node (node (lf 548883) (lf 141304224653501) (lf 548883) (lf 548883)) (node (lf 860169) (lf 1008905283517022260) (lf 860169) (lf 860169)) (node (lf 9445602264933327044768) (lf 7600959372857044434988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15101321375)) (node (node (lf 3020136453) (lf 17248821441) (lf 3020136453) (lf 3020136453)) (node (lf 4362477615) (lf 7526983229984559317008) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769540) (lf 9150422830154240180278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676933)) (node (node (lf 12147990675) (lf 3244351) (lf 12147990675) (lf 12147990675)) (node (lf 34638710399019) (lf 927820693713305616) (lf 34638710399019) (lf 34638710399019)) (node (lf 12396644407632502292496) (lf 9371864833728054919240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114652879)) (node (node (lf 105014166282395) (lf 3342709) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 7084324430306089467934) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769431) (lf 136905775538359))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009300832780424) (lf 918844286085726280) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 112713432342661) (lf 9298167914032467279916) (lf 112713432342661) (lf 112713432342661)) (lf 106390194929471084095537184)) (node (node (lf 81605370723245044590043146) (lf 3244301) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3959857171) (lf 774698306382430224) (lf 3959857171) (lf 3959857171)) (node (lf 59928820162629) (lf 1008906378532257846) (lf 59928820162629) (lf 59928820162629)) (lf 15638257865)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 9298275985030361579536) (lf 1548349) (lf 1548349)) (node (lf 123709085556881) (lf 9150512914241415659596) (lf 123709085556881) (lf 123709085556881)) (lf 958579)) (node (node (lf 8191210140627843104910) (lf 3383707) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891422) (lf 7084387480700872769566) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 123709622509769) (lf 2039929))) (node (node (node (lf 10134610055) (lf 2105473) (lf 10134610055) (lf 10134610055)) (node (lf 4094009387) (lf 123156241842260) (lf 4094009387) (lf 4094009387)) (node (lf 98531217821735768159698950) (lf 9371810776238875213870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9445746397716005126304)) (node (node (lf 113811198828687) (lf 3277079) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 7896017190651223769104) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 7600959380553625829434) (lf 1695823) (lf 1695823)) (lf 16846250155)) (node (node (lf 963870385950048390) (lf 3490135) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919687724) (lf 1135007169977434136) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 48934106488855) (lf 9150593980134220103758) (lf 48934106488855) (lf 48934106488855)) (lf 112434676557187077582389332)) (node (node (lf 53330676293649) (lf 927848735286345744) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833759) (lf 9371864810638310735902) (lf 140200551833759) (lf 140200551833759)) (lf 1810587) (lf 136905641107641))) (node (node (node (lf 122891) (lf 141304359002337) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 1008885487810838544) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 819754093865517108) (lf 48933703852103) (lf 48933703852103)) (lf 1876131)) (node (node (lf 114909770817679) (lf 3309867) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107986675685179542) (lf 7600923328666862616592) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14966972559) (lf 927847081992372288) (lf 14966972559) (lf 14966972559)) (lf 15906676909)) (node (node (lf 1286173) (lf 3260771) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 1144037459110920216) (lf 106115557073053) (lf 106115557073053)) (node (lf 135804653068487) (lf 9372063005305799114848) (lf 135804653068487) (lf 135804653068487)) (lf 1135043461982748852)) (node (node (lf 1008911880453079184) (lf 1144021518340046878) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96718788228421268019740704) (lf 7527091331768779194412) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16980386013) (lf 9372081034555501134010)))) (node (node (node (node (lf 1204357) (lf 139104664395965) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 963870386754863158) (lf 1368201) (lf 1368201)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (lf 17114587343)) (node (node (lf 9887797121271134814218) (lf 3195139) (lf 9887797121271134814218) (lf 9887797121271134814218)) (node (lf 11879702701) (lf 8264852992934283558928) (lf 11879702701) (lf 11879702701)) (node (lf 8560262142083443769480) (lf 8265006136212335362102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15369543845)) (node (node (lf 12080791684) (lf 3375425) (lf 12080791684) (lf 12080791684)) (node (lf 105016045559963) (lf 9298086833846011674640) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709085573325) (lf 9150512912042392404040) (lf 123709085573325) (lf 123709085573325)) (lf 2105581)) (node (node (lf 105014166282383) (lf 3252619) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356146207) (lf 6862972508620426952734) (lf 35738356146207) (lf 35738356146207)) (lf 53332287332425) (lf 136905775308983))) (node (node (node (lf 1122437) (lf 17249067255) (lf 1122437) (lf 1122437)) (node (lf 10994736881380318609451) (lf 1008916278633300040) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1026930679425286276) (lf 7600878309163263246382) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 123710025113761)) (node (node (lf 113809185431691) (lf 3162383) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378164161762459666) (lf 9297933711458680799248) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 114912724082885) (lf 9298122883533751631926) (lf 114912724082885) (lf 114912724082885)) (lf 2040041)) (node (node (lf 84023517546404981246148614) (lf 3359055) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 1008893184392282136) (lf 33539064504349) (lf 33539064504349)) (node (lf 14027399313) (lf 9298122895628379537484) (lf 14027399313) (lf 14027399313)) (lf 16443662547)) (node (node (lf 18144022470681) (lf 3178881) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200686117051) (lf 7527136360068471586846) (lf 140200686117051) (lf 140200686117051)) (lf 123159866687688) (lf 70926621122649))) (node (node (node (lf 13355901063) (lf 70927023808609) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511147) (lf 1117015863829921888) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023060679) (lf 7896125293534955274286) (lf 127008023060679) (lf 127008023060679)) (lf 876645)) (node (node (lf 7600842271574581174410) (lf 3424537) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7986405399) (lf 7527091316375616405520) (lf 7986405399) (lf 7986405399)) (node (lf 14027448523) (lf 9371864826031473524794) (lf 14027448523) (lf 14027448523)) (lf 13429788191944845590604)) (node (node (lf 10330573028833030774806) (lf 3277145) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115557187765) (lf 918844280247222296) (lf 106115557187765) (lf 106115557187765)) (node (lf 103367511432038939215151126) (lf 1008923970718318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 112434676543674628493180980)) (node (node (lf 88521357631633) (lf 1008895936393117712) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588751548574) (lf 963857187447930910) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1826971) (lf 9187586568371679461560))) (node (node (node (lf 11476787339) (lf 141304358969537) (lf 11476787339) (lf 11476787339)) (node (lf 11879702699) (lf 6346382602065745772560) (lf 11879702699) (lf 11879702699)) (node (lf 128106595147973) (lf 9371765743541136310324) (lf 128106595147973) (lf 128106595147973)) (lf 1990891)) (node (node (lf 936836693155233928) (lf 3227955) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825639449) (lf 9371810759746200797200) (lf 3825639449) (lf 3825639449)) (node (lf 53331750412365) (lf 963875879145603136) (lf 53331750412365) (lf 53331750412365)) (lf 139104127393965)) (node (node (lf 12684894365) (lf 3195245) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 8264961085922410414108) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076798002144061571270) (lf 1310752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440279127)) (node (node (lf 1400995) (lf 878307491996762156) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 7896044227642150830124) (lf 141300197744829) (lf 141300197744829)) (lf 16980353181) (lf 70926889558077)))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 918836589504331834) (lf 1351817) (lf 1351817)) (node (lf 1613893) (lf 9150512896649229615148) (lf 1613893) (lf 1613893)) (lf 1843297)) (node (node (lf 25839664226315) (lf 3260675) (lf 25839664226315) (lf 25839664226315)) (node (lf 12953460909) (lf 6420241635954756255760) (lf 12953460909) (lf 12953460909)) (node (lf 13893214411) (lf 7896125297933001785398) (lf 13893214411) (lf 13893214411)) (lf 1908967)) (node (node (lf 17044108140563) (lf 3178821) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015911211163) (lf 1116971880478834704) (lf 105015911211163) (lf 105015911211163)) (node (lf 14027448521) (lf 8265105225299742343240) (lf 14027448521) (lf 14027448521)) (lf 1908945)) (node (node (lf 105014032031895) (lf 3375481) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 8264925058224903012382) (lf 34638576082975) (lf 34638576082975)) (lf 48933972287513) (lf 140204310192311))) (node (node (node (lf 13221798021) (lf 141304358756543) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 1144026466477916236) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630151028807) (lf 7084387489496965791790) (lf 56630151028807) (lf 56630151028807)) (lf 141302345474209)) (node (node (lf 96217938927759) (lf 3293455) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852236853) (lf 7527055287578597376016) (lf 7852236853) (lf 7852236853)) (node (lf 130306155323589) (lf 9371954895824997842998) (lf 130306155323589) (lf 130306155323589)) (lf 7315742763)) (node (node (lf 118209782145171) (lf 3244369) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221977629) (lf 1008901980485435416) (lf 35738221977629) (lf 35738221977629)) (node (lf 14430134419) (lf 9298276018015710412876) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 53328528793625) (lf 711647910458277904) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691307167) (lf 8265006123018195828766) (lf 106115691307167) (lf 106115691307167)) (lf 136354476007624) (lf 136905775554777))) (node (node (node (lf 4899151881) (lf 70926889394241) (lf 4899151881) (lf 4899151881)) (node (lf 130304812884139) (lf 1135043456478969976) (lf 130304812884139) (lf 130304812884139)) (node (lf 8486466157489772093634) (lf 1116988373153251374) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 942183)) (node (node (lf 2214731791) (lf 3244321) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669463) (lf 9297978747454954586128) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966989007) (lf 9150548933142830039098) (lf 14966989007) (lf 14966989007)) (lf 110016824868412175078228012)) (node (node (lf 10671595675) (lf 3440993) (lf 10671595675) (lf 10671595675)) (node (lf 103916399665325) (lf 963883575726948376) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653084887) (lf 1144050653250650196) (lf 135804653084887) (lf 135804653084887)) (lf 139104933028069)) (node (node (lf 123705863954577) (lf 117653516083224) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 9371954882630858309662) (lf 1581121) (lf 1581121)) (lf 2056395) (lf 8523833403))) (node (node (node (lf 909820593553129611) (lf 17249050873) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11745452199) (lf 8264843985735028801552) (lf 11745452199) (lf 11745452199)) (node (lf 119310502125705) (lf 9298077846437966217268) (lf 119310502125705) (lf 119310502125705)) (lf 8929278100447367282850)) (node (node (lf 936845490254913672) (lf 3178813) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953526455) (lf 8265042144118633463824) (lf 12953526455) (lf 12953526455)) (node (lf 53331750412305) (lf 9150593972437638709312) (lf 53331750412305) (lf 53331750412305)) (lf 1925295)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 7896107269240841109532) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076798002144061472918) (lf 1605700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113039213253971786519593046)) (node (node (lf 12148056197) (lf 837765199141748782) (lf 12148056197) (lf 12148056197)) (node (lf 106115557171361) (lf 7527136367765052981292) (lf 106115557171361) (lf 106115557171361)) (lf 8523620447) (lf 141304224768245))))))
set_option maxRecDepth 524288 in
private def fstP : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226445088cb11f23bac15b8d770e923af47648ee3004a00ac35e86bf1c4635e2780c3f70e5e360c255868312ea3c0c6b980e11e0a0af47804f05930a24ec3aa87570f5e1fc4448861f0a253c0e35484ed05163a8c38986bd0db53c0677d83f712ea22ac0188d83095603847258eff12d622644658eeb1aee3af408d4eff8e5e1a0c0038d951c8a1af46bc81f70506091477ec24d0dc13bee397800506160c5415d8d7911fa3be672288a912e5392e3f88e4b06ff0dfc0b7824d012d3bde40487649deb35e40fb82469de70af408d4ef1859220343b44e018d061b5c3fd8d7b0db609343f88007000a0b4c3978d951afa25bc1fb88a11cda0e0c47c8e009ddf1ccc3dd87a49ddb054c20c800500023bac09b8d730a96014c2324eeb800a00040a98ee9830204c22cec59d0ead3b9e391822e9dcb0af43aa4ee38e5e1a0c00380050cce25bc45088f9056e0aec15e874d06161b7c126837c9dc3014c6b94edb8d5200140008edd1ae6060476d813112763b7e4d288c89dbb106402984ed08cd3b6e07185129db317b43244ed78ff23b5612886de9da714643894ed182a618a42d54ecf803e044a766c5450d0e108a765c72d0f661dfa764c6831156261475e8d9a9d8f39147534ec5800a00040a9818102e204cc6fac0971bea2322761c7650f5e3b0639887849c231cb47084ebf8062001408d82bd0e620ada75ec16f02ee025c12a8d7a9d4709341298d7903ee01dc7514e498db61b7434086830fe21fe46c48d7b0e66392275dc0051ba903660fb86f50dca091a06bc0d7003a036275cc95b11653ade1298eb09d6b00140008153030604ca759c30d1ca13ac635f800304723abe36d8ead91ce26944ba4eab8942127c3894ea985a604ea753c2851af13a960128079022605e42644ea38d9a091a750c46f0c4a142a74fcb2f0f222c9274ec6cd1af13a6e73080aa9d331894284453f8a7e044a23ac41708ea10ca74bcd871d2b1b0c33f4e939ba225aa748c9a5125525064c089409c8b001c3418e449d1f37a42854e8d8212041c2f24e8b9bbe233a3dfc7bf1b093a260568e8792763a164d288b69d0726944a84e81907a35f273fc68f1b0d39c620b84750aca119202bc41700ae39c273ec4170d2610e22bac5751b010536082814c9cf71ae428f84969cf322ec73bc997125d39d61eb8e7382fe04ca738c47308c539be15f87509cdb1a0c7344e6b8e42360a734c6db0dae09343f883869ccf00940894e65857a0442731c3111ca1393e20b872b0e5e393a730c8bb1cbf265c4664e5d9152234a727ce4f1b11396e3d68d8a9ca3001472843db85ba0fe41ed44e389c6360272cc68b0d2e08ba720c4171c81395e1ef834e9cab26944c24e53882e04242a14e518e5e3862727c6930cfd393615e82b69c971fc43fa838107ee3632724c2c90ed936563418d949c4b1a8c71245258a4a360a723c4170dba12ac21c433f8e5a1c4c412883d1b1a1ec43fb877f10ca195419f87509c8b1afc3334e43899e02aa720c5530aa236046c28475086d38fe39686831c7b22644b586669c771a6c354844b1b0138e60028731057538de15d8e35919638ce4d388f49c63105c2a585510aa636146c0847508bd38be45288d09c57362c35188491c5538b6018811a9c571eb433b87129c5322ac713c9a511cd379e1888de6917f229445f4e2590921c4a711c2830495097612e8d788d8f1b1c6bc4e218dce19fa70fc0e10129387618682b49c1f19641868e0e9c370b6409d4e19857e0ae270bc2a101f138564748e13934e22e2708c7b30f09383e0818dd49c1b11bc268844a8d8f008400e86c69c17010405680a909a2061c704cd8100ae35d2027c04f1ae9381e31287b50b5138161248d789c07269c4744e01857a0c2c15c4dff8cb20c4415c4dfd8cae09c4187823c9bf70c2c6e44df987fa35da3e1c7c31b1537de0bf80aa809f013c6b948a79152229a6fac9a5115537ce0b78de49be3112c6f7c5091bd337a44954ded855203e26f5c8931bd3269449d43b783260edc0f74de7849e08ea6f2c01f0026044a6f1c7891bc326646efc981126137761238d789bb70f6c6be4dd98eca362202ac0551ae91b1e36382469baf35d46be8d77032607ba322c6451aed375616982ba9ba723a46e8c9a71259373e07080ac9b9b01c411d4dcb87c61fdc1a74dc9849635e26e3c469099e152c21e8d810832014c2304dc5806a368c25a8dc39252026445ac8a9116937061698d7c9b7f191c20181f09b7b095404c47278e4e361a6ddc7f10dbd36e6399868d0cfd36de12f8da31b0d36d63638d869b670024006813a816301dc6d382850a6e02c209cc30b057504d609a800b02711e0e3c1865f0f0d36c620b8433086e17cc3478820901f361c4078d7a9b5f1a4c20b803d086d36b634e84d1008a112a6d5c417007a10e26d4c46908e612046c08d85082a1a74022854d0899369e029841909da1a942314da58d361a746c084ed0832014c2314da3806a104c25a8685084d36866c084751b09367e32a865d0dbd367632c86610dbd366e3a882bd007a04626ccc72d0f6615443c14d9788261a1c2a284b10845365639786669b2707dc18d807b04913646234847308f635fc6c285450851112e20a844a8163014c26e80d48137013c077819101a5025e04b8003013502be05780090161363e34284af0dad) (ReplayFast.packedGroup 6 0x15443da833d1b123c946bd82c90e6200d43c28d7f132236bc716889508d205dc7224f258f6a15446c18d870c4a00143fc87310f0a26444c98895113226dc47a886d056e0cc471c4f1d859238b2741cd851b1a362c3da8d1f1966358435c83010fb139164a88ed11aed25ae74188c8867b1ed43968e110d061fd44c88993112a22644ba8985136e25ac37086d70ea221b4722824d0d7a0cf46bc8d7b03ee0c5414182448b27361c6c28d83073e36343128593006a35fc79287331b5e1a4c23b8f21099217b42f9876d059235ec3fc8f1d1ac53c86250849f1e413c966c68d831b0e36143128d890f6e1fd47938f250ade3b6465e87971ad93c9e2f984c90bbe2062792cd851b1a36243db8cb71ace0b74791c6b70fb53c8671282790e513c763998cbd0f2e1d92770c67f0f2e286a2c9c6a9073e36346c18d871b0a189420c80310956152c01a8d7f0b2635ec3fc8f1d04aa36246d7869308d2391c4bb8899127a3a6428984cf01c23b842334e478dc2195c72345938a961aa401a8d7f0832164c39982c90d261db42f984c90942127c78fc67f1df700842334593873e361c6c48efb0a9636243978d8d1b0e1fd46c287b70d0600d46bf8d830c4a00c42558f1f0e72164c6bb817707ea3c842f988189e431cbc00283830702093415e8f051e330adc775c89511e5164e354854b1dba35cc2c98eeb0b0e234c78c874e9e3f1aa420c87a30f5a0c043ed868b08ee10da693cd851b0635fc2388d8d0c4a17b42f98d27093208943944f1d8ff21a0c71182bf0f6e1cbc78dc8fd0ea23c66454898e8b27054c76d439f9b0a164c38b839e831f063c6bb4f179322269448f4f0d932e23da53ec7311e190e7e6c585510956361c53e8d7d073e3c2e7858d7a9e23000c35f825104753c2e16c800500023ad61868f151c7235e447a8899119604ec0bf81871ae6014c2768077050a036a1cfcd8b1afa360c1cf8d89189f2034164873105b2154401a8d7f0d261dbc3d787851322264c4cd88951132229445588f511a20dfc75a84031aed0e7e39882d90aa200140008e111326266c44c88a511ea25ac4688e391c8a3ad409d8d791aee061c1cf83a3071e100c6b98285189d3b164cc8acb8dc225ee450897a94fb12ac6c18d871e1635ec2a882d71e2236241a2cf151af200d46bf8daf08f235ec6c382551b0612ac35286cd05063aac38984c909da114439185f50be635cc6f680e11d8a2ac453e8b251aee09b41a5834507fa0b2c5654f1580061afc12883111c723c4e784823a9e2338447118f0f9c66264a785c0351afe0fdc2a8873105ae3c2c6c482c9101a1a4c3b787af0f0a3c364c88993112a226445588f506fd3c2e16b87310aa200140008e111df6264c4cd8899114a25ac4688e45027635e40bf828307b139ce11d8e01914223b22c9cd850d52164c1678eef1b12380438b8e729e1323dc4cb88ea9ce735ec1678e731b813c163418975130a36743a84e738956361c34182550ff61b844bc889d131225d444a88f311ce232478287fb0d060014000872f057e39443a88757061616242d08e7307b938062c986a90e2e3802783c7390d861fba77ccf011ae5380616782d31afa0fdc7778d890e5e361c7008975112a25a47228d79062a0a0c1ea4e01859e3bbc6c4872f1b0e38041418f051af23be44784e0187ee361c16784ab1d560f5426483150bea35e435f8e009e0b000c13782831af21afc12982388b2736142c98f038e2e361a780c0530d5210642b784eb08cd3bfe39d85691ca53bde18a8d7886ff001415d82b706160af41bf838101ca3b9e0bb8d769dc71a3c39987bb1ded3b26188823a83ab100c0ea81831aed36564c088f88b271b4c01a8d7f0d52164c6c48daf0e661a4c3dd8eef08ee11e43b2876b05fa17cc16584c91d56081477345938b26225445b88f312d236547118d7a9c97000c00080e1030e3b2405580a91af2133c13786cd0e25388e002872f057e0ada6cac6a91b06392c6be8007000600046ca8e230d7a35cc0708187015602a4267826f0e25392e3698031000e00143978d951df60adc72286bd057a35e40fb82831d56092c26480250bea04622c9c6a9115623744ba89850b26392c6be4ec980060004070818704e202a2725c683000a00043978e4b1af61fec15f8eb30ea21d5c47a85890b423b8a725c72f0d061b4c0028d830956388c6b980e1030e392c15b82bb057a0c2c1898d7903ee1b340ea837f0fe217cc26484a31dfa09221bfc37f070107561ef84031aee054c31381d49c471cbc018800509da3b742a58e2312d625bc44c88a1119623e475a82b71aee0af4763c1770235388e39780071b2a3b1c7114e4b800e000c00088f511f2226445088b912de02ac0548d95099e09bc711c6bd0e25164e4c289750d06360c2558f031ae603843978ec90b2635ec3fd82bf0b3b16743a845938e5e001400083f70b26161c2cf8e23026e1d3446882b7114a23ea2c9cefb0e5e26144ba88ab0d0600140008f01057a392c77f874f0b2625aa780c72f000a000415b875511ea164e2d385931dc7226446581369d9325d434184ab1d9235ec12a87fb0dc13b263978d8309561a0c4ba8f031ae6038449d86a9000e00141fb8f011c461d3415b88f9114225bc6ca8e450d7a35e42868283099e1c4a711cefb0e5e25d445580351afe001477f896b12de)) (q (ReplayFast.packedGroup 6 0xcc419c886c9d8707d450d830105dd296e6c28d8d1b161ed43468d830c4a10640188ed913da15ec0848737149e1b9c52d8e2194ae31d6352867e94b71d8408b4a4f8e6e00147238ec3057a264c44c873111ea0ada4f6cd851b1a362c3da8c751ac127864f086f10e661a343b249e18e661aa4507868d1b0a360c6c686250832293c2b787971db227843788a5a93c335ec6c686c11b7207dc50d8a5d1af20b4c42a83111afa28b451183b513da049c4f04a4f8d52363420c8e21149e182c23380211e431b046dc4a4f8d5236146c184190c4a293a710ced91b0a360c7108d8c9e0f00d46bf4e21883218943548a4f8d8236e452789e10b162942507c68d1b0a360c6c68625023a20541648a0f1b1615443da82d71c423c1c6b08d6f1ada1d9c65d8e47104e215433986770af635f467f861107721c4a783cd85141e362c2a88d8d05ae388416488150d1a360c312811d18ea391c2bd85c70ba613146c582d71b0a0b246d78e2d08ee05dc3ec8d7706023a560a98b4c9c8f1cdc3b64e21859217b432981771c5931d665983010d6e1f62507c2c9102a1a34399876c8fab36146c1839f1b1a189408e8d890f6e283c6c585510fa21f545d285c70b9217b42bd8d60974b36246c68d7b0fee1f446c287b71b0618945d28c750baa182440e8d6c98eb36246c68d7b0fee1f446c287b71b06189476c857b1ada176c40e4ba59b1236346bd87f71b0a1edc6c186251ac2359c32485d510391f565078d8b05ae0e7c50787d11b0a362c2a88d8d1b121edc19e8d830c4a00c40028001023a38444cd88a511a204dc09d815302fe35dc0bb87d5171615ec30481eb1ade0fd44138d7c9717042408947d59b0a360c6c68625196a35a46b088270bda19243058d7d0d4a1b0438983f50dea1bc41e283828fa31f4411587d4941f36141cf8d8d1b121edc19e8d830c4a106400384ab0d5231d41678c8b1afe13042c98eff0d1e15bc76c89e51af61fdc50787a51ada1ce440e4a0f9b1236346bd87f71b0a18943c68a5b0dce19fc72382bf141d279676c84ab1b0a360c0038d8d0c4a36243db8c8b1afe1a3c26084bb05a635f440385e5171605d418b878d1c422e9437b86e70cfe279404789fc974b36146c6862514b7296c7904593895636146c180071b1a18946c487b7191635fc26082cf0d521eb43d587390b2635ec40e87f7057e391c6448c870c92183c0978ba49c8f0c1416682210fb5164e16786a90f5a1cec39c87ab095636146c180071b1a18946c487b7191635fc26084190062164c7808f3b1c8e1f6c35d84e908bd391e6c18d7301c2088c11480f914de04b4590459385a635f42558d851b06001c6c686251b121edc6458d7f098212ec76c85e502ea0c5c71086f10b2538863f886f50d6e391c1c24c8b88e2151476689211132254c2d4812d0b5931d63548d85073e36346c487b7067a360c31284191d2a35ec3fb8c750ade3b6401a8d7f0d1e322c65d8cbd14361e347104c8b8f3a1e5c52b8e211ad931d66c4839f1b1a3a546bd87f70d520cf46c28d830c4a106401a8d7f0d1e130464587ad0f561ce440e82bf197a31d4324860b060a3c8c22f4c8b9b1236346bd87f70d5236143db8d830c4a3c1c3d18739103a0afc6b68c8b0c920bf41668f010436087c6b980f901c22cba74ac6a91b0a0e7c6c68d890f6e0cf46c18625083200d46bf8eff0d1e3cbc2b78b779db23cdc65d8b7714361e3474a4f379db200d46bf868f1b0a360c6c686250f3a1e5c5c58a571d293cbe01a8d7f09821a3c77f86a91b0a36346c487b700623cbc7838f390f593cbe01a8d7f09823bfc35487a30e561ce479b4f0786021e3c79748078632201c7834f398e722ddc7808f391e771064305865308ce05dc7674f399b0635cc0708d851b1a189456e86b71bda08a43ed4b77806a35fc26084bb1b0a360c6c686251db217940ba8b77011e1bd45f94f3797163c04616cd831ae603846c28d8d0c4a10640188005095630b4305865308be119c0bb8469003e144c08c8f1992760af478c4c2d9b0635cc0708419165237b4026806908c92e2e01a8d7f098212ec6c28d831b1a189476c85e502ea2e2c04786f518593cbe35484190f461f6c35d846500423c86360867e9ccb399415b433d9b0a360c1cf8d8d0c4a361c19e82cf1e5e0b5c6c586a90e661eb43d2856f0f7a3b6479a8d7b0ff20b4c6be82551e4213242f98c2f05461ca279ac2d71b160b3c39987a50f7a0b241698d7d006a35fc3498f210eda3cce2f984c89e63034c6b94f2f873e1e1e6c68d871b121fd46c287b71b0618947938e450f0e35b2796c4710a8a3b34795c74f1e5324944c0898a9c8f0b043ed47878d6e1ca411187da8b27358c0968b6c867b0e7c6c68d831b0a18940028001067a35f42c98d8b0aa21ed441387871322264c4cd8895113222944db88f511a221ac09d838f1c71164e19e8d7d073e36346c38031000a12ac2c980351afe1a4c77082bd059235ec3fc8255061a391c1598efb9dd625d2770c7330d5236146c18d8d0c4a10643b6876b0be613242e984a1093e3b6433f8efb0e661d7c7704f258832085c104849908c9164e1cf85929e4711dc3ed45939b1a361c6c487f51b0636143128f270b2639162f686490ba613222c9cd851b1a36243db8d6d197a0c04791433d873e36346c18d871b0a189425585931b16) (ReplayFast.packedGroup 6 0xc541cf4a4f9d6e361a18ac2bd058e0c541c182a3149d0c5632f865d000a000c1858315057235e4711c8f904a639ca527c38307aa0a0c13448b39e521d520eacd891b0e360419c8d8503aa35ec450c7fb10d7197c32a800500020afc7118f4111e623d444a8899130a232c3ab85a10b1204da1bfc8a1117907566c28d81067221ac34d84ab03aa17b475f888510d6293c6be8d8706fe360a18dc31d063617921bfc40302ee197c32e8655000a12ac1bf82bd056e23cc47a8895113224ec4ba88b90db61a6c6c080851c96144c6b984691b4d0dfe32f865d1cda25d44be8895114a23cc459837e949f22141fb8177149e361a76dc65f0cba0014001838707020934185831505763c4c6bc4ebf8832360c6c28d770c96054c2b7860b08be11a476d41d58672360c6c28ebf1afa07542558d831b0e35f446f85870fe2234c7768d7703e2037434d865f0cba195420c8007000a000436b897712f2226444e893d12462624289850f1e8611a42678d7f08be118c2a5801f026e169c6cd48d38cba195446948df82de05dc6bb815303063bb407288cd03a2227446f45878b0e07562018d771dda232444a88dd01ca07522c3c65f0caa001400088911cd21ebc15e82b711e623d444a88991276261446587551dda35dc0f880dd0a26167c2c381369ddb00140008153030604c275fcd870672361475f87f11dda197c32e86551e793bb63f88d871b0612ac0bb8d7701ca1a6c32e86550dae25d44bb88951132232449e8eed08d2144a79ec4ab1e793d0632f8655000a3c6c15b4e559caa23ca79ec031000a1b5c4ba889511e63bce77982b69d7f361c19c8ebf1e4317d42648eb78d3619542558eab04de0a0c75b8d789d7f0fdc527c65f0cba195400284ab073e0af415b88f3112a25d436d824d07060c541298d7890d7361c32e8655000a00047908d7d149e35ec3fd8ebf12ea21ac44a858f0b4a232409b4ebf8ff612ac79e4a4f9b06189c6bb8d870cba195425581770806293c4788ebf1cd3197c32e865507020c2c7348975112a23cc75d48f1857a23c2790cd830c4e35dc6c3865d0caa12ac1fe8a4f1e4235ec3fd886b1e7b095436f4f218956361c6c186271aee0ff4527865d0caa05dc47882bd073e3afe3f886d710d7197c32a8005000225d44bc8895113a23244c4886a873f0e041cf8ef6949f187c32e8655000a00043d7858f0b4a224409b87f111a7234c36b88a912fd21ae435874e91e3197c32a800500020adc47988f5112a22644c288cb0eaa21ae2cd8585026d0e7e32e865500060e1c1c08e69049a0c2c4bf823b067b22a44784339800a00046c18d8509560cf44128a4f1b1a18941cf886b1e42362c2a887b505ae1e0c4c9899b1132229447a88d1026e054c6bb83311afa0ce40bb8f4086730b5c75f43319326226447a8991112a26dc41280050e6238e415b8f3d1af60cc419c88669e7b20541fa8a7c9e430e7c435833d149e337c6c28d831b1a189420c811d0d521f563ea82d3189f21246be47d58e6636346278e211af63c846be83e30d8236e40fa8a1b0faa28b2790c733189e38846bd8f211b7207dc50d8d7907920c445114f218d1a1b9c3b24e218d1a20541648766989f1ebc7858f2090d70cf45278cdf1b0a360c6c68625104a00140008d87189e362c2a887b505ae1e0c4c8899b112a22944db88d110c621ac09d81370ff20f7c0bf81531a4f35ec7108d76989f0e7c19e8a4f10d321246be82d31b1a360c6c38cdf1b0a18944128f3d1af61fe41f18869136e22544798f45189e1a4c3448d2709993d1600282bd061a0aca79ecd8d1b06337c6c2862505923cf4627c7330d52106462787af0ed5313e78586fb0cfd0e7e19e8a4f19be36146c18d8d0c4a04746c487b7189e1e1c1cf8d8b0fa215446b086130af6176c4264f4388e23b321cfcd7d05a61aa43db86250832296c78586c1073d3c2e52b87931435313e6c28a4f1b1a36243db833d19be360c3128419023a1e1c6278d8b0fa2154452b8d610c2615ec2e485d90a7a1a9436084c50d1e19fa66fc60d1db1313e424833c94b71e2c3cd8cba949f0cf44128d831b0a12ac66f8a5b0d1a20245278d7d1e16362c2a882d7189e3d066bd8731061a1e247878eba9e173b8c7834a4f904a00140008d85023a20e441f8d8b0aa20b5c3988f410f1235ec4c9899b1132229447a88d11c720adc09b83390662054c6bb83fd19fa293c2bd4a5b99be0cf46c28a5b0956360c6c38d8b0aa220f46be8c4f1e153d061fb880d0e6229f43c44f3f9afa35ec18681f7064a284279ec6931e0d3cee3dd87331de13ce62f987649e6f1eec39982c9101a1d9a66fca5b1b160b5c6c48a5b1b161cb419e88251b0a15443d9877f133622944688993113223d4002800119be04ea791c4031c4305dc0f54cdf8062001408e86a5107620f46be81871ae63b742bd81091c9a045a613c6c11b0d296e41b833c8fab0bfc174439f8cfe1a3c783433d8062360c6c2811d073e363419e87d50d1a283c6bd89e11b1615443da82d714b6388430586090d823c8c65a8d69104e35f435287130dea1bc41e28c271ace0cec66f4f2388321a942338f1f003e1d6c08b4f1f88323c7a710cd851b1a362c3da868d0c4a1b047918c759b0a36346c587b50832388420c8ec318e93c8e002872b0f0a26444c98895113226dc47a8e39056e))) (q (q (ReplayFast.packedGroup 6 0x11c6c084190d52158c26e84668e2f010c7744281850235ca360c17f0346064c6b98d7700de037c055468f890236ba2c9c6571b99161e01e8e7c8ac316ec29385b887ef209c16a8780876b10742ad87370a850d1614f841086730ed46be43319b8e35ca18ac6310ac216da069c037009601aa003cd811b06361425580d3000e228418a8d7b0e2e363431283451b16154416b87b5067220943c189911326225444c895111ea3b4471c8d77061a0cc46be433986721a6c00383451b160b5c6c285511b060c546bd87171b1a189408e80351afe36bc23b847907ee1cdc39a85930b0e35f42eb8827061a0c9c672860919c10fde34686f107ed164e3608d7b1b061cdc39a85870bae13a4389828b05061bd46f68d731af20cac0708311049e2a922c3cd851b0636343128ed90af627b21fbc7650eda0c143ec43459b0a360c19c80070e2e3634312869b083204744f08cdf0fa90c566c28d83000e228401882c90e2e36345078825062a362c2a882d70f6a1e0c4c8889512a23b447638d76862b0b2440a8733113a3c1a003cd831b0a04746c480071b1615443d987171b1a1f4431283151af62e943fb85ed0be635b218acd851b060ce46c480070e2e363431287d11b161b043d985510d36197c20c811d05ae00d46bf868f062a337c6b08a570c2615ec29e867e862b00d46bf84c10d1e36146c18d8d0c4a1f443608d891b161ecc18a83451afa209c6b786091ad10d162748713051617542e88d851b06363431287d11b12362c3d98c2d0e7a182463a43159b0a360c6c686251db231d46b0853d0af50a1605681d5917222644748238800f362419c869b0cbe195420c80071b06361425587171b1a18943db81d51af61fdc7968d7f0d1e130436082bf10d61d444c2889511e6398c6bc81f70cfe1ce440e82850b26337c3c58d6c850b36146c18d8d0c4a15bc3c68ed91ad907560ea82d31afa21242558d851b06001c6c487171b1a18943db81d5191635fc77f83390d3610642c9856f13c907566c28d890e2e36343db8d830c4a0ce434d8419006a35fc34781d519be296c3608f0b0cfd07566c28d830672362438b8d8d0c4a00d46bf868f0f6e1a6c20c8f2f0ade15a45bb4177915223f2069cd811b06361408e81d51142034c0bb8d8b0aa20b5c1428d8d19be189474186130af617242ec84c8850b05dc6c582d71b0a15440698d87000a000441e8d7d050a3ad46bd42859b0a360c19c81771b16034c41e8d7d05ae161c40682c90aa2209434d8031023a237c01a85ed1afe0c5434988d10ede22943d7899b0f0505de0698869106e034e6c28d831142361c19c865d0caa00c40028001095605dc6bd82851b1a18943fc86d712ea25dc44a8899119224f44a98e990a26133c06e83451b16154416b87b502763b440bf80a31aee35cc0298ea501a50d166c18d87050a36346c288a10956189419c865d0caa05dc6bd87f90dae25dc44c893d0a2603744dc89530d361ccc1a282cf0f5a1e942a5856f0f5e0b4c76c8ed110da35f46bb83df1e4207c21a2cd871b1a197425586551af61fe436b8975112a23cc32f8005006a35fc3498e4d1dc10a160bb8d7b1b0e0ce434d8005000236141fb8d8b0aa20b5c1a28d7d061a3c5471c8d7911ea1b3444c88cb0276061c6b984ed050a1c4a1a2c3f71b160b5c6c2855102ee35ec1a28d8687ef361c19c869b1dde0b3c3dd87330cbe001425580351afe1a4c3b58765057a1fc415b8efb1ce905de19c869b02ee0b3c16b8d8b1dde3cd20bbc2c91b0a360c450811d11a6362c2a883f71b1a189471681770bea194c2648e830ba617642bd48f18b5224844d3895287ef0ce46c28d8307ee35f42c38f1c91bf106426485d30bb2127c2bd8119003e119a1fbc80d0592361c1fb8eb71db617d426448d385923cec01a8d7f0d263b82450c46908e236bc6bf489d8d261db23c3c3f71af907566c38d81067236146c481d50f0e22746bd88a111a6362c16c8e8091a720e46e0489d8f0e20946c48d831b0a12ac44e8d8b0aa21ecc16b878313362294468831510de21f453e489d906e1e1a2c3c17711be189c6bb43fd85760e7e775891e83ab36246c38d81067236140ea8d8b073e35ec16b88a0873f362c16b87871b1236146c587b31b0e0ce46c184ab073e35f42c385ed0bea17cc1fe45879afa0ce46c58d850f66154434d8419023a161c26485d30bb2127c2bd888908ce32d402c82f28b0f0ce46c58d850aa21a6c6c1811d062a233444e88bb0992392c2e985d91ae615ec76e43fd8b0e189c4788d77080639a21cfcd87067212ac75b84c90bda17d41fb8d8b1b0a154418a88d30fe20e7c44882c10e3a1f5a18ac005000204dc09d815302fe3c8c6bb41d58f0e36246c081d5062a35ec73985ed1b0e0b3c19c84ab1b821fec6c28e751ca20ff44438b389ceb197432a86d69ca30afc32f8655000a00044ba8979112a227446488f3131239443ab8751061616842c48e74967336146bb864b02a63c043078d7303022ce2739cd870672360c77685cb0bbe20846e084ab1ce53bb66e08d870672360c25584c90be639ce6c48d7b057e1fec32f865d0caa39cc1fe88910f5e1b5c3a889791d7f265c4c44e739b0a35dc0a9862716d9293e45488c0862b360419c81d505a635f46c383151d6e3cca18ac339059e0b4c6be83f71b0e12ac52784c90bea) (ReplayFast.packedGroup 6 0x13cc04e80fa81ef027427981b501ed03e604e84f301f137b604e84f31bd903a66bb80e91ae503ce6c180f31aed14862908d828a7314e46c140b5816a35ca29bc5371b0502de05b8d7281d7360c0758d7287af0f5c6be43dd87ba35f20bec32f036a05f2194c32f071208c4194432d871208c4196432384620e2419783228e7b1dc439f873c864f0e24197832688b7116c6c044e789ce35ca277c4ef1ae5114e2298d80819f033c6b944e989d23602278c09d087613cc27840cd819a35ca060c0c11ae502f605e8d72818f031c6b940c3818635ca22ec45d1b0111462288d8089b7360426d8d8288ab11546c044ed9b0213b46b944dd9b02360c26e8d7289d736042758d7281ab03546b943d987b235f206bc0d71ae509161228d788d8f1b1c6c347a78f4e362a232c4651b011e7e3cf8d8a8f431e846c5479d8f3a362a3c7c78f1b151e4e3c98d8a8f371e6c6c542df9b160b7c6ba42ed8ee204741c482ec879f0f3c6be4141828235d20a3c1471ae90bae3b8838905d50bbe3b8811d05dd0bce08e83890ee20bca1d9c3b31af90f261e48d7c85bb362c16e8d7c85b735f416d8d74878f0f1c6be42e39b160b8c6be43cd879a35f21e2c3c51af904fe09f8d7487730ee46be4da79b02369c6b941979afa35dc0cb8d7289cb36042728d72851735f41458d7289c335cc2708d8280a301446b94049809235ca029cd7300a63602230c4611b010bc61c48771023a0bc2174c11d07120ba2132c231065e09921fdcd7707f635f2200cd7b080235da13dc27b1ae503b66bb80ed1ae50fce6bd83f31af909e613c8d7c84e735f41398d788e4b1c946c140f19b0603c46b942759af209d46b94891912236323b3c7671b111db63b68d888edf1dbc6c447698ed23622716cf031b190e0e1c18d7a87030e046bd46f98df2361a379c6f31b0d1bde37b8d868deb1bd46c34e17813a13cc70b423f847e35e212dcd7b04b635e212ec25d1b0d09666bc82591b0d095e6bc82571af5098e6bd82631b0d09866c382611af5099e369832f0462099a6dbcd7b1b6e35e23aec75d1b110b3639f832f05990dde1bb8d7a86f30de46bd436b86d635ea1b0c3611af50b266c482c91af50dd61ba8d7a85830b046bd42c7858e35ea1b4c3691af50d7e1af8d7a833735f40cd8d76831f063c6be43ff9aee0ffc6bd43f99aee0fe46be41d783ae35da6e6cee71af5191e6c68d770c8e360a321cd771b06190c6c240ef9aee35cc0778d82813735dc6ba8d730136360a2dcc5b91b0936fe6bd8d8d1b0636fc6bb4149829235d20a5c14b1ae91f5e2c1873f0ee21f5a24bc58309e610ec24b44938876107c27984928d331cfc369841f0d3112562c1843b083e1252247c58309e6107c21d848e8933160c20f84f30931117e22f8d809b5f35fc6d78d888b6f16dc6c24db1865e35fc39f8db08b7f16fc6c245bb8b76361221ac4351afd10ce2198d7e886f10dc6bf46a18d42362a351c6a31b151aa63548d808d4b1a946c047339b121ccc6c54c4f989e362a2b3cd751b16159c6c245759aea15d46c542e59aea35f41728d8a8f7f36243df8d8a8ac736042b18d848dcb1b946c346e98dd2361a373c6e71b0d146628c8d828a2f145c6c1451b8a36360a28ac5151b0514be2978d828a5b14b46c145318a62360a260cd7f0982361a25ecd7f097a360a25dcd7f0976361a25bcd83096e35fa25fcd7f1b0612fc6c346ed8dda361a25ccd830972361a295c52b1b05132636984f30991133620f86d309e61332261c6d3083e13cc261442d885a35fa294c5291b05149e2938d8284db1b4c197826c84d71b4c118832f04d5016e08e809d0876016a248c583087613cc20f84909b2735ec6c98d7884bf361c6bd825f1af1371e6bd8ef71af91b3e3678d78850335f41408d78850735f41418d789b6b36d46bc40b19b0235e46b980b11b05090e1218d7880ef35cc03b8d7883ef07dc6bc47199cfe35fa01cc0391afd10be2178d7e807b00f46bf46939b121a4c6bf4417882e35fa366cd870e32360a123c019002a1b3412344678036004c35284669b83133c26d8d810d3a154c22740d181a235ca424ce550ead091e13b82468ac7158c6c547a58c22160442487a482a305446ba4ce5882610a4670c44b19173a4448f48a9915224d22dec5bd1b0904ce0c0813298eb12bc2844c2d8dda1ca25d2ceef1b152dde00c801504fe091a1c3c3871af52ce635f8ed694fb0b8416d822e94b726944494a2f8f4a362a3d1c7a31b151ea63d48d8a941f1a7422549ed892a136c24c42378d7e08da4f2c4671b01278639886668e43209c3908d8c86130c24117414f829e35d21c2c3851af5210e6c588431af9237e02180108863106430b861308bd0fb62188d7e82d305a42a085e487d7094c7538ea281f703ec11280f6849301ec0b18248822b045400b811a841b0fac10683ec91a7153c4698d808f57009400a81128ce319c433b87a28f4f1e9c33987aa91a710642a5855108ce1aa63548d8a91a31a1425a82530db5232620a84cf089201142708d7289b3105c25b84d9095109060fb82410cfd092e0b081630495229610f822504cd22660828116912b28c4517867e90db16d4436414d829a35d2436c51d0c9121ae0bf814d1aea04a40938cac90d30c2c188883d9af207dc12447d5803600b408947ad91e6269447f47658082)) (q (ReplayFast.packedGroup 6 0x213c27986508c97213c3b88389109906b60da811d071206b20d9c583036a13cc325409d823a0e2404e81b2835706d408e809d035506c60da811d071202740d8463f9b1a18fc6bb463d9b0a18f46bb463b9b0a18ec6c646399b0a18e46c141e783ce35da43cc8791b1921be4378d8c87970f2c6be419d9aea06746b9419f9afa067c6ba41a19afa06846b9418b9aee062c6ba418d9aee06346b948359b1a20d46be48319b1620c46c6483390663632420c8411b1521164228d7c80fb01f46bc407b80f635e203cc0791ae501d603a8d72876f35f46bb83b71ae90c866bc83211af90c7e6be831f1af10c5e6be83171af50c666be83191af50c766bd831d1af1032e0658d7287a30f446be40c5818a35ca064c0c91ae515b66c5856d1ae905160a28d748ab336142ac8d8a8f331e646c547918f22362a2c0c43b0ee204742c045b18b6236122d7c5af1b0915ae6ba856b1b01156e6c2855b1ae9050e0a18d748aef160c21d87710aed15ee3b88583023a15ea2bcc11d0b0610ec2bc457f8b0610ec08e87710afd15a66c085691b150f561ea8d7c8fb7160c39f884f0fb51f4e42787710e7e1f4a3ecc84f0ee2160c3ec487590ea3632440c8811b1922264448d8c8f2b1e546c547978f2e362a3e8c5830e7e1dc442787d08f1b1e346c5478b8f16362a2dac5b51b0916ce2d98d848e6b1cd46c447378e6e36223b0c7611b111d6e3ad8d888f9336143e48d8a8f8b362c3e28d8c858b0b146c442c39af60b0c6c447cd9b121f346c647c19b161f046c447cf9b121f3c6c242cb8596362201fc03f1afd0a361c4809d04620a320bcc1791aed05ce0b98d7682eb05d46bd436386c635ea0bdc17b1af522164428d8c900335ec4008d8c903b213c39f832f103920166bd88051b111ffe6c687ff1b11200e6c488031b0d204e6c388131b111d663ac8d8886cf0d9c6bd480d9af636344068d88902f362440b8d7a86f70dec6bd48159af6361c40a8d8886cb0d946bd410d821a35d2085c10b1ae904160828d7486fb0df46bd476b8ed636220d7c1b5013a0e240d741a9836a047404e8389035109fe13f8d7885c335f41708d7485cf362c1738d7485130a246b94287850e35f23e3cd850f8e362a3decd890f7a362a025c04b1ae911de6bf84771b01147628e8d828a6b14d46c144899b0a12246bf448d9b0a12346c1447d9b0211f46c2448b9b0a122c6c144879b0a121c6bf45338a66360a242cd83090a35fa6d4cd831b5235fa6dccd871b1236e46c5473b8e76362a39cc7391b151c5638a8d868dc71b8c6c346f18de2361a394c84f09e61b4c394451f8a3e360a291c5231b051c7e38f8d828ebf1d7c6c447638ec63622375c6eb1b0d1a263448d888d2b1a546c4468d9b121a346c346ef8dde361a348c6911b0d1a5e34b8d7e8d171a2c6bf4dab9b5635fa21cc4391afd1c8e3918d8c8e371c6c6c3427784ee35e2728cea71ae539367408d8c89af135c6c1445788ae360222cc4591b011aae3558d808acb36046ba85651b0911e66bf84791b0111fe6c2847f1b0136466c08d911b0536866d08d7e88e735fc6c184731b01016602c8d80809b01346c0446388c6360223dcd811b0a11ec6c1441988323602195c231065e0caa192c231065e0e24192407f8462027403f4da59b4a35ca13ecd7904fa35f2241cd7f0906360a240cd851b0612046bf42698da608c41344819909e1b4c39f88189037213c197873f0da6206a362c6c51b0d1b0e3618d868da31b446bc4d9b9b3635fa208c84f065e06d420843bb877635f21b7c36f1af50dc61b88d7a86b30d646bd440f909e06d41c4840e9117222c6c6488d911a36321b6c36d1af50d5e1ab8d7a87870f0c6be4409909e0e24197840883b307646bb43bd877a35f21f8cd7b07e235f243ec87d1b1921de43b8d8c86bb0d746bd4407836a0e2419784068817213c0da8389065e102a206c84f07120cbc0da840c86e70dcc6bd41e583ca35da1facd7b1aee0fd46be435b86b635ea43dc87b1b190efe1df8d7c90e321c46c644059b1a10146bb488f911e3632443c8871b19220e4418d8c87830f046be41eb83d635da0f7c1ef1aed07b60f68d7683e307c46bb41e983d235da41bcd8d106e362a408cd8d102235ea38ec71d1b1921ce4398d8c8c8b36343228d8490ff21fc6c644039b1a35dc2018d7a8f7736346c587bb1b1120266c68d87101236223e5cd8d1b0a1f2c6c4480b9b1a202c6c448399afa363441c8d8a8f8736343e18d849bf336346fc8d7c8f0f36343c38d7a901f203c6c647279b1a1c9c6c14e4b9cd63632320cd8d1b0a19046c143d387a635f206dc0db1ae5157e6c5855f1b0915be6c0856f1b1520ee41d8d8c908f211c6c545719b0215c46ba41a79afa069c6ba41959aee06546ba41a59aea06946b945739aea15cc6c5484b909635f241fcd7d107e363231bcd770c6e360a31acd850c6a35da0cccd77033235ca2aecd810aba361226fc4df1b0518ce6c686331b0918c66c286311b05131e20f84f30da6131a2bec11d0ee2160c21d857c9047213c39f832f0da6208a40fc84f0da60cbc40f48218da60cbc39f88208997107c36984ca898b107c27984c483c307846bb41e383c635da05fc0bf1ae502e605c8d72817702ec6b941dd83ba35da07ac09d036a03d207ec1b509e6027407e40ff89e606d407f40fb836a) (ReplayFast.packedGroup 6 0x2a9c27f850518022ffc066849f09e1016e0658bfd00c6027c0e28c07003a27dc10480e7171e07bc0f58129180a16cc22c8c0900b602f405d80ed180213dc5ff85f50d72050471684c90ba635ca073c20901962ff404f81c5180e039c60084ff154e075c6f241418e521bc442e8c0a81cf018c066805b08a9032e04f81c5180e141c27d8aa7180201846f680bc813f051c04f814117da0bd40a18c051af211740e28c0702ae17ec46c891d12ce362a04fc1471af211740e28c07013e03bc0668aa71802017406585fd1186231c4d7891d126e259c31685c109a5027e6bc80e717fa123423d814708ba01044fa805b0412081c5f68be3025a04846f281d7154e029404f8c01089214544968bff134e021c148c8970021039e6bc81c508d216dc6e0805f08d2051c6bc845d038a301c0098c031bca35f42f3815f03ae2a9c6c4862d12be25844d1898311ae231406580e70f2e2fb417a815a81cf185404e8aa701ce2f8c1e68d8481cf029428c8c008197032c073829117c5362630a85ff0bfa30346008791019a02746c44dc188d235e40e285be9b0336040084d8b8c5a179c601414788ba07140098b8f03de018407781470252049c6028bed0412016c22c85311af918064d789ad1055051e0e2845d03de35e40a385370b6d051e22e81c5180e2e3c3008d79028e2fb417a8c030bce18b46c1c95f1346235c0ab4d819ba2225a6bcc1c5180e181e2cd8c0288bb071460381cb154e14c422e4535907606bc726445d838a301c0e58aa7002614dc6be41c58026071422e85350a5e35f222ec607038a03ec22e4607838a35e4602804f017204a45c741c588ba2a9c0e281bb16e22e3c2f8860f1b02038c0d980cd0c0e300427e8bfc9b03117455381bb171e35e460280df00a60334600843d0a662ff26bcc45d002618246bc85af1bca2ff46be8d811b062a9c0dd8b8f02be06ac0668c0109fa14b26c4c3cf1b0b0b5c5f64d8380c2267c2974d81802635e42d78d7d08ba013c0a18b8f03762a9c07d852e9afb2ff460189f717fe10842194d798c1211740a98143171e06dc5b885f103661934725445d802635e422e8053009e35f460286091b0215e42bf8b8b1806076c5bb8b8e9b0335f46028d7908ba014c553801313ee190c31e85af17fa11ac27e8d750866300438c8d7f893e13226becd7908ba013c0948b8f03b637926bcc1e31bc935d62d784369ae71764365858109521a8c3cf8eaa88bb2a9c0708aa70c86117460080a3171e076c5b8808b17fe149c5fe8c2d8b3e300a22ec64308ba004c4fb85170a3a2ff4236843296ef049c2d08bed0f2e302253ec0e1154d117653e80531c122cec0a98de503c6076c5538b8f0252028c602845d180129f66038a7d180a164459d4a7d980e11645fe85a3167527b64298c0c933f0aa407f46078b5e16d46018b3b1812181c4f68c0b0e86267c30686fb0c9e17b45ff8561095e1a3437c49ed981217bc32785d50c1a183c4cf8b8f0e9220740db8beb06f22dc24d9c95b124d267e6048c05181a1dcc351894f8e661e8a303cc09180a300c4428879181630343a187730e661e8c3348dd88aaf2e3c30581b716e217c40d9888918120bec5c78879181a181c4428c0b0fba1c2c716882b07b226cc4d68965135e253c4cf855717fa1ab43dc87450ff60d845f545578c0e16bc6018c050a7604a43b9855693530b940a648d589622ffc26285ed0bea07aa452c4b10e31226601e8436909f38242b2814e8f4b05bc08a46d393522352123c2471af1119e2338d80887737046c1411d887604743d28d7c8d832ddc6bc4249849235e2125c24b1af119c63388d8a89b3360c6b984d91afd0ed66c48d85076a35d218acd831b0a0c546ba468f913235d22c3cd851b12360c3478d7e8ac336242c38d7e8863360c2b08d84868b10c46c0432f9aea1b046be41b5909e06d41978344846308c419786d31149034e0698d74919335f453e8d7489e7213c2798c2c8ecb360c6c28d730eca362a390c7211b0509061208d788b0723246c143eb87d635ca20fc583083e27b2436c84f10d936367248d8a9af73c7c6c04771909e160c3b88e82974b36245d28d8c9aef35dc6c68f231af5361e7698d8281b3361c06c8d789d4f360476e8d729d4b362c77c8d80913b35fc44e8d889c8b160c36984f3109e391239fc4f30da61cfc4278f26900f35f46c38d7b100e362a66fc84f0b0613cc66f4ea38b06213c2798ed89d3f3ce46c44e479c8e3622740cd811afe3bfc6c54e7f9e16362a73ec771023a3b0a73dcd7b1b1a3bc46c44e219af636247108d869ceb13cc2c18d81083e3c9218dcd79063635ea739cd8b1b1235fc6c68ee31b0d39c66bd8d891b163cdc6c6438987120cbc79f4e6d9d7a35da003c58309e6001a450c8a11b11394e7298d7e9c8339046bf44759b0a35fc23a8d809cd735d46c28d7f1ce236021edcd8b1afa0f6c6bb4e3b9c76362a734c43b0b0639ea715ce2b1af9396674f8d8a9cab39646bf433f867e35f2712cd7d1c4a362a718ce311afd393e7278d7e909b39b46bd40579aea360c6c080571afd194e2c181b5109e13cc32941db83b635da0efc1df1aed064e6bb8d7d032635d20d1cd751afa068c6b9413d827a35d20c8cd771aea06446b9464f909e13cc0da864e8c93160c42784f30c91193642781b50b061932328c1b50b06)))) (q (q (q (ReplayFast.packedGroup 6 0x12b45538c0717fa1c6403481e303be1ae46f68b8f0a8218242d7849708ae0624093803d0a7e2fb42bd879d091d062627a8bfd09f22a9c03486b909ee301c2d7849703c62dc40ef8b8f02bb0574302818911b6247449c84d48a832cec04f8c0109ee301c27c8157154d140e59d809f00b627dc05d8c050a822ffc25987190a060f4455385050116301c5b881db08722e3c00b85568a072ffc6028b3b013e016c4fb8bfd086a140c2808017154e301c0ef8b8f0aaf04a40a54541967627dc212849f180e17b426487191132109460380bb180a027c601858b0c8a16d460487070de230344288c0a8a0f2cec2588bff0a0e109424f8c070bda1312283c4b117fe2a9c070809f00b627cc4fb8c0109fa13fc5fe8c070d7217b426284cd0ba6128425186f11e6203546058191092216bc2da8141180a300c604847f0aa61d0c3828db889233a8c2a043d19676027c05d806902ae0f42247cc270cfd0f4659d809f00b602ec602848f03ae0f42247cb3b013e07ac6f680c082af2cec02d8c0503be0f4205dc61101762a9c0ab848f17fe141404584b3180e2dc42f886491c59123e247849118061144308842d02ae27cc4fb87030dfa19fc59d853d0b4215dc3c68c088923124405d8aa701c2123c0ab89f717fa141c2378503180e13945ff85ed09921c6421b449182ae02ec55386110aae2ff42838503180e12445ff4557891e00e40ab8e6908a1124675188891812169c59d448f82ae11c45fe845108b7123c116849082af02ec0ab845b180e18f455385af17fa140c5ff849f154e16bc5fe850317fe27dc26284c9007a1bb46ba445b81762a9c28286ac817702ec0abc09f167502ee05d845b0aae158c0ab8bfd0dfa1c1c60685e9180e1404356cbff084a2cea2f4c9f313ee078c32285b118121ec4428811518161d8c3ae867e8aaf055c5fe8c2d1675055e22880bb82ae301c59d80bb17fe14045fe80690d72124c4fb84b30e3200f421c415793ee055c5fe846f08d619142d88c03181236bc01e87431afa10dc605873f0e31055e59d80690b5e055c24b420f804a052a0a0c49300b627dc0a38c070bda16bc32285b51812083c0a0849f09861c6a107c9f70e521a9437889e518161c1c4288c0c828f016c4fb8425180213fc553803302831a944f24033967614c406184691802155c60385fd05521ae430385b31812300c17d81410bce18bc4ae895f135e268c49b88d71342051c6d0815b095627d410780330f721d0c3a38c0b084e1bc449386e10b83256c4be4147855201a423480dd09a2051c073818d032e02fc05a81430321155e59d8531018601a40f181df0b5e18245c785570932055e35d81568aaf2cec2178c0302262e2c082857b16ed1506444815782ae3022061cc0100b62ff427d8c070552030c6d38bfd13ee11bc2358645007a10dc279c6b109e5126e602843d08c1109630f80bb154e072c0f885f503de18640af849f00b627cc4fb850717fa1c0c212842f085a300c2cd8da109e2065c06780c70dfa1c1c5f1802f0cfe30341d0854117ea1fb42f244258bea1312066c7350bc902ee28d84cf0c3e109405d80cd17fa11760348dec884b016c3088619180a0f465c78129066304140a542f58a522ff20e2c9971246109a0dbc3d1014a2f8a0a3c14717fe127443c8c070bfa13dc2694147828e21d43228c091676055e2d08c02828f20ec41b8e4b1c5a21cc59d8c071812169427f8aa709f62ff403485fd01ce06440a384c9098e17246d085810b71051e24d85d909aa16042a98c0482872f8c60386b913e630341d08bf5028e1ca40a185df09420cb46ee4143980e132426385f3085a10bc60188910b3616cc3e18e411809039e60384cf0956027c02d81eb02de17d404b88ab115e26944cb88e71246039c60681430992051e3788c0b10a638b20a1cc0d171e01e406d826f02860a2c72883a3046d050e6068bfd0d7212ac60389f509761bc424c80351816109c21288530e961f2c44840e797fa133c02d80e700f21c2406d40e7899e027c02d89f313ee2354264842d0de21b946018c0b0b36368471687090e02217406d867f181200943c585b3180a154c0a540cd813e02ec25580dd180203040f5816f012e22b4065c9a7127a143205dcc07013e13ec600849f017603040f585f509921bc4605870713da38b205dcc07055213ec600849f0b4611a402d89f709e21a94383870b08ca152c2b2856301f22f8c60684ab042e08a405d8b8f07520bbc6ed40bb80de010c06e817f015622ec45b8997134a23344558095000a02e616b813a813f0394553899f00d22ff404f8c07037e13ec5c78c010176030204fc0e5154e267c0348bfd00b602e460084f517fe17b40618331180a027c304864e813f016c0728aa7133e01a45fe80b9180213d45ff85ed013e030c1988c05180601944fb8879111222146068c0918160bec35687dd0bd21d0c3dc89a1134626ac3fe84cd0d2635d2061cc0113ee134435284628173039455380b90177039407d8aa68173182c06080c3171e2f8c0db8b710be2193c2ab88790752303204fc15303660414304860f0295016e0e28c07013e032c5fe806300b6072c0df8aa7171e03dc05c405b9af2027c02d804f14fa35e402d809f009e032c5fe80631bd9016e0658bfd013e0714603805b17da04b40938c05171e185422c8de503ae) (ReplayFast.packedGroup 6 0x1b4e39987bb0f511ab64c080430c5b227c00846079062181a311c4a7106e1794303c7391cb517f600882bb1b2a227a2f5c4a7007a133c41b8e5b0cda1cac39c8439095617ac2f280e10bda37b456e45eb82ca05840a880e10232040c78c850a8a773c3415b44eb894e13ac03a85e4873f17f46d086070bd6136c22a84510c4214ec234839f0e6514ee22884550c0e17f46d0847d08fe17ac2a384db0526114c234853a8c430404081814e8a7718ac399872b0b721ebc3c587c90a760af415f85559b9a045229dc6230d0e0bd429d8555129a268c4d886210c5a0adc47e8915131e1d4442f88530fee326c63b82c7054e08bc385820a8c5b0404091814e8c43188c5a88b4110b6214c5a38b4f0ea20a9c1b689850812269441788f30fbe0ad2303c45308a21c1c72d4605806a109a1cfc39f096202dc650439f995e1a1c2098605057a181c25585f3197a1d0401a82b7073e109a303c4b1194118166578c73022a1d342fb8cbc8bfb136c31285eb05262d342c58cae8bd7114c228860b0e0e1e9c72d86bb0b6a21b439987db0bd317c42a445d1930224922d1ce8d02250dde1bd8377022915fe0cb81e68aaf15146d54549860a04522a3c4db0526114c228867d1cb61ea441b8547143616d450a858b13b9151e0f980190056189431587bf0f92140e08b8113059a373217ac72f0d0e104c3aa8985131626944c088f3124a0adc00284288527136c17a8451142e114c20c82930c4a32cc3058ea30c92327c2f78cb7195a140c2a0c7f50a5b1514283c7191b55140e3998e5b0e1a06246dc84af0d250a4e14982f508a21c1c3d38cb90b6a1f24659885b10a6325465b82a708120db427ec37302290bd622882f509a720dc3d342f5906e1eec3e1845105ea0a4c65c888b192a0e643858c3885ef07e416642f588a211cc2a28cac8527114c22884e9189e1e9c72d8cb90d761ccc17a82f70f8a134c65986210c4e20b46fc89ad192a26bc48b820d057e31c416681f917e20a4c1f782f91695134e62788890f4d0bde31287db19660c1c3248c950bde215465b42f58d7636840dd85b5196618ac42d8853192a32dc1fd87290de212c464f420f935e26b20ddc7c310721e9a0dbcdf91bb5056e3db883882af10542a780470891050e349876a82830c0435d87da80bf1ebc2df405b884a030c0198c0300be050c603805b0c260504604859910ba159c6058b3b0a6e1f84553864b0396375a0a0c05b0286301c02f8c030b66166c59d405b8286301c02f8469180610940618141180200cc60285850a76122c0ab8c091676016c17a8bff093a056c0db85e70bfa04142a4814b029e251c4a5861b079e26bc4d1864b126e257c2f184d3035e18b20dbc7d3060205620adc79302b304140a741579806050c6038c050b0a1ebc2dc414380be00cc299405f96762ff460184250066016c2cf81430ace017c6058159181216fc3d8852d02ad0566601805b02862ff42cf8425006616c460386b702b2055c2988aa703961b340f887f91b990566212874d0fa60c145f5405f80b6050c5fe8c030b3e15942b3869d0a9600cc18a8425018620943f887e10c9606dc02f872d0efe26444d289b710c9017e6018bfd0b3e016c0a184250ace00cc18a80c30fc2192c0db8c090b62301c2f38141180217f42b2869d0a96017c412876102ae2fac25582f702b2045446c873102de24743bf8967133218b44c081cb02b506de02d814317fa300c2cf8567084a030c0a08c0100661ebc3d885bf0c86055c2978aa703762e3c0db81a282af2ff46018bff041e055a24dc4690b7d056e45880968187030c212414397fa050460089f70935030e60680c3180e215c6048853181606345fe8b3b00be168c0a08c010c0600cc60185e709fa1d843af8beb02ae0bdc2988aa7039618b40a1815a89fb00cc366818d1806140c27e803d1af913f660680c3180e214c6058b3b006614c42f984fc8a0730340618c0710a6302c59d818d17fa00cc2108bff0a6217cc37884fd954e208c0e584f59b9a07c226ac5d10afd12b64d289690ccd06360618c07006614a43668bff1676181c019818c8923197c3a744258066392a1e8c105005d030e019852d0a66030a107c4210d25063625a848083131c3c386867e82af2ffc60189f717fa10841f6414792e6199a0a1c8d9123a259a0a0c0330a3e1464061cbfd17fe300c6be8421007902f62a585b68177011c22740b7893e131205ac0bd016e00ba04fc5f31121017639b80cc8067017428380c3180e00cc05d80b4806705040618c071676027c0a180330169050e283805c828301742588bfe81872cec0a18147154e055c59d8143180a16440a38aa700ba027c21280c300d21ae40a0415797fe150428083d117f9051e28284ff17fe109460041438176300459d809f09ee13fc5ff8033154d039e0828112816b2cec04f815680bb2cec04f8503180206245ff805d180e13ec27f8bfd154e01a415480330c0e37b40a380e7180a16e405a8191031a065c05f812d0aa6050c3c98bec80bb2cec04f849102ae1244602850318022cec04f805b154e017407084fd17fa300c29d858b0b6a302417d84ad16e2076c5c78f310252083a256c5eb0a8e056c3698948892306245ff850318022cec04f80330c122a9c27e8bfd092216ba0c4c50318022cec04f89f313ee13e427b84f50966)) (q (ReplayFast.packedGroup 6 0x4542f881b31b9a12c405b82bf18f90506234807f059e22dc3db854505ea0afc15e81410c4a04546ae8dcd0c161942479c2bd0229237e07080cb8196248245bc8b71b4211ec03f845508a211a446f88f309d924de0fb8077005d23ce39782cf0d0e133c2588035067601bc07088c7123e248c08289a5132e052c47988af02fe024c2f5816f0016399248ec7390cfd246e0c3804302060c4c0398271057602cc70988f491bf11a403f8da10d0e11ec229845105ca040c75388db882600d419d860511a9236630f85b891af065c0f748b79b421a1c209847d08fe11ec03f845308aa114423480310676247c4d28893116e0b9408184ed11ab01bc46f48b78676248c4cb88af123e269445b84b10076005c01884cf1d4e01bc07088c7012a0b7c173824d045e052c123817f04e202ba446c3131b6a2232463c043030e17aa462c1a302a1230e48e891a847b01cc138823c911b0c2c189830d04be3812426c4c1087120c64cb892289d717d421c42938fd60cb203fc29308aa1144275807e8ffb18640638165035d1e4e285818d831a248203fc45308a201fc6278e5a8bd317a4324474b8ac2227424f85f309922052311c18d12ed139619d84b1109a24820c6c9a7127901fe627873308a2136c22a846900fe06346d0423f927e265c491833a831b1a1c2768413067600d43c940c987ea065c0f5407f88a21e9c35d866d08a61ff426d818d083220bc03f823f0fba08a424c84390d7620bc24f8549022e05ec3a58e8d0c32139203fc4db08a21e9c35d882f0e7619f4229818d08aa1064064802f09d201fc0b2862302f6044a064c18d0f0e032441844e5820a05ec6e68e8d0c4e054c2728ea4909b269c49e85088193114422987fd01921d2c08281070202127c255818d0f0e136c399872b099e11a430c8e8d02f62234716870b07aa0c2c6e386bf109a143406e81f0909b24ec49e89a5134e23cc4bb82b9057a2132446c619035613b2064c18d08a21e9c39d84530ffa032243ac06901f1213e30581b290631c2c6ed40c989c613a438580c8905f019c24c803c81931e1c1ea831710fe22242f2817b0bf101fe3c380c9094e0f5c6e3831700fd032606380c91bb51ff639c88431cb51f7616482c10fb51ee640a876c8f2701bc48f89a51126056431088de8ec70044302ca5b123d17ae19d806f01c2248470980aa84fb389c48f418d8526114c2288469031a17ac169827d08f6368462786048ebb1ebc3df872f057e1fdc3438f1b057118163d38e5b0f5e1efc39582bf0fee1a1c3a8898b1302249419dc4130962181213ec2930bd60b4c228827d189e1e9a13ec27d052617ac1698103031a114c22884cf08d21ebc19d875d1cb608fc6ed83d70cda1cac39c8733060a0c2c15f87f7057223d447e89a7122a24f44c787530a8a04542398dab02c61894255832b0a160384140475d852617ac1698c4e8e1f12ac2b0433b852617ac169818d08a61144183833a8da707dc3468db50cfd151e25584b10ac109f614985eb05a60634229845104fa0f0c3d38307047d09f630c82930bd60b4c0c6845308a209f42a381db189e1e9c2a4823e8a8f17ac14982d3031a186413e819708a6114426d86250a8e181c23c8c4f0f4e396c11f873304460c1415f80f901c22b42303c333093201a40f8454784560cee627823e866705e40eb80e1096202dc583427d8c520f9c0a98b5504e7194428e423f8f4e396c35d87db0e6506361498451031a06ec1698105109d063622884530da60a4c11f85470f5e1aec3e285eb05a620e4303870f031a222c1eb418d84de040c15f872f099e05fc06783bf00861d74341868708e611e43b188bb132e23dc4c482b91bfe1d4c13983330676063412e827d045d1d8e07080ae8ebb09bc15f872f0eaa26144d288b700de02ca387c83911160f52303c1030f5e0afc397830b057223f448a898f0eaa1a0c71645eb88a211540ac454788a20a4c22a854689a7059c193423f88a2114c369829308aa11a42a2847308f211dc11f84d30a8f151c3d344d38da6151415f872f0f5e056416988391cb619b46d584ab09821a0c3fd82550ea22b2c4c5439f8cda396a11fc6d30a8a00f4740860708320e7c269823f1cb6151e41c84eb85a6056211fc7c50a8a00f474082bf0e5e1064336867d0f1636ac255849f047e00bc275854702a218640b285e48a8f0b4c2f585e502ca05ac2a38df907ad17ae2eb86190a8e37e41eb8ddb0656090a11fc4cf1d1a041430c8ea505a608fc6fc85478c4e054c272c181166d08fe083810107ae376c185832b047e0ae413e827311ea08bc4d38203127a043c0f5862701c6142a1cfc4d30c161b4c2a2860710ea223472d866d0cfa36ac3ae849f005e17940b2816b02a20b4c1eb429389da151c3b184550832139401e802f08a2114c387839f052621d472d873b0c16187c23c84db08d217aa3b1c45108a60e7c303870f09ca0a4c43a8e5b0cda106400b84390e97182c3a5475d8c1636ac3a5c49f0bda3a32149c39f0e1e1f0c149874b169a16145a4474b8b16164465744e5873e1c3c3e186bb0f5e114422986d30c0e151c26d845508d2151424c806700d20bd415f888909c91d1e2f680b689cb222c3a384e509ea189c0718adc89cb186420c84e5018e00bc746810502f61d040f8474783de05343a0c6271d291c3e228839f09a5) (ReplayFast.packedGroup 6 0x224c44f89a7134a260445c88ab11f202b404a82bb04de09341198b4f861609125a4cc2702b204141da814b16921c6c464803b0596045a5a4c2cf0d1a1cc45a4867f03ea00641758b4b85fa045a5a4c67d0e6a285c0898115002a0af43ad888d056a16e447a861f134e24f42854a1782be17940d7817892bf0b6c35d87d91c590df615e837c8197285c03f80cb1b421ecc23b847909d211442298ea708aa10640708b37140e257c2a88b23168f03e4109822305dd257e01e810512be2cee0c9814a92bf038431380f71652257c0d94b3781c21ecc0ac82d70aa232d456d87d714fb088c07c495f8982257a50bc0cb007a11442298ea700de038403f8da10e32115420c84cf05aa285c0828333029605fc52d88b711ea23e44d38981117222c40558001007a10e408984ab02de024a52dc03d149b37340894a1785aa040c02181870aa202ac730813a924b151434384b1006a0384037833b1242248c49289a7132e260449e88af1316142c04980950eaa1d3c312862702de093415e834b0fe228562018386940f1aec18087d693ef0814146822305e1032e343845108a63a9c267846909620384065833a93eb1aec3eb8229093109160fb824493e70814146822305d527b618087d280ff01fc26d49b184723ab436c49a1932e248c6d141ed9b9a07b2386cc271b7101fe03f84ec82833a7c264407f828201fc2298451099e01bc070870d05ca0b8c16e804302062684399841908d2313c3d186bb0f7e18944d8847913da1a4c2598e9913a224f412986bf134e25dc6c649ed984e36e40f9871b045d26c620984b1006a00446f5850a8e1b050438686931b420384037873308a6114420c84cf08d223044d884b31d3224ec4d288e713a2094c35f89dd862608ea4e8c1f71d3a19fa4d8cda108a2114c0a088c10c4a13a4349873308321b4c6138db904e207d400c89af141a275c14d828c8e1b03840a0873300fe114c2288419099e11a4258870d0d761eec3df8e750932189411280690a1624fc4cb89231b461b4c6138db904e20a344e4470d8e661e8c25880e1099e1c3438889b10196368a4d8c4b10e661a343698db904e2281c74f80b6935f3a8c21c49ad880e0d6a4d5c49f0871268639987bb10721e8a4b3c60b1d45250e4ad894292c31c1c37e870b0e520a9c33f8a2d141a0e6452e48d586262522460c7330f7620dc3d141418282136a45ec10311a922de39782bf1c39210e3db874e8a77010c0c3813084c701cc13880b2828313b413181030e5e210c03f82cf1182038425981411b9a39b415f853b115d05064608469099e01fc45b814108f2098c42188bd12ce010c25980e100de040c1678961093e001c26485f3135637b44d049ab8e5e0adc15d82bd057e0c2c1fa838092c3050423c8ded12c1268e1858dc705761afc711496192ce230407089608b1316243a849a191ea23e44d38981119624f444f81370a1600442c289d092cf259c276498987ea37340f3498380e2379a4b4c1f3045d259e13188b702061cbc421814108f201fc1678451099e11a403780e1118212cc4b38969093e001c264897302f223cc15b497380de03844b3810311ea23e44d38981127a227c28588d50b3629324b4c4b301c237b4582496780861644094850b1d0e02aa460c0e100de098c45b814108ee20bc081872f108601fc16784190e3223040b78dcd057e0adc47c8981116210e42558007012523060a088b708ee20bc229841909d2138c4668112917b133c03f82cf04c6230445e84ec929b23ac78682ba917b040c02181870262233c4c088bd128f01bc4a348c180fe098c421814108ee22dc16784cf118213b247bc21304460ba2466c719109a00ac74687391d2d2306081872f08d2010c48d818700de03840fb80ab117623044cb8915119a23dc4a2813b056e0aec2c8894d0a160094259888c908701fc45b826301ca054c16784cf0206210c4ae84ec92c312cc533484384c6060427648079086201a4afc71908712576021806f1d361c5a49cc4cf0a16038c2764263828222dc03f82e504c600f422a8451083213b4082833284c711542288263123b06441984263820a2472130c26104c608ba48ec07f116e050416f82e5127211dc167845308aa11440a5894d02fe18640c5891d028222dc23b882f02252476397891d056a0c346e6491d91ea269c45c87190832133c740817901c202bc13884e3184e07dc48e85e4927311dc22a8451127204140a58191105e1a3c08981d71b9a05e418687fb059a038412a81f9156e2a943f38820929b0af415f882f1297373408849498d7e08f24a3c0e101552126341872f061a1fec42482b4927313b420c8105007a0cce313814b0c321ff40d7802f0b9e059c0fb81b30626288a17ac5ed0365050635c88b700fe0b3c22a845108d2126403384e902820bd40d985f11272044c080894685eb0bd4081894712710bd6082814b03b6044a0a0c45108a611a420c845500fe22dc0a084991cea019c0348ea7059e08a410f85450d0e252408282e50296252c1998607057e0b3417a858f0b4a2d12303c40309e90cce24c80670452087c199860702220b34201494b8c4e038c3fe89d7005d252608182e91292189c0a980e314dd25266fc81ef11b6065a0e0c1ef0c4e054c59b8b55038229ba4a3c72f057a0adc47c8981124a365a49cc60b0a8a))) (q (q (ReplayFast.packedGroup 6 0x124a711c0470206105415e8cad11ea269c49684490a961ea470ec2fd05d1386e10b82190925384e351802b005a1c32702c8270f0137fe3fc86dc9bf7200c40985e49bd71ebc3e588270f05379e031806901a1375e35f807106263c4c15d4897861624b44d38897002201b403889e183ee3a744f048ad83ee01dc72888ac9b93089c249495f804e00a403a895e97db01c4188824f0572026459bc8f911632604458474b89c213bc273807f099e11a45f68561007a1d2c2fa89bb81ce24c6398869d02060b5c023844b125a269c47a8ef28e9700f43498417099e24c408289bb05921d2c59b81189377013c0828937099e372406380c1033a0644017817d02e203944dd4dc986221cc434e8dc89ba3041408b8149059e24926e4c105082a0cc408b81490a960af416784471afa0ad2498c7310d3a040c16b80470aa6112c4968931134e260447a8999056e1e1415e87af022e1dac39a8e8c97db01fc34e84e1082a133c2348035096222a40278bed1b460fac48f8923134a265c49588af0896111c004854b012a0cc4072819097db138403f8469099e22a4082804f09de139c6e88bed1b9201a40608493139205225f6c68d059220545f6876f00ce1aec2494dc99ba2309c23484cf00fe22a402784e10962375c0fb80771ca23724068819d0322134c0b880e50b9a02dc0be8a7a9baf01fc6eb80b70bea039c0338ddd8d72124a6ebc24f05aa12c435c8493044a085c10f822904ca0bac5f74dd189c201fc23484cf1152013c34e84ef09ce10540d183310a96111c495892d134a269c48f88e90676195c35c849300ce01a45f6896d130601da454c0350d3a105408180471152112c185892b125a26944d3891f112e368c0088c2700da01c40fb89e19ca237224b8c1f50d4e082a4b6c04f03460a2c06849278d0a1afc18889e112e225b44ad8997124e23ac78884269b83085c17548a98e621a7408182d7008e22a415d4d95830e386a6c5c1810269362641c88fc9b0b1cc42a982d70f111ee634687b8914f229c0084977934e25da50bca170ccd35f66e888f48b831a146d184b504aa249c2e086de9af310542a689e11d26111a6b9c6851b4612d449385c10dad359e0c8840f034534d620a80471b02055a24ac2290456125265cc4170871150e746841d0216179220ec41d0a8532de32c8dff195f0ae40fb8db500ee0a046fd4cad861a0b4c1594ca1926a05dc1594c958a9616e263bc009047531c649589a5123e368a47ec2e50f4d042e027819d0216052a454c8fd1152112a62fc6110b71050624f8140838b1a14257841518ea37c449f8001038930e635a86a10cfd30b61678784981b171c2644c0b83460522604c7cb0b7101fe03f84da980b269c44b88bd882600d445e48df895e237a601c929180322d404a427580ee36d413a82591bb920d641a87ee932326944c8495d8302054c4ae4bff8c4e054c2d54bfd8e6237643b687af057a1e1478782b685871f3c161876e97eb0b242aa4bf183ee0a046da80771bb9242e4d2890a97db1a3440a82c90eda0b2408b811b020e05ec02e4b8f862e05b259dc3f507b12cde0ba805c819b1a4c00b810d109a042c06686c30bc928666fc81ee942f265c4b649df9e1a243a4b9c0fb160d253607d8b28927307dc6e448ad84be377244fc24d07091c463ac880b0c4a34ea22ec9a71159115639882d508a70c4c4a6894888a309c462f42f387a61c441eb40cb8bea132203fc2f3142e032c271845108a63a9c03f84cf08d2115416780e100de117401e8561099217d407380070206154403780e109661cc408d82bd14320adc74e897313be227a22ec4b3099e368c01a89211246269c4cb893d115e3a6422e80951cda093412a82c9101a2852492c2bd171e0b2222ec6271271115650b845108a63a9c03f845501c205642a882d708ba2b6a3b8ce4d036d0bce06584b308d2133c22884531d4e285c03f872d0f66249423b847909c613a422a8b37059e281c19982f30aa20bb43b88d351c9a37e426485ed013d0bce22884531d4e13a450b807f0f66032c25984cf08aa11a4396892508f211dc59b8a07066604141798b3a8667038431380fb16520bd458442f3820a01fc50b84cf08a211542298ea708d2032c39687b3124a11e423b8b37140e0384259803d09c610641798333005e052c3d581d702f2132458447718f6618943fa87711ace2fae2f7864897c700f40894b8f86220ad25bbc167035d2dc60c9814c96a30b244068e7b168f19b43b74a7d858a046a50cc6bf057a0b2415b825106223c4a50bc0cb1b4212bc22884531d4e133c23488df91be368a4f9c0e313ab060405549c9843208ac175484d8d1a2132179c0e103ee07d413889f305d629f44e442ed85da085417940cd8056042c08680cd0cfd09ce40a8766819710640658c2708a6138c27484511d4e01fc22a84cf04e6368423c85610956038450b82d70aa2001c44f8a19168e275250bc561098200f43468159142e04140a58113022e064c0cf8b4982fa0b2250bc1050296044c08b82c505d607d433f87350e6e285a4afc05d0cfd09ce0658c2708a6138c27484511d4e01fc22a84cf082612c401a80e1113e04145a4815902961ae424c8e75045201a4175895f032638b431387b504e62ca25a4cea7083211a423f847d1691227e03787310206010c16b88bd112e) (ReplayFast.packedGroup 6 0x1ccc08e807f01c2236424f84f10c16184447388c10d76189424b806913ad236600c86931971205e087807f023a11a42b084ab0a2a133c022869d089624ac4d2893b01c2143233ac10f0d26105c08e807f08d2120433a87330d461c343df88e7003226ac278467581c2133c6d6892b134a24ec2b0811b89561432087c07f023a011420a84cf08d2046c08786a31182152c224892b134a247c6d18e2c8c0b01cc35f8ec88a430af408b441f820a236208dc07f023a043c33a8c050c0a116c28e85150a42205c35d841f00ce0b2408d8dcd096a18a406f8b06917b1b2433f48178c0a043c33a8733059201fc22d84d709be1da43b58805102e1ad474688f48c0b043c33a8c05023a11a462f851d0f7e248c6d18605117909e613c822e98bf043c33a8c05023a133c23488de980b01fc4368e7a92631fe435f85c08ceb01fc436867491eb107c033811691db23d447c89a7130224b4476844b0cba08ea33ac6751262147a511c6a3059e26bc2b387a8943f01cc35f831104a208ec78482b2935f1a8c16782d312c3313c517493180fe04fc497c6b90e5119d633a851e9247159c2dc4675821e1ccc35187bf11ce01fc08e804508d2386c278841b0ce9239e30886170f4519d634687bf0e661dac15e8dd91026309c35184cf0cfe1b4c18886750206388c4738c4f0cbe28bc22582cf194119d600c80210ace039c19885b90cea193c0ed48e7857a1a8c20a81031c460ae462788f50f46269c2a5892d0891043e03f810f10db116c28f480b8d761f62087c80b10da043c20d807f023a19d4278851e90db11a403f84cf023a21b428f87cf0d7616cc234807f099e0474022869d089624bc4cb88bb1c36124c031815906620bac197480b88d201fc267811d008a1a74638844a821f043c28f46f781be0242087c10f08d201fc267811d008a1a74225892b134a22ac436810511b21bdc234807f099e0474022869d089624b44d388f5094e202a46cc117022a00c40b780e100de12c4049486d808a1a742258c051259202e33e8731057a1ae4249806300ce00bc08081050e970b5c15b410f9c4201fc08e810f0def13c433ac60b18bd043e346846900fe133c25386f70cea1abc249806300ce00bc3b58105021e24c237bc49f0bc2177c3468c270cfe1b4c188832b0962287a21cc2550ff21b8209fc2251b9104763a584e100fe047437b886d087204fa3ffc025029104fe09f874b11b21a4c73886f709c21d2c46c811d10da189409f8693082e1a8c39984ef1bb2205c3248707145e1ae44b082e4827f13843a5811d0dee21b403f813f08731aec3dd8497044a1ca209fc74b0d461ccc46c84170d26274418886f704aa1afc08e84ef09ce01fc26784691d26152c2b68439106e28bc1728145027e239c4d288ff06221dac6ec82bd0fe2202c3ff83530bca0c940b7807502d9239e20a892b11ce31dc224443989c21d2c46c811d0dee21b431286a30e66105c34989d1062213bc6ec8923003210e44d78e9f1446334e3f3881e924721b431286a30e66105c34989d1062219fc0c486c9145e207c1728e9f0bde0c942598cd290db1a8c39987bf0ace379a37bc11d009e1d2c351873311b2105c34989d109c213bc03f8e130e1a0064013884d12461bdc73a86bb0f761f0443684970c4a0894034896d1d2a052c3cb81489d2b06446b383e5145939d63a58e748def1d2c35188d90e66105c34989d1023a1c344918019109a009c709804f09c213bc03f83111d2a1bdc35d87bb0f2e21b424b862500d2288c4b68149033a0c8a37bc74b0d46236439984170d26274408e870d1246138427784170032213434984391bb2202437b824f0c4a19244fe4e958622009c3518733118218943248a231d2a1aec24b806912da042c1914e958d461ea43d182e510820c92491c0190d26105c39987bf1d02159c21c87a9102a200c37b82e50622093c474c32513e1047646c8693082e1d2c270807f099e11a408e892302ae24ac4d2893b11d21aec3dd84971d32019c255843891d31ccc4744923823a2364349874b0e661efc474c2c90ed504763a586a30e66236420b869313a2248c35f807f099e11a408e8157125a269c4748982823b1a8c39984170d26274418880470206105426787bf0ed60af4749854b0ab2112449689a711ea32b415982cf02393a4e35187331bcf1c1c3d1492391b21a4c20b874b0d4613bc03f870d12462054740854f1bce15e41648e469d031a4c39987bf1bb1248e3a586a311b2105c38680190e661a4c4e884ef00fe0c44491854f1bce15e42ed85dd065610e412786f513e1379e00c8693082e1d2c35184e109de230431289af14a1248e35184170e1a006434987330f7e3764378843891b31d2c351873309c213bc273807f099e11a422d87bf1246159c3d188411bce1a1446c84e49bcf1a346ec88130a85248e3a584e100fe133c23480470962379c740868507d6368c48f8923134a265c49589791d07112c732c65d0db5379e27084b100fe011c3a586a3082a133c2348de704aa368c48f8923134a265c49589790896112432e854b1bfe23026f3c07f09c2386c3a5845b0f7e1a8c39984ef09ce133c234868d1cca1a34613845b0f7e1a8c3998c4f05161e8c35c855909263764401881312be17940d08de69d03116c73dc7bf1ceb1ccc7104e659c461daa724c2290456)) (q (ReplayFast.packedGroup 6 0x44a7b9c2530d7e01c43418271030e08e44778e27117e25d405480e11ee3392c3fa86d890271a34409876c9edf025471482389edb3a144554e0b84e2382a7b5c16f116a024a7b4c18101be02a27b3c7f51b3e3d9625584329ec711b46d14f619da638427afc0710d7e3d76129823a9eb71a0c20a8f599df23d5e4ba88d09e4f1a7416b80471e4d3d561d883df07ca05fc6e6864303d5289e0c183e5075d1e861f187a11b72289c15384089ba719542c98dd308993d4e3df876a9a3311bc2688d189ea31a0c12a80350a8a11b425a875708513d3e3e186410b793d3626886a31d3a20dc7a5ce510e253d263e18f478c8a16fa25cc4b909513d167288f4380ee3bd27a0c7c30c8a16f279fc18701513cf62db87970b7d370e01a84b11b860cea79dc643032e03bc0f44b7d84de38925b9c6a3189e309c1458712853f0f845b98b7d053e101a79cc4b51e653cde12785931e6b3c7c3664f3380e21afc04c8e2904753cbe4ce8913075d303e3d9846f09a2303c68b8229045a1f5a607c0e108de134457d8e17181d3cb601e8f298e3210da793c44d1bc23842792c19102913c8e321805e9e4322d449443498d0e00d421589290ba222d44c587550e9e0d241a5809899c30114268846b19c23c7e235833a9e3b1ec47164f199d3a0a0c49c4f138ea2258c4c94f0b9212263a784c04f126d3c1e02284d108d617aa14bc03502e20394258846b067624a445a8093012e01b4038824d04aa36d47288ef4849300f444c843301ce1a0433586970e3212ac2fa87fb1dee05f4124824b052e09b20a3c33d028d3c0e38c84bf08693c062278e790155362e0a98d8a9dff26cc4be4ed38a9a3b4a0d8c5671b1106a60d885d703513be635f84ac9def1afc76a8a1712f13b5635f8ed48eaf17444c5883112f21fec6ce87569de7064479844238846322c2264ef185b2060c09d4eef8bc60272776c6a90ac6117a76bc46b09a23b5a774ce090aca1182773c4af08e231da771c66b0e253b864c289631d0a26e4054886704de3b7641287129db7378422649338b7e16dc3d7854b0ea224cc227498d8516035a499c93313193b6632085be9047208c2e6881a9daf12bc68287fb1a3217cc26185df10413b4e2a585511c121182766c5d50bb615e2764c2771de93b1e14e87129d871a742234ebd8322053275bc8c71cd1265603780df1329275603780df13a907ee0fc81fb022d22a60b788f290db01fc43688a892b7037c0d78185151d22a623484cf12b622a446f851e9c331fec2e048a980fe256c02288a9021e1a1c23484cf1c3239a428f425984b209747414eb5803a24e2741c6a3045e239c1738055041539a62b3806f006a12c419d85eb01c2247c494817f1d0a22d4198814d015a0254172826f049a09c43634e1992b6043c34384690206236c28f495b9152043c343807f08d2133c27384e109620cec48f8929124220c474888b5127a25e44ad83eb098e38640278567066203040c880e50a16025c0e48a669c330fac23480471d05256e234810f0d0e138419d8921127a247c7758929096222a401a807f099e256c027856706620644072850c92b7309c3978415008e040c453806d00e2394477a893904be0c2c70c48a9821e1a1c03f8469099e1a744548045089624b4490833b0a3d22a603f869d021e1a1c23484cf09c222a470d8e490676256c734891e9b2b1cbc15f8d949d2f179439d85429d2b36d403b8e93850224e23a5c1030e9539d615f83e102e239ae77588ff069939a6748854b088d3906022854f0267054c0994e3d8e5e0afc3fd87569c4720dc3e187a29c1b01a407e4d958fee1d424d3c6a30e7221043d149a58cce23e24cbc6bf1c7926560c280aa930f01142a98d94930324cc4be496f85aa22da4adc04f020a0cc40a782eb0345245612a8dc4846309441188b3d0b363092489c9151225242648a890891cb2454472401192b60042471c95b11c524ce4ad89328ccf2604333462d930218b244dc997113525564cb895492cb265c4ca4291934e0a424b1c9a7130d24864d389209203269c4804893934a224a451c96512c5199e4b786668023228c008489b91360042449c893002137f67048de69bd71aa46f3c46500fe24aa19fc33f1c49233674a81a2805b00b446647118be61c426ebc2531bad257e03c895e9af31a746bc495d81be25723aec75d0f85033601680cc9b9337ac3df4817808e205a6c2c69d1b0932b60818cac9b2f1a8c386453f807a14fa05dc415017535d601e8e409943105c6ba41698fda05a2468c6bf11a131de2098ecc8853104c21444278826109a215c4130855108e209842298bf11c46cb4c0d80e637f2227c415089d113620a844c980b01147064449882a1122223c415088d13ae20b84ea909b105c42648c18d4623024f2ce6900fd136603c84d88867105c21943ed882e0fb223ac03d08e910de20b8436886b105c21a49ab9c1239aa232c41908c924ae20c89e488c310642304899882e2262360ce9d0d8109260fb8248849707dc125476580861d92101c1f30405082e0fa820a8953106c25444638832118a22fc41908bd09d60fb827491eb1a9475348e784fe09dc117467584a237fa08ec0630295043e08e810f0cea158428ac07f0a2a236624f8c0d09e1205e08182d70aa604da302c2510c0919d60878675102e147c35184170e1a) (ReplayFast.packedGroup 6 0x3e923a9c5451f0e38b42e887f70f6e262c3a94fcb9f96110c39382971f9a3cb43438f891fa31b34734c04508d613447344f899e5a1a1c2218727052e1a747c44fcf802a039a7e6c4430e4e0a5c7e680351f0e248449e8fcf0d993dc634e82d51ee13f3e25880e109a23a847164fcd9f9604142218727052e00f4781846f01c2134457d80fb1b9a044471687b71a2e1c543ee4fcb888636d412f8e371f0b110c3938297030e3cb43438f849c6f371c1418244852f36d403b8e511dea24e4126825f061638dc7ab804f0d0e036c0c882970d9938de15f872f02060ae47758e3311fe264c71b869d0aa60b5c78e87849c6f38b46e58e248e4f110c3978da70d4a118c22f854b1c1238dc12f82bf0206010403787271dda3cb43a58413006a3bfa393c4430e5e369c352846308be152c7048e3704be004c3938f289c6f040c020801d1b6a1b1c41e8283061638da705c1871c153f2671a813a9d53061c7544fc7820237540824f3b82de05c479d4fc58ab2157c2f24fc3809e01dc1408fc18346036a7dfc0470a9e11327dec10300863e963a58eff802223ea393c545006a1a1c209806f057e1cbc08180431dfe18b44c587550f6e1c9a7d1c72f1da61ecc3a582d71c66264c3c24f878d0e3e1a7b9c46f02ad3dc6343846d1ec2151478b84289eaf041420b803d1e1138de0c382d31c1738dc09d4df59b8e09121bec2bb056e0c2c1be44439bea110c39780711eae0afc188824f0d4a369c22f846301c2152c7048103057223e47758e331c020dfc47f8985136e264c30282351c1638b4613826f0fee0cfe19f83529eaf01c46fa84431eae1a0c3528da708c6004c0208e091ee6040c7d28eed1ee23e8a7d2c4431eae094c6fa84b30d4a118c70481031b4e010400f801308be152c07082d7022605bc6e68097030222ac76f813a9ecb03e45604f5780e237d422186a51b4e118c0708013003e01047048f2d020600d42588fb7115e3dd40494eff8d0e11c446d445382060b4c2294df58d9a1a0c35f8fa51bea1fec77f8983007a389c4ba8f651da920d618c88349beb3e94366825300e2110c3528da708be118c2a58013003e010470481031eae0b5c7b88433022612ac0b78dcd01be37d46c54f718d06104c25a80350a8a229c494842a9eaf110c35284631c12040c3668da700823dcc009825300e23d5c7b884371f6f104c01a889a9f4b1b3435f8fa51306389c7db4fa588863ba408186cd1dda0b5c12986a51b4e117c23180430a96004c00f81131b9a060409d8e5f1ee13ade7048c218d4a118a221c72f082a3adc34184430d3a3be44ba8fa518413eee14580da9dc719a47714fa58d7e1a0c1298fa498433adc35f84150e5e1a0c221869d04a63be44ba88d1007a10cc2558c209f73187c2874f5b8f0e3d6a7dbc2510ff61afc34189750db13dc635f868312f23dc27dac54b029d210e341884291e723cc15c4fb38ace053a7b3c55f0c39110e2218eb71ece1a0c7d9803d1f473e8c12980710d7e3e94712897504de389c11c4fb38d063c7c7d8c8311ef325e4468444388863adc7b38f5711313d6e3e188909eaf19ac12980710d7e1a0c7128f791c95308636f87f51c95110e75b86bf00e2094c7ab823904de12d47b3872f1eb6389472584430d961fd4392803b1ae609a421f8c13184217cc2654f579c4e3d5a221c035096a1a0c20a8e4b0fea1b7c6b9897d12fe110c75c88a70132040c7c94faf820a3eb6160811090871fd44214fab82763ea62a585ba9f4f1fd46c74f6786263adc35f8683082a1cbc0388253047623ac7138a1712ea23447b38fa589661b6a7b3c03d1ece392a7d1c66b086d3e6e0b780969d6f3e8c34e86cd1f363adc796824f00e21a1c01a84b11e3e33844948297116a065c04a828b01ba035a7d1cf9b1e5a3e8603886871f053e7e3d88d949f3b3cb43438f1e9f371b3475b8f2d049e0c4415f86871e3e24a471689091b953e660c280a89e0700f47814d1189a234427cbc8f91bbe113248dc2d312353d562ac841c9d6f3adc7964f35832235da75bcf351eaa1a1c75b869d020a1cbc3668ce11e3e013c71681a3123e1ec41988149132230b62a58c2c9f2b05d40bd85e49f2705bc0734f559d6e3e4c36649138f62209c3c2899d12263d541d64f9385aa1a1c34e872f1e3e247c4c88e2d1c0b1ec47024f91857a0ad27c7c6410b6d3cbe79787809d6f3adc7964f8d926a293c0564e8988de309c7168b731c4a189402284d101c209bc744850a9f170a9407f4eb780e21a1c75b8f829f0f151423684289f07309c5b98e25008a09bc3668f1f09a2038448f8e8501593ade34380351e6a04141898e2d1d6e004c7c3854508da1edc214891f1c4e3e0c11e865d1f1333843664f83806a11b4214892112a638b436686250b52152c7c1814a9f0f04142b3814b02fe3e0c7c2cf070d993e0e7c18e2c9d6f1cbc03886871c5a00d479a81051d6e1edc2a2846d085224a42e888b513161d5415e86cd006a12c4088816f1b9a03940494eb79f0a0114366846b09a23ada7c2ce2d0ace0414027814b1f070644366846b09623c7c072862b12423e0649e85129e6b3cb4023810300e2105401a8687114e24a479a4f7f82060b4c18982ba9efb106402989369dff09543fd8683006a12d42a286df1dfe10aa7bdce2712ea3b527bcc7f51eef09bc4d84f7582de))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c7eb80771ca23bd449c8db706160ff2069c33f082a0a5c34184430e5e00f429888990cd21a5c06987fb09b204147ab8117008a0b3418285bf0b76152c2b3869d0b1a24b422784d10492190a2c6c2bf1d3a1cbc719896312de1d4414187b11c9a1c4a26cc7fb057e1a0c397804709b23f441868cad1dd623fc4c287510f5e16347d48e348b1b3f4474e8e5104aa1c4c6e5883689b33a74397869d0aa61d2c47c8eeb1c66377c4c2899301761d446c287b1104a392c38984d11ca1034e01e85310866226434b868b08863a7414b84d9020a3d5c07381171b9a05d40bd836105820dd471b883d048a007403e827f11ce132406983150a5e06bc2db814905d6159a26cc03d0a6210cc25588990cda19a419f84431d3a0a5c39780470b1a3f4426c8597097a12dc667854b1ca6346472d87130f4608143e482e89a33211c4208d059f2a3a345f14ccf8e5e110c2988899007a10cc19f8047052e12ac2c684d90b2e01bc74e8e4b0fea3f441698103082a1a0c75488cf119625ec3168e331d760adc18582bd15f62d66012811695f73bf441e45979fa20b4c255866d0cd213442cb854b1c4613cc15488f701c22b622cbc2d3008e040c341872f1d52233c4658ddf12f638cc22782b70cba1b5c3fa87450e9a1f0c6a244d98cda19a401e8e9d00ee39441e488670e2624e42a58847106e13cc72984d9097a0c6a2c6c0470cd23a74341872f0d3a154c16b83c90b1a113c26885971c6e392c12687f50f623b143c245978e4e1c84717899b1b0916362a980471d3a24d46ef8e5d13323aa46c282831db914c601e833f08860a5c2c682bf0b2e3d5c2988fd1061a2bec7258fe3131e242412a8dca95f71fec23784d11a32333c431c7e71b6114c602287fb057e3a74341872f0d3a3b4c3d98751130a3a444c88eeb1d92113c3bf896f1c96209414188230fa21c4c6348669014a10d42988b2e8b2f0afc023854f0b2e3f441868cad11f23bac12a8ddf11fe372c7ee45978d3a3e8a2c6c33f0b2e15343518f85007a110c74e829715f634147258fe30fea1edc4c289631d0a26e47f287130e3e2094431858d0c5216447b087dd16b12bee2218f851eae01bc19f85970a9a3f443518045020a00f420b8e9d052e1a0c0fb872f005e219c0258afb0fea1edc7ed898b12823f847708fde9fc311bc26884b31d31165e2cb86a31f0a110c74e82971fc2341472587f50f6e3f8c4c289631d0a26e47f287130e4a209443186291fbd3f9e17389709fcb110c7e8833f1eae011413782771f323f7e7ef80f301a53f8e72587b7052e1fd4082803d0d061cbc7e64d05888601f47c28f57067e0a5c23784d109663414264817b0f553f862218f851eae01bc2cb8fd10d460cfc0228105007a105c74e82970d0607dc397802f0096219c57d87f50f6e3f6c4c28e911d923f7c770c0df030a18a41f28ee09fbf00f42218dcd1ec23ebc163871f1d053e6603780df1f313d86082894a9d93011423784d108912bee7258f4d08de038407c8afa90cf3a7412b8ec88b2f0cfc34e84431f0a3d5c0228105007a0a5c39788670b2d303e18082ea8b2f1ecc34e80451d3a0a0c71b824d181e392c3fa84370cd21c4c412877f1332264c4c88ddf12c626dc22688430b2e218a433c2d51ec226644c989911bbe258c4db8c05089a219c7254fdb820a00f47e6c5210ea1219e3d986830fea209c4218d9b0b2e37341f288669f0b110c19f80470a9e1cbc01e83c91f0a3f4475488cf1bbe3f7408182d3119638cc15d830b1dbe061c20a829700de3f3431680251fb53f767258f4d08de11227e6c6831f993f6e037897b06fe011c74e8683107a24e4126826f015203840438e4b1fa71fd43704f85867e1a747c243c982063a7403b8e511faa24e477a82d306160d7c1b182bb11f638bc09d817f01b6007c088433f88863a7414b872f0d4a369c22f84630a9600740208e091fa60f247768cb1057e1fec71a874b05063c647758e331dea0c2c47f8985136e264c126833e9963104c0818fd51d52233c037881b806a18b21e4c6a508c63824020801d08be152c6d38e9d0a8a3f5c1418f191fa23f54389832105ae1fec72683c9103632c27ebc5450e5e3aa446788cb0ba2258c77388431c953f4e35284631c12010400f801d0026117c2a58da708863a7414b8fd31dda11d444c869702263f5c15f8e3505063bd47ecc2a304d93f5e16b8fd51b9a061c17680df03522a1c07d85309fa71a942318e0900820074009845f0a96369c2218e9d052e3f4c15f87fb1c6a0a0c78c8fd10e260c843d982d71c9a0f246d887d1198138d66568e351d513f4e3528463003a110c7e98fd59b8e3c627e9cda700de1a942318e090206010400f801d08be152c2218e9d052e1a0c39782d3030e3aa446788cb1dbe0dfc71982bb061624e413780a901c2392c7e6c7f51f993f4674e82831c493aa60818ea89f9b1edc46e89851b3605bc6e681530302037c31481d09f970f541ec82cf02fe04ea0adc7fb057e040c341872f12ea25e47e58eeb1d7e32b40ad87509f971fec15f86830e5e25d44bc8eeb1d7e0adc3a882cf0f5e10dc3368a2e9f13001c75c80949f0b3b4c16b8fa31ec20af44cd8e2f1b1615527c1c30308111d4e2358dac8e4f040c4c342979f960afc3938443052e1cbc0378f2d0d0e00d43a98f891f063e147e84fa58206) (ReplayFast.packedGroup 6 0x1dc1fe8fc3009e3b742a58e9d1ca2230477a893901aa036c770835901ba064428983e50a7233b276ec81718f2034c6d7846d196209247b1891f1d220ff40278077106225e449488b5006a12d43428e5107d6035406e80950db6002432e844c87fb3efc023854f0cbe3f4416983fc9963034c6d78c790492205c76981398d3a1cc42368f63123e3a747488eeb089a3efc00580451f8601dc72882d5027224e263cc0d3059236bc63c84610d520dec081846308be004c00f854b0086104c01a806f0522232c099894a98f3034c6d78249082600d46d3806f18f2368c4948eb718f7040c02188a698f309246d3806f01a636bc01a84b51da61a1475b841302060b5c02188a7052224a4465842b0b3e04da1ebce91056324ec286424981a61a3440a82c907ae034c6d7824908da00d43468815102e097c16484130e623b4c34e8c7b008a01bc226892d1bbe0a444cc876f0f5e1e1416a82ad0562371c63c4c7b9b6a3d12605c789113f26644c98ddf1c663b72124c8171b6a07dc069841904921ab63548db88493034c6d78035102a0b242098ed3196201bc3568e090492118a356c73102060b5c356889e849319cc124481781a636bc40b8c0b18f611842368efc9e471a8c17289609dfb3ec46d14c7b81a636bc6058685102e104c3988eb70d3a3be448f8f629817034c164868d102a302c1eb44619c1215d42304c0b9da61cc4605807301a60b246d78413006a3bf4236869d008a11344968ddf0522266476282ad18f63c4e26886cc9dfb205c75b4c0b81a6205434682c918160f5a519ca351466365a770c6290c4a026c00a8f60918b013c17288c49817205c027810501a60b246d787311da636946d3846d18163b144cc89931bbe38cc226800b05760c4c0d1828b01b6005408b4edd85763b5e005844c9d8b1e143da8e2c9ca700540884db18cee0922605c04f020a0b3c16a8c0a9963034c40a868d05920a5c339876c902f034c6d788171962040c0218d189a7f05fc0f34d1980e63edc7bc4cb181a636bc40b81031b4e011c4814afb81a6244e16481149207104c03880350ec63d8a40dc6a30832118c0108d96902f034c34682c9102a0f5c069881502060b246d784130e623b4c16b881700e6010c40d889f8086040c46788f909b204cc15d8dcd06160e0240bc2d71da61cc40698daf1b4e36942368fbf1bbe38b44cc87b50f09165e41c8ba489b3010c0818ea902660fd2221c30b113d0f5e399876c86f71aa414b433f87e20c041eb429780a6118a124c8150d1a03ae164876c81a71cbc2218297067e034c12480eb057e0dec26c8ed70b2e159c7e88e4b061a0f8c3fd868304aa0d3c4818ebf0b761ebc3a84597867e03ac0698297088609241bd84d91dae1fec15f868300de095425a8035102e25bc72585970f6200546ca80e7131605bc4588098902f00d425a806f11f23bac4588f05012a037c7914597852e03ac069833f088609241bd81051d3a0a0c77a852183f63f6226cc7fb057e3a7403b8e511f86013c12a8939061a036c0c884d307c21fac1a7871311fe1a8c775896e86f71a0c1bd8ed70a421a8c26c4521857e1cbc3a58eeb1c9626147cf437b808e040c3fd82bf1d3a1a0c39780771ca2095449c830b057223ec7758e2f11fe26141a787510f5e1364351855305ae205c3d8813b037a3d1a075c29708860dec489833f01a60924290856701d63f440828597003a005403d814b0226373418a81ae8b2f034c14b8443067e0924290837b0ace041443385970226004c01b803b02b20b7c74187c70b75244e2218297067e034c124852106f6159c21180ea8b2f0a5c2218e9d06f61a0c19f80d3049214842b380eb0846392c3fa8035096a01bc0228fd102de373406f8185012622ac75c8e8512fa02a457d826f06c63bd2211c46b09a2237a075ce9d00ee3944027842310ce3bd406a815908d6096c38f80eb05be0b9c117437b9226152c2218249052e0cfc06985210d3a210c341872f19c20dec16a8f8f008a1a7434187f50f62209c3c0899913260dfc2e889631b46165c3a8437b896a041474e8fd51c6e392c00e801500fa1fd43d8815902261c7c16d817b06f61f4c2658d3e92270cfc2218249052e034c290869d108604143418ce11962392c16a869d0d061cbc3fa87b112261e1415e8f1292270b54341869d19c200d425a806f008a105439787f50f621e144cc89931bbe22c43168963089e1d441578115122605bc05280929a2337347b08faf199f0b1c1174cb19d3a3f5471b801502260dd408b48439d3a01dc7288ef5127216361af853186c60452290c4150e5e040c02385211fa20b4c298858d05a6011c081841500de00d47db8011114e22ec47d8929056e368c2cbc2bd087a26542aa458d820632c4754806d1036233a298c6a31d3a1a0c39780771ca23bd449c8713049a0c2c41b84b505761fd456588f88a43011c20a855305ae0ff4658806d004a005401a85211f490ff60818e9d00ee39441e4893900260c2c06d82bb02fe3f22124c0d3067e0a5c12482bf1ea1092619f80d308da151422182970e5e09241fe84231ec617444c588431a22392a211c6a31d3a1a0c03b8e511dea1c4c1268db7106e12d441887f512f21b821fec46d0a8a1a0c34e8ed307fa011425a842287fb3f0c01a8f70849311b474e872f0206011c2a78f271fa2)) (q (ReplayFast.packedGroup 6 0x41474e82830d9a0924290824482db01ec0cf831f049605b21bdc0d30272067437b82911dd21a7439882491b5e104c1bd86f70d991c863d7876a8def04e40ce8ee90d3a03c403780d31b5e00d412484b101c233843a986570d0a24b4613845d1c06024c04a898302de093414184618f563bd214fc44f1bc21dfa0fdcde3089d067639880f100de1bda078c0d3027209246d7846100ee369c4818e9d1ca2369449c8ef5061622a40ce829f020a013c0fd80d501e209b4366429f85aa1cc46d38103057638cc4c987211b090676069824908c2240c6d781391b4e369445482d500ee3a747288ef5049a24e4185846b1816013c06d80d50322067426982a101fe05c42e6822902fa0a7a605c7310206011c2a98f97057522a603b8e9d1ca23bd4126893906161cc47e1810305ae011c2a982bb11f23bac7198ddf11fe264c2268d850f0a11ac7258f3b10b221441a847a191520d422fec19701ad118606981391b5e00d4124841300e20c446d384610f7e14c408180470f42229c5b985fd1252249e3428f1e8f4301c401a84130206011c13e8fb70cc223ac4c145fd849e00d45b98f3b1e7111866d38249049e0c4403880d3027236bc01a84130e6236943d0846b096211842fe89271c5a0b546d2831107c6209c512854b0b76247408587cf08160c8c6634a258e62302a493c04f00e20a2c0d180db01ae005406e8dd1166e02522fec73102060b5c02385fc8f433694398824901a636bc20986cd1c960dee34284b50ff23bda148c7cb1db109f608180471dfe3dfa09cc0d31b5e00d4124841306f611b409c829100de011413e8fd1061a1e8425a82551b46247c49488311d22242c44988b5121225e404a84231c961fe41f18d9f069e112c15680a3014a0eaa3d0c1390522034c6d7837b08da1e8213ec2910272034c6d7837b08da0924493860504fa368a493c0d30f433c4c51942918272034c6d7837b08da092448182911b461afc3b3c91f1c4e260a148c0d31b5e09241bd813912060a44188846d1c5a2dcc1f187670a9624743d0871b0b9a173c206832b198d2476027891c8f4309245b98e2d07c618a438d86cd081a194c6764767849204e45b98e2d07c6309c0698daf06f6240c148804f020a093c351846d0ece0b1449381910292052c3cf87a11d8e1024512492781a636bc1bd846d02720924481824f05221d9c1628b731c5a0f8c0b88629124e102c14f85f119d91d9e6138b731c5a034c346804f020a1ccc1248813124e06440a4814b05be1e5c3d087670de627e2493cb731c5a092438d892692071a8c39980771fa23a7472889391dea1c4c151884109a6036c01186d313a21a541364291808e153c081846d006a104c0388311049e240c4538dd312520a4257dc60d0c99249e1f18629081a33b467586090c9904e60698daf06f611b4769869d02720114226892d1d22248449d8f630d9a12c407084d10a190a4619d86cc82730dec34e8ed30e62034c6d7846d006a09242098291124e3f0c09c830d15f5249e0698daf0826092401a837b08da0a4434e8731062211844938c1105aa249447c8e010ba23cda608c0d306f636bc2098249006a11b4148869d08c2249c16282cb184e1a34127804f03460a2c71680db01ae1ed40138029196230443ad87d90d3e19fa658c2a104c9249e069824906221a7476987311b5e11b44938afb85aa227c7624927984e034c346804f020a3b4c6d7846d03460a2c71680db0f6a009c01489270e2619fc38a884b0e6e206c2bb8d20924f1a34339869f0ed6206e3ec830102910a4634e873102060b5c0238fbf125a38cc14882bb00da01c4185830d1e31118620984b5124d0dee57d846106f6010c354845f0a96034c6d7841300de040c01a862d119e3aa440d8d191fa131e63988fbc95f7369c75b806f0e621bde0698daf006a0924209810305ae010c7d2862d112623e445582bb066e0cd404c84b500de1cc40698daf006a0924209810305ae010c7db862d1f4a22bc47c82bb066e0cd404880e10d990c560c98148852f01bc0b886f684f3389414382788493034c12482c91b5e104c01a8297062a3bb439987bf008a388425a843d0a63159c2dd443d80de040c2984315852e034c6d7803504920b242098731062a1a1425a8afb020a3ba408b80450d3a04545fa8423002a205c45588af13223a1477c88311b463f5416a8995087a392c413878895f701bc08180430a63224c455881702290c5614b806f0a621a7418a453181a60b2440a868d0eda19cc2318013003e045a1b2c3651de90ff603b8dc71d250a5e14b807701a60b2474e8e51127214c477a429781a636bc14b84b50d0a00d412482c900e2094c35f83fd0e661efc3b487f10dbe25f475c87a501310ff614b80d31b5e1a1420987311b4a3d6214bc0d304920b2434688150ede1db43d787bf0f9619cc33e872b1b4a0a5c18a800d00da01c412f8bf1111a0b5441382bb1e1e1e0218ac0d304920b2434688150eda1cac3b787cb0f7e1ebc6d7803508260ff4082811517ea045c0b7817502f6005418a862b08d612c40728093097311747c043158cee0c5425c805c87fb040c02382d70aa6229c4ce87848493034c6d78c79049212d401a8f63125222d41fe8afb102f01bc0b78dcd01be024a1fecc790492034c6d78f63124224f448f8e91096a32c423688170592) (ReplayFast.packedGroup 3 0x34c6d78413006a03c4037813901461efc2988c7b12523bb423584d11b4628ca051c0f101a604e46d782490e62067477480a3061a0b540b6829107c60dec34284b504aa1fe456588f9120a1e8415a437b8272034c6d780f1033a3ba412480a3061a0b54366816d8e621d4c496845d1c663e4420f40a382720674774869d01e2011406981050e6201bc6d780350492104c37b829106f63a74141816d0d9a1a1425a82550ff21484185852f0b7e16dc3d7854b159624144cc87850efe1b844ba897d1d22224c75c844f055a0a5c04a80a3014a0d3c0c9885b173d14be3fc86390c86334c0b880df02fa2e042978a808a43))) (ReplayFast.packedGroup 1 0x147034c6d78413006a04e4078806f01463bb43df80450a62040c31688cf02da06747d48ea8833b3f4468c86cc82db)))
set_option maxRecDepth 524288 in
private def cutA : List (Nat × Nat) := [(3,0x19a059028811802e005),(8,0x32a042009002800c004),(22,0x73037819409304201d80d8044),(25,0xc0056014408002c),(28,9195003972),(30,1089604),(31,11074052164),(36,9195020302),(37,9195020310),(38,9195020358),(39,9059876878),(40,11208286222),(41,9060270094),(42,11208286230),(43,0x1cc0ce0280118088016),(44,11208286278),(45,0xc00560100058016),(46,0x1e60de06e0328134074),(47,0x7003200f2058),(58,10403012622),(59,9328476174),(60,13624238094),(61,10403012650),(62,13624238122),(63,13893181510),(75,0x10c02600b0038010),(77,0x19c08a028008002c00e),(78,0x1bc09f04d00fc02e00f),(79,0x3f81f00e006e8334180080),(81,1687752),(87,0x21c04e017007802000f),(88,43985163075598),(90,0x33c1840a2049024410800e),(91,0xdc06783340a2045),(92,0x4580ee05600f005c024006),(93,0x28c06602b013808e017),(94,0x7003200b0057),(95,96217938927630),(96,0x67827c12200e),(97,0xfe06002b008002c),(98,96217938878478),(99,0x67827c11600e),(100,0x1c009c01f00f004000e),(101,0xcd06502740da051),(102,0x73037819409303a01b0088016),(103,0x6782bc13e00e),(104,0x15c09e048022810c00e),(105,13826064501),(106,0x19c0ae048022810c00e),(107,0xce057027812000e),(108,0xcd05702280d802a),(109,0x19c0ae04f022810c00e),(115,10470064150),(116,79723787190286),(117,0xfc07903900e803c),(118,97316510105614),(119,79719961985038),(121,79723787583520),(122,0xb0048822004200f),(123,0x91044014404200f),(124,0xb004882200a200f),(125,79720029102095),(126,0x160091044014404200f),(127,0xb004882200a2021),(130,1204246),(133,0x6b026c02c00e),(134,14161174550),(135,13893181556),(138,1474716),(141,0x2a00cd0288138090010),(142,0x1ac0c904f0248112016),(153,0x8b01640ac02100b804801e006),(154,0x22c05601b0078030017),(158,0x5b827c126016),(159,0xc9058814408e045),(160,0x7c03c81c80cf06681d00da051),(161,0xf807902d00e8044),(162,0x6b82dc13e016),(163,0x25607203501980c8042),(164,0xb604f024810c016),(165,0xd604f024810c016),(166,0x6b02d813c016),(167,0xd605b024810c016),(168,0x1ac0b604f024810c016),(171,0x28c059027012008e017),(172,0x6b02d810c016),(173,0x5b41cc0c804201d80ea06d02c811007a017),(174,0x27812808c02000f807402c00e),(180,0x1e60de06e0328176093),(185,10537361440),(186,10537361468),(187,3350835),(188,14832345120),(189,14832345148),(190,0xdc04e826807a021),(196,0x1fe0f2072033c1840a2),(197,87421576544278),(198,2761029),(199,87421576790048),(200,87413322072078),(201,87415335419926),(202,0x6f827c040016),(203,87415335419918),(204,0x6f827c04000e),(205,0x6f827c07c020),(206,0x6701d80a004501f004801e006),(207,87421576790038),(208,87421576790030),(209,87415335337998),(210,0x6f827c02c00e),(211,0x6f827c07c016),(212,0x9f01f808402e00f),(213,0x1bc09f04d008402e00f),(214,0x1bc09f04d00fc042017),(215,0x1bc09f04d00fc04200f),(216,0x1f008003b016007c016),(217,0x1c20de06e01640a2021),(218,0x1820b8056820407a021),(219,0x3f816c0ae04f020007c020),(221,0x1ac0b604001d80b003e),(224,0x38018009e04801640a2017),(226,0x3681980c0051027012008e045),(234,0x21e06a01700b005600a),(235,87421711687712),(236,0x60827c13a020),(237,0x70827c13a020),(238,0x60827c122020),(239,0x70827c122020),(240,0x608274122020),(241,0x708274122020),(242,0x70830413a020),(243,0xc004f0270120020),(244,0xe004f0270120020),(245,0xe00600278138020),(246,0x1c00c004f0240078020),(247,0xe00600278120020),(248,0xe00600270120020),(251,1335338),(253,0x7e03b81c80cc056027011c06c006),(257,0xe405a02b014a084),(261,0xe605b02b814e086),(262,0x28008002080f8078020),(263,3383679),(280,0xe006b02240da05902b015407a02b),(283,0x25406d01d00b805802b),(286,0x25406a01f80e805600f),(287,0x1510320144090045),(288,0x3c81cc0e406102ec15a02a),(289,0x5d82bc11602a),(290,0xea05d02b815802a),(291,97318322872362),(292,13826064444),(293,0xea057027413602a),(299,97318389383210),(300,0x7402e015a08803b01b0054016),(301,95118829256746),(302,95118829649962),(303,95115004051498),(304,0x3a01700ad05302200d803c),(305,0x43809c03f015807801e006),(306,0xb0056829007a02b),(307,0x1600ad05201b407a02b),(308,0xb005682900da02b),(309,0xad05201b407a02b),(310,0xb005682900da03d),(313,0x3e01e40e405a01d00d803c),(314,97314027159566),(315,11879702570),(316,0x7503a019c0b805202200ec03e),(317,11879702542),(318,0x39011c08403f015805c014004),(319,11745419306),(320,96211428524046),(321,11744559146),(322,0x6a02700b805802b008003c014006),(323,11745419326),(324,11745419278),(325,11744559118),(326,0x1600af05300fc05600f),(329,0xff05d826807e02b),(331,0x21803d016008401e004),(335,0x7e03c01dc0e406602b013808e006),(344,0x3080510270130090010),(352,12416622652),(353,0x1f80e405c81d00b003c),(354,12416622708),(355,12148056124),(356,12147654716),(357,12148056180),(358,0xb805a82900ea03d),(365,0x5c82dc07c016),(366,0x5c82dc0ec03e),(367,0x5c82dc0ec016),(368,0x5b829c07c016),(369,0x5b829c0ec03e),(370,0x5b81d807c016),(371,0x5b829c0ec016),(372,0xb805b829807e017),(373,0xb805b82980ee03f),(374,0x5b81dc07e017),(375,0xb805b82980ee017),(376,0x1700b705301dc07e017),(377,0x19e0c005d02d813c03e),(378,0x1c20de06681640a2021),(379,0xb805a82b40ea03d),(388,0xf8074030016c0b40580298148088),(394,0x16c09204300f8040016),(395,0x5d826c07c03c),(396,0x7d82ec07c03c),(397,0x3781b80d206502ec07802a),(398,0x7d82ec07802a),(399,0x5d826c07c02a),(400,0x7d82ec07c02a),(401,0xbb04d00fc07a02b),(402,0xfa05d80fc07a02b),(403,0xfa05d826807e03d),(404,0x1f40bb04d00fc07a02b),(405,0xfa05d826807a02b),(406,0xfa05d826807e02b),(407,0x21c09f02700f802c006),(408,0x6b027810c016),(409,0x7c03780f0059028813004200f),(412,0x6082ec13e03e),(413,0x1440320144090045),(414,3350827),(415,0x3f81f20ba05c827807c03c),(418,0xff073037c190046),(420,0x3c01d40e4054026011407a00a),(427,0x6082ec16a03c),(428,0x6082ec15a03c),(429,0x6082ec13a03c),(430,0x7e830417603c),(431,0x5d82d415a03c),(432,0x5d82d413a03c),(433,0x5d82b413a03c),(434,0x3f41d40bb057022807802a),(435,0x7e82ec13a03c),(436,0x6082d415a03c),(437,0x6082d413a03c),(438,0x7e830416a03c),(439,0x6082b413a03c),(440,0x7e830415a03c),(441,0x7e830413a03c),(442,99517413433404),(443,16979959868),(444,0x7e82d413a03c),(446,0x99030015809c03900f006c012),(447,3285263),(448,0x1f80c005d02d013803c),(449,0x1f80c005d02b013803c),(450,0x1f80ba05a02b013803c),(451,0x1f80c005a02b013803c),(452,0x1f40b605180fc07a036),(463,0x1fc0e6072835816c076),(473,0x6082ec16e03e),(474,0xd304901d00b0016),(475,0x3fc1c00bb04800f8040016),(476,0x6082dc15e03e),(477,0x6082dc13e03e),(478,0x7f830416e03e),(479,0x6082bc13e03e),(480,0x7f830415e03e),(481,0x7f830413e03e),(482,0x5d82dc15e03e),(483,0x5d82dc13e03e),(484,0xce04201c80ac03c015005c01c006),(485,0x7f82ec13e03e),(486,0x5b82bc13e03e),(487,0x7f82dc13e03e),(488,0x1840a20450218108016),(489,0x1800ba05b02b813c03e),(490,0x1fc0c005d02d815c03e),(491,0x28e0510270130090010),(492,0x1fc0c005d02b813c03e),(493,0x3f81720ae04f01d807c020),(494,0x1fc0ba05b02b813c03e),(501,7315234830),(502,0x720330190044),(504,0x6082e407c03c),(505,0x6082c407c03c),(506,0x6080f8078020),(507,0x5d810207803b81c80cc03f),(508,0x6082e407c020),(509,0x6082c407c020),(510,0xea01f00f005400e),(511,0x6082e4078020),(512,0x6082c4078020),(513,0x608200078020),(514,0x6082e4100020),(515,0x1820b805800fc07a021),(516,0x1820b8058020407e03d),(517,0x1820b804080fc07a021),(518,0x1820b004080fc07a021),(519,0x1820b8058020407e021),(520,0x1820b8058020407a021),(523,1597508),(524,1597510),(526,0x7903581a6092),(529,0x6d028811c08a00f),(530,0xc0056020008002c),(531,0x288064026012008a004),(532,0x28806402a012008a004),(533,0x28806402a013008a004),(534,0x728334192044),(535,0x66832410a044),(536,0xf806b03340b0050),(537,0x660320108044),(538,0xe40660320108044),(539,0x720320108044),(540,0x2d8081036819009803d),(541,0x51819e077028010802e006),(542,0x5a013008403c00b803c00c004),(545,0x1f80b404e00f007602d),(547,0x28c06602b0138090047),(548,0x28c056027012008e006),(549,0x28c066027012008e006),(550,0x28c06602b012008e006),(551,0x28c06602b013808e006),(552,0x3e015c07802a00fc05600f),(553,0xe406d01f80ac02e00f),(554,0xee06d01f80ac02400f),(555,0x73835c192046),(556,0x6b832410e046),(557,0xc902c814408e045),(558,3219725),(559,0xe606b0338190046),(560,0xea05702b013802a),(561,0xe6067032010c046),(562,0xe606b032010c046),(563,0x6b033810a046),(569,0x64814008c044),(570,0x66016008c044),(571,0x74832408c044),(572,0x64822408c044),(573,0x6481600a0046),(574,0x7483240b0046),(575,0x6482240b0046),(576,0x6481600a0044),(577,0x7483240a0044),(578,0x6482240a0044),(579,0x7483240b0044),(580,0x6482240b0044),(581,0x7483240b0050),(582,0x6482240b0050),(583,0x1e40e6072030814406c),(584,0x5d00f807803a819c0c8054),(585,0x1d00c9044014408e045),(586,0xc905c816408e045),(587,0x1d00c904401640a2047),(588,0x1d00c904401640a2045),(589,0x7c03800b0049),(596,0xea067033019608a),(598,0x30a07203501980c8042),(603,0x66832c0a0044),(604,0x21a0600288130090010),(605,0x66832c0d8044),(606,0x6e83340a0044),(607,0x6681b00a0044),(608,0x6e83340d8044),(609,0x1b80cd06501b40a2045),(610,0xdc06683280a2045),(611,0xcd06501b40a2045),(612,0xdc06683280da051),(613,0xdc06683280da045),(614,0xdc06681b40a2045),(617,0xfa05d827c07e03d),(618,0x1ae0d303b816408e017),(619,13893197904),(620,0x45818205902b00f002e00f),(621,13892190278),(622,0x67814008c00e),(623,14966972496),(624,13892190222),(625,13893197894),(626,0xc80600288138090045),(627,13893197838),(628,14966972486),(629,0xe406e8274108044),(630,13892108302),(631,14966972430),(632,0x1bc0cf065014408e00f),(633,0xe506682c0102051),(634,0xe00600240078020),(638,0x7e830416803c),(641,0x1700a404902100ea020),(643,13691093060),(650,0xcf06683240da00f),(651,0x70833c19a050),(652,13893214288),(653,0x678334122050),(654,0x70833c192050),(655,13893181520),(657,15101190224),(658,13892722768),(659,0x708334192050),(660,13758963792),(661,0x668324122050),(662,0xcc03a81b00b2055),(664,0xf806401d80b0016),(665,15101141072),(666,0x1fe09f04d020004200f),(667,13490069584),(668,15100682320),(669,0x45807e03600c005c02400f),(671,0x6b834c138044),(672,0x19808103e81d40b2055),(673,0x7d03c81bc0dc06b032802c00e),(675,7785291853),(676,16711622812),(682,12080087072),(683,0xe406601d40b2055),(684,0x6b834c0ec058),(685,0x6b834c0b0016),(686,0x6f835c0b0046),(687,0x6f835c0ec058),(688,13691158596),(689,0x6b81d80b0046),(690,0x6b816008c016),(691,0x6b81d80b0016),(692,0x6b834c0ec046),(693,0x6b834c08c016),(694,0x6b834c0ec016),(695,0x6f835c0ec046),(696,0x6f835c08c016),(697,0x6f835c0ec016),(698,0x6b81d808c016),(699,0x1bc0d706901dc0b2047),(700,0x1bc0d7069016408e017),(701,0x1bc0d706901dc0b2017),(702,0x1ae0d203b816408e017),(703,0x18009c04800f804000e),(704,0x1bc0d706901dc08e017),(705,0x28c0cf02b0140090047),(707,63777580646468),(708,0x17403e01d40e406402c815c0aa034),(710,12550774844),(713,0x12a03280e805802b),(715,0x1cc0b604001d80e803e),(718,0xba01f00ea0720320164092034),(721,0x1f40de06e0328138084),(727,0x70835c192058),(728,0x7c83841ae058),(729,0x7c835c192058),(730,0x7c8384192058),(731,0x700358190058),(732,0x7c03801ac058),(733,0x7c0358190058),(734,0xf80700358190058),(735,0x7c0380190058),(736,0xf806d035012008a03d),(744,3285317),(756,0x3e41c20de05c82040b2051),(757,0x32014409c048022807801e006),(766,0x19c0ae04800f804000e),(768,0x33a08003f81e80bc03e),(770,0x12a03680f405600f),(771,0xe00480200078020),(784,0x6b02d810c013),(785,2990417),(790,0x322042009002800c004),(792,0x70837c0b0050),(793,0x70837c100058),(794,0x70837c0b0020),(795,0x70837c0a0020),(796,0x7083740b0050),(797,0x708374100058),(798,0x7083740b0020),(799,0x708374100020),(800,0x7082000b0050),(801,0x7081600a0020),(802,0x7082000b0020),(803,0x7082000a0020),(804,0x1c20de06e02040b2051),(805,0x1fe0fa06f02040ee03f),(806,0x1c20de06e02040b2021),(807,0x1c20de06e02040a2021),(808,0x1c20de04081640a2021),(809,0x1c20dc04081640a2021),(819,0x32207203501980c8042),(824,0xfe07c03ac1ac076),(826,0x5b010206d035013007a02b),(836,15638241396),(837,15638241348),(838,15368880236),(839,12080676886),(840,15369281644),(841,15368880196),(842,15369281652),(843,15369281604),(844,0x1d00e505201d40da045),(848,15638257782),(849,1892470),(850,1892422),(852,15503114310),(853,15503515718),(854,0x3a81840a203b01d00d8046),(864,94569208258602),(865,16846250092),(866,15772246124),(867,0xae056021c0d802a),(870,884816),(871,16846250026),(872,15772246058),(873,0x1e40e606101d00d802a),(881,16980467820),(882,15772262508),(883,0x7e83ac19a06c),(884,0x75833415a06c),(885,16980418668),(886,15369609324),(887,15369347180),(888,16980222060),(889,16979959916),(890,13758734444),(892,0x1f80ea072033015806c),(902,0x1cc0c205101d80e806c),(903,7785259076),(904,0xfd07983801ba07803a01640a204c),(906,1908844),(907,0x45806c02100c005c02400f),(908,15368814660),(909,1450092),(910,1908864),(911,1908816),(912,0xf207202d00f2074),(913,1450112),(914,1450064),(915,0x22c07702380fc02e00f),(916,0xe805802040da051),(921,16308420724),(922,16846315636),(923,16309182580),(924,16846315638),(925,16309182582),(926,0xfa07983480ee075),(927,0x1fa0cd04081d40da051),(928,0x38016c05902880d8042017),(931,0xe106783340a2045),(933,0x13203b81c8068017),(937,0x28c077028811c08a00f),(939,0x14503a81b40c805402600f406802c),(940,0x7e83e41e6074),(941,0x7c83cc16a074),(942,0x3e40ec05802280f4074012),(943,0x7e83e41ca074),(944,0x7e83e416a074),(945,0x28a042009002800c004),(946,0x7602c014002e007),(947,0xa281a807a02b),(948,0xfc07c03c8168074),(949,0xf80790390168074),(950,0xfc0790390168074),(951,0xfc07c0390168074),(952,0x16c0ae04f020007c020),(961,0x2ec07e03c01dc0ac036),(963,0x60820007c03c),(965,0x7f83e41e6076),(966,0x7c83cc1ae076),(967,0x7c83cc16e076),(968,0x7f83e41ae076),(969,0x5140c00510270130090010),(970,0x7c839c1ae076),(971,0x7c835c16e076),(972,0x7f83cc1ae076),(973,0x7f83cc16e076),(974,0x79835c16e076),(975,0x7f835c16e076),(976,0x4f00f804001e80e806a02c),(977,0x1fc0f807903981ac076),(978,1474589),(979,0xfe07c035816c076),(980,0x1f00f2073035816c076),(981,1278091),(982,2597171),(988,0xf205a01d00d803c),(989,0x7c82000ec074),(990,0x7c83a40ec074),(991,0x7c81d80e8058),(992,0x7c82e40ec074),(993,0x7c82000ec058),(994,0x7c82e4100076),(995,0x7c83a40ec058),(996,0x7c82e40ec058),(997,0x7c82000e8058),(998,0x7c82e4100074),(999,0x7c82e40e8058),(1000,0xf904081dc0ea059),(1001,0x1f20e805c02040ee075),(1002,1597596),(1003,0x1f20e805c01dc0ea059),(1004,0x1f20e805c02040ee059),(1005,0x1f20e805c02040ea059),(1006,0x1f20e805a82040b203c),(1022,0xcf04f822c07e021),(1023,0xb604f022c10c016),(1024,0x7e83ec10003c),(1025,0x7e83ec0e806c),(1026,0x7e83ec0e803c),(1027,0xfb03b01b007c03c),(1028,0x7e82000e806c),(1029,0x1f20c905c02040ee059),(1030,0x7e82000e803c),(1031,0x7e82000d803c),(1032,0x7e837410003c),(1033,0xf206e82d00e806c),(1034,0x7e81d00d803c),(1035,0x21809d02600f001e004),(1036,0x1fa0fa06e02040ea06d),(1037,0xf9074027812408604081dc0b2016),(1038,0x1fa0fa06e02040ea03d),(1039,0x1fa0fa06e02040da03d),(1040,0x1fa0fa06e01d40da03d),(1041,0xfd04081d40da03d),(1047,0xe806482140b2051),(1048,3252549),(1049,17114816640),(1050,0x3f01f60f2075020007c03c),(1051,17113809014),(1052,0x7f82000ec03e),(1053,17114587264),(1054,0xea05d02b011402a),(1055,0x7f837c10003e),(1056,17114816630),(1057,4026875918),(1058,17114816574),(1059,17114587254),(1060,0x1d40da05401f80f406c034),(1061,17114587198),(1062,0xdd04201d00d8044),(1063,0x1c20dc06781640a2021),(1073,0x3f41900bb04201d408803d),(1075,97316040572970),(1076,0xea056022807a03b),(1077,0xd605b015003e019),(1078,13893181509),(1079,0x7f83f41c2080),(1080,0x7f83f4182080),(1081,17114800256),(1082,0xc905802440a200f),(1083,0x7f83e4182080),(1084,17114603648),(1085,17114341504),(1086,0x7f8384182080),(1087,16980582528),(1088,0x7e83e41c2080),(1089,0x7e83e4182080),(1090,16980385920),(1091,0x7e8384182080),(1092,16711950464),(1093,16711688320),(1094,0xa204501b007e03b),(1095,15101075584),(1096,0x1fc0fc07c0380180080),(1097,0x30a042009002800c004),(1098,0x7903a81cc0e40660320098048),(1099,0x51c08403b009003800c004),(1100,15302459460),(1101,0x31a042009002800c004),(1102,0xfc07902d00e8044),(1103,0xbb81c80cc056024011c074036),(1104,63777647763529),(1105,3514721),(1106,0x7281b00a204d),(1107,0x332042009002800c004),(1110,0xea03600f005400e),(1112,3285261),(1113,0x5140f007503901900a8034),(1114,3350797),(1115,0x13203a80fc07a036),(1118,0x1f60f207303901840a2),(1119,3318031),(1120,0x6b02000ec074),(1121,3547457),(1122,0x1ac09203b00f802c00e),(1123,0x32014409c04802280fc02e00f),(1124,0x3a016e0b0052022007c016),(1126,0xe005c02c014609f040818002c00e),(1128,0xb601b408a02b),(1129,0xce04301640ae017),(1130,0x12a03680fc05600f),(1131,0x1c00c004800f804000e),(1132,0x19e0cd036814408e00f),(1133,0x1900a2048022805c02400f),(1135,0xda051027012008a00f),(1137,3318049),(1138,3350817),(1139,0x1d00b8057829011002a),(1140,0x7d02b014603f01e80e805802b),(1142,0x133027012008e03a01600ac014006),(1144,0x5140f006002c81580a8048),(1145,0x13204e01c8074012),(1146,14361870350),(1147,0x5b82c407e017),(1150,0x1fc0f806b01d807c016),(1152,3219773),(1156,3350845),(1157,3187007),(1161,10469933116),(1162,0xda04802280f403800a),(1165,0xe404e01f80ac02e00f),(1166,0x6b008002c00e),(1168,3219781),(1169,0xf807001d80b0016),(1170,0x2640b503a01c806c02b),(1171,0x144036814408e045),(1173,0xe606b033810c046),(1175,0xc905802040da051),(1176,0x10206d024011407a02b),(1177,0x7003200f807503901980c8058027011c068006),(1179,0x184092043021005400e),(1180,0xea05d02b811402a),(1184,3285329),(1185,3318097),(1187,0x21c051027007801e006),(1188,0x25406d01f80e805600f),(1189,0xb40490210078020),(1190,0x7c03800f0060028808402000f),(1191,0x1fc0f807303580ec074),(1194,3252569),(1197,0x6f033013409002600fc04200f),(1198,0x16409c036010805c02400f),(1199,0x7503981c80de06e022c0e800e),(1200,0x1f00f207302d80ec03e),(1201,3219829),(1202,3252599),(1203,0x1c20cf06682040b2051),(1204,0x1d00b80580298146088),(1205,2826519),(1206,0x9004500f802c00e),(1207,0x13203b81d407e03d),(1208,0x5b02b814e086),(1209,0x7003300c0051026008402000f),(1211,3219821),(1213,3285357),(1216,2990407),(1217,0x9501a807a02b),(1219,0x4580ee04701f805c02400f),(1220,0x9e04800f8078020),(1222,0xce04f024007c00e),(1224,3187063),(1226,0x21c04e01f808401e006),(1227,0x6240e406d033019008402b),(1231,79723720482849),(1232,0xc681b4090045),(1233,0x5d81c80da03e01e00d802400a),(1234,0x26607203501980c8042),(1235,0x7d83e01ac076),(1236,0xd604f01d807c016),(1237,0xe602c0118088016),(1238,0x3041760b8058027407e021),(1239,0xf807901d806e017),(1240,0x3e01b40d406401700b005600a),(1241,3318085),(1245,0x13808403b8138090047),(1252,0x7482dc0ee03f),(1256,0xf2073039018402a),(1258,0x21c04e010805c01e006),(1262,0x25406a01f80b005600a),(1263,2613555),(1264,0x5d022805400e),(1266,0x678324110059),(1270,0x1f20e805b82040ee075),(1273,0x87014409c02100b803c014006),(1274,0x3e419207703a81640a2045),(1275,0x2dc15e07701f80ac02e00f),(1283,0x1f20c905b81dc0ea059),(1287,0x28c077027012008e006),(1290,0x3f01680ac04e0200078020),(1291,0x31a07203501980c8042),(1292,0x1c009e048020007c020),(1295,0x1b407a03601a00ac02400f),(1297,0xf807901d80b0037),(1298,0x3f01dc0cc056024011c074036),(1299,0x9f02040fc03f01d00d8042017),(1303,0x1fc0f8079039816c076),(1318,80273207689248),(1319,3350799),(1325,80268912721952),(1342,0x5c8270108074),(1405,0x1fe0e106e02040b2021),(1435,2515213),(1436,0x5b010206d032013007a02b),(1437,0x3f81740ae04f00f8078020),(1443,0xfc07c03cc168074),(1444,0x1b80b504e82680e8021),(1445,0x5c82dc124084),(1447,0xea05702b007602a),(1448,0x7c02000e803c),(1452,12080734340),(1464,0xd605b00f8040016),(1465,0xce03b01b007c00e),(1467,0x1bc0bb04f80fc04200f),(1470,0xea06701d807c02f),(1477,14161248388),(1479,0x27813809b049022807c03c),(1490,0x1fc0e605b02000ec074),(1521,10470178884),(1525,0x1fa0e106f02040b2051),(1526,0x39013007a0340158070024004),(1528,0xac03600f805400e),(1530,7785119776),(1534,0xfc07903900ee074033015806c012),(1535,0xac01e00b20560288120042017),(1536,0x33204c0160040014004),(1537,0x28a04c0160040014004),(1538,0x28c06602c814408e00f),(1540,0xe006b02000e8058),(1541,0x1dc0cc04802380e806c017),(1542,0x25406501f80f405600f),(1543,0xf905b82980ee03f),(1552,0x67032010c046),(1555,1925228),(1558,0x5d81ae0b703c01dc0e4066),(1564,0x3c81d40e90648308144076),(1575,17113727038),(1583,0x14403a81640a2045),(1592,0xa381b4090045),(1594,0x5400da0600288138090045),(1595,0x28807502c8130090045),(1596,0x1dc08403400b803c014004),(1597,0x33204200b803c014004),(1605,2679109),(1610,0x7c03800b0057),(1616,0x1c80e106b82100b0044),(1622,0x13201f80f4068017),(1623,0x9901c80d803e01a00a802400e),(1627,0x9901b00ca03e01e80d002400e),(1628,0x720330108044),(1639,0x3a01700b5058029811003c),(1641,0x1fa0dc05d82040da03d),(1647,0x1fe0e106682040b2051),(1648,0xcc064028811c08a00f),(1650,0x66032015009c048023811400c004),(1666,0x3e81bc0dc069032808803c),(1672,0x7402c014c08804200f0040016),(1676,0xda045015804801e006),(1683,0xe00600278078020),(1690,0x2c813809004700b8048014004),(1695,0xc004e024004001f),(1715,0x3041700b004f820402c00e),(1721,0x7c03681a8090045),(1722,0xe403b815c088017),(1723,0xe004f0200078020),(1724,0x1dc0d406402c8138090047),(1725,0x3c81d40e6072035819c046),(1726,2679091),(1727,0xdc06783340da051),(1728,0x28e042009002800c004),(1729,0x2c205801c0080032016),(1730,0x17603f01dc08e017),(1731,0x1fc0ea073033415c050),(1732,0x1f00d604001d807c016),(1733,0x4580b205601b008402e00f),(1734,0x5b010207603681a809802c),(1735,0x2d807c03681a80a2045),(1736,0xa203240ea0640280118084004),(1737,0xea056026c07802a),(1738,0x2e808103c01d40c803d),(1739,0xc205101d80e806c),(1740,0x5d80fc07703a816406c017),(1741,0x17404e02480f807803a81c80c8044),(1742,0x2d807c03981b409802c),(1743,0x2d807c036819c09802c),(1744,0x64816008c044),(1745,0xa201b4090045),(1746,0x6401dc0ce00e),(1747,13422346254),(1748,0x28c0c903b814008800f),(1749,15302492228),(1750,0x28c077028812008e00f),(1751,13422723140),(1752,0x7581d00d803c),(1753,0x22c05601b007802e00b),(1754,15771467818),(1755,0x2880ad024011407802a),(1756,0x3a81cc0c205101d80e806c),(1757,0x5b01fa06d035019009802c),(1758,0x4300da04c01e8070014004),(1759,0x1380900400140078020),(1760,0xb805b82240ee03f),(1761,0x1900a204802280b003800a),(1762,0xda04802280b003800a),(1763,0x5d80f807802a),(1764,0x5d81f207402c015807e036),(1765,0x9e02040ea03f01e80e806802c),(1766,10536583200),(1767,0x4380a204e017003c014006),(1770,0x26407201f80e802e012),(1771,0xe406d01f80d8056012),(1772,0xfc07c03c81c8074),(1773,0x1fc0c005b02b813c03e),(1774,0xc9044014408e045),(1775,3285319),(1776,3072327),(1778,1278087),(1779,0x73035810c046),(1780,2761031),(1781,0x6b02180ec046),(1782,79723720482831),(1783,0x28e0600288138098048),(1784,0x3301800a204e026012008e006),(1785,1105949),(1786,0x1d40ae05600f807802a),(1787,0x43813e04e008003c014006),(1788,0x60820007c020),(1789,0x3f41bc0d206502680e806c),(1790,0x73035808c016),(1791,0x5b010206d035013007a02c),(1792,3285291),(1793,3219755),(1794,0xbb02040ee075039019807e036),(1795,0xac02040ee05902b01500a2048),(1796,9060270102),(1797,0x7202b00fc07403600b804801e006),(1798,0x1920b0048814404200f),(1799,0x13203280fc07a017),(1800,0x5d80ee07503301640ac036),(1801,80822024437868),(1802,2449679),(1803,0xad04882200a200f),(1804,0xea06d035012008a03d),(1805,0xc9053814408e045),(1806,0xb705a829807e017),(1807,0x4300a204c016003c014004),(1808,0xf807901d00d803c),(1809,0x1e40e606b02000ec058),(1810,0xea06702b80ec03e),(1811,3186987),(1812,2449677),(1813,0x1ac0ce05b02b80ec03e),(1814,1048684),(1815,3318039),(1816,0x1cc0ce03b815c088017),(1817,3219763),(1818,0x15807e03d01a005c01e006),(1819,0xea05600f807802a),(1820,0x13203b80e806c005),(1821,0x28c0e703b0138090006),(1822,0x2e807503681900a803d),(1823,0x6240ee07503681a80cc042),(1824,0x4580b2047010805c02400f),(1825,0x43819e01e008003c014006),(1826,0x1c20cd04081b40b2051),(1827,0xfc072034c168074),(1828,0xc905c814408e045),(1829,1048656),(1830,17113808958),(1831,0xea07302880e6044),(1832,11744395278),(1833,98966516678795),(1834,0x1ca0b80580298110044),(1835,0x4f018207c01e80e806802c),(1836,0x7f83f012007c03c01d80ac010),(1837,0x1fc0f2073035816c076),(1838,3350807),(1839,3252503),(1840,2285839),(1841,0x13203a80f4056005),(1842,0x2d806d033819009802c),(1843,10470121604),(1844,0x7603601900b0051023811402c00f),(1845,0x4cc08003d01d00d005801c),(1846,0x21809d0368130040010),(1847,0x5d00f807803a81c80c803d),(1848,0xe404001d80e803c),(1849,0x8003b01d00d8044),(1850,0x4cc0ea03f01e80e8058021),(1851,3252551),(1852,2679055),(1853,0x7603a01b00b003c),(1854,0x3e41c00a303b818006c017),(1855,0x3fc1c00a303c01d80c0036),(1856,0xfc03b01d00b0044),(1857,0x7402e01600a404401d8054016),(1858,3186959),(1859,2760975),(1860,0xce03b01b00b2051026011c07c00a),(1861,2679063),(1862,0xfa06f0370194093),(1863,0x51c0c00510270130090010),(1864,3187015),(1866,0xba03600f805400e),(1867,0xfa06f03701ac0ca04d01d802c00e),(1868,0x5401020590288138098048),(1869,0x45c09c01e008003c014006),(1870,1925162),(1871,0x1f00f2072037419a074),(1872,0xa802040b2051027013008e010),(1873,0x1c20de06682040b2051),(1874,0x6f81d808c00e),(1875,0x73035808c00e),(1876,0x22c05601f805c01e006),(1877,0xfe07303341960ae),(1878,2990379),(1879,0x25606d035019009802c),(1880,0x1b40c804c01700b0056005),(1881,0x13203a80fc07a005),(1882,0xea05d02b810e02a),(1883,0x67032008c016),(1884,3318029),(1885,0x26407201f80e802e005),(1886,0xd605b008002c00e),(1887,3252597),(1888,0x2ec07803b81980ac036),(1889,0x28c07702b0138090047),(1891,0xfe075039819c0b1),(1892,0x28c05902b014408e00f),(1893,0x5d80fc07703a81980b2056),(1894,0xfb06b816408e017),(1895,10470088836),(1896,0xac02040f005902b0120042017),(1898,0x5b00f806d032013007a02b),(1899,0x28c06602b012008e013),(1901,0x2ee06602b012008e006),(1903,3186967),(1905,0x7f039419c0ae),(1906,0x5d016a07803a81c80c8054),(1907,0x28807503681640a2045),(1909,3186995),(1910,0xce06401d80b0046),(1911,0x1f60de04f80fc02e00f),(1912,0x8b01dc0ac03f010805c024006),(1913,0x33812008a043008002c00e),(1914,0xea05702b011402a),(1916,0x6140e406d033019008402b),(1917,2990387),(1918,59928216117291),(1920,0x6602b013808e01e008003c014006),(1921,0x6401b00a0044),(1922,0xc201f00f0075036813006802c),(1923,0xc8051023811403c00f),(1924,0x18409204200a802c00e),(1925,3055933),(1926,3252531),(1928,0x25406d01e80e8056005),(1930,0xee06d01e80d8056005),(1931,3072325),(1932,0x5d022807c02a),(1933,0x4cc0f807803a81c80c8034),(1934,66528440393836),(1935,0x144032014408e045),(1936,2662669),(1937,0xf807901d807c016),(1938,0x16c092043008002c00e),(1940,0x6402100d8044),(1941,0x5140f807803a81c80c8054),(1942,13422657604),(1943,0xfc07803b81c80cc04001f80e806c01e),(1944,0x19c09e048022810c00e),(1945,0x1b409803a01600ac038004),(1946,0x1c008001e008002c00e),(1950,0xe006402dc0ec058),(1951,0x8700fc05c017008003c014006),(1952,0x1ac0c804001d80b0020),(1953,0xea05702b005400e),(1954,0x7502b005400e),(1956,0xc804001d80b0020),(1957,0x1fc0ea073033805400e),(1958,0x338100076028813c08e02a),(1959,0x1ac0c804001d80b0050),(1961,0x1e40e405a01d80e8058),(1962,0xf206982480ec058),(1963,37386214096910),(1965,0x7f03f01c008003b016007c03c),(1966,0x25406d03500e805600a),(1967,0x9501b407402b),(1968,0xb404200f0040016),(1969,0x144036816408e045),(1970,0xce05802b811005102700b802000f),(1971,0x3f81c00df06702780ec058),(1972,0x43805c02100b803c014006),(1973,0x33209d0260040014004),(1974,2220301),(1975,0x35013005c02c0158040014004),(1977,0x28c059028813808e017),(1978,9798975517),(1979,0x5781f00da06a03200b005600a),(1981,0x4ac0f806d032013007a02b),(1982,0x92042011805400e),(1983,0x13203900fc056017),(1985,0x1820b5058020407e03d),(1987,0x28807502c811c08a004),(1988,0x32a0cd02c8144098046016005c02000a),(1989,0xc104882200a2021),(1990,0x51c09c02e008003c014006),(1993,8858607638),(1994,0x1f40de069032813a03c),(1996,0x21c03f017008401e006),(1997,0x10c04e8130058010),(1998,0x2880c803a81b00a2047),(2000,0x6701d80ea06c023811407c02b),(2002,0x3b81c808403400b802800c004),(2003,0x5b010207503681a80a2045),(2005,0x11607c03200b003600f005c024006),(2006,0xb904e024810803c),(2007,0xb904e0210078016),(2009,0x16c09204301d80b0016),(2010,0xb604902180ae016),(2011,0x18d0228048014006),(2012,0x2a00e10288138098010),(2013,0x19c09e045021807c00e),(2015,0x28c06602c812008e017),(2016,0x33815c08a04300f802c00e),(2017,0xce01f00a802c00e),(2018,0x3e81b80d706502680ec058),(2019,0x13204981c807e03a),(2021,0x22c0fe06002e815c05601f005c024006),(2022,0xba024810807c03c01d40e4064),(2023,10470121494),(2024,0x6701d807c02a),(2025,0x5b0102075036819009802c),(2026,75870463557674),(2035,0xae05382180ec016)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem fstOK : fits4 (runProg 6 (evenMask 217) (s529996,get4 s529996 0) fstP).1 cutA = true := by rfl
set_option maxRecDepth 524288 in
private def nextS : Store4 := carry4 6 s529996 cutA
set_option maxRecDepth 524288 in
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc3df87c30e7e1ca461381cb1482290c35184890e3219fc07c878b164d073e35d87bf0f861cfc394892d1242072c315830708d22dcc2048919039d123e0c8848e923311a4297c6870675073e5b98dcd1649072e35d87af08d2133c087807f10da12240e581cf0a5e0c1c48c87c30e7e10245408c4f008e2c9c39482bf0206112449680f91c66258c65b8d9492330c1c3e9888a8a5f073c0e5807f021e133c2d984690a5e1f0c34e84471bbe26643e1869d0e5a1ebc3bf8785059e24641ca8ec116e12466716887f0ff633f2297c1cf10da01fc08784cf0b661aec234873f0fee246434e84471bbe266429788250e5235ac38c8c149233043c39f81cb10da12242da85b3145224640bf8a2103d528a60e585b503e22886087873f0d761ca40e7807f021e16d42d986bb0e0e28820e7c1cb0b6a073c06e84f5039e03740e5807f021e100c3838b26839f072c436848900fe043c26785b50b6611a40e7873f14520fd45678b24891f1f4c3518417029a0b9c3c78e55045e1ca40f9848e964b045401e8be301ce0af4080804705a61cbc15b8d7d08912b3e1b581e106e62b3c58d874d164928a627a891902fe349a48cc91910b6228c3838bda92332ef4451c0f90181073e3d787c308061a7439684471bbe26643c2877f0b862d4c41581cf15e120ae167817f024e05322e1c5ff072a083448b8919041e228c41585c30c5d073e5de81d7007a0b5c07341cb8b6628a431581cb039e222c5a94a2990da12242d98a2914da3e2c5a981c318522cd2514c86d091216cc0df81cd14523e2c5de8c2981f60302514c1cd0c5628a25c3cdcd145728ac27f81cb16bd28ae3158a6d039a28a64458af094431a8c613862b0fee35ac2fb881d0e721f9c72d8a2110da124c38980690dd607bc1e683e3145628a433f4a218d46309c20b871913a219fc1888a20964f1aec2d9873f0e5211a41838b27170e1cfc3158dcd10da1aec18387d308123e847e84b878e322e1c60ac6f11b552e1e6138b870df20dbc17b87f7057e321a5c3cc270c5612ac37a8b871712011426880e107ae11225c4cf451b992e1e615885318512c9e60a8b8710a62c9c5c485051a721bd40448c2a970f2c945c385051a6e1bd40448c28982b1bc43758dab10da12c469684ff16091cfe31585b50b661aec3d782230fa61c6c3fa82a3053a0a9c15481f11cb235ac411900506ce1b24259873f048a094c60a4d6b9ad6216c67e4e598fea210438390051cb213fc6a550058bee20624ddc03d1375400e0fb802f09461322800c0771ca203527ffc7af0ede1dac40687b50e653ff60a98ffb93062fd27fcc10302753fde234846d1b5d3fd62a5854d1fb115d62ba8dea9fe70b940a44f8d9d9213440228f8c90231a740fd45f9902217e27f8c16f06a53fbe77589850ea9075633f89d103aa309a3d4c6a30f513fb62f084f09f9301fc7e44feb8ae23f627f4c54b0aa2153c6f54fe580863aa27f1c2711fc1075635f827100e607541314fe180e608e27efcddf133236127eecc4f109615ea7ddc025003e3eea50fc2bf143d3b0616b8ec09fb71afc71f4fd98d4a379a7ebc69d1b5a111c2678f96895b105434e84ac9eff1aa47534e218206229a508c25f1de9200e7e486a9006a104c6138b730d9a38b46bd8c7b096203842b189450c4a144a1c4c86d1f921ccc20c86a90da61a3418982d310060e246cb81f51fae2842401cc271af50e2639984190d521b4c34683891b721b0c192881501d50e26234886d1f920b4c39984190d521b4c33c802b00320e243c8880311d620c478686cd1efe0cea401c31300e21c4c1378235022e044c1278360871307d43468dd90ed638844018e1d07113f5e3cb8e1d0ed53dfe32c8f7e9f931aa42ba8e091255373e0378dce9f8322340b64a178e5e285a1bdc37b0cfd3ef66da8dc704be20f27d8c65b11253ea60568fa3913622ea7cfc25f04893e5e027828b1f8108de13782371ca13e463518e229f1f18542bd4f85854209b23a5c7310e9517f606e80e50bf9240e01289029f0300840118d969ef311ac2254f718fe23dbe47f83529eb303fc06a47578d0612d412a87570855382e02781911c153d4641287889e8b09341278f449e9f07ac05f81f099cb11ac6724f4b849a093c5f84f4786160c3c4f04f3b861e01c476c4051851201444b84f3988da3efa79bc54b1c453c86790842a9e4f176c3254f138e5a209c702852f059e0b642a58ebc9e23159c7a74f0f8322036a014c0270052365a77fce511d3a3bd24d2c73106261afc4d28ed29def3bac15c4ee98caa1b6a770c8271dbb1ed43c14ed98d7e08ea769c73105aa0aea762c30b0626278603b89e09d2712cc04b4b37966e0aea4efc9df057530b60a58c2d029128ce01c8a33173e0a6c07f4e0b80ee394406d4de38d260fb26e9c5f1036537464bb86da9a4301c412989b09963094c6584ced91560252675c16f0131331e0b781ea996301c47b74c1180ee3f525cfc013002a036a5c0c0711597224c455809095030b942b38b709467004c00a8f30931b205474049038a96052a1bec73105ae0df2454c8a50def12ac25884348a5f1ec4396877e852336bc236846b0f7e0a42290c1971319107e342897512f2389c4188f11084d102e205822308190dee36785e48523190c2df416d8206010c70541399d3a3d2a078c2d71815) (ReplayFast.packedGroup 6 0x1ca43ec87db1b2d020e3ed88888103023c35d80810112125c03481cb068213fc04141cb811e1aec044849700d202043128627021e020c28281e1093e0d0c439888b039607bc67b861909e2235c067839918b90d0e2cd860710fe222c5b38b530ff60d0c37a8b3c8113022403f808f01020d065af859b1a85022604080a5011107865ad859b1a61072e5b4859b1ab5022604784f709fe020c35d808f0c4a189c044859b16b621fc44581cb16ce2d4c1b487d717ea0d041a18b45167a0b2c0f04369860a1f343a68b4481131aec04786250c4e34c45b1887f1116356467b81cb01121f5c503854910d6075c5eb408997ea02241a18c2303c33e1437a41cb9bda3dfa044c2cb17ea0d04641408394da166c58d4081811e1aec0e5849700d22c84070808f0d76072c24b80691642039404786bb0396125c0348b2100ce355c52981e1170a07c40f48081010602240c88197184a044c08a804702020af41b4801105a60c3447d82b283c3023c35d849700d208a45b2846903c2351c08787db123a37340ab892d1c660f245ec81ef105622dc6fc43c9832e08c616988b683c3023c35d849700d22c84031845b099e13e42908d33085a17d40f080d501ae01e40ec84c919f213d41f18e2c83c314841148a5114aa1bfc72887090e0a19fc0f081d919f213d41f182311c5907860f78f310c3a222c03c80750fb601720e5c1cb08f23f6402980e103c1072e04786bb093202960268fd8811f1aec2d985b5011e072c6d0847f00fe351c47a8fd908ce007400f80591c120294630829d0dfe0f243e4822f022e07e4163810310d21d721e4c117060a0b5c1778cb2814b02940f0cded1641072e2d985b5011e078459081cb06af01a44cf41e181ca072e2d985b5011e355c35d87af08d2072c26784d107920c1c44581e11642148427c81cf1a661efc153872908121bc47628d6319ba1d341ab8c8483c32d9403481dd03c2124c5ec882b196624745f18de5004a3eec06d848f85120ba21e4c1cb0b6611a41e484d1099e2c9a1e4c08f0b6616d467c81cb09a2133c35d83c9092601a40f8852107c637321e4c08f0b6616d40e584d1099e1aec3d7846907921efc34981cf11ae065c14580dd01da2e7c65c84ab0e5212e459a43c9839613442da85b3011e2d9435d87af08d2123c0e787d3032e0c041e4448f811e16cc2da8cf90396134426786bb091e1ca415183eb1849123e3518a5114aa309c38c8b730cfe1e2c3c78d65072a32ca0e5c08f0b6a16cc35d84691a8e043c436848903950f26659882b17b1072e6a38a5114aa2d9438186fd0e161c1c6308d650792072c18382a70fa61ca438c867f0f1e32cc41583a517b207740cb80e116410f2652987c310fe38b434e8d63088e24b47488e3f12761b5428441cb8e1631843838d6519f20e6437e88551ac6072c59082a911461ca40f583d90de60d9c6f68f451849072e06e80e111ad023e2da85b30d7611a40e5808f079228ac247822500c601a424481f1170e1cfc6788b110b861414394885f1a5a1bc46a5473f89a213fc27b88d715e20f8c7a387cb1c5a2c94800448f94560f2404781cb0b6a16cc247873f09a213fc07688d703e22bc45c383e30e451cfe24786bb0792124c20b8a2b011e072c2d98469148233c42e1885f14861cfc6a586fb0e021a4c3ac867e891f1aec1e484931456023c0e585b308d2123c67889190b87170c3e5491999e21ca442f8719182a352a2e1c7af0f8621cc43f8e2d0d3a1cb46a68d4b088e1fec6ef85c313321e12247c6bb0792124c515808f039616d42d9846909ee13fc26887af164e1ca4247891908ba2cd40e7872f0f7d246632f892d132611340208047032205340a582cf1f761cbc6e4448f89a22c9c3d78b7b125a232c56787bf0f92246424781031d8a0b4c023813b057611340bf8eeb0caa07ac4c28d951b992dee26884f7164e1ca427f87af1c66117459a81cf0f7e1f2424781031d8a375259acc27032e07ac0b78b89012d2c9e20a87af0f961f0c716872d0d3a1a0c567899713c2382c18580f0959f1a744968993089a1e1402382cf1d7928ae0e585b30c5628ac034872301fd0f260e585b308fe0f2456788f5164e2cd427f82d71bda2b6a59ac2d7194d2c9e7048158964b1a1c3fd841f1da92b3e1e485b306023f6402c82ef1c11290e6a6885b19e10f262d98f7f0f7e3f246d084691451023e0e585b30d7611a40478da108fe0f247e487bf1efe28a63438a218206236a1e4c88b060e1f4c7ec86a508ce007c02c82a7045e1ca434a8c271af61d6c08b408f91160a9c35d8307011e1f4c0e585b308d20f242688dad1bbe266451082d51b9128863158a21059e0b5c5b84a218c560fd418387d30f5e329c3c183b310a633646a587290ec21bcc640833518390f2635d808f0c56072c2d987af08d2073c290819700d207847dd849317c5073e34e8827039e06440a682cf1d8a28920e7c69d008e0b642268de10f05023e18381cb0b661aec3df87c30c561cfc0e784d109fe24642048acf011e124c034811506ae3b14575408f8d7616cc0e587bf0f861cfc0e784d1123213fc31583070912123c397804708122b3c20a803d1d8a0f2408a807106d20d5c13e8b7b011e2fda48cc72916e5123e315848e839f1f0c31585b308d2073c2248047008a24720e7c7bf125a248448c81cf0d76)) (q (ReplayFast.packedGroup 6 0x1ebc234849708ae04cc19a87bb0f1a1f043cb85690c4a3a8c13089d10ac212ac35f82531b1a25d44bc8e2712aa3ff42d542618ac212ec01686d304c2227408c81731bf5098616582c9049e09841698c2704f1098650d826117e50cd62b086930af60b5c2e485d90e6e132436981030e620cd47238bfd0592249432e85c2866b202437386250c9239f433f41338112158404780070102031435d882f0792020c23485c70ba61854304856f099204cc06e80e11e62009403b81030e6215842558bf5022e07a415e816f17d904ce09981d18c4a38b2099c2d70ac212ac5fa81030e62144c49d893d1dd611743a582bb066a0cdc04b40c58112020c040808f0d761ebc234862701ca031427b815317fe255c4ac89411162239409986090cf212642b084ab0a2504ce0a980e50c4e1aec41781330b9215ec3dd86510cf2126436a869309d62cca099c13302a6039431386bb0366074424c867980d229ba099c6bb105e0a541e484970af201a4084813283a31584255815301ca189c35d83c908ae001c33c86d501260744038817f03060a0406d46d582de05c448946798ac212ac34980e500da01e44af8093099205c46d844f7818a023c04484f7010117e603c807512be179426486c289ef0a5408286bb105e3c2431383c9022613dc6e9813300d203fc24c82a10d2613ac08b82c9049e0c440be816317f113de08285c70bae05f41a1c2c9022d04ce08980e50c4e13dc6e984b113ae2c1c01785f506850316072808f0c4e022435d882f052a02041e487af08d203ec062845b096204cc08285710226045c6e982c913ae2c1c01785f502c205f2062c089011e020c04087af08d204cc07d85f90ae2182406245f98d7620bc07d8105052a0f2427bc69301ca189c089811709d6374c16489d702fa0584017413397fe040c02189511dbe04ca062c4d101890fa62e385d3098509863748db883db1cbc081873e82ab100c0f640c7845e0984163820281131aec047882f010202244fa87d10fae281c063830502aa0fa4250857b0c120b5c15f8c7318de166c5a044a18212045a1f4c08f01121aec3eb882f060a1a3a168c26d0966095455541558d760c14417868f02aa18240d9857b1b9a2e2a0aac2d70e8237346bb8b8b1f1d022635d808f105e020c04087af0f1a1e5c3ca8791011213dc25087c502aa189c16886d50cf207d40f983e9080613d40348ec7045d0fa60f9802b059a045a168c62707d217e4340872f02060b4415f83110e320ae43fd8f1a8bf319ac417840309ea37346bb872f020601a430a84990e3210b40898025095217e440088350e7f0b4c6eb43e98c4e20bc1f4866b0c4e1c64216869709661d6439f8d77057e0b346368ba3024e2d0a39fc6150e7e1e2c15f82cd18fa166c5a1478b90021d7618e87ee8e7f1cfc2fc475980fa12a239fc7fb057e0b3463f811502f220822fccdcd022617e474646d5811e02043ca878d052a19fc74e84f7011e055431384a101021e5404482950f1a19fc36a840309ea01a46e6840309ea040c3978ded01920b4c6eb8e2c8dab040c15f872f0d7a17a474e460384aa1b622f4c3110572170e47c8e0113050fa624c80690c0e0b4634385450e5e0afc3aa898b0ba2317a14ac41908b6105a0aac08f01021e5c04484f701061e44250887f1116055439787c51c5a1c8c2e182d1052a0b4c3a08cbf1b9a325c1cc8391187605b47a742d18bd2354214ac7f305290556168815516990a5614a882907d22dba14ac9b511860a545aa83e982a613d46e6806901f2032214ac20d07d2054c1478295167e29bc706828a8bd32db465e8d711a02054c1698603041a20b410789168b870afc3fd8cbd19120b4c17b8fd104a230ba250c0810f2a1e3435d808f105e1f6c1118229060a125c24c84190ade045c0158503197219fc25087290059140e3948718818f0874111854909d605ec2fb80c689ef020404786bb0c1222242f487da88b317c408943c988b2018c24b43698a8a23c463b40cf8a8a23c462f40c7885a1c6425987fb04aa09b460c408981021e443cb86bb011e20bc7e48573020a125c22d822900c601a420b87db029202240898dd303b502260bf8089008a3b242688935149e251a062c62701c62c4a044c1910346189c04480c501ca2b7456283a5165902260178a1b14ba0e544458a2c8107020404786bb0f5e11a4087807f10da125c20b821f0452018c03387d70f2e1e44041808906d204140a480c7019e06440d1802f0c4e286c52e83a514190da630884cf02ae15e4748810912a22ffc2814089882e184426780451d9213c449a8e910bb2129c24f8a4f12a215e40828149005e05fc33781f70aae098c2d486270325020e35d8083011d020604786bb01020224041c10f00fe125c1148082814b374c0894089811e1aec0448069092e37b447a4089811e1aec044849908b602921a1c0790989072e2f684c88113072c0448081011e3f6447a8e0901c229b40a9834303b6373454a882b014e061c56d8ac3078a0a0c1888aea8687022423383419d9e3f620e5c0891622038447a40898396290404786bb092e08a41128417011202020f0c7291b2d072e0e5808f0d76125c0318229082e020426884f903c2020c44487d91d46183c7988e45005107861148225147602220e5c08f0d76125c1148225082e02044e980899112) (ReplayFast.packedGroup 6 0x1d34322478b9c6624341d7474d8f96369c38b81850e7e01bc08182d313e622ec72f8faa8987034c3e586410c8a187c261868d10121dbc6ec82bd05921cac39982d5061a0ad447c894107a1130e32086450c3e0f4430f86450c82000c257868501a624ec49f8e911062109c000874d1c76130a3a6ca0f06f5130e39986e71e6e1122001c4af0d0a038c0c2850b127624fc7428831084e000400180aa87a30394258850a81a70f44320863b01a6115e1cb8f2c81a70f4422b80a309ce369c06986410c7611ac71684af0986223c6744531859e0b4c16a804f0ace056222bc6450c82115c06983d10c3e14c23a0c18502e226540e9837f11c114c639f853113291cfe02280430e2f1a941e4453180de061407188bb1d0a3c3472f8e7711ba074c0b787170a963f942b28531008a1a747804717822a0af42dd873f0a62039c009803d0ea63f62298c7c30a6113960398fa888af0f441cd40d387a2034c1cdc4cf01450d96311850e838f13c435289aa81a719141f081c7101e1a0c43783d10c8218ec25980d3072e0e241b281bd07362d721cbc0d31afe0e3a1b2c64109661914072838906ca3c1c07d8457151d0d966d3846b15f203045e3424993c23a747288364838f19141e886330c8218ec30f81c70492028c2738e2d0d0613241c7846b09c90e3e01e8432846b0e5c1c7823484930f84124438b882a1a7471f4249830a038c07d838b035e1784278824887172a44278849f151e0e0e2598e2c838f19141f086410d4a0dec22b80e3030a0f2402189d501f622ec54d8f0d1cbe1d0454281c707060d84544838b0e5e040c15b438387c20f7c1c1830b0e5e0b4c15a41c7830a0f841ba835f14ea2a240e3838b02061c5a3a0c74d15251cfe3a587c28df31a0438c846b09621e4c78f46e78ac63dfa36ac4b11b411b16334866d0f4516ae027815889ab042c74b43d18b6a16bc23486330c82191431d84d510f216ac47a83d10daa21b437388f50d8a013c0a7814b0ffa1b1420b803d005e045c0fa82c105d51ba625585088dab23d436a86e9020a013c47a8e1b1c920bac0a746e988d21b9a36ac8f508d21b54373c1030b851b5623488f50d8a122434e8415009e053c16786e71c5a039439684b30daa375a373c0771ca2219c7ac46d587d61a0c3968005001a02544558ef910851b1608081050b871a740238553089a3a2c77843d191ea1a8c71189a70ce219ec33e873b0b8638b435c813903da013c08585e500f212a41e886c380ce124c21745c389ce21b468245ab90f216d42d784690c661904322861f01c606142d586a31c4619c43d3866d0b86134405784f110da127c6d540af8e2609bc2888e87015d170e03f8fd908ce3f2400f805916960ba22d5c645030a190407185b50b5e11a42b4845708fe03dc54a8a9d0ee62a622b4c4d1008a36b449a8a4f1329150e33b86cb0a8513de34e80470aa60b6476d878889ab16d42d7864507c213dc43e886f106613547a385350ad2060c08583268ad316d432283e109ee21f443784d51e8e14d441984d30ad114d66668cc90e86332a26ac4f710de21f432283e10b6a18cc32081850ad2115c29a84d10bc213c426a456997822eec3a18bc289ef19141f086410ad2038c0c284f708ae11fc71687fb01ee2a6c4438a8a89ef1904322856901c60f8426885ab10da04fc27b8e0d15dd16ae44284890c8219142b480e307c2223c71687230ff603f457a45698c8a16d42d78f470afa15a22bfc7a1069d13de72484f68ad339d42b4457d84aa309c7a245698e5e0afc4b782b5059e1e9a27bc13f080d13566778cf30e8633d222bc6a506f606a41e4c5651bf90dee6d385af11e90cd66fc857e85a314f42bb8732843f07d44b441c19c4e27720aac1f7005e01ec03e805d06f504ce12984b31e6503161858ef6811f1a4c3b6867d00ba128c01740838d263a8c65c4081811e0a5435d808107921ebc234882f011203140998105022605e46e6817301061a4c2b08117060a1d6c3b082cb02aa12ec10f81c10ada15ac34e873105a2064c0a48c2d059e26645fe8ddf1dad0b46398869d05aa0c34135c89f0f0909860c98a18843f1aec1e485710c2a18242b984970292202c10b806905d628620e0c2950bca1b0c13086d30cfe093c37a81c1043d09863ca857708ad087e4fd89db0b3627f20e0cea31111055626482552006177c251831104d60cac4f8802e8107031435d808f105e02240998105022605cc6e68179052a02041e480830932116c2588261044a087c114806908ae15c42b5880b038205541368255066a0b4427f8c1282ab20240aa41c1898a177c251802f03ee0994188824f065627c20aac68d02aa1b1437c82650eb1055634685e500ba1b0c36982650df104ce06286bb011e20bc0408469026612641128217043e08a40348261101638b416b84b11b46247c7758389099a12842bd86150c1207040aa8df904da09541788bee899b0af43a544c78ba617642bd4389899a172c263433584aa09b44448c1684c30204047845b08ae1aec24c82250112020c3dd878d0e52116c14a84690d1a0e243698071100504ce06280890d76023c14a808301021a4c2b084ab0266089410f847917ea3b3413087bb0f1a1e544e8807104ca0c4412787291b2e23a4744426189aa15f2099c0890ac21a4c06286bb011e20bc14a80830102))) (q (q (ReplayFast.packedGroup 6 0xa8616a88270f163b4a0c6ce9d1c6d062e1508f811c2617940c5814a805700ac38b873f0c3e06341a0847588ea16d437c447588ea16bc37cc523014511d629985ba86f3313c47e434189a211ac25880e10a1624ec49f8e911062071e22586551e3d063601581050e2e1cfc069861f007a20cc22c80e70682038422b818d08d218d46e681e303ca071c57783e3150214446f48a0e838f0384069861f038e043c2ef849f0fee207465c8b0b09661be21a0c481071e145c051418d81be00ac082803d022e039c22c87171066034c1a0864f01f6175c307860b14d22c3c0be8a91162a06f4164837906d61d0c57a402b901e00ac23a8da1014617b422b84da8057203c015873f0d3a154c41980bb126a3a44527893b106a00f430f89d501c218f422b818d095612cc3d0483593aa190a419c4cf09a21204051482b817624d472e80b9820602e221dc43b014611a41cb847a901f00d4037841300561cfc081873105ae02bc7108fa50c5a22bc45d8935057a233c47c82bb101e12c4321843b0302028c09d855308f5203e185806f0e7e203c06f8f69012a09bc119824d0c75203e037864301c2202e3d280929003182c32747f388d20e5c6d047cd82ce02723a4c6a509b6117a3a0c4b3115118ee74e82448a3b12cc04a43978d3a154c2264123815e22ea015c02b024608fe29980a2824700ac321873f099e147428b89d5117601bc1c780af82063eda015c73f0056048c23480d30c3e12cc0708513127e24f441889771b46368426880af1be1048e01586a30e7e187c091823f096601bc070850f127624fc74289d5015618f40c38c4f02060e5c205c7bf129d0e5e7db8396838b12bc069861f08d6071463a865d127a25dc36b8fa70fe21fe43df873305921da2091c02b0e7e158c268854b01a6187c25980e10a1e24ec49e8e9112ee112405d846b015f195432e86d70fe21fd4740402b815e00ac2d785631e5a1344235863a8057038409180af030e309c351873f01a61d241f1840b00561f5400c803d0e821a1c6dc4749830e1cfc6e68e7b005600f4343874180263c1c6f5440b83c607940ed8a8a824703ec09140f780d203da015c187022a044c15e801f020200940158e1305a6223439782b702da23e42a5837f1bd613441da434181a616d42d880a30c16193c2e585f109e20d02091c0af0352034c1f280e3030e309c3518a8b138226f4549840b1b721d0454c89bf00de1cfc2da85b11e5a08fc54a8a63006a02ac0918fa28e831d0c3a48a9b06da2a12057cc270e7e187c08180af01c601bc3a088bb1d0a3edc49d803d0e323cb465c84ab03191d060c080e313e602a42678b7c815f040c39f861f015e1d042b184d10f991d0605781030e7e187c3a0823f0f9b01bc0708fb7096224fc2874741815e040c62786a308d216d43d187330c8b1a1c46d40af8c6a040c38d8c4f184e1a8c30f803d0e323cb43228cb908d212246d084bb01c203e426884f1015e2c440948a688c8b1c64613873f0b5e158c65083ed082a1344018806f01c212ec7d484f116f9190603988928c77158c2a581b1126a39747f24633830e07dc189891b04c6198445c8e0304790ed603780aa854304341da423f899e1344352845e831b11a40c68da08363152c22384490d3a011c2b3418d89a2142a069c6410c8a187c0d8823f099e034c1bd846b1c5a0f440c68da281a708fc0d886410c8a187c0698e2d0a961cfc07184cf095e0a842358e8f08910a86257854b0e7e038c26787170e82158c287893b1dbe3a144f982d71b65034e71686450c82034c11f84cf0362187c15080e30c661cfc257863b13aa1c5a31dc46b1d1e1d4a319c4cf1d0a24ec71684af0a1d0a8639f80e310da133c72687c30f4e362408182cf030238b4257850f12763b7c7d5423f8c82191415080e3014611a40d8861f1c5a1a14257823f0a250a8606980a30b6a16bc23481b11c9a19041bd828b094a38b44008803008e1a142a9844d125a248419d41b181a6393431986410c8a18ec30f803d0fe611a42d785b51b42122415081b1008e1f341458ee3197212ac40088030aa61134748893b01ca144a401c6711c49200634d869d0ce21c4a3e6c0e309a2060407b8a910356041c0af8112836339340d884a501c6134407b8b1916221dcc58a42a19b4211a426782a1036212940718dad1d2224ec28844a5809e1f32150c10f1b421224234803d1c9a0a8471684e7099e129449d84cf08d212cc28444a59b42011c234803d1c9a3a4450786c5099232e2150c41501c613c40c085e1094a127c25381ab19721c6436285531b5a1a7454a892d1fb603f415082831de91fce320863b08af115c6d747cd83460cc23d0c71919711e4e07284b1006a01c40b880928e8305fc0c0874086fb040c1be47419c12159419844c382e22d420e9c4bb0951034e06987cb16a2034c0e986410c8a18ec30f84c31b5e16bc3a08f4711821a746d78469007a0b5460580e7021605f23a0c0e507c2134439f87408987074c0698da11b5d074e26184cf01a61e4c3d0864506f6061432080e30e2e034c3e5861f01462d442d783e11fb2119c00f8113022e05bc26681d311c623ea3d0c0d309861e4c26787cb0c82134423580a30b5e392470d8b511e8e16ae34e82d505d6302c2d54793899e23042d780a28e9b158c46044c38c82130c235846901a6) (ReplayFast.packedGroup 6 0x133c27081c51ead08767288e9d0f1601dc43380a30d721ca429941f98e661efc3b4416980560dec10e85af0b62028c26784e102d211d4164802b06f608742d780a309c216c4267816908ea0af42af80d30afa07e4188831707ce05c4327834d0bde241474088b10f250c5e0fc802b0afa0dec10e85af014613842d884cf02d211d415e8733062e040c51182b2862f01c4023829111d907e6015837b043a16bc05184e10b62133c0b48475057a157c06989e103f20c5c3278cad11f20a446ef81b0862f17342e7832683f300ac1bd821d0b5e028c27085b1099e05a423a8e9d00ee394477a81f913c21ccc273831f06420a8c7e2826d0bde210a0b4c02b043a16bc05184e702e6034c18b87f702d23a744f08e5100ee3bd418c831f06420afc17b8fc50c7a17bc2f8817116e90c6601583170afa0a84069416980560c5c2be80d30542034c18b87f7005608742d780a309c2133c2af86a302e6313c08185c303fe193c0b44317805608742d780a309ce138426785590abe034c18d85c307b6193c1458c4f0d860c5c18c8fc487b700ac2d780a309c2133c1bd85c307f10c6e0158c1113c2142418d421d8d4600ac1bd80d3043a040c39783db09260b4c76282bb11f225ec28485a30c8618d412081d3984e22b4613872f0d461054038827d006a1dfc273807903a51e2e03b8a108eff1cbc20a807103da09f46e68031006a00b408945a382063b1439782d3057638cc486818307ca289c1d5882504de168c40084e08b4704e438981ed184d1426081802b1d8a1cbc16982bb1c66243447c837b01a6171c2e685cf0c7a18e42f885ed035a060c1f283ab04de0454284832d06be3a747a1450981ca27845448baf0b4601a47c5449387b600ac069828b189e304428384cf0c161384249830b0d86193c28485c28d87065c59d45c380e200ac1bd861f0c7a17b41c7804708d602bc49f83d08927124c283860b07b600ac6088c4f043a1cbc081837b01a6193c2f885ed0a12168c47c88f28b4701c40818047082a18b401a838e8a1317b42da886d0d8a36aa283cc4f00560a2c05185b51005124e1ed802b182201c4627828b043a1cbc081837b008e105431e8635032e0fd41ec8ddb06320b3c15d89a311f22dcc31684e71b9a00c42d143db843a1cbc08186a302e600ac06982bf0fee15f41508c4f03fe0ae477588ff06a605c431e863502d107fe185831113c105a60cb828b0afa0afc39782b91dd623fc1a9834f02de0f7c1ec87a50faa0b340f981ff0402044c08481071f76139c2f2816911790a8615f8ec5195a1eb46e5424187d6141a10ec7bf0d461ccc3d18c4f0c1a1ea40b980d305d223dc10b821d0b9e18f431c81ad03060f9420780e501fe2a2a10ec1730f7e1a8c39987a3189e1ea4174860d134e1e2c29981f500560dec0698e1b0c9e105c7408d97103e2fd20b9c173043a1f242dd802b0542087412083db0f9205cc05184cf0c7a190c1bd83f9058a11d6399876b02861a040e2868c87b7065c1458c4f07b50fe639781030146133c76282d3057623e46ef8493036109062b38474843b00ac0b980a3099e0a8431e864306f6034c12087b109ee08742a5891c843b028c26787b109ee1cc434e821d1332377c2498446843b06443d8821d045608a41118f130efe0a2c46483f9104a376a27bc69d0aa602ec6f08ec0848300ac1bd82a102e618f43218241092711ac22b424180560dec12081730146133c0d88e9112760a8431e86430c3e115c26784b10a1109063e785bb02e70a8431a863d0c8608ac114802b06f6034c23485af0b6a124c0b9824109ee1a4c162876a89ef034c015837b054211a42d786430c7a18d42da81730482043c39882290456124c11184f7032e0a2c2908b9f03c629f227bc6730cee19b44af882709ee042c39481d300b9090639887b1106a24720b9c2290456124c351880f1d8a11d408182d302e607dc74e8e5100ee3bd4727824d057623e4775897b11fe09043d487330f422844283c4b30d063f4a120ce9d00ee394477a824d13c23b1435182fd04821cec399879b0272139c3d0831a8483093420b824102861a0438c84b31fa505ce40789a70d4608a41158493082a01c40b987a905fa141c0a1872f03da09f438c80311971141e21686c30ed607b425d802d022d05ce03882d302061054336872b0e7609f46eb8031197212ec2f2802d02e62f8a23ac19105be0532150c02b06f6034c15087c908ea16bc299880f07ca3b144d384750d4608ac11484930a0e17b432785d30bae13bc30684c90f4604e43d38733065a0bfc37885348a0f203c1f285070be2193c30784ef0c1a28cc3628cb88a0f170c25985068b87088c11480ff01ca2bb4181811488eb08a411180a309c2182c07280ff10d10a86114822300560dec069847501ca03fc4358223045211d407f80e50e6200ac1bd869d0456034c23485af09260a840238103106a03c42a985c30c421fcc3d8830b051600c449689e11586158453e845d046612ac7cd42a185420b6c17f8ec507ca209c5718af70fd61834325423f89c208fa310c69d082a011c08180f1112e0e5a150c04f029a18840bf81a31d8a0f94150486b8146182c434c64f0bda0e3c23584b115f1210e3468dd8906b1a74023855305ae0e5c6f08784901f313c16e87a6873711a41cd47a1857e372a3c5c7bf0b75)) (q (ReplayFast.packedGroup 6 0x149429b80a28c9f01a40514643968e1da231ec1b3005518e61e182a7081e21ea262ce09016a018c24c82270d5e1aec6f386091ba619440d985ed098917e603180e301fa0292262c0e5096203fc53d8b0302e215145a844c3816a04140b4411d88b6125c01e86b51971029603180a501021aec2a584970c69029605a8063014a116c24b84d1007a1ad465c85ed0366182c304811c814b02d403180a506ae06cc2f685610d7212621abce091fd502967048575020a1ecc58f85451fd600f4052411d962a2c442ca8a6880c7018c0348627023a054c262835709851316031811d1fd202040a98069006e044c01284c50bf2182c30786091e62038c53645f9822604240a98651036617b42f780e514da299c5358a7114e615ec25884b30e8639ca262c1530c4e130e072867886af3fa40a98dd30c120394536411d806e041405a81131ba6183c304811c816b0d5c072808f820a189c4ec89d7016a17e4047802f00c638240b0c6b9092d02d631380a315fe11bc05a408f8c4e023c436845b162606f42588079098a2c1a047c1050c4e023c31c8b290d76125c33c816109862c7231cc627163a168453744c38b42162c0448b2882c300543498113022e13ac0b08b48811f007408280b50aea028c31e8561020a00742618575016a028c31e8627162606f403a8079002a2764216863909d610b400a801d020a13240be82c9102a1db404786730ae2379a31ec6270f662ca40408a071f6918e653f811902e20b0416487b30fae2ca2262c5f9020a13142fa81128bf300f4417845b098738242ba80b50146189c113822d08ee1ad435786bb1bce15c42b580e501fe12c45948b13160e1ed43d981bd098617e479881450c71130e2fa84c314fd02d6313807f016a089c116864f01ca03fc57f40b58c7a01fc70485750832189c07280b5007a190c2388afe816b041431380b511421f5c359c305022d02d60728a3715fe03ec05a464f88e21a2c01e807f086d190e07d84ec8c7b01fc0828e090aea1064313863d0c8600bc01b803d01ca11c44cf8afe8c87189c704857500fe18f40828419002a190c32780e31299193e05a80e51651190e00a807f020a38242ba84190c4e1ecc4508643016a039457f464380fe038c07d8afe8c7b295c51b87b3114106f670485750c4e038c2678eb71fea3f6404080fb16521ed431c814514de2a5c0c281bd014e2bcc1dc8ac48c732b7416a87751c9a2cb231ac6a51bf903ce01a804509a211ac2588dcf117620c473b84270caa112a035c0f3091a01aa318ce9d04da09122e1c049126d16ee0bc81148b6b1e442db45b1991606c22d7c0350ead16ae39488368b4709bc14186bf1fc1156635f87f90cea363c38745438d72028a29ac6b30d89147623488a109b6028a284c1030a9e011c09b88cf1196377c71982bb0cbe1cbc7fb8fbe8a0f11a423784d589c2028a192c32501dd12a614a82d302da1cac7278c3909310c96006800501ba1472191c3230bc60c92249c0a308eb11a477e446589b6116623980a288633a74473871287f33734201880d07010f6e185828b03fe1b0a1cbc55105b23b821bdc047072d0dce234846d1e050d36237868708b60cec051891f099e3a44224431b88d211b42378f0286333b2436643178ac637aa17bc67300723a9a152c06300d20352124c077032e0a04068423f88d23cb2110c041008a010c2b28464838b159c4d4418b808a02b2085c5330df1034e29888b680733f7c0b9402b805608fc015837b00721a7420a80d30216011c2a98173125a24d46ef8e331cba26643a580b91b0a3b04081873105ae0af40bf8825104e1ebc3d882bb05160c2c0ff89e107b201c47108115006a0dcc349876e82e7154c023869d072e0e6c05d410b8056013c1bd80390d3a034c398817302161ebc2d8891d094a0cc441382d507ca3b140bf8f2e82e7028c2d784690056013c01c817306f6034c48e84a5020a0cc476285ab034a386c3278169807a1162085c02b06f6187c267810b0c7a24742d7845708d612c46f781b08217182c267803900560dec069861f0c9e17c42f6810b0b760e3c23583d11bd206c2085c4cf08d221b44dd403981a6042c305802b09c2071432785ed0be2173c2e6818b007205a42b3817306f608842da824906f1088627080e50ace013c082814b118a0304762832d071e11ac572421d8ace2472085c1690ace00ac48e810b0c6218e4110410b82d2159c01580a30b6a269c0858507031600e4027817306f6034c12485f1043a193a124c0e507ca3b14196824902e2041408a8113059200f429a813f081d09261f28b7914f20a94207422182d2159c01580a30b6a269c12480d2831705a42b3802b01a617bc0c580a30b6a269c0e28221049313542a1864f00f210c4254422182d2159c015804f043b183c19841c582d2159c015891c831717bc0b485670056034c270860b0c9e247201cc1690ace00ac06989e1038a0874270860b09ce00e42f787e7103e193c40e818a843b3a7403b8e511dea013c0518e0b01aa14cc15181f980d203fa01cc1c51d3a00ac03b8e511dea05a40b980d303f209d474e80771ca23bd412e84e10ace1a8c383871501b23a0c20587f7057e0bdc63f84b1091200e479441f989c20a8c394822104d9071601589e11d3a01dc7288ef502d20dec069835f0f1609240fc8683043a) (ReplayFast.packedGroup 6 0x25c402c84d100aa010409e817f0496075405d8971003a063c0ca8fd5027a066c02c86a7042a084410c8217042609e462784f11d5609a425980e101f2094c55541d5831e06541fa813d033605fc05d897100b2134402a80410432084c33b86cb09e2075464987290df608346558917041e092c41685c51051092e2a9869d1055075616b8e2b135e152c04080a2832b04f405d897100b2134402a81bd032a3a7413882d3186d06f630c84f10bc202720cac0bb12e2016426880550d4e086410981d4831f04f40bf80bb12e2016426880550082008c35381f50432084c0ca818f037a0756389861b0e52027441b85dd0aa60b642c08ca6837b19ac33b8e9d04a207520c7c195027a02ec3538219042621bc0c787291c9a37e438983d50d920caa0cac13d017625c402c8055003a1a9c10882130412186427885df0bc21764365849f013a18641258195103e20840de424b8ff21fec0dec5970aa60b5c2c084b3193d06560ca826704a20c441958bfa832b09b477a413d8176086410981bd017625c402c813d032a0152104c5c70b9613c20cac187096623641698ba6827b02ec4b8805909a2015410c8213027a06540dec7290ee106560c38271173504f605d897100b2134402a86a7042a084410c8217042621bc21881870e5221ec5cd8bb907262ea205dc6a7042a084410c8217059e082405d82e705c21cc41718e9d037a1344022869d049604f40ca8431104a07ec2a58454832b085c109836309e217542eb8611029600940ca4363842e084c2ef85e100fa065677a8939064e0d8c1ac80f903cd04f612581bd008a134405d82e31d3a0b9c3988209059e07d40bf8195028a04f422a84f1083601f477a802f0966093401880e100de02547b680aa88ab1a7435382150422086410b821308622094394887910e607ec7fa85b8849706f426880bb05c60b8435382150422086410b821301c603f40c2824b005611545898431152218e457781cd14d1115605d81bd01c6084c10b80fd05c2061412582e31d3a0b9c1c2856900562a5c28088d9151d0e163fe861916ee24e2125c2e70432085c24b846f0a9a2a340a28afc837b02ec1708209042e084c7ec8feb0e2e05140de824b01c603f40c2862715222a5c03f82f5151a2a4c1c78421151d092e05d8717070a01fc1258471095e085c10980e101f20e2457c424b870a01fc27180bb04123f640a2856b0e2e3fac20c82e305c20b9c10a8219042e084c07080f90e0e1ca412587d70f661152125ce9d0d4e0844109869313a210dc39a80150d82092c49c826d06b1115654c8b3107522b1a125c1ef03ce18fc12585e4870b02ec1048fd9028a0b8c35382150422086410b821308621ca443c887b100506f605d82091fb2051438b82e30d4e08541088219042e084c26784310e5221e443d81bd10050b8e173873105c20b3c10c827108aa2354189800b020223ac4778f0d117e0ad415e8dcf099e134475b8717105e045a05dc043070a134405d818705c6098e13188b91c062352171c0bb030e0e14268821704263a742d589390966038407c807b05c62a3c46c8a908b5702ec1c285d3059e0864109830b05da16ac35382150422086410b8213086213c430887290c162304397816d0a9e1f0c2dc42e38d4e08541088219042e027430c861b086102ee1c284d100860b3c108821305c6040c34e85530e6202ec0fd892d126a377c4128e331cba0aec09d830b02fe06041ec880f0c620fd21c2c04304120b3c10882131fb2152c40082e302061cc41c2886f099e21f4442863106160f1c1d982bb11f223ec4588e2f0276060410b82130966038407c8e6d03cd221672680431faa371c3c3806d01c20f640bf887f9d3602e243ec21904261ca2437c6a7042a084410c8217042610c4435c7291c9921a6324802a870b20041718731020608247ec85d3059e21a446788cb1c0222c471986050e960aec15e830b0422085c10984b301c203e41298269012e2aac0b78385099121a6081854b008604ec0bf8181101e3804458860507ea085c10984b301c203e4129809702de079a407c731042e084c47c899905760c2c18883f507b2209472687830f6a00ac401c0f903dd200640082091fb2152c20c82cf0d4e3f9417688cf0f3a38044bd88d51d3a274477a89390d02093418584b302da198436d4801830e08247ec854b00861a9c10a82110432085c0368fe505da233c3cf8e0106fe235421880e11c85174e10486a70432084c36588010ba60c5c27187130e520bb472645d38d9617642f085d30d4e086410984d110061c4c3948e4d106e061c04e85810aa62f42401c4d10bb217842e98043059e127c25988030a9616043cf82e3030e02747f28bcf1732233c1d08ddf02da197c2274803893e17842e982170426038407c8b050aa60b8c0c3809d151d20062ec85d304121a9c10c82171fd22004268849708de15e4689849f09663422400c6cb0bb2174c7ec84e30af61e7c38947f38bda0e3a3eac93b1d0a373a3d6c22d01f115d670485748f53016435584628283378c34987bf02811e4e2348da28f2311a44d089788c071a0c3fd86028f17100c448477f8e6637621c2c5f307091dd60278f0e8ed31e7c7bf42f585ea00aa3abc05301621aa403b8e9d1ca2369c276871301aa1ae415485aa8e1f094c0388ef919d91ad601585b88cf3)))) (q (q (q (ReplayFast.packedGroup 6 0x3294446879d003a24aa2e5c0ed08021a9422a8575030e2f3c38a86910b96183c30a8d3d12561b143128059009a1f2411745cb830e2f3c51f809d0f9a05944468cd688ab15d40c38c270d4a1c2442384550cde1bbc34685cb0f3e24ac00e86c704e2223413d45cb85a6061c61a8ba704e21f341224455908e15d461386a508320b4c22a8d7b0cfe1e7c50944558aea061c3cd8799186a2e9c49582710f9a3ad2200c4010d4a1c1c22a88270f62350435b87d10fa60f2418082d9194911563858707080201fc26780ed0aea115407e872904561adc16982e919461e9c3db856288ab15d422a8719041b010c070820c88ab010c0c3810301c201bc10683b50ab210d445d89cb0062226a200c07f099e106407686a50e0e1bf420088270aea1714021863288031a9420c80ed1a1e28fc2e285cb0e521a3416a80e1194a2c34176840108a9172e4e482d5194917163998d970cfe1ac439442f186020bc22d5c5d50bbe13c22afc4d11841156638c8454894703b4204837088ab03e40328069086910062388716871b038407c8b2c870b08b411487b50fb235ba1aec1f503ee09c41468a0c85c707d414681f6855332341ae8c9685470ba43e485bc853b1ccc3df8a22853719543a8427b85a6040c39789df076109de1698a1a847303b443a8d24844b0ed473c8a0e8383209c2a68d4c827b1a947ec84630a960202076c13d04f603b474e807705463bd2076c71b027a0fac39284b301da1afc0e080e5044a389c4ba8dff0dba100415184b30066217c42a8c3118363914015422580e21afc79d823b047210041c682a30065086e34288d112f220c478f833b08d2369a0e0c71b027a0fac39280ed03820a9c15182a900660e6455c41c180e21c6c35f813d07d61c9425982391c4e25d414d8d8c827b1c6c39284b301c204f435f827104a6091c7f180011d6223bc7138683117e25d42ac8f9917e904f639280e10e3612cc13b82a705520a7409e8abf07322bb209ec0ed1d3a09dc39280e10e3604f414d86a30552086c1138225044610c4433807d03960e242648515038236bc2f98185070a1fd454d429d81da09dc39280e10e3604f415482a710ce01f42598af7161a0f940e584f4853703b41118213104e0bac16a82a915c1091e35f82711961070620084f483370f9427a41958d061fd439787b70aae1d3a076c72501da066c2f785f1032a0a8c38d84b3054e07041f5803318320f8c3fa891283831c6c151829b032a03b425982a9054e066c2f785f104de038409e8b0b070e1fd4164419b81da17342e3864b032a0a6c137870705461c6c39284b30df60aa40cd825307d63bd4070801d160e2c0431284d1062d066e6098aab09fe305a076c195053609bc151871b01da3a7477a80770336070439280df0c5612cc4b941c1855203b414d826f05463a74383819503361c9438d8ef500ee038409e840109660074111821315da2c1c58083930c4a134456b82eb062d066e015860d0c921c92076c195053609bc38382a30e3609c4129819b01da115439284b318262aac27f8869182d066e38d825305460f942af819b0c561c920cdc2a7180d065614d826f05461c6c0cd83e50e4a18ac194819509921b2c2518ef5054e094c60341958e361c941c4819b01ca07041f282270b8e17cc32581950ff21fd43498e810e663a7c3ee876c8383070438d419b8e360aa40cd81c18b9a177c26487248337070414d826f0e0e0a8c38d82a70e4a1c0437d82e30712105c14e82471dea00940cd9002853b105c137827101ae028c0c8845501aa10b432580270cfe07b439941c1803a070414d826f0e0e0a8c38d8227044a1c9437d83891dea09c406b80a303221154029864b092e07b474041c189561c6c3f885f3103e219c35f825300e21b740e0897485371c9438d82a30e0e0a6c14e85ab05c60e2420b85c504aa094c1f5840101c23a741238ef5003a009480185f305522b2455e885f158917165f38be9055213fc54f45ab8e4a12cc2d5825317c916ae74e8ef500ee038425982a9157d165e777864a8b030d9c0f3429b85461c6c11382250446086c1f2858111ce0a6c14c827b04a6037c553458187ca0a9c39285698c560ca4626455f95f600aa22ac61b0c2e035a1b1c0df1b990ca601586530b8e1942187cea300550b8e66f802a84cf11ec77642158c36192a107cbeb005508360378187015e22ec1da41d592ce00aa0ddc4190d59062e268818a8357010c79f413d827a1c8a0cdc5f503e104f61f1813d05520a8c1538255154d065615482a715e904f609e87ad0e5104f60d58195027a209c0cd87e1103e171c325419b87c6066c57b41958d923a7440f8271061e173c1948aba827b06ac09e8575031e065440f41ab87c61fe457a819b8e5208ac2044195861a13442e78209064e2ba20c7c6a30baa177c42084f10e2504f63fc80fd030e0b4c186813d150e2b7c56a87e709a504f6174822b0e5103f61098217017625c402a813d01c6060407e818f03520b4c543418f8426085c09e80fd017625c402a818101c601642688041003a1a9c10a82110432092c627818f1d3a21bc49c8fd504120c843948ba50ff60b3415f882115a5063e05d89710082015402c84d1027a06041258c4f0426086403989f3117622e472f8e030206181472087290f0e06ec6ed83d50abe059c0d5413d8176) (ReplayFast.packedGroup 6 0x8643e4849f044a08e47968489045e00fc65c42398d0e3c1a112c6811e0e1c6210cc5670d69053e0768729041a081c383804509a2209c34e82390f621cb414f854b0a9a00ac13d82f10c3213c424f814f1a8235bc28085050449053e10384d1008a03b4394820d104e08e4396869d0f620a7c383854b04f60bc430c84f1093e1f4c180821910da041438c8cb90026053a10cc20709a2011441382390e5a1a743d88219053d02f601580bc85e31ec45f087d30602053213dc0450e5a1a7441387b1053e1534015854b02fe05341678e051332377c507846913da16f211cc10f0d3a011426882d50e6207ec10cc54b0a9a085601585b6841b081c38587070e0601142688187037a0834413869d0aa60b645d089ef03f609c4395872d0da50836103804509a218cc0de81870e161bf4076820d0dfa1c0c08785c5082e11ac4f4420d82060b4c0c3872f123603841da88bb1e1a22dc15d825f169d081e0768419042a13cc11c86a90aea010c10384cf093e18cc10c87290dea1b946cb84e90e1619fc397820d0e721cec48d84c1048a3bd40b585e48433081c38382390aea086411586b705a60ba413d85630f4d09ee11c85750086081c2678633042a0754354841901da189465d87b70dfa1712103c543047215d4354841901da0854279820705a6274439581f70e5209ec231845f003a152c7e0427b81da1ca411c85750d52106410a84f3040e3a7408182d313a21cac0fb85c504f618943db82f11bd604f42b7879d061e32ea178c4690956007444682bb11f203844a0851284f711a411c86a901da081c74e85750832040c0fb85c50c8a3682103c27b01da08e42ba86a905e219dc395871308a60a3410387a909520c5a178c0ed04721aa410a84f305e2117c6bd86b90e52309a178c0ed04721aa410a84f30832158c2b78625061e0d7433f8455184d09ee07682390aea010c0c386a9042a13cc41286fb05a60bc41388313076209ec48787331cbe35ec2a58ea885e31c2435484f3083227443cc838508bd08e6076821509e6106411c86a513a20bc438487070fd2192c3098345070b24ac35c801d0e520362178c827042a0e141c6818705b20eac17882ed197e2eb4655862b09fe218457081dd19350bc610a8827070a0e3416c82f105da330a178c2390d4a3a741c2871304fe0854413838d07560bc416c818704de03b4279841913a21cac25586b7027a1ca400e86f5014620f42348da106160ec448788311e1a25943c086551d76109a178c2d9104e18943da8cbf05e235ba1c6c6a50e2e37f42b88eb7061e1ae42ac438581da085411c8e9d104e0754274870b08021c5c312838507191006413818705b205941768bac82cb02743e68165127108e61388827042a1a9411c8e090e2e37f42b886250f6a0c3c2008c671ade1c2c09e44018e121c1c09e8c62847309c40c382d904721c242cb82ed172908e616c8271104e08541d582390e160bb461e43ab830e209c015830f0be615443048bda84731a94138882701da08e43898c5b18ce309c27d87290d72315211cc2d9104e0854076828d13ee08641038cbf0e5204f43788cc310ba331210ac21508021b54076845105c609bc10a84b30802309c352807f0d72172c2ba8187095209fc11c854b1fd2119c00e801f009a126438c8e4f05a6040c44682bb11f638cc717890d0a760eac0a983e3018e37347d642398832172c0768401042a12cc22882e31b2e1edc2ba862500fe11a404086311a9e13e411c8b2889530b8c613828d042e081c4698313095118c62f9818701da2f5427c8875153117ce30786490b9e02722eecd5517c213e40ef8b308b9703b420084510e1209bc03f8215104e1ed42e5818700860e5c16c85511332266c040837f1c5e35546d984f90151172e03f8e09027a355427c8875166115663da86250d4a01fc1c28d6f0932020409e8e311c11114607682150966100461386a500fe106438985cb0c4a15642e9835d08a2192c309861b0c6a061c2a88bd888a31ed43f587e90cfe1bbc3468719048a1f442a284508ba7183432485cd0c9515662e580ed08021a9410a84b3184e01fc38984190aea211c0c385d30c92173c04e855904e22e744f3852d1b2d17662a287188ab307dc6cb80e10962156438c85571525174e0c3862501da309c38985d317a613e454b84b10ab1174e076835d108e309c04e87cd02ca24e4138888d1889172e20086d50429165e30d8596880310041f684b10429100610a84b3114908560768401042a11562a18728842b100405185d308d211544138401184e1c54352841905aa172c10a85d90f6a0f240c382ed194a284c5d3867f0c361cd4325421585aa209c20086a5010204f42a58e091af6061c1768735194a08545d345cb8d4a1ec42e585d985aa209c20c8d41147a328c33f82ed0fd237f42b8864a8ba711a422a84010e2a1a3438c87b105aa172c65182ed1c121c5c3128ff506d1172e09e87d30026007c359445588aa1c643408a210ae9115607684010d4a309c22a88250e2610642e5867f13a207d414645cb8aea0b4c20087330b960c5c7ec813d0f6e1e7465145cb8e5619f42ba810305a610043528c2708aa2094389826f030e007444682bb11f238cc4a0890d0756216c070851288ab15d40c380ed0802309c352841908aa1c4c51f826f0b8a172c33f82d304f6)) (q (ReplayFast.packedGroup 6 0x35bc19480e90c12192418785c90be235042bb857b171a177424e815c81d323d42a68d68811b192c3f5811c811703a40e78189007e022c02984ed027a0232074c0e9007e022c02980ed0aea1ccc75281c11fd219242f782070e52210c0408da6839f03a4045803f0f5e1ed43998ea5038219242f78dd910861a4c10d8756838300fc04584ed01161aa407484190c4a03b40518a450d721ca4386418981d200fc045805308321894076882709da369c09e8ea50312291435c81e083131ccc32485ef040e1ca442140e9807e022c02986250f6e03a441384ed027a3a946a78649061e17bc6a985411a8903a63db803f0116014c07485751fd2062403f80811aaa1da41698ca8831300fc6d340e98f6e022c01f87d109da02363128d4f0ba63552045c0ed011602343db862508de00fc07481e51a9e1ae424b821704521c1c6b7870b18c60e941d4839919762f7467f82e91acd04767628ce281d3189405187b71a4a1adc383870b0fb634a46298301074a3272046c62508de022c08e80ed011a03a43948d97148a043c51b411d852a28e2074c46f0d3a15342238ddf13320b54770408d811611bc3128689011a1ef435d88270a9a028c51b8a391a52347c30b82d1031102362378625011a1ed46a7810f1a490236344846f0c4a1ccc35086b9014628dc51c86fd0cfd022e01f80ed023a022c051845b0d2603a424b86bb0d5e02343da873302c219242f78dd882c3183430487a281d300fc076811d0116028c22d8329009203a403380830c1a06643048f3103820094399814b11a61a8c04087a281170ca4237803f01da182c08786490b9a17242f781cf0e66081c394884302c2022a103c7330d121ef46ec41cf904e192c2a685771a4505863d787c10a9a15dc0e7408b88de075408787290d1a022c10f87d91b2e006c37b8a308117182c32485f10b920754194846f045208b402480e90fb21ca4087860b00521c2c06881911fd215e457e8b7f0116342208ec46f023a07940b080a283cb1aec13d416183aa053c2a284b11a0d053e0ea83ed0e321a2c394411d8f6e11bc04681d50c1619242f7811d1a56150468e411d88b6047411680670a0632e2046c0a302c20ca40748b1516c2053c69784b3011a022c60f8b830de617c40f28d530c9233cc42a860d1aa9053e1878d450c12162c6a4403f840e134401f814f041a089401587b708de0a4c68b849700d2038458a42938fb608a424b80a2844b08340a7803f040e134411286250f6e11bc6a78d1504f71f6c1148496844b089423480ed041a1ca40a7820709a20a4c3438f07118e09ec734429381c20a4c11280ed041a1ca40a7803f040e134424480f916322c4c384862b158209c438c803d19721bc406c8b17004a1fdc52d4293844a11a4076820d0e52309c0a7803f040e01142688825104e1a8c389826f01c2373c07988bb1d0a122473b8ebf127603e4397844b0a22195442b885b10a636543a88aef162e0af427e4225807e028a106c03f0a85053e01f820709a203b410682930e520d7411686b905e21c2437f82e3029e28d41128d1a829f03b4103803f041a0a4c394822d05e20b8c37f84d106ba11ac20b80e101f2053a178c4d101c23d92149c68d041a00fc103804509a2309c1ae8385104a1c245048a0b1b2e19fc34e82d50e620bc43f481fb1886192c2a985d70c360a4c1a24385840e134401f820d06ba03b438982e3070a171420b8a4b08d628d414a802b0f7e291c42b8a48870b00fc103804509a2209c34e82d50e6232ac0fd82050a961534175802b0f9e16e21aec6a30e0a1c044138c5a841b00fc10680ed0c9e03e2106c27104de03b4106872901c21a3474e81f7007e081c02284d1139e365c413869d16321c044e882d50e620bc43f481fb15d2192c2a985d70c360d161938a11003a240a106c2711d3a07dc01f820709a203b4116869f01c203e44e7814f8b8a0b544e48ad8807f081c01f8715041a12cc0a7827103ee08b437e87070e0603b407088d901f22c344e68225904e1712106c207007e1c5411685ab041203b43fa881901c212cc46c80f91615053e103803f0e2a1adc38587070b5608240a787f5103231a463587b710ae00ac632414f840e00fc38a86b90e161c1c07684b3029e209c46c8c58829f1c2c37e87030e660894237846b028100fe103870b0dfa1c1c38180ed0e5208340a7803f021e1ccc01481dd04e208942378567081508965018a050b89077634686d301b2006c20b86f708d628c201fc14f01da1ca4106820706621c2c37e85ab007e05fc0ee822512720c9c5084225803a009403e84f10ae6052a0eec03f02fe053c0768729041a081c198870b0dfa1c1c38185ab04e201cc0ee802b0ace05341788225065a28046228c4b10a6215c6248c470dd61e3c33f43318bae3fb20eec4d10c4a11bc07085111d0e062a01fc207008a134401f862508de03841da8e870a2100fe0a780ed0e520834103870b0dfa16ac015856705e200fc167814d0c3213c425381dd1272134c50841dd8c32081c27885e1035e127c38587070b5609c41968c451896310442d8505187e077455d403f8dfa1c2c2b382f10b560114268803f0bae18641988271065a2e5a198c0e1076a22ec78688b70662007450842f186160c4c1868f9e807f1c2c01f823980aa3f9a112c1f704e20cb44ff403f89e2) (ReplayFast.packedGroup 6 0x1ac13f803f04f6081c1698bac840f21040c3803f00562f7c103879710c22f8213dc019090200ac42086a30e720a8c72d403f8bb617542bc803e84ef1ce4367822b063a21041bb87ee84e700ac79e406b90821a8c18e86cf00ce1ce400c8245107a09bc00e8015045a074c72d854b1d9a3f943e488cf11ce01ac1bf8f98845b061c18e86cf048a09fc103839110b2216c5da8bb306021f6c0154207908208b40c382e90602269c1038ecd005508b617f82e88457105c11281870baa027439c80ed0d46274438c86970d2609543fc826d10462e4a112c01909c2028c2ed85d50032089424084730af21ce435186c91082269c3898e5b0602123a112c217043b00643664217814611a46d1883112f21a8c42088d1027108362fb8cd283a71a8c39c81d2840f2efc5e28857178107ee35f82511fc507e623686850fea15143db8c77123e1744748898b0922112a0fac2d302d9074e4208a2e839f00ac3df89228383151422c41998ea23c2c6e54191890210d20c4c72d0f62381404581678d3a1c5a045c8270f060e5c2a5854d0c69020e23485bc80cf01140218574807f153c5ed40298f7e1ccc3b540198106019c399808b003200fc07686a302ce1a340148417131a365c4e8830d064615f40f9826513e100a601487bf0e661b9c0238415006a06240388e2104fa24a432c8f1e8313309c7288ef50de6210a0b3c06701061a8c399808b003200fc373810305a63b140b382bb1bae23e42e88927082e05ae34989d082cf0fac25986590cc2047436d81f71d3a25e47278831124d019e045803f00ce09044ba8eeb02060b4c0aec72f01833b1415d4067807e0064033808302ba022c37380c103a505760158847033213bc7b340e9984e22b2060c08b007e15f4150408b803200fc04180670439020e033803f0116020c0c8814d0a960b5407440838182020a045c083104e00e4167808b0a9603a208ec07109660fac757823a81d3020c34e8827007e03a426780a31d8a11a451240e981061a7441387310f12264c719803f03f6002c7628ed2811700fc033891c8107020c0338019007e022c1e481910aca1aac175814c811700fc076808b125e369a045c2ed05b200fc02984190106209c00c802b01da309c35288f509da369c2ae813d08fa11fc045821f081203a432587e90cfe1a44117828912e103a665f8cc30f62217440a8cc4810703b411587290105030641380388107209c041803901d20bf404180c1003200ac0248e490b7d03a60418067104e00fc01c80be819f04140a440c18d3a019c00c803f0f9e0c0478989991bbe05cc05fc105011b013c7924083807e014c04184ed0279020e041808b803200ac01f88f50e2e157416c82ed104e022c65f8c9b10c2330a045c64b0fc21fa442187b11976326442f8cc08107209c0338019007e0ffc18182ff11ea1c5c7a3855d05b2020c32587e10fd6190c3d88c8e81073d1c27686a502720c8c6484067803200ac01f80ed0c56020c115872900ce103418382ff011a1b9c04587b10d1a2054161408d8106019c17f830701da1034181822b0e5218ac1f28019005600fc04680bf01823b1429882a8818308a407280ff16562b443a28b28817f1a343998272811b020c03382ff060e03b4206822b0e5218ac00c802b01161ec4046846b1c920b5464e408d902a1c64161408b85aa32ea033c0ed0c560f9400c802b00cd020e076801900560f94315840f00cf020c05180e500cd020e315801900560f9401f87070e16340c2b483a9177e03040728af280cf07e45794049807a1a3a010c0a31ca201dc152401981da022c2678455007e022c26780a3052a1894076801901021aec2a588f508b607942a684970a9e365c7098f810f82019c0a5884d119a06943244019807e189402480190042174c041804f1fea3584309808c810715446b086131e4e15ea010c01900921c2401f808b099e028c35c84690c4a008422d849900a615d41528fe9019e00a2010c01900921c24380803f0116133c05186b9184e0a5431287191d8a00840278575092e01a415280d700ee0644194811c804300fc04584cf01460a5431282d3004219fc3cc879b1efe153c65a40218042009c73f80db01aa0ca40ef401980921c2401f808b099e028c35c82950c4a1edc3da8d970052211c00c82a50932125c041876904ee15d2024c08b099e028c35c829500921edc3da8d9700523e0439986a303ea1e8c51780bf08b612642ba822905d102fe3da87b70e6600fc04584cf014603b405f8f3100d2087c17e8142817f00640fa87b70c4a18540a2808305d2297417f88591459012601f808b099e028c35c8c27052a189407486a302721c4c14480bf08b6125c38c8229009201a4762811d06520574517867f05d2009c779415d865200fc04584cf02ba06641878daa82bb1ce4798802500ea0cb46738bb5074e323c3ce82e90295047652b8ce30cfe1fb4196816702d63cc205fcc270116133c07486a30e2600fc09c80a30d720a5431288f50aea3a9408e815d14ae02fc59484f91a761bb433f82d3031102fe52b829500d202fc24c8bdd0e320e9c33f81898f3a32ea0aec03f11ea152c752808b099e028c3128649061e17342e785ef02ba1a343bf415d88d2033c38c85571d8a0cb466d411d8c4a29846b78d97061e14b46af40e98116133c312803f104e))) (q (q (ReplayFast.packedGroup 6 0x61406f83e500323a144858f99132a09bc2678713014619e429488250ac20ebc25a82ad15990a8e1508203043a0b2416a8555104e00641f28185075e243c48888311cee0dfc4ca84cf014611a46d18da885430a8c10e82178542028c2348da3123e389c02780191d8a0fac11b821700ee19e406a421780e2094c35f82a10476028c10b88ea854715847ab82a10146016c217810506850a8600c84e0852712fc6d5428d8d0e1edc7958f8684fb37343d5427b8e6600ac3df8f5312460af4656427780360b543c0878900d608b63d7854b0d69080e0058ed300cd06ee348803b040503466da81f70375006e10e872f0e62198400c801b07c60c3412a87f9045a12d46ce897f12120342116c01b00b61cbc398872b0107105c103401b8e5e020c349841700361cc439586610cb2080403883130476389c4ba8561044a12ac6dd408380361cc43308659096a020c11685751ec620c44bc86da845b00d439786650cbe0064131891f12523a4479c822d1dfa02c40378c7a845b1cbc28e4083896a006c39787310f7e09dc4bc8831010608b42b342778cc2196436d40838056020a116c73100321d9439787bf096a00d400d86650592190c21e87f109c236743c880a2842f11a44d0401b8e5e1cc410b801b00561efc49181030459006e39782c9042e12d4129824d0e621994395865f003209dc00581030aea3d8c7fb891f1d223a1422584cf0146125474e86a307d6364c00d8ef50e2600542948679108e256c7b0401b9d3a07dc1378f991ec2006c01b803b1872239a13bc03507d601bc033889304cf247c131cda31ec61472041c0831b4508b6398872f0f7e00ac01a866507d601bc0338893123e126c6d142258592227210bc72b0e62094c20b872f040f1a4c10040238bc6008a04dc0770135080635189d081a31fe42e0835108d205c4051829109b5028618688ff1dd63f1c48288b112160f8c41382d51c720ad41d683af057a0282045c7b5011502860bf826f0f4a045c0488013002a037405080d080b70064127805b11fe389c100405b849e0c343d0805b043a093c79d8ead167212ac25a856080d7209c16a87b50f01016e1f1824f061a1e842c988eb1e1a383c02d865912ca1a0432a811502de0d443f8876d0ede1ccc3d783f680b7093c1f180ed00d60b2c132805a84033cec36641fd806a12d421540eb88361b2c33f403f8e6603aa011c03f0046006427080a30d9a085c0e9c5290ac100fe0118019007d01ae0768f82807f1a8c42084e1027201c435186c910821384366871307d61a0c3fa86bf1eed008e011803f00d5048e01585670b6d01ae00c806b0a3e14641c7406b80321c7c36688410d921a8c20b873901da1c4c13782e30cfe1a0434987f5013a1a5c42086a3007a028c242806b0861027635f8d2080d7041416f8117060a074a011c03f004608742ba87390d462104035846908da00ac2b38f3d1cb501ae42086c90d461a1425a803500de019c2ba84150e7200646d1891f10623a447138e8512f2112c22684cf0a961c4c72d826f05be23547cc88930202028c33c853308720c7427a8dcd0fde128c1b68e531079008e01a806f00ce00fc2ba84150e72177c2e680ed0d361974364884100d602740bf8185043a12d426581231cb60b7c17381fd1b46247c713889311aa04040fb814b0026008c025867f0a6a08bc10086951c323d820fec43f088234b43858c56813b01ac00c86cd0aea210432e865500de019c2ef85cd096a132c09189a7013a10fc23680b30f7e22e43fa89770dad027625a865d00de368c48f8e850166133c22280a31a7214cc04e8d32824715d442086c90cba1ce42b3846d1ec620c44bc88d11ae61fc43fc875c80d715d442086c90cba1a6c00c826f1b0e1c4c43686cd0a46048c236856700d5048e25a8d0f1a1602764298d7280d7269c00c88410d361b2413786cd096a361c23684410f7e34e43fa83a11a6e1f9c668403f8baa0064112809d030e01ac34d803f045a2094364812304de09c46c3871309b61b3425a820703f9048e11285d5013a01ac01f822d030e01bc0338019024619742ef85cd0d9a12d42658263178e35cc29988531791098e23480a2845b061c1164123899e048a01fc019007e1192035c01900d6119403586a9083208940c385d5013a1ce42ef85cd003203b413188250d92136c38986cd04ce0b8c25a84cb01461c7c299867f1792214c42b885b179a2f2c5db875f060e1f6a131c225030e175404e822d8032177c2e688410d9a12d42658bce845731ec4944123824602ca035c03f006a105411281870baa0274037806700d608ac267822d0a96113c63d8934845b08942ea809d030e00fc03580190d9a07f635188410e72396c0c3822b10da07dc36485df0b9a12d426589eb178e2f3c33f846d0a6a102c3fa8699179a07f4411822c8457210436486a30e72177c2e680190d9a1c4c25a84cb04fe2f3c10389a71cb60c0417442079d9a00ac5e4885310ae2f345e587e70f2e2ec41ce8ba680d7210436486a300ce0064076806b051a084436682530bbe173413484b509962e4201fc225030e01bc033873901da105c01f82710d461b24420806b05c619fc34087190d261afc12987f5136101ae00c8713099e098c366403f84560c743678417044a061c2ea809d0e721a8c42089d10d2e1a2c3498277048a) (ReplayFast.packedGroup 6 0xc1c68389006e0e44417808d044e272407080f915ad0e466d380a316ae343407084cf0b4a142a001c627098a369c05184cf00050e3608285bb0406260c0aa4377809219cc0d982d50e620bc433d800f06ba1e2400580050e6e19b400c868506ee14741b188b91c960e342578ef9123e109a1c6c0191c9638247f5851d05e21a1408283851d6e150c41784c50b7605521c2c4cf09da373c1d485ea86ef0bc4005867303663fdc226892d06c72484131435d933217441318048868b0104023831686870f7c0f5432d899a190a18ec02b18110c1601585be8607195421342f380a613b4800408d820a131441789c901190bc600c8e2c85cf11a4267810f05c71a0c6bc42d189ba116211dc30b0476371a161c7330f760aa2156ce271ee10a4e188829285531a8c41b8a2e854711a4236847109ba028a149ce271edd0a36227839b0899038e0bf819301c602aa02ac6a700a909fe2348dad1b51092e3fb8e2c84730114268869d19c9087603780e109623c8404942178d3a0114226420b9b22091a0fdc3f503260bca0d9c54b036507e6234846f1b4d06ce2a68dfc83370934363405580aa0a1c105419989d605f20cac25502e237120c8c69d0a9a384478b8f86828f07ec35f814683131b3435f860282cb3f4407bc0191c9503b600c82828197116c059c04f011a02d4052860f0c120542052c0b5098606ca04ec0f701c6029204dc5450691021e01e8437071e044c065871880d73384211869d1cd1016e12a8e92804713540c3804305b2261c09d854b0e91006e037804301323edc457401980b6006410e86830fea006c011866b0d7a3a74038831304a608ec4758e271d7e25d436f803d095606540c8401b80b6087400d8019082600d425a806b02060b4c0f6808b008e0a8423480a309c201bc00888fb056e22dc15e843c80d7087402d84b5006a1fd400d801901da085c037806b08d2368c48f89291c4e264445a88d5055215d404d808702de245440b409b8a8a0a32043c48d0916159c07380130076056416f8e8280d7087402d84b5042e006c00c80a3099e136c02281f9042a152c2b3882705aa2042011c05b043a1fd4341801b003201ac0118465007a028c08284cf09c2011404d8985013a048c3db80871b3606641bf89951b990276082805b0fea1a0c00d87b11f99026e00c84650146138402284cf043a016c4c88e85132a026c16a81888137041401e805b02461edc0cc8a4c810b152c09b402380b608740f6810300d6006404580a3082a011c26784e109be135c0378187010a233c465837f0c5a38cc0598eb304de008a042cfe50a96153c10a4023808e028c26781870496008c01e805b03da1fd400c8165086612f428d8e8d1032044c1b18a9a80d7016c10e87f5003600642348473090201ac04e81ed0a9e026c0428fe5061609bc465893912c600940cd409d843a016c00c84810f6e0664035803d090a120c0768105013a021c70088d5047234441f280df01ea18a42998af316520c1c207423984fe08e20ccc05b0fea1a0c00d830d057e09540cc42378582333a043c98b03350216022806f082a040c2a78fe5119e377c1bf897b0c5a3efc0d58087010a367a04ec05b00320b546d48de10311026e169854f02d901ae02d821d0fea1a0c035826f013a3942035c01900363b14240806b1f8e138404d8825104e1a8c389409b8032138410e83eb00b612043db847308d21fd4341819b130a262c4b18e9112f626e436c88650cba1afc1f28fbf0135066e01e805b0f6e1fd4341801b1f9901ae00c84e11d8a08741f5805b0f6e1fd447c8eeb02ee380447f89b7133a08dc149806b0e26042c33c882510ca0f7c0cd406b80361a6c03586a285273b1402d857d0f410a4638c829280b70064366805b0206006c1698dd70032022c20a80470546028c6d784cf09c200d4150806f030e226c12588bb13aa0a42151c05b0032040c00d82d31bae022c023841508d2074c150c0351b46247c7758893057601bc762408b89b602c423280a300de010c20980350d0a12d423488a71252109a041c4731b5d016e02d821d061a0a840458083049a0b241518685096a155401a806f01be025445588af1d0a20c44ca839b084d0a8e02d830d0592012213bc4691b461202123c4db1d6d020e13b808300b60c4c74e830b048a09bc41e80150116087418682a1003203b435182470406247c7428f9884ef016c1898e9d06160914137883d002a022c18682a1117e3e6410140578d4a136c02b420385923d82045c21d05420064033873f008a0b5404586a509b6015c4cc80a18ba2098a041c2d5104e266c13b405b843a080c02d890707c609543fc857e80b7080c10e87f904aa26cc02d83e3054201bc00d82a301421ccc1568082854709542bf42038032080c47c81770ba238044ce86cd0542235400c80ed1d3a0a8c154c82705aa09de04587170d3a09da008c415008a0042151c6a3048f0b2415682a884070a841648203043a0a8c12386bd1d3a08f413888eb11de20c445f8f99055a00f47b0424785461a8c1508203043a0b24037801901da091c2ba8415055200d43b182ac85531ccc20b86931b5e050c24184850cfe1f0410f424785461a8c39982a10406087416480050aaa037c154891f055a105c3498561040212ac12342ad8aea368c7b1846900561efc2b385bc8553)) (q (ReplayFast.packedGroup 6 0xdcc26786830ff609542ce8985131e389c74289090b460cbc62783dd1bb60c2c72b40a1814211a409140a18aea11a4236846f014215cc78180cb85ca313c0658fd10506371c0c683d503f6392c291852506e218a406f87f51655032e7258253007a10dc33686970d163c8c3ee87db1ec2088c1148faf0c52037c07a826902f6193455940a18aea11b41728469007a10dc62780838cd20e7a011c14702aa008c050857500321eec39982f10196152c04180671fca38d446782bd0ba2098c0a14083804602842ba80190e661eec1788083055223dc18681551b4e1d5c12a81f90e3a05ac35487bb0e6603aa0b5c6bf0d0a12bc20f86da81d71a4c2b0814308f23a7c162821f01d61322041c0230142055417880830a3a136c77e816482ab008c05080190e99051e00c80230f762d42050c023003223042a580a10032008c3dd82f1028e14c42b38b51068a0c14234810f02aa0a3449689211c6609ec6d1869282ab040c00c869b0cbe20dc6eb8138828f051c1898ff70032008c178815502d604140b6811302de081e35f87bb0e663bf412980710d26050c7ae8e711bb20af4156416d9dfa00f20b5c10305a63efc32f8dd682ab051c189801900461eec39982f1125a05ac169815482d724044908ff70f761ccc0828da30d2600f40a18e711bb2044c15e82510fe23fc20aac92d1c6624847fb810305660af46d18142828f008c0a38155008e3fdc2a582f1014636bc2678c710891051e05080771fee152c00c802305e2013c1618f57059e05147b1891f1d223bac0b580a31e62051c29b416b899e111c224865f00160302050c02305e2019c050892d126a248472e80cb0a963aa42b3816b1b5e3fdc6d1416b8046019c05089351cba032c2a58ea90ace0bc44968e0311aa05560878165028f1ccc14a845b040d032e01180191181028600c80230e661eec15482cf1182152c033828d0cbe02842b38b51061a05b2050c8c10a9602367648e4a80470234176810305aa1cc417880230d4a02842098685028e3b4c0658177134a26740aa84ed11ea04e42a58f5082ab023416a8731003205b42a585510639051e08182f100320c2c1898ec5061a12d40458389030e0b245d381a907f1032e0508023011a0bb408182d50e620bc476988f90ba2032c00c854b0ef615443bb88f50f96330c647818710761f345d540cb82da1e4c6d240a18046023408182f100321a4c6d7856108ca35d4255808116a20c3476988f904aa25ec05086551cc90286046810300321a4c6ba8daf004611940408b51061a3b4c0bb899d11f2380439882d502da043c35282f10f1220940aa81388047023439882f100321a740118daf08d203c441a830d0f5e2d42011c047082a040c050846908da11ac21d8e8b00450286023841502060b5439882a0811b0b541788019011a00ac3e5871702ce2d442df85b9061a11a42a580a1019623e42e88da281973b4c0058c71089902860b38717020a1cc420b8587007a012415e82b511f238046ef8dad089a3c2412a80091db1023616a873105e2028434d865d0d3a1064065808d028e0af416482b511f217447008263130605aa0a3c2d501421a74065851d0cba1cc417880190092098c48f89291062389c77588b512f23b4c15a800d028e3d74133824d04aa20346e68a1484cf00d425a8d9f1b8a02540b7834b01ba36fc07082f2828f1474178801904cd032e28e82f100320c2c18682c905120fe2050c2d50e620bc400c80cb01420c2c762830d00de0fe40c280df028e1474144c04904cf000c72541479fee153410b8045126a377c527899901520e843c440cb820a0b543988019057a0b14164830d056a23e46ef81471fee15342238217099e028c725871d0196370424b41478e620af416a82c9061a0ad40bb899d11f2380404682f108321a940d987850f121ebc41281470d2627440aac6bf1305051e352894105e2104c34281470d7e199a050c1550d4a06cc0504155811a0b543988ff70a9a227c05087850cd21c82050c2f1011a0b54398835d0f0a1ebc0a1868508261e2441280a106c624f40a38ef904cd051e28e8e0908320414178801903ee3a744e884b51c961a241c48391021e126441781390e2601a401780e104862b9a050c2f1011a0b54398835d0f0a1ebc0a1868508261e244128ff7014224b42268447042e002c26789a5027102861b18142811b0b5439882f10ce606cc0a38005001602343d7875b01420d743c240a18eb61ebc33981b305e2006432a869d1c12147402480a113321e0c72584af027a109c48f8e850709028605082f0828f19cc39b867d0cf619b408282d50e620bc476988f902ee17444ce81470d3a38247f582631bae00f40aa802f09d61eaa0a3c8b11bbe174433981b30cfa19ec33b810505aa1cc41788789104a098c6eb8daf007a15847ab810f04fe12ac6d48ec71c1203842fc802f1cda1eaa046c673036619dc16a873105e20014005800d001e023415a88f902ee17447008ddf116226741c683770f120b2c16282c9104a098c1788daf08d2043c2268ec70e26150c23c822f11ce0a246068146871b19f433d810505e2006432e869d1c12098c01e856108ca2d4401784ab04aa260c70f8076811b001433987370cf619b400c82bd06ee195432e869d1c9601247048feb0a3a0b5417884af084e247c4908e27127a) (ReplayFast.packedGroup 6 0x3a41824101808a134422740ed832606da074c4691b5a026a00bc0171c59038e2a88e10813711a42978da0802f005c36680190f62026c06e80e101ca0a04124841d00a6013c26784f68137005c3d8801901da022415f809b0e963bac0bb8985133a365432a86810d0e35d4760409b803203b404482bf002e1ec439686cd01363a540278fc303460c2c26780e31dd60ae415a800b02023d5c16784b11d2203a4006834902a215142b240e98d3a3de2071c9851b2a1a1c7ab409b803203b404482bf002e1ec439686cd1b6a01bc04d869d09a203a402280c500de24b449a8ddf1c66293c4cc82b9020a038c1858eb51859026e3fb80170f621cb43668db503ee106435287170c6a0d5c3e886250ad604bc33f87190962026a097c7b10e7a17343f188691ad903a6005800500de1ec4062892d08ba258c6ca86810d0e00f465c84ab1f26024a062c69d08961d4c11f40899b6a097c6fa406781c206aa00bc01705e20a1403780e9018a066c0338da10245019e3668e2d0c4a0314354841901d2040c00b806f01c202246da81f70336079438c803d08d219fc05184350dee0754003850f1276019c7428893015629643c6878f14a604bc50e41e5802e03a4037819b007a1b347168625018a040c07082f100ce02240f284ab000e142c49d893f127a224c75f845d0cb602546ca824d0319079638c843500fe3f42062c0e91c5a1b3400b80e101121344062846f0a9e0c643128e911276254475085a9095614b2062c01701d201bc36684d1033600f438c80e105e205ac65c84ab02061cbc3668db50dea14340c6828312760afc062824481d338b400b806f0d9a038417880670aea0b9405084d105061c5407484490a960de404181e502b21f2402582590d8d0796366862503ca0d041f686f50d8e0562074c9351d22293c49d80e30a2218940e2401785120bc439780e91efe15bc37386a90aea01dc3668fbd091a23e42e88c5f007a3df4794801700fe0e42074c0e905130bc403b82bf1f7903a607483b5020a0a24248c01904310ed6178807701123ef45f8872f091a3bac4c28e2d0dea1bbc6ca86871b5503a603b80890d9a11bc07482f11f7a1cbc24688f91bbe055c142c4cf1fa103a67ab872f0d0e15143aa898b0ba20a12044c089076a03a21c8c4bb072112360818cad195d0ed6178848d01120a6c1da8e9517e21cbc08182bf06160ae477588ff1c5a1bcc3db87f700560d3c42c88611ae10226044848d85e21232247c16f17c512363d783791c5a1edc2b340898f5e1b34397810301c201bc1788fd11c5a133c3db819b01120c5c15f848c8113133c037806711f20dfc055848f011201fc6f580131e51123e47c8ddf00ce152c2b1816b08910c5e7e882b705720b3c185838d1e3218442b1807d09e1071e23584710d52158c170419b8d9a03840818067082612c434380af006a31ec46d88af1f52071c238809504de066c18b448d84be0632245c7c505d111fe15f872f0f663fbc1d8421785aa085c1f0c7af0609085e34e80bd0f0903be1d88eeb130a23fc47c8ddf00560c3415f872f0ea20d3c1a987af07be0f840b786b503e2152c10b80ee88fb382418a446788f609762b282148377097416581ba88c7068c0278ff2833b019c0ce445f80ce3462059c1050165006e01a801a8283043c0a0437b86f63f5a071c0e303450c662a78318853f1a7414f44598e623e92016c0451e01005e00b802c88ab17bc388421d806a0872229c0431c6911460378f68889b010c4f9444184a63cca21ec6bf0ce910ee424802284a30064128443180e23d72125c7fb04950c560828314885f168c14543db9d8a0f6a0f6c1ed0045034e069802285ef0bdc399442b8e6220d21a0c0450681107e0b78912883b03842fe441b849e3cea078c69d01e1103e2678f4c881b010c4ea440b85ae26ba204c6831c790d9e01581e88213042420e42318462008a106c20d06cd1006427802a87ff3fdc28e43f9899e157a152c2a501450fde14d840a87cb1d1c28b43e39ba600aa1dac2551e950ec64b78022875f22dc01143ad8e6e10721d5c29b1cb50e9614d8ba4873f0a6c517439b8c9a00aa170c29b0f45020e14d8082836715440d9405585c201520eac1d50a2d0e5e14d86c487231b443ac438d85361e9a1bbc29b0ce10dce3668363863603842688e2d0c4a144449d8e911c4e301432e898286bb00d4209806f00ce388436681c7925224d423584d1038d0c7e38c84c11b550c76312832902a62daa13dc3f504f50bce209803511250b0e25e8432855b040c6c042a98592050a150c31f1d290a6e41b8019189d0a5639d8f548513159c4624037806e170a142c0351f0d09ee6e6838084cf00ac64a813a84a300ac0bf81831aed08663e18218843f20cc4ea40899066019c397802b02fe07140c0810303f616dc2dc82bf08d212043d787c301121fdc09782b711f23bac6ef89850536112a0fdc02b07ea349a0bdc02b0fe21fd441c8f5a82db01cc142416b88d20284091c02b02463cf40aac899007a10cc79680a302aa020c2b188d90a31055644c86690cda258401585b4828f19b433488390f8628ba091c06f0146133c015806708261a1c01a80af18f622ec4c789d501d63d2402fc02b00be3652075c3f51b9a13d40f580dd1bed028623481230aea11bc05082bf0e5e0b9403384690146))))) (q (q (q (ReplayFast.packedGroup 6 0x1df471540a780662acc061862b00322a0c0e18aa709be2a0c0198aad0c3a0f0454f80a701ad030e41d8ab11572030c3b98ab500662acc445810b94ca073455340c3956200cc55980c301b7036c3e140c381860e34085815515061864556816103522ac45418619155a3dfc222803315662ad42c78161068a0e3416789c51c5a392c7c88683081e1cac4cb81031196099a0b0c575034a1344725415580662acc0e181b907460ea40c1842514ee2a9454f82df053226b2085c377071a175c2e380331566042c54181c30372109453b817d0f0d042e30c83cd1c49030e06188c115722ac40198ab30ee62ad43e580db8b222992061c023107d00ce061803311022ad4015816b14c9030e06180330056036c55a81b70fa2042a06dc03300561edc06d40d980322ad43db87b50e663c8a061c53300562aa4051851709b611b41c7403381861be406c8e2d01862adc015803302aa2ad206cc0c30146148c01580c31552028c23781e509c6072a061cab7005614cc0dd81e103b61a940f281dd01b218241f48357156210b46ba88c101861ccc0b040d980560c3c0d980d883cb12cc55541e18a662adc01581dd021d076e015853308b62adc55684d1155e076c2b085ed00461484145863d0c1e035a0d9c08103661eea0ddc533156e00ac4e389c3155e076c6cb8e2d0f6a06ea0eecaaf03b71d0c0ddcab50102162c53241b781862adc2f7829b0056006419488690baa183c085881d07ea1adc3ed8581067d042e06d802a81870a6c55c802b138e270c42a80c30d6e0a9c18387db03c2042a0aac8510f6a0492019c329005600640aa87d10fee0a6c1fa8ab910aa00ca0aacaa9114200aa06dca6502122acc2f781551562182406d802302d62ad44408761155e0e6c2cf81931552041434786bb00260c5440d82e482d71684557412585362ae206dca6502122acc0aa8ab10c1217bc06d8869024a2ad42d38533155104965328109156617bc06d8155156218244348153138a1d8455781150b3e05bc0ed8aa91506149c092811f0ac22aac01a84b51702005a0aac58b155d036e0a98109156622043238ab501b6165455841098b362aba06dc80901b612bc1c48aaa81b7152c6d7808101b32abc55a85a114c90236046893b1c9600f405184cf0e820384237850c811b153c748808c8113022405180350d3a3a14267840d01a23a442a78ec902ae0c6c14d869b0062010c00c84370cd610cc2678e851c4e01bc28b8d8701d6095421740d19e9209cc00c8154811300d47428e9100860a3406880890a96153c2a9846902d6087c00c8f4080cb3a446cf8065006a034434186e08113010c04440d1808636bc23480070113112c7df8832800f15846d78473000e3682032c04300de040c7d886df0cc6224a02ec2f10d1a005c02e87af0eda0b2412783110146133c6d7803500e2019410a854b0112059c1e4846b088e24b44908e030b263c7a032c76d0592093c18887310146133c6d7803500e206cc23880650112382408280d101b2164c47588ef12ca250c61681e50325036619d8dc3123e05c44c881931859034632a865d0ece0cea044c76d057a36bc209810305ae31e46d28bfc80bb028c2678daf006a151c3d782f1002e1cac3ad805d036611c403280d1022a05bc04488ab115e264441883031d81034626787af05e2005c7048099820a11c401a8547022a05bc04488ab115e22d44c88831128a109c0f281930caa30b2044c54700e20264049824f01ca2fd2032c4710d3a111c4968e911242380c49d8f1f03ca195c7fd405d8eb61cac05184cf1b5e00d42a387af00e20174235869d09ee041408b8215022a004c0d8816f125a377c22e8999012630b407081a280bb1cac05184cf1b5e00d4209854700e20f2408182d71b4e038411086410c5a3ea4455803791f2025411982ba802f022400b86cd006e11a46d7846b1b4d00de1788089050201dc00b86cd01a236bc6d38035006e188439986a303b900de00b80d100ba0bc46d780891d2a36d41fe827500ee1b342a381bb009e04144b6803714623c2438a8065119203fc18a403780ee25b408280a307ca17d406c817101fe278c01b40d9834602fc1d981ea81a30bc4044828100ee005c6da810f1c4a036c01a80d90ac1017617880891d2a0c8415086cd002e151c0fb8daf0146369c01a80b709ce13bc7168a310bca01744348d970212342c31086250ab5022636680170a8e07dc07080891b5e028c068846b041202dc51882851b2d03461788017011236bc01a8413050636d436680e100de151c06881b705120ffc38b873f0206224c63c88ab057a202a144c0a3099e14320dbc06f127a11740db408985e20a0c04486cd01c2005c2a38db508d2043c7168e25050a1a94389882510960a244c882a503661ed404083330f060b3c16b847c854b01bc38b8da10e7e040c179428988d2038403788ab1276144c31287171b42104c01a809501260d1c63c428589a201141eb8a0e81b7005c087846905e20a0c6da80771d2a3f0c31086a500a61c4c1e580da84bf035415280db01fe065a12ec72f004509663418016847f3824167831483cb22840eac62707a106de04a8093049a05bc230400180de22bc45d8000815b01bc49d893d1d0a1174000c0ad000202520cdc33b1e3e11a412e41518d0e1cb43d98c5f0a8a22ca074c5d11bbe) (ReplayFast.packedGroup 6 0x647ab8057007a12cc017807b01b602ec0678607057e1fec12a83b11dd63c12067c017020a15d4704810901de033c0eb81128213088c11480f88177008c01985750f6604140fb84191c1200bc03e8017096603840e580bb03be078c0a4811105fa03be175820501f902ee00b82d515ce2b5c58482430176303a06dc0e1006603ec4ad82f5011d003e12e80330aea38247fa82d50032036c1d78e39056a0af4007833d01ee03bc01e8f61014a252471640a586ae02946d340ef804600cc2a280d50f660b5400c84710852247c490899112a638442d4865d0c3e189c11e8f34801f09742ba82d501b60ad415e8ed3001e002c71c83af004600cc06a8e091fea26744948e110cba03bc138823d11de22fc0848545085211c406a820b00450426704803300ae00f46e78f61013a0fe2077c023006624a41ab80d50032369c6c88e2d1dce00f40528f6081b7008c01985751c123fd416a801911f205dc700899d1c2219742188e2c81ab008c34182f081a3008c16a854d1c2100ce178849102ce00cc18980230d061afc06888eb086103460118f0d142e003c7694033803200cc10c406d8046010615f843a806700cc38b80d1008201b4069c46909a901b60118259002e01b43fd825501dd01b677f858d13c1010638b80d1008201b4019825d08d6394474e8ef501a6264c10b886d027e1dd406a802101fd034e4908e3301a636da068c06d02ce005c12e80d11332085c2348c7100da00643a98e4a81a3011400b85d11bbe0a343a9854b04ee0852020c16705aa0414019802304b2005c12e8013008238240898117057a03441d787fb11f23bac6ef8985051a08b43a840d186c20dd474e883c80db0b540828033002e07dc0118417007a3d5c0248113005e0104704883300da0ebc6e6836106ea20f44ca86bd071622e2036c25d11f205dc6ef899d01a100ce12e8019003a009403b806d1f9e05bc0198005006a012415e82b711f205dc6ef899d04321c5c068c27f042d01b616782d51f6500ce03b801500da005c7e7803301a222ac48f80a7095612cc13b843281a3012415e825d1dd63a141d782b71b9a002c0c280df015620cc38b403380ee01b400b84b50066029e6de88168067005c011825904ba006445588af132220c46d1819b08d23c4410b8466803700cc5598a65014e036c0688121157217fc00d8df9154e07bc17c83c7079a2a940848a9e803700cc53280a701b603440908ab902162ad418080c31566214c42d8ab7154e1adc1dd83b3150607a45528129023e05bc55887970fa61f643af85b3155e2aa444c83db0842006a090c3cf077a07ba085c0d101b600cc559810b10c2215c55383bd1571042e0198ab314ca0bec06880db014e37e455381ef079e0f1c1e68ab9154a2a7c2ff81098fbe0a3c1f78601122d03460618aa305ae29940618aa3024e2a0c0968ab101b6029c0198ab3138e270c14d8ab901a237e41fa833903b2215c4298aa514ee2ad455b83370f2a1e34550876110461b8c375867e81a3036c53280a701862a8c0938a83032e04840958033138a07c40b7806f159629940198ab3021229940538033006a00c4559829b15722a9c42d80db01862a8c0938a83032e04b455887c30ac6051c0688891106632e455685150de1036e06180db154e042c55182d9072a0492085c0c305da036c55380c314ca029c019829b15720e6454f82051c3a2a8427a82bf0045036e00c80c314ca029c201840500460b4c15f8aa31542058417440c394ca029c0198ab30186036c0c981450032008c55182d50536159c55c85a5072a0e7455a8aa7154a220c2018323156e1fec00b40db94ca029c0198a8303d207bc0b783df01b60064201816b074e0b5409240db8066299405381ef03d22acc13083f501b62a8c085815f02aa2a941db8ab910a62adc0b187e70655057e00b87f9156e17dc40f820d0fca20f2085c01d0ffd036e1dc83b301b5030e53280a70066030c0c98b7103de0ee41d983f501b7036c55240c394ca00cc5598ab10b22029c00c80230186057c0858403080a0afc1758aa102c30844166410b94ca00cc5598ab10b22030c16780190bf6029c55382f90216179c6c1862e821729940538033021613d20afca6500662acc558859100321f0c35a410b80460c3415f8aa508760c8c00b40c380322a8c16a87c30719029e0198ab3039a06fc5538a83014e030c0b040a780662acc0df8a83014e0514551810b05aa04242b340a780662acc53281cd037e07245538a8314ee029c0af81ad02c30eec08540a78c2a029a0aac2ab06220dac550410b954600cc5598a65039a07245538a77077e0ce455282ab15420dac06dc3110c75030e0618ab100662acc0858ab902aa2a8c3be80db0719055606180a702aa10940198ab3059e058453281c914ee05ac1ad8ec5154905ae01183af057e0c34735410b80662acc085829b01862ac40198ab310e221dc55b8ab50ef22a8c17f802305d629943a2821303922a84203836b14ed05560198155156505860198ab3035e057c53b81c914c9030e0198ab30032030c3838ab910a6215c42d8ab7156a2a9c18382a707760ce42088aa3154a0db41558aa0818700cc559801901862ae41e1810a82ab073453240c380322ac401981551565029e55880331566030c00c80a70c36186455c815590b62a9c1dd83bf1546)) (q (ReplayFast.packedGroup 6 0x1a74146892d1c0600b400989211ec6377c4cc896308ba1cc412a805701be05c404b84ab0ac2092c3d986831cdd015e0098001032601543d986831b2a3844167877080ab00040c9803d020a01546d78561090612142958527022e07bc16282cb07f608ba01fc06f0026382412380571fea11a401a84b51b4624a445a8e4b0f6a00fc40b804b01be18a40498369083d012e000819307ea003c29c81ea807f091c234801300ae368c725883112f212d43428438805b004c000842f04a60a0a009c6cd000200b438d86a305ca015401f8a810ace0e3404183f70f921f1c0e284a502b2067c0358013009637940cc8032807f1b34000802d0e3615d401f80bb00ba02740c98875001d017601685750d9a00fc79681d1068100fe0828001005a118a01dc68d102a00fa016c105000200b438b803b0346013c14584a502920b6c366805d012202cc796804909120262059c035096211ac0668687084e133c2d8409180ba00b401d81050002068c0278149059e059c39881ff057e0ad40bb899d1e3a30b202ec03b0d9a0004252854b0d1a02440ff82c9102a190c3b680810ce60172048c02d00761b3400081050346013c0a482db094a152c0488f2d0092122416580ce812300040d1804f02920b3c14581670e2e1cc423580cd113e043c1f08c2c807700b438b802b002e000439f803b0d9a038426880c5125a24d4719845d1202293c197809100d63cb402484890582026616380ce80d71c5c343806a812301c412783111cc603bc14b8cc7012101e6000819303f501d60b78342807700b439f8717002e1b342688547018a24b4701845d00760b240248115006a205a01dc0e10e2e041412783110b26025c035848e805b309c366802d009e07e47fa803b0f6601d420b8719007a01e4059809903fe00ba059c6cd005a07e401d8e2d0f6618943e88329016a349204cc69d009e00040d181050e6202fc61682cf113d01d625881d106d100ee01686cd0076205404c807500c1026601d88150592005c366802d01aa1a340278ff503f2000414581a30132033426784ef1d86031c748891d1276075201dc0170d9a00b406a8547009e3fd40fc873103fe03446d7803b01661a7471682cf0f6a09aa06ac04f1fea07e4000828b0e620374072841d12da02fc48e84cf09da13bc00a82cf0aee3b0c250892d1c662492016c6cd002e01c4398800101c203543d980db0d3a153418d804509a236b47c6829f005a24b46ef826f104a05fc719845d1202266470882cf1bb60f7418580ef0f0e0fd407d8329011d03be1ef8001049e0afc7318297069e1fdc6fc40db802e1b3406a80db0e3203bc44c803d013a00ba077ce091fb215ac3528357002e1b3406a80db0e32105c6138e2d0f6618943fb87d1025e19fc52b820f14bd036e3d980e100e21cc4000803518be1514258847102a21a1c06889291242174415e821d047222d44a9898b02de382404a874f1fea09343f88e070f0e0e1a06ac6cd01c204143988017000222842a380d5007a36bc04e82030d1e044c127816f012e22ac7488eeb1b5a08fc49240d58d9a151c45080e1050a026600b86cd1142151c06888151c5a3824450854701a20b2439880010f6a190c09e84cf0131034601a8071049e0c4404a88ab115e389c41885930675033e00080550e361c5411740cd8146035c0348ddc80f30004145804f09da3f643528f970e2615ac01388450e7a19fa03ac03b00020a2c0d1871500ea125c087806901ad01d638a871b0c4a1ed40fc804f0002068c05184e709de1c0c066881b029e349201dc0010516068c61384ed06ae1a947cb8713173e01d403c8845007501860308dae818f391c2bb40ad85921ccc409407b80ea2e3a030c22516a219cc0d9403b807621342f2403b821a15ac1d64033818e00ec117400f80022622005c03d0585000600c80011c95000e15f85890811000600c8e2d00660354001800b00020384268846f00de011408280190966003c13780fd0e461c7446f850d007a24ec7488e851d922654055854b1b9a100c688817f03ce01840a5400f80660354001800b00020384268846f00de011412e802301e6373c7c6803d11763a1475f893b0a16189c2c2858f1dca3d82000c4d108de0114011830d001e02ec03d8e9d015a09541378000815b008c3fd84b30d460a6c186818f0e26082419888d910420c9c66a40018ff612cc15f80e11b9e00040568e851d7e142c7828599081102ee1b18016801700cc011801900160afc05d85450b5e38b205dc00b01ee035401180191eae38b403dc4b30ff63dec20d402f820a2932005c0191c5a03dc0058ec501aa1afc08e400f84ba0b5434e854d113e0342005c0030066141c0118019002e3d5c03b8e5113c23bfc1ac8e4b096a00d422d838919d231441cc83931a1e064414d400380160c4c00b800300ae12cc0fb8ec5061a38241ab8419020a00f4017807b01b609f2001c00b0626005c762830d061600cc2ba80230f66035412e80190a8a00d425a81fd1252174445a898b102e1d543a782bd0fe2392c1c084710006100a005c0331c1215d47fa80230f660b5406a825d0032003c00b80bb0a8a11fc0fe891f124217444c88eeb1d0a254c4c587831da61d3c412800b0fe2392c23883850b52000c09e861f0f1502ee01180330aea1ecc007801703ee041470483570832) (ReplayFast.packedGroup 6 0x38b2013c001006a104c0388047055a05ca00ac001005a00bc02287b10e5a1b3400a81730aa61a746ef899905ae1e1200acc270516005c038841900a61a9403f88f5027a1c4c20e871b04be009400a80270092026c6d08929006a12c47b58112809300044258c270c4a3f742e4853d10d235742ec867e808b0004017810f08d200b414586cd083a0124022855302e602044968e3301e20cb40ff8814808b151c613810f08d2005c3528da10e260344412804480930004366802f021e11a401687b508560004613828b0d1a014c35288f50e261c6c4258fdd04be17244af40458002205416487b90c8616cc17b402f805a00bc00084d51b4e05cc49689211f3900be0008daf005a00d426a8da708d61882016c001005a11a401780451c5a1ec42154045800200bc01684690d9a0384352807f1c5a1ec401b8da108f238c431287d1008a37b418e8b2316523734304853f0af5011600b8001049e1ec415f83110e9623e47758e01130a164c6ca403794520002017c02d08d21b340708547050a0004087854705ae11a4070801700e61a94398802f1c62001c0408037102a0b2432140378002040c1278311166e0252017c0010206151c070801700e6010c2098035015e034431688af102a0b2440b88f9012a110c15d402d9e5a000436684b10146133c070801705ae000401a841300e6010c0818731015e18b427288af006d004e14380fc801f000445a897f11561fec12a8064801b000416b8731134500060098001001a00bc25980450346013c08281c502920b3c01680dd01ca0d9c007824902de07fc78a8440805b000402281a3001a013c0828149059e07143988013005e12cc016871700963d5c01e80490d7e039c0b7809711563bac25686831249012e0068001008a068c0e281670e6212942a58013005e12cc38b8415006a1a1423589270e1e247c03b8e9106f50116009802f096600b400687170002038439f84d1084600f4073816f012e22ac7488e85065e07140b3827f017a0402017c02d001a004c000802f03460a2c27084d51f86035c234848100e2037401f402f805a0034009800100de00bc5408567039e037c0508215007e1202017c00d0e7e01bc01687170026059c02580df005e120401e8049071e011405180e706ea146c061404b801a059c39f806f005a1c5c01580130002064c03c8045006a12d401780dd06ce09840f7816f014e1fe41ef88ab11620bcc4828351055e0d52022c1670e621cfc38b802b0026161c41984810d061fec15f8932805f00d425a803f012a11a445582151d22152c146402d80260954022400d800200bc0d1804f020a3fcc016802f03f2004c1f580010516068c0068c110d7e01c402580e5007e029402b82e700c6125c06b822701fd015e00980a31b5e133c171404b805e00040068c1100e21cc4082802d03f2004c1f5828b034612cc05f891d1b9a003c02582cf019203741928609007e268c0b486c310d23932006c02d005e07e400983eb0966003431380e502e212e404b400d805e07fc3988105005a004c05f82cf001a3d5c01e8f151eea04ca006c02f017e0b3c0ff802d03f2004c1f584b3000200d43428da3123e24a44188eeb116a25e415d8439001a0c946758334809722ac45a8e27132225fc025402f802600b4259800100de0384017829b05ca15d402b809d01f6023c05182090801015e268846f0002064c0a6854b1d923e34748826f12763a64076402f805a03840098057008a0154017809d01f6023c05187f3080100be009802d00ae011402a803d005d015e01680e1002612cc12a805500ae027407d808f02e2028c30582f507c629ea02bc03d020a004c000819300d6015c08986051c5239b2035c73100261ecc34187fb057e1d44782898b1d2226444bd8d9f180a38246164057807a105c08280130ac2044c0bc8e6d200622ac7048e910a9a3b2202ac0e100de11c401f404b8e62004c000819307ea012c35f823b07b20f4c4128e4d059e1ed47748780809700041fa81931b8e3f541ec83d3003a209472682cf1fea3b72022c01300020934129818c805b000401681a30516138433c80d6807f00d425a8c031b4500b601f804500aa00f402b802d11d63afc72580130d061cbc08287b70fea3f32016c013007e011402580df0002015402b80a100d6094c35f82e5053601bc016823b07ba0f540d3878707e60fc406587b70fea120c24287db01ea03641b88b2e80af00f4351800105ca041439982c90ac20eac1128119096e15cc2b688051f290156022804b01be00fc2ba806f002600d425a846d1ec601ac49482531801011601f801300020954022805501be05c402b80a10ff60afc03582930c0901ae0b285230a4a392c28f862915fd015e351800105ca1ccc1d28daf0ac23c8c31483e70a56149c3e08ab3036a2bca02ac045007e15d400082e50026064c02a814d01421fec15f854b00ae24b42c18fd10c0a389c4ba818880af004c341872f00020b9414d8e0312c600b43a887b701d9011601f857500020b94037801308da3d8c0ca891f03263a44713814d0c0a152c2c18164807f041400980010e6200fc20a869d0a9a0114146892d1bbe2484701896313323d8c016805700ba1ecc3418ecb1c223f6c41282cf031a371c1ea878706de1fd46cd405d83a636ba025cdcd0095015e01f80450a9a))) (q (q (ReplayFast.packedGroup 6 0x23ec77587fb0d06380471788ff130a0d3c00187510b42142409b81350eae002411a402f8002040c0028001000e006401c87c3030e010c0174039800200b4003823100460afc3978eeb0ff61a0c2298985000500c67b98000805f08c41698021804223ea016c2f1000d00a6000800705a60102013c067000100867178266803b0014000839f05c20b3c042401386320002003c001000a040c00382bf0e5e004c12a86830ff6008400e8029004e12cc370897512f23bac75f82b90ea207fc3d78316805300140008007057e1cbc0098021003a3f443fd868304aa040c25a886d0dc2048c4ba81ff1ded008600081030d7e17a200ec0050002008400382bf002600743fd868304aa3f442678027096611bc370898102ad009e002800d1d3a0a0c7e886a31b0e147c1c74021800e0afc009801d007a1fec341825508ca12cc01086bf1daa3ab44c14021800200143fd86830d463f4403f815b0dc100762a285ae80270004003872f057e040c00b824f06220ae447c8eeb1c0223fc4c285931c5a1fdc6ca86cd06a60d3c3db816f02e20f7c01581f103d6017c0348ded032d001e00286a30e66004c00387bf073e0b7400e8daf0d2615842c38143021e12242438e9f059613243658278803b00140038013003a028c23a8fd0803b00143df810f0609001e000800500260954399810307fe001c00a84170d26158410084ab0d7e0c444c188eb1c4e3c3473b89751f7e195432f8d9f16720ae41a58206802b0014000800d008e10543518f63006a247c748889302ae01bc03884cf0271001e0008005002609543998419002a119434980070966080435f8071062211044c1816f02e223bc7138eb912ea025421e80dd01c20cd200ac001000a09540818263123e389c00a805503fe3d7c3ab40158002022c26d84928027000400286a30206005c346831100260d1414e800f07ee00a42a582bd056623e47008ddf130619741464013800a000400b831100e2040c1ff801306e62dcc267810f1a6a00d46d74013800a005c127871b184e3e0439986a30832365c0f9826513e227e403f86cd1c4a04f41e2839e801f0014354856307ed003614d80058002001402385530d3a0a344968e3305ae003400780230e5a040c060400f8002003400280470aa61a7414689351cba1c9a006c001001e0b5c00280470aa61a7414689351cba24b420a8015001a30447ed8027059200f46d78ff9021e05fc7dd8116801b00040378005008e154c34e828d125a380c00a8045085e003c49a8e5d020600e405c800d104a05fc0c08b3a801f003c0008005008e154c34e828d125a38cc08182d700ad003e000806f000a011c2a9869d051a24d472e892d1c0638cc20a801502060b5c3988727057631ec3a58605061600c415e8b591e310016000800f000a13b46d3805300260054176810303da014404580770042278477f813d10ce1ae412d835f06b20c22007c015001e12cc00283eb0026013c01140058002003c0708013030e0b64176800501f606a454340058002004c00a81ed000a00b4011802b001e038403781870032181c00e8fd90a963f9402488cf099e04f4074401d803a013443380f8805b003c070806f002600b4000872d0aa20b647f281f5119e39741bf899d03560e846cc400f81ee004a002c001002a00b43fd802f0026061c02182d900de095407084b3001e016c04a8005006a01946d08df3042a0fe42a5804880cb000400a85510276233c72e897b133a367c071402f8002004c16c801509b6028c23d802d038201b2016c02300270004009828b09da00540178053027a00b460886bf05ae23d42a58da708d20114259821b00e2368426380650d061ecc03186db12ae26644ba8bff1b32389c0cb83f5104a08ec1ec4065802a12cc16485610d260aa432184c91ffe1152017c013005a304447a854b1b4e11a4276801508ca392c23d87b5000201140388da3007e248406e89531da21482016c015005e00b412a84b3009d00be00082d700260a2c2768015005a014c09e88f51b4e11a420e806511f217446d18da1098e00ba032c0010206015e39881ff057500be2a380150ba2250413185130ac2187c3138625099239346fc809e805b004c6d38469002a119405889311c95004e0008015008601bc009807f005a03842348045007e00bc341847708f21a947188da10966040c16b804f001a015c35f8063119e23e46c580b909b237340bf837d1c2e079a031c97b0db5015e1418e9d048a1c4c12b886a805f000400a84b3008a001c04a8103115622d44498fb112fe198c36d402d8002004c234801500de119420980350456368a009c0010026028c26784db005e00b41c784570bea00f400a84b301c20114037810305ae399c02b8a1f042a152c024817f030207ea02bcfd5009f000400a86830ff60afc3708efb0e95004e0008015008a028c26d80550aa200bc0708013099e01bc021810305ae2574024817f009e1afc50f816d07ea00346e6826f07a6079c08482ee809f000416b8103002a028c26d803d086e1a5c3d9872d0966133c0228283009639346fc87710e460f6417789a310c60c043fd826d1865012e34187f50c4a0d9437040498002010c43f4045849a094c12a818c805f028c26d8daf005b000401a8413002a12cc070806f0086116405782bd115e202a00ac2f1002a) (ReplayFast.packedGroup 6 0x240bd86830e5e1b7c4ba897d1c4e3be44a18f5f07b6039400387c30c56144c21f850e800f003400280030016003c00980150966304435f83eb00220024341817b0dbe25f475c89751c4e3d7c1ed80e5012e250c00b8469000e072428940078002000c002800b002e003c60886bf00e20fac009801509660044004868302f61b7c4ba8e2704763b7c14583450206001c1f9892f0f0d005e0088304801300143df80088027000400280030016304403880110dce0d14007810305e6247c6d1892701a5004600180050002002c006800f02060044023854f00261a8c608828b07d6141c35f80150966005c341872f0036055c26780a31c4a018c0408677119e23e4205801d0576054c1ed401b8016003400180010022153c0098015002e3044038800f0d7e0fac1458047020624b449a8e0312ee39747af823b04820f6c3c38153000d005e6d7808100110056006800b051600f427084d51dc614a465c401380160004008800f02060a8c00a40118006002c00680050002003c6d38f7f00fe152c00882d109660204608828b07d6002435f80711dc6107434186db12fa3e246d540118006002c0078da708d2368c418897911a23042007c00300160014009801b100e003c01e8719063e32e425d8b7309de3a34008400f8002002c002801700e2004c00f86e7068a040c1798687123e3c7c007401f8006001473d4013800a002c007801f08de004c01e871916e638b4267862500623a4465c893b0dd1004e000854f008e0d34009401f800a002c2768b728037002c001810702ea068403d4013800a000c01d400f800a002c2708b7280170004002800d0016010c03780e1001e061c3518013004e02ac1378271099e3a743894013800a0004009800f00321f0c1698187008622ec72f810304cd004e007806f0016004c00d827111aa3854013401b800a0034000801f003611a4005801309661a8c00782d3030e038403780431d3a1c4c081826f004e22ec7428e5f12763f9409885910a25007e000801b0016004c259800f030e038428a807f13ca06f40348a8e803700140008013001e061c00c800b01c201bc02180a3099e02ac45d88311cbe39dc01880231dce3f9401e84370a963fa41cb808300b2122a009c2f1001f00040018005001603840378043002600ac351800f0966011400d8469007e3684268802f117622e473b8977089606c46cf817b07ed006e0008005001e004c00580a30246133c39981410f7e071c46f400f800a004c00580e100de309c00d80a31c4a11a4137800f007a1c646d08cb909a2062c2558e850561003e00080050036028c009810300de002c02182f306ba247c04d800e80370004009802b001603840378043099e00bc45d8e85015e24ec01e8f2d0e3232e4234811a802700140018001004a3f440098e2d0d7e002c02284b30206117c014868300c6233c00d80e108d2007c26884790f0e01bc02186db12ea25f471389431d7210bc11d8513012e001c30f81c91bda13d2014c00300162034030401f8002003400180051fa238b435f800b008605b41378ee31ce214343418dd11279004e00280251fa2006c234800b01c2189400984b3008a1afc28986231b19004e00280010006002c3128025003611a40708c270e3638942a1826f050e20bc01480130e321edc01684d108f237b411b803307e200d445d8e8512aa24ec28984ab0aae16a42d68fe902a6007c4a540358002000c00580e100de010c22880a91b9a34fa016c0010016038402187d50a2100a6000810300160384037804309623edc49f8512804b006c234800b01c201bc267807f041200c449a8e91149e24ec017861f0c16142c43483828037002c07080a3099e009401484b3008a015401e8daf0d06012c21b800100060114021800b01c21afc259806f0d2e1c8c13486db003625d44be80fb1d0a250c7dc80ea805300143518c27005200b4796402f8002000c0058043089a03aa016c00b08e200da014c003000a028c0058733114236bc2a3868d015a02dc44a40258006002c00b8fd5008a009403e8055010d004e00280030e662054112400b81ee002a008c2950bc9002e0028001005e00a472580010016133c0518469006a00b42a7802f02061edc0088e4112d63b42008c00100061edc241854f07ea37340088013001a35a467d853310b63582008c0030002373429f85790c6e18540f5400b8002000c016806f0206010c008800b08d2055c49a8a4f0a6603aa005c0030002040c01680111b9a00bc01a803d011a10dc005868b002715243ed401180023904730840c801700140008003005e002c01a802d05221a0c008872f007a01bc08187b70fea10dc044866d072e26142058ecd0ea225744d18819057a09ea008c003001a00042a7841500de040c0218011114e18b44778935119e004c14684d9008a197411d842f1f9500d602e802f800a000c000802d082a01bc0818043006a02bc0ce88a71176133c49a840d01d600ac2368156805b0004002810308ca136c0ce40298902048c2c34009800a000c39982a8800f003400083d507b20b3c0bf8130800700140008003000e00643e18345005600bc7a3802d04aa040c118802305a60afc47d8eeb0ff638bc47f826706a60d3c0bf818300e9000e0008005000e00bc7a3802d04aa040c118802305a60afc397802911f2)) (q (ReplayFast.packedGroup 2 0x1f0a006c00b000200141a2400b8022002400680070002002c00a850705a6003c47c8ddf02ae133c00940158012003400880070002002c2768013827207b4716400f8002001c005800f02060572008c0050d45003e011800680130064003c0030016003400280110dce10540078c1107d61afc00980150966) (ReplayFast.packedGroup 1 0x180010012003400580050206008400740038002002c003800304a1002600082d3000d001600580050012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529996 : (runProg 6 (evenMask 217) (nextS,get4 nextS 0) p529996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h10 h25 h55 h76 h106 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s529996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3188,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z924 84),Z4324,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1646,Z5365,Z1646,Z1646⟩,(R u45 Z2386 45)⟩,⟨⟨(R u6 Z249 6),Z3302,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1169,Z4766,Z1169,Z1169⟩,⟨Z1855,Z5560,Z1855,Z1855⟩,Z2522⟩,⟨⟨Z406,Z3599,Z406,Z406⟩,⟨(R u84 Z1429 84),Z4868,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,(R u120 (R u119 Z2818 119) 120)⟩,⟨⟨Z729,Z3823,Z729,Z729⟩,⟨Z1549,Z5163,Z1549,Z1549⟩,⟨Z2241,Z5883,Z2241,Z2241⟩,Z3021⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3209,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1015 84),Z4490,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1723,Z5395,Z1723,Z1723⟩,Z2440⟩,⟨⟨Z308,Z3324,Z308,Z308⟩,⟨(R u84 Z1220 84),Z4785,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u109 Z1905 109),Z5620,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2603 113)⟩,⟨⟨Z515,Z3633,Z515,Z515⟩,⟨Z1488,Z4889,Z1488,Z1488⟩,⟨Z2063,Z5776,Z2063,Z2063⟩,(R u120 (R u119 Z2874 119) 120)⟩,⟨⟨Z764,Z3860,Z764,Z764⟩,⟨Z1568,Z5221,Z1568,Z1568⟩,Z2258,Z3045⟩⟩,⟨⟨⟨Z88,(R u119 Z3248 119),Z88,Z88⟩,⟨Z1058,Z4626,Z1058,Z1058⟩,⟨Z1773,Z5445,Z1773,Z1773⟩,Z2478⟩,⟨⟨Z335,Z3390,Z335,Z335⟩,⟨(R u74 Z1326 74),Z4805,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z1967,Z5650,Z1967,Z1967⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z555,Z3692,Z555,Z555⟩,⟨Z1513,(R Z4966 u76 76),Z1513,Z1513⟩,⟨(R u109 Z2128 109),Z5815,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2952⟩,⟨⟨Z785,Z3984,Z785,Z785⟩,⟨Z1588,Z5265,Z1588,Z1588⟩,(R u45 Z2299 45),Z3082⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3283,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1117,Z4726,Z1117,Z1117⟩,⟨Z1813,Z5494,Z1813,Z1813⟩,(R u49 Z2499 49)⟩,⟨⟨(R u6 Z357 6),Z3472,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1384,Z4837,Z1384,Z1384⟩,⟨(R u119 Z2013 119),Z5697,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2760 u56 56)⟩,⟨⟨(R u109 Z653 109),Z3761,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1532,(R Z5033 u76 76),Z1532,Z1532⟩,⟨Z2222,Z5854,Z2222,Z2222⟩,Z2985⟩,⟨⟨Z817,(R Z4102 u76 76),Z817,Z817⟩,⟨Z1609,Z5311,Z1609,Z1609⟩,(R u109 Z2326 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3195,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4338,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1654,Z5370,Z1654,Z1654⟩,(R u109 Z2409 109)⟩,⟨⟨(R u6 Z261 6),(R u120 Z3307 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u119 Z1174 119),Z4772,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1859,Z5579,Z1859,Z1859⟩,(R u113 Z2550 113)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3604,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1443 u76 76),Z4873,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2051 u56 56),Z5755,(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u120 (R u119 Z2822 119) 120)⟩,⟨⟨Z746,Z3845,Z746,Z746⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨Z2245,Z5888,Z2245,Z2245⟩,Z3025⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3233 u55 55),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z4530,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1736,Z5406,Z1736,Z1736⟩,Z2454⟩,⟨⟨Z321,Z3328,Z321,Z321⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4789,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1920,Z5629,Z1920,Z1920⟩,(R u113 Z2615 113)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨Z1497,Z4895,Z1497,Z1497⟩,⟨(R u120 Z2068 120),Z5782,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2892 120)⟩,⟨⟨Z771,Z3875,Z771,Z771⟩,⟨Z1573,Z5239,Z1573,Z1573⟩,Z2263,Z3049⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u119 Z3255 119),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1074,Z4640,Z1074,Z1074⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,Z2482⟩,⟨⟨Z342,Z3422,Z342,Z342⟩,⟨(R u74 Z1333 74),Z4811,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R Z1974 u70 70),(R Z5656 u106 106),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R Z559 u76 76),Z3708,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1518,(R (R Z4984 u76 76) u106 106),Z1518,Z1518⟩,⟨(R Z2159 u10 10),Z5825,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2962⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,⟨Z1592,Z5280,Z1592,Z1592⟩,(R u109 Z2314 109),Z3088⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3288 u56 56),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1125 u70 70),(R Z4743 u76 76),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,(R u113 Z2506 113)⟩,⟨⟨Z384,Z3519,Z384,Z384⟩,⟨(R Z1388 u89 89),Z4841,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u119 Z2020 119),Z5708,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2770⟩,⟨⟨(R u109 Z663 109),Z3765,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1537,(R Z5046 u76 76),Z1537,Z1537⟩,⟨Z2229,Z5861,Z2229,Z2229⟩,(R Z2995 u106 106)⟩,⟨⟨(R Z825 u76 76),Z4216,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1628,Z5322,Z1628,Z1628⟩,(R u45 Z2335 45),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3200,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z1007 84),Z4422,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1658,Z5379,Z1658,Z1658⟩,(R u109 Z2419 109)⟩,⟨⟨(R u6 Z268 6),Z3313,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R u20 Z1188 20),Z4776,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1866,Z5597,Z1866,Z1866⟩,(R u113 Z2555 113)⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3610,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R u25 Z1452 25),Z4877,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨(R Z2055 u56 56),(R Z5761 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u119 Z2833 119)⟩,⟨⟨Z755,Z3850,Z755,Z755⟩,⟨Z1557,Z5199,Z1557,Z1557⟩,Z2249,Z3031⟩⟩,⟨⟨⟨Z35,Z3238,Z35,Z35⟩,⟨Z1023,Z4556,Z1023,Z1023⟩,⟨(R Z1759 u106 106),Z5411,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2466⟩,⟨⟨Z325,Z3376,Z325,Z325⟩,⟨(R u25 Z1247 25),Z4793,(R u25 Z1247 25),(R u25 Z1247 25)⟩,⟨(R u6 Z1937 6),(R Z5636 u106 106),(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R u120 (R u84 Z2667 84) 120)⟩,⟨⟨Z533,Z3647,Z533,Z533⟩,⟨Z1501,Z4902,Z1501,Z1501⟩,⟨(R u120 Z2072 120),(R Z5796 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,⟨Z1579,Z5249,Z1579,Z1579⟩,Z2274,Z3053⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3265,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,Z4674,Z1085,Z1085⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,Z2486⟩,⟨⟨Z347,Z3428,Z347,Z347⟩,⟨(R u25 Z1344 25),Z4821,(R u25 Z1344 25),(R u25 Z1344 25)⟩,⟨Z1984,Z5674,Z1984,Z1984⟩,(R u113 Z2726 113)⟩,⟨⟨Z564,Z3725,Z564,Z564⟩,⟨Z1524,(R Z4990 u76 76),Z1524,Z1524⟩,⟨Z2199,Z5830,Z2199,Z2199⟩,Z2968⟩,⟨⟨Z799,(R Z4023 u106 106),Z799,Z799⟩,⟨Z1599,Z5286,Z1599,Z1599⟩,(R u109 Z2318 109),Z3099⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3294,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1143,(R Z4748 u76 76),Z1143,Z1143⟩,⟨Z1829,Z5515,Z1829,Z1829⟩,(R u113 Z2511 113)⟩,⟨⟨Z389,Z3525,Z389,Z389⟩,⟨Z1392,Z4853,Z1392,Z1392⟩,⟨Z2025,Z5726,Z2025,Z2025⟩,(R u120 Z2774 120)⟩,⟨⟨(R u6 Z685 6),Z3773,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1541,Z5077,Z1541,Z1541⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,Z2999⟩,⟨⟨(R Z829 u76 76),Z4266,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1633,Z5346,Z1633,Z1633⟩,(R u109 Z2359 109),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3205,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1011 84),Z4447,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5388,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 Z2423 109)⟩,⟨⟨(R u6 Z272 6),Z3320,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨(R u84 Z1213 84),Z4781,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1870,Z5605,Z1870,Z1870⟩,Z2574⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3618,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1477,Z4882,Z1477,Z1477⟩,⟨(R u120 Z2059 120),Z5766,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u120 (R u119 Z2869 119) 120)⟩,⟨⟨Z759,Z3855,Z759,Z759⟩,⟨Z1562,Z5213,Z1562,Z1562⟩,Z2254,Z3037⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3244,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u17 17),Z4572,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1763 u106 106),Z5437,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2472⟩,⟨⟨Z331,Z3384,Z331,Z331⟩,⟨(R u25 (R Z1260 u17 17) 25),Z4798,(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨Z1953,Z5642,Z1953,Z1953⟩,(R u120 (R u84 Z2673 84) 120)⟩,⟨⟨Z537,Z3688,Z537,Z537⟩,⟨Z1507,(R Z4935 u76 76),Z1507,Z1507⟩,⟨(R u120 Z2076 120),Z5806,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u113 Z2930 113)⟩,⟨⟨Z781,Z3888,Z781,Z781⟩,⟨Z1584,Z5260,Z1584,Z1584⟩,(R (R Z2291 u76 76) u106 106),Z3078⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3271,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z4699,Z1106,Z1106⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,(R u49 Z2492 49)⟩,⟨⟨Z351,Z3439,Z351,Z351⟩,⟨Z1360,Z4830,Z1360,Z1360⟩,⟨Z2007,Z5681,Z2007,Z2007⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z589 u10 10),Z3732,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1528,(R Z5018 u76 76),Z1528,Z1528⟩,⟨Z2218,(R Z5841 u106 106),Z2218,Z2218⟩,Z2973⟩,⟨⟨Z806,Z4032,Z806,Z806⟩,⟨Z1603,Z5298,Z1603,Z1603⟩,(R u109 Z2322 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u120 Z3298 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1164 119),Z4756,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1848,Z5522,Z1848,Z1848⟩,(R u113 Z2517 113)⟩,⟨⟨(R Z402 u70 70),Z3559,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u20 Z1411 20),Z4859,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2034,Z5738,Z2034,Z2034⟩,Z2785⟩,⟨⟨(R u74 Z710 74),Z3813,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1545,Z5127,Z1545,Z1545⟩,⟨Z2237,Z5878,Z2237,Z2237⟩,Z3009⟩,⟨⟨(R u84 Z920 84),Z4274,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1638,Z5358,Z1638,Z1638⟩,(R Z2381 u106 106),Z3173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3189,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z4330,Z934,Z934⟩,⟨Z1648,(R Z5366 u106 106),Z1648,Z1648⟩,(R u45 Z2396 45)⟩,⟨⟨(R u6 Z258 6),Z3303,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u119 Z1170 119),Z4768,(R u119 Z1170 119),(R u119 Z1170 119)⟩,⟨Z1856,(R Z5566 u106 106),Z1856,Z1856⟩,(R u49 Z2527 49)⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3601,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u84 Z1431 84),(R Z4869 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2043,Z5746,Z2043,Z2043⟩,(R u120 (R u119 Z2819 119) 120)⟩,⟨⟨Z730,Z3830,Z730,Z730⟩,⟨Z1550,Z5169,Z1550,Z1550⟩,⟨Z2242,Z5884,Z2242,Z2242⟩,Z3022⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),Z4494,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1733,(R Z5397 u106 106),Z1733,Z1733⟩,Z2443⟩,⟨⟨Z309,Z3325,Z309,Z309⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4786,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u109 Z1906 109),Z5622,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨Z516,Z3635,Z516,Z516⟩,⟨(R Z1494 u89 89),Z4891,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨(R u120 Z2064 120),Z5778,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u120 (R u119 Z2875 119) 120)⟩,⟨⟨Z767,Z3861,Z767,Z767⟩,⟨Z1569,Z5226,Z1569,Z1569⟩,Z2260,Z3046⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3250,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1063,Z4628,Z1063,Z1063⟩,⟨Z1775,Z5446,Z1775,Z1775⟩,Z2479⟩,⟨⟨Z336,Z3392,Z336,Z336⟩,⟨Z1327,Z4807,Z1327,Z1327⟩,⟨Z1971,Z5651,Z1971,Z1971⟩,(R u113 Z2712 113)⟩,⟨⟨Z556,Z3694,Z556,Z556⟩,⟨Z1515,(R Z4970 u76 76),Z1515,Z1515⟩,⟨(R Z2133 u106 106),(R Z5817 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2958⟩,⟨⟨Z787,Z3986,Z787,Z787⟩,⟨Z1589,Z5266,Z1589,Z1589⟩,(R u45 Z2300 45),Z3084⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z3285 u56 56),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1120,(R Z4734 u76 76),Z1120,Z1120⟩,⟨Z1814,Z5500,Z1814,Z1814⟩,(R u49 Z2500 49)⟩,⟨⟨Z362,Z3473,Z362,Z362⟩,⟨Z1385,Z4838,Z1385,Z1385⟩,⟨(R u119 Z2015 119),Z5699,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u120 Z2762 120)⟩,⟨⟨(R u109 Z654 109),Z3762,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1534,(R (R Z5036 u76 76) u106 106),Z1534,Z1534⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,Z2990⟩,⟨⟨Z818,Z4152,Z818,Z818⟩,⟨Z1610,Z5316,Z1610,Z1610⟩,(R u109 Z2327 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3196,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,Z4340,Z988,Z988⟩,⟨Z1655,Z5371,Z1655,Z1655⟩,(R u109 Z2410 109)⟩,⟨⟨(R u6 Z262 6),(R u120 Z3308 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u119 Z1175 119),Z4773,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1861,Z5584,Z1861,Z1861⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z443 65),Z3606,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,Z4874,Z1447,Z1447⟩,⟨Z2052,Z5756,Z2052,Z2052⟩,(R u120 (R u119 Z2823 119) 120)⟩,⟨⟨Z751,Z3847,Z751,Z751⟩,⟨Z1554,Z5184,Z1554,Z1554⟩,⟨Z2246,Z5889,Z2246,Z2246⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3235 u55 55),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z4532,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1737,Z5407,Z1737,Z1737⟩,Z2455⟩,⟨⟨Z322,Z3372,Z322,Z322⟩,⟨(R u25 Z1236 25),Z4790,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1924,Z5631,Z1924,Z1924⟩,(R u113 Z2617 113)⟩,⟨⟨Z520,Z3642,Z520,Z520⟩,⟨(R Z1498 u89 89),Z4896,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2069,Z5786,Z2069,Z2069⟩,Z2893⟩,⟨⟨Z772,Z3876,Z772,Z772⟩,⟨Z1574,Z5244,Z1574,Z1574⟩,Z2267,Z3050⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u119 Z3257 119),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,Z4648,Z1075,Z1075⟩,⟨Z1788,Z5453,Z1788,Z1788⟩,Z2483⟩,⟨⟨Z343,Z3424,Z343,Z343⟩,⟨(R u74 Z1334 74),Z4815,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R Z1975 u70 70),Z5660,(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R Z560 u76 76),Z3710,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1519,(R Z4985 u76 76),Z1519,Z1519⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,Z2963⟩,⟨⟨Z795,Z4015,Z795,Z795⟩,⟨Z1595,Z5282,Z1595,Z1595⟩,(R u109 Z2315 109),Z3090⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3289 u56 56),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1127 u70 70),(R (R Z4744 u76 76) u106 106),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,(R u113 Z2507 113)⟩,⟨⟨Z386,Z3521,Z386,Z386⟩,⟨(R Z1389 u89 89),Z4843,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2021,Z5711,Z2021,Z2021⟩,(R u120 Z2771 120)⟩,⟨⟨(R u109 Z664 109),Z3767,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1538,(R Z5048 u76 76),Z1538,Z1538⟩,⟨Z2230,Z5862,Z2230,Z2230⟩,(R Z2996 u106 106)⟩,⟨⟨(R Z826 u76 76),Z4220,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1629,Z5329,Z1629,Z1629⟩,(R u45 Z2336 45),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3201,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),Z4434,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5382,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u109 Z2420 109)⟩,⟨⟨(R u6 Z269 6),Z3317,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u20 Z1193 20),(R Z4777 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1867,Z5600,Z1867,Z1867⟩,(R u113 Z2556 113)⟩,⟨⟨(R (R (R u74 Z507 74) u76 76) u106 106),Z3612,(R (R (R u74 Z507 74) u76 76) u106 106),(R (R (R u74 Z507 74) u76 76) u106 106)⟩,⟨(R u25 Z1458 25),Z4878,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R Z2056 u56 56),Z5762,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u119 Z2839 119)⟩,⟨⟨Z756,Z3852,Z756,Z756⟩,⟨Z1558,Z5206,Z1558,Z1558⟩,Z2250,Z3032⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u119 Z3239 119),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1025,Z4558,Z1025,Z1025⟩,⟨(R Z1760 u106 106),Z5415,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2467⟩,⟨⟨Z326,Z3378,Z326,Z326⟩,⟨(R u25 (R Z1256 u17 17) 25),Z4794,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨(R u6 Z1940 6),Z5638,(R u6 Z1940 6),(R u6 Z1940 6)⟩,(R u84 Z2669 84)⟩,⟨⟨Z534,Z3649,Z534,Z534⟩,⟨Z1504,(R Z4916 u76 76),Z1504,Z1504⟩,⟨(R u120 Z2073 120),Z5802,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z776,Z3885,Z776,Z776⟩,⟨Z1580,Z5253,Z1580,Z1580⟩,Z2276,Z3055⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3267,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u6 Z1086 6),Z4675,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1797,Z5468,Z1797,Z1797⟩,Z2487⟩,⟨⟨Z348,Z3430,Z348,Z348⟩,⟨(R u25 Z1353 25),Z4824,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨(R Z2001 u55 55),Z5675,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2734⟩,⟨⟨Z572,Z3726,Z572,Z572⟩,⟨Z1525,(R Z5006 u76 76),Z1525,Z1525⟩,⟨Z2209,Z5835,Z2209,Z2209⟩,Z2969⟩,⟨⟨Z801,Z4026,Z801,Z801⟩,⟨Z1600,Z5287,Z1600,Z1600⟩,(R u109 Z2319 109),Z3100⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u120 Z3295 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1157,(R Z4749 u76 76),Z1157,Z1157⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,(R u113 Z2512 113)⟩,⟨⟨Z397,Z3553,Z397,Z397⟩,⟨(R Z1393 u89 89),Z4854,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2030,Z5729,Z2030,Z2030⟩,(R u120 Z2775 120)⟩,⟨⟨(R u74 Z698 74),Z3774,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1542,Z5078,Z1542,Z1542⟩,⟨Z2234,Z5874,Z2234,Z2234⟩,Z3005⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1634,Z5347,Z1634,Z1634⟩,(R u109 Z2363 109),Z3163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1012 84),Z4450,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5389,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 Z2424 109)⟩,⟨⟨(R u6 Z273 6),Z3321,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨(R u84 Z1214 84),Z4782,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,Z2575⟩,⟨⟨(R (R (R u74 Z511 74) u76 76) u106 106),Z3619,(R (R (R u74 Z511 74) u76 76) u106 106),(R (R (R u74 Z511 74) u76 76) u106 106)⟩,⟨Z1481,(R Z4883 u106 106),Z1481,Z1481⟩,⟨Z2060,Z5767,Z2060,Z2060⟩,(R u120 (R u119 Z2870 119) 120)⟩,⟨⟨Z760,Z3856,Z760,Z760⟩,⟨Z1563,Z5214,Z1563,Z1563⟩,Z2255,Z3038⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u119 Z3245 119),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1048 u17 17),Z4598,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,Z2473⟩,⟨⟨Z332,Z3385,Z332,Z332⟩,⟨(R u25 (R Z1261 u17 17) 25),Z4801,(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨Z1956,Z5644,Z1956,Z1956⟩,(R u84 Z2674 84)⟩,⟨⟨Z538,Z3689,Z538,Z538⟩,⟨Z1509,(R Z4941 u76 76),Z1509,Z1509⟩,⟨(R u45 Z2084 45),Z5808,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z782,Z3978,Z782,Z782⟩,⟨Z1585,(R Z5261 u106 106),Z1585,Z1585⟩,(R (R Z2292 u76 76) u106 106),Z3079⟩⟩,⟨⟨⟨Z139,Z3274,Z139,Z139⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨Z1808,Z5487,Z1808,Z1808⟩,(R u49 Z2493 49)⟩,⟨⟨Z352,Z3467,Z352,Z352⟩,⟨Z1373,Z4832,Z1373,Z1373⟩,⟨(R u119 Z2009 119),(R Z5690 u106 106),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z591 u10 10),Z3756,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1529,(R Z5023 u76 76),Z1529,Z1529⟩,⟨Z2219,(R Z5842 u106 106),Z2219,Z2219⟩,Z2976⟩,⟨⟨Z807,(R Z4058 u76 76),Z807,Z807⟩,⟨Z1604,Z5302,Z1604,Z1604⟩,(R u109 Z2323 109),Z3104⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u120 Z3299 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u119 Z1165 119),Z4759,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z1849,Z5543,Z1849,Z1849⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z403 u70 70),Z3560,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u20 Z1414 20),Z4860,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2035,Z5740,Z2035,Z2035⟩,(R u120 (R u119 Z2815 119) 120)⟩,⟨⟨(R u74 Z716 74),Z3814,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1546,Z5132,Z1546,Z1546⟩,⟨Z2238,Z5880,Z2238,Z2238⟩,Z3016⟩,⟨⟨(R u84 Z921 84),(R Z4286 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1640,Z5361,Z1640,Z1640⟩,(R u45 Z2383 45),Z3176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3191,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z967 84),Z4332,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1651,Z5367,Z1651,Z1651⟩,(R u45 Z2397 45)⟩,⟨⟨(R u6 Z259 6),(R u120 Z3304 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u119 Z1171 119),Z4770,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,(R u49 Z2528 49)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3602,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1435 84),Z4870,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2045,Z5753,Z2045,Z2045⟩,(R u120 (R u119 Z2820 119) 120)⟩,⟨⟨Z732,Z3842,Z732,Z732⟩,⟨Z1551,Z5178,Z1551,Z1551⟩,⟨Z2243,Z5885,Z2243,Z2243⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z4514,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1734,Z5403,Z1734,Z1734⟩,Z2452⟩,⟨⟨Z310,Z3326,Z310,Z310⟩,⟨(R u84 Z1225 84),Z4787,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z1911 109),Z5624,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨Z517,Z3637,Z517,Z517⟩,⟨(R Z1495 u89 89),Z4892,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u120 Z2066 120),Z5780,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u120 (R u119 Z2876 119) 120)⟩,⟨⟨Z768,Z3866,Z768,Z768⟩,⟨Z1571,Z5233,Z1571,Z1571⟩,Z2261,Z3047⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u119 Z3252 119),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1071,Z4630,Z1071,Z1071⟩,⟨Z1782,Z5449,Z1782,Z1782⟩,Z2480⟩,⟨⟨Z340,Z3395,Z340,Z340⟩,⟨(R u74 Z1330 74),Z4808,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z1972 u70 70),Z5652,(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u113 Z2713 113)⟩,⟨⟨Z557,Z3696,Z557,Z557⟩,⟨Z1516,(R Z4973 u76 76),Z1516,Z1516⟩,⟨Z2150,(R Z5820 u106 106),Z2150,Z2150⟩,Z2959⟩,⟨⟨Z788,Z3987,Z788,Z788⟩,⟨Z1590,Z5267,Z1590,Z1590⟩,(R u45 Z2304 45),Z3085⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3286 u56 56),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1123 u70 70),(R Z4735 u76 76),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,(R u49 Z2502 49)⟩,⟨⟨(R u6 Z368 6),Z3475,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1386,Z4839,Z1386,Z1386⟩,⟨Z2016,Z5701,Z2016,Z2016⟩,(R u120 Z2763 120)⟩,⟨⟨(R u109 Z659 109),Z3763,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1535,(R Z5042 u76 76),Z1535,Z1535⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,(R Z2993 u106 106)⟩,⟨⟨Z819,Z4170,Z819,Z819⟩,⟨Z1616,Z5318,Z1616,Z1616⟩,(R u109 Z2328 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3197,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1000 20),Z4350,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1656,Z5372,Z1656,Z1656⟩,(R u109 Z2411 109)⟩,⟨⟨(R u6 Z263 6),Z3309,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1176,Z4774,Z1176,Z1176⟩,⟨Z1862,Z5593,Z1862,Z1862⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z447 65),Z3608,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u25 Z1448 25),Z4875,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨(R Z2053 u56 56),Z5758,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u119 Z2827 119)⟩,⟨⟨Z752,Z3848,Z752,Z752⟩,⟨Z1555,Z5191,Z1555,Z1555⟩,⟨Z2247,Z5890,Z2247,Z2247⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3236 u55 55),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z4534,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1750,Z5409,Z1750,Z1750⟩,Z2457⟩,⟨⟨Z323,Z3373,Z323,Z323⟩,⟨(R u25 Z1238 25),Z4791,(R u25 Z1238 25),(R u25 Z1238 25)⟩,⟨(R u6 Z1928 6),(R Z5632 u106 106),(R u6 Z1928 6),(R u6 Z1928 6)⟩,(R u20 Z2648 20)⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,⟨(R Z1499 u89 89),Z4897,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u120 Z2070 120),Z5790,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z773,Z3880,Z773,Z773⟩,⟨Z1575,Z5246,Z1575,Z1575⟩,Z2268,Z3051⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3260,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,(R Z4651 u106 106),Z1076,Z1076⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,Z2484⟩,⟨⟨Z344,Z3425,Z344,Z344⟩,⟨(R Z1336 u89 89),Z4817,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨(R Z1976 u70 70),Z5661,(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨(R Z561 u76 76),Z3719,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1521,(R Z4986 u76 76),Z1521,Z1521⟩,⟨Z2197,Z5827,Z2197,Z2197⟩,Z2965⟩,⟨⟨Z796,Z4016,Z796,Z796⟩,⟨Z1596,Z5283,Z1596,Z1596⟩,(R u109 Z2316 109),Z3091⟩⟩,⟨⟨⟨Z194,(R Z3290 u56 56),Z194,Z194⟩,⟨(R Z1128 u70 70),(R Z4745 u76 76),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1820,Z5512,Z1820,Z1820⟩,(R u113 Z2508 113)⟩,⟨⟨Z387,Z3522,Z387,Z387⟩,⟨(R Z1390 u89 89),Z4850,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u119 Z2022 119),Z5712,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u120 Z2772 120)⟩,⟨⟨Z665,Z3769,Z665,Z665⟩,⟨Z1539,(R Z5049 u76 76),Z1539,Z1539⟩,⟨Z2231,Z5866,Z2231,Z2231⟩,(R Z2997 u106 106)⟩,⟨⟨Z827,Z4234,Z827,Z827⟩,⟨Z1630,Z5341,Z1630,Z1630⟩,(R u109 Z2357 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3202,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1009 84),(R Z4442 u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5384,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u109 Z2421 109)⟩,⟨⟨(R u6 Z270 6),Z3318,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u20 Z1199 20),Z4778,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1868,Z5602,Z1868,Z1868⟩,(R u113 Z2557 113)⟩,⟨⟨(R (R (R u74 Z508 74) u76 76) u106 106),Z3613,(R (R (R u74 Z508 74) u76 76) u106 106),(R (R (R u74 Z508 74) u76 76) u106 106)⟩,⟨Z1475,Z4880,Z1475,Z1475⟩,⟨Z2057,Z5763,Z2057,Z2057⟩,(R u120 (R u119 Z2867 119) 120)⟩,⟨⟨Z757,Z3853,Z757,Z757⟩,⟨Z1560,Z5209,Z1560,Z1560⟩,Z2252,Z3033⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3241,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1044 u17 17),Z4560,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,Z2468⟩,⟨⟨Z328,Z3380,Z328,Z328⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4796,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨(R u6 Z1943 6),Z5640,(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R u84 Z2670 84)⟩,⟨⟨Z535,Z3651,Z535,Z535⟩,⟨Z1505,(R Z4931 u76 76),Z1505,Z1505⟩,⟨Z2074,Z5804,Z2074,Z2074⟩,(R u113 Z2924 113)⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,⟨Z1582,Z5255,Z1582,Z1582⟩,Z2285,Z3058⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3268,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u6 Z1096 6),Z4676,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1798,Z5472,Z1798,Z1798⟩,(R u49 Z2490 49)⟩,⟨⟨Z349,Z3433,Z349,Z349⟩,⟨(R u25 Z1354 25),Z4826,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨(R Z2003 u55 55),Z5678,(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z2742⟩,⟨⟨Z575,Z3727,Z575,Z575⟩,⟨Z1526,(R Z5007 u76 76),Z1526,Z1526⟩,⟨Z2210,Z5836,Z2210,Z2210⟩,Z2970⟩,⟨⟨Z802,Z4027,Z802,Z802⟩,⟨Z1601,Z5289,Z1601,Z1601⟩,(R u109 Z2320 109),Z3101⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3296,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1158,Z4751,Z1158,Z1158⟩,⟨Z1846,Z5519,Z1846,Z1846⟩,(R u113 Z2514 113)⟩,⟨⟨(R Z400 u70 70),Z3555,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u20 Z1402 20),Z4857,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2031,Z5730,Z2031,Z2031⟩,(R u120 Z2776 120)⟩,⟨⟨(R u74 Z703 74),Z3810,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1543,Z5113,Z1543,Z1543⟩,⟨Z2235,Z5876,Z2235,Z2235⟩,Z3006⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4271,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1635,Z5352,Z1635,Z1635⟩,(R u109 Z2364 109),Z3169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1013 84),Z4451,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5391,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2433⟩,⟨⟨Z300,Z3322,Z300,Z300⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4783,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u45 Z1873 45),Z5612,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u49 Z2589 49)⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨Z1482,(R Z4884 u106 106),Z1482,Z1482⟩,⟨Z2061,(R Z5771 u106 106),Z2061,Z2061⟩,(R u120 (R u119 Z2871 119) 120)⟩,⟨⟨Z761,Z3857,Z761,Z761⟩,⟨Z1566,(R Z5215 u106 106),Z1566,Z1566⟩,Z2256,Z3041⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u119 Z3246 119),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1049 u17 17),Z4610,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1770,Z5442,Z1770,Z1770⟩,Z2474⟩,⟨⟨Z333,Z3386,Z333,Z333⟩,⟨Z1288,Z4802,Z1288,Z1288⟩,⟨Z1961,Z5645,Z1961,Z1961⟩,Z2681⟩,⟨⟨Z550,Z3690,Z550,Z550⟩,⟨Z1511,(R Z4946 u76 76),Z1511,Z1511⟩,⟨(R u109 Z2121 109),Z5810,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2942 u89 89)⟩,⟨⟨Z783,Z3982,Z783,Z783⟩,⟨Z1586,Z5262,Z1586,Z1586⟩,(R Z2293 u76 76),Z3080⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3276,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1109,Z4706,Z1109,Z1109⟩,⟨Z1809,(R Z5488 u106 106),Z1809,Z1809⟩,(R u49 Z2495 49)⟩,⟨⟨Z353,Z3469,Z353,Z353⟩,⟨Z1374,Z4833,Z1374,Z1374⟩,⟨Z2010,Z5693,Z2010,Z2010⟩,(R Z2758 u56 56)⟩,⟨⟨(R u45 Z622 45),Z3758,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1530,(R Z5028 u76 76),Z1530,Z1530⟩,⟨Z2220,(R Z5844 u106 106),Z2220,Z2220⟩,Z2979⟩,⟨⟨Z811,(R Z4070 u76 76),Z811,Z811⟩,⟨Z1605,Z5304,Z1605,Z1605⟩,(R u109 Z2324 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3300,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1166,Z4762,Z1166,Z1166⟩,⟨Z1852,(R Z5552 u106 106),Z1852,Z1852⟩,(R u113 Z2519 113)⟩,⟨⟨Z404,Z3561,Z404,Z404⟩,⟨(R u84 Z1422 84),Z4862,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2037,Z5741,Z2037,Z2037⟩,(R u120 (R u119 Z2816 119) 120)⟩,⟨⟨(R Z721 u70 70),Z3816,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1547,Z5138,Z1547,Z1547⟩,⟨Z2239,Z5881,Z2239,Z2239⟩,Z3018⟩,⟨⟨(R u84 Z922 84),Z4294,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1642,Z5363,Z1642,Z1642⟩,(R u45 Z2384 45),Z3179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3193,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z968 84),Z4334,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1653,Z5368,Z1653,Z1653⟩,(R u45 Z2398 45)⟩,⟨⟨(R u6 Z260 6),Z3306,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u119 Z1173 119),Z4771,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z1858,Z5575,Z1858,Z1858⟩,(R u49 Z2530 49)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3603,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u84 Z1438 84),Z4871,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2048,(R Z5754 u106 106),Z2048,Z2048⟩,(R u120 (R u119 Z2821 119) 120)⟩,⟨⟨Z741,Z3843,Z741,Z741⟩,⟨Z1552,Z5181,Z1552,Z1552⟩,⟨Z2244,Z5886,Z2244,Z2244⟩,Z3024⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3218,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),Z4516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,Z5405,Z1735,Z1735⟩,Z2453⟩,⟨⟨Z320,Z3327,Z320,Z320⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4788,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u109 Z1912 109),Z5626,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨Z518,Z3639,Z518,Z518⟩,⟨(R Z1496 u89 89),Z4893,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2067,Z5781,Z2067,Z2067⟩,(R u120 Z2880 120)⟩,⟨⟨Z769,Z3868,Z769,Z769⟩,⟨Z1572,Z5238,Z1572,Z1572⟩,Z2262,Z3048⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u119 Z3254 119),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1072,Z4632,Z1072,Z1072⟩,⟨Z1786,Z5451,Z1786,Z1786⟩,Z2481⟩,⟨⟨Z341,Z3399,Z341,Z341⟩,⟨(R u74 Z1331 74),Z4810,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z1973 u70 70),Z5653,(R Z1973 u70 70),(R Z1973 u70 70)⟩,(R u113 Z2714 113)⟩,⟨⟨Z558,Z3707,Z558,Z558⟩,⟨Z1517,(R Z4980 u76 76),Z1517,Z1517⟩,⟨(R Z2158 u10 10),Z5823,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2960⟩,⟨⟨Z789,Z3988,Z789,Z789⟩,⟨Z1591,Z5268,Z1591,Z1591⟩,(R u109 Z2313 109),Z3086⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3287,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1124,(R Z4742 u76 76),Z1124,Z1124⟩,⟨Z1817,Z5502,Z1817,Z1817⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z378,Z3517,Z378,Z378⟩,⟨Z1387,Z4840,Z1387,Z1387⟩,⟨(R u119 Z2019 119),Z5706,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2768⟩,⟨⟨(R u109 Z660 109),Z3764,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,(R Z5045 u76 76),Z1536,Z1536⟩,⟨Z2225,Z5860,Z2225,Z2225⟩,Z2994⟩,⟨⟨(R Z824 u76 76),Z4194,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1622,Z5319,Z1622,Z1622⟩,(R u45 Z2330 45),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1005 20),Z4402,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1657,Z5374,Z1657,Z1657⟩,(R u109 Z2412 109)⟩,⟨⟨(R u6 Z264 6),(R u120 Z3310 120),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u20 Z1187 20),Z4775,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1865,Z5595,Z1865,Z1865⟩,(R u113 Z2554 113)⟩,⟨⟨(R u74 Z491 74),Z3609,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1449,(R Z4876 u106 106),Z1449,Z1449⟩,⟨(R Z2054 u56 56),Z5760,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u119 Z2830 119)⟩,⟨⟨Z753,Z3849,Z753,Z753⟩,⟨Z1556,Z5197,Z1556,Z1556⟩,Z2248,Z3029⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3237 u55 55),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),Z4554,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1751,Z5410,Z1751,Z1751⟩,Z2458⟩,⟨⟨Z324,Z3375,Z324,Z324⟩,⟨(R u25 Z1241 25),(R Z4792 u106 106),(R u25 Z1241 25),(R u25 Z1241 25)⟩,⟨Z1936,(R Z5633 u106 106),Z1936,Z1936⟩,(R u84 Z2664 84)⟩,⟨⟨Z531,Z3645,Z531,Z531⟩,⟨Z1500,Z4901,Z1500,Z1500⟩,⟨Z2071,Z5793,Z2071,Z2071⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z774,Z3881,Z774,Z774⟩,⟨Z1576,Z5247,Z1576,Z1576⟩,Z2273,Z3052⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3264,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1084 6),(R Z4654 u106 106),(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,Z2485⟩,⟨⟨Z346,Z3427,Z346,Z346⟩,⟨Z1341,Z4820,Z1341,Z1341⟩,⟨Z1977,Z5664,Z1977,Z1977⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z562 u76 76),Z3722,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1522,(R Z4989 u76 76),Z1522,Z1522⟩,⟨Z2198,Z5829,Z2198,Z2198⟩,Z2967⟩,⟨⟨Z797,Z4020,Z797,Z797⟩,⟨Z1598,Z5284,Z1598,Z1598⟩,(R u109 Z2317 109),Z3094⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3293,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1129,(R Z4746 u76 76),Z1129,Z1129⟩,⟨Z1823,(R Z5514 u106 106),Z1823,Z1823⟩,(R u113 Z2510 113)⟩,⟨⟨Z388,Z3524,Z388,Z388⟩,⟨(R Z1391 u89 89),Z4851,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u119 Z2023 119),(R Z5725 u106 106),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u120 Z2773 120)⟩,⟨⟨Z671,Z3771,Z671,Z671⟩,⟨Z1540,(R Z5050 u76 76),Z1540,Z1540⟩,⟨Z2232,Z5867,Z2232,Z2232⟩,(R Z2998 u106 106)⟩,⟨⟨(R Z828 u76 76),Z4252,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1631,Z5343,Z1631,Z1631⟩,(R u109 Z2358 109),Z3153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z4446,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5385,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u109 Z2422 109)⟩,⟨⟨(R u6 Z271 6),Z3319,(R u6 Z271 6),(R u6 Z271 6)⟩,⟨(R u84 Z1209 84),Z4779,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1869,Z5603,Z1869,Z1869⟩,(R u113 Z2558 113)⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u106 106),Z3614,(R (R (R u74 Z509 74) u76 76) u106 106),(R (R (R u74 Z509 74) u76 76) u106 106)⟩,⟨Z1476,Z4881,Z1476,Z1476⟩,⟨Z2058,Z5765,Z2058,Z2058⟩,(R u120 (R u119 Z2868 119) 120)⟩,⟨⟨Z758,Z3854,Z758,Z758⟩,⟨Z1561,Z5210,Z1561,Z1561⟩,Z2253,Z3035⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u119 Z3242 119),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1045 u17 17),Z4570,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1762 u106 106),Z5435,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2470⟩,⟨⟨Z330,Z3382,Z330,Z330⟩,⟨(R u25 (R Z1259 u17 17) 25),Z4797,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨Z1951,Z5641,Z1951,Z1951⟩,(R u120 (R u84 Z2672 84) 120)⟩,⟨⟨Z536,Z3680,Z536,Z536⟩,⟨Z1506,(R Z4932 u76 76),Z1506,Z1506⟩,⟨(R u120 Z2075 120),Z5805,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u113 Z2927 113)⟩,⟨⟨Z778,Z3887,Z778,Z778⟩,⟨Z1583,Z5259,Z1583,Z1583⟩,(R (R Z2290 u76 76) u106 106),Z3064⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3270,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1104,Z4698,Z1104,Z1104⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,(R u49 Z2491 49)⟩,⟨⟨Z350,Z3434,Z350,Z350⟩,⟨(R u25 Z1357 25),Z4829,(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨(R u119 Z2006 119),Z5679,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z2755 u56 56)⟩,⟨⟨(R Z588 u10 10),Z3729,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1527,(R Z5012 u76 76),Z1527,Z1527⟩,⟨Z2212,(R Z5838 u106 106),Z2212,Z2212⟩,Z2971⟩,⟨⟨Z805,Z4030,Z805,Z805⟩,⟨Z1602,(R Z5292 u106 106),Z1602,Z1602⟩,(R u109 Z2321 109),Z3102⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3297,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1159 119),Z4752,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨Z1847,Z5520,Z1847,Z1847⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z401 u70 70),Z3557,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u20 Z1408 20),Z4858,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2032,(R Z5732 u106 106),Z2032,Z2032⟩,Z2780⟩,⟨⟨(R u74 Z709 74),Z3811,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1544,Z5122,Z1544,Z1544⟩,⟨Z2236,Z5877,Z2236,Z2236⟩,Z3007⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4272,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1636,Z5357,Z1636,Z1636⟩,(R u109 Z2365 109),Z3171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1014 84),Z4478,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1712,Z5394,Z1712,Z1712⟩,Z2435⟩,⟨⟨Z303,Z3323,Z303,Z303⟩,⟨(R u84 Z1219 84),Z4784,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1899 109),Z5619,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨Z513,Z3632,Z513,Z513⟩,⟨Z1487,(R Z4886 u106 106),Z1487,Z1487⟩,⟨(R u120 Z2062 120),Z5774,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u120 (R u119 Z2872 119) 120)⟩,⟨⟨Z762,Z3858,Z762,Z762⟩,⟨Z1567,Z5217,Z1567,Z1567⟩,Z2257,Z3044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z4618,Z1051,Z1051⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,Z2477⟩,⟨⟨Z334,Z3388,Z334,Z334⟩,⟨(R u25 Z1295 25),Z4804,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,(R u49 Z2688 49)⟩,⟨⟨Z554,Z3691,Z554,Z554⟩,⟨Z1512,(R Z4961 u76 76),Z1512,Z1512⟩,⟨(R u109 Z2122 109),Z5814,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨Z784,Z3983,Z784,Z784⟩,⟨Z1587,Z5263,Z1587,Z1587⟩,(R (R Z2294 u76 76) u106 106),Z3081⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3280,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1111,Z4722,Z1111,Z1111⟩,⟨Z1812,(R Z5491 u106 106),Z1812,Z1812⟩,(R u49 Z2496 49)⟩,⟨⟨(R u6 Z355 6),Z3471,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨Z1377,Z4836,Z1377,Z1377⟩,⟨(R u119 Z2011 119),Z5695,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2759⟩,⟨⟨(R u109 Z648 109),Z3760,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1531,(R Z5030 u76 76),Z1531,Z1531⟩,⟨Z2221,(R Z5851 u106 106),Z2221,Z2221⟩,Z2983⟩,⟨⟨Z812,(R Z4099 u76 76),Z812,Z812⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,(R u109 Z2325 109),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R u120 Z3301 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u119 Z1168 119),Z4763,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1853,Z5557,Z1853,Z1853⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z405 u70 70),Z3598,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u84 Z1425 84),Z4863,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2039,Z5744,Z2039,Z2039⟩,(R u120 (R u119 Z2817 119) 120)⟩,⟨⟨Z724,Z3817,Z724,Z724⟩,⟨Z1548,Z5151,Z1548,Z1548⟩,⟨Z2240,Z5882,Z2240,Z2240⟩,Z3020⟩,⟨⟨(R u84 Z923 84),Z4322,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1644,Z5364,Z1644,Z1644⟩,(R u45 Z2385 45),Z3185⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=fstP) (a:=cutA) (depth:=6) (init4 good) fstOK) p529996 ok529996)
