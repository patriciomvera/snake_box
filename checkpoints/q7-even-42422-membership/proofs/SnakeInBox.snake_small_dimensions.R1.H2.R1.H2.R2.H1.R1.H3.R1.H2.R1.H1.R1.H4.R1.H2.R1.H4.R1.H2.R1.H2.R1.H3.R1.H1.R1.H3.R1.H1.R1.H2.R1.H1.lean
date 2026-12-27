import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s529141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329300565) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 3547567) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405471) (lf 900806791724777496) (lf 106115691405471) (lf 106115691405471)) (node (lf 48934106603593) (lf 9371846809433940754486) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13758734481) (lf 141303956299961) (lf 13758734481) (lf 13758734481)) (node (lf 11068532859376786292772) (lf 3228023) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 55531042054213) (lf 139646433132568) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338135) (lf 9150512907644345892928) (lf 6510338135) (lf 6510338135))) (node (node (lf 1237139) (lf 141304358985975) (lf 1237139) (lf 1237139)) (node (lf 7852236853) (lf 100066497560630) (lf 7852236853) (lf 7852236853)) (node (lf 1663051) (lf 9298023791147809767454) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 9371909873022863589454) (lf 1925351) (lf 1925351))) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311931) (lf 7600770206279531741200) (lf 68723839311931) (lf 68723839311931)) (node (lf 12396644407632368042000) (lf 1080969475362652206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 13429788191944442740780))) (node (node (node (lf 1335435) (lf 1135041812513980596) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 3178833) (lf 12282355879) (lf 12282355879)) (node (lf 140200551833759) (lf 927837185984806936) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287234073) (lf 1144014369366638646) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81605370651179753903570950) (lf 8523849851) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (node (lf 47834058006599) (lf 1080959578549895196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 1135039060378615872) (lf 1843297) (lf 1843297))) (node (node (lf 30238247673863) (lf 70927023841345) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015777091735) (lf 1144021520621748288) (lf 105015777091735) (lf 105015777091735)) (node (lf 13758980293) (lf 9298167906335885885470) (lf 13758980293) (lf 13758980293)) (node (lf 16443580645) (lf 1144050653250650196) (lf 16443580645) (lf 16443580645))) (node (node (lf 105014166282391) (lf 3522833) (lf 105014166282391) (lf 105014166282391)) (node (lf 95507501207548606221221916) (lf 9297978747454954586128) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 132505178579089) (lf 9150512897748741242926) (lf 132505178579089) (lf 132505178579089)) (lf 8855504637150434525356))) (node (node (node (lf 13355835527) (lf 140204444672215) (lf 13355835527) (lf 13355835527)) (node (lf 1368201) (lf 3408225) (lf 1368201) (lf 1368201)) (node (lf 96718788228421268019740704) (lf 1116992771199516696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136354476007624) (lf 7527136375461634375738) (lf 136354476007624) (lf 136354476007624))) (node (node (lf 113810124955783) (lf 68727329366109) (lf 113810124955783) (lf 113810124955783)) (node (lf 855780697969082534) (lf 100066497314840) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8486466157489772093634) (lf 1080987066340999196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 123710025179297) (lf 9371873840927309676616) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 118208171532423) (lf 141304359002305) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 963883580894396494) (lf 4362543129) (lf 4362543129)) (node (lf 5302214727) (lf 864785692092792876) (lf 5302214727) (lf 5302214727)) (node (lf 16577781927) (lf 1144052859924365436) (lf 16577781927) (lf 16577781927))) (node (node (lf 8191210140077751713934) (lf 3277089) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138589) (lf 7896125277042280857616) (lf 106115557138589) (lf 106115557138589)) (node (lf 12544308438262711230546) (lf 8264961099116549947444) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 13503584173789402480686))) (node (node (node (lf 2885804043) (lf 2039929) (lf 2885804043) (lf 2885804043)) (node (lf 10994736874783114616842) (lf 3342701) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 141300197630113) (lf 1008916274136809496) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056347) (lf 7527172407557188288576) (lf 2056347) (lf 2056347))) (node (node (lf 11879456911) (lf 141304224522429) (lf 11879456911) (lf 11879456911)) (node (lf 16174686381) (lf 131952939393068) (lf 16174686381) (lf 16174686381)) (node (lf 119311039013063) (lf 9297942726354516951070) (lf 119311039013063) (lf 119311039013063)) (node (lf 9445746397715736690848) (lf 9372062992111659581512) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10671579283) (lf 141303419248833) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 1144037461594194016) (lf 105016045559963) (lf 105016045559963)) (node (lf 1712209) (lf 1080962878292787246) (lf 1712209) (lf 1712209)) (lf 876587)) (node (node (lf 53330676293661) (lf 3309875) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211743) (lf 8265105194513416765456) (lf 35738356211743) (lf 35738356211743)) (node (lf 135804250415255) (lf 1080987067951611956) (lf 135804250415255) (lf 135804250415255)) (lf 974963)))) (node (node (node (node (lf 90119) (lf 112434676557187077582258228) (lf 90119) (lf 90119)) (node (lf 1008911880453079196) (lf 3260741) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140200686117047) (lf 1008893184392282136) (lf 140200686117047) (lf 140200686117047)) (node (lf 66526963769431) (lf 9150503894947532996662) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 112161729937546) (lf 141303956283609) (lf 112161729937546) (lf 112161729937546)) (node (lf 130304007577771) (lf 3342711) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115943860034904130) (lf 1144031961552699416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523604047) (lf 1008911876090396736) (lf 8523604047) (lf 8523604047))) (node (node (lf 14161207443) (lf 141304358756543) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 131954483052598) (lf 12685058213) (lf 12685058213)) (node (lf 15772278987) (lf 7896107270340352737310) (lf 15772278987) (lf 15772278987)) (node (lf 1990891) (lf 1117024662808625230) (lf 1990891) (lf 1990891))) (node (node (lf 1302559) (lf 3391749) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 7600833256674315042832) (lf 33539064438813) (lf 33539064438813)) (node (lf 114912858316945) (lf 7527172397661583638574) (lf 114912858316945) (lf 114912858316945)) (lf 139104127639725))) (node (node (node (lf 873787397950750854) (lf 69827109511255) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15503646887) (lf 3293521) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588751548574) (lf 819754091852234776) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 103971162662587912732344344) (lf 9298122883533751631926) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 81605370723245044522893318) (lf 16980599019) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770743823) (lf 3244417) (lf 34637770743823) (lf 34637770743823)) (node (lf 98530627489893313900199942) (lf 7527109337371195686940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800657) (lf 918844280784126024) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 47832447049751) (lf 70926889590881) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 109964249694280) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832771277) (lf 9372062969021915398174) (lf 14832771277) (lf 14832771277)) (node (lf 15906676901) (lf 9371954913417183887446) (lf 15906676901) (lf 15906676901))) (node (node (lf 122608365609119) (lf 3277079) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714816837451367415836) (lf 7527136352371890192400) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506252353681) (lf 1144009971320127534) (lf 132506252353681) (lf 132506252353681)) (lf 8523702351))) (node (node (node (lf 7305658333200028598407) (lf 140204310421719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908901) (lf 3539297) (lf 1908901) (lf 1908901)) (node (lf 106115691421857) (lf 1008908577555300376) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810635) (lf 1080969476167958586) (lf 1810635) (lf 1810635))) (node (node (lf 7600770206283894702214) (lf 114852675792889672121417788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855780147877691534) (lf 123158389325848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8486466157489704943750) (lf 9372062967922403770396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709890961569) (lf 1144024264971288648) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 963870386419851410) (lf 141304358904033) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 131955221094478) (lf 16711622839) (lf 16711622839)) (node (lf 114912858300559) (lf 9150449846254446313516) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145191) (lf 1310752) (lf 16175145191) (lf 16175145191))) (node (node (lf 35736342749213) (lf 3162411) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 927820693713305616) (lf 139101174472861) (lf 139101174472861)) (node (lf 65426915254295) (lf 7896044232040197341236) (lf 65426915254295) (lf 65426915254295)) (lf 132507057660081))) (node (node (node (lf 1663115) (lf 70926621122649) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 3260783) (lf 102816082665643) (lf 102816082665643)) (node (lf 9445602264933595480224) (lf 963882476215304216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8389402717) (lf 8265042170506912530496) (lf 8389402717) (lf 8389402717))) (node (node (lf 97317584773263) (lf 9445872513900345131228) (lf 97317584773263) (lf 97317584773263)) (node (lf 8855301943827497320592) (lf 918829992434565166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119310502125705) (lf 7600878300367170224158) (lf 119310502125705) (lf 119310502125705)) (node (lf 942181) (lf 1144026463994544204) (lf 942181) (lf 942181))) (node (node (lf 12550627467) (lf 9482770506746634698944) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 783705503086870544) (lf 105015911211163) (lf 105015911211163)) (node (lf 53331750412361) (lf 8264961095818015064110) (lf 53331750412361) (lf 53331750412361)) (lf 16846250155)) (node (node (lf 53330676293649) (lf 3178813) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956063) (lf 9150593946049359642640) (lf 69823350956063) (lf 69823350956063)) (node (lf 135804653068487) (lf 1080966177364590646) (lf 135804653068487) (lf 135804653068487)) (lf 16846332147)))) (node (node (node (node (lf 548875) (lf 136905641320629) (lf 548875) (lf 548875)) (node (lf 1351843) (lf 3211591) (lf 1351843) (lf 1351843)) (node (lf 105015911309487) (lf 1144001175226662936) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426882073) (lf 8265069186607118663734) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1171471) (lf 141303956185305) (lf 1171471) (lf 1171471)) (node (lf 130304812884139) (lf 3506553) (lf 130304812884139) (lf 130304812884139)) (node (lf 97926681115943859833552900) (lf 1144037459110920216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743))) (node (node (lf 1474706) (lf 1153061709118619838) (lf 1474706) (lf 1474706)) (node (lf 1098981675520925860) (lf 1008908582051905594) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 59928820162635) (lf 9150503881753393463326) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990819) (lf 131955757334612) (lf 1990819) (lf 1990819))) (node (node (lf 17044242358287) (lf 3162383) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311925) (lf 7600842263873569800208) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506252353743) (lf 1080973873409228846) (lf 132506252353743) (lf 132506252353743)) (lf 139104396091597))) (node (node (node (lf 1543626759) (lf 113039213253971786519593014) (lf 1543626759) (lf 1543626759)) (node (lf 466993) (lf 3178841) (lf 466993) (lf 466993)) (node (lf 1581121) (lf 131953475354648) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 9371954895824997842998) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 113809185431687) (lf 17114816699) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015240155307) (lf 89619861536784) (lf 105015240155307) (lf 105015240155307)) (node (lf 118211393167559) (lf 1080969474154692636) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332287299617) (lf 9150503904843137646664) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 84023517546408279848181778) (lf 14167680482238421467232) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1107989974287311014) (lf 1008916280780783688) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15906480325) (lf 7084360466799689891884) (lf 15906480325) (lf 15906480325)) (node (lf 9003074085041038983332) (lf 9372062999808240975958) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 122606218043535) (lf 3490073) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 1080969473349386256) (lf 106115557187741) (lf 106115557187741)) (node (lf 8855446076609906966672) (lf 9371954891426951331886) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523669551))) (node (node (node (lf 4899020805) (lf 140204310192311) (lf 4899020805) (lf 4899020805)) (node (lf 1515657) (lf 3260771) (lf 1515657) (lf 1515657)) (node (lf 106115691323553) (lf 927847081589604376) (lf 106115691323553) (lf 106115691323553)) (node (lf 1827019) (lf 7600959380553625829434) (lf 1827019) (lf 1827019))) (node (node (lf 7600842271574514024582) (lf 139105067245805) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288702993) (lf 1116978477548462108) (lf 3288702993) (lf 3288702993)) (node (lf 48933703852103) (lf 7379481342685233922078) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345441489) (lf 9298122893429356281928) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 48930482233367) (lf 141304224751841) (lf 48930482233367) (lf 48930482233367)) (node (lf 1116998273120780468) (lf 123156241842260) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 113813078204559) (lf 7896107278036934131756) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638241481) (lf 1605700) (lf 15638241481) (lf 15638241481))) (node (node (lf 53328528793625) (lf 3309867) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 9150512881256066826256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 119311441748167) (lf 9371810779537410097204) (lf 119311441748167) (lf 119311441748167)) (lf 1153054011597586608))) (node (node (node (lf 13624500363) (lf 113643749955258445145505848) (lf 13624500363) (lf 13624500363)) (node (lf 6862972516324592599178) (lf 3482023) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 581699) (lf 113255335444504) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 918839882737614912) (lf 15101305037) (lf 15101305037))) (node (node (lf 14026940553) (lf 9335178535360133824700) (lf 14026940553) (lf 14026940553)) (node (lf 7718002743) (lf 1008901984982138926) (lf 7718002743) (lf 7718002743)) (node (lf 128107668971721) (lf 9297978755151535980574) (lf 128107668971721) (lf 128107668971721)) (node (lf 843843) (lf 1135039061183922252) (lf 843843) (lf 843843))) (node (node (lf 1279072873855819802) (lf 3187075) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1126004373065261210) (lf 131951059206160) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 44535388905489) (lf 7600896323561772761134) (lf 44535388905489) (lf 44535388905489)) (lf 68726792429645)) (node (node (lf 87046201075363972919787536) (lf 3211583) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96111964126363120197550110) (lf 1144046256412147728) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076798002144061571270) (lf 7896071254737473241142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007157)))) (node (node (node (node (lf 1204359) (lf 1135043461982863588) (lf 1204359) (lf 1204359)) (node (lf 3557072901) (lf 3342663) (lf 3557072901) (lf 3557072901)) (node (lf 140200551866543) (lf 131952938418200) (lf 140200551866543) (lf 140200551866543)) (node (lf 66526426865737) (lf 963870381587464246) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 43432789811215) (lf 9445854497302812229816) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906250925) (lf 3416479) (lf 15906250925) (lf 15906250925)) (node (lf 1026932878649893058) (lf 6420178592157042720796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038111) (lf 1080987068756918336) (lf 14967038111) (lf 14967038111))) (node (node (lf 47830433718291) (lf 1148555360443547838) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691307031) (lf 927847081589628992) (lf 3691307031) (lf 3691307031)) (node (lf 12249124504285601153092) (lf 1116979577060229150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852630117) (lf 1117015860944044116) (lf 7852630117) (lf 7852630117))) (node (node (lf 88521357615255) (lf 3293455) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 9371729694952907980816) (lf 33538661785629) (lf 33538661785629)) (node (lf 132505178579145) (lf 927837186387722286) (lf 132505178579145) (lf 132505178579145)) (lf 130307497500845))) (node (node (node (lf 10134560903) (lf 113039213249465437307715638) (lf 10134560903) (lf 10134560903)) (node (lf 860169) (lf 3293529) (lf 860169) (lf 860169)) (node (lf 70922862567457) (lf 100061195714584) (lf 70922862567457) (lf 70922862567457)) (node (lf 123159866687688) (lf 9298276005921082507318) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 96217938911371) (lf 68727732084845) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 1008895936393117712) (lf 96218744414351) (lf 96218744414351)) (node (lf 118210990497927) (lf 9371864809538799108124) (lf 118210990497927) (lf 118210990497927)) (node (lf 106389051217826615441096736) (lf 7896134315027861192776) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 100615985488019) (lf 14167680482238152835136) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 1117002671837872200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5436465223) (lf 8264961094718503436332) (lf 5436465223) (lf 5436465223)) (node (lf 7986798663) (lf 9298276029010826690656) (lf 7986798663) (lf 7986798663))) (node (node (lf 8191075032088930599054) (lf 3440925) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 7896107262643771342864) (lf 139100906021045) (lf 139100906021045)) (node (lf 14430134419) (lf 9372062977818008420398) (lf 14430134419) (lf 14430134419)) (lf 1648386739964526638))) (node (node (node (lf 13490004103) (lf 9372063017957968232630) (lf 13490004103) (lf 13490004103)) (node (lf 1400875) (lf 3195245) (lf 1400875) (lf 1400875)) (node (lf 106115557105825) (lf 131954280759320) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056403) (lf 1080977172749467706) (lf 2056403) (lf 2056403))) (node (node (lf 10035389081661512728584) (lf 141304224719069) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11879702673) (lf 864785697394393132) (lf 11879702673) (lf 11879702673)) (node (lf 114912455614661) (lf 7895990176750040891422) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005191888) (lf 9371954905720602493000) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10330573028833030774792) (lf 141304224555201) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124075) (lf 1117010363385823299) (lf 4094124075) (lf 4094124075)) (node (lf 936862535504150670) (lf 1080987067414741036) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9150666052579048063176) (lf 1933420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 18143888220177) (lf 3162419) (lf 18143888220177) (lf 18143888220177)) (node (lf 9298023808193998979228) (lf 1008885487811330064) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 135804653084887) (lf 8265069185507607035956) (lf 135804653084887) (lf 135804653084887)) (lf 9445818463007429755056))) (node (node (node (lf 13758603403) (lf 136905775554777) (lf 13758603403) (lf 13758603403)) (node (lf 8633913991695749628042) (lf 3277173) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728707) (lf 117653516222488) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 927847081992372288) (lf 14832738461) (lf 14832738461))) (node (node (lf 114910844690577) (lf 70927023792191) (lf 114910844690577) (lf 114910844690577)) (node (lf 1378164162030895122) (lf 1008905283517022260) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 8560226109437932765320) (lf 7379562407478526738462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925349) (lf 131955220447310) (lf 1925349) (lf 1925349))) (node (node (lf 1286299) (lf 3252619) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 6715326490739862650896) (lf 1548349) (lf 1548349)) (node (lf 101553310987325458780586000) (lf 9150422825756193669166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13429788191944845590572)) (node (node (lf 123705863954577) (lf 3350935) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251527134608588390430) (lf 1116978477548142616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076798002144061472918) (lf 7600959378354602573878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727597867093))))) (node (node (node (node (node (lf 90117) (lf 68727329169461) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 3178821) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117051) (lf 927828389891653656) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526426882133) (lf 7896125297933001785398) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13758734493) (lf 136905775456473) (lf 13758734493) (lf 13758734493)) (node (lf 11068532865974057410596) (lf 3252619) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 46734143692805) (lf 1008923970718318616) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510338127) (lf 9298086860234290741312) (lf 6510338127) (lf 6510338127))) (node (node (lf 1269907) (lf 141304358985919) (lf 1269907) (lf 1269907)) (node (lf 11363716799950966136868) (lf 963870386754863158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 13893214411) (lf 9371810767442782191646) (lf 13893214411) (lf 13893214411)) (node (lf 1990887) (lf 1080987069696442446) (lf 1990887) (lf 1990887))) (node (node (lf 1548445) (lf 3326211) (lf 1548445) (lf 1548445)) (node (lf 33539064504365) (lf 8264852992934283558928) (lf 33539064504365) (lf 33539064504365)) (node (lf 114912858317001) (lf 9150449847353957941294) (lf 114912858317001) (lf 114912858317001)) (lf 132507057873101))) (node (node (node (lf 1597579) (lf 1135043461982748852) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 3211601) (lf 11745419399) (lf 11745419399)) (node (lf 140200551768223) (lf 131953072652312) (lf 140200551768223) (lf 140200551768223)) (node (lf 66526963769369) (lf 8265105215404137693238) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 81605370723237347941498886) (lf 8523833403) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 3408255) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 56630151028807) (lf 9371729701549977747484) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018385) (lf 1144046259633373248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 47832447000599) (lf 70927023808609) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 918844280247222339) (lf 135802505339063) (lf 135802505339063)) (node (lf 15906480331) (lf 1117024659587399710) (lf 15906480331) (lf 15906480331)) (node (lf 15638241477) (lf 1080987070233313366) (lf 15638241477) (lf 15638241477))) (node (node (lf 122606352326807) (lf 3162391) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919687724) (lf 7084387473004291375120) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 132506252353737) (lf 9298086850338686091310) (lf 132506252353737) (lf 132506252353737)) (lf 9298240007368015970476))) (node (node (node (lf 11208417415) (lf 140204444672183) (lf 11208417415) (lf 11208417415)) (node (lf 1908903) (lf 3440993) (lf 1908903) (lf 1908903)) (node (lf 96718788228420168508112928) (lf 1135007169977434136) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 104576584825608356753915930) (lf 7600923351756606799930) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113811198697607) (lf 68727329366077) (lf 113811198697607) (lf 113811198697607)) (node (lf 792729753094504590) (lf 109964249595928) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7896134315035445444742) (lf 9298167905236374257692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345490593) (lf 131954817794120) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 118209782210711) (lf 141304358969585) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 963883583041880142) (lf 8120639513) (lf 8120639513)) (node (lf 5302181903) (lf 7896071249239915102252) (lf 5302181903) (lf 5302181903)) (node (lf 15503777959) (lf 9372081032898448162936) (lf 15503777959) (lf 15503777959))) (node (node (lf 1318945) (lf 3293473) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 1080976070419251216) (lf 139101174472885) (lf 139101174472885)) (node (lf 1761367) (lf 1080963978207084596) (lf 1761367) (lf 1761367)) (lf 141303419347177))) (node (node (node (lf 1171595) (lf 70926621139061) (lf 1171595) (lf 1171595)) (node (lf 90068884532267570048622602) (lf 3162479) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7121298999747529801888) (lf 131954817695768) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224371956932425629850) (lf 7600959383852160712768) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 14026940559) (lf 139104664527069) (lf 14026940559) (lf 14026940559)) (node (lf 12953460881) (lf 837765199141748782) (lf 12953460881) (lf 12953460881)) (node (lf 128107132035271) (lf 9371729702649489375262) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445746396616225063072) (lf 1080977173957427276) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 10671579275) (lf 9482770506747171700960) (lf 10671579275) (lf 10671579275)) (node (lf 138001528627387) (lf 136355549307000) (lf 138001528627387) (lf 138001528627387)) (node (lf 44535523156041) (lf 6863008546213539004462) (lf 44535523156041) (lf 44535523156041)) (lf 16846266603)) (node (node (lf 35736342700049) (lf 3326259) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956087) (lf 1080981567977472016) (lf 69823350956087) (lf 69823350956087)) (node (lf 135804116164807) (lf 1135039059573309492) (lf 135804116164807) (lf 135804116164807)) (lf 1007731)))) (node (node (node (node (lf 155655) (lf 112434528969722038816768052) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 3293509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691307167) (lf 131951998779416) (lf 106115691307167) (lf 106115691307167)) (node (lf 53332287348761) (lf 9298077847537477845046) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 918828892453732490) (lf 141303956283577) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 11611234469) (lf 3375481) (lf 11611234469) (lf 11611234469)) (node (lf 97926090784102505085681668) (lf 131956428505112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 131954280923200) (lf 8523603999) (lf 8523603999))) (node (node (lf 12147990675) (lf 140204578889919) (lf 12147990675) (lf 12147990675)) (node (lf 134702859460773) (lf 864793393975787578) (lf 134702859460773) (lf 134702859460773)) (node (lf 13893197963) (lf 8265042151815214858270) (lf 13893197963) (lf 13893197963)) (node (lf 1925315) (lf 1135039061318139982) (lf 1925315) (lf 1925315))) (node (node (lf 18144022421519) (lf 3416479) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 6862972500923845558288) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709085573321) (lf 7600959373956556062766) (lf 123709085573321) (lf 123709085573321)) (lf 130307900154029))) (node (node (node (lf 4630585349) (lf 66528440148023) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 3375445) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751483038) (lf 927840484519739416) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 103972048106303450790821912) (lf 9371909859828724056118) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 113809185431691) (lf 16980598971) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228243499) (lf 3277185) (lf 4228243499) (lf 4228243499)) (node (lf 98531217785703672605851654) (lf 7379562406379015110684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 70925010313297) (lf 7896125307828606435400) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 47832446984199) (lf 70926889590849) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802505322647) (lf 963880282359513160) (lf 135802505322647) (lf 135802505322647)) (node (lf 15906513101) (lf 7084333445201925619756) (lf 15906513101) (lf 15906513101)) (node (lf 16443547845) (lf 1117024663345496150) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421577519247) (lf 3293463) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 7600923328666862616592) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8855446076609906966728) (lf 8265105211006091182126) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523702319))) (node (node (node (lf 1122313) (lf 140204310421687) (lf 1122313) (lf 1122313)) (node (lf 1515697) (lf 3162467) (lf 1515697) (lf 1515697)) (node (lf 141300197744829) (lf 131953878056984) (lf 141300197744829) (lf 141300197744829)) (node (lf 2056413) (lf 9150449853951027707962) (lf 2056413) (lf 2056413))) (node (node (lf 7600842263877932630150) (lf 141304224768245) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 783712101566103580) (lf 1450033) (lf 1450033)) (node (lf 1646665) (lf 7084324430306089467934) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 8265105225299742343240) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 963870385950048390) (lf 141304358904001) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 131955220398147) (lf 12953526453) (lf 12953526453)) (node (lf 122609573945543) (lf 9298023798844391161900) (lf 122609573945543) (lf 122609573945543)) (node (lf 15638257865) (lf 1392682) (lf 15638257865) (lf 15638257865))) (node (node (lf 53328528793629) (lf 3195179) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971885) (lf 7896134284241535614992) (lf 139100905971885) (lf 139100905971885)) (node (lf 65426780905495) (lf 8264979113515059462196) (lf 65426780905495) (lf 65426780905495)) (lf 141303419314385))) (node (node (node (lf 10403045515) (lf 70926621024345) (lf 10403045515) (lf 10403045515)) (node (lf 129204361732267) (lf 3285391) (lf 129204361732267) (lf 129204361732267)) (node (lf 9445602264933327044768) (lf 1008918473160097816) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8389369941) (lf 1080973874617188416) (lf 8389369941) (lf 8389369941))) (node (node (lf 114909770817679) (lf 9445872513900345131196) (lf 114909770817679) (lf 114909770817679)) (node (lf 3959873589) (lf 918829986596020270) (lf 3959873589) (lf 3959873589)) (node (lf 119311039013061) (lf 7896026205547059920926) (lf 119311039013061) (lf 119311039013061)) (node (lf 827459) (lf 1080981572004003916) (lf 827459) (lf 827459))) (node (node (lf 6862900449933387776138) (lf 9482770504547611443392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610987) (lf 927820693310210064) (lf 138001528610987) (lf 138001528610987)) (node (lf 44535523123217) (lf 9371765740242601426990) (lf 44535523123217) (lf 44535523123217)) (lf 15772246187)) (node (node (lf 87045020344130017658339344) (lf 3195197) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705583) (lf 9298167898639304491024) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976533143) (lf 9150422830154240180278) (lf 122609976533143) (lf 122609976533143)) (lf 16443662547)))) (node (node (node (node (lf 548883) (lf 139104664576181) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 3227975) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 864785690750451736) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287332425) (lf 1080977172481032246) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 17043571204107) (lf 141303956054201) (lf 17043571204107) (lf 17043571204107)) (node (lf 15906218155) (lf 3187075) (lf 15906218155) (lf 15906218155)) (node (lf 125907840344261) (lf 136355548954648) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 1080981571198697536) (lf 15101321375) (lf 15101321375))) (node (node (lf 12080873618) (lf 9445881521099733975230) (lf 12080873618) (lf 12080873618)) (node (lf 1499191) (lf 131953878917178) (lf 1499191) (lf 1499191)) (node (lf 59928820162629) (lf 1080977170870419486) (lf 59928820162629) (lf 59928820162629)) (node (lf 8929278100447367282850) (lf 1135024762163740756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 34636696838159) (lf 3211535) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738221912093) (lf 8264925050528321617936) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709085573265) (lf 9371846805035894243374) (lf 123709085573265) (lf 123709085573265)) (lf 139104396091565))) (node (node (node (lf 4764852231) (lf 113039213253971786519461942) (lf 4764852231) (lf 4764852231)) (node (lf 401417) (lf 3211609) (lf 401417) (lf 401417)) (node (lf 35738356260897) (lf 837769590141796376) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904298930391) (lf 1117024661198012470) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 96217938927759) (lf 16846250171) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 900809545336029200) (lf 97318524510351) (lf 97318524510351)) (node (lf 127007486189767) (lf 9371810766343270563868) (lf 127007486189767) (lf 127007486189767)) (node (lf 70925010280481) (lf 9298077857433082495048) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 84023517546404981246148614) (lf 14167680482238421467200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974287310998) (lf 131954818441288) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15906611405) (lf 8264952087519248678956) (lf 15906611405) (lf 15906611405)) (node (lf 1892455) (lf 1117024664016584800) (lf 1892455) (lf 1892455))) (node (node (lf 122608365592727) (lf 3522841) (lf 122608365592727) (lf 122608365592727)) (node (lf 139101174472891) (lf 9371810759746200797200) (lf 139101174472891) (lf 139101174472891)) (node (lf 8855446076609906933904) (lf 1117024660661141550) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 6912860207))) (node (node (node (lf 1677860873) (lf 135805189939383) (lf 1677860873) (lf 1677860873)) (node (lf 1908921) (lf 3309923) (lf 1908921) (lf 1908921)) (node (lf 141300197744817) (lf 105558753935384) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056415) (lf 7896107285733515526202) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 139105067245757) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 783713201077731358) (lf 4362477585) (lf 4362477585)) (node (lf 48933703852101) (lf 7527055295275178770462) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709622460577) (lf 1080987069293789256) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10330573028833030774806) (lf 141304224751809) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1531963) (lf 136350381572180) (lf 1531963) (lf 1531963)) (node (lf 122609439662223) (lf 8265069181109560524844) (lf 122609439662223) (lf 122609439662223)) (node (lf 16712081641) (lf 1622086) (lf 16712081641) (lf 16712081641))) (node (node (lf 35736342749201) (lf 3326251) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298023808194401697948) (lf 9298086833846011674640) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 135804250415315) (lf 7600959377255090946100) (lf 135804250415315) (lf 135804250415315)) (lf 1085497268139327664))) (node (node (node (lf 10537279627) (lf 113643749955257345633878072) (lf 10537279627) (lf 10537279627)) (node (lf 8633913991695816810658) (lf 3178869) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1614019) (lf 963883575726948376) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 1080976073640476736) (lf 16980386013) (lf 16980386013))) (node (node (lf 11879587985) (lf 9445872510601273245884) (lf 11879587985) (lf 11879587985)) (node (lf 1378133375436881938) (lf 131953073610798) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 119311039013001) (lf 9371765731446508404766) (lf 119311039013001) (lf 119311039013001)) (node (lf 942187) (lf 1144046260438679628) (lf 942187) (lf 942187))) (node (node (lf 1279072875734892573) (lf 3195139) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 9224227824150619963546) (lf 5829873768000938803216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53331750395921) (lf 7896044228741662457902) (lf 53331750395921) (lf 53331750395921)) (lf 68726792429613)) (node (node (lf 88521357631633) (lf 3244351) (lf 88521357631633) (lf 88521357631633)) (node (lf 96114251527134608856891438) (lf 9372062961325334003728) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8191327264458147414166) (lf 8265006136212335362102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528306159701)))) (node (node (node (node (lf 1335431) (lf 9298276040563618513076) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 3424585) (lf 12148121765) (lf 12148121765)) (node (lf 140200551866527) (lf 837765192095219736) (lf 140200551866527) (lf 140200551866527)) (node (lf 48933972287513) (lf 1008906378532257846) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 43433863553039) (lf 9187586568371679461560) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992677) (lf 3441021) (lf 12684992677) (lf 12684992677)) (node (lf 125357748953282) (lf 7526983236581629083676) (lf 125357748953282) (lf 125357748953282)) (node (lf 17114587343) (lf 9298167925027583557696) (lf 17114587343) (lf 17114587343))) (node (node (lf 17044108140551) (lf 2105473) (lf 17044108140551) (lf 17044108140551)) (node (lf 7986405399) (lf 107215269298240) (lf 7986405399) (lf 7986405399)) (node (lf 130306155323595) (lf 1080981568916996126) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693637) (lf 136355548954708) (lf 7315693637) (lf 7315693637))) (node (node (lf 88521357615247) (lf 3326223) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 7379517363785671557136) (lf 68723570810925) (lf 68723570810925)) (node (lf 114912724066449) (lf 7896134300734210031662) (lf 114912724066449) (lf 114912724066449)) (lf 139104127393965))) (node (node (node (lf 13355786375) (lf 140204444672243) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860477239304) (lf 3342681) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 96716463925156082222497824) (lf 963870381587218456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136354476007638) (lf 9372062982216054931510) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 113810124955787) (lf 70926889558125) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 1008913528579162128) (lf 105015105904783) (lf 105015105904783)) (node (lf 127007083520135) (lf 1080977170736201756) (lf 127007083520135) (lf 127007083520135)) (node (lf 106390194929471084095537184) (lf 8265069196502723313736) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 118208171532435) (lf 14167680481138641207360) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 131955086876748) (lf 3825655861) (lf 3825655861)) (node (lf 44535523106831) (lf 7379562415175108132908) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577798375) (lf 9372063005305799114848) (lf 16577798375) (lf 16577798375))) (node (node (lf 8191210140627843104918) (lf 3490077) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021037) (lf 8265042144118633463824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089988771729391762) (lf 9372080992216517935150) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1648375744579616814))) (node (node (node (lf 13490069641) (lf 9150697582724241866934) (lf 13490069641) (lf 13490069641)) (node (lf 32438747504683) (lf 3244397) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197728433) (lf 1144019866924613656) (lf 141300197728433) (lf 141300197728433)) (node (lf 1728667) (lf 1080987068354265146) (lf 1728667) (lf 1728667))) (node (node (lf 82209907429036952849072136) (lf 141304224719037) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 864785690951942188) (lf 16174686383) (lf 16174686383)) (node (lf 119310502125765) (lf 8264925058224903012382) (lf 119310502125765) (lf 119310502125765)) (node (lf 8302034753247350751392) (lf 1135039060915486792) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2080612379) (lf 141303956250849) (lf 2080612379) (lf 2080612379)) (node (lf 4228341803) (lf 131956429054048) (lf 4228341803) (lf 4228341803)) (node (lf 999913480378728590) (lf 9371954890327439704108) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1925227) (lf 1998964) (lf 1925227) (lf 1925227))) (node (node (lf 53328528777241) (lf 3195187) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 131951059697680) (lf 1564735) (lf 1564735)) (node (lf 122610110881943) (lf 1080977172346814516) (lf 122610110881943) (lf 122610110881943)) (lf 1990771))) (node (node (node (lf 13758734475) (lf 136905775554745) (lf 13758734475) (lf 13758734475)) (node (lf 1417261) (lf 3342709) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 123151745450008) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 7896134310629814681664) (lf 16980353181) (lf 16980353181))) (node (node (lf 7674638256168252850312) (lf 8658083903) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1378164162030911506) (lf 837769597188259894) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 8560262138234951729288) (lf 7600923336363444011038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990885) (lf 8265105228598277226574) (lf 1990885) (lf 1990885))) (node (node (lf 12684861595) (lf 3260675) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026805) (lf 6862900443329807499280) (lf 35738222026805) (lf 35738222026805)) (node (lf 12396576851988690042896) (lf 9371783754641110941742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13429720636300764741676)) (node (node (lf 123708011454623) (lf 3408193) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 783713199668314136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076798001593970114710) (lf 900819986669961270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727597867061))))) (node (node (node (node (node (lf 155653) (lf 112434676557187077582389332) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 3195205) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691372719) (lf 86867055984664) (lf 106115691372719) (lf 106115691372719)) (node (lf 48934106603545) (lf 8265060179407863906358) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 94568470151306) (lf 136905775325369) (lf 94568470151306) (lf 94568470151306)) (node (lf 103915728511147) (lf 3277175) (lf 103915728511147) (lf 103915728511147)) (node (lf 55531042086981) (lf 131955757334552) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523620447) (lf 9371873836529263165504) (lf 8523620447) (lf 8523620447))) (node (node (lf 1728659) (lf 141304358953183) (lf 1728659) (lf 1728659)) (node (lf 12685090997) (lf 1008906383028650038) (lf 12685090997) (lf 12685090997)) (node (lf 15772262603) (lf 7527172388865490616350) (lf 15772262603) (lf 15772262603)) (node (lf 1892547) (lf 9150593980134220103758) (lf 1892547) (lf 1892547))) (node (node (lf 1810589) (lf 3350935) (lf 1810589) (lf 1810589)) (node (lf 33539064504349) (lf 1080950781651435536) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709085573325) (lf 9298023799943902789678) (lf 123709085573325) (lf 123709085573325)) (lf 132507057873069))) (node (node (node (lf 1335443) (lf 2023543) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 3244369) (lf 15503581351) (lf 15503581351)) (node (lf 7084410014100092207262) (lf 1116988373152940056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526426767385) (lf 1080981570527608886) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 81605370723245044590043146) (lf 17114833147) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1433647) (lf 3178881) (lf 1433647) (lf 1433647)) (node (lf 43435608825863) (lf 1080963976596471836) (lf 43435608825863) (lf 43435608825863)) (node (lf 70925010329681) (lf 9372062987713613070400) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 47830836371475) (lf 70927023808577) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 927851485340483656) (lf 135802102669463) (lf 135802102669463)) (node (lf 130306155323589) (lf 1135039058096914462) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443613413) (lf 9150593984532266614870) (lf 16443613413) (lf 16443613413))) (node (node (lf 105014166282383) (lf 3211543) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919687708) (lf 7600896307069098344464) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123709085524113) (lf 9371873826633658515502) (lf 123709085524113) (lf 123709085524113)) (lf 9298226494919463764140))) (node (node (node (lf 13355901063) (lf 136905775440087) (lf 13355901063) (lf 13355901063)) (node (lf 1515685) (lf 3473761) (lf 1515685) (lf 1515685)) (node (lf 106115691421881) (lf 1144014369366392856) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827037) (lf 864793388674187322) (lf 1827037) (lf 1827037))) (node (node (lf 113811198828687) (lf 114852675792889672658419804) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780697969082510) (lf 123156241842200) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8486430125394151096454) (lf 1135039057962696732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961617) (lf 1117002666804412488) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 819742003734659206) (lf 141304358969569) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 1008919577168183374) (lf 12416639157) (lf 12416639157)) (node (lf 6375989263) (lf 8265006130714777223212) (lf 6375989263) (lf 6375989263)) (node (lf 1108013067185733798) (lf 1163278) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 18144022470681) (lf 3326241) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557073053) (lf 9150503874056812068880) (lf 106115557073053) (lf 106115557073053)) (node (lf 65426915254343) (lf 9150404814656219037748) (lf 65426915254343) (lf 65426915254343)) (lf 141303419347153))) (node (node (node (lf 1269899) (lf 66528440393817) (lf 1269899) (lf 1269899)) (node (lf 10994736881380184383498) (lf 3211631) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9445602264933595545776) (lf 927853678659469336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510321749) (lf 900825484228100160) (lf 6510321749) (lf 6510321749))) (node (node (lf 88520417992841) (lf 139104664527037) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174817457) (lf 878307492130979886) (lf 16174817457) (lf 16174817457)) (node (lf 114912455614601) (lf 7600869293167915466782) (lf 114912455614601) (lf 114912455614601)) (node (lf 843877) (lf 963882476215369804) (lf 843877) (lf 843877))) (node (node (lf 12550660251) (lf 9482770506747171700928) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 136355548954691) (lf 103916399583387) (lf 103916399583387)) (node (lf 53331750412365) (lf 7600878309163263246382) (lf 53331750412365) (lf 53331750412365)) (lf 15906726091)) (node (node (lf 53328528744465) (lf 3391797) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356146207) (lf 9371909838938003128336) (lf 35738356146207) (lf 35738356146207)) (node (lf 118211661586583) (lf 7379535399074901999670) (lf 118211661586583) (lf 118211661586583)) (lf 942163)))) (node (node (node (node (lf 548871) (lf 112434676543674628493180980) (lf 548871) (lf 548871)) (node (lf 1008911880453079184) (lf 3342661) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117039) (lf 1116979577059786776) (lf 140200686117039) (lf 140200686117039)) (node (lf 66526426882121) (lf 9371864823832450269238) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 112161730035850) (lf 136905641238745) (lf 112161730035850) (lf 112161730035850)) (node (lf 130303739125925) (lf 3424633) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681079912863791333380) (lf 1117015860944044056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1116998268757901376) (lf 15101321431) (lf 15101321431))) (node (node (lf 12080873618) (lf 140204310257855) (lf 12080873618) (lf 12080873618)) (node (lf 16443220149) (lf 900822190994817082) (lf 16443220149) (lf 16443220149)) (node (lf 8634004080183119200394) (lf 1080973872335487006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925283) (lf 1144046260572897358) (lf 1925283) (lf 1925283))) (node (node (lf 34636831121431) (lf 3514795) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860061) (lf 7084333429808762830864) (lf 68723570860061) (lf 68723570860061)) (node (lf 132505178595529) (lf 7896107279136445759534) (lf 132505178595529) (lf 132505178595529)) (lf 132507057823949))) (node (node (node (lf 1170973288927657989) (lf 69826975031351) (lf 1170973288927657989) (lf 1170973288927657989)) (node (lf 319497) (lf 3359063) (lf 319497) (lf 319497)) (node (lf 9371810785588483047582) (lf 963869282075574296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 103972048137830297584074776) (lf 1080987068085829686) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 87420906365063) (lf 17114816755) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154468879) (lf 3309953) (lf 3154468879) (lf 3154468879)) (node (lf 98531217821732469624815622) (lf 7600923335263932383260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555735073) (lf 8265060189303468556360) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 84022336846697872777953286) (lf 70926889394241) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 963880284506996808) (lf 135801968320663) (lf 135801968320663)) (node (lf 130306960629957) (lf 7600842279266732589100) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547813) (lf 1135039061855010902) (lf 16443547813) (lf 16443547813))) (node (node (lf 105014032031887) (lf 3326231) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 864770298930003984) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265082710607389065360) (lf 1080981569990737966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7181295663))) (node (node (node (lf 1140924421) (lf 135805995245751) (lf 1140924421) (lf 1140924421)) (node (lf 1450121) (lf 3195235) (lf 1450121) (lf 1450121)) (node (lf 106115691389089) (lf 900825483422728216) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810587) (lf 9298023806540972556346) (lf 1810587) (lf 1810587))) (node (node (lf 7600842271574581174410) (lf 141304224768237) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719377) (lf 927827290380328988) (lf 3288719377) (lf 3288719377)) (node (lf 44535120453701) (lf 6862972508620426952734) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890896033) (lf 1080981571735568456) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 963870386419851398) (lf 141304358772929) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622837) (lf 1117005968225271886) (lf 16711622837) (lf 16711622837)) (node (lf 114912858267791) (lf 9371810775139363586092) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145189) (lf 1540156) (lf 16175145189) (lf 16175145189))) (node (node (lf 18144022437905) (lf 3244331) (lf 18144022437905) (lf 18144022437905)) (node (lf 139100905906333) (lf 8265069165716397735952) (lf 139100905906333) (lf 139100905906333)) (node (lf 103367511432038939215151174) (lf 1080966177230372916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303419117745))) (node (node (node (lf 11476787339) (lf 113643749955258445950812216) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 3309935) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602263833815416992) (lf 131955086163992) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6241820701) (lf 9298059838636526469184) (lf 6241820701) (lf 6241820701))) (node (node (lf 114910844559503) (lf 9445872513900345000124) (lf 114910844559503) (lf 114910844559503)) (node (lf 7717969973) (lf 927837185984978990) (lf 7717969973) (lf 7717969973)) (node (lf 128107668906181) (lf 8264961087021922041886) (lf 128107668906181) (lf 128107668906181)) (node (lf 876647) (lf 1080987069562224716) (lf 876647) (lf 876647))) (node (node (lf 1286173) (lf 9482761497348356702400) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 963849490866044944) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53331750412305) (lf 7084387489496965791790) (lf 53331750412305) (lf 53331750412305)) (lf 1126029664986939562)) (node (node (lf 87046200935750735069642768) (lf 3326269) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672815) (lf 1117024658647875600) (lf 69823216672815) (lf 69823216672815)) (node (lf 135804653068439) (lf 7527136373262611120182) (lf 135804653068439) (lf 135804653068439)) (lf 16846348531)))) (node (node (node (node (lf 9518817189505810874372) (lf 139104933028069) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1400995) (lf 3260743) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 963864884028997656) (lf 140200551866551) (lf 140200551866551)) (node (lf 66526963769429) (lf 9150512902146787754038) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 25839664226315) (lf 9445854497302812360920) (lf 25839664226315) (lf 25839664226315)) (node (lf 12685025453) (lf 3219847) (lf 12685025453) (lf 12685025453)) (node (lf 1026932878649893058) (lf 138554572242968) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038159) (lf 9298122889031309770816) (lf 14967038159) (lf 14967038159))) (node (node (lf 1474716) (lf 1153061709118423230) (lf 1474716) (lf 1474716)) (node (lf 4228309015) (lf 1144016570873266234) (lf 4228309015) (lf 4228309015)) (node (lf 59929625501773) (lf 9298086841542593069086) (lf 59929625501773) (lf 59929625501773)) (node (lf 1876069) (lf 1144031961552699476) (lf 1876069) (lf 1876069))) (node (node (lf 52228882882575) (lf 3244303) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 1080959577744588816) (lf 68723839311917) (lf 68723839311917)) (node (lf 132505178595473) (lf 1080976072432517166) (lf 132505178595473) (lf 132505178595473)) (lf 132507057627309))) (node (node (node (lf 4764917767) (lf 113038991888536552793096246) (lf 4764917767) (lf 4764917767)) (node (lf 466953) (lf 3227993) (lf 466953) (lf 466953)) (node (lf 70922862583869) (lf 864791188308672536) (lf 70922862583869) (lf 70922862583869)) (node (lf 136903762043081) (lf 1135039059707527222) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 113810124972175) (lf 9372081034555501134010) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 900827137522073616) (lf 105015240155279) (lf 105015240155279)) (node (lf 113812943986823) (lf 7600959364060951412764) (lf 113812943986823) (lf 113812943986823)) (node (lf 70925010214945) (lf 9371864833728054919240) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 84023517546408279848181766) (lf 116061638510497148659564608) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107986675685179542) (lf 131954817695811) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8707854109071898132676) (lf 7084369473998944649260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974951) (lf 1135039062526099552) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 3375389) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 7527172381168909221904) (lf 103916399665325) (lf 103916399665325)) (node (lf 8855446076609772716176) (lf 1135039059170656302) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523472943))) (node (node (node (lf 4899151881) (lf 9372063017957968363734) (lf 4899151881) (lf 4899151881)) (node (lf 1908873) (lf 3342691) (lf 1908873) (lf 1908873)) (node (lf 141300197744801) (lf 963875879145439256) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826971) (lf 1080976073237823546) (lf 1826971) (lf 1826971))) (node (node (lf 44532435656719) (lf 139105067180221) (lf 44532435656719) (lf 44532435656719)) (node (lf 11879702701) (lf 900827138461597726) (lf 11879702701) (lf 11879702701)) (node (lf 44535120437257) (lf 7600842271570151194654) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345441441) (lf 9150593976835685220424) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10330573028832560988168) (lf 141304224686305) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228358203) (lf 1008923975214694486) (lf 4228358203) (lf 4228358203)) (node (lf 999913480378728646) (lf 1080977171809943596) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16175145161) (lf 1704016) (lf 16175145161) (lf 16175145161))) (node (node (lf 53328528793617) (lf 3375405) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808194401632412) (lf 9371873810140984098832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 119311441748119) (lf 7896107282434980642868) (lf 119311441748119) (lf 119311441748119)) (lf 1153054011597390000))) (node (node (node (lf 11611021451) (lf 141303956300021) (lf 11611021451) (lf 11611021451)) (node (lf 8633859947400709554314) (lf 3195253) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 1008919572671741976) (lf 1630403) (lf 1630403)) (node (lf 15101304989) (lf 9150503900445091135552) (lf 15101304989) (lf 15101304989))) (node (node (lf 14027071633) (lf 2089087) (lf 14027071633) (lf 14027071633)) (node (lf 1378164162030911540) (lf 1144009973803499566) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 8560262142083443769540) (lf 7084387480700872769566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13060808272824844976194) (lf 9372062994310682837068) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (node (lf 1126003273486385306) (lf 7526974222785304559632) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53331750363153) (lf 8264979110216524578862) (lf 53331750363153) (lf 53331750363153)) (lf 68726792233005)) (node (node (lf 123705863954589) (lf 3277119) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856891422) (lf 963856087935844376) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 9076798002144061571222) (lf 1080969475899523126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329415253)))) (node (node (node (node (lf 1597575) (lf 1135043461982863540) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 3375437) (lf 15369347237) (lf 15369347237)) (node (lf 105015642808479) (lf 900815587817930776) (lf 105015642808479) (lf 105015642808479)) (node (lf 66526426865689) (lf 131953609834550) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 43433863667727) (lf 9445854497302006923448) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 3539325) (lf 130304812884133) (lf 130304812884133)) (node (lf 125358017388738) (lf 7084324429206577840156) (lf 125358017388738) (lf 125358017388738)) (node (lf 14966972575) (lf 9371954901322555981888) (lf 14966972575) (lf 14966972575))) (node (node (lf 30238650343447) (lf 70927023841401) (lf 30238650343447) (lf 30238650343447)) (node (lf 65425170161687) (lf 1008911880586788928) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432139) (lf 9371909846634584522782) (lf 14027432139) (lf 14027432139)) (node (lf 7852564549) (lf 138554572243028) (lf 7852564549) (lf 7852564549))) (node (node (lf 105014166282395) (lf 3408145) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 7896026197850478526480) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506252353741) (lf 8265069182209072152622) (lf 132506252353741) (lf 132506252353741)) (lf 9298240007368016167116))) (node (node (node (lf 10134610055) (lf 136905775538391) (lf 10134610055) (lf 10134610055)) (node (lf 1450151) (lf 3359067) (lf 1450151) (lf 1450151)) (node (lf 96718788228421268288241696) (lf 1008906378532012056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136354006221000) (lf 9372080996614564446262) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 113811198697611) (lf 70926889558077) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105872015) (lf 131952335257616) (lf 105015105872015) (lf 105015105872015)) (node (lf 127008023109831) (lf 963856087936303132) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179345) (lf 1080977173688991816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 118209782145171) (lf 141304359002353) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 131955086164035) (lf 3825655833) (lf 3825655833)) (node (lf 6376005711) (lf 7527136367765052981292) (lf 6376005711) (lf 6376005711)) (node (lf 15638257863) (lf 1135043461646352504) (lf 15638257863) (lf 15638257863))) (node (node (lf 8191210140627843104910) (lf 3408159) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021021) (lf 1080973871395962896) (lf 139100906021021) (lf 139100906021021)) (node (lf 64327403610195) (lf 819754093865517108) (lf 64327403610195) (lf 64327403610195)) (lf 1648386739964330030))) (node (node (node (lf 109960827576454) (lf 9372063017957162926262) (lf 109960827576454) (lf 109960827576454)) (node (lf 10994520702001000833034) (lf 3260781) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 141300197728417) (lf 927851479636181016) (lf 141300197728417) (lf 141300197728417)) (node (lf 2056395) (lf 1135039059975962682) (lf 2056395) (lf 2056395))) (node (node (lf 9731956873) (lf 141304224653533) (lf 9731956873) (lf 9731956873)) (node (lf 12953460909) (lf 878307491996762156) (lf 12953460909) (lf 12953460909)) (node (lf 128106595147973) (lf 1080959578684112926) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445746397716005191840) (lf 1144046260170244168) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10671595675) (lf 141303956250817) (lf 10671595675) (lf 10671595675)) (node (lf 3959775259) (lf 1117015863829921888) (lf 3959775259) (lf 3959775259)) (node (lf 999913480378695822) (lf 1144046258291195948) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 893035) (lf 2015350) (lf 893035) (lf 893035))) (node (node (lf 35736342732817) (lf 3227955) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356244511) (lf 1116971880478834704) (lf 35738356244511) (lf 35738356244511)) (node (lf 135804250415303) (lf 9371873829932193398836) (lf 135804250415303) (lf 135804250415303)) (lf 7986913395))) (node (node (node (lf 11611119761) (lf 141303956300009) (lf 11611119761) (lf 11611119761)) (node (lf 59926672416811) (lf 3162487) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734412161093) (lf 16106815512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232406172) (lf 8265069192104676802624) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 1204243) (lf 8523800639) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 900827140072210486) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443769480) (lf 8265006123018195828766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876163) (lf 1080981572138221646) (lf 1876163) (lf 1876163))) (node (node (lf 1319069) (lf 3285391) (lf 1319069) (lf 1319069)) (node (lf 35738222026797) (lf 7084261372214724771856) (lf 35738222026797) (lf 35738222026797)) (node (lf 12396644407632502292496) (lf 7600923345159537033262) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13429788191944845393964)) (node (node (lf 106113677893777) (lf 3506497) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405495) (lf 837756396002066456) (lf 106115691405495) (lf 106115691405495)) (node (lf 1777753) (lf 8265042165009354391606) (lf 1777753) (lf 1777753)) (lf 66528306045013))))) (node (node (node (node (node (lf 548869) (lf 112434676557187077582389300) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 3227973) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691372703) (lf 963857187447488536) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287348809) (lf 1080976072969388086) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 112160656195722) (lf 141303956283625) (lf 112160656195722) (lf 112160656195722)) (node (lf 11879686315) (lf 3309943) (lf 11879686315) (lf 11879686315)) (node (lf 46734412128261) (lf 1135024762163740696) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054863) (lf 963875879145603136) (lf 6376054863) (lf 6376054863))) (node (node (lf 10403111059) (lf 141304358953151) (lf 10403111059) (lf 10403111059)) (node (lf 16443187381) (lf 131953610481718) (lf 16443187381) (lf 16443187381)) (node (lf 13758980235) (lf 7600959365160463040542) (lf 13758980235) (lf 13758980235)) (node (lf 1892515) (lf 9298167932724164952142) (lf 1892515) (lf 1892515))) (node (node (lf 14832607389) (lf 3375365) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 7084324422609508073488) (lf 68723570860085) (lf 68723570860085)) (node (lf 132505178595533) (lf 9371810776238875213870) (lf 132505178595533) (lf 132505178595533)) (lf 139104127639757))) (node (node (node (lf 1597587) (lf 66528440377431) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 3260753) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588751548590) (lf 1144009971319816216) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 103972048137830297584173128) (lf 9150548930943806783542) (lf 103972048137830297584173128) (lf 103972048137830297584173128))) (node (node (lf 81605370723245044590043142) (lf 16980599027) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719403) (lf 3211649) (lf 3288719403) (lf 3288719403)) (node (lf 98531217821735768226848834) (lf 9297978754052024352796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 53332689952801) (lf 7600977402648716738632) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 30238650327047) (lf 70927023611969) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642742935) (lf 927851487487967304) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432133) (lf 1144046257351671838) (lf 14027432133) (lf 14027432133)) (node (lf 15906676933) (lf 9298167937122211463254) (lf 15906676933) (lf 15906676933))) (node (node (lf 122606352326799) (lf 3227927) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919622172) (lf 1080966174814453776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 132505178546321) (lf 963865983540953134) (lf 132505178546321) (lf 132505178546321)) (lf 9298240007367613317292))) (node (node (node (lf 13356032135) (lf 136905775308983) (lf 13356032135) (lf 13356032135)) (node (lf 1351817) (lf 3514795) (lf 1351817) (lf 1351817)) (node (lf 106115691421873) (lf 864793387331960856) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810643) (lf 8265006138411358617658) (lf 1810643) (lf 1810643))) (node (node (lf 6420178585566483398790) (lf 114852675792889672658288700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780697969049742) (lf 123151745310744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8486466154191170060422) (lf 1144046257217454108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345474265) (lf 1135017065582329928) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 963857191810515078) (lf 141304358969537) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526455) (lf 1008919579315667022) (lf 12953526455) (lf 12953526455)) (node (lf 114912858300615) (lf 1080969475228434476) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121032777) (lf 1228822) (lf 8121032777) (lf 8121032777))) (node (node (lf 18144022470673) (lf 3408169) (lf 18144022470673) (lf 18144022470673)) (node (lf 139101174472877) (lf 9371864802941729341456) (lf 139101174472877) (lf 139101174472877)) (node (lf 48934106488855) (lf 7600896326860307644468) (lf 48934106488855) (lf 48934106488855)) (lf 141303419347121))) (node (node (node (lf 1400971) (lf 70926621139033) (lf 1400971) (lf 1400971)) (node (lf 10994736881380318601226) (lf 3244399) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 9445602264933595545760) (lf 112155823800344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510321741) (lf 7896107289032050409536) (lf 6510321741) (lf 6510321741))) (node (node (lf 114908697059465) (lf 139104127525053) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 900815593925050414) (lf 16174686353) (lf 16174686353)) (node (lf 128107668906183) (lf 1080962877219045406) (lf 128107668906183) (lf 128107668906183)) (node (lf 876645) (lf 131955086229580) (lf 876645) (lf 876645))) (node (node (lf 12550627475) (lf 9482770506747171569856) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 139654083887171) (lf 138001394393259) (lf 138001394393259)) (node (lf 44535523155985) (lf 7896026214343152943150) (lf 44535523155985) (lf 44535523155985)) (lf 15906726059)) (node (node (lf 53330676293657) (lf 3359031) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956079) (lf 1080987065535692816) (lf 69823350956079) (lf 69823350956079)) (node (lf 135804116164759) (lf 7896044233139708969014) (lf 135804116164759) (lf 135804116164759)) (lf 16577896691)))) (node (node (node (node (lf 155659) (lf 139104933028083) (lf 155659) (lf 155659)) (node (lf 1008911880453062800) (lf 3162439) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200686117023) (lf 1134993975837704216) (lf 140200686117023) (lf 140200686117023)) (node (lf 48934106505241) (lf 7896134305132256542774) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112161730035856) (lf 136905641107641) (lf 112161730035856) (lf 112161730035856)) (node (lf 12684992683) (lf 3449251) (lf 12684992683) (lf 12684992683)) (node (lf 97926681115941660810297348) (lf 1135030259721961496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321423) (lf 1144019866924777536) (lf 15101321423) (lf 15101321423))) (node (node (lf 1278098) (lf 1153061709118619870) (lf 1278098) (lf 1278098)) (node (lf 16443154597) (lf 900827140340645946) (lf 16443154597) (lf 16443154597)) (node (lf 1679437) (lf 1080976071358775326) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 9372062995410194464846) (lf 1990851) (lf 1990851))) (node (node (lf 34636831121423) (lf 3383707) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 7379481334988652527632) (lf 35738221977645) (lf 35738221977645)) (node (lf 114912858284177) (lf 8265042160611307880494) (lf 114912858284177) (lf 114912858284177)) (lf 132507057823917))) (node (node (node (lf 1105927) (lf 113039213253971786519593046) (lf 1105927) (lf 1105927)) (node (lf 303113) (lf 3424599) (lf 303113) (lf 303113)) (node (lf 9371806279240076607646) (lf 1008905279020367896) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 103972048137830297449857048) (lf 9298167919530025418806) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 96216999387271) (lf 17114816747) (lf 96216999387271) (lf 96216999387271)) (node (lf 4228243471) (lf 3342721) (lf 4228243471) (lf 4228243471)) (node (lf 98531217821735768159698950) (lf 8265006121918684200988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70925010280529) (lf 1080976074177347656) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 84023517438318590189256710) (lf 70926620958785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855785096552431766) (lf 1008916278633300040) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832738501) (lf 6862999537914772619308) (lf 14832738501) (lf 14832738501)) (node (lf 15369543845) (lf 1144046261109768278) (lf 15369543845) (lf 15369543845))) (node (node (lf 105014031999119) (lf 3424537) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115557187757) (lf 7896071233846752313360) (lf 106115557187757) (lf 106115557187757)) (node (lf 8855378520966094717072) (lf 1080987067548958766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523669583))) (node (node (node (lf 1677795333) (lf 140204310323415) (lf 1677795333) (lf 1677795333)) (node (lf 1908913) (lf 3228003) (lf 1908913) (lf 1908913)) (node (lf 141300197744825) (lf 918839882200645656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827027) (lf 9371810782835944980538) (lf 1827027) (lf 1827027))) (node (node (lf 7600842271574581174406) (lf 141304224768189) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4362477613) (lf 1008895937198424092) (lf 4362477613) (lf 4362477613)) (node (lf 48933166964805) (lf 7084333437505344225310) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345474209) (lf 9150548940839411433544) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7896026205551422750854) (lf 141304224751857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 1117005970372755534) (lf 16711688377) (lf 16711688377)) (node (lf 122609573945487) (lf 7600959372857044434988) (lf 122609573945487) (lf 122609573945487)) (node (lf 16712016101) (lf 1556542) (lf 16712016101) (lf 16712016101))) (node (node (lf 35736342749209) (lf 3260715) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 1080977169930895376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 103367511432038939215151126) (lf 7600923348458071916596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153054011597586640))) (node (node (node (lf 13624270987) (lf 113643491687329514818043960) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 3342703) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 1117004865827602456) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 7600977398250670227520) (lf 6241755165) (lf 6241755165))) (node (node (lf 10805715081) (lf 9445872513899808129212) (lf 10805715081) (lf 10805715081)) (node (lf 7718002741) (lf 95668451049518) (lf 7718002741) (lf 7718002741)) (node (lf 119310502109321) (lf 1080963976730689566) (lf 119310502109321) (lf 119310502109321)) (node (lf 942183) (lf 1117024662674407500) (lf 942183) (lf 942183))) (node (node (lf 1279055281669775386) (lf 3162371) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1126004373065261226) (lf 1008885487810838544) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53331750395977) (lf 7379535394676855488558) (lf 53331750395977) (lf 53331750395977)) (lf 1941613)) (node (node (lf 87046201075363972919820312) (lf 3162431) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216607263) (lf 1135039057157390352) (lf 69823216607263) (lf 69823216607263)) (node (lf 135804116066455) (lf 864791189650931766) (lf 135804116066455) (lf 135804116066455)) (lf 16577880275)))) (node (node (node (node (lf 1138823) (lf 139104933028021) (lf 1138823) (lf 1138823)) (node (lf 3020201989) (lf 3293511) (lf 3020201989) (lf 3020201989)) (node (lf 105015911243935) (lf 1008900880973791256) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332287332377) (lf 9371873831031705026614) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 25840603766799) (lf 9445854497302812360888) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812916909) (lf 3391869) (lf 130304812916909) (lf 130304812916909)) (node (lf 112163609419970) (lf 139654083887128) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587351) (lf 9371909865326282195008) (lf 17114587351) (lf 17114587351))) (node (node (lf 1237015) (lf 1153061708849987774) (lf 1237015) (lf 1237015)) (node (lf 7986470967) (lf 900827140743299136) (lf 7986470967) (lf 7986470967)) (node (lf 12249052440094493458500) (lf 963857187447930910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7047258181) (lf 131956428505172) (lf 7047258181) (lf 7047258181))) (node (node (lf 86441664369572614550798358) (lf 3260687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 9150368766067990708240) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709085556937) (lf 9371864819434403758126) (lf 123709085556937) (lf 123709085556937)) (lf 139104127590605))) (node (node (node (lf 9597689991) (lf 113039213253971785714155574) (lf 9597689991) (lf 9597689991)) (node (lf 860217) (lf 3277145) (lf 860217) (lf 860217)) (node (lf 70922862583841) (lf 918834384642424856) (lf 70922862583841) (lf 70922862583841)) (node (lf 136904298930377) (lf 1144046258962284598) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 113811198713999) (lf 2072701) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 927820693310562320) (lf 105015105904807) (lf 105015105904807)) (node (lf 127008023060679) (lf 1080976071224557596) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537232) (lf 927851480038883400) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 84023517546408279781031942) (lf 14167680482238421270592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 131954818703432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1695823) (lf 7896026213243641315372) (lf 1695823) (lf 1695823)) (node (lf 843847) (lf 1144046261780856928) (lf 843847) (lf 843847))) (node (node (lf 7010483411371519295630) (lf 3391773) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665309) (lf 7600959357463881646096) (lf 103916399665309) (lf 103916399665309)) (node (lf 5839167571) (lf 1144046258425413678) (lf 5839167571) (lf 5839167571)) (lf 1648386739964526670))) (node (node (node (lf 9731907719) (lf 9372063017957968363702) (lf 9731907719) (lf 9731907719)) (node (lf 8560118009300832780424) (lf 3178861) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197728441) (lf 1008911876090232856) (lf 141300197728441) (lf 141300197728441)) (node (lf 1728715) (lf 9150503897146556252218) (lf 1728715) (lf 1728715))) (node (node (lf 10035244966473436872712) (lf 141304224719085) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12953460911) (lf 1008895937332641822) (lf 12953460911) (lf 12953460911)) (node (lf 99135754527527676485877768) (lf 783713202218582046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 141302345375905) (lf 9298167929425630068808) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 84628054252200188107210760) (lf 141304224686273) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638710399019) (lf 1008923970718318659) (lf 34638710399019) (lf 34638710399019)) (node (lf 8191291231262545068174) (lf 1080981569856520236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712016073) (lf 1769560) (lf 16712016073) (lf 16712016073))) (node (node (lf 53330676293663) (lf 3391789) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 963849490866536464) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610110881991) (lf 9298059832039456702516) (lf 122610110881991) (lf 122610110881991)) (lf 1153054011328954544))) (node (node (node (lf 13758505099) (lf 136905775554793) (lf 13758505099) (lf 13758505099)) (node (lf 8633913990596238000266) (lf 3228021) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663171) (lf 131955220398104) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229))) (node (node (lf 14027202705) (lf 8658083959) (lf 14027202705) (lf 14027202705)) (node (lf 1378164161762459666) (lf 1144009971319988270) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 7969930299079227113608) (lf 1080966175753977886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892581) (lf 963883575726997582) (lf 1892581) (lf 1892581))) (node (node (lf 103914654638235) (lf 3227907) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004372998013082) (lf 6420178585559972954128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12396644407632502292552) (lf 1080966176827719726) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 13429788191944845590604)) (node (node (lf 106113677910161) (lf 3326271) (lf 106113677910161) (lf 106113677910161)) (node (lf 96114251527134608856825886) (lf 1008892084880637976) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076770979996205891734) (lf 9371810780636921724982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 64329148440629)))) (node (node (node (node (lf 1204363) (lf 1117027414004498612) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 3391821) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140200551833775) (lf 918829986595848216) (lf 140200551833775) (lf 140200551833775)) (node (lf 66526963769417) (lf 1116992771199762486) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 81604190059559036492267526) (lf 9445854496202495295672) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15906218149) (lf 3359103) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 1080958479038251036) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1117024661869101120) (lf 17114587295) (lf 17114587295))) (node (node (lf 47830836387863) (lf 70927023841377) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 1116998268757762112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 130305886871749) (lf 1080987066475216926) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906709733) (lf 139654083887188) (lf 15906709733) (lf 15906709733))) (node (node (lf 88521357582479) (lf 3457297) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 8264961079325340647440) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709085556881) (lf 1080977171944161326) (lf 123709085556881) (lf 123709085556881)) (lf 9298240007368016167084))) (node (node (node (lf 11208351879) (lf 140204444672231) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 3318163) (lf 1515687) (lf 1515687)) (node (lf 96718788228421268288176160) (lf 131953609588760) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117015867454570696) (lf 7379562422871689527354) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 96217938911367) (lf 70926889492541) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 131951059558416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211393151111) (lf 1080981568782778396) (lf 118211393151111) (lf 118211393151111)) (node (lf 141302345490649) (lf 9298086864632337252424) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 100615985488007) (lf 141304359002337) (lf 100615985488007) (lf 100615985488007)) (node (lf 8120639543) (lf 131955087138892) (lf 8120639543) (lf 8120639543)) (node (lf 5436465167) (lf 7600923344060025405484) (lf 5436465167) (lf 5436465167)) (node (lf 16577781959) (lf 1144050660901109880) (lf 16577781959) (lf 16577781959))) (node (node (lf 8191210140627843072142) (lf 3178785) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557138605) (lf 7600977371862391160848) (lf 106115557138605) (lf 106115557138605)) (node (lf 64327403610181) (lf 7896026217641687826484) (lf 64327403610181) (lf 64327403610181)) (lf 1648386739695894574))) (node (node (node (lf 1138699) (lf 9372058511608756486326) (lf 1138699) (lf 1138699)) (node (lf 10994736881380318609451) (lf 3309933) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 141300197695649) (lf 963880277192015896) (lf 141300197695649) (lf 141300197695649)) (node (lf 1663131) (lf 1144046259230720058) (lf 1663131) (lf 1663131))) (node (node (lf 10805715087) (lf 141304224653501) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 1008900885470511148) (lf 11879686289) (lf 11879686289)) (node (lf 110514274869385) (lf 9150368773764572102686) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445746397716005126304) (lf 9298276015816687157320) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 12550643867) (lf 141303956119745) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559979) (lf 1135030262339436640) (lf 105016045559979) (lf 105016045559979)) (node (lf 999912930287337614) (lf 6862999539014284247086) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7315742763) (lf 2097280) (lf 7315742763) (lf 7315742763))) (node (node (lf 53328528777233) (lf 3277107) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956091) (lf 1143993478645710864) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311441649815) (lf 1080981570393391156) (lf 119311441649815) (lf 119311441649815)) (lf 958579))) (node (node (node (lf 13758603409) (lf 141303956299993) (lf 13758603409) (lf 13758603409)) (node (lf 59927477723179) (lf 3211639) (lf 59927477723179) (lf 59927477723179)) (node (lf 55530505183301) (lf 138546787287064) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 1080977173152120896) (lf 1826911) (lf 1826911))) (node (node (lf 188435) (lf 115457138711704186634616894) (lf 188435) (lf 188435)) (node (lf 4094074917) (lf 927848737836482614) (lf 4094074917) (lf 4094074917)) (node (lf 8560262142083443753096) (lf 1080969474288910366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876131) (lf 9298122896727891165262) (lf 1876131) (lf 1876131))) (node (node (lf 12684894365) (lf 3293443) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026781) (lf 7526983229984559317008) (lf 35738222026781) (lf 35738222026781)) (node (lf 12396644407632502259728) (lf 8265006131814288850990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 110016824868412175078228012)) (node (node (lf 123705863938193) (lf 3522881) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405487) (lf 864777994168942616) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287348821) (lf 1080973873946099766) (lf 53332287348821) (lf 53332287348821)) (lf 66528305913909))))))
set_option maxRecDepth 524288 in
private def p529141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac7a88473009a013c003800500060004817831b12ea3d745268a591fbe170c09789a712f22654050853f0f66150c3d68f551ea6149c26c84991f261c547bb8f5a9fbf00ac7a884731fbe14dc816502789b213027efc06700563d440268051000600040508991132a26644b88979130228845528a1314da40a47ef8527204a02347a48293051e3d647a6902710be216c47a890710c23d7c21c88bf126540de2e585c91ea63d5c26d849aa06b019c13c50338fba1c64818c975149a1bd2817c02b1ea211cc026804f000a000c0008993134a0284096812f0a6e0c6c2e18f5d205b14fc2a18f551ea6136439f84c09fbf3d540338091009a0144000853f20523f7c815c08d0a1e15ea7efcf55042a00ac7a8804d00a209ec149828f050e3d647a6857b0a1e409c42f8fdf120e24343b5826d0faa156c72c50298e661cfc2558f529fbf1d74239885f0e26241c803872b1ebe3f7c3bc502788e61bec24e502581ea149c043502380563d44026804f000a000c000812d134a269c4ba897913b6265417d80a10fbe14fc2a18f5b1eaa3d4c26c8f92a04300143f082faa03f0bec80ec9a520372a544ed50198a62127280bc4730b8617242e58f571ea6136c2605015930226aa809c31b1eb940463b08266a01f2a4c4e4500d93a2028c805c9811331402603082931e95401e37386e511ea1eda146c28d1e953efe7df8f4aa00b0d5417a50038dd21b942e28838a0030c0417c4fff93963ff654a89929ff7219441a4ff989a214ec2554fbf8036005c7df4ff79ea601147a34fe19fc23d1a7fac2771e953fce38488189fe32a544e54fef8dd20f641ea8fed85fa0d4c17c4feb81be06941064fe98dd20d6417c4fe78036005c3b3829304e93f961a98fb29fc711547a4455d90fe3d722acc5590ca215727f0c03d1e893f7e45e8f5a930726144c14fdd895615dc7edcfd9141d3f0600d801705c23f027ecca9314413f5e7848f03125e39fa7eac2e71b3d3f4e1558f4a9fa300640874fcf90723f365428fcb94d628527e4c2751e953f1e2168f4e9f8b20647ad4fc380863d1a7e0c2ad1e963efe3b382749f7b3d1c7a78f490342083236ac6d51e913eee18a82fa9f73272c7dbca9514213ed621a88bd07453ece13c8f4a9f5f132c29b85c309423d4c23a804109853e6e39287c511ae1e7a045c06d1e8e022c7d78f9a9f630d7c1384faf85763eb618a8f4e9f3f1b5c22e820e9f3b1f147ac418191f610d41fc4135916e1dfa045c06d1f3e3d74020854d08ea1cfc26485dd1eae3d1c2e18135011604c40a88f4901d63dc41528f9d1e9e13147d6817d086202140c0828f12e23d341aa89ef07e1022e7ce804108ea15347cf8f5d0e7e13242f4806d042a268c4b8808b030209dc07180c902ca3db40dd4fa98a1e02227d3c52b0f8a16c27bac7e70e4a1c4a0c0c04108ea15347cf8f5d0e7e13142718fa705721394159828b04ae09ec26485e900da0854071829301923d643ae8029030205840dd4181808211d42a6873f098a132426c8f5114061c6c07180c908de178c2f4819b02fa021c28785290a3a3dd43318f5b0fda21ec38d8a570efe22dc183881c81173e9c02084750a9a3e7c7ae873f0992178c2f4806d042a1da43b5826b01c603247d481bb0cc614a40c0808a9f5305840144fa780da3e6a09ac54d008201b40c4813501a20aec7a74fa5842a1c5438d87131f471d9c7ac4f9f9f3e0c6c7a34f9f9e8e01042a68fa108ea01b47ce8f4f026a3e9447e8f9f0e0213142708f5702a23d240758f71054a3ea27cfcf471f3a3d3c47e8fa500da04d439a80410a9a3e847cf82a51f4e0fe44f9897915023e8a7d3c0410a9a3d1c7d28f9d1f3e0a947d782b91e9e01b409a8fa1104a3ec47a4815103ce10dc7ab8f5f0da23e9c059833919d93ec602084750a9a3d1c7d28f9d1f3e0a947d784c300da3d3c09a8fa1104a085407580c9034e3e9c36985f50b7200a27d3c8fd0e6a08542d985ad1f6209dc1a98fa707f53ec6287873504f61e547ac875d0f72298c533897112f2295c540877b0dd220e27d7cf9d1e9e23f40368135008215347d084e11eae05447a480eb1f533ea41fc84311f5b05f40438597041d3eae004800f026d3ea639a8fa793e627d44bc897d150229a441c86f30f713e7e2a6804108ea01b410a8f471ee2034413c80eb02ca3d240dd81510d323e7a7d2c06d1e8e3e747a781351e8e01042a68fa1026226ac4c08a871e9e1cd447e8fa38fc220e27d0c4750b8617247cfc4c309c23d5a7cec06d05763e6e0718f709f330d4c17d41358a9a01040c4818d019203ac7a441318262002c09a4f978ec21bd2419c8330dde20da7cacf5911be3d327c9c72b08e6126a7c8c7390a763e3e01984aa9f1b11cc24e4f8b899613642758f531eae11c439c80330b8a12b27c4cf5309b63d5a7c3c6e50dda1dfa7c2c6e90de61dfa7c1c8071f030bf40894f7f8eba3d827bec0e30b613dee10a82a5055e09d40368f449ef31d8415587c09eef1f7c37a4f758996138424485bf1ead3dce26584d909c23d447ab85bf091d12ae23884aa9ee301042a680ca9edf1d745348a5d0ef21b943db4f6d82fa02127b5c433031e0fda7b4c03d01d6067c0644f678eba08547a5827f1ecb0aac1ab825e9ec7034c07180f51e8a3d2415780a7831e02960528009014d3d8638d85130eed) (q (ReplayFast.packedGroup 6 0x25d44bc89811442272c4d38a6d026641b42028411044240047a5806704d640e404650018eb605f40158f51000609641309011058609ec1ac80f31e9a021404783d500d214c4454876c96d307ac048802b1ea2013402780510006000480b831320ea3d2483880a31322264c4ca899912e225d44bc89811442272c4ed89a714da40048318b69206a23d483b8f4aa0d71cd47ae506380563d44239804d00a20d4c8088f4b042a3ec47a687ad1eb61cac831501180064042800c02b1ea2013c00280010eb641b4097818920d61d6c0be802b1ea20134027800316d210b41a988b3089211441338f4b00ce1d9c8005075a02e0c4c0f5802b1ea201340278005000600040c5809f1322264c4ca899912e225d44bc8981137e272c4ed89a7142629b409785c3204e41b483a88f520f23d7c4838f5d0e6a40dc3e087270eba3d6283cc8f520ee3d2c10a8fb1206a3d3420d84030872333a83bc7610f7941d62e1831300a2000c000831b1eba40a442f86fb0e221f9c7ad907506a61eb47a68fb120223d2a83ac02b1ea211cc026804f000640d42138f4b08621d8413381f106b23d3422590739ebe1ad43598f551eae149c2758498a0db170c37c87010e121d6c81b8f5d20d6217a80bc1eb20d2062c7a4901720da23d40018001009a01440158f5120e2028c4cc898114da264c4ba89db139605f48398005000640d47a5876104c2099c3e0827b06b21bbc7a682f708920bf41e7506d83d60134028802b1ea241a40c58f4920e2405c0c4800300020134051899312ea276c027906d20e70d4c810906f1eb941c629f85431eaa3d4c07a84d9171d41be0158f5108e601340288005000600040518993132a25d44bc89cb13b6284c17d90290de61f6c3ef82671eb63d2c39582150e2541b621584491e9a40d47a58359183540d610a9034a04f11cc29b853f0a8641447aa8f530dee409a80bd06903163d240c481eb012200ac7a8804d0006000437c875b20a2028c4c9899912ea26044e58a6d202e41ae47a87bca02f1d6c00190171e96099c1a98359085611247a6506983d6013402780050006000404f812d20cf2654832ca83134d2da6213842f03ee2da2831d03909394186358862ea09f26144d65043a09e3d6a811c1eb009a013c00280030002027c4ca8979134e04b409783130b860c6c6e1c85f1eb907ae048802b1ea211cc02782a503d606240c9818b013a3d3c7a4817d20860ab47a5821500ce3ec4812827904ea3d341a9836b04f60a4c14582871eb2370c189831b1eba400421688f5121a241c7af88bf1ede25f44ef87ad1eb61cac24e903b0a42408a3d6c0050f594006812845520021f5432286490ab631da6e1cf590eba0d4c0158f51009e014402590611eba370c48384150faa30fa830c02b1ea2013c003800500021cd43f0902113b6277c4ba897d134a294409986f50e2a40da6e1d05f1b8641843a0873b04ad370e7a687230e561f4c12b8f5b06220ca41808dc2a0c3417c7ac8f4d08e640ec38990010fce10b47ad88f106220ca418088c304ae378c3aa8dd6a0bf0c8c226842ca0bb03cc1708084a0b70094087505980d2198a82bc4db098d4156391872f04ad40de2399036a0a72a4c539504380563d4437c903b0e1a07ac0c58f4902fa064c7a7809d03120a94048804f055a3d2c03387690ed61d9c8128fb1202e0c4c18d8f5d208609b404280f3200210b448689072047156c81150439f62019c1388425050e400280bc70d1f623d343b38f5900563d440be8067204a1dac3b486f920761d6c3848701009a013c0288005202e0d4c136808d0a1e40e45108a2312e225d44ec8a5905e60bec17e83010dd23d6c3bb88b71041405e7d8806704e20a1c800842b202e1a6c2ad501791ea408c4838f5d0e6a1f8480b88390f6e40fe540902f9506299a811cf4d1eb23d7c47787d5117e3c2a800cf4d1eb211547af88ef0faa22fc64a4fb180ce0a3c7d847b388e604142dd41eb854a00ac7a88005055e0ab47a78f4b042a019c0f5827504f20a3c1a98f4d205e408c4ba87b313b6410c3958f5b0f5b1f7c80041eb855a3d2c1578f4f207e0a940158f51009a013c00180010df21c0438487ad030605f47a68f4920a202844c88971137e07ac21c8f5f009e0014000804d000600ac7a89051014226544bc89a7025e170c0338215208609c41a9902306260c6c7ae890710bd4146239853f0a863d547a9852709b21262821c473010612723d6c2ad1e961d9c7ac87090e02019c10a82af1e9e0a940158f51009a013c0028003000240bc4ba8a590f5a02844ca8979134e04b409783130f660c6c2e1835320863d7442f8271120e0a3c7af88bf1e99413e3958712a09b0bf417b503f80563d44026804f000a000c000816d207e04b44d189a712e225e452b89950f5a0282825c8b711760f4c2258f5ea0931c647bb47ad88e60ab429f85430f5a3d2c7aa8f5300ce149c26c808d09323e4c13d8293051e1c547ad8f591e9a230c3bc50478a4e3d52822c5951ea940fe81f8353054a0ab47a5821500ce09c41478f4d071a410e1568f4b042a019c1a982a504e20a4c7ac82790eb61be413d802b1ea240bc4ba8a59208311cc3be850f093940fe7d6816d0f6540f63af86f4a07711cc297849ca073143c293857b1ea940b6001827b054209947efc75f1eb11ece1568f4b0626) (ReplayFast.packedGroup 6 0x25d44bc8a21149a265405182a5055a3d2c10a806700523f9c7ac875d207208bc7ad87dd0e321bd283fc8650fba18ac5188a3312e225d453e8a75105e1b94405507d91f23d7a833ca931461410e3938f58a06f3d3417e818302253f7e18f811293cf285c37a898114a52756047831f83063d3211ac065005108b61168f4f03d63d1c080802b1ea211cc02680510006000415782350146264c4ca897512f2272c509831f1e9608540338029008a3d4c4ccc73709550c7e1ad9010845b07ac7a38101045a0a0e0be810e845b07ac7a3810100563d44239804d00a2001c0018001045a3d2c10a8067005201147a982350e6e12ac5078a11142625c44ba8979144229344ca80a3054a3f9c7ac875d207208bc8248f5a845f11cc395849c845b3d240f58f4700563d44026800300020ab43b082350146264c4ba89cb04ce0d4c11688f5045d08d68138543046717bc7a9422f83d63d1c028899512f2284c11785ef2086150c7a9422f93322604536802b1ea2409c3de422d84b207ac7a3832b020202440158f51009a01440018001045a0624217842905ae0b0c1118225029e40a40518dff208508b60f58f4706561d841ed8825009a08d4119822f045a001c0018001013e26444c9897112ea26fc53989cb13b62934133826106b209ec7a68183206e0f541e788b705fa0c347ad87df1fbe0c7c4f3898f13aa0a0c82487190e661cdc4038f5310c217bc42e5037865600ac7a8804d009e419c81b844508961bdc391872b10be215c2f0889ea0ef3d4437c8f8ca0db04040a4506980ca05e40b55043800e00042e185ef09523d4a81bc02b1ea2013402786fb0fce419c7ad90631e9909ae37d87ed0fde09aa812c4730a4201a428645958b2a03ea800c7550b1a13f26ffc9951a5f2a0c509426ba076198a0f5c1eb1e9e064c18a906883d709ac0f5901296d340fc3e041eb96d207ac0158f51009a000c0008d2f11ea10648008f4b00ce37fc0c58f4902fa40947aa853f014626644c08a6d206e1d6c3de4dffa0023d2c03382151a5e2da420c88f504d60c4c0f5802b1ea2013402780050006000404f8995133225e44c089a714da04bc2e1902720da37fa800cd2f16d2108c20688f503d602440158f51009a000c00082590ec240040c58f4902fa410c1618223044a40a480c502b933228fc536502988e641f280cc0a31332260453687bca00334bc47a81eb00563d44026804f000a000c000809f132a26644bc8981134e29b409785c3204e41da697c26b06262da40f5802b1ea20134028804b0006000480c8f4902fa34bc7a5806705620adc8128f550a7e028c4c88995133225c44bc8981144229cc4d38a1314da40a483f900104d240aa800c02b1ea2013c0028001200242062148189025d41fe239844d2072415424e500180ce08542e1906d10be217413b90010fce218483c8f5a9a5f40647a4817d16d207ac048802b1ea211cc0268003000209646978353082e0ffc808904313960b0c4ba8223044a264c051907d8a6e14fc2a18f551ea6408e26c84c49a5f096480c8f4904d60c4c0158f5120fa1bdc37d87270e561cbc8118f591eb606242148449089a11447a6831105460d64180827f1a5d41f613583130ec240647a4817d03d600ac7a8804d00a2000c000903b20a2028c4c9899512ea25e44e58a1320220984814835904f63d342248429031206a40ce90230fda1fbc331852100d2023280cc26b062607ac0158f51009a013c0288005000600040c5809f1322264c4ca899912e225d44bc8981137e29cc4e589db134e284c536812f0b86409c814906d10be217437d87110fb61f9c4308f5b20323d2c033907920f709dc1a9835f0f5a3d3283cc293051e3d647a6871911860c04403501980563d44239804d009e000c3b0901120c609841a982eb1e9a09ec0c1906707aa22dc4038719203141d638c90738ef61ddc13d88b707b141c600f810ea0df14c47ac5019a0323d62833c4730862112c83981f0a0c70d643d64b9b869a0452135cb6903d600ac7a8804d009e01440028003000241a40c58f4904d623d420c841f1736028c4ca899912f226044d38a6d026641b481bd0771e9608540338dff84ee0a4c7ac875d0f7909ae0f5802b1ea201340278007000a000c000826b1eba1cd46ff87150e4e1cac7ac8f5b0eba1f7437a8a4d12ea264c4d280a30266170c8134dff83d600ac7a8804d009e00140018001206e41440999067014509ae135906903163d240be818916d207ac0158f51009a013c028804b000a000c00090631736028c4c9899512ea25e44ed89a7142604cc81485c310be1f6c17d83531bfd2e6e29f85431eaa3d4c07a84d9173537fe04884290892113422884551e9a30cc1ac8f4b042a019c15b902504ee4154149828b20a21f5412b8dff1c2613742ac506382fa02440158f51009a012c00280030002101420882210646410c1619055042a019c8288277014641bc13d8293051e0a2c4c889931eb23d3412b897112ea1d7439d8a5713b64004820838705ed410e04880f305aa0b6c042808f041601a42938f550a7e2f3c347855aa02f0d1408a500188e61f6c3ef90429fbf001400182fb05ee0d6417e8f4d079e09ec1508fdf04c109ae834818b1e9205f45b481eb012200ac7a8804d009e0144002800300021be482880a31322264c4ca899912e2))) (q (q (ReplayFast.packedGroup 6 0x1040158f5120ae425c7ae4279956223d40158f5103d63d1403181d7009a013c028800500023d5c13c80df02fa0214559827b12d63d743f0831b0b921cd40998839214326ac51f8a8692d711cc03180410052040c08285311eb21d7429785210a1e1cfc85085370aa640e4331826b144622bc4ba871314b21c543bd427980563d442938f55009e01340f58f4503ae2ac47ab850f00a200140008f490d6216045108971134609e47ae831b0b9204ca13cc5271eaa14c47ac850f1eae3d243588581144225c4531875d11ea14bc290804100c611cc4b58029020a040c85085370aa61ef433182a5115e22c448582791fa73f4c7a750a18e7e11cc26284c909261a5c4248663213322bc389508d958a00a2558c02b1ea214c47ac85271eaa14bc287847303d63d1403181d7008201340278051000e2ac47ae90971eae42347a38101210600a47a58707212a1d7c7a486b10e6a16045108971149641247ad8f9309ba40bc36d868f0bd61322817cab9205e2d6a84bc02b1ea211cc0f58f4503ae01043f085311eb20134028800709b61cd424d86f70e2a13143ae85370dea40e47eccfd9149542365588f5d00563d440f58f4500c60c6c3f085311eb2149c7aa850f009a013c0288007000a00042e48133134626944d5897112ea26045108a5713b6293454382f705fa16043588f4901be05f4042827b0eba1cd43be877b209220d445b87151eb621844114ab180563d442938f550a5e14c40f58f4503ae01040318473009a013c028873f20ae3d5c5588f47020217bc01484c9212a154c7a486db10fe1ac40708ab8a0af1cfc23985dd20ad2ac60eb873f00563d442988f590a5e1484287847303d63d140318041009a013c02880050eba2ac406f817d010a09ec5598029020a040c84685370aa640e413586631442288c4b8897513b229643bd877d0e2a1c6445b87131eb61da4410830d1e960bf47f48f4ca11b11cc031804101be05f404285310a4e1cfc26280cb09ba0b543e98b70a10f25a47af4ab38a62149c5598abd09ba41743e94ab180563d4429885271eaa3d5c0eb873f0a5e148428781eb1e8a01040318473009a013c0288f490d6216045108a2512e225e44d18a3512d600a40818ab10992131c2a984dd0db6322c5b7902f81c21f4a558c1d70e7e00ac7a8804f00a2001400085c30bd204cc316826b213125ae29785310a4e21fc0708ab090ff3d547ab8f490d62010443f85530db62cbc5ad84dd0fa521fe7aa8f571e921ac439f8473099213142f484dd0db61f4c5ad47f792d63d7a0ebc02b1ea211cc026805100023d4c39b909f0fee3d740eb88f510fe127424b872709d63d647aa875d0a723f9e25587b717d740bc509487f83d63d1443f803d1e8e1fdc7ae81d700020144026802b1ea23d4c84f90ab1e9208bc7ad873700c6013c00380051eae171c2568a0f142a25c44be8a21135242840978f55031a038c7a78087121624344838183030a3d7c36e88ed1e9a1acc45e8bea90ff1fdc7ae81d703d63d140008051009a00ac7a88f53213e42ac7a4822f1eb61cdc0318473009e001c3ef90a721463d1c080908300523d2c84b8f550a7212ac5088a1312ea25e45268a67200e3e5a3fbcf5303d63d143fb803d210e3d1a3fbc02b1ea20004028804d1ea6427c0f58f4500c611cc8438f47020242220ebc1eb1e8a0004028804d00563d447a9909f21563d24239804f215200f47a381d71eae127424b86f70df61c8c39384eb1eaa14e47f3863710fe42347af86b51915075e0f58f4500020144026802b1ea23d4c84f90ab215200f47a38f49045e3d6c39b8063009e001c00285c7095a283c5088a1512e225d44be89e9144228c452689a9214204cc0978f550626038c043808902da060c13d8f4d1f1a1bdc37d87150e4e215c7ac88610eba230c316862b0dea075c3fb83aaa157018c06f817d010d42a60158f5108e607ac7a28063214e3d5c0008051009a3d4c84f804f00963d248518f47020200a437f87070e22425c81d84991eaa13f4358875710aa17b436d8ac4a14f00ac7a8800100a201347a9909f045e3d6c39b8473000e127424b872709d63d647aa875d0a72412425590a59f6e2932851c11700563d440008051009a3d4c39b81eb1e8a018c239804f000e00147ab85c7095a283c50a897112fa28844d4812f031242847aa80e3212e0324014854f020a17cc5b650a18a721ac42bf509f8e6e149c7aa853920723f6c2554aad9526283a141c2831e91270e4e18a3f155942765358a26a07b001c38c903ca1373f6c2bc50998626218442b509781c62ac284ac0df1561424e0d78144a12300a4847c1050206198a7f3c04f00a2001c002800110aa215c2e1831309523f9c099508d9eaa21fc31b8f5f0fb21ad4845c0e116dd422601486ff0939421e0278051000e001400087390b960c6c09984ad1fcf3f2c4d4422d90f23d5a0f5c02b1ea211cc0268007000600040f58f47020208b47ae87351fce3d4c02290831e960ab4843822f1eb61f7482880a3132625d45268f970e2a1272828d0510dee40a2843c02b1ea211cc0f58f4702023f9c7a9804521063d2c156804d00a2000c00085271eaa14fc81c80a3144242165498990a107085403380289fcf08b47ae873503d63d1c080802b1ea211cc0268051000e000c00085430956283c5088a1312e2) (ReplayFast.packedGroup 6 0x1f7c002835306be0bec7a589e3207a261452a4fd98e7e001c7aa8f570a1e3f647a884d321160c4c8748f5b0e3a42dc501897113b2292c87d8f5920f63eb286dc53f21b541ee00387df1eee3e5c3ad8f4b042a019c149907aa1f7001c87cc75d2091422e7ab8f551fb23d44287908b1eb243cc7ad90f78fce21d439290f591ae2062869c35306b23d2c10a80670ece434a879c4d3000e1c74877d0b7140625c44ec8a4b000e00143ef8f771f2e0bec3ad8f4b06a6085403390d3852609da845cf551ea21cfc0028001022e143c3ae90d31eb61f9c43a90e910aa170c8778f4f04ea25c44d18a63026e415c845818903263d2429b8f4500c6037c02080c884eb1d7438d8a571efe1dec45b827b21d6206440e8f4d0df21bfc183827f065e3d2c110806704e943be3ae8f550ede3d4400280010a1e43bc4b889a314c604cc09b815103123d240be8455040a082406f807701021b3c7a285350a7e14143dd82a5055a43c67a5821504e943be3ae871b14ae3dfc3bd88b704f643ac40c8f4d0df21bfc13f8f4b00ce09dc2088274a1a7134c00390b721a6280a876c2fd022943ae18688db10393f6628785311eb23f6439f831321d23d6c003875d21d6295c4b88a4b209143ae38c877711863d340c187190eee230c7a6877b04f622dc0038005062a1f7c8248f4f14a2112c4be907507aa277c7f650e98fce21d442b50e7833a43961b090689fb314bc290873f1fb21f9c39588751032215446585e90bc6438e847866302f2043a7ecc5311eb21cfc7aa8f570a1e3d6c7ec84cb21a61d7438c8a570eee230c7a6818321b23d24867815108ea001400090e102663d142e18041098d4386002800102a2437e0c5812ca1bb18644064fd99eb614c47ac850f1fb23d240be875d21b2434c52b50db83260abc05450d98e32001c00287770ef622dc461827b1e9a11741ec83d505fa0d4c179904921af277c5358a50a1ab3f4426450d392e2432e52589d92195434638c800500021a84304860b0bfe2014096880b116e230c0c482fd1e9a1174105808107b1433e4d28975219b29344ed90cb800e001482487df0eb61d7c17b82fb1e960c041a9821500ce09dc864c28f1e993f66002800102a21ac47ec85c30266268c4d2897112ea28c44ed86290c5a1ffc3f982f69fb31cfc23a80070eba431c7a28041099214dc8248fd90aed431e00280010316035409685811442431654989a2a187001400081370312064c10390c181be3d1285fc6710db142f645f827f0efd42ee0a886b30c5942e6031876f0a6a140c7e880c8a16f16fc38e8488a16b1f74432882ea167206443090b18fc220d27fdc7dd1ff542be002811505fa1f8417b50ad8e6e14e47ee50a98eba1eda853c0d304f6018c7b650a38ece237c148879ea12f000c3b08260a12b00147dd508d863e0212845c7b70f764226002800107de0fb409b40cd819a005c0675057800a00040a8818d025d40be1aa87aca047237c22e89689fa71d7c0018ab384c225ae3bd887f93922a4c52b45ef862a04da26dc95712c23b5a13cc8bb11863d7c7a6817f1f3d07ae357857683af16e408740518e6e01363ae87ba805700ac7a8847303d63d140eb804104f2013c0268f470202018c844404f88e6136c24b404d84f207ac7a281d7008200ac7a88473009a013c0288ab31eba1cfc2f7887f11ea3d5c8558f49045e3d6c0318f550d62408c29b896b030a40ec04687150e4e09ec7ac875d0afe2884511897112ea298c52c87bd0ef222ec4618f5f1e9a241c1478fd292d715442a98f571e923d54358847300c6010436d908d020a040c4b5890b0cc5408e39f811721563d242398041098a132426e85e910a2210481186db0dc2193448389491e9e06ec18a818d19dd408e7ab90ab1e923d54358822f1eb611cc031908b204600a45828b5d062a21a47a789071ebd408e7ab8f491eaa1ac41178f5b020625ac4838f5f0fae21a47994ab39eae00ac7a88279045e3d6c3ef804f000a000418d85c90e6a219409990a1106917be0f58f4503ae01040158f5108e61cfc2f7887f8a9a408a2f7c1d70e7e07ac7a2827921563d24031802b1ea211cc026804f009621fc2a985510bde19340c2903b04d6021c24b87230e4e1cbc07080b509621f4c42a885f0692095c6058329031a3d3a2f7c5510aa63d5c8558f491eaa1ac4020806308e61b6c84585ef0962125a2f7c6db1eae3d247aa86b10e7e11cc26384dd158a11cc0148105020617ba293c5271eb121fe7ab81eb1e8a09e48558f491eaa1ac40eb873f00563d441178f5b08e6018c020804d009e014400384c5099213742e185e90bc621fc0c2903b010e1c9c0708f590fa61d746458c7718fa325c33987af192a41243fc8a530c5a2ac64c08a3890ff3d5c8558f491eaa1ac403186db21162b142398029020621fa4b5c1171e923d3c0dd818d181121fe36d8f571e923d5435885ef204a1d943e98c8a8bdf1b6c7ab8f491eaa1ac4239826b0cc6322c3e987270a4f1d8c389427983d63d140eb804100c600ac7a88473009a013c028850f0a4e14c42978f551eb22ac447a896b1eae09e47a38101210600a47a590950ebe3d243588581144225c453185ef1eba1cd43db87b90a6e0a9415580d1035e3d3a2f7cf551eae3d243588707008211cc43f85ef049e132481785530db525ae0f58f4503ae)) (q (ReplayFast.packedGroup 6 0x21a48add14722b314c47a8514789a616fc85b8a0512ea28cc31381230c5d446649d8fd91ea943ce1b188d522293f667ab8f5b0a1e14c48798f509277115c7ec831312760c6c7ae903d1daf3d7c7ac8f4d117e1cfc3f3885f0bd242fc42b88771eaa3d5c35791471dae14d432e88ef2231451e7af8f591e9a22fc39f87e708ea1cac297911911de22a48a351198faa3cd2809c0c91e8924ee22b8fd920263d7c7ac8f5b1eae21a47aa86af0a1e45647a688bb0e321f7c180880714e629d453b897112ea25e44ec8aa714b61eb449d837d223145667af8f591eb622ec7ab88690e32001c7aa850f0fbe1d3c7a8915589a616fc85b880522a328245358a788e9f060c39f8f5f1eb23d6c45d8f5710d23d5435784750a5e45442f490bf0e9e1fb441e88e91e711d3e7af8f591eb622ec1898f551eae1abc42b915516b63cd447488ab1152396c38982eb0e9e3784182889ea2ab1d4c3ec824b113d454639f8f5f1eb23d6c45d83131eaa3d5c357847510be1fb4474912f0db2435634790d4a25f3c9c0918c8e9fb3115c7af8f551eae1abc00280011fb23d3c8978f5d0b92219c47c883714fa29fc543897112ea260455289db135624e409b83dd204144be7ec8457022e45448975153a296295a8a8cf4f1eb23d5c7aa8f5f0d5e40f47a688bf086a45548ac85e9217e454433b8ed70e42454a8a8c5350cba23bc8a851559e9a1f9c39f8f591eae3d547af86af08ea143c7c984cb22b617a485f9154a2b722fc39f86af08ea2154430893b155625f451381eb0a6e132402090271e8945468a88f5ea2b31f9c39f885f10aa21ec43b832f228b11d4120822709fe131a897c4571ebe3d647ab8f5b225e45147a6512f90d23d640c188bb0e32432c3ef897114e643b44034fd988ae3d7c7ab8fd91eba45648978f4ca2b3219c2e48f551eb21abc00288bf0fc220d453e8a7f12e225d455289db12760bdc1bd9020a25f143c7ab8f5f1eb23d742e49159225d419e83389a2a2b33fec38c88bb14fa25c452b91578eba1dda8a3c7130faa2d6a7eccf571eaa115c7af8f591fb23d348a28f5b0e7e1abc23a91470bd242fc8aa91570cee23bc32e8534a2af3d5c7aa8f5f0d5e45463ea9150a2ab1f9c7af8f591e9a22fc297872b22a623bc45488ab0e26085458883591e95454e3f38e2f108e20623eac7d5049e1f3a8a8ce2d1e6a3cdc423891d1e65453e18681830a4214bc39588210226234c847514d8e26006c264514b92e227628a3c73f08ae3d7c7aa8f591eae1abc7ec8f4d117e45147ad87e710aa21dc8a38ed70a6a194432e90bf11de1f3c79a4ed79eae3d547a884d31ebe1abc33886771dae3cd427f824d0fb1451e7ab8f5f1eb23d348a28f5b0e7e1f9c42a8877117e3d5435784750a5e1cac3e7914b02fa451c40b8f350db21a3c8858f0b0a7e3d128a5cf571eaa3d7c3578f490dc645260a88c8aa28f208408988ef115200943895145917e1c6487e830110d21f7c89ec9e3100e261453d4fd988ae3d7c7aa8f591eae1abc28781831fb244be81e8f5aa24b429c7a250cd9eae3d547a884d31ebe1abc2878151218e3d1488590bf191540f6186818302293f6638c903d219621a445d87df12e2295c5398aa50f02201c49d827b05fa10c41e744579eae3f6486691251eba3d3c18e8f570b921f8422b912f1e99115e7ab8f5d0b923d3c18e8117227a117422b8f49066623f40a88c44a24b3d5c7ec90cd1eba3d5418d9124a28706a4331419d833a3d228a0c2fd224d44fe54189dca24b172489f8f4d0fc20014000850f21a614c48108f5113b2276c269897112ea28844d28a7f026e04cc41a818902a2449289fc44b227b237c3f0911f1ff620d47ad88610e4a0c34411511f8fc2001453f897513b60bdc81082fd06a6060c1e950cd9eba17247ac911f1e9e4334898d1311e9944ee15790db2273064c1fd9137932e44d653589f4a267000c3af827f04c944c618e87e1225f0d5481089db12ea29fc896c8fd107143367ae8f4f063a17247aa8117219a3d6c18688db22563d2c0c1828f07b2117422b88fd1e920ccc71b86b112c238c2895c7e1063a001400180010ebe0d6c81089db13ba25d44bc89a514fe273409b883907de099a866c31d0b92433287cc975149a43e2894c97d14b9449e7a4817d0219447e7aa8f590a1e447c7a6831b0b920014000875d224e25c44d189d9026605447a4817d215d449e18d87e10b9200140008a2114ae448c4ed8975134a29fc09b8133106a06240a88625224b188c7a4858102fa11540698204a2471f8400282f720420e1c1c1877ca243406c53f511f8306112c2e48003063643347ad830d11b60f4c1ec835306be09ec8108f4b13be1d7c132911d92fa273a866cffb219a2a5453f511b93ba2a0c4e651198eba1dfa88bd10b035a198a88ac7ed0ec622d2889d10b1e89444610a876700da1c4c01487ed211d443e10a806d06ce4242886d10707a9442e020873f08ea17a42a984c8a2130aac808510784f60a447a582ab212d1ece3f785e30f65441600180010a7e028c05082a5055a0624215910386be3d2a880c17f1e9143d639387e710ea43d287fc35904c9436e001800121b543ee22e90fb031a3d2286bd0d705ed43f600287df06020bda87dc43108ba3d240a886b103e143760bf8114a117230c18090dd100d41ee3508580a07b) (ReplayFast.packedGroup 6 0x235c4848f4f12763d742e4831b15f63a567a687e106aa20e4890909495f70c3418d85c911ae1f8441c8a7f0542060c4ba83d713b60d4c810493b91ae1c9447a8475000a1cfc3f3890510ea1e6440d8dfb1e9a0bf418a83550a4644ec1798f4513ba01044bc9111139a44247a5490991ea00140008f57022e241c4848f5d0b920c6c3f0893b10723d3453f8a8712ea26044ed89ab20420bdc099838706f605447a484551d2a42cc2fa42758ece115c7ab82750a1e3d547ac8f5d0b920c6c57d8f4f11ea44c446d831b0b921f8489588391e9629f488f818300ce0a3c4b88085137e034c87d4afb91ea1d7449d8f4d0fc220e453e8a7f12e225d452b89db224524ee22588db0fc2447c41c427588ae241c7a783151eb2115c3ae8f55120e3d3c48087670fce1cfc47a84751eae143c49d827510a23cac7a689a706aa3d2489d8f4500822bec389872102fa037c03180850052040c1b88de921df0b843e94afb9e9e3d341aa821506de2bea13ac457120e3d3c3b388750fce1cfc7ac88f508ea3d5408b850f10b63cac7a690ef0e563d4413a89711322298c86d90a91e8a14dc02084c8a1df11d48a687130a6e3d9c85490cb93962a545324f2b90ea1f9c875493b920e21d448089050fce11d408b86f90a0a1db46fd8535211e3e4c8418819103e011c49f893d060e0cbc25c893a9bf719dc40c49a7800a00040a886b10866063409689a3134e25c44bc89bf14ae27cc0f783f5071a0e243be479990ea1f9c18688db10351d9e3b38f5d06363d6c3b38f5d0fba115c47a8f570b9221944178a7f12ea276c00281171bf61a5c3cc4dfb800200147ae87dd11ea1724432882f150e26044d5813302a23d2409b818914fe25d44ed89cb0a1e432c7ac8dfb1e9e3cac48c869121de458e22e910d82fe0822795cf4f1162229479590efa05e3d32795c45d02fe44326fdcf49031211540be82091292251479549bb931a26ea3ccc5f5020a1e5e82681108ecf115c4838f4f062a115c4838f4f1202241439f850f1eae3d547ad90cb1eb223d43cc8797129224fc3b38dfb0f3e0a4c8b34dfb800e1c543938f5109a643ba3b3c4750ece3d2c1ad91092276272c7a289750082299426485371ef11e6639f8f5b08ea3d5c428884922ce08543b387130e4e3d4426985bf0a4614cc8479083097237ea3cbcf5508ae143c7ab90cb1eb2241c48289010f323d3c39f88f508ea001c8b891731e9245d47a687970e22459c1aa90fd227627647a28971008201b450184c9098e00a428184cb211e42dc2968f508f2f3d3c39f8475022e216c8b187270e3e1e5c3c6914512da45de1a3832ea2c71c4c10a9162a2eb1cfc23a88df02fe11744b6879507aa0d4c89d87df21b242547a28f4b13b601047bd89750992299429b87bea2e711d400380050002143c0a8818d025a268c4d3897112f2280c4ca90db1e8a010426384cb216e45628b8cf4f0ece458a8b7c9cb22d72a544f847999e9e1cfc47a84751076459c10a87670e261e64291853300ce423c014827700820d4c89d8f44a2cf3d3c8b1cf4b21b31f7c1ad909522364422865c8f5000e1c648658f5d0b921f74432882f14fe433e4ba8a4d0eba1bd2865c9071e9e0c543ae8719000a0004865897114ae1ddc4618f4d030643647a48151031a433c09651198bfe3c7249dcf571c5a389444cc60b187d115e7aa8f57022e115c7af893b22321c946fe8f4d10be3d742e488670636458c8b3868f0d1a45ac44c847522de13248a68019102204428b7cf5d1ebe1cf444e834911ee38aa8a6c475229945ae3c188f71e5d459e7ab8f5f1eba219c39286af22ce45cc7ab8f5f1eba219c8b5847522de45c438951738fb620d453f897513b6434c81051719eba3d7c39e889d069223dc718516f84262c141a48334a2cf1e0c8b2c8f71e6d458e7ab8f5f1eba219c3928f550d5e42fc8b185f5020a42cc3c88f33102e0442859c7eb000a459c85982fd14fe25d43f089db05ed458e7ab8f5f1eba219c8b18f2490bf3d5c7aa8f5f0d5e11d439f87e710be21542f490bf22de1f9c392881890bf1f9c39f8dfd0e4a3d5c7aa8f5f0d5e11d442f85e90bc6211c85f916516be45be3c3879116b63dd28b2cf4d1ebe43347ba8215160a2d847a5831512420d647a78b1d1622100456b811d158943363b1876522da19e40bc866290bf21dc39f8dfd1ebe11d442f90cd0d1e1304264803b0a6213fa866c73f1eae3d5423a86af22ca416e32a86531e9a1d9c3c18f4b06ea0d6472d485f8e7e11d442f8787102e3dd4012811090bf42fc3f3873f10be0c4c43b8dfd1e9a1c947ab8f551ebe1abc23a8b5f0a62416c0be8f49087243343c187d71eea0b9458e505b9eae3d54357916d20b63dd28b6c78b0f0633041cf8d58a2cb3dd45a88ac50c0a2d526fecf571eaa3d7c35791611eba219c8b28dfd22d723dc79d4dfd9eae45847ae8f5f0636459418688e51eaa1abc08b916b1ea2134c0c182a107ae0f641a7889d04861d5c6fe83fd066d45ae7ae831b1eae0c347c9811509ba05fc44e8f49069245a60a88c3ca2cf1fac4105165861a19c486e86e2a2c7388c1a48f230ea622728b0c30d11ca1c943f38820a2bb0414087489991ee3cc244ac89504a6226288cc4571276457488c4b5f96be1c4c3c18f34a2bf0d341888249113d45762878f571eaa001c7af86af1eb6)))) (q (q (ReplayFast.packedGroup 6 0x4412826c3d5084e09ec14782a51fa63d2a4d6cf550d623d240bf86a108963d6437686e5000e143c4d688b70cee233c3bb8a5714b625c44bc8991140e42cc7a887b320b63a5688581a91e8a082c0699104935b3d543588f4902fe1a842258f59000e143c4f2896912ce0bf4430887d131210b67a885210a5e10b24c4c6ef0dca134c2df90b722a2202a216c17f0a6a1ecc3e9829505b641741ea842d00ca0d8c8a1402d9eb63d647a982751eae00b47a6890991861bbc372800500020c0487e898913b2276c4b8897514e62694406861d0c0604ca22bc97d132d00b67ab8f5304ea2424399850f005a19c44d6817f0d8641347a78457116e233c7ac86ef0dda1b940038f550a1e1ddc52b8a5b12e225e44d189d9140e3e0c85980d31ea21ecc290866300ca021484a828f1d29115e7a98909209a3d3c7ac84571ea90d961b383650cc5115e22e86c302fe19c439986ef0dda1b947a98475000a143c22b82fd05ee27644ed897112ea288452b89930ef609ec1ea90d921b63d2c7a28041214e443c2c085030996131222bc3d908ae0a3c7a5504d8d8619c482688b7119e42ba829c5350f66414a857cf590dda1b940038f550a1e1ddc52d8979140e42cc7a887b320b71484829d08f21ce198a826c44b02fe3d647aa86ef0dda1b9400380050a1e279417e82f713b225c45018a5721661dec7a8827b0f660f541b183610a42198a57dc6ef0dda1b9400289a3134a25c44ba8a5713b6413483949ad88ea3d547ab8f490db605442f4910b0d1e3d1426084cb218d00b67ac82751eaa3d5c287802d1e9e060c57d89ad08ba0f1c7a4898b134625c44df90fb01a60354810cf4500c602124d6c50f1eaa3d647a7818315f622dc4d6898b1e92083c0698f829fb3064c7a24f838e661bbc37686e508ea0014000877714b2296c4ba8979144629dc2c0857d099614dc26084c50b86006409986251f0526b637686e513592bee377800515f611747a4898b134626944b88975137e276c87d80d301aa3d140318085051e0bec74ac35b1e952bee37786e5000a00044b38fd910c20bf417b89d913b625c44ba8a2114e62694405898b1e92083c06985810c361804099498b800a00040a8818d025900b67ac8275005a22dc0c186ef0dda1b94287835e93131bbc3728005130f44f417b467fa0a627621afc0050eee295c4b889d9042f43b417b402d9eb209d47aa8f570306112c1ed83791236209437786ed0dca00ac00380050a1e279417e82f713b2276c4b889751406295c4d290b30eee1dec7a888b904f6085c3d983d506be0d8c1b08f4b04fa00b42978521130e2624331898f131619fc8858a9f13f63d1447f90e1087e3a72484cf590dda1b94002800115f63d3c4848f4d11863a5452b886b12e2182431189a302653a5646189c78a1e1dda484cf550d623d247ac86ed0dca143c0bf845d138e242474a8fd98dde1bb437283d306a641cc52b897113b24252484c2fd12112bee7aa86b11e923d6437686e50a1e11544e38fd91e9a230c57d4fd98a1e3d647aa86b11e9211544e386ed0dca05fc48482fd13ca3a5645b8afb8eee21ae37786e5000a000452b8a5b12e225e44d18a7710d527961e984572205271e35086ed0dca001400088610c12188c4b38133116e26b64d68777130a2982435c86b1009242637786e5000a000417b89d913b625c44ba8a73134a202c435c6170bfe04ca22bc6ed0dca000c1ec83d320e609ec1a98a6104ca0a9e4c289d284eb00140008f551eae115c47a82751ebe1abc48482a710d63d742e48867063620cc53f8a8712ea26044ed89ab026605447a489c71e9e27940bf8e9493cb0c6c85749c794fe25d44ed8a7d12e22a9447a80050fc2408417b89c71e9a0dec1c38934938f2394224911e90d72424153872508ae09d449d8f571eaa3d7c3578475022e1cfc3f38303062a3d3c486886b1e9a0cec7ba821516b63d2c3ca879106b22b7c5af8b11072a100c58e433b8fce1c943c587870f060cec6ac8b5f10820e6c8b690cd1bc2042c2dd486b9212458415343038fce3d7c18183191e9a21ac7a78435138e3dd41098b0522ee2c724e3c319115e416c48a486b8fce0c0c18c8f4d06763dd410a8b051e9610541ac8b1086771c943c3881886331c94472830d10350c0e430884315f63dd43c18e2c854f115c13a893b1eae3d547af86af11ea00140008f59054e3d742e48867063620cc53e8a8712e2260455289ab126224e409b8133117e10c40c481511e9a44347a442a79212115c13a893b1eae086610c8f4f062a3d7c7aa8f5912763d5c35788f50a1e40f47a688bf086a24dc5528aa712e225d44ec8a5906060a9c38a91568607001417e835505e50a9e3f382a710c2207a153c7d504773f6471642199ebe3d547ac86af12161f548848e2d04323d3445f8f350cee23ba10cc3190fe200ac1bc830d1bc2086419d82eb0606396c4f2841908360d7c4c58daf1a3e3d2c4e382a7025208ec791886b10823cca884cf550d5e21444218f231e66180c78b50b389a642da7ecc8431e652bee5ae884316091d9e7ab8f5f1eb621a47aa86af11ea1d9a49dc691217d242622b88f504ea24247ab8f5f1eb621a47aa86af000e143c8ad8fd892133d5c7af8f5b10d23d5435787678a1e3d6438c88bb12622a9c4ba8a5922ad09d622b88f51eaa3d5c3b382750e4a) (q (ReplayFast.packedGroup 6 0x1d9c7af8dfd0d5e23d449d886b1eba172418d8867106629f44b88a31217643747a4486b861a239408b8303062a0a840c18f4f07b2100c1eb47678e4a1e6483545318146112e4c989751396098210ccf5b04ea1bbc37280071eaa3d5c28782191ebe21a42258f4d117a45548ac444b9eae3d6c10c8f5f10d23d5435780070a1e456c7ab8f5b04323d7c7aa827510d21bbc3728007000a143c29882a103063d4426990b71312455450182fd116e25c41eb89d91f3108667ab82191e9a001c7aa850f0a623d4426990b71406434c4b889d90f59086610c82750dde3d547ab88df062a3d3c2258007000a143c29882a103063d441ec83d509a642dc17e8353141a032417c42199eaa3d5c10c8f4d000e143c2988f5109a642dc50680c921f9086613a86ef1eaa3d5c3b38f4f11be001c28785311ea2134c85b8a0312e2268c4c58f4908ba08623b3c8df04ea1bbc7aa8f570896086600380050a1e14c415081831ea20f6426990b705fa283417b80c9930a278a016cf53005a09d483580c91eae1d9c49d82188ecf032447a8f5904ea3d547ab850f120e3d3c7958f4d062a1bb44d38f4902fa1bbc37686e5000a0d5417d913b13b23d144b880df00c6295c3a7c0850a4309ec3bd40c99eae3d541af8f5904ea1bb437280050002143c81e8f4d0a423d7c35788bf0eee295c52c897112ea268c51181eb0b0214dc069874f1eba172418d8137031202647a2804100c603223a7c52104ea40f43a783131dad1d3e7ab850f1eaa3d641af8f5f0dda1b947a688bf0eee29644ba8a2303d62a9c52b897113b21abc377800505ee0bec1bd87af126d148613a906b207a3d347ac85211e9e1f9c13a873310ea215487483130dde3d5c2e1800500020d5417d89db13ba25d44bc89a5139a262c09b91331e9206240c98f4b02fa3d1403690c30082037c33880c9217212c47c945219eae000400282750e6643a418987e710ea21542e1850f0e9e04cc0a88f4902fa14823a7c6ef000a268c4d2897112ea295c4ed8fed05ee0e1c17d452184ea1ccc87487e710ea21542e183131eae3d541af86ef000a0004287811505fa0bdc4ec89db12e225d45108a57134a3fb40998137116e05440c48f4908aa08144b380d320f5116e3138a05152a28ca1afc4cb09a63e4c7a8428f8e5620820bfc44b1e9d00b67ac8f5304ea3d5c7ad802d0ece05fc7a6890920d6241c7d6417f8ece23d47ad8f57051e3d742e48865063620cc5438981135605fc49f894d223d0a3e3b389071e9e0c547ac8f550ece241c7a78f5b04ea1bbc7ab90d906be3d2c3388183000e143c2978067051e02147a880d309a642dc5018a05141225c44ba897d1346288c53c898b02fe16048688f4886bf3d5c3b38f5b04ea241c7a790d91e963d540c18f591202241437786ed0dca143c033828f06be021445b8941127e034c3bb8afb02fe3e0c304886a86bf085400380051eaa143c033828f06be141429082771ea20d4c26990b7085b0bec8a58a0286bf0a3c0338183042a11d429a908f0f66420c1b28041008e0f54138845b058d00b67a9802d20d609d20bfc005000204cc09b81510312458c7a4402d9eb63d647a982750dde1bb43728f570a1e00b47af886911761ddc52d897914ee201c0bf83011e9905fe2878f571eaa001c7ad8f591ebe22ec13a86ef0dca21a48aa86ed1ea2060c3a7835e805b3d6c7a9802d02fe3d3421686711eb20c4c13a850f1f5a230c7ab8fed1d2a11544ac8c0e9fdb1bb437287769d2b0c0437786e5000a000452b8a5b12e225e44d189d914ee1eb4406880706a618743019080981f3d5c7a486db02a2442c3498f450316303a216c3131f5a3d6413a8f550a1e3a5433b842c9d2b3d6c7ac8f4d118609d439986ef0dda1b947aa850f060210b447887ed115222ac42b8861100e29cc53b897112f2276452d90630efe3d2c13d821500ce09da216cf5b1e9a0c0446186ef0dda1b94216845512ce21843bb880713cb296c4d6ca8314ed10b67ab8f4902a21ac4647417f805a0c4c7ad8f591ea609d439986ed0dca001c7aa8f570a1e0c547a7842d0ce205fc45b88cf12a221742f486db20a61ddc52d8979140e42cc361c5211ea105fe3388f5704ea0c4c18a8f4f08963d6439986ef0dca001c0028f550a1e1b0c32886db02fe14847a884d3216e280c4b889d913ca3fb48264969930a266a361c67108963d64287818312d21b0c8298363209925a633884750db617a486a442d9eae3d4c13a8f5b005a0c4c18a8f4f135a112c7ac86ed000e3d54287905b02fe10b433b88cf12d2414c2908f5109a642dc502820f12ea034c511858092d306a474a842913220ee44b88a5720e910b618983151e9e26b422580071eaa143c4b4896710c221f48a3842ca0b73d5c7a982751eb600b418983151e9e26b47a4815120b642542908f5b1eae3d442df8c7aa12b233c33b88b702a23d4c18983151e9e26b42258f590e661bbc37686e51eaa143c29a87b303061ddc52b8a5914b625c44ba89791346288c53b909510ba21844a7880519823a64791860103ba160284ac0050002170c2f4812f211e198c0c490e4a0b73d5c7a4827506260c547a789ad0896001c7aa850f12ce21848a38f510f661484297844b1eb21bbc37280051eaa143c0c189e505fa41341a9836306c20be433189db221625d47a2899301aa) (ReplayFast.packedGroup 6 0x13847a98035095a28444ba89db21a60be2067c2bb1e89011636888d711121f1431d89631032190434b87e70fd613842fd4043860e0c3c0d98f511e8e0404021804509e213cc2708f53019e31f47a38043008a0c1c18781b31ea2040427884f309c23d4c0678485121231b2067c71b1eb23d343e287c90b32168c2c685a71ebe033c0d1848518ca313c2a18435087205247a241a398e2150c7a28c53086a10e40a4cf4f1e9206bc10640cf906611b2022c10103663d4438d8f59060e3d3402286390c8217842ef88891022205c7ae8f531ebe21bc240847f18fe31ec633891f190231f43c180ce808b06cc7a8871b1eb20c1c7a686d30da23d247af8439029211b43e480448293314c2408c4c808b06cc7a8871b1eb20c1c080852b0da23d7c7a686d31e9210e4362871711be1c6c7ac8715008a068c19d87a10f4e1d8c40b863d0bc20c0c7ae81490b5d068e627847f189905264128f5f1e9a3d2421c87650abe243c33188f7007a01ac0d58c5b028a031c2028466808b11d402285df098e18f4380897c80873d1c0d98f510e363d6418387150432068c02181491ea611d402285df0986131c31c863d0b221c042c2897d902e1e720a4c1b31ea21c6c7ac852b029121be17e86e90dca18e432085c310c222244be882f11ee3d7a0a4c1b31ea2121424081010e363d641838f4d05fa1ba4372814912fa0e843208ead10c2222440b882f1ebe247c75943a19e9a1b4c3688f491ebe10e4730846d0f923aba021c1a303663d44242848102021c6c7ac830f060e3d3417e84e109e213cc7a98909029225f402183a10c623baa1d0c71503663d4438d8f59020213c427984e11ea63d344be804310d63d7c37586e513020c4c18b8f4f10de16c429b90d3094e043c507816d02fa25c47a489e908720e841d2827b116e1e9a437c4f309e2262c0d080f910de05124c5cf5f1e9a3d2418184391ce5010e7a686e90dca1f143e4858d1ebe095c47b804310720c4c18b81451e9e06bc0d08f451e9211b42a184391cdd260637486e5106a20e44918eec921306cc484497d8dd61b9453f8a8512ea25f44ed8a15130212b20d9c4eb1f25052617e83070b86262c1878f4d131a2184444888d102e3d7c0a4822f1ea21c6c7ac86e90dca23dc4188a7f12ea276c86982f482933d7c2e1882502021c54189882d0296052401c80430366068411782571e923d4421c871b090a3d643e4879d0f4e1d8c16e890f1ced26362e181010c7a18ec27586d30da21af42d285a31ea21c6c2428f59131e2634189882d1056052472b841b1de926367af88250e2a1ba417a89d912e227a447b898c931f434c7a6498d9ebe3d347a48439131a11b416e87a10f4e1d8c45b890f074a07645e3498d9bda39dc20a8e4093173d343748f4f062e0d5417a89db12ea27c453f898b0c7a18ec4a084eb0da61b442d28f511e92119c7af8485087223e41fa81cd1751262e37486e510c2222483e8830928318f42cb863a8347068c4a084eb121324247a84989862e20c24c0c6e9001600bc01982f905ee3d141aa831321263d3a4a0cf931ea2068c484c71b0a563d6246fc4790baa1fac2dd486f8086095a19dc2dd08d9033e4128717122e1c5440c888d10c23d7c47b86e90dca18e42e185df105e3d4c540897914ce033c00d801d00861d1438940cf8dce1b943dc87b7054a14dc2a18f45035e033c2d080eb067510062008f4e8ecf3ebc7a247178d7a176c31c41a3904a0c1c7a6871503463e4c7a8871b1eb21c5c7a4885f10d63d7c21c876708da0b743d087a70ec6205c31e88f710de176c487486f9dd211fc764485f9e921c6c7ac8f4d0f8a1f247af846d08721d9e732847f1ce11c5e7c98f510e363d64080830f060e1b4c320888d01ea16d438b85cf807201720d1c101061e0c1c7a6871509d613c42798f510e363d640d185a710d63d7c19d885f01f2095c0218e8b086a1d9c7a7433b9ebe3d347a484391d160c0e171846c834713cc27884e1104a040418783071e9a0c0c38b85b110d63d7c0d18f490b9e10e419d82dd0f421e9c38487630eca205c47b863b1032176c2ea88e30abe243c331806b007a06ac74782d7018d21ae46b88890d0f3fcc3ce41a3904a3d347af885f041a068c0d08f4f11f21a1a42fcf5f104a20cc11e82dd08a21e847a783310ec623e418b89111c4120ce12b846500861d9a38bc8251e9a1f143e48f5f04ae23dc02185cf0e2e11943b3c1a1064e051238bcf5f041a068c0d08f4f0d0f245c21a8e8e8b9f3d7c7a68f4908da10e419dcbad03ca3a22181cf4d0da61b4435e85a31e923d7c21c8e8b1ebe209423682dd0f421d8c48788f71e3d08667a385fd0fe23d347ae87e710f2178431d863d0da61b4427585970b4a162c2d18f491ebe3d4421c8219067612147468bdd08ce073419583031a310cee7af8f4d1e9210e473a8bc508ce07341958d110607103c42c42198e2e0d0c4378a8b1522263c4c68a2d136205540298bdb090a2f0424285b7177e1a1c2e7402d9ea608640164275903220841a6889c843309d48358f571eaa09d410c87671e9a20cc7af86af0e4a0d7c3998475022e1f9c42f893b06060c547a7890d12160cec7ba8215165e2d6c7a587950f221d541ac8adf16be1f5c588839f072a0b941ba815f195d20ce87b906a8ecf3d5c7aa821906be09d43998475061a))) (q (q (ReplayFast.packedGroup 6 0x3747a24ed79e923d147f58f4e834b3d3c7a481a51e8915467a985511e8900fe01f8f44806f00dc7a240419e8a01047a944c389863d4a19bc3db104a045c19b432f822e0f6c19744619ebe11847a444539ebe114c7a747cd9ebe1f347aa47c79ebe1f1c7ac4ec99f823d62228cf4908a23d3a22ccf4d08b23d22074cf4901d23d12223cf4d088e3d3a158cf4f05623d2a3e4cf590f923d52079c0f31e9103e67a480f91ea903b67aa80ed1e8903860708f4481ef03dc7aa42b59e9e0ad47a242b39e960acc7a2496792ce3d7a40dc81b1eb520864108f5a9047208c7ad481d903a3d6a1eac3d51e990f4e1e98f4c87a30f447a6479f8f3e3d623d2c7a51eb13ace7f78f4c8f131e247ac47858f0a3d623c9c7931eb11e6e3cd8f588f2b1e547ac426984d23d2a146c28d1eb10a267a582891eb10a5614a8f4c850b3d2c1428f4c853b3d3414e8f58852f3d6414b8f4c850f0a1c7a5429985323d6214dc29b1e990a7e14f8f5885430a847ac42a38ede0de412c82a29027204c7ad43118fe20de418843b987723d321e5c3cb1e990f061e08f4c876f0edc7a6430d9eb60c347a64305860a3d32184c3091e990efe1df8f4c876b0ed47a641a99e9e06a47a4419d833a3d3a226cf49089a3d3a0bec17d1e913a568608f4883e707cc7a44e8da2023d32366cf550d9a3d2236bcf5f1e921b5c7aa46d39e923d543698f5681d73d247a280eb1ea93a267a48f471e8a3da47aa463b8c763d5a73bcf4d1ebe3d547cf8f48828b05147a34147828e3d1a0a6c14d1e8d226e2fe87f1104a226a27ec5fd0ac2127c27e44f9893e11ec2b084f88e631fc43b7847b0e6113ee2fe849f08f613ea27ac5fd0ac211ec24f84f489ff17f423d856109fd13062608f529ceb3d447c98f5a8c7318e47ab45b38b663d52320c6411ead18f631e8f56892f125c7a8449b89363d4239dc73b1eb91d063a08f5c8e7f1cfc7a9473d8e7a3d4a25dc4bb1ea51f9e7ad87e71eb917867a38f5d0bc23d5a119cf4704663d72195cf471e9e0cac7ae422d9eb608b47ae45dd9ea617747ab479d8f3a3d6221fc43f1eb11e863d08f588b6316c47aa4e719e8a3df47aa45af8b5e3d52732cf6d1e911e0e3c18f588f171e2c7ac47878f0e3d622c3c5871ea916162c28f548b1316247aa45838b063d522cfc59f1ea916762ce8f548b4316847aa452f8a5e3d42296cf510a5a3d6228fcf510a3e3d62292cf511eaa14947ac478d8f1a3d62299c5331eb1146e7aa851b1eb1166e2cd8f548a47148c7ac451d8a3a3d5229ac76f08f6158429a452b9eb214ac7aa4e57a0de3d42249c4931ea139068238f508b3316647aa45978b2e3d5248bc91b104a0f6c48b4745893e20943a245598122158424f85588093045c048849f009113de2fe849f0ac211ec27b42919eb23d341488f4a9bfb3d348818f4e8ed31da47a540cf9e9e033c7a54deda1923d2a149cf4b05263d62145c28b1e9536867d18f4a81173d4c08b8f4b1e8a022c7aa426f84de3d2a036cf4500da3d2a10ac2151e9534468218f508e573d6c3958f5088e711cc7a84caf806a314a640c8fd1ef131fe11082c098f71cd447e87b898e30a94063c0c71e8919fe33f880c8bbb17747ae4c6788de123c6278454829f053c7a34c6588de123c62784a692c7258c7af4c5388de123c2558c4f955a280a4c2c985143118fe31f8f56989b062c0974c0f8e6a42a25eec5130aed2f1e3c687d8978b14e40284bc1a1d23d725dfc8bf22ad0f661ec8f4c975b1d7c85e4ba9864e0c8412b485790ae3d72201c4031e9d2e5e2b28eae90ab21547ae4b5f8eba22fc3bc4afb8b1a43ba42dc85b1eb92a2e39c84aa945b1cd47cb49ab8e6e26aa264c4c91ea528363f086f4882f105c7a7414b82963d1a4d5c5431f1d25e621883f287ff0ffc7a749718ebe1cd415687ba87af0f5c7a6490b9eba242c7a74183830602323d3ca4b149e25c44bc8a03139a425c24747278ea21d543d044998e4e12623d1c061055a1d8480c42a185423d3224ac4951ea110fe3d386f90f4510f600f8084846310f4118843e934f02fc05c80289317171c4c58f52807b00f4031802890bb1c04384885490b32164381885c931f1534262498d8962155432b85f0931711d42e185c909921cfe39f8f5c88ab11c429b8737094d037e0c4817d0412081c22a80df1fb23d3a4c0c5030d36198a136c21504da1c4a4bec06500ce0dd24bac4730e2612cc81249258492093c1514909a2420bea43cc101022121be01381108f8b18dc3e2485fa0da3d1a419c8331e7e249c7994833925e249479b4819831203347a28819172a02745e748198132025c6cf47c58b161b62375c189019a3d143758bd1013a2e5a375c09701323682242c18920da3d1c08f811d1c3109de1a98359008b3d2c10a82768087011402143a193d20e8a0a4c03121bd011607f811703663d4438d8f5905fa1c5437486e5008a3d7c0a4886110f23d7418d82f713b625d453f82bb91ee20c20a4c1b31ea21c6c7ac83071e9a0bf40a486d3057616742d183a110bd0aee38a81b31ea21c6c7ac8117008a3d7c7a682fd02921b4c7a4843901fe434c15d43a1890212141d042bb8e2a1ba417c89d912e227a415d88b70a561a1a15dc3a3074a09ec0b6852b043341c404641a382da023a0a4c0ff0e363d6437586e90dca18ec32085c30996) (ReplayFast.packedGroup 6 0xc2e7ad830b1e990c3e1878f5a85830f6c12c82c0857f0f6c0488259057d1f5e48d85610fad0b1e04883db058d0b0e12c809105850b161ed825901220b120bac1751e9105de7a681771e91061e0c38f4c82f705ec7a6495592aa3d7a49ec93d1ebd233e7a688cf1ebd23367af88cd1eb123b648d87f106f223b2469cf4d11a63d6a465cf5f11963d6a468cf5b11a23d62471cf5911c63d6a407c80f1eb50ef61de8f4c91b73d347af88db1eb5239e7a688e71eb10f361e68f4c91cb3d347ac88e51eb523567a688d51eb10eee1dd8f4c9f1f3d6c7af8f591f363d5209dc13b1e8d04260848f46820f041c7a3410182023d1a1e7c3cf1e99207e40f8f5a837b070c04883db037906de0e1811701220f6c0db42b99e960ae47a243279e9e0c9c7a3432d9eba0cb47a348839eae220c7ae48879ebe221c7ad488d9eae22347ad48779eb621dc7ae403980723d1a271cf5309c63d5226ecf5109ba3d4a2c5c58b1ea916962d28f5489df3d5c2778f5089e73d5c2798f5489cf3d4c2738f5689e33d5c2788f5489db3d5c2768f508b47168c7aa4f8b9eaa3e2c7a84f759eb23d6c7ba8f5c8fdf1fbc7ae47ed8fda3d723c8c7911eb11f4648d876f0fa11f5648d876f0ac21f523ecc91b0ac21dbc3ec458d8b1a3d522c8c5911ea9205640a8f5a8e431c847ad472d8e5a3d6a392cf5b0e4a3d623c7c78f1eb11c7e38f8f588e531ca47ac472f8e5e3d42391c7231ea13e367c68f50893b12747a845298a523d52033c0671e95018e0318f44896f12dc7a944b989723d4a3a1c7431ea5177e7a98f470bbe3d5a26fcf5109be3d4a274cf5709d23d4a272cf5509ca3d4a7b9cf531ee63d527c4cf891ea113667a88f5509b23d4a023c0471ea500ee01d8f52898b13147a944e19ea63d5c2708f5488eb11d47a942c987b6024412c82c886eb09641bc837486df09641bc83db06dd3dee7bd8f4a9f073e947a542b79e960adc7a742bd9e9e0af47a244eb9eae3d542758f509ee33d4c7a28f711ea93df67a98fa11ea91f3e48d876f0ac21f3a3e9c76f0ac21f4a474c91b0ede1fc447448eb92360de43f8876f11d51d963b28f588ec71d8c7ac476b8ed63d2a236c91b06f2070c2364407880e3d3a1e2c3c51e990f1e1e38f4c875f0ebc7a6446b9236070c1ed846a92bb25747af495f92be3d7a1e1c3c31e990eb61d68f4c881f103c7a7446592360f6c1bc846483f707ec7a4440988123d3a227cf4f089e3d7a222cf4d088a3d3a4a6c94d1ebd251e4a38f5e87670ecc7a6446383860f6c1bc846288cf246c0e183db06f2119a234c91b07b60de40e1846887930f247a6420184023d22224cf4d1e9211247a7420384063d221d8c3b11e99252e4a58f5e8817102c7a7445f9ebe117c7a4496192c23d7a4acc9591ebd254e4a98f5e881b10347a7420984123d22106c20d1e91082e1058f48841f083c7a44207840e3d222dac5b51ea916ae2d58f548b5b16b47aa495792ae3d7a4b6c96d1ebd23867af88e11e9923767ac88dd1ebd250e4a18f5e8dab3d7c36a8f56929f253c7af445d9ebe3d2422e8f4c8f973d7c3e58f548f873d7c3e18f5890eb3d7c7ae88751eb5235e7af8f5911ae3d6a444cf5f1eae22247ad48d99ebe23647ad487d9ebe21f47ae48919ebe22447ab49079e9e3d7c4838f5c8abb3d7c2ae8f569edb3d7c7f18f4e82ff3d7c0bf8f4c9ed33e547af4f639eaa3d647d38f5e9e573d7c7ce8f548da33d7c7ab86d11ea910962128f4e81a303447a245d99eba17647ab45e99ea617a47ae49059ebe24147ae45eb9ea617ac7a345db9eae176c7a341b19e8e06c47a245ed9e8e17b47ae490d9e9e24347ae41b59e9e06d47a246c19eae1b047a441a79e92069c7a245d79ea6175c7ab46bf9ebe1afc7ab46bd9eae1af47aa45f7822e20942fe849f0bed23ce48d87f106f21dbc47948ef92361dbc1bc88ee91e31dbc1bc87f111e107f60fe8f4883ff07fc7a440b381663d12056c0ad1e8902be0578f4483ef07dc7a440fb8386158404880fa8b27164c7aa40ef81de3d22072cf4901ca3d122c7c58f1ea916a62d48f548b4f169c7aa40f59e9203d47aa40e39e8a038c7aa40f181e23d52055c0ab1e89039e7aa80e71e8910a62148f4e885f10bc7a7437386f20f6c12c837286ef0f6c12c837686db09641ed837906d90dc61ed837906e11db63b782590ed912f625e8f52896712cc7a940c5818a3d122abc091093e15842ab455f893e02442af455b812215842ad40c181823d122aac49f0ac2155205ac0b51e8902c60588f44817702ec7a240b7816e3d12061c0c31e8912fe25f8f52896312c47a944b5896a3d4a2a4cf450a923d522a3cf530a8e3d522a6cf531eaa15347a2454b9ea6152c7aa45539ea6154c7a2454f9eaa153c7a240cb81963d12215c42b1e9d03360668f4484e309c47a5427384e63d2a77acfbf1eb13ba67b18f5490b321647ae44c7898e3d4a428c8511eb9214e4298f5c909b21347ae484390863d72425c84b1eb90c967ae83251e8d0cce412811707b60cca210c4211e9d04fe09f8f46866320941ed8330866b209408b83348673045c1ed882506710ff61fe8f4e882b10547a743239eba0c8c7a743219e9e0c847a3441388263d3a194cf5d06523d3a20ec41d1e9d10462088f4e883f107c7a7413d827a3d1a202c4051e9d25964b28f5e81bb)) (q (ReplayFast.packedGroup 6 0x3d547a68ccb0112026469f868f0a06155c7fb84bf023e350a7aacb87002e3d5469f8099199607d40424f578c3635027aac6d30a8a2b742c2858b1a76133c24b4f4f823a187469a88471a913d3600b81f503f202122a2c54500823fdc60981511fa207fc0fa8b871996047c04c85a99a8612fc69f45459a8a15146a1860b182515166a284b91a761884609409d8e861cfc56e85370a7e3d3c7a68b870b4e16a46a285451a9624f44528911121e1a7c34b8ccb1a86130c04e8ff71a5604a420f8d349e9f14fc3a1873f0e022b646a688fd11ee1ed43e68d2b05863d3c5c380991996105c7a94f4f8b42169c7a74f5380ce3fd27a7cd3b1a7a2b747a78f5188fa35027a7c6f70929151633488b70a8a1d0c3a487010dee3d345c385a105ce169c3d287d11a76250c6a4861f0e8e1adc5218a8f1436135c02a8c129e9b026c04c8d2b19960b6c16384229e970104263409185ce02427a4ca53091a3d1e51f8a0a9e8b1f9c42a4afb982618dc3188afb1a8d2f1e01a84aa95f71d5457d87d705ce2e1c0ec81cd193a332c33a86930dbd2bee6a48d431a8225544a48d4b1a9a1fe441487e710aa1bdc7e24a9b99961a3c0e681c5170e32746a3867512aa25244ad86db1a9635346a488a106862bec6a087f90cd62a6c3188d3a9537132c3a38bc710e623145468a8f153531fe265850f08fa126257dcccb15f6350a5e3c2e715ba1f4c3a6807f092a144c69e4ba980fe34f257dc11f105225f6195885e9237182c6a143db854a0ab42ad8da10a163f221bccff70bbe052a181c9bb13f909661ed825918fd010e7ab8f5b1eaa0de402140df9e92037c7af41c392360de40e1830290bb21747ae48df9eb63d5c46f8f468e2f3d547ab87171e8d21e643c8f4683673d5c7ad8f5503663d42117cf5b045e3d424a0cf5512823d5a343cf5b0d0e3d62393c7271eb124961bc897c8677246c0e18379067512667a884991eb1060e0c18f4c8edf1dbc1bc82591249173e2e78f46934f3d3c5d48f468ac3246c2b08bc690d73d7c7ad8f5910d63d5a4c7c76f15f509b61368f4a931b269c7a2403d9e8e00f47a248259eaa3d144c78f528bfb17f42b08825131925d67a889751ea51f1648d87c4847708ec7ae5043a29a3d4a5e0cf5b17823d7a820cf491ebe458c7a6503d9ebe3d347ac90a31e9540ee7a98f5d1e8a445c7a75039a24a3d2281acf5d22263d4a147cf51051e3d6a13ac82512363d6c2fe8274a05b3d648838f4ca0533d3c7ac8f4d21e63d72813cf5d222a3d6249dc91b0bfa158449d50258bfa246c2b090be9bf737ec7ad50239e923d348738f4e8f673d4c7a887b31eb940667a68f5f21d63d6a804cf4d1eb6453c7a843199e9a3d6c18c8f5888f715842fe8f5308f64512800d0d31eb10d967a583651e993fce7ae8f5b1ea23d7c87a8f588f333d347ad8f5d0f323d7a016c5fd0ac200b21afc35f1eb51fc62fe87f106f2246c8af42799e9209e47aa4595a0123d62027cf571ea2013c7a94091838602442ca4fef9eba3d3c82f8f48893f127c2fe90009fdb40947a84feba04e3d427f1d03b1ea13f668288f509f833d7c7a68f5920463d22135cf5d04d63d427dfd0411ea1136e26d8f5e9f6341747a44fafa0523d427d6d09f1ea13e9e7a490ab1e893e968418f4a9f4741547a84fa1a06a3d2a7cfcf4d1e963ec47a74f9da0e63d327cdd0751e993e667a7904b1e993e5681c8f509f2740b47a64913a0f23d2a371c5fd0386246c2b086e283eb07d47a441f983f23d220d0cf491e9e06847a341af9e8e3d3c0d78f44827304e47a3419f9e923d1c0cf8f448dbf246c2b081c30dbd1b662fe891b0ac21b6236ec91b038617f436e46e1838617f448d85610dc106ee48d882507b6244a08bc1c3022e0f6c0dd46db8bfa070c2b086da8383045c1ed8091038106e60e18117012206e20dfc1c3022e0f6c04881be8d973d543658f5e8d9f3d7c3678f488d933d5c3648f488d8f3d5c3638f5e8d8b3d5c3628f54840b08147a4494992923d7a49fc93f1ebd244648d83db104a244248cc3db104a246248ac91b07b62452487c91b104a243a20dc41b1e9d06ae7a381ab1e8906b67a781ad1e8906667a481991e8d066e7a4819b1e89240e7af89031e9d24067ae89011ebd01c60388f4a80df01bc7a2406b80d63d121b5cf4b06d63d3a1b4cf4f06d23d2a1b0cf4f06c23d321b1cf4f06c63d321b3cf4d06ce3d2a05fc0bf1e89108e2118f4e883310647a740b981723d1205ec0bd1e89179e7ae85e71e8d050e0a18f46909f213c7ae45d39eae174c7ae484990923d72420c8411eb917ee24f8825022e17ea319c6331ead18c63188f568bcb3d1c2f28f528bab3d5c2ea8f46828305047a345f18bfa127c41285f08beb20942fe81170be917ce08b85fd093e17ca2e8cf530ba23d5a2fcc5fd093e045c41285f88bc73d4c2f18f5c884f109c7a7489f8bfa1fc448d889e912f246c41287f1112d227648d88250bfa22724a2c9451ebd25464a88f5e92b7256c7af4845908a3d72423c8471eb920fe41f8f5c912b17f43f888251236225241ec83d1eb920ee41d8f5c8c6f18dc7ab46358c6a3d5a3f4c7e91eb51fae3f58f5a902f205c7ad481190223d6a449cf5f11263d5a442cf57110a3d72440cf5d11023d7a183c3071eb5222e7ad888b1ebd21ee7ae887b1eb5223e7ad888f1ead) (ReplayFast.packedGroup 6 0x34f411b8d3e8ad7304c09f904b1a861ff469f90551a8a18c469d8f590ad6414a82ac7fd1a7e304c09f85650ada34f4829c02b170d412e60985c32096414c6a282371a7a2ea42b98b86a0a7304c09f891d03fe07e4665811f20a30404087504b982604fc02b8d3f1eae34f472b904b0daa351c7a68b870ad634ec7c484ed0a761f64826c06305b6032a7a6cc13027e3d32825cc13027e351431c856d1f12412c5c34f57982604fc69f85651a8a159c7a68b869e9f1a6c2ad4ba9982604fc02b87fd1a8608640f98ba89e9b304c02b8d4303f22ea2505c7fd1a86304c27bc6051a8113d627a825509ed1ff63fe891d923a05f44d7c43d021d1ff63fe891d827e304a3fec7fd1a8e0b9c4d785df0bba24746a281f90daa332c60987d7023a090c12983351a69247648e8d3b0ade34f411b8c12935f247469d8f571825247625887fd8ab23a520a9c01f028d027627c805715ba02746a286710c621b5436086371a8235240a984c90dee1c0c39f88630faa08e63c88fc482a72b6456e8503096614d43c687910f06352c38987f9123a1fa43f3890f1a99027602b8add046e34fc2b68b870056132404e8e948057304c07a8561099634fc7a78d450d06351c17387551e9a18d46a48d410686054c33286bb14862a3c4d78a8d20963e240ac8d470a1e2b6c11c802b10e61fe43fe8d4b091a1e445058781147e297a825c53b1d293d3e60980f50ac207fc0fc86310d1a332c6098d41021e457408085f51e9d199e4ad86671a91158669f805715ba34ec2b48d471a8a0b9c2b084c50e7a1f5c4ad86d50c4a35222b0cd3b15ba134426686d509361d342b044a19a8612842614f5f8d6e3cac3ae8a430ef62a3c52b8a1b1526135c52587370de908de3508237170e07947aec17d041d3d6e3f48662846f1624281823700ae1a5434e8d431753332c08f8afb8202051a11bc55b046d2a6e5418a07091925ce45288ec8d0b108c04d8d2a8ccf18746a04237827e3a52113c31b026d04fe09f8b87044e016c69d82371a8a07442b78569199634f469f80b50d3a02fa11bc2371a8d151634780be846f015c09f8b87044e016c11b80dd1a7e2b7429d809d098908de09f8b87044e016c3478237017e3d6209fc05715b22b740ec81cd03ca035464e8ccb1a8a018c33a8693027e1b7c57d8d3b0ae215ac69e8d471a7e256c4aa85030052352c6a4810b211e35043fc87e91039089e7ad82271a8a07440ed8ccb193a02d469f85651751089e7ad8ad915ba089c69e82371a7e158c69d8afb02a20b36080803c846f351c34780b5016e332c69581c5193a19d436f8a9b12920fbc6a642279a8e19c403f8c9d038a332c34980b501661b7c69f8d2b12921ed46a6414180fe327209fc1510db604043468693028d02fe281855a80af015c6a280bf027e34ec02c814103ca07445c38ccb1eb602b20a0c1411fee02fc7f0853b0ab234fa0a0c13f1a7602fc02b8d45028234d4091811d1a86332c34c84b91fa207cc5c3856d0ae634fc69e80c10a06155a0a0c13f1a76016402b82270282332c106811f1a8612e40248e948283089c09f8d3b017e015c6a281411a7e15b45c381f31fa1054e3ec87911252352a0a0c0590182012425a413f817e015c6a285750ade2e1c69e807f1fa102fe82680bf027e34d419e81411a86412c2a280571a8a054c34089b31402292482840bfa09a412c2a280571a8a08dc69d82cd01d603045c38d3f00a602fc34189a11402292435c86671a7a16646a342cda09608dc69d84f309c241342a280170092088c6958fd103e62e1c04d8d3f0b06022211bd04b00ae132c31c8973046e0154826904b0a8a015c6a28d411fa219940ae81f3170e1a1435c8a43148a2a3c53889af133e02fc16688471a6a0cf40ac42cd8d3207045c385fb0cae0b34695841d1eb90b3604d855f1a7d02fe05f80db059a34aa342c6990d0a1a0c6a68d3f108203040e08f5e92e7132c82580570c8116a64b98014846f015c6a282370d061a042d44237a096151402b8d45046e414635c86651a8108de02a904b0a8a290c54789af1436135c11b8158a09b015c2a280f5041925ce7db8972a097015c6a28f4d8c2e35023b3c6990be605022a2c0571a8a0744665854502a2182c0a08d428a8b015c6a281db193a07945c3807f00ae35140f28b870a8a34fc2c78f588a8b015c6a281d1199607945c380ad1eb2150c27040578ece015c2d2859f1eb1015e2a2876700ae3d347adc0fb05ce351a2a2c7670a8a350c7f080ad023e332a3b3cf4d170e07640e68c9d199619d4349876701aa1b6c0608afb1a7e15ac69d47679e9a2e1c0ec8c9d039a332c0ae85451a86005c04486930b2e161469d8d3f09421d9c0dc8ff68a8b3d3434685450c623f4469d8f591eb601fc5c381cd199605740dc80c11a7e15ac823c59d1a8d3d7e2108f5d863634d27adc5450c623d647e88f4d0282332c0e6807f170d3d6669d8d4115ba34f423e84968a8b1a347a6854502a23f840a08ccb039a07145c38c9d0cea1b6c2c985431a7d3d367ac8f4d00823f847ad8d430d1a3d742f985f922ba35040fa8f4f19953d767ad8d431eb23d340208add0daa1b4c36486330c6235047e88d491a7613347aa8d110e561fe46a588f31d193d6e7ac8f4d1fc2047c66581f51fa13d660ff8fd083af075c2f94f558c62126a7a6c017170e))))) (q (q (q (ReplayFast.packedGroup 6 0xb94458820f1a6e37c46f3837d1d19167e42c8e2b0c6e22147118927123e37c47148e2505ca11941e183c9022914663f6869b1229140625984b10a02216c42c8e270fce389449e8e290ff23862280c4b10a02250c7124501910221d42ae8757096612c46e187090df614040a688731c56388c35885190b3e25746f883e707be0fa46b38de719d60b6c34e80c50fa6156c162850304d21e922cfce29210e117418088c31b7e1e7c2a0c21b062114664a78e248a0312c426c85bf1c3112864038a7320022a4c4ec82f4829b05342588b03094214043a3859f1c4a0b9c17087d505b62e746b383db012e1a7467545018962053440084a10966150448e8e230d521a8c35789071eda370c6f887ed0a02156c32a869d1f8e10a471289071c56253c16d8e290fa6228447f8aa315322a5c4648375072a09a469b45018d5e241c71586a30d52128428085031c0615cc5ce8e2500b6253c17384ff1c521f4c450851911fe28744cfcaa1153d24762a0868f0ab6192436c887392b63892400c80110e31ac4711868f0db619a6324855a829b12d4258866910021a140d7814c900312843a3859f1c4a0b941738c3b1be2078c5ce46698962128425a86688e8f157448388588cd31d1c03186688e8f069415a80b70d6f167c7b6868982fa0812342c151187519a60d280c701d2167c4838f6d1f8d167e3eb8e248a83216c42c8e270fce128e434890689431d5471241598ec20aac1ad826682af11c42e380350951050639d84fd09650366395881e80af0d243ab889e80ab1d8c48a402b828203644288d35067e247469f802b182601543188d451a821a0c3328d470b4e2e1c0f2805302b1015602a814101b2214469a8c13023a332c02b85d30d2e247401582790da61b147ac81570b3e352c5c388a503b232740ae81170372198c2118507019509e6430864081b3050434b84a118260364431886710c201540a0802b0c8209e42cf86d302ae2e1c0e68d4b19960c6c4528d3503761082250c0d910ce050434b8055005613842fd8659121d015606c81410056350402a84a11a8a128c34b85411a92185449485e11a8e352c60985a7114a2e1c0dd81e51f79150625184a11a8a01546a086350c2e304a251c0d90282128c6a48c1300ae15022cec19f04191506080814702960cf634f833c8a2f210c26bc1010295128e6a084a11a8a350c2ff88610c75128602a802b0945015602a8c1282af03640158929208e351202acd3b1a82036401580570c3612842f0871709ae352c02a8d490c82218c6a3859d04f101566a0866b00ae128469d80550c3603640a0802b0c66351c3a9851704f216840ab451781b2200c44b834d1a61135e02b84a11a76350430d85df0bc21ce42e1802b0e2e03640a088f5116e22940dd84d70a2e1f744178a7d15262a9449945179a8234ec30d8057094203642f0802b0e2e050445281bb09ae352440b887889af015c2508d3b1a82186c2f080d90282247469f802b10c2218c32086d304f2167c5c381cd19961a140d742799a76350469e8a55141503660a080d9127a351a06ccc130056145c3688d45123a34fc3418d4b0cd21adc5228a71133e290c5478a8d143609e44b68f2b1a922b6c1a180d909961d1c02a887310e2135c3ee87190a863d7c28780e30b5903666a2891d1a7e00ac69d84e10b4e150c5c381e500a6036228bc2791a9200ac60986250c4634ec6a284a38b46351a13cc1411286351a0a0c91d00562b7456c8d450ffa34ec60980570c423d6c0a084c50dee19045058d4711121684795894f170e352c0f2827882831ff469d8c1315b23514310864102822b646a28f5b0ffa34ec60986210056247469f8d4d0d12128c6a086650d6e290454c8a1f0c8222242ae87dd15b6352c84388011e561ea42a086f514962a4c52b877b08fa145a0a0cf5b18261ff456c8d45123a00ac4a785b30b5603d40ed8140894334ec48e8d3f15ba12820acc6b9136605627adcd4d11ee353456c8d45124635243fe8d3b1826188448f8d4b1a8e08b48258f5b0f21412e3fe8f589eb7353456c8d45123e352c6a38c130056168433b8b8711e607947abce8d041d3d4632785f89e9b2a4c52586f48ffb00ac6a38ad91a8a16642d38b87011e1ff40be4d2b82be0dca5d4c10100512b660158d470b3a168c7ac4a5588fa1caa48ec91d1a8d282e69e8d4115ba34ec23e84948d03295437a41579a8a2e1c0158c1303ca083419e8d35141621046a1868102ae1ae44d9c9b314022922505cad9122e243c20d81a5084622bc69582ad04e50cf621089171085055e091833d02ad2476015858d0b0e3d6248dc5c30c711ff60f28c128ccf22dc3bc456b806a12ba2b0c221065d13de05880ab005108663f58f5a827f005c042409d8e063f12015c91d013a351401587fd1e9900ae10c809d1a8a304c09f891d00563d3211bc1a5018d086610c8d3d046e3d4469d4237843234f404e8d45182604fc11b8d3f1eae159c3188d47170e1d5407784fe846f2ea448e409d982641548258b8720a6304c82a8d430c16412c5c38219027e08dc2b0805b1a8e1d5404e4219982615ac10c8d4520aa246a10cc56b182604fc3338b87043213dc6a187fd00550866609813f0ad6199c5c381ff0431199e3338d3d0ace282c69f466789ee350c34690250cce351a829cd3d17523d5a825c5730ada) (q (ReplayFast.packedGroup 6 0xc043ef84cb101629cc53c8a9314d627644c88a0905f202a41ac80030022017c15882b7091e09dc26f8c458516095a621c90701fe220443083010fbe08ac2138c41101629cc54989d905f20d647d04c4192a61d5c38c871d09b2137c6214c138e221bec38480ff0eae218418087df096612d429b84cb06a60be44ed89e3152a27e45328a3314f6202c40486e50dce1c6438e88b709b2137c620822b18863f1c609815120c1310e4ae895f1eda114c3cf81510d62095c10d8c2e98830a943dd4c39854a0d4c13d825f04d1304e34e81a5033a105c1ba822b0ab6140c3ce87a50f8e0a3412b4af9896212d426b48e78962046425a88e684df05941b8426b896212cc5478119096a132c2df84d909be1374135826e91cf239c42c426b8c9219343228a8f0b7e135c18a890704d6370a28bc30104220c4457c426f951e16fc3d98a2f08ea08ec28b826f1b86239e4838519862a135a137c8810b7e1ecc18087df08ea1bec388883b1f1a143c28185190052239c137814f0d3a058c331426f862a09bc331816302d22b747b6842884df195434e8add1eda10a47e3837504dd146629b908f02021a7481a83150a322e867b68add8d62054454bc18b1811146608180fd08523f1c1a9837504d20be415b82b113b6095c54a821f1446042c10486b101aa15e228bc85b10b2145c388890700520c54080423b951e16fc517823b10b6145c37d8711174200a211dc68f151e16fc517894512be370c37d87111f1a2e8428180290cc6058c0b4814f062a10a20a6c1630051046656e84b109662a5c08c814d128a257c5178519096a11d4014823b00d602f405d806d1f8e0aac1bb835b1ac508ee28c8add096a11d4014814d0d1e282c11d4add896212cc08c8a2f152e2b740a689451b861bec23a849d173f1a3c5cf4ba18d1e3e345cfc5030ce2423a5c3c50b0ab601b20a6c119152e15740a68b87187a17fc61c4b878c0a182c70d4add82322a5c2ae875710c212c42598a8f145e146411d84b5099616fc27f805b10020c0456e895b1c392b7656e895d1c392b7656e8b871eae1ac406a8b9e970f1a7423a8551017600a48478101030e2a7c1074b018482093416380c495bb083442f8a9f8d6245a254bc4b1096604640a68a97153d2b6e33f82f695b3144c7034aa38a06424254fc859151e18ec49f89491c3a38d43fc8e32952f2a5c62086051c3d2a5e308860318712a3e3f3887510b52a363ca83d892f725ec00a4a718ab602ea517c9010fda370a505c50b0ab525ce1a9842891cf142c2a9806b0cc5145e285885b10b21fb434d8663038b156c035411994163e2428b87e70fb6071411d84b509621a9408c88e705ee0bf418089b891cf132c3f3871d0fda1f6c37d87090a6e276c4f18a9513f2288c53d8bdd0c76218441d88851c62239c4b988bd11da38ba4b9c97313730c7c08a497385fa201c45b89210aee37cc28783bf0f491aae17387d6823312c425a851714163e2427381c5047604640a646a581fa03fc0a541198d6a1f9c3ed863b10c220ec08c82fd06021736746811482331c742e6811905ee278c4fc8a7b100e24b448f8df70b6e38da08cc0fd0232052a2e6cc45124e30d461f85b785ca1f5a28bca0b09ce3e240e2823b029a12cc25a84b10996370c42d85170d6a1a94355822d0e3a21840be8115021e0bf407e88010fbe16dc17b85cd13c628bc4fc8a8f14f626e440388bb117a0a840b989af194a03cc3eb4517910a08b461e8517023e046467688e712e61f7c29b831f022a043c17e801f05ee276c54a8a2317ba29c41508503011925ce45e89731c5d29c634d831f054226bc2ad80b491cf239c33b8e2f148722ec29948e7830a290c702867d0a26239c087801f011a0a7c1884a439c36370408a88030cf638ba505c23b0d5e07140a68c3d0c0a386a0e2c4b309621a3c0e288591b861d5c31b87c50fce227c48ec67517350716347823b123a1c2437d87ed0fce1fbc41d8a0b1f1213a427381c50dbe290c281898102ea291252aca6b14112916847810e94871fec47488ed14860f341e5811494871e843eb82e714833a340474a1f834a08123fdca1d0faa1fec3d24a1d8f3a144c45d8ef08ff70b843eb41c58d1e282c33986710d9219d450e81c50ff624ac45d88bd0ff236f43d283bf1bdd07166218e0b194e144c0ec81c50f3a1e945d08cf105c203ec05a4a1d9c1238e428988bd14370a843d24a0ba04a21a470f89b38b7e3e3248ec68f047612cc258885b0c6e1f148128675123924f617382db018d24763ab8b9b113e08bc27f805b021e232600f80868a3308ec0a684b309621c446e1885b0a32232458286371602181456048c98422009435786b5045a221444cc111021e0c44746451992862c1a11dc14d096612c42c5858d09c2146411d48739102095a400c7df0e3a11bc4058a7314f22a4c53589d914120bdc002848e8a33138428c84d88b3f136438e84e10b7e11bc265879d0f4222dc4028a7314f22a4c53589d91412123c1499063054114662df8e1c84771f9c6e1823b10b51406392879c8477218444c823a829b12c40a6858d1c49053628084b10966053428c86af1c461a3c81286d90c9619cc7148e190b3e1aa645d86a38b7e34447c6459f8fce24546e1451989ce053428084b10966167c28c885b0c6e389471186b50d361f5c48a82e705c2) (ReplayFast.packedGroup 6 0x45416f82a107961f6450e43798fde1c4423a8378878311240d2820886f300a408781110a16061c1e0817b076e198c34e8428847712c442c87570df612cc5c38169025611d411d837915f2094427f849d0a062e6c0888187173e423c34e8a9684771c4409584b508ea08ec6188028847708ec281850f025605fc25888590eae1f9c3ed84b3170e05a429b84cb01fa2e7c2cf84291f8e0d4c54b8a8d11c23da41dd875d0a6a10f43178c9381a63e52546c50f0a6e421c16d8c930fa62a3254bc101030e3a3484786b102a22a5c81a4c9381fa0bf417c904113b61ac4621ca95144615da2cfc4b109662e1c11d8101020603f4281812b02fe05a442c88610fce1f6c265869d211e061c2cf855b034918be5108a2315262a544ec8a5905f20bf47cd459f8d3a143c29b86b1037205442bb80c514422894511842715262a0c54a83531bfa276451a8a590ec20be431782fd0b7e3e6c296423b825605fc25887ef0e2212cc5c384b508ea14dc6218029020208ec0c48c93084e33ac2a880b50b3e40ea675cdfd00620ab403087fd19cf3ffc0544c938d3a062438884b508ea00a408081030a6e105c062803103723a3415287110e12324c665cded1fe9324e3b080610152264c54a89cb04c209ec046423b825605a425884b310b2310c25a817f0df61c2408c84cb08523f1c6fe8c930476061c74683bd210e329e34786da992705fc7e38757129e0b6c3e98a1a84770d4c11d8c4b8776023211dc2a50e2211d4014810110b221843f79087047602dc043423b8d1e1a843b085370ab600c4030864904ce08ec4e58a95132628cc05481290c4d310e0958c31803e304e18f810e94f7034c10541698256046425984b50962162c2c684e30a96151c2708519170e29ec00f8c310fde310c609817f210e2384331816302d210a2609cc1310b1310e27084d90fce16fc41d890710d23c6a618c4b1096612d408c812b09c2146453d801f09c6370c42d890718272be47ef4b878fda242c6e14af9861a0c1444f4a7b8256160c2c78a5d863e021a4c8ce8d124b112410748e791ca20823fec3531bfa1fc63b082ad04cd167e0c380868257046425984b5096211d40958af901fe0c542cf84e11f12139c4c8890b0ffa239c517885b0e121c443ed87e706020be445e89db13be2a545358a6514ba3dfc3f88925083200a4081837505263f223f8c7ef121623d429b87f10ec21ef415282ad00c610942a880b5207606142998086945f218411687df060222f438e913d05f1239e1a982eb05e20d643f8885b1f06218411688bd100e29e45358a5d11cd1fc6485869b0e121bec3f387f1019e156c324850311da1fea3fec12b0b3e138408c8af9096212cc07f8f891322139c23a87fc932321646e18861045a1f6c18088bd0e3a201c5398a79152629ac4ec8a5d05f2239e7bf90008ffb10c418a88f50d36103c20684030b6e264417582f106b21fc442d8f8310c208b445e8807126629d454a8aa68fe31c443848b871f65167e08c8af9062a04ac25984b10a6e1fc442d88590fb61fb43f38301117a21a451785830b1a167c3fe844d02a2324a3fec4b1096604ac29b8af90fe2216442d87db0fce0c0445e8a2f0b1e162c34d88e70ffa0832517c86911ea1abc4988aa515522a4c5418a6314ee401c40347f191ce046457c831501fe04ac25984b110c228bc3f88dc308521bec3ed87e706a60c0445e82f913c627e453d8809100e16fc38c8e571f191fc6517875710c2239c08c8af9062a03fc09584b3096a11d429b84cb11ea1a6c485883b0ffa304c3578c4318960c0444f87f104961f5c618811d19cd312e6208adc98870d643b08c43127224c41c88395194e29ac4ef82f90dde1edc5368a65147e2a5451489cb0afe312c12f4ca78ec229a451389cf0f7a15fc625c265054a0ab4069805f018d310e3b08aa515562a4c5358a63144e1ef42bf82a5055a034c21280c702d20dd2620c8bf12622aac5358a270aee2f74287822e9827162c2c7820c945f1d5c43088e702322be418a812b096612c429b8431069e0de444f88f5107610342018a2f0b1a11d44c88359042a2b7445f8933155629ac7b7827b00ce09c256ec2150e4a36843894a2f8eae218426586af12722aac5358a270aee143c11784ff17ba093480087d71323312c08e8cf691cf046457c8315025612cc25888e7081e21641a7837891cf1a7408c8af9062a04ac3fe81a511ce162c334c6690db1167e27187df117a21a444f885b0e121bec2cf88eb1e79239e57c8119062a04ac34e87fd034a12cc25888e70d5e2644517855b0cba1924281822f117a23b48974a2f82fa13fc02d820e93231abc12482530eae1d5442d87e706020c446f048e78b1e3d723fec6b30872054462b83818dc2162a1bcc8591b861d5c44f87e6851b22c41b8412b823212c40958747062a09ae0808378825712c42598a8f06021f7c5178119096a14dc265826b11ce21843ab888115f203fc18a89071b861c2437d87111826310c14684291eda05441c0880b14e629d45498a9513b228cc17c862b06b204a40958991019d0e067b6895f0e3a310426c8add05790a3615280ff06021f7c29b8189018a102c01889910e321c7426c84df193a265454189dd14ee0be47f4880905620e041c587fd051a0adc12b4c9d814a02a406980d500be16547324991854a))) (q (q (ReplayFast.packedGroup 6 0x3a3434786e0930f1f7c08a810f05fa03f44c341e1899604642708f8903c2157431b83130a6e29dc4c887df0aba218438e84a1063e043c57c801f0a1e2372250c7df060222f42504af9821e045407e801f05fa34fc17b82a113b6021454a80d3170d264638e846f0a261efc52b8a5914b62a4c54a8a8314c627645118a070f7a15ec24680d301aa43f44c84a7789c207842ae84cb096a04647c484e909ce18dc3ef88610e3a11d429b8af90a2622ec3df8a5914b62a545418a2314ee15dc40386b505fa352e0be811495f3018c2ae834915f2143c7d386b511ba145c69f80fd005134fe2ae9001145d2be618980630fbe14dc69f8d4306560ca469e80ff0d6a15dc5108af9152603844ec825705f60844394900116f5350e1558da105263dea69fc3130e3a11bc29b8d3f11f608745338a6d14ca2a0c51f8a9513ba281c51489cb091a15ec87e902d01a626be18f89ae9a7f0c4c0318537065603fc69e86b50aee2be407080b70fae36ba69ece9502fa069410349979b423dea3dfc8bb22ad1ef615788fb043b1ef437687be83c33e2427384e102320c4c25984b5096211d429b84cb0fbe07844cb85510aa634fc6a5801f004a350c69e884b1ace22bc45887131fea087439882929acf046423a84b109663e2427384cb0626078425a84e1132e15442a98d3f0a6e1f7c6a5801f1a8634f484789151ac71b1c31d4d3d8206217442a8d3d0fda08846759017065d350e07f87df0e3a11bc1ad90d905561d846a182fb11ea277c42a8a6b0fda273c5048ceb04be123413d8d4d8a1e02326a5c0ff1a8a0d6c6a182fb11ea277c42a8a6b0e22273c014805f02b1351610a806d0051350e07f835b05561d8417d89db152a29943de4d418daa037a095c0bb018a00a410a871106b60aac42a8ae302ca04aa69fc101028e06ac05d80c500520854388835b0556215469dc12b15c5265e3ef831308ea14dc69d81011f4a051c1ad80610552062469f885511ea0fec4f989f5150629ac4ee899705f6002c0544d3f8202051c34e87110fda00a42858ceb20e134ee3ef831308ea14dc69a8fa5020634ec69e8221065e092c1634d3d842a019c7d08fc905160a4c6f6873106e21fb43894d3b8a123d3c42e4d35832600c407f835b00c20aa4622c2fb01522e0e7fe89da96f70c2414d821e96e7019c7e4867d850e31120f0c4b1096630c408c832b01fe1f7c26583131f121c7423784e709d2138429b867d0062078418f817d060203540c582f713b6277c54a8a6b1446264c5048c4301420294483800300be0184152885d091a08547e485130b290786191832903c2156c32f85030a16021c04682df04ae0a2c14d829f04360d6418083750fa637320f0c32b0c8a1a3c34e869b10ba07845b98209080a0ff42248f6d0b6e3e8445e88ed06b239725b9c0fb03160b9c17187f70d6a347a0f0cc8d040e062c5c18b730d6a07845be840507fa05fc7d0835916f5323606980d5040d19f629b8119062613847c4832b096212cc61880ff06460ca426584e709d212d423a85510aa6018c33e80d315f232346758d31810a33c614c829f04ad33ae0bc8185211e198c3f785ba991b12c47c484e10a6e132c28985770d4218ea57cc7df1442288c5498a9513b2296417d82f706a60bf4180831f010a0a847cc8f7e8cfb018c3ef8af90a1e144c7d3867d1886288454989d905f6400446ec31f0542023233ecc31120e21543888029211e061446e86c70cf9310e35a857e98631fb4485885495f31f7c57c830105ee276c54a8b87944615ea57cc7df0e3a11bc18f857b144228945118a9315062a544ec8a0714b20bec17b848906a60bf440181131efe0a8404683d70a6623548474a97834a083248ec35b1b422472546c1af029d29c615083d48e8f0c543a34a43854210fa4ffca0113fd287603082a904cd24761a9835b06aa0a447fa48e18a5a127241dca83140d1fee297808c8d4b1abc22e462f8cf2127228cce570526023211dc9f914dd07167c98dec825722c41bb4119823212d425885190255058e34e80bb02c606f20b4c69d0a1629c2095c12b096612c411d8dc310b6241c0e281688797247436c41c58eae2be44dc416982d212c4259823b1b86241c42d875710c21a6c5c3812b096a11d42658f890c6e08b43ef831f022a071438685090ab62914031862f0cfa0f2c04641c5863e0454184810f003e009408287130e620a840e2808c86f30de452c41c58a6607122cfcc4314090de654a8a22847708ec483883b0d361f9c37d8169023212d4258847509ae0de443486af0b3e1b6464681231e49167e35788690b3e127449d86770a5a22ec79c459f8b7e21a42cf87551e35167e2df886909fe09343eb8f1a86f308ec483883b0fde1f9c38886fb0e1212c42598b8702d204ac25a8f8909ce0de431d86710ce61fea1bcc90708ea07143fd88e9063e0a843d086ab011d071634d850313020714551423b8fce1f6c37d8709096212cc5c38169025612d429b84cb10b221843ab823b1f12157431b871d0d4a0de42cf850f063e045417e88e1054210f4069857b144228945498a8313b229dc17c880706a622dc1ea85b70f3d238645d880714ea2a5451185770af61ad406989908c5f143c38e84750a6e154c5518187022a0bf41e086b50aee28945418a771486201a2cfc01f0df61c2418f8087011a) (ReplayFast.packedGroup 6 0x3e24116851310aa1a6c20f84150ab614242818fa1055a365279cc7e710ea241c42a4e0b9c1611d425980570fce2b7408c832909621abc79c868f0d3621543ab8f5f049a13fc7b7ce57045d3d7e15687d7058636ba79cc6af0fce2b74156855b0c92142436c8f7515e22d6c78cc2db0585382e23a84b300ae1f9c56e8119065600c41918329096214dc27484e7045a33c442a88f50d36156c281850b0f46034c04449759e2e181470547c58cea1f12398c0570fce046418984b3096211d429b84cb0e623c6479c872b12ea215443a86af11f61f5479b849d1eb71a3c8124975855e14dc47a869b043a156c532850912ea2a5410a89cb1eb301841ad87f09e731d7415787e70a6e144c38d8f3910ea215447a869b043a156c5368a630a1628fc5498a2914ae15dc2bd877b0d62034c13d8e649e731abc3de8bdd1e4b29b478dca3f14513c663f3872515ba01841ad81591396273454a8a8314ca27743de887511ae215440d88f505fa3de437782f49c730d6c5044e2390ea2152398c0570fce12cc25884750a6e132c7c4822d10aa23d434d82af0ab6197432f85090a06142c48a87310a261c6c3ae821d14da298c51f8a931452295c2bd877b01a6387e13d80888e630abc3f3872515ba235c7ba835b06ee1e941098e1b15c50786472843e80af04640f080570b06163c2a6854b0e61386e16a82c68e63136439883130b7e0c7c0be81791b7e0cac0c58151037230126dfc2af1ac20d54219818f13b645ac1f84d618fbe0c048024a2790d22012398c7df0626136438e846f09c61394047808704f6017c0108067055a1d8413089cd150627745038f73000a43f417d82a105360d6c3988329064607b24e7c031032604b2352c0610d49263e02f80670d4b0aa405441ed96f636fa0ccc0f304ad015e35281ed023212d40be8057034a018c74a80c7080a081202bc1ed033207840be86a501fe1f7c08c83130a6e132c02b850f022a0bf417b89db152a288c4e74057944e07b40be805709ba046435283230652137c141801f004a021c04680f3131e3e8c12b8b7b04360a2c18082ad05863582513c05708ea359a4e7c57b0aee034c35086af1eda083a352c53702320c4c0f08057033207b44e786a501fe289a705cc7d190a17fc6454e09939a372689f82fa944f1f7c0be80631d2a3e9c042850f1cae09ec38c875d0ef6295c54989d905ee0bec180835b1bd91a9607f87df099600c469a8193025a26a44d28a6b152a289c4ed82f705f60bf418083531d1a019c6f68dcb0d4a0f3a4e7c119033207b402b89cf03c1238611e824b065d149e68888e1004a423c3f68526939f137418984b508ea14dc0be8dc900c63a547d380851cae263c08a89cf076a37b414a835b055609646bb4dc982fa03fc3ef8313099634d47d280670a32273c6f6808d15de045417e82f713b62a545118f94939f1c6418088c30cfe18744c34561868e15824e0c90b2051268e16c80fa83db07840cc81510d62015c08c831309961f7c07f8dc9139e07b42878e570e32268c5108a2315262a544ec8a5905ee0bec17e830106a61d7418f83d7116e1dda4d1c5370aed07b64e7818d01fe14dc6f7857f1442289c5498a6b134627040a481ed00c638160b6808c9bdf034c06a8de180c602224e7c0ff0fbe09ec6f082a11bda0d6c3af82fb13be0aac53589cf04bd37860c680ff0fbe0c041aa843305ee276c4ec8a95152627c44f483f10746230c6a14dc9899604640f0819901fe1f7c0a886b1062612d423a85370646372418082f713b62a544d28a230292154c0318de11b96150408a4de186021ac40c286db0a2e30bc6e6c10b0051372e04680850a1e034c2bc4dc980ae137c0cc81e102320c8c19480ff0fbe054426e8313063e043c08a801f05fa0c2417b825713b60a5454a8085134a05240704dbf852a095a0ccc05703c20464192832b065a06626b3cd111cae1272580c19f15f52bbe0698e8d08790a7614b829d04ad066626e84df096a12c40cc8adb82020a0a504c75f143919fe38c87df06aa230c33f82f4833328240808198941311d408086b1028e1a740b181bd005219340b282150db60d6c588484b8ce21b6a0ccc4750aa6351415586b1007a1bfc1088fe304ae1b6c57882db16b5015e26584b1096a12cc08c81e100ae282412782430492094c3ab87550ea22b6c23a8199065e241c3fb817f1eda0c0418886b102a230ba0ccc5bf062604041958147109621543fb87110fda2bbc0cc845d06020d541888371100237243048dca95df058c014484b8d3a0cac080884b025616fc5774adb8d1e36fc56d8d6695df156c15782c70a122bbc3894adb8fbe16fc38e831301fe0cbc4838f6d12ca22dc58082fd15b536fe36d86730cea0454087810106220cbc0bf890712c9282602b81e1023212cc25a84b108ea132c27f847b00b628226b3c101028e07d40874af988ba3d5a504c31304a2091c1268af9065603fc5048b011ace1ac40a88c2f16de0c0406a8c8b063e018c3e982a10109359e7b68f5c970f083435881511812315c0e98b6e94131f7c23782fd06220bdc4ef8a6b141242dc2878513063e0a840474b018d1e045433a86db02f92be612885bf065e04040a38b0102d200a410a82ab15dd29de8428a02932322bc48a40578996046418981e110d216fc400830105fa015c35781151e32)) (q (ReplayFast.packedGroup 6 0xc32181c31b0b922194829416f86b20d740b783030461416e33986d8a0ab0d6417a50539c4e226c342817d1735412e0d0885ea08f0c3446d901920771bec4115039860e0452816c17d02f206e2053c0d5014d40a606a818b0141405e039810ea00b090c12983309f7b09ec0f04339a0022392199c333047e0ce27ccc72511c614cc3d24e2384321c4a705c8e50f3d11ee64684ff08f6094419a4c8d8486094c19a481190220452618c2fd079d2c4e0bc81850cc5298e7f180650cc528a60d08146940f1d5c1a4889a92f30a9415480671f9121fe74683d88f8b21942e48e270e631d5c44d825109fd0f960be8c8c8233218c38e84a111ba007c08c4273842a09ca095c221057e092c19841198e3a218c2508c1280af12cc25884750a6e046402b812b0b16160c2c7858d0a9a139427184d90a8e13841f283130e623ce41c087c510ea0abc43f493d91b611744b6487f80ce1c6c3ae821d14c629a45498a6b14ae27d4044827b1bda1de41aa88b707e610c44b647c5855e01841ad815913962a544f883f307f610c40c4818f04190f9639887c506520c8c1f2806710fe0ac412b891f8516022243fc8e100ce08547cf8b730ed221fc359817c91c3019c043487f917e3cd4477867b010d0f9638d87e7055a0f9442a841f1b6636b43048dae87cb0ab4030832306521f9c421887f07ca1cb440a825711c21acc48f892708a23a82470cdaf1e6a10144908e9890ff3cdc79785ff1e3d0f963ae83e50d66247c3b6827b04fe29023b6c26110fe1de21f2cdaf16b610143898e990eda24841f247c58e360abc1c0821d14c629945498a9514ae272c7ac8067011209ec5af8dec8e631f9c56e82ad00c20c4c3e2838106b6056439889cb10ea235c54a896d13e225e23e2c32b06520c8c01882ad00c233c40f0808f20021fc44e58a95132602a40c5817c8e630e041ad815913962a544f883f307f610c421a84370312167e746820a882b24f43eb43818fce23d447d8e2282732a4c531412b80ae1f9c08c84b3096a12c423a85370e6215442a98063070204ac79c87d502723e2439586af14522d6c3898029045e3f8c804908f117e0f964548f3482733ce4195875d00c6132c23785130e3604e40f58a2514462a0c54a8a0714b212347bf877b117e09ec016818282730c8c19480630fce11d427484e7045a21546188421083e105406380e104ae084439687130eda0a2c138412b8e620e0403185530aa2015c3f38119096612d425884750f8a21d442a890102721374395812b045e14bc7e288db06aa423c7d2802906de2c4a095c7d305b60b9c470812a82731f1425880570fce12cc43a8855120223d41f287310702154408c84b508ea14dc26585130e36332c2cf85350cf219c433b8dfb12da1be437f8751068e276423d84ff1f323ef4197805b1a8a1ac409c82068b3f11bc7778eeb0c0618242cf848899971d543e98cb7849a13fa3e2c3e50e620e0403185530aa2015c3f384b308ea23ec3ea86af0f8a1cac5148f3716b6426448a4a29a04a12723e2c6af0faa23ec28987c51de6409479b43e58e620e043ae80630aa6154402b87e7096612d425884750a6e132c7c4822d0a261c6c42a88f50f8a24041f285350cf237ec37c86ff13b208745368a63147e2a4c5148a570af61dec069827b0109276603182a505563f248028fa087cb12c425a811900ae1cc42a8855300c60e0411687e7096621547c487c51202276447a851308ea14dc59d8ccb0d42382c65b83e501c20a1c80b8270996f1c6c3ae8537054a031405b821d1a1e2f0c53181d51526295c81c877a87cb2cec03183e504e239541aa8dec87cb365459d9005202e3a5405a8d0f07ca072c0c68e73196e0c9423183b0a02f018c0638bc3011e09bc74683b103d239ca802c0631bda09bc1b880c702ce13da705c2ab06b6365472a825905ae0dbc46d896c99972cec47a84cb1f7a3bb415282ab0daa24fc4a68fc51ce61be42198ded1f9127664a4863a8f8b144c3ea89150c9622bc45888a50a6a2cec7788e55117e0d6c66543818e62015c08c84b3096a12c423a85371c1627646b384b10966015c79c86af02320cac03185530fce12d43e288550842107c063805b1d2a13fc0a883810eaa322a3e2c6af00ae12cc23a875709fe093402d87d70f8a021c04290250f162d6c7ba47c58f8a322c7c9c15102f9276619580ff1e720c8c194872500c61f9c18984cb09d2139c1168cf110aa108420f80c701a63a540708c4304ae2884108821f15260bf418589d920020bca705c4750966015c3f38add0e4a1cc42a98119062612c429b84cb1a860d6c7058f9310ea3d7a7dec21d1e4a15da7ccc73100c6046425984b5096211d423d84ff065e093402d82590257031c09c812a9f271d8447d86af043a29b45328a69147e2a545358a29139627d42bb857f04be0fec1f9850f01a6074c13d84351481382e23a87e715ba0d6c39284e7045a21547058f5f91ae3f12705c055122a3dd44588b1315c6272616d87d68e63015c08c84b3096214dc265873106563ce470587d51ebe1abc4e4872b1f261a3c34e8f231a3e047c6454f9388ea156c7c1c50309392726357875d08de144c38d8bdd144228945118a9315062a544e48a0714b212347bf877b000622dc45f827b061a0c7c3fe83d69ebf12c425980571e72382c3ea87e70232) (ReplayFast.packedGroup 6 0x8ec6d08add0a021fa446b880f1232219c79d8f210bfe3cc211dc73500c208ec0ac4fbd82021cd47d2876100c20ab482487c114ca2a544e5826704c20d647de504991ea23dc46b8501087e421c4b18299053e0d3c4d38257029e1c34205822a9c57046426c84e10a9a16342c785830b16015c23787350fc203fc18d8e27152a276c52682fb1c563f263ae871b141938ae4ee900103c1389e18d80ff0fc2172401889a514fe04cc09b883502a20624433820d03263db2711c5030a6a19142ad4d6391fa1cd451690791ef131060be820696b3264c0544b1595062a044184a7d80da368415982891f91240e48188b486bb2a4c53e430387f608de89a8a688233015c58a80ff063604646988f890b9213743ae8735096208dc4328ffb150a29ac52890490606281c5ac4237846e015c58a84cb01fe0c6c08c8d311f12172426e84b108ea14dc82e835d1ac6156c347869d0d36310447e81931a3931066208e8d0892082c07987d3212e236c8434c4182fa31046f3cf6d0411310643386af11ee3102131c75d12e209fc03082ad06b229bc15382629ac72c5402b831b01fe046469890b286bb062c0a8835d20a528e617e8822846f015c58a84cb01fe0c6c08c8d311f1217243ae8735096a14dc0318d6310ca3fec5428a8714d628fc5348a3921521eec5bc88fd054a3a5411b4d6380ae2c5407f831b023234c403185531f12172425a84b108ea14dc82e90531d2a358c74680851bda37240d28dcb889208126b1c31b0e6a358c47e833306aa38ac8608de69ac71d740d280c7054a033c3dd827f06b229bc153825e9a631d743f0873508de144c38d8a0d149629445498a6b14ae277c7bf877b05ee0bec45b827b07360bf41a9831f07ad301e036891c96f31ac40a8862c96071f847e2882110c20bf441a89efa2420bda3e2c8891f891ade18685cc8d0b08540678da100da3f2223dca9313dd046623a81191acd0d7634e8c068233015c58a831b096612d42588475023215442a9835d0b9211ec58187c50d0a3a54392806302fa3e9c01480850a661e2c0818e2286bb0464031846f00ae2c54861831b01fe1f8439a84b509d2139c35b8e95034a031c15e8b790e3a05f41ae808496f33a54031817d207234c235bc4e70232154c2a88057162a430c18d80ff096612d4258847509961ada438c063035a05ec1b0816a8d6f14dc35b872500c61f8443882a1052640043b082fb13b62a545328aa31112235c7e287110fd200a46b1908e95471cd44cdc8f70f6d21c629b86b70e4a018c3f08b7910e214cc4cd888911ae3f1438887e91545266e36f90a290e321c40698725011a23740bc81852002086417d89db152a288c621899a90e31c94042808902f221c25bcc72500c614dc0d680b5010a0224438c31f030a143c800821905f6276c54a8a2310e2266e4448f5e90e31ad42bb46b780c611bc3f087350e3a0d7435b86f5145a1d6c10a80cf1f911ade5268a51152a29ac51189df05ee0bec17e830106a60c7c1e78dcb0d6a05fa1aec2a105260c0486b8f968233015c58a90c3063603fc3f084b30962277408c85c908f61f14438835d09fe2de4126805b0d6d0d7625888710e4a015c3ab87551c4e42ac433868f11ae156c284879e8233015c58a90c3096612c423a853709d2139c4cd811916f21f8407f831b13ba0d74841855b0ca61954347869b188a0a0c012817d041242447b684491b421e0c47b900106ea397a622c17d0119277615082930b2a400417d911b0fe10d7618d87e10a6e007c0338761055a42e45338a8313ba0d748934b7980620c6c07f87e10a6e062434e81690ab6420c15082930b2a40041568c44823314dc237899b06361f8439a871d02fa2de4087801f0232140c2ad868f04123db422484a190c6128208cc31b02fa1c7423787e10e6a021c04680d3052604646a08ffc96f314dc0c4869d02d2156c2818087011a034c7fe8292933700c418d8735031603545bc876100c20ab4051899b13f229bc3dd4b7981aa08546d0829300ce3fd47e4841708220ac407d8b78a1870c6c07f87e10a6e23f46a18dc9042a019c48e82fb13b62a54532821ca18322c448c50bf803e031a4e9c17f210d08ee4e9823b190142f667880889b931f8439a831719020d6c6e48a66a1731cd43dd50b38a0608ba857c2ad04c142ae8558f6d11ae25b2855c8670d5e3cca7a4c46f0e6a1d74289871b1e922832853c1070cc5428e35a88f7082a2d6c79b890f0ec622b4389509f8ffa0f5284ccf6d0fed425e3579164a12b3db410650918e4a1c4c849879f212222248305093901e18ea848c5b70fae03cc10650838e4a142428180890f421e9407987d711ad3e666d082931f314206237873520fb1d7438d907b981e283483cca6720eb2a0c5274af595ea0852839d13f13e534ee46b8500962b040402b84b5096211d426b814702d22c5420981af083a04048288fa500520c7c156835915c52c56080814702d21a7423a88fd162a11d469d506f8d3a156c32f81bc94530404514506d835e051a835cffd1f6708547d94ffd855a3e5c0528ffd149934ee06281ab02023e9401e8af585560d6c69d8af4962b23f42ad865d0cbe24647d2802906b60ddc58a42358e2208d410c50619eda259a82fc35b1c12282282ec72b0a5e127282ac2d70fed414e35881510db6320a1aec2fd20aa)))) (q (q (ReplayFast.packedGroup 6 0x2a0c50889cd095600241324119809613cc27884eb0b1e160c2c580570e6e11c429b84cb047204643ae871b0c76170c2f084a7141e28445098a93152a2a0c52b89db14ce1edc3dd88f511f60a9439688b70ef225d613d8de08e5b03fc3f38fc5103a1bdc37c86ff0e5a0bf442b8313068a0ca41798b7304ae37841ac829490db0cac42c411984721f9c02585490a9e16342c785830b16015c39b84710a6e132c39281190b86174c2538687103e283c5088a93152a27a44e588d105fa239445b872510da1e24589808e90db34ec3d047cf9fc206ac08381468963278c4c284aa8473012c27585490a9e16342c180570e6e11c429b84cb0fc223dc0a087250232170c2538687142a23444718a6b150a20e4189831b062e3f842ea81af214e05120a0c8f720f90466025858b0c75014679b8f3f12523d02025c05702321f9c11c804b0eaa1f3c3e98875049a13e427e872b1f8a255411785030aaa1a5431d404b80ae012c27a84730e56014434a8f830aa9014608c805110ea015c02584f508e61f9c25885030aaa1954347869d0d36018c0a0885510b21fdc120825100b2016c38380c70052101419781008963015c258804a8283015c43a905309ea11cc3f384fd0282093c212885510b63ce410a88f504b22bd2028c057009613d4395823902321f9c1a189750d5e015c1a18b5b09ea11cc39b84710a6e132c2e18695094e1554509865d0cae14242858a830be61c4c5338fe10282014402d89d9054a06bc06343438d1e155432486d8809708e408c87e700ae1cdc2388537099608b402585c30d2a18c42538555141e284c32e86490a062a4c5418a5714ce42a447a834312c622dc7bf822e868728b4395881f06863f12025c119045a015c824804a87870a9406980c6868723bc41983c31d46055674f89231d31012e08c8239153608bc02b822d20a61f9c265851316762cfc777842509f2012c636834310da2a4452389b10c761cdc29b86a11fba00d40aa4a9b823208b411c80570a6e132c1178a2d8e6e144c777849f1252248c7bf90a9101f04e452b449f8e36144c2388bdd1fba28940008a9a884b1d4439d87128473046402b84250eaa08e427a849f049a1f5c7f94239823208b421287250fce08e43aa872500ae203c3eb8f5e901f1d5412684f9045d109608c8057084a13d471380571eee28b428185550d3625d443a880e92eb1abc4ba8f96884b1c9408c87e700ae1cdc2388537099608b421285c30d2a18c42538555103e3f145078a110a12140c17e88b711ae23945498a950f4227a44e58d3b84f6400414983a30ec23d9421884391dad109608c822d00ae412402b8119045a414c2128d3aa0a7142442e869b0aa9109608c822d0fce015c2128fe120a61c04280863b11c61a3c36f8b00a0a7215442d869b065617f62aa865d1229109608c822d0e4a1f9c02b87370a6e132c07f80350956283c5088a93152a27a44e589db0d0e207c45b88d111ca238c17e849d0d1e1b7c2aa865f0a1240043d082f305f209ec1498313062a1bcc1d1825f06ea069421882a508491276116863a8233015c08c849d0bfa1d543e9824d093d17f629b805709961cdc23885c5094e284c5418a6700a20a9485488fd11ea1d745518a1514d62a145078a93144217f427a87e1045e143c28185770aaa3c44358869d0c2a3db47e385fb862620d224ec11900ae1cdc2388537099612743aa87cf0fa6222412682db05ce13e482985c30d2a129c2aa8a130cae142c54185fb14ce3f8485480c711fa06ba829c22f2093140c2aa868f0c75127608c875d00ae1cdc2388537099641242e18695094e155450884770a062a545268a0d0e2a1c6c24e50498232015c26590490a061554322868f0d3a1a6c29a905320db3f8457d50538b9600d47918d1b1e5e3eb40ea88f711fa222484c5049823214dc265822f0a2642047a48eeb105a001469845fd8d2a17f27bbc68f0aaa192428485030db234ea08ccf7702313e5e3578f229eef015c27a8e57145b015c258c4f5045d0466258811900ae389c5164e2b835e0512713c695175342cc2aa4a4b8a061552516cfe1045e140c5168554896304647f080570962140c2aa8695145b1a7457d480f91ae258a258c1191fc21c94258821500da29f440787550fae235c444810100521c3c7e2480f9b421c9425ac2930f4112c608c8fe10e4a015c258875509f209343eb88d7111212d434785551f8a11dc2858711175112d64448fe1020218ec7e286950e1e1c442aa850b005112c608c8537099612c402b44b385420782258c7611fc21c9439b8471020221ac5518a671506284c25584a70016170c6e4906c82331c943f080570e6e11c429b85cb01fe0c6c2b58a11142a2a5453589db150a0bdc41a883905fa218447b88d71045015e25a80570232162c2c1858f0b1a153425884d90e3a11bc39a847509661e9c3ae90491eed1e9e26c84e10b7e219423a84cb0f4e04047d247a78e3a1f7423782ad145a292c3d38a9304f629cc21f88b7100912ce26c871d09c216fc43287dd08de1cd4265831b1c4e200454a8301149a29d47cb80671226060a258c11909b2015c270854b09c613942a6858d0b1e160c2c584b3096a12c423a85371c5611bc39a880f0eba1c6c5069049949e2a0c4e68fbd82023e9403082ad04ce09841ac8f3184f62752407cfbd11fa) (q (ReplayFast.packedGroup 6 0xaac7bd5069820641a27cfc2151f3d09c610a8270892f11cc24b449988e6126224ac4730929131e23a84c6899311d42644f4b88ea3d2a261c4750985126e239849a843f084410f422b842608aa286c4770a19131623a84c4898311d42604a7d842a29f282ec47320b93dde13f8f76a19301640a350c781fe0c6c2e581329feb09fc030875f21fd0ede10a8ded00ce3fd404783bd076e2072861d08f1fbd26e618689b8a18310d41f950b38cc6019452350ab80c21d7c1ac827f04ca446c17950a78bc218ea852c6950d362152851c7571139425e47a8832a1270c7c828509188720eaa841c31b05ed3d4e10a8f52a1030bf40884781917e1e024edc24d13b541f645588ee8c5b1abc31650798e561f9c1168fc4a0eb062457d5049845a1f9c18c500384a2094c27c4ff3868a0cba7f2c7931bc13f26120824309f13ede239803c9eef22fc3be4e2791a2238c3314d6783563f8439c84710f9e05142e183131f9e129a54dc7110051276e12784f8842f41443f0873901fe0c6c01a84ab14222a544ed8216949b04042388afb022205142e182fd0626129c08c82f4942711cc6b34a0f8fc21ce407f831b006a12c417d49cb8eba01841568a1504c209fc746499b8bc2216241bc75d133516a60c581308b1b219c47b883682eb015c02585590b0605d4117449d920e21b20bac04b00ae15642c1858f099626ac5088a9513963ddc3ae8a0f1526127438d8a1502ea1f9c5098a8313e6295c2c6858b0a6e05f418f8f970b522d7c54d8a4d0d2a157c23b85091f7a006c02c842509f52a6e26589ab14222a544e587050e76389c7de4a4d9e720e0415783551ed52856043808f00be019c13d90ae8b53171c07f89ab14222a54526875d08e21cdc37a8a1514d626a44e58a0f1526295c4f480331f2e2d7c43a8a9b00be019c2d4835922653e5e13d827f1f07019c0444f778996015c02589ab14222a544e585590b1a163c2c184b29c4f016427d44b38e4a12d42598dcda00234ec3f88da10f4112d602f8595011112760ba84cb00ae012c4d58a1514d626a45088a95149a283c5498a5713d215642c6858f0b06162c019873708e208b425a875d0e361bd424e85c30d2a17842af850b153703fc044808704f605b40be831f03162d7c09b831505da0bc44838a9b075112d611687e71356284454a89cb0e4a0c6431d86950abe14246e643cd9b4212d20bac057009615642c1822f0996015c02589ab14222a5452689cb0ab216342c1858b0e6e11c429b8fc902ea115446b8501087e1d6c6d0827b0b2a43fc1e6417580ae11c439b84cb009626ac5088a95149a3f243928a1514d62a144e585590b1a163c2c1858b09e213cc0ba86950c6a157c343850911ca37363d085951a7709ec14990010ec209920bac73702ea23dc68e87e10c76218444788310626135c00b8fc3217934763f085cb063620e2675ce95010d2a6e45b896294b3000425548e78e4a239a4c1c9830029283654a8a588b771d542dd49d394ce21be83a86f48b771f5c12684f8879b1cdc23887e10b8a278c2538a1514d62a141e68861105e23d447e89d2879b258c4b688f502fe0c5c80141199f6e276a025c3cd0232012c2a4854f0b1a163c2c180570e6e14dc265822f10de1d7438d89e30fce283445b88d91196236c84789e308e2018c6f08087148e3e9c13d816d08f216ec2e185e7094e03fc01a8151141e284450a8a93152a29ac4f48a4d13521bd409982ed05e20ea2506c3cd099614dc02b87370232012c2c1858f0b1a153c2a4886f0eba08bc38d89e310ea1f9c2c5896312da241c1178a4f145a40642318fa693c711c42e28a0d214a129a437c8d70e4a1e7438489e31f890f3608c804b0b1a163c2c1858b10de015c1178a4f079a2a6a52ec06314b90f360318de1010e0f346f08fa706761acc21c8e9895372a6c45f830d02221adc08086b322912a6e79a86b31f4d2a4614986848b5311c401a85a902ad293e128825309f5291e5898086945b093412784fa90df132c29b8057023211543f3804b0a92153c2c6858f0b0621bc4f1c757045e13ec02c89e311a2238c40b908f0221278e392879d10421c2c38680631b9a021a437c04b0b1a160c392868711c6239446888b7099614dc02b811908aa1f9c40f85490a9e163c2c5873708e2423c4378fe113b2179c2e18663094e01ac0d58a13018e2a0c15289f3028a0c4c19588fb086a0d541f949d9a11e26c43e78662936311e42dd486f85fa055c5078a1115262a544f489cb1a763782396c2f9042a368403680cf1fc9115639b84710fc2219c47b85c5105e3f34253411982321cb446588d9009613ac2c585830b1a05d438d875d1112015c39b84cb08aa21ba4c2c355062a0bca437c5490a9e162c31d85d321c521ae0438b1308f233aa396c04b09d6162c2c1858d0232015c265888912c605d439b85370e5a1f9c483881d05fa1f9c444847120320d5431d85c30bc2129c07f831514320324179472d8e361d7439b845588e228345268a951422115411cc5c30c7505d6392886a8233012c27585490a9e16342c785830b16015c39b84710a6e132c08c8635045a23dc0a0823911a2238c8498817121e423c43781150b76198c3e7815d02ea172c68e8c89039a2f9211cc7250fc21cdc3ce843f0e121d6c6d0827b104211c4186835900861bd45268a4f152a) (ReplayFast.packedGroup 6 0xc541ad82faa36b11d40208d44a3231cd43ee8863117a23dc4039191105d46ce3d7886ea363143c24b51af8e3222ec3bc51ada2f23fea073c0e7235700dc02e503d9e5640f28d4c3fb086210dc0c48e8d0da608228d3c18d086e0fe28d2c18d086e0fd28a6d14d1501468e116881ea3431574368863e9a93146c286402b805635228cfc55d0daa18fa8cec6530caa0dca8cdca8913ee0fd28ccc19f0289465e157821ca32b295c1ae8834a327150c3ae84af15061dfa8c8ca0514fd463e47b882ea31b11c42a18a3f142212ba8c5c4d10a7632d28c4cfe11a89461e3688f2b0b6546167bd804506a60fca8c1c2a70d0146066888525092942860a8831d031a3fec8508130845308a402384c48b5305442d4517f899e1cdc2e38035095a28447f88a012022123a7a3cf4714bd45f607a808ea2f7230c40251798b8a444a8bbc0d3014545d65298aaa837f178424e41b7837e19540db517380ce37b402251718ebe3d328a8d0df04f60a4c2ca876122a145b63308914a2d72d7c1d1916993da29828b3c2c10525313e2448c4f0959445e29f84d31d6d30160a8818b222e30128acc50f216d455639f91589cdb10e473691551db5458e21c916322ca11b40e182e50b5d459673c847d1cdd458e21c8d071b16398c233840aa2c3150c2668c9d22bf37fc4d5515b9cc6455475e51598bba130288fc725103e208443088b711ae23dc21c86b30b1a447c49a515585ca11b28a8c86f139a09828a7cff70bbe130a8a6ca3f14fd451e289914589a642da8a1c539099a2c9a89dca5113e544d60c5913180c6404a897c4cf0a72144c3588fdca25722fc4f58a0d074e449e8ab91258a1e3e5a891cfcd0959447e5288aa89d7f14e42668ebe8b573cac36885aaa22f40b408748f38da21902475c8f30c9623aa75fc5131d4e230c75f86770a6a19744784fed8d863fb437c8494a22b0b6416351138b8617247fb84c2a223194c32c85f2a21f09fc3b6510d89a214e486b44999cae1262885cda10089442639c84a6a20f067c42f50dd8fbe0c0486e51058cc61fbc4ec510384f643c2880cda121ff01b487dc0cf1f65420e07f9082a1ef170c25350f5863e2852626c0330b8e269e0a88c4c8b1f015c4d381750b7e1c7426585370fbe3e0c2c750f38fbe0c04461880c9f071cdc3ae8a688b1f05d43ef8057134e13d42c1858f0b7e1c7426585370e6e3e0c5348de10ec20a4a877c8b7210d43ae80087aca1d3171c39c831b1ff5439e3ae87c0a1cb01846f650e18aba215286fc2a5055a431a7ffc6a51ffe097286ec8bd100d435639b87611c55269e29b84cb00ae05d438e87df134e00cc86a90d78e6e1d7471550d582ea1c743ef8f83134d434e0be808e9f07015c01984cb0a6e1cdc2ac8e2b0b1e160c3b08a749c5711c44f384aa9533092427c49a780c605d43ef89a70e3a015c23884cb0a6e1cdc54c875d206225fc5088f470956129c0178001006a170c246810120a22bec26b850f02220c7c05a83250a82022254cc0570e6e018c0ba87df08e2132c29b8a99063e0a8446e80850a46160c05b80b5016215548638695147e2bec5088bc69533015c39b81750fbe11c4265853720020c0425885e11fc22bec26b80c50626431c17a8761152b1bd44ef44b181fe00d425882f895271d7c8184a8191fa2a02541ca1714bd2a0618e883894eb019c535c293011128fe3b09030934f015c2658537134e28fa534c471206225fc5088f470956000424749a7934e015c0ba871d099614dc18088c30eba1f7439c847120623d3437a8a1114e6277c25584a7100e002c41582f6947f0c7c10b4a0f916e0ea24fcc3171ac1269e0ba87dd0e3a015c4d3831f054227e42c78583011d27e6150831f0e7211c429b855900c623740428523016e02d40588555218e1a543b08afb2062172c508856a934f05d43ee871d00ae11c426585372002283c08089f90b1e160c27984f1134e26ac25a8a111fe2434469d8f82934f3f846f0829f05320a4c6b189a71c5527e629b84cb00ae4004507810102ea1f7439c85591f92400c7f089f90d2a15540888a4d0a46150405a8de093f33f840808afb02960cc40d749f793f227da4f6c9f913d927164fc89c4802b28fc00a4a17947e285a37aca6b0de925ee535897a94a729ac5344977950625da51aca83146929465418a80940b2a5453a4a01952a28124f5ca9513d525be549896e934328044d049d79532275a4dbca99136d1bd652886f492ff294c37a401592fe00524bbc977002925be4b78014a18f019c6d0829321e12a867fb87a6947b1cfc3d3c4c700ae1322321caa1147a190a293cff70f4d009e013852682df0d6c0b742358e1e08d24f1c73913c52dce10a8b72945f28bc2ae4a6380d2298a2c6c7350b1934ee69d82a08e8f0c4c3a3498f931e018a343c7250d0d25c629f897092271f7c4895023806a431a41bc735106d347639c8d1c930b03fc4c247bd8a7e1ef23dfc7190f7d0e0647e838095df0354577456b88e215aa7b2c7611ec93df608190229eab172c7be4c8188e63d525cbc7351901209623a88248ad315a45cb50b788de42da247c46f091d122e237848a891b11bc2464ec985b63b22248c46f092112262378488895f11c425744ad88e212b27fcc0331ff112a623884a8894f11c425350d180c21fc2317c4730c5d43362398fa49ef7))) (q (q (ReplayFast.packedGroup 6 0x46a48cd85c320e92bb608084732311242618b873701fe172c4848a80959b407c09b4a93916e1e92481c2a5055e37f413946678032304a298c8cf12050c1617d82f706a630c211dc6670fbe1d8488b871904760c041ac88c304fe47e43bc873514ae403c8b8801104c908ee3b08da90cce0c7c11d873f098a005c017804100c20ab429f8305010e0234069827b0a610c166d491170cce08ec39f84c5008e010429f8305055a0184260823301fe00bc00b9155063e143c01691b312ee09ec4ca9177010914863b087bb15262992182c2ad15da3c645a5423b863e36a488b87190ec21f7c39a830500c20ab429f89710476299c5368a6510de402c7f8800d159a2d2c05190d10faa03540bf816f16310c1639a8da9222e1c643b086670fbe478c23785131e9a0c1452b8520a3c7199c02084c50dee126a88bc7610cce11d43ef849908de1c7488b830106b247e439a86f50d02277c153908321a204048a6cff7007a1c1c262511789321c746d486670fbe45348aa873f0b7e131488b8040a29b0a8418f849908de1d8439a8a3f0d02299415383050a7e43447ac8aa306a63da40bf83d4860b1d8439a86f513be0c7c23a804100c6131426180850dee1c1c3a1873d0b86038406e8b7b0052095c07e8101060a0c6c8a682fb088a0d4c1e751b38ebe1c6433387df0ef6295c8078261055a010426286f70e663d34237849aa22706740b54da98cce1f7c8f187190ebe36a4180835904fe47e439a91131fea273489f886f00260be2889c4750082038c03184c51ee2404c38382a5131a097c07e911a9b53478c3338475063e36a48d981011fee453c26291130dee1c1c01e91ff2403390424a51ff90ca1cd43af87190fbe11bc2df9171152621bc5398a7f139a202c7fd82eb21a146ce33391e3063e36a439a875f0e321f7c07f831b2366444c8d68a85150e447437a9015001a11bc0998e4102a2477c8fdc0f5142946ce33391e3063e36a48d991fb08de390402751fb8fbe47dc01882ad00c21cd43af871922e22a4c437868114ae264c4e680c923d21ff41308a15210609ec28782fd0f7e05fc1e751b38cce478c18f8da90e6a1c6423a87df0082038c8ef8063204213142618f712026143c720851d0a520a5438087030e0e1d0c2eb898d08de0b0484791710846105c45a8a570f7e233a6d4c75f0fbe455439f84c1098a170c1198017005e011c02080ff23ee018415691fd010e021413d829504c20b0c4e68e41055a08cc3af871908de16fc8fd89071b5246cc6cc51fd81ea47a40a8818b132a419409751fb855a01843af87191176289c3b68a7304f642148f480849fa33f4426251f781fe0c5482f51e38cce1f7c8c0846f0e3a478c18083590ec247e439a886f0d02273406490d113f247da8fcc73f09821314119804101fe01843f8911ba2360be28f1d18108de14ac15088dd23be005c26286f70e021ccc39f87a10ec228fc1568f2b14ca471e47b87b892070d8c48150e182a204ba333c7df08e2471c38c86670e7245c454989e9142243848f1816d063e0c04461835904fe0ea28f1c7390a7241442e5856aa1c3471c3af84710fbe1c6433387390d020a9c37a89df23c643841808ff523ef420c8fa518d806646328fac0e323e7018c7f091ed835e404a870c7df238e1c6423886670e722a4c532917114ae1d7c87082ad2397150c3dd50e1863e477c810850f0a41199e8e3875f0e3247b433391c70ebe1c643ef90e109a2472c2398539221a2c9401980350599472e38c84710fbe451c8f78a02a1c30c7c33391c70ebe1c6423887df2396126c37b86fb092e414428780350e6e14e451f91711422299452b84af0f6e1efc2e188f521c1472e33391c70e3211c43ef84cd0a261cdc29c91712395479e0bf91e68ccf47848e3875f0e32199c8f6d1ed23e311c43ef91ef8e6e3d328f6c27f11861d7c38c8a570ef1199e8e3871908e21f7c33385bf099e1cdc7c191710a86280c8ac91de8ccf47b48f191c70ebe1c6423887df0e6e45c452b91af120e05fc368855d0cce259a8f6c31f238e1d7c38c84710fbe09ec81082ad0a861cdc8f5ca3f14ca1eea0a5c5c30295289e38c8a26a043038c81051e981a603d40c5809ea3cf15744b351e386b6471c38c87df23c60c048e751e5875a04328f1c31f238e1d7c38c84710fbe41448db89df0e6e1bd28f0ce41092d289e45d8a26a3bf038c52e51dd8012435a8edc13723b3170c31e4f6191763d828ebc6f90935474e88d82f4a38f474c8e3835906021f7c24c871d099a1cdc3b08539228612c47158b25020200cc01e51d3a38e0c043ef91810e3a474a8eac7611e99474e1ac84710e6e1d8437a868113be0a9c17c90d1001e14ac0718d3b1bc1474638e83010fbe20345398a7922962954875848ea39f11c439b876123721bd400789df05f1473628780d3011d471e24c871d0fbe471c26691cd006614ec86a51cd899a11c403188dd0e6e1d8429c850f1e9a472e86a8a032393000424651c7863e0a8423887370a5623740478a3f00be018c069899300660ab42a180a2a38b277c7e584ac9a6b0c5469a51c38ba626c22fdc5c30bf547060bd81870cc5420684082f4a353218c47c8835151227dc8d483f2a37f0bf417a519b90c623e421b919b106146f650c8969014546ee2df84cf091d46e623887370ec2460c0ac51b781fe) (ReplayFast.packedGroup 6 0x486603082ad0f76485e81580a8a42b133435a90aca427178431e50fb80da37f487d52118fc20c6c2e58d1d106a23dc43088f2a41f23f441c9209950a29fc7e5901b2411483639f8f74a4173fdc11984c2951b3f841958a8ca4130bec00584aca40f018c099813702a206240868e95240b00648095203861a04528ffcff121a147e64838bc0a35b1cfc8494e099c1243428c8c52b23bd440e22283490851424e02084c4a03b0c344104ebf8c7a218440345ef8066134429d84a88baf261480e84a181fe17ba11dc4a10e3208ec3ef875d0b9a11c439b8f4d10de295c5398a670bae440c8c390930602230c75f880710c2190431e86d10b8646442f0518788e21d743ef87190e6e40c450886f513be21bc53389951e9a29cc52b80ff006a45dc8c383011186261484182f705f2201c189835310c246b415280cf0a8612bc3e085c311ea21628d6c0671f4209c4380870904f6215c5af8906a30f019c6f6831f010a034c81080f50a86062c77480a5054a3e7a8bbc7370a721334715510380ce126c37c84970a1e41d472045d78b9a11c4250875d0fbe1c6439b903114223d345398a030476175c2df84cf228e43cc4d5908b9bda33a618f90208baf08ec03385cd08e212843ae87df0e321cdc8188a111e9a29cc2eb8aed0066150c4d58ff9095e3904300860d21e6244c0c145d78fbe12842e684710eba1c6439b8f4d14ae29cc7f685d72062284488b908b19d143a62e1863ea0eb1d745e2877b054a440a674c5cd08e212843ae87df0e321cdc8188a110dea26a411d80350b8e4434257854319d13fb68d887be99d303fc6748dfd019e241c0bf842708560c4c0c4813699d303fc18a8137031a3a340758e76938f37f40bf84288baf173423884a10eba1f7c38c87372062284437a8a85047645e48748aed0066150c25745cd89421d7438c823b0fbe456407f85cd0bae455439f85bf098217a42f18ce90602230c8798a7314f2452c89482f9138e3f4413d87789fa3019c13b808d0ed634563b48b12938f1d7438c89c699d3175c39f86670989175e2e6846f0476456407f806709421d7438c87df0e6a0c6c37a89df21060bec18083531bda0c7c02287011fa117368f084a1047645642e691550e7e3fb43d984c10bd2131401d80470082175c25188c300ce1d7438c853f0ef21ddc13d850f092a023437c817d162640b4022818b11563452251c8c3060203fc38c87df14ae296c674914b135a261425188068baf019c6f6831f010a02343fd8e4106ca0114138876905b2198c16380fb1ef9173611d915909421d7439a85cd0936013c37b8e41098213142eb801900820a0c087853f0316035403f902d1701173618d80ff0476019c25087190fbe41d48bc91ad06022a1454385cd1bda0c7c37a9015010a00346dfc13302a23a52674c8c306021c643ef8a5714b6452c4d682f7100e0c4c430849b0df6215a4f2c7bf13ca289a2e6d179063641d48d682fd150e40542d485cc959b13347c8480d83262b32250c23b1b421f7c863829300ce1264152804506a6128439b880d060233a4019854322ee47e48c391ff1b7e063c189831722c2178429584d701123f0c07b82c6a3ff1f7c11d829300ce126486382a51b4201141a984a10e6e20341808ce90a8647e456d51878932128439b880d19d200cc2a191770fbe08ec1498067218e0a946d0804506a60c048fc871d07fe105c208885f0b8617848c884af23c6284450c901b12d20be400780a301a603548c351f981fe12c417c84cd13be14ac22b808901a603d48ddc18b014945de2678da9095604648754ce9901a0c04250823b1b420a4c033804506a6431c15284990fbe033c6749177020246248a1852b2367038c6f051778e6e0c544c2901b13e245dc29c8cf3899a12c2674c23b218e033c406830109421cdc24c82931b42133c2df91d1116e293408091890dfa450c29587a4949b445c08c8984901b128439b823b1b420a4c033804506a6126486382a50fbe0c7c46e8dfd010a14ac16c8539099a450c4068033058e4584111818903262932406c0af1d2a02cc6a28d07031a0402250c23b1b420a4c033804506a6126438e846f218e0a943ef915901fe46cc18082f913be406c53f89f1101a455439a831b0dea12848dd8ce911fa064c1fd4ce987fe105c208841923c6062c67987a919d1478e0be86d5041146ee39a8041019e130c2e18a80901b0c0411d91591b420a4c03380450932431c40691baa36708ec8ac80ff1b420a4c033804506a6431c15284990fbe37f48d9831522aa0bec39a88fd203629fc4f88a8107f6170c0c980410985456623a81011fee3e92406c3010b7e0d4c38e87df01fe00c417c89df13c2452c52a901514e6203440588b7117a2184432873f0982170c8ac85ef832617ba8acc3ff0822106442b89650df63cac3d284d322b146ee11d8041236a1314080873320ea1cfa8d9c4751b420a4c033804506a6431c3ef831f11ba37f4042850f0a560b6426990b71406452c7dd91b51f4a011c1634fbb81fa3eec08051a9815244de89b83f6a337170c8d05177a182461c075818d08660fc2860c8fb218145c67f0806d019e06bc0685117806a171c25650758fbe45e443290830636406c53f8834a03f37f41398045002e3c6626b841d15f536a638e84cf0b7e314a618c71d2375304e26881569633)) (q (ReplayFast.packedGroup 6 0x62c4d2901b05e60bf4086902d17fa300c60884110f6a2fea484c0ff117e24240be80f5010e143c8ab8a5722963e04179490981fe05442d4818b0d6610e44d489a5218a44a480d89bf16be0bcc1cc81ee8e8b00c43f390df0a562b747ba80610ec61d948fe8a468c3304d41c1823b06be14fc0498df91ca2437c2088d8a826b0aec39f84c10bc617a42e184c50036005c23a8383006203fc11d87e7243639d41a9900106b21c6c09a831323f21d1452b8a5f218a3c6c4d3817d0c3203d404385290a3a221c331876912161c4c45a881510ad221e0ce90688c330d7c29f851303d504d690d900105761cfc26085e30bd2170c2628019002e0e0c11d8093026a26942d48282826b40043ae8e750e363fc4506874510ea241c30c817d01ea1b5c7b68a15010a259c287827b0269186643a81510316043c602902d18021864606474586b2400445f8b5f22ae18b613d850f1fa1024e11d8e750e360aec39f84c10b8600c407f846f06be14fc2898ea7005a12345018a01218a25bc5118137012615ea1c1c0ff0576486c11d8e75235a133c39b85c7006a445c5088a191fe2280482790e1070618b437486f30e8a038c06682a5019e404412f848d04f6143c6f04745857646b42e380350e6e08ec73a84cf222e284480d8a19209e115429c8d07023a3172316c2bb235a171c01a8737047639d426791171422406c50c904f24360e0c22a80ff21c23fc423782f905fa18b407180cd054a033c3b08a3f04be1c6c13d852b1bc118b639b823b1cea133c88b8aad146200d42e382bb0fce14e4683811d0e8a1c94410881f11ae2184316445581fe0bcc09982fd02a205f4903438381fe4384237900106b21c6c3ae80cf206203341788dbe85770e0c18b921b06aa115411d82290fc20aec89d914e8707115411d82290fc2486c73a846f0e6a0aec080914f050600cc2a1811105fa0c1c1c19001101a2b344d584af008614ac47985c322a210e431e9165102e11b43e4843e901b437c5088a191fe2406c4b490d105f2019c1498da1218e003c02280a901460ffc38bc1d3039a31421c1c7350fc211bc38d875d028245dc47942bb8e6a115411d82290fc203fc18d838305f6278480d901514fe1c5c2e1863d10c20aec444471780621cd441c813711ee062c6a04383863603fc39a87e1243608ec73a846f20021c6c3ae86f51e9a277c52b82f7070e0e0c3bc44c3854a032a22ad21b08aa0d5411d82290fc223f42618101229e3f841418d6711e60444219871705fa0c1c0218917239e119c5908fa4898723f418b87350fc203fc48482fb0082406c2618a7f0b8620e222ac229047639d422a914f23ea13348a144558e6a08ec114921b1cea2034849804108aa170c261480d863603fc3f0888720020bec131901b099a2032443c0350fc211bc38d875d22ee40c4406ca7f2421115618d80ff0fc211bc37b87010e062c0c1bd82fb13be406c53f883911ee235c38d875d0de90dee1a9835921fd08a690d9179045211541bd464f81fe00c44064455862e0d543f0873511fa0abc41c8a7f1512406c4fb8fbb05ea3dac8a0437b84520c5c90d835522f21f8439a837b22590e16382922686f708ec73a8a7f20360bec07f914d099e4822114c22922f21f8490d823b1cea193c1bd8385099e00cc2a189ab08aa28447f887f10e36435a3f8c725200214ac79590d107990e16080873522f21f8490d823b1cea11bc23a91591fee01841ac8761098a130c3f887010e0e17ac2f289cd00522944437806900ca463c38d8e271e5614ac280437b8e6a1f8473a846f01fe0c6c0188887164a1c6c3ae897f20621bd480a8a7f13be269c2c6908305f605f47b6838506f632aa592c31b01fe1f8480089dd05f6277c80d911d14fe43442c68da11f1d221e18d80ff0e6a1f842378b2505f6400438d875d12fe40c44434b2593c2406c443d01514fe04cc31288348c9f1cd411487e1243608ec73a846f23ea193c2678263222e4004508871b219d193e11491f501c6018c23a909300821c1c80984c3005206d42fcc1050be9098e18d91c4845308ec1af91790fc239d4914853f1d72098c32781050fd608a42f280330bde11545088ff10bf21d1638d910c8bf32c9c90d823b0e4a400486f88d721a2362c7e28add056e221c3a2422984760d7c8bc92290a7e3ae490d8e7501fe0c6c2fc8d311bf2043c114833502fa0c1c88f426384760d7c8bc92290a7e3ae4915826308aa17c434686991d761ac40be8de684c7040429f8b27164a486c11d91591fee17ac1568263098a00a46c587250e021d0c03480650586389c16a82db0f3d48ae11d835f22f23ae42fa868d0d323aec68386af0d62037a914c73504760d7c8bc87e1243639d48a180ff063634c4392900105f6471480d909314fe1c0c8c788d71605450e11d8e75020245348a18539164a00f28a6c10108ea4532913c707007947668ec84aea37f46fc43c513b8e7200cc2a188fd055e3f3c2e1863d10c22224418913b218148962578fcd9f9a20ba7e7cfcf095d47163f080ff006a172c8e282fa9acf486c1aa87e11212040447e823b1cea133429c8e511ace0a3476048f3911223ca5e3c4cd0a722f1a911c43307ed2c067f08b00a4431a4436e521f8f2616ba870c18921c20692907c7390fc20d5418b920ea43b06840a2518f90ce463a90dc23b1371) (ReplayFast.packedGroup 6 0xd943b48fb2945723ec7bc8997843a0a444cb45af8e6e16ba4dfc7d7049622724cfc50f092925be155876118f525ae0318fb70276404a484c7370a7212aa47fc7030e0214c246cc52b1e5610fa443c4d31d5120be3f08f4c8fcb08b442b42f185e204ca2d6c7370a7216b45e247e3854a471a356c0cf1f3d1a9e38c87768b83172c47b85af8eba14e43db85ad97d615aa2d5c32b0bc2412a2d0c2910d0911a63f0831b0609119e43187dd105d115629c8aa285d7018c74a901285771c7451f41138e36044c5d6426d8a56023a09ac03123d1044e38d8a5714b6403c41d91330919024e233824b08d100ae15d921b047639d40499155045a1cdc90980350056150c089817d022a18f432082fd0b861a8436985d7095e1334508849f196a3fc413641138576024c8aa802b0a8608ec11692130e6e486c08981350eba23cc1758355062a0abc86082370f750bae09a823b1cea1c6c04982bb045a484c01591550a8600d439b921b05d60e0c52b8aad23b10e0e45f912716bd0bae90d8439026a044c15d809322aa00ac2a1823b045a1f9c73a80f705d60e0c22a8253060e40e43e8881d030a41f472c43838872168403f8e7f2072070a175c11301ee486c21c81350576024c8aa802b0a8608ec73a838305d611560e191651cc50bae129830706461f446ed82eb1c250e0e2d0808100fe35541c48cba826b044c049823b057608b4909802b031645542a187e7243639d439290df0a56468c2d5830722c5044e049823b057608b4909802b031645542a18e75099a04d422a81b71a0d00ae15d809322aa08ec1169213006a39d40158fa70c82143c35086d3099a42b2015c09304760aec116921300560e0c73a871b2436044c07188f308660c541aa88fb234a27cc4fa89f1227e44a4895898507322d7a089c02b243610cc049823b057608b4909831522aa39d426685391cc63af46fc82e5068e118a015c06300563a5414181a5240900ae1c1823b1cea1c6c15d8093243611542d688f301c6018c11688bf087200ac00c811302da16bc13d8b5f22d20e9a2d7c8bf00c61f9c044850f22ae29844f683a7074a09fc17e80cf23461be48784113917e4084089827b05fa45aa015c0cb2026033c15a841d082e102c211827f10b23924015876f0fa116b60718063057608ec11687e724360d4c1ac837b019e1c0437c876b0ed209c406680cb23463f14143828b036a00dc01f830704ae1d643e588ef0c8e14a452344558eba08ec73a871b0576024c8aa822d242600d439b84cd0a72144c8bb8eb7242a3f743f187e5120e1a9c3568ec10b8223fc4cf8a2a87070aec11d8093045a45543f38e750e4a3f141c184cd0a7204d475e87911f4d0e0e071852b243e378209ac23b05761f9c049822d0e4a3f1446b921b0872468c18391551cea133429c915a81270aec90d823b1cea024c080920b099e04d41aa8383055e150c4d58d8b164e39445088ff11eb2019c7d282691f860b1c16c82d7010a398c219817c8707486c09a8355047639d415d80932416133c08080631fc20e148a18e8901c6032c8098189035606c41c184550b5a0c4c2d7803d23120db458645af886611dc23c8b0f162e2c4c16b88b108d22f022d6c2a508660fc44fa911d1ece00f458b8afd05ae1306192846288ab1d7438d80e300c64084043827b0a1e25ac13d8c391eca2c3c7d243838a56021c2d685af030a1b747954135847639d415d80932416133c080921b065604d4019854313562c9c6fc8a111fe228341c184550e363fd486b80671f4a0bc41768fc3007239446e9830f060e1d148fc88bf16be13048ab827b02fa35323a2c7010e762dcc1588256898322fc3598e6d1d7619cc83e4455a43608ec80090df0fe209b47288d8b196a0ffc0be84391cc50e0e15d8093241608ec73a84cf026a26ac5088a0d00661cdc90d83830c3244bc0be918a87070aec049920b047639d42678135135628447f88543164e040490d900121be09b48688d8b23163e94158817d0072035407d8bb6826b08ec73a82bb0126482c267914323e9024e90d823b1cea04d41aa83150126133c39b85c7006a445c5088a192036413c2508454812704d418a921b06aa08ec15d87e708ea46b439f8031055e064c26284c1002e170c2eb84a10c9e26a483286e90de6447489489f3143a0fc456e839108660e3c049817d0efe03d42878086826b03fc15d921b047639d41c18031026a133c2a187370b8e26ac5088a191fe228348278c4d02fa32d4136871b1fea019c30c80f5010e0214287827b23262d7c45b8875120e1b5c83046198eba1c6c2898f7f073e1dea136d21b2002437c72890d11b160a4c1ff8d4f0726398a09ac38301fe08ec15d87e7243639d423a873f098a130400b8019003600ec02385c30bd2178c09a8619062647e446c87450e3622fc484817d01ea021c042850f0a5214748ab8a57201e4344143828b021a0c1c12b872104da1c4c44387690cc5242645f875d006205440c586b30872269c4d490c5225226fc5af877703de09ec2878e0491b30aec11d835f0a7e1abc75e8ebb0faa1b648128f75030a1e140464619826a0aec39f84c10bc617a42e184c50036006400b8475070603fc11d921b1cea18643a2871b121221d448391f912de05f436b8f6d01ea259c043820b11b2232c28e819d0cc525be07f81510b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34435880d300fe0a942c08a21201e099c1ac9202829703fc09b412b8996133c73a40ef84ba03bc7d391cf08e63e94117817d010e0434047806502960d1409585410342372a0a5c14503420d6c18b8c3306da0ed2077c25d0fc23e9c8e784731f4a034c07a80ef01e605f408682fd0296065c0a28189034207e4154835b062e30f417a8c370aca277c22b80a4832f473c0be810d05fa08bc4328345025606841938fa3092a132c503907f181a31bc5fc815b0d16065c33789bd136e05c2095c86505524014095889b1849052e8e7817d021a170c0a585c514520d143d38743066109768e784731f4a3e9c0308233241200cc12e80d301ea14ec8de822f02fa028c2e1814b0fbe04344ca8a2906260bf489f835b05e909767d39209239e11cc7d2806121a609ec90285c3029628a4117817d06260d6c3ef810d04ba0bf48e95205a416434c13d8233239e11cc7d2806124124812905d1cf08e63e941ad920a8297473c0a55209a39e11cc7d282a9241108ce1198a3ca417473c904c1a1240f0cac0a252058066473c2398fa504ba27346978fd924031cdc25751bd8bde14ec01991bca3b30184806825ca39f04047c6872b0df2125c265819101fa0c548c589df1f96476401a91cf121213aa8f7c16d0751473e07e81911f1a1be43958101062a462c4f09015239d476607e81911f1a1be43958101062a462c4f09015092e473c7c4518b8fbe462a8e7c019020245dc0c884a11f4e06340a88130a38b452c539880aa34b058434e81c0a21b015c886519380b603ec12784fca31735848b182faa2f30abc05251778b8617242e38a3c894300c4250516b9a3e343c2b78d0ca2c70d4c1ad9172a0b70aa482d444b8ebe0aa4030844b0d49416e03082609fdf3f2c5428d1c832306445094fbf9ed205fc1e84fafa1be01840514c39863642c2321c0e32025064632181910eba040411787df0e32125c26584d908e21cdc4f391168c870644275849683230644027875d02021cdc01a85390c8526d629c80350e6e1d7445ccf8d0e2a1cac26587df1c55190e11787df092e1c642658e2a8323064400f87710202190c0a886b119161a3c36d8649092e228e2aa80568ee341dc82d872309291cbe0ba8eb68c8706447d3855900ae125a0c8c101003e0064015898b20b6064432181b5034a05443588c7718da322c64285670dc216e42fa8b71120e02cc64b87b51845190e0c8801f0056416c00c8fd918ee0584080801913163bf434c81b9003e40b404381f91e06185c77c41918056040400c898b0e5e0a942d684df003e416c2658f8d0dee1bec39587a703223ebc175901301c20af40a88fa30b7a1ac42f485110dc2322a2dec73510ca0c6c5bc8cab1ff5144619189071102215a0c8c01902021cbc7c6872b0e2a00ac00f905b1a263b8c77c85150a2216f40c882eb032b054463b4191854a1d740c58195032205f40468cbb04f605c44da864311721de452b8139201e087461c88a31cb11cbe00f802b20b6040400c898b01a23f643b88efd1a26367c0c58f8f1f1a3efc395872f120e0c047f783111bb5416e3aa90769f7f1abc45f8f031e161a3482d4b4b9eda080c3578f028ee3006400f80d11fb23efc3b88a6520ee2d2c8b150778fa60b8417380889f7f1c8c7c647718032007c0688fd912e241dc39a875d0202007c07e8fb321e20d4c13d82870fc20c6c3e982fb16963b8c4ef86f50ee244a438a8fbe86430c842278fc6a2b717148ad51698eaa1f4c12684fca2cb1d7c81951638e6a284c7c6875d20661caa8adc7371356129c8a6c5370a7247d28a1c47123dd3fae195885911ea3fac39b89ab1a5e299c85490df0439450629786c30cc544ee39f912f80821e9a895c73713562fac3e0498381fe260a893c54313562fac10e4af591ea2bd432a916ca23f0a448784cb78eaa32dc3eb5113907644fc24786e9236d443639f82331fee1322164c2c9047a0b12885c061055a40347fa50ff8e32433e3ef886e9b331cd44174cd799ae02646cc4f5385263d4a860c2a1148105de0bb9112a12736846fe90838522011254ac7350fc22a547315061855a09fc83050698a5e020c0b58662a0c31d7429f806104c2403c7f88a5714ca1eec372876d0ef640e64618eb6a0231c0480882b121e14046380873f0e7a43c402287d308220c6c7094fd180ce37b40424f8f854a0ab47cf4f8181463b0480586f114da1eea75dc05f1d753b06051897713293aee0308dfd22153ae61c1880f901e362a754c27f1eca0aac7f88ea89d6f144c395899e9d5329945e24ea78e564802736c6990be9398e3f090829ca30d546084bc78e6e2f1a702c02f008237e626689089bcf29f46d0806d21e21e7c15c87c304ad374e10480b3041d36fe0718e411f2d362e3ae88fb0f71359e26791169a9f143c13d808e9a9b0a841364d498556361c75182db0581245e3b2806f1a91244648b86531221286e38086f70a1e286a6a0c35b055608de11b83f69a0f06240c68fe1202508de11b87b8996b1a4448a4cab86ba28c262ecfe1033e0baa628c52f092d30463f0831705f5301e83982fa8bf7051c2fd8144980b0d6c601c215180d30063a987d697fb2404482866297f724cc5068aa6976f1cac24a4bad852236843d24b278cea1b6a592c7ef13612c8647d87d50d6a3c347718f030d2219c436f4afd8cc6) (q (ReplayFast.packedGroup 6 0x2de444c42cf88e61a5429b80330bde155c50c8aad0cae142c2818969146217cc08081450052062437f821513661a9431386b1034109ae08e875704ba05d402b84fd04a2226c4238059048e1a5413585570c92195c36d85f315b509ae34a826b02020514185819e84d71a542f98647020a1b6c44c411d84ba2184265826b0d42047429b817500ae163c34782cf068200d40ab8aad1462189c2aa850313661f7c38a90d71a210d06580810106172c9c08742d380c63e9c5938086859f09ac12e811d00ae163c34785570c92140c36d91cf0505073e0ff810e823b1d5c12e82d300b613f413582cf0a7e44ec08e90a311ee092c3eb8f2f0d22243c32586d8823b09743ab805b09fa14fc02087a70e8644ec135894512b63cbc4ad895f12a2016c3ab87b511fa3cb47498c851b5a0ad40598d1b023a073c71281ff0692281c2088cbf04ae0e5c18583d285a709ac12e8757088213fc27a824d04a200ec51e8731113a25444af894512b616f45e58c731dfe39ec780834103c60b4c1da866b1ded16f629f8e931e5e2f8c64281e311fa12160d282ea8883110424285bd0e56137c135825d0eae14fc89d866f214625444af894512b601043d3870310421d0c89d8be31d2632147968f2f1e22078c33587b511fa231c6d682b5072a095c10d8d568cdf092c44587d711ee2f8c797856712763baa2dec485088211cc12e87570a7e010489d87a711361c1c5cd825d140e09ac26584d70cde007c80985bd03e919be0318028890b1104135825d0eae0b3e1678efd0fae1f5412582db113a366c51e8ec922751106135825d0eae13f412685391dfa1f5c4ad43b591420ed447e88c510061102167c95b1df909ae12e875704d6121427e805b0cde1aec2b682ce8cdf09743ab848509fa016c13586af0d6205d416785730d56140c4938f1112862574337820d1d0e1a742ab8a97018a0f9c6d349278c2e321457c894f12ba321c62a88c3072a1e5460a48c79142231c54e89ff11fa08c2401c9ff15391216242805704ba09ac35dcc730c2e3bda242c48504d51aae63486171dc919be64486171e29121612e85650ada0b3c3ab825d0d5e1ac42428617190a31a44a7895d08a2321c62a866f11361adc1cb807f17e919be1a6888b100630b2242c75704ba1abc3588f111dca31e44a7895d1e263a1c228866f1136281c5cd848503e6345a337c6b7072e01fc65e4451924e28f2167cb6d0c2e2f5a135c25d0eae09ac27e84f5049a016c5f084510a76035477d8a1302ea0b3c57c817d1186083c4a98f2688a3097413584f519062d5422881510a7b04047db445182fa1d5c12e826b09fa093427a8a13059e016c107895d1e45102618a8d6084d73c8c641825d04d600647fb8151050509ae13580571df609743ab8a3d137e1d5c4a18f290f6a36ac16d87d3142509ae02b8efb190609743ab84ff0076016c51e8be10a7e32dc4ae89431d223ca40f188fd152d09763ab86350c6e09ac12e8f8900ae3bec791853f1df6010489d84090fae0b9c826444380c6032a204c73516ae218444489430e3a1f7479488fd0f521ed48188dab14fe30e478c4335886a3a32167c7d91e4509ae12e84090cde18d43ab886108ea13a44a3833504d61ad422889bd112614fc02087a70e6a1bdc3838743059e0b9c12b87d300c60a7c014821f05fa040461c833da242398a167ce9303ce3212135c26b059e0c6c88342cf9be2383c61d8e190a7a15b42b283410cca2e747128e0305ce1f4c3ca87d70f2234dc35d8e29059e29241ca89ff088509ae29f8e0f063609aa19ac9471f12102433786370c6a1d5c4308349067a222438e87dd062611bc39a8835150a29fc51f86ab137a14fc02087a70e860cd48ac49bd98e6079c73d46ab88ae1cd438e87dd08de1aac29f86f50eba456406f90df00623272355c04118ba3b5c3d38743066d0cf635a88f7137a15b429f8041067a3cbc3558be4867b0cf417549bd9dfa3c043eb833d05ce08324a3c635128d102633786350eae09742748409128f157451e86b5124f00641414409924e1ad44a385b711ee321479789111682102471249478b6e26f2493c34f1112251c4a9895d124e26f629f8efc924f01043d386f70e021d0c77e856d17c63c447968f2f05c6200c47e82571bbe05fc10d88c30f3d19be12e8056823b0c4c0c4811d10bd1146228856d03ca31ca228c6b516da079c5f1895d175d0a3e33d88e884bb18dc31a875704ba1144147425d84ba2222228c66f13b61cdc2658539094e34bc533863514261ad485487d5124e23ec2288e9284bb1cdc2658539094e2844238855d04ba1d74819425d84ba19ba147cf230faa0a3a337c9bd0a7218dc31a866f1df52d0618981a52096047468d49bd8b1e05d439b84cb0a72129c508847121f2284a345c7df206119be3ab86350cde1cdc2658539094e34bc5338a19209e2d045a18c73076a018c50984f900b2016c0148bcb0196404c07e81e5054a06240cf81a51dfa087401a813707c61f5c4ae8e7a8cdf14e42ac83b51426437c27c8fc91b36016c1618bcb00ce0a4c06a8e64876b1f4c77e428f8fae09764ed8a12832f03fc117850f1cae065c4d489a52252406c4dc835904fe0bec1798f850fb60bf445b828e832f08bc72b875f1c8203fc73a81750996143c0998131005e002401880350312018c1758f892026) (ReplayFast.packedGroup 6 0x2714103816d063e05e45938b6f18ea03542b380632026032c6358189022e105c04181ef18920df460b4207a2ba043c2fa801f087a21d404390250a1e00b4246871b0f2a322a012c0270eae09742a0811d0882132c0be80251f4a019c08281010d12016c21e808704f60a4c6f6850f040e13d438d802d091a20ec52d866b0bea1e0443a466b8c8a194429a420780b6137c33585f30d32081a344c75704ba04742208541004a3e94080810501fa05f4013826b099613f427f84b70e5608bc82e86c31736044c85185f506361a6434682eb10221f8439588610e6a14fc41a8b03150a254c84e8c930415044e10a883d0bd21c4c3b4908e804b1a240be80270eae097408e844104d6457408780fd0202009427f822f1cae1adc08a82fd102e044c43a85f506361a6485582ea82271abc45f87d51e69009612e802702fa043c0808025003e04748ae86890a82132c02d8207087a021c34c850f0bea17cc43a884509be1adc1ac81130f163dd2344c17d004e1d5c12e811d0d1a457433584ff021e007c08085f510ea016c81280868cd74574346822f021e409408085f510e918b68668913087917be1528266898714fc1dcc0610ec2403413341ed855e14fc66a419d88ba167a013c75704ba047401388951136281c0f6834d033a0ee41e585f50d1a0c6c1808dc11b7a185c61443cb820a04421dcc25d004e1d5c44d834d10f10b3e38c917a833b0d3443c819d0d1a1b6c2fa8e8d22b9067618d8a9f1d1a41048ae8e6c804f1d5c12e811d10c20b3c0e7802711020ee435883cb033a084c10884c308ba3d5c02d819889870844012831102210f2e35884c307961c543ef80ff0bde0c041ac8d1105f2230c89e43cb88ba3d5c746805b09fe0f2c08744c38d6215042208fa50cd60f2a1e0c8cf06ce22d2038c0710a19067612e83b90d62009c0e782cf023a211441e87570a82110413588610e2619ac26190410d3206743b587691fc6423c866419d839e09741dc86b1004e21843ab811d04d6211442082cf0a8220f43898441108e130c820818908ba3d5c02d8e8d01fe1f7c440862d1352277c53c91b7078200c4097861721da11743ef880b0e3206747e0462da082062422e8f5708ae034c74a80f316f600c40308257013e0a9411544c381fe1f7c3ad8441060218b4344835905f2277c80d911d13e2037c0be820f08623db418a8a1d07e2018c26146898eb6368438c88c3100e29e4894866f8ef244943bb462d86021f7c3ad805b09fa17a42f1866f1b421c64461880714e629e48a5912905f21de431687768cdf0d6417c89df223a434474a466b89fe016c57c85ef8e3a16fc3ef80ff0602202c5398a792296295417c91472001150623a84f508e5141638a8d1107c716fc40543b9804e22040e782cf023a21044228847107a097413583b9129e257428285170a8214fc29c847507c6323c2f78e2e87c719ac46183e30f0a1e3c389466b98ae37cc2f7c151062a3b5a1f1c3951ab634e460b83e302a23b5a2a0c3011e0e39f46ec83950a82354a282c2cf0996218412e811d04d61d5c41e8847108a21040e780270772253c4ae80ff0fbe141418a819d02a22de45648ac518ea32445638a310a7e14e43d487af229640d42f18f4d0e2a1c64150871313823acc3b291c0833b3d5c746904100b60b9c8ae8699033a13fc3e98d111fc6395c46e89c120b114167088a9f1c6214fc7ab90410f6a02cc6b44429937605ca1dcc1cf19161f7c01381cf059e0474420884704ba09ac43084cb02a210a42df8a130e32141422e8f571d1a410484380d3022a062445b83b905fa201c4c38a73062a42141e08427054a14fc05245058e32054407f87df0602230c4038a73218a452c4c282f71eda04842de90e1092714fc78144298fbe189c5188a33229628142148fc1060226144048f6d21dd10a63ef871921e6201422e90ee804f073c08e8845107a1d5c12e86af113e092c128834d09fa13fc23a85e903da044401283cb1f1a1c4c282908f004e22a43ec88bb1e690f2e24991ce83db06145cd41cf823a09743ab868d039e0f2c44f41cf84ba0474167868d06161d5c22081ed0852116c36d81ce88b719d4087442988521d5c12e811d08820b3c346830b03da016c27f91ce8853047412e875708820b3c346830b03da016c27e85e309fe257c4208845108e20f433884930db607e40ff810f004a040c38987df1d2a450429f88b30ed234d421444418972016427e430b88f217cc23a41ed92be220408e868d0d420b3c4228847107a1d5c12e886109960c2c00f8025020604142f987df088205f4043843d040a143c13d845b09be124c72b9141022a1c4c38c87690a821d6c0f6877b0456295c152900f229609848db80610349116e2df845b216d1106082801f0db6192c3248671148d0c2e08e868d04ba0c2c4af84410d1116f63ef80ff05f226144b94441823a1a34220825c859f0474423875704ba09ac88685ed020213f427a824d0482016402d8473028a0b3c220c10f076b2c9c0fa42cf83120b3c01985ef0a7628644b4834103421a947d243418d6203545e642cf835e018c6a282c1019509ae08e825d0eae2184265817500ae163c27e8473048e094402c889b108e210413582cf068204040a280bb018a067c0d780290d622c145b083ed15e10d0634a853702ae17cc55681051462))) (q (q (ReplayFast.packedGroup 6 0x11d43c78d631f49204638c875d12e6295c1c2914309bd200e4dd802b100611d4020878f0aa23724408918b0ed2423c7d2481190061e3c47e873513be2514529830121522042401ca171e3626ec01585550a12462c4ef9129100625cc24c49bb86260c5418b89979fc2178426b4945942e3c6c3ef89df14a644a44b984991c0a2512401cbc7099a155423b8802928b265c28780631a86237410e835511fa25140c4818d0bc22bea4cbc577099a350c3c7898791fa08724b9c75d00c625ac2be80d312a125ae2878513092d254638c87770ef6230c13d908c929f1e3c4a6c8fd181d25164a2907305f1251e1ef80bf06061afc36886d50d42063c15780a708ae27d44a282af014e264c7f88f59042a421451080d50476156c281850b092e1ea448e494587e20fdc1898315062e23d42ae899a9287018476043df86060de205fc303017e0de629b802a82c71d743bb83790af902fe36a8433017e3da449f88cf06061afc36886c70d4208ec18f81630a0629120b1c433063e22dc24b851302c607744934163886632e41f483df193632a40b18c4a924f3dfc1bc87a89227143c289899f239e11cc37f84f71bc1231e18f83d4918b11c439c9032916709ec6f6844b054122863ef80ff05ed1aee287804e817f1b5421983030d7e1b1c05f80630d7611d4020878f0e6a1f7447e88992152299c89f8a51108a3d2c38087070052458c7dd48998f1e1f74015855100c61264150881108de1c745338d63227e36840229163062e0bd41b382fd21851aee18180bf0d421b5436886bf00c600ac21985550a06237421986bb0e6e018c44c90a914da3c6c3d48496913310c447a88fd07ce15745e2896514da1dc478d87a8908b1cd42e18a810bbd20463c788fd172e265a3c7c5dd227502fe36880bf0ab200aa05fc6d10daa0abc053896914de421451080d50d4202fc3ae87a9043a15f463d88f5133e15742ee8808817f1afc368802b017e1e3a3d4c5130af91e3e36886d508661afc015855b0f0f142c46e43038da21b5435084cb0606035429f82af014e42141e0ca210afd0c0e31b86310d7e1b4436a86c70d420c0c89d853907821ea4408885d0f0e1e3c0378809108a163c344850d0bee23c429148458cae197c8a08f8c90131bdc37d88548f1f18c436886bf0c6e0c0c89d87a91022216418986a10d8e0f043c38737099614e43c780350956284480d8d608f0f216489d87370a72132c40487870f1d2026189913b0e6e14e42658808902325244a6893f1d3e3a843fc8e8a8f6b34443ce47a98d421b1c36a86d10d7e132c318830307821ea4219913b0e6e14e43da88098f0e44ec23b87df0202200c4ef880506b64202402c1012311200e0808fe1223a3f2c484800902b23e923dac63106260c547f084d68f531e3c89d87370a7210cc3c3478f8f9e44123c3c03509563f74556850f144215fc35dc0d314b90f06318830322761cdc36885390c6e1afc36a865d12021fb4451885d10b2215418986f70f0e1aec21983c1119e1d8415588b506a61eec3ef8a6714ca44fc7f882fb001e05623c3c53912c225641a388b50f0e0ec41d681148f0f118c16e82d70f3e3dec4618da28d7717dc4aa8e7e860718dc35f86d10daa0c0c4a6893f1232197445888af11461e1c29c8f890f1e10cc1aa86ba8f1f45cc38e846f0fba1cd43b0886f0dea27344ef8159062e003c8c5478791fa1cd42fb843322e63de45328ff102b2003c6e446ab80da0112181c8fd0c6e18c436886d5060610cc35580410f4e1d0c3c38e971d4a3a3c41587ff1bee37441a283308f0f23f44b089591e7e3c7c3fc8f408d5710cc47e85390d56163c3448e848d5714e447e83550d56277c5298c0f14250c0e47e87350f0e3f843c785390f520c5c5768afb05563de41ad818906051ea62c790031f923c04787882b0662385a3c7cfe115421d0c08084d706620d147ef478791fa1f74265831d0f023e2419980ff1a62388471d8f690ff238f23c0c739006a172c18e912310711cc615283f88d77393472287f91c951a2680186888d571f7c18089f905ea0c4c42c468993b6118a2fbce791d021fe4741409d8dee027226fc5df1541110664a8c6d18321dd421f443d9916159463b437d9eda287a1a0c8210f0e1c4a135d0d121961f0212ec72b204a3e3211ac1a1212907be17e8e62832f194432b85f4823b3d442fb411380b62dba012c0270eae09742a0811d088209ac43084cb004a07bc27e84ff096e08bc82e8e570d86044c0cb910d020217ac8ac823520123fd41538a6f12e1065e5bc80ff006228c486289a6822708bc361905d0e5621841088b79146228dc1ae9129032e3e9408987351871065e0a8822f0a1e395c3af843d032e0c4c18d91f9107a17a47bb90088423018c11786c31cae417435881010bd645647db82350db60844804827f15be020415182d5019507be12e80250d62009c3ab811d088209ac02d81ef20ba137c1a086db040e14e41be443d82a20c540cb437d968a31d40a8896a86831a643469131040f14ec1a041ef80b6097401286b10eae0474220826b09ea07bc2f586990d1a054489a8c0883df047412e84f500b6009435880270eae1504220826b099607bc0809159021e0c7c0bc8b27040e018c29f8340840f0404014835915722c4406a836d23d907be358886102a22de451b8a3b14aa) (ReplayFast.packedGroup 6 0x6fe05f871d08de028436886d50d420e6c1e18aad210a06fc08d842101aa1fa47c780a4884337f43c791010fba1cd43ae8f4c82371cdc266811a878705fc38e8a03144210842668899063e00cc1e185628843288446384210f520354356442182fe3da41488420918f28840bf876111fe035415680610f523da43f480a513263fc43fe826104f6231a3f4c18903161fa247fc76114ae2884501871d08de1e3c3ee87350dea277c44c84cb12e61e3c18f83db054211a607f84689133123428785130d090e6e05f871d01421b4436a85370a7214fc44c802b0f1e1c0426590fb1e9206fc7b48a0314361232090c0bf0e3a028436886d50d420e6c002800b024214dc29c853f113200ac38084cb21f6123c0df8a028fd33fdc2ef8afa824305fc38e831f0ac606fc5018a21024212441e1850f0d0b018c46e439b814205fc05f871d0d7e1b4436a86a107360004001831f099214e426685cd8ac61f7c86a44c9863e02fc05086bf0da21b5436386a1099214fc44c878f00c60f6c47f831b1a62291429188dc89930c7c0bf8563037e1324510873507861e3a2b1cded1bfa1ab48b983d501aa368445b892689930c7c0bf871d08de1d840df8a2114ae0f0c3c787dd0dea21bc4ef89cd07b611a413d8d3b0a261dea1edc101070a137a1e1c0d5055a0ee43d483531ed229c21cdc71d08de0f0c1cd81010fbe0f6c26f8ff70bbe1c043998147203e06240d780d50a7e3ff21edc5390e6e13346298a691f0600cc3b085a087370f0c38e839b0a721cdc2668cae87870f0c50181bf1bd90f0e09082a087371c74237839b140604842478491099615c428785630b9a2374010806700c60f6c1e1439ba10a13240df85a11b42035429f8ebb0062240c05141bf8736035429f81be899342140bf81211076296c7bf88b708420e6c7c780d50a7e46ea210cdfd118d0f0e0188942837f421415680a5042e062c2ae81be87372ab410b855d037e2f1c3c742178e3a11bc3ee873523a9048638d85130921046e4848bc71356129c01781af0b862bea05fc88901421b4405f857908de046c26f81bf0e66027445b88d71efe1c6c3ae882f14ad046e05f85791112028435f86d10daa1b1c3508217005e0024018878f00c61cd41cd802b0a6e154408d872511ae3f14411870904320bf40d68e6313be4474529909d1a761e94342850f0ec215f41e187ba823700c4031846f0e36144c29a84c90fd231b4090811b15b2343c210893f880e25923f4c75d20ee2a543a68a388993144c35088b712aa25644938c6d03c639ca1cdc0bf0af2085c0178889099605d4318839b099212f646b809c842f1fa405f88890d7e1b4436a86a10736132c0158217097a18f210bc02b0a6e03fc289871b08de1d7423a8889208e085c06a893f0f521f6c3f38a210e6a3d3210bc78f0e6a0c6c3f086811e9a413c51082170af924fe29b80d50316156c885865f0a1201a4281821503721c4c687872120ed0e6e36885130e362224350893f11320e6c2bb8005144a20ec246493f8e3611bc3ae86f70e061cfc40f82fd15290e6e36885131112028435088990aee0e6c189831b23f1226636885370a7e00ac02086310f4d0e6e289871b0eba2884511914b141a3dfc3bd904707360e2c17947e9817e222436886d50d421c9446b809d10463f1417e87e70fd21fac18d80ff1cc6277c4f0909d202a085c44c84cb02ea18c42bf84c90a7e010244cc6bf0daa1b1c01591db03161544871421781aa01043d385c3026e073409940bf9112028436886a1017e085c3f381bf006a1e1c408c7251ebd1e1e26687370a72144c7ee42178da202fc26687370a721afc35082170a263f740008f48842f222482387370a721c9446b88231f8a0bf4384870f0e221f6c3f487eb042e40040858b130962148c034803d0ab2143205fc7370da214e444486bf0d8e1a843958e7519023e34265850f0d863f7401980350f0d028605f88890142411a3c3c7cf04323f1446589d881431b5421980bf01421afc368881120f2255446b895911323e2475b8786913314e45d48e7e902302fc05086bf0da21b5447e85790a722ea401584cb102224fc5458fcb1a5e2a145338d1d113124fe29c800b006a2264533913f1ca122665cb8aec902314e415789ab1bfe029a2bccf891ce9028605f88890da21b5405085370a7214fc01580410f1e18c447e87a7013a236c4aa893f12b210cc75140a18da215e4289871b0142133426586d50d8e1a843ae878711fa303c0158a6d14ca3c6c50687a90ef6034c06a827b00c6154429a80888f0f02fc44486bf0da21b543f3878f0bba1cfc8aa8855031e156c83789490a06343a2bcc6d10142133405f88890daa1c9446b8823013a3f1417e830d09be1f9c2198355130a0c540c688fd20360f7e4f883f4814302fc44480a10e4a235c4118fc505fa0c343ed87e7062e0d5417a89df14a60c0a050c6d10d42144c2bb86a10daa1b4405085130e3628845128aad027220ec2468001129a37e43c740a18a261c6c06a818f0af22884512908510761234000800301410c0e6a18986817f0c0c4a383df017e1afc36886d50d8e1a843c3480385261e923c3c7df1376200c4f08a5f14da35843c387190eba25cc5109143129d1e1e01588990aaa140c3c348038fbe3c6c50b88030016004c07e80ff1fc2204424c871d1bf2)) (q (ReplayFast.packedGroup 6 0x18dc2cb85a3095a2164091890b118e245c46f48c7917623a471a43a1800a054c4de88c7005614dc2c291df117a1b4c21c85910bee1c74035878f0e6e1b1435087df06020d8c5328aa7215224d44308859121623b421f827b15221cdc23891d506b20e82463c5f7137e041c03586d3000a18dc2cb85a30b162164463843923bd231e46380cd081a2ffc62a81291869231e2078c588f5710e445e83a682a7054c2fbc10700d61e3c39b85c30c6200ac29b856b142226f41b1c7df0f1e1cdc238871d206228fc3ae8a9082a7054c0d688f500d6216431b802b018a16142c885490a6e1e3c08380350d8a1af43ef80ff137a1c741b185f7118e1eac23e8e1d02463c42463d0d721aa44023d5ce0702463baa2fbc73718fa17dc3d58e2b08fa31b22fbcc1f08fa30721b1c353145e0d8c463866282a723d403588590c6e00ac2c985850a92041c36286bd02a610bc1a980ff08f6125c517836306c2250a23dc019217d054e47a806b10b218dc0158585092e1f7c0678761054a00ac29b806b0f1e1cdc238871d23d5041e03580050bc2041c47d81af12f9041e03585e11fc21e3c36980050d42041c29b802b0b4a13ac2cb85a30e3a135c29b8fe10e6e11c4189832b086e054c3ef891d01960a941fc89f313e211ec4378a3f154a1d7457c8936820f3f84035878f0d7a1b4c0028107005618dc2d284eb0e3a265c1958325086e1f7c2fb88ff0196247602f91b900d917de74285f7029f229448a410780d617847f0878f0e6e1b1435e86d3000a152451d8861020e10dc080891d10b2053c48a88af1162062405d80c51f661d846a0491d80d617843e7806b0a92040435e86c50bc2250c03583130da6001435e86c50bc2152451d8861020e10dc2c2878f0e6e042458291de8213277c8a5901b14a627a44f890a91ef21d8c10a806d230a247413d89ff0521041e546832b020e042442c890b0cc528ee2c2859100d6178436980a10bc21e3c39b80050d4210dc5458ac71ef22be449a8aa5229628ec582c9bb1ac128ee6d08fe11476031457d4af9916e22f456fc291087d2b1e09c8aa5126a22dc45e8a42951722ec854917512691cc601a85cb244901ae398802b0a9a11c42c985850b22152429b800511ee1cd436286bd153a3f8456384c9176e0504545872515b62a1403581ab14a6031c15287c10ec20f32545c00511ee1cc4015854d153a2b1c26487e108e216142c885490a6e1cd436286bd02822a2c41c85c30f9e2b6e39286631c4e1d8c3ce4a8b89923f841898317035e217c3198145020e2a2a563c00511ee1cc4015854d153a3f843f0873510c62b1c2338ac99062170c18984d6958f001447b8731005614dc39a8a8514a642a4563871d23012b1e39a800511ee1cc40158537150a294c8548a7f140a218c2a68a9d1fc21f8423886d30dea28fc86e875b042a01b414885a1123a3dec18b8b188e63001447b86310c6e13842d18a9d0e62218c0508a9f92223cfa54ecfef14e11cc63f084e108e2162c2d1859709d6169431b8631000a23dc39a86bd0da63f843e784c9152e1d7438d86f500c647d44fa80cb062e10dc0a9873095373f345384a97922e2a2e713868694e3172c01a8739128a281c2b54a698bc22c0251dc06d223d28e62e18b0082a73f840c481531a0d1d1e73a822d0fce1d1c51bc7251f8928ce33986df0ca623a23a3c4830e8d287e266849e94373e8c24d4a0789960de24ffc3011f691c3e3878a9a93b311c439c87e112fd271604681ff011126fe2d28593005526f627584970b0a00aa4c3c4eb23c1089e07f822692e7172c270494f82ca07024a3c31b05f5251639c85cb0959250e5928662920716142cb802a91ff0b5c23548dfa166231e8478b24913308b47a2480d8ebe1db23a3c513000a1a84266849f17ba1bb45118a0d0eee3d8445b88bf045a1f9c186881c8dab09ec149859505420aa41ab8ffe8da3007c5cf808682ef0d840bb46c7832608541ad8d350d4a1bcc4c98ff114391afe15290c68b9b3e44566856389961262264c10911bd120e38c871b1ce910862e184a709521ce401a85e087870c0473143c182da021211dc8890c7902867f08420800b1afc36880050786028401580bf9496125a050c6a10daa1b4405f8005078608ec39b85390142132c31883c114422ab4255802f006a10860d78afa8783132c29c8a130aee143c7c691cf084108ee29c80d50ab208ec26589ab155a0f02210c9b50dfe3eda1e1c005017e028435f86d10d8e04821bdc313029d06fe37d8f89092904867c4802b0fbe11cc027849b0932143c28187150dee1be437d86ff0eba156c26f804100c603fc014908f0a62230c1bd83010eee454c17c4005817e028436886d50d4211bc38e8005024206fc3ef835906020f0c3c785dd147a0ab401780d509850f0e3b08735152a21bc1ed89cd21a106fe3ef91590e3a11bc180839b13be06fc3c78a910eba2a520dfc0d50fd206fa1cdc0ff1cc60bdc2ee8746837f14fc84e84570f52437c0524121800a02fc38e80a10da21b5429c84cd023628445008121091a144c0df8a910ab200cc3ef9001060220320dfc6d1017e1c7405085390236284439b846f0fbe28fa090c0bf0da2028429c811b1422406c00286a100021e1c8754005817e1c7405086d10daa1a840bf8121037e001400080030906132418f85390b99) (ReplayFast.packedGroup 6 0xcec24b815303c60e841d5847d18f90eae481815318d90e860a986d30676078c631433b937e240c0a98bbd17862f6c23e89bc83b311f474541cd99ce43420aec5e112f90426002806b020e054c48181090816103c0ae81cd08021b1486f90c703b21c2432d87e711ee0d646bd41d980d6057486f80050da6041c0a989030212102c20781cd08021b1435e81d911ee40046bd41d9880e103c1d581b90bc221646e188850dee1c0419d87a0839b290c1e483c7011d0576083806b02ba3e3c035815d055a001408381090802101c207840b02a61b4c45f85f71e8223dc0338fa104e21c04384833b069e215a0aec005020e0424203840f0816054c03586bd0da62e546db88f718460764650815d0372178442c822d074223ac1e441099206054c03586d3000a16941528109076e1d7438c88bb039a229c0308f310ed9073645d88eb1a4a2fbc0e68c94914f041c2d28405076e237c08483ff081a229a46fc15300d61b4c319885f031633bc60581231a35229e00288bb0d8a45cc38087090ed2215c47488f710c63d0a1dbc5a505ae041c1ff806b076e0b0c3f2cda11ea5196e37d879d0f42229c47683c6876f04242d282d7020e1014206890302a61b4c0028243047e0894236865b076e1bec3ce83c70f410ede00285a505ae1b4c11f846d044a090c0848107080a10344818153076e215c47b886317e634a40e382a119920f2421f465b80d61af436980050e121d941db885711ee218c5f98d290132062c32d8f0e876f001431988971b8504262d282d71206054c03586d3000a042439283b7058608fc23688e503c214041df870910410ede392890302a60f32084c1071206042423785a505ae1014206815300d600143f283b70e6a23dc5f88d27013205021dbc2d7020e101420689030da600143f3822d10ae1bdc38083b7103e223e1a5846c8fcb00140a9806b0da60b0c112888f0316349c47b87e70fc9223e4818109000a11bc03584df0a861cdc0a0822d133516960a9806b0da616941568b9519ba0734611485b80c20ab42a1803301511696083815300d61b14002885b1bfa431c45f907d0b4a36d242dc10702a601ac00285f710b63e846d08f8f117e169242dcfa102a601ac35e86d30e021dac66e818b1032196e2af84de8bef041c36280051f42368445488ef1f3d16965f780971a490eae330865b0cbe42ca1d0c8bb1b690c9645e82a0820f01ac36286bd0da60014157818f064a0e8448a88b10cb2197433088af114a06f41d58093020e458c66643ab837a063c21b82af1a02333c45e82c90b210e8600288fb0da610dc03583a7036e0eac08383a10b4a164c8a785431d090e8600286d300d60eac08386bd074e06f40ae88fb086e0e821d5c06b0d7a1b4c00283a7037a057447d82af19460eac5cc81d9184d0eae369806b000a0e9c0db88fb055e16942c9914f0a863692192c06b0da6063c0028437055e1af41d5888f0bee244448a87e70bc2197433088a5037a027426f885b0a86157c1928cd511fe33ea2fbc06b0d7a1b4c00283a7037a057447d84370bee01ac35e86d3000a0e9c0de815d0126480a447c00511f61b4c21b806b055e1af4116888f12220e9c0de815d0bee11ac47f82e3184e328c0ec8b988bef26fc1d043ab80d61b4c0c782af0d7a00140db83a7122224543f388a5045a10dc7e2881d0e4a1c841d58cff199e0b6c3e843ab81260c321d3c18f11f610dc1578d0319c6041e47f82d7047e0b1a035c6c50d7a00140358903137e041c3f3822d074e0eac37c85a30c62174c7e2802b115224721d5c3ab000a0e9c481806b137e054c36286bd0da6237c31885d3005617dc48ec5492165237e1d583a7020e01ac11687e702a61af436980050bee245442c88091132207c3a08ff28bef063447d84370cc2045c6938cff1162024c8b18cf687570e9c0358107045a1af400285e10b46018c1d545a3932221721d5c3ab0a9214dc08384c900d617847f08005074e23ec3698437120604244df81530f1e1cdc36286bd0d42168c39285010f422b6c46888e503562454049885f018e0d54727826905aa09622d1c8fb0eba1c6c8548a6502723fc45068aa5126e22fc2d1877b1de609ec48a88b1008a0d6c72a45a38eba1dd48b185910556097a2c8c36522e50eae08384c900d617847f08005074e23ec3698437045a1f9c4df890302a61e3c39b86bd0d42032c8098d07054a06ac54b8d8b14de04e44fb8aa507f224dc18988b7013a216a1d3c903020e0424035822d0fce26fc0a9878f0da60014031859108723784043827b02f20bbc3928a910d0e468c468830706ea400419d8e4885df05b43ae88bf0e360e0c52b8a6113da0eac1d382ef2285164648191de821313ac5db4107820e042407f8313137e240c369800500c61f7c8ef8439117a0c046f0808705ee09ec0b6914b13d20eaa1d0cc5b1766076465941538b4616440154109820e01ac35e800502a6042401586310c6e165c2d18859122a1fb445788a510b61bdc3ce8315117638d2084c153020e0c54084436391622452084c5850a6e477c002815311f61b4c21b806b0f1e1cdc35e8093160a37dc084891482a701ac36980050d42054c4de85f706c62a9c1d085850b16477c21c88bd126a231e430863c874301ac08383a1137a0d8c50885f7137e1e3c01a87370d8a1af4002802b0996)))) (q (q (ReplayFast.packedGroup 6 0x44ba22ac90f115a234451b43ab837e1cd400a804d000a0eac48883a1034a317417585c100810eae002804d0faa1d7400a802b0c6e18c40df88f70e6a041c7868b671e7e3cbc29c8827008215e43d3871b013a21bc45b8a5b1efd0e86348890f0c961b7a0dfc107002a001402686a10f1e08b429c8737037e0eac01584cb0742287c3958f8d0a1e15dc8568a21006a04e462e90a91642114647a886c874300541d5802b037e01343c78539020e1f9c1168005142628dc80189db11ca169477e8c7708a211b41d044518056276c2d2853918ba2f1c08f81231432344c4fb81a51a860602200c37516190eae00a8451000906fe00a878f009a14e408380050c621a343a3802b0ce60eac2aa4107802a013400286a1037e170c318868d005614dc200873511ee119c542835d14a62a9441b8aa3043a041c3ad87611a8622f41db41bf800a013435081bf093e284c3ae87191176041c5528aab027244a422a86bb22ad127e0df800510c61a8438e849f117a041c554858b935a437224fc005002a06fc38e846f0fba218c47b8735063e414454e831b01fe01043d388310e022a1453f86f5203628fc3ae918b0b4106fe00a8063000a0134350878f0a721cdc2c584cb0c6e06fc2c7849f13b616947848ef90b221fe474a8fa702fa3c2c3cd80848b4b1d543eb459198ee3c2477e8ef90ff23c2c33986df0d261a446898f0d10b2047c47d832a837f162c02680150f1e14e40028a130faa22ec0df8a331e161a3c45186490dbd06fe5098719000a01343ea858b0c6e132c00a878f0a7206fc62e8f091df200d43f990d6837f1b04026858b002a06fc451458b800a005401584518d1e0134200c78f0aaa19241d5c6df037f140c7d3410791ee218c498406b8e6e1e3a00ac015037e041c035804d20c201841568761002a001473a848311761db413d83ab01a60354746808f0d860f260f1802a87570014026806b0906005473a88bb0a7e1a848d88162820f0054035804d0a7e001408383ab0faa22fc73a88eb1e16078c1e3c503092d0eae00a81bf80d61262083c215002a11cc035804d020e34446d0802b05221a3c2ac855b0a06142c3d081bf223e011438982db1bfa1d0c1634107802a01ac002804d0faa041c5db88bb07560f1c347855b0c9223a48d88ef0878f001445d804d0faa0054035853f1e16314447443ab8ca6192c1d541078ce2041c32983ab8cb219743b48590820f19c4002804d0faa0054035853f020e39d445d88e91e16078e347855a820f140c015401580d6013429f800508de041c266801503c619c429a850322aa1cd40a041e383c6013400a8513000a1f543ae853f0d423b8c347855b0cba192436f83ab078e1ea44938bc3144222ec10181391ce62a8c495822d1ddd0f1e0698ded14810eae45f88ef1de1078e02680150a2600143ea871b0eba01ac35082ad00c241840f182bb059200ac347855b0c92140c36f8e8d089239cc1d580d3011e09ec55943ab8a7e249c49087a28577144c29f8d951c46367a0f1c01500d6013408384cd08de14fc002802f0062078c11987330281005615d82ad00c21d8400a826104f60014035804d00561a3c2ad86490dbe142c28189c4802b0aec03082ad0ec20014035804d020e1334015868f0ab6192436f850b0a0611bc29f89cd13a20a9c89f8a6f0f7a08743dd8aa311ea1ccc2ee85ab03c6226407f801520c6237215dc293042a0014035804d020e1334015868f0ab6192436f850b0a06142432e847521e2237408482db0fae1d2438f87a50e2623b44098d4a82131e8421f88ed0e49041e026853f0d42041c2bf857717ba034c28784b5009a14fc35081070afe03542bb850f01a6042486941d980d2156c0154109809a14fc3508005020e15fc5ee90df0aee143c06a80d304f60a4c3b08261139a0a9c6978a6f13562a8c2ee8a3d002e05f4043410780d6013429f8005144228945118aad0272403c41d8a0d13561ef4015868f0ab61924281850b0dbe076410e88f511ee177439f8899138a1c740838d3b11763dfa083c0030b2a144c246406b809a0014350863100d63e24273810700ae132c29f87bd055e23ec536833b1e36402c488857f0aee2f7451e910d01a6143c0178193096a02a2083c06b1f1211bc02b84e70c6e18c4265804d0a7e0014350810714ce29b4532913f1e3604242bf8bdd01aa437c36084510e6a0cec48788a5115a22c451b87dd05761f9219dcf0d13923692083c06b09d2139c7c486370c62132c026853f000a1a840838a211446452c5068109043a076686f8f8f117e3dfa084c0570c6e18c400288f511ee216442e8809147a1cfc88680ff0626410c00c87db0f2d041e29f857f0aee2f74069850f21be087447a88f710b228f41948323002e42f2035c6370c62132c026853f000a1a8439b80331fba26ac2878d2f14ce1ef403590df0f0e26d441b8fea80d71ef439b84710a7e2f1410e87bb11ea23dc373875b0de61d8442c915100ce43c42088044809b0014369806b020e054c48189bf0212076426584e10b1626ac50c8d2f12d2299c02686f9075610e47c7833b076f37f48b943ab8a8639fa026c543009a0e8621c8e7e809b1cdc2a18f8f067601341e6433b8066150c030885b0e2e028a0f1c02f006600c42ef84c683b326fc084890302a6125c0f18e6b03b239ca0f1c9030da6) (q (ReplayFast.packedGroup 6 0xabc052902b043908a67f0913084233fdc01381010216150427f824f0ea21d2c3ab87a70d1a1b6c33886730422044e08580d501f6044a108cff70466018c01e870f1f8a21944d98b52840f009c080845a838f13d427e87511f19068e0138101021600943ab85c309fa13fc55080570dee3e3433886db0d26071a089c10b022600943ab84fd00ae14fc5e4860516d5044e013810b034613d427e853b0ea23e3433886db0d1e1a3408941a3804e040408585411fee015c1038211164e1b8436d90470ce219cc11784ff0eaa1a1c2898b7503461dbc7d242118d1a14fc08942079fee08cc432853f17a1071e0a38ff71fc213f429d80d523261d5c089cbd1179618445b5410b80b2016c358820702a2071c108811301aa042a108d17702a22c9c108868d048d071e02c820722ee054402d810f022a007c08281c704521a3c349868d2026091e06a8b6c8453043c00f86db0ce2021a0e3c05922ee054402d8251048e0934358811317ee320c0ee81c7010a315c60483bf0d320c4423684630bea17cc48384070e7e2f02085c05922ee054402d8255049a1504358821102262b146418063063e00a4082810b185e0c040ba8c752262322c2b385390d321f4c63584b70bea1e0c7ba4211964e1a3c3499130840f0404013810f164e1a4c34690c8804f009c02d86b1040e03ec8c982d9048a456429f82ad1b39081e013805b0a8204043589189007a081c27e82530eae2d741088175016a02dc28b886915ae2bc418f8acf03922c74155817e842314e45a242078a82040401e83851fc2009c02d86b1048a08a411987a709fe170c108802510ca2d72013c02701aa1504080803d0d622d4401380d50a82040401e86b1040e2d7401286051589081e30e8ac4804f04043588abb15720a8c013802900b23fdc7f084fd09ea081c3a8875717d23e343618bd90aae180c34a8be085471ac40158bbb09a20912013c02709ea0a8a013c1010d620a8c2fb8be90eae13f4089834d004e2f622fbc6b117b218745b740278c3a18140138be8869b08bc03c810e84533fdc119824504521d5412a824f020211d435885f7054603ec1a645f781aa0d365ad803c8547091408084750d622f3455c853f0079091608084750d62015c122824f04aa18cc597803d01aa03ec5dd42458bee015c0808ff7046611d43588fa5048a134c5978029007a035480b8bba848b04043588e75093218c444d8245069a043418f827f05460c04699463389a61c8c02b849a8c63092c127889a8bef015c0808ff7046611d435885f700521ac47fb823300ae17dc08084750c623b54269803d01aa2fa403b84968c6304047fb823308ea1ac4433886506be00f4285805701aa2eec03a80771d5a3adc46b87250ab61e9434a87010f4d17de5ae8b2f10ca0d7a2d0c18f031a00f22c8c0850b3602322bcc0371a89135601d804c898f1d7c38c8f6d089222ec887436f81fe171c01a8133135226947e5901b05f61bbc3ef812b222d0db61b6866106dd120626c802a88fb406c0f744159d1a11741d5c8db07a50e8601a8944867b16fc688852513650cde0c986d512f23272185c01722ed0b4626584cf09a24602140c175165a1a5418541bf8a1e14ac269802d0915041e7c4849881af0104898404d8bba28f2025c73511fa0abc873401580c21d848574005800a013400a8063020e06fc1d58537009639d41d08e9508fa0bfc5338a651a5e3fc406b8e0521820a0413d82931eca1d8419e4281802a035c1d080631389035e00a804d07561a3c23e85230aaa010420a8337009a0eac347847d0a46155400281bf0a6e0bfc532801507423a54083804b1cea11bc47b84c711ca23444878edd1e3e2fc46ae84d509020b4406b899d13ae0a0217fc8f7154608743b086be850340043f08735203628fc5488281062e0bfc17a44c7802a0104083847d0e4a0eac025879f0e021c242638633146d105623e8015000a0eac1d08e950a6e06fc031827b05260a843b08aa314ca3fc47b2833d834a031c152900104bd0cde00a804d07561a3c23e85230aaa01041d08005037e23dc0318791067a1f5c20a823d04960b6c0cf81a512220c746a183371ad50cf600a8041020e11f439280050756012c0df88f70e6a1cf444684df098e208c2e187e106360bf419e883888fb00541d08e950d92041c00283ab009639d429b81bf0e6a0134350875d1d6e120c41b8a1f14ca154450685351efe1dec45f827b14810e860838005002a0eac025868f037e23dc02683a10dbe19c423e87d51d6e3bca23ec00507561a3c02686df0ce21924323864b037e041c00a853700c61a847cc8761154629b478d859108fa15e42bf45918afa15e60698a4688fb001402681bf11ee041c00a83ab00960e8434786df0ce219242aa847508aa14dc7cc8761154629943398e7508de1cd423f847d0ae240c45ef87db01c228dc44687d688ab3b7478f8c7f1de50eae00281bf11ee041c00a8063009a00ac31886370756284c3928455074215e402084e70f4e1c0c04e881f0ce6239436f84390d2644c420a80e1111e3a8a2bcc53913b6169478644558756005401586370c6200140df88f7020e013435086c118ba115424f88b711ca15e402085390b963c022bccc5d1d2a23dc03182eb019606240d282a5063a10d40c0893713ee2aba233c70308cd127e04e8467953a) (ReplayFast.packedGroup 6 0x55c01a85c7143216bc2d6904f07da0fbc8448fab130502b629c84cb015a05d407d80350e321f7c86b40fb8a721cdc3ae8077015a05d438c80fb0f760a940398fe1035e03f603180c681f71cdc059c4710d162992056d16900ee14e403984cb015a0a945e28a671a5e055c8f940ad819a06940ca81ae80ef14e439b807309961d744d585591a5e299c3dd82a5055e01dc8b48bcf1032035468981a90342171c0be81d71df901de29c87370eba132c4d58d2f14ce1eec15682af21522ab45108a11203628642ac807300ee1aec4ed80ad0af6143c0338770815b1aec15680d500ce01f60be8fb080ef0014152803308e22f3c40c809501aa344c7cf81a100ee00942e58c77045a048c87e898280ef3c0c47a8f0912464262039c4cb0eba034c056853f00e61cdc01989ab155a28842bd850f0a2622e2039c0ad0a7e1dbc06984cb00ae01dc03082ad1b3e0b641618221039201cc2bd8a21027242144b880a50146049c8864073815a14fc02b876f00ee0ab46cf82d9058608840e48047044a1e9c2e180251e120cfc02d80fb05922d2423a850f0a2614540c88f8900522d2c03a80731cfe355465d827d04fe10ec21489fc80ef02b429f876f00ae2d2423a84cb01663e2426e807700ce473c01484bb0972011c7fb807d055e44546cf407d8ede02b429f8efd0b92019c02d80fd1b3e0b6407d8b4b1cfe311403e8ded04d232ec1bf8e5881fb1dbc056853f1dfa016c1528f8f01fa0a2c1438257064607240918c7681fb019c771808d1aaa43c43ba86f90ed23c2c31788ef11e23ce203bc0ad0a7e132c069850f0af6288c5068a21210a452c09c80570ede02cc77c8f8900ee01fc0408cbb22b219b429f80d301fa04ee0c9917881fb14fc6aa80d30eba404407e80a50f7608740c5815b0dca05c45a58777136e39fc1cf892113f608c207ec53f1aaa1d741528f8f21e209c41cf839907261c243bb8f0b1bb6398c73f8719200e205c1fe8856816714fc069871b0a2615ec771807f144228945118cbb210a20ec5068619091a4564000800321b63e3c05140ad81661e5c0598005071a03f403680ad0a1e1dbc06984cb0e6e14e43698bc50af642a41528a2111ea2ab421081171d2a3c0c8b886b511fa1574040885d21e1045e2c78aec81670e3407e806d015a143c3b7805b01a6132c05987370a7213f42bd87571442288c5568a0d094e170c2e2864720a605d438c9074816715041c680fd015a143c3b780d309961d7402b80411d2a02047d286b10b022884862839d022e0a940598c7b221a40d40c686bf1a3d045e020806d01a243c40b08701225e1a6408b813a873b01b4067917101a243c4138898b02a2062420d87010e12104c01281310636215a1c6c0ad0a1e034c2658a6d1e3615ec2c085390f2e1ac474a40fd815a143c06984cb1d2a03f45368f1b0f3503f607e82ab1d2a02b43b7875d18f62f1488690350f1e063435f86b11a3e02cc6d740fd815a020403f80770a1e1dbc069875d0f5228845118aad0272452c50687f30a82114402087e304fe2b8464f877b0efa00a41ce86e9071a03f417c47e3815a143c3d48a21155a04e40698077144a1fcc228804100ae3a543588a23141a28d43b784cb0fc6262c0a8802516f2204c81a86bf1915204e4328867208d1f8e0208057015a020403f80770a1e1dbc3ae81af221a034439a82a50fc61ee40bf88f50d4e25941ea8025082220b40e446a7916e1a9c46d445180b6034c26587370a721b4c27e84a72152456c3ab85c308a11fce09c8aad0a1e132c3ae87f31f123eb43698bc5005e06bc15280d102ea1c648f847f38d8214e408d47a99d2a02b428780d309961e6e2bd85810a721ac43cbc6c11f111e1e0bf896c8edf0b9c35d47478a6e14e402080d08e2f21d445b86df8fce3f12369c539006a15ec7ed89088d930c5c88644419e4a15ea056c0e11d2a1aec05685130b1e3b8c29c84410d621b063c783db063603fc69844418b1e144c77185390e36034c265875d0b023bb45118005141a3dfc3bd8211116e09ec0a88440815b1b04056806308e6064401486ff1f191b0607086bb1fc2010405885391dc6144c4da40ad81c21aec0318e950d82144c23991cf0d92006c05680b10b42344c29c80408d93351401482ab04260b0457946c181c21aec0318b3f16761b0429c8ee30b1e02c4362d1cf00511b0607086bb1d2a01043609035046601340c686b11a1e3bb408b864d0db51b06020805701c21aec03186c50d820c5c0e446c591fa3bcc6ca80d105561a7c48c88af11623eca360ce9501c202cc12c8d0f031a456235ec8512275076e3ef8f4c8393072417380e10a7e384c2ac805683931aec35e80571c2614fc74a81c915b201fc3358ca50d7e38b40ed8c3e8d7f212c00241c980c601045848b071f121ac40148e2d239e19c403f834d0dc63294348868d0d2640d471b8e2519de20a40e48e3312be37d235ec6bb16122c1c29c8e130b1e156474a80b519de13dc8e7807f0a06329445181cb0d1e38b235dc7550fa5196e29f82468cb3001431d46479dfa3c243018ef88c6f36a401a8b008c67108431d46318e6e14e45108aad02ae28e425345a7a08a169a2fbc5370b4f169c01545178b3600aa25bd03b1039027e89b809e88db1a5c0dd884088b72ec45f3892d17dd0d3636d80048547192c3268376848f))) (q (q (ReplayFast.packedGroup 6 0x3fd413d8e8d010901ee09180b901aa01e403b801700ce01ec71c8ff512e2112451e85e9204a05ca03ec1230172035429f807900ee015c66587d50d760b940b0872b05c201f40338173055a0a9c6968a6f04fe25c43cc419590ea1b7a03ec6bb024602e406a807c82e7017c0338e391fea3a3446d909e817301dc02b80730082065403b812300ae02e42b680ad1df102e603b805703523c0c03b804100f2015c03980d700c602e42898172835301dc0d48b5b0362322c0a882110a7906c603b8057008201cc03180cb024606a42b381b100f2066c0cf81a7034a262c0128f231e66072474c81b5127a24ac419814f1e6907260d2819f062a158471641b59dda01e403b84cb1d3210d44b687f7116e232c48c85e32282068c7a38f7e836301dc02b807301ad06a6091856700ee015c03980d7017301dc03984cb0eba1a4c1da80b90e36018c04386bf033e068c41d8a5b0e9d068e38d8191805a123205cc077008201e402b8073088602e40b9c72b0d260ed482e80870d861b6436d819b033e08644c580251f8a232c522412380ee015c23a8073024605cc29f80410346018c80980cb0352144c0c841a997ce015c020806320261a4c5e186bf033e262c5b8802517da18745ed41a380ee010402b8073032b05842214173824601e403b805700e6132c3ae8bcf0afe2adc5e68ccb0faa1aec0b08f1b1292256c4aa872b05c22e445ea8bd317121ec43b9897f0fb63f12091c07700ae01cc35881230a7e2f3c35d816105c22e44156817180ce3992091c07700ae01cc0208063019605845e7817117b503ee2bb80ad8c2a17fc0128f0880f301dc02b807301f6018c033853f055a01e435d816105c22e4469680d504fe3a34838407981f602b403c9070815b03ec0338063055a14fc03b80571b3e0b2402f8073179e03542638017015a3e2438c875d1396403c1538a5714de049c10e89711d1a23d4886808f131609ec01291af0ef222dc4b240fb80e601dc23a80ad01f6015c06b804101960584091819102e63e2438c875d1dce2f6c2b68f170d260ed435f808518ba069413d877b14ae296c8a589ad0fbe43cc8db8dec8323143c2b391cf157a26320b9c07300ee015c0568f8901f601040b980cb02c2048c0b880d70e321d744a88a5703223bb434982d2832343147c487df0312010423a86c30a5e064443288690c3a180c886903502620c540d2840b08461afc3fb41919e662d945b186931e9a00a436c908f0e6a1ebc4808f3e82e700944c581a318b905c62b686150bfe00945f6412380ee015c07d80730082032c0b080ad1f1211d4265875d169200a48e7850f1df2254429e8a5f13163c6c01281230aed058616d86ba81f702b4039875d02b603ec4a8415b8a7e01dc02b80730a1e021c3b88bcf01aa05f207dca5f1e3614fc05680771f12015c03984cb03d615ec2bb80d502fa03ec04282dd08ba1aec4618ef91e1618544a98f0881f7297c78d84cb0a7e15dc350857b01aa01cc7ae40ad8e3201dc03984cb08de144c0568a5714b6297c842883b1e3612348a3800502b61b0429f857b01aa05f40429051041e045410d90db089a0c441df40ad8a2601cc3ae80fb0a7e02b207dc0fb1996144c237807700e61d744a8815b8eba005c0318067009a25c439a903314c903ee3ae87190a261dec13d8f7f1182230c45b8f6100ee015c23a8073179e3b8c07d8aef01aa3a3422e8cbb027e0f5473f89511f4a05cc28389b70a6a27ec151823081f7144c039875d015b018c4a8407780e6132c3ae807701f61c6c289806302ae2544056415794ae296c556883b23922422056c0fb0b1e144c29c89db0d7601cc5e7871b015a001403b87370eba3dfc3bd88b7025a055c444896d12c623d43db8a6702b61a246978bc718b9056e00288891e0624f40f28c7682af14e40028f030e6e1ad44948c5d1e121704116412d916e0014781812d02ae1ad449684491cfd055e00288890f0d04b645b8005072a0e2c45f8e7f1cb22224201896281f702b403b85390e6e01cc265875d09de13b407d80351212284450c8aad1a5e27ac506904f1442299c3dd90a9054a23d40ab872b02ea03340c4806320ba032c7c6803f0a1e1b0c7ca8fdd02b606d40d281ad043207940f481df0d6a222480c80d9061e3f1407f82fd060e095c45b812d08a60e941898353084d056e3958f8d0a1e1d7447e83e711f60fac11687e720f2207c45b86a705fa0e8c1d2827b0781055e0ab87370a72132c07d8035121234bc53390a911ea284450680ad000a01dc23880730eba26d4093850f0d5a1efc353916523cd055e39b8539099603ec01a89091a5e299c3ae87bb1422283403982ab024e052e18f8fd0824f1c64461866e81fb3a347e840fb80ee132c07d80fd0e3214e43ef91dd024d03f607d871900ee3f8429c873708e201cc3ae81af0fbe21bc53387bb054a03f207dc0ad00ee14e40398175045206bc264872b20ba31741148f8d035606c428786c322822c8410c88cb0f8902b603b853900e6132c2a084f522d202b407d81751692052c62e8229007a1ac40d891cf0d7e3c0a0a5c53902ae00d42e38a190b5e16b482783ed07de052a091c6151e1103ee05684f500ee132c07d812312120024093c7190fbe46e4576412380ee03ec05684f50a721cdc3ae8d2f14ce1eec1558aec81f702b429c84710996) (ReplayFast.packedGroup 6 0x13c056853f0eba2a540a0882f05fa05fc52b831f1f39056e2ac853f1fee08cc26f85df1452135c39a87011e322bec06a87e90fc205a4209906a81f702b42ac800500e603ec090c5df0c7103ee07d8a571efe22dc05685590a2614fc0028073032604843df815b02be05862ee863e82bf1c6c237875d0e6a012c3ee89d282b721842ae8735009623f418e87dd025b2c545334121809e02b429f800500e60c3425b8889045a1f5447b89111dba3cdc2ba824681f702b4157853f00e61d7409c9085178a31ec3de80a70bba467a061c8c30eba1de4093827b21e2088c88a404f80e602b4830802b090615643ae915912d6013c23780c3009a1f8418d80ff0e6a1a0441780c914ae0bec3bd838b0eed030e039896b015a41842ac9159003200ec14180ad0ab2001403980d50fd203ec2ad865f0a0606e406140fb815a035400280730d3a19ac061cb7f012245aa027c02b0ab2001402785030ab61a5431c40bfa14a1552056c0bf0eba01cc2418079015a1dec13d807700da00ac09090f120ea02dc06180c501f6299a090c0bf00f21d740398483015a1ddc03b802b0e021dac2aa86950d36048409688bb11310486039802b0d3a1a5405f875d0906276450b8a7120d902fe3ae8073090601e4056877b04f601dc036807d00561e3c2a987e1017e43c413887010ed20d4c89784df0ba203fc18d82fb13be032437a8a8908de056c4228369228102fe3c787e100f21d740398483015a1ddc3bd807700fa0a9406780bf14ce44fc528886f108a004c7a58c110e020e2c8b140ad80f201cc241807d0eba295c0908e7508de02b4417878e824703fc4a3412180e601f401585370eba295c09c87bb054a42a452d89ad229601e4241807700da048409180ad092e140c2aa869d018e02048eb90f0825b15748294123890600143c787dd11fa1ab44618301100e218431f83c30bbd0486039807d0eba120c020847103b504562ae863e80f301cc4b5407780e601f4015875d00ee005c01b803f008202c4238848300f2143c2898913133e3adc3b88087022a076c52b411584f600143ae8779235e049c45b8295078a3e8c449896c80f301cc2418077005602c43ae80790ef609ec13f831f027d01e6039848300ee0104238807d0eba295c05681211e9901de08a82ab00e600ac03b896b01a63a54096812308e211bc2a9807882b711bc3b88b3c825b01cc241802b0a6e00143ea86b51da615f40b18a21117604e473a8837099a1e3a091c12d00e6120c03e875d14ae3d34039896b0906048c0398120824702b4091412d80ee03840398483022a0aac015896b00fa14dc3ae877b0eee09fc45b817f025a23d483d890682af133473a412d800a259c84388910fa50456039802b00ee25ac05b80b501a601f429b875d017e299c53684831d2a3c6c2bd857d022a21bc09084cd02471f843c741218fbe39d208acad315d6072c03f8aca80ef01cc015875d00ee0a9405e80c512d602fc5338a65141a03ec05c80730f1e1d7424180bf14ce01f423787e110dd03ee697807312d600ac29b875d017213345e3842115f501f639b807c817f01cc01585370eba1eec5e2807d8e6a1e3a03bc07300c6031c3ae896b00ee01f405cc9511ce901f6039802b0d3a1d7438d877b04f609fc03e85550a06297203ec0730056018c2a880851bc2061c29a407780e6018c063896b14ae01dc38d807d0f1e02b6266815680fb04e4039802b0a6e001441b82171112190203bc07714ae04e4039802b0d3a14dc3c78837172e01e60278e750a5e048203bc07300561a7405f407380f214fc03b80730f2d01e603b80731f12144c265807d00f2295c52f900f22963c6c2bd86c101aa3fd40be828322b2045400c81ef009901e603e807700e63e24289871b000a01e402b875d1efe1dec45b88bf0716222405680b9025a39644b1815f051902e6056807d00ee01cc7c48f7f0eba1c6c289877b072a015c35d82e5017219e473740b980ee01cc7c4807d0eba1c6c289877b04fe019c7bf839504f6015c35d82e502c239bc878876b0a6902b603e807700e63e247bf875d0e36144c3bd83950c32015c65d8cad05ca1aea03ec079137101ee1578f8e80e701e403b80570eba048c05c853f01aa01f403d871b0a2602b415d80fb0ef601cc164827f08923a341868f9c80e701ec38d851300ee015c05c853f00fa03ec09180d500e6056c07e40fb8996296c52f883b1e3603ec244415b80f601f409180b901aa14fc03b80570c3205f465d40ad80ee015c03e80b90a7e01ec2898ee30e36048c06a84cb0eba0abc04b8f8f1a2606840d18a011076288c52d81eb1efe1dec7b683951cfd01ee03e81230172035429f807900ee015c03984cb0eba1cac0ad850f1df202b478185771442288c09c900f141a01ec0b980fd03521eec04b8d1303f607d473f8cbb07260e5c3be41a98eba1b9439a877707061c5a0adc1a9024602e403e80d50a7e01e403b805700e63b8c0ad8573002e019c78182ad1396367c15382c9058629bc3a1822112e21e9c8fc868d04b906a609180b900fa035429f807700ae01cc0d48ee302b6019c1568d9f05aa35540478f971d1906a609180b900fa035429f807700ae01cc265850f1df202b47818577144204e4807807b02e60a1c042820103ea39fc1748d13054a0ac41f4821c82e71d7403082ad04c2)) (q (ReplayFast.packedGroup 6 0x288c506877b04f62712006c11f001a057c027800700e601fc04081b50ab61a5434e80fb03ea144c2698ead1a0a3aac09285c90bfe182439f81d71e7107d6003807303ea1f4c10bc74d092907d61738b86836b001c0da81b989a607220dac1c9009e142c284800700e61d7438d85131b123ab415690f104f60b843bd87d314b61d4c41d8eb10c2a1222040c00d08ea013c003807305b60b0c3e982150e9a1d243a980810d2a156c28481970e2625ac3f384951366221a040c00700e6125428984d31d623aac3048eac80ff047c006815f009e01cc28785030ab61a743358081037203ec03f82db0fa609541298a1a81f72e84003407f809e1a7434d800701f63f1c189835f06a600c40278537000e07d44d489df0b5201fc6fe8e8d14f606d203fc3530fbe01fa0fac7190eba447489490d10eee230c7cf41b98102013c281855b0d3a1a5408f800d02be001c2e4860d0c021cfc79c80ff174206e40ebc7df0d3a1a6c0eb4081809e140c2ad869d0d2a143c08f800d02be14dc003807301023b2c68585770b92062c094812514421cfc79c8f6d229606e43ef82f71b1e0c047c74081809e140c2ad866b0d2a047c006815f000e01cc3588f6d03ea020416d87d30ea63b3c3118c5e81031a54733869d1a121a6c29b8d8d01f63f1c04b8f8f06a60c4c7ca8bb901fe2884040914b1aa20e3c17941f582be001c3588f6d009e140c2ad869d0d361a5408f800d0b9217fc304873f1e7203fc3ef81b903af03ec7e3835306260bec4ef914b223a29cc86882cf1f3d06e602785030ab61a6c34a86530c8a0b6c16187d310fa21744b388f1076d047e006804f00e601e40dc855b0d2a1a740eb8ecd1a1a047c63141d7809e01e40dc855b000e078c34a81d703b73c8c3078c8a83af001c30986071e2106e6027800700e6140c0eb41b5855a0ee2006c15f009e01cc00681b9036a03540d081f503b6156c281896b1b2a025c68741f5828e013c29b883702d229920dac147009e14dc0038073036a1abc47b883710ce29b409c8f1b154a15f449888bb1d6d06d6027800700e606d42ad850303d725ac0ebceaf0397134c24b41b5828e013c00380730d2a1a6c34781d7036a3fc40e541d79d9a3b4c2ff8ec2837300347fb815f009e01cc3ea81d703d606e42ad86950d361a743d383210e021cf43e9824d05ce2e3c1568b728373075c3ea8147009e14dc039850312d615ec5da8a2105ce04e480787d3181e095447a8091037107ae0af800d03ae1f54027807301aa06840ed855b0a0625ac6c480971a09076e0af80d501a6013c347823483af1f54027800709a6075c06980d5039206847b681e30419075e00384d30faa051c02781b51fe207240f1855b0d36072e12281b88393013c281850b0ee106e67b681a108560d4c8689158836b001c39a804f0a6e01cc5328a2314fe303c47a896b0afa187c358860703423db47e38313216103be2698073092d01fe18082f4801b051c39a8ff708ea013c29b800700e61d7415287bb14da299478d800d05b60b0c3e982150e9a1d243a98aa10d2a156c28185090e2625ac3ed807f09a6125203fc735009e14dc00380730eba2c8c75885772062185431186b10e3603ba006c1470e6a013c29b875d054a1eec5368f1b14ca057c0038073001a2cd48198eb70aee15ec0f586a10d62034c11a400d828e1cd402785370eba0a943dd8a6d201629940af8169014a062400681b5000e134c5368f1b14ce294439a804f0a6e01cc4b584970afa140c040807f0fc2187c35886af0c0e156c41a8f6d0d2a1a6c1898cbf1aae3a4c1c989c6836b001c5368f1b14ca1cd4027853700e61d7455f90331d6e15f43108b70801b013c29b87350eba0a943dd8a6d201602940c48a651fe23c6c003807300c23fd416180a3088e0b6400691651d6e15f435086b10b3d05a67f8804f01a603540d091591fea272c74684490a06078c105415f809e14dc00380730eba04ec1648e1b058e445416d815f028e1cd402588fd015a299476e8b6702d1057e0c9817300ce34345c285750112151468f413b855e013c039815f1b2204ec47e8147032605cc66e413b855e14dc10e8db714da1a6c056900b0ab6051c09d865f0a06064c2b881b18382343a0afc2af009e14dc00380730eba057c39a804b11fa02b45328af71b2605a681984d31ce9057e3ea82af009e001c03981470326057c25f816902e71a740e0865f0ab505a666c8cd10c1a181c66f895b19b5057e0a38193055e013c0398a3d0d2a156c32f8503038225ac66941479fee08ca090cff708ea2a84383802902d2051a056c69b123219742ad404f80e600aa003c0730056001c0568559009e199c02640fb8d361a742154007815a05cc0278f8f015a01cc015855902421cd4056853f0eba1eec536900b14ce013c07d800702be01cc05184831cea00443ee886e82430014018812082bf03540af400782e61cd407d804f015a14fc00280730eba0184156897114da29948058e752066004c006800701523e040c480d301aa06a6224859e82e702b429f804b14ca3fc471c80ad009e03ec29f804b14da402c3ae873502e6299423980731cea04047d288c51fed05ce157853f014e00c40c9813b2432057e06980fc81f701cc01580ad0ab2001403980fb02b7177431c40fb815a11bc38d80fb02b61cd4289871b08de) (ReplayFast.packedGroup 6 0x1a5400380fb0ab601fc04040b980f2013c037800d0e86011c3d38695047a090c3e9800700e63abc05c9025034502e6027806f001a1d0c02387a70d2a08f412187d300e63abc281855b00c614dc3ae80b90d421afc33885771d2a14d40af8a228173013c037800d0e86011c3d38695047a090c3e980731d5e140c2ad806308ea084c003875d023e3b4c29786b100523a542dc80ab0bea39d484780b91202128c22e88cf210d02ae0378475001a084c166406f801a08f412187d30426013c00380730ab2134459b896b1d5e140c2aa86951d9a171c166400d809e14dc0038073001a1564268806f01a625ac2bd8631000e003439b804f0a6e134403780d300e615644b5857b14422ab425385c50b8604e48548bc50da602d407786b102c615543478ed31a160b9c1f787d30ea61272037c00d01de001c268804f00e602ac03786b102c6155434e868f1a162eec0e98e6882c7001c358804f00e619443248503069a3ab47698513039103be00384d1009e0d0c0d1406f800e134402785590e6e14dc03980ef00de1a84347894912b615542818163037212ac25380010b86171431b88090929058e00384d1009e156439b853700e63adc7ee8577006a28840cf8aad21ee058a037c0ef000e134402785590e6e14dc03981b50aaa195c281806f03ae3adc75681db094e3aac69785f314ce3f840cf8c711789076e2e2860910ea3ac20ebc04f000e13442ac87370372445c2ce41b9800e28445009147039106d6027869d0419058e00384d100e63adc7308eb51a0a3aac1f485c50b8e21d424e40ef800e13440278073177a03bc76985731d5e140c2aa86450ca61a5434d869d1d9a1fdc843820b0b8a21d44788e8c81df001c268804f00e61a3c2aa850312d63aba055c007001a1344027807301561a3c2aa86490a060d3436c845d12b2258476d90391d5d02ae003800d09a201cc07781a308c211747b681b502c602ac22f8f6d08ba1184003800d09a21cdc027853700e61d744ae894b12ae1f4c124874d0e9206e43db8ee114ce182469784a6837300347548215000e1344027855900e623f40dc85550d2a21641978b00837311dc28487130fce0c0418888c31bad06d600384d10346013c0398ed312961f4c26d8ed90e92230c75b83811d5a1a5452541a3800e01cc3ea816f8d5e3b4a0b1c0070d5e3db422e84d1009e1cdc29b80730c2e188c30584a71a5e299c85488fd1d8a21d44a9895d11863b6a077c00709a2013c2ac80730d622cc459782cd02a2318205dc5e3227502ae5b8857518c5003600680ef023e01cc4b5804f000e1d7473a87190156091405d88c30eee295c8a583c30e7e128a05dc31f0082001c027824522ee047c0398e7512d603ec3ae80bb0e6a21948508c3902fe2a1453f912908fa3e6a05dc063009e001c12286b1023e01cc020896b01f615442a9913b0bc602ec45b8163219a3f446f68103016e1fec57e416381fe01cc73a87df00c61c6402785370eba058c06980b5016e15f45108a23229628348db877b120e05fc7e3831304f60c120b1c0731cea1f7c3ae80b9010a295c14a914b236e241c0bf908712ce1d4c3e940bb80e639d43ef8063000e1ac438c804f0a6e1d743bb816314ae034c8a58a5d010a3f448db817f0176330c0ee8e9a817714bc03188cf0776198c84781ad20d102ae055800d01de047c0398e750e321d744b588c30eee296c4d680071f4e0c043ef852f100e21940da40ab801a03bc08f80731cea25ac07d804f0a6e1d740558fa71d2a2544297819d14ae06d40d28139129902ae05580bb0339047e00384d300e625ac08f8ead0d623e9a08fc00709a61c6c237807312d6013c2a8875d0a6a19e4031811f010a09ec3bd8a5714b620ec0d18d99028d047e00384d300e625ac027853701a63a542bd8245144a20ec0d140ef80e600344b580fb009e14dc003875d0d4203bc4ad8961023e1c6c269857714422894511900f107628348a3848d1efe1dec823838b22660e548ac802d1cc1047e039811f00e639d438c804f001a154c1a680fb01de25844ad804112d6001c3ae81b90e6a21940318e9502fa25440428a5714b609ec807882f135a004458f8ad10c5a05bc13241b9809e00342a9834d036b00340dc8fa681df0034027855301de1afc33881b5037300340a3873f1d2a013c2a8853500c601cc4b580fb000e1d7473a817d01721f7c52b84a3229603f48db837c836b0034027855301de1afc2a88e9500c619c429a8073008225ac003875d0e6a06d48bb8e7501721f74432831b232906d639a800d1d2a018c039804112d6013c29b875d033e031c15287bb14ca057e50680b881df01cc4b5800701de3aba092c073023f19c424b40fb809e154c00380730faa03ec81286d90ce6047c45d8edb1de2134c8d8411f800e01cc75b8eaf09a62eda07dc0070faa1abc0398ed306be001c35787d500e63b4c269804f117603ec79a867723623bb207dcb5b08ea21a445d8f331e6a225447488eb22761cfc42087ed115622a44238f370e2623ec391889f088a440c0628426801b013c0038073001a1f54357807f1da602042ad869503b5020600386af0faa013c039865d0c92140c7768eb7117623a479a407f8d1e19a2006c04f000e047c00681e30372013c0f181c9009e1a3c0f18649069a142c28186a10a6e1d7438d85130aee))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c5f885671de503be6db8d9705ce159c5cc40bd9b260b6c76e40b981de024c03c82ab11f6244405c80bd00aa245432e88a50f4a1c94688811f0a6e156c2aa821d22761e3c53385c30d5e134c43485bf146a189a08fc0b9017a245445280ef087e024c12780550f4a34443308911049a03a401584f909fe051c0e0878e81df01e4127824d049608f414e82dd05aa072205ec0b91222024c03c82ab0d3e1a4434d80e9017a0b6416a82c91bc103a60498079055623ec07740b99222024c03c82ab11f602e434f869b01d203be16d82e7019a00ac0f681930996449c0a340e981721a6c34f809302be244403c82ab017a0b5c16490350a72344c73f8fd707c2210c70940bd9b5e33746cf86b5103214fc07440b98126057c1b18915114a02e405e82d905ae0b5422d81a307aa3a3435a84371d3102f60498079055635dc6d78db506ae1ad449684591b0102e648a88a5115a01541b1809302be244403c82ab049e1e542db82db0f1a07241ea8af503b635fc5728d850e2624a441f8d8281271f2405c8093052e03bc08f80bc81df02e44818093052e02e400287c900f20aac47d824f04960784077889f10d2034c0cb8125886e4302049c0b90f9223ec03c843506ae024c16c82d705aa240c21f808f023e393c4558d2a823f1a440a7409380f202e40e482dd05c6024c100826c81731f2403c82ab11f6047c16b8db7023e0b8c16e82d70f9201e415581250172058e1ad8d76824b047c16b87c900f20aac1ab81b91aed047e47d8079023e049421a83571d3a06e47234125823e14ac14b87c900f20aac47d843f024a235448a869f0d3616c407682d901f2063c66d411f80f2047c0b188b106c619541bb4163823e074c14b87c900f20aac47d80fb01a602e2092c0fb01a60a5c3e481e10b6216d40928162817314ac05c411f823e01e447d87c906b6397a08fc1d3052e1f2403c81d70d3e047c21b80f90b3d047e03c87c903a60a5c0eb869f05560d6c6b68cf505b22e8c0ea811e83af245445283d503ae076e21b8e8c83af0d6c72441d38f9201e421a83571c9210d447d919d06c63a8a0e4c357086a0aac47d8d871ada06e68ce8362836b001437186450dc1068e03c8357086a093c1268e5703463a64002819b09fe134c8ce8e3e834715b42ba8e7f0b1e39aa0cdd025000905a61b68d6c82bf24ec0024155a12e055209ec4e122a9047e16b82d9041902067ad800480f329f412782af11f601e404080d3023e057c09e81690a5616c20b4c53f067504f60af811f11f629f409e869d074e05a40cd84591d4505a608f8a7d027a1a741d3808101a601e4218820c82cf1c94705413d82be047c47d82891b4204f40b4879f02ce23940cdc15f023e23ec53e82af03360b5c6db419b886a057c08f88fb1d45065e75282d71b71059e127824b02cd05a6127824b0e4a059e44b88631e7d057e6d0824f049a092c11e82db16e504f608f808101a601e447d8a7d0512368410a813d024a059c23a873f02bd059e2ac855f0a3616d40b1c58f09d5057e53e88fb023e08546d08289027a0494125823d028e01342ee8017008a057c37d832f1b85057e6d082150f421e7c38985030cee22ac47687ef06c904f639287a10a06157c09dc47524190496127824b10d2227c79f411f8512368453e8911023e0b6c092869b122a197433088b1114a156c2af80450f3e051c00b87250326070451e804d108221a409d4125824a245445887e4824b047c16d82d71222020406980791b4229f410a824f04961a7c092853f0a8602642d984750e7e13847ba8869113e04ee19e8d18824b1a5c34f8fd71086344c53e819310bd047e6d0824f049a092c11e8b72810301e447d8a7d055e0a246d080fb1222020477a82731162245434d8697147a150c7ea8b9081030abc47d80fb12220b6416b82db08b6229448a869f0d361a5c0408437086a082c1de8045002e28f42a18b8107ba2e92040cb7d1756064c2a1814680f323ec53e82af00f2020407dc0fb17320b9c6db40fb85b20b6c5f840ef849e092c44f886917e60b646dc4079800a0a246d08691122a01e432588a504e61b6416d80bd920610fa040c0d3000a0a2453e824f049a431c3f282d705b6020405c85231cae14ac27f83c8817310fc1de808e8157001486090250a55020647d84351d4501e64588cb480e7005c04481f3011901be32286490aad013e35289931fe238e2006c6d90009001e003804f001a01bc02387430f4e1a5405580bd045601cc2ad813b032e0ca2039c00d00de011c3a180bd045602ac02787a70d2a020411e82430fa6001c05c84d301de04941a6807908ea084c039875d0aa2018c74a8029018e16e40fd819b0bea198c5fe884712ca232c46784a312a102f60558081001a08f412187d3000e02e426980ef024a013c0378743008e1e9c34a8475042601cc11080fb0aa202f406282b9057a00a42dc85f5023e0c54677411f862a047c3318bfd0fda215c71b895f07d237d208fc16706b637a207dc3c70ab502ae07786a100f201bc02785370eba051c39a80fb054a1eec5368a651e3615f405581690592456207dc0070172134c037800d0e86011c3d38213045604f4193813b1f6d03be0778007001a08f412187d301723c5c30d8c8a81df001c05c86210c26003411e82430fa631f2040c04f00de00343a180470f4e) (q (ReplayFast.packedGroup 6 0x3e436a86c708ea1abc0dc8a3d0d2a01fc68591a5029a07020dcc01700760224046809103fe07cc68541b18c52419c09741a380a201bc3a687d6832f00146d840f98a261f6426e821680e70144037807301db1694015407388ea01bc02880070fae23ec15782430e3e1cf41638d9715d21a6c48880550e261fb448a406f81f201cc076819700de3abc2b48ee30d5e125c26686410c72177447c8ef308da1a542ef8661032606c2039c06f01da065c07c85690ade3af42b988fb0ab2196c76e81931222051a037c007099601bc3ad8da111f614fc15782c92256015c6cf406f81da065c07c81b900e601bc29f8ee280e703e40768197037201cc037c58f02ea015c688806f0f42068c47682a08347194c32e855680e703b40cb85650ae61abc07c8bcf00e6344408387a103460f32039c05b01da065c35786b501f2072415087a10e4e1bdc27c84df0326344c0fb80731fae18d43d341c981da065c35a8051086a39fc23281f7068e400c6898e1303261b220dcc43f0a021ed42c781b90aca0a8445e8f0a837310fc1928ef081db06e400280ed0db219cc0da80f903922b7c35b88bb10d23c747788c951e7a16fc8d88605112a073a0e4c1b9000a03b436c86730cea192c0da80f9055207240e981d5011e43040eb827b0ebe22ec265905b20ba2734289871b10763f4c24641d783d643020eacef117de159c2b88f0b1db601bc02b41d38552001402881f903a63c746da8c95057e18749018243047e227c79e41d3855224ac49081d519ba36cc6db81d32406225442141d59256014415f8243047e08840e98d23113e480a0e9c9211256064c1f0885f1c6e11b471941c981f206d400280ed0db2192c33a86730372072475081d303f233fc0c9905083a739cc5d88567218239fc45d872e8393080c0e483af011d0726101835b1caa2e9c2b38e590da2043a0dcc00501da1b6433986750c9a192c07c8051086a0724154835706e635dc0dc8e48839300140e98da10391074e0da88bf1d42080c47041c98a021ed445e85bf1e3903b6348868f01d906e615f823f08c9065e0cb849283470aa413d82a100660d5c8ec4197832e23e40568f36832f014400382af01f636bc34d82c500aa03e40d183cd0fca34440cb858f028e133476941a380ce3bb439788bb1e6a23ac6f69173077a02320cbc1931a3e1a744a741878552431a0b8c4730b1e13345984163865e221431f40f981f20204281805111f60abc2ac855b0d361a7407d8db71a4e1abc1638193044a137a07cc05101f203b447a80070a7e0abc4888f031b3e1abc1638223009a449c0a7c4cb099a1262092d1370149047e18a80ff0fbe301c1fd40fb91f63cda07cc15f01db23ec29f8f0c81b71a340cd40bd902a1c4a049d221000901e62948187011d014603c805101260b7c17082d5017a10d406d828506c60aac0b140bd81260b5416e82e100a201e46c082ab050a22fc75088a511de191448a409380a201e400380bd012603e434f869b01f60abc07680cc81f703ec17182e51032337207dcd81199e35f417380cd01322e3207cc093017a01441b18915115e22947bd827301f203ec17291631ad903ee8b18d7681f301e40e488bf05ca36d2049c0bd00a201e40038431086e10d407c80db1d1a024a06dc43708622444329869f0d221a6c34b820b019a0abc06d892f125a03ec5bb8ce119be3364147822d0bfe335a07dc2af07c2064c37581471086150c6b240db819a2e4c66d80991b3902f603c805105b20b5c16d80bd1762036c0748e8d01f60d8c48a8e49115e458a07dc69f0d2233fc0ea8e9881d322fc75088a50cf623ba06dc0bd1a8e32c409f80db06c6024c1c48e4881b71a7c348869b19fe082c0c79130817b10dc21a805301261a7c348820a81270d8c48a88a507a9014647d805101260b6416b82d505b63a8c029808e8127014447d8079000e024c05e808f00a637841578db705ca361a05ec8fb05c20b746db8ea3055610d4142409381da0b9c1578db680a710dc19a405191f601e400382cb01260a9415782ab01da240c02885830b323c345f88f370d0602f464b8f1f03ca014c33280db0d72268452440bd800e03b4036858301963f8401789030b323cdc40c84cb1ee21cdc88b85c714323c7c827861701fe04ba028c079000e024c15780ed054a0aac0368f710e6e240c28788fb0eba00ac29b85870f6e3cdc76e8a65141a014405e86131e3d01460368051106622dc751877d0eee0b7438d82711b7e0eca05ec50f000e01b47b887370eba23ec29b87b714ca28343df8139154a299c69789030b0e3cdc5f885030a9e21841168a711fc21324063819f035610dc0ef8933198e22fc33c8afc812723ec03c8007012636dc05cc5990b0e00aa049c079000e240c47d82d705b63a8c21a843701260b247468dd281270b5416c817080f308f403c88fb0556024c05c80fb017a194c32a80e905ae0b6c1648d49086e069c69383dd06ee397a074c8fb00f20aac04980b901f602f4127824b047a36dc2db87911a9236ec496892b1b6236e4002868f0d26227407440fb8172024c03c82ab11f6093c11e80fb1b6e16dc17381c9024a352207dc0b911f601e411e82d905ae3524077c437086a430205ec24f01de0cec0cd850301f6228c05e8575023d03be077819b01f615b408fcf3705b636c2077c0ef05b2) (ReplayFast.packedGroup 6 0x1bc02a88f9030e0fcc4fa8457223a002c29580d301ea063c05285f71222049486883a70fca0f340db8165037a1bdc2f58aa080df002c21b80f500dd01560058055030e026406980f5086e063c0b4814d11f6049404f84750e7e051c030811f0fce2b720b4c35306b61f92092c8fb0a8604920a6c0330062051a04cc055030e002c2958051029a06240c781932182066c1ab81a302d211941a5834f068e217c2f0836d18362e2c6af8d790c4a02641808d6f02ea35c20b4c1a3001614ac02a8187029a063c860819b06ae01bc0b441a380aa066c02882c48337002c2958a74830f0a940c3414d8016015415788fb00de14ac25a814d028e066c4fa911d1eb229d20cdc31507f1053615780330a861cdc8d480a906a625a43f280fb94de3de207cd15f0151015600580e300c614ac02a8a6b0016153439b853711f6018c071852b1ef229947f880ef1c3e3d92077c00b232101be005852b01dd0156031800b01c614ac02a818914d6350c031800b01c614ac03782a1011101be47d800b01c610d41ab83f713ea44744ba8f6480ab018c00580e30a56014432180cd007e459c6f04037800a3102005c055006e01bc005878f000e23ec29c8d43142608745f58bc681b7132c87440bf845a1f9c40f4081800e00d44848bc70ac5015601b806f00160154534400b80aa01bc04080bf033e217c2e183170015020604088f9153a0c4c06d85c30017020429c80810e7223e43f0883914fe406c5428a531f9e002c6088355000e28aa06dc06f00aa2c02040c08100aa00dc03780bf09be067c2ef87430662217a05fc00706660c7447c8037000a01444888e311c6e1f5c2d287531c0238ec2b789291c1a1e4471e408191f2020454e80bf068a21e205fc08100aa23e40378a9d015704047f091988103094c040834911f2015401b806f00a21f5c4888e37063a177c580408184a623e401b800500a202043eb891110663a8a040c253068e23e401b80510fae244471b8f3f063a20ac2ef8f2e80ab015435a8437006e0014037805111f616943eb802b04a611ac74e89110d3617f43c740558d6a10dc01b800500a201542358e9880ab015421b8037000a1ad474c40558d6a00dc00283471c5a00dc03789ba806f001c03780370a6e00ac2a086af00a223ec29c80ed00aa020439f913b206a02ac48a864b0db2053443480f8815701bc01b853900a214dc0768055010240d447d86af01f63cfc36c819b10d219cc343408191f6219c54f405580de00dc29c804100a214dc076802b0d5e00942e191772276244485180fb069206d48834037800e01540d188fb006e1abc48880bf01563cec02b808103963b8205fc055122223ec05f80370d5e01bc02881a70fae036c07d8f0d11c6154c36c41a788ea01bc39e87530eae44bc07d8f0d08aa1a540cd40db80aa244405f8725006e1abc037805104ea1f5c381870901f644bc06d879c80ab23ec05f806f006e010423a8051028e1f9c89d903500aa45dc36c819b0ce606e40038a37004a21043eb8454834700dc0378867206a01540da86d9033619d40318cea80ab01bc01b9035017e1f9c39f88fb08ea1abc028800715ba0aac07c87d704860b046d88af100a903e60038b5b01f6015602a8f74817f23ec434806f006e010405f814722ee03e402b80251e1e1af418a8e1481f301bc81a913b0e7e21a423a86af00a203e40a68841180203ea0a6c00700a22d7479d8f33109201543eb874d0e2503e6003802b10d2014404086d90c96245422a87d70e9a1d4c4d98f20817f21a401b86af112a02ac02b89111dc23cec26981ba81571abc78280f91e1d00de0288037015621a426886af017e3b546008ed2817f21a4357814d0b4a3cca055c6af09a200dc02880ab0fae3b4c0ba8f02815700dc26886af01561d4c3ab8ed28157134435780ab10ce3c140ba8ed481571c8426886af0fce1cec055802b165e2cc43898509017d02ae35781750eaa3c0a01bc06f00a202ac1a1802b09ea1cac01b84fd0eae1d2c0d188670fce069c36c86731f89069e348868d10a900de037805101560d0c01584f5036a090401b80e504ba069c0669013058201b20dcc7e70e4221dc7e240ab89a206e40a680ab005505363ab814c81571a3c36c8673036a06ec2df8ec7117622f474a80aa8377020424b41b990d213440d180810d1e1b6433981b91dbe1aa476241b990d213d40e382551f1a34443ec88bb1e79068e01584f5034613f43aa8f0883472d345a781b501ca00dc03191310d8a069c0cd419789ea284a0a6c89f04a213f2037c14d0ab201ba0b9c5e10cb102b6002891a80e7001431c406f80de01443eb806f029a01cc2818f4f015a051c12182530ea60c5419781730bba21620b9c0ad028e0534039808103261abc0b98cec829b01bc02880ec815b23e4039806f00a2001c3eb82af01da02b43c882430ea602041638db91b6224a46dd407380de01442d2807281f31a4436c864b037501ce028806f00e603e447c802b0fae0abc05682430ea60b1c6dc8d9310ce15bc0cb40f980a201bc07681a3092a14dc0a3803103260144037807301f21b540a6856f09a6001426a804d002e0224046809103fa07cc0298cfc829b051c018853703260144037807301f21b540a6804d002e06e4044808d0d6a07f40f9805319f105360a380310a6e064c028806f00e6))) (q (q (ReplayFast.packedGroup 6 0x1d748d741d594ca28347f641d38b8604ca0e0cd110381073e26c8e7483971d748a141c98b12145a0e3c3b1078a01120e0c5251f1906f6270863e8377046417d41b98326047a09dcda1042a04ea0d9c2af0a8644aa0d8c3072345069e0458146834701b474441879b421aaa0b2c7e72039058643d8fc482a700142f08638825b1d8c1b39082818706ac114409f9c82473a04cd13b206a178c33140559bda014e18f8591005501460a6804f0295007e13f844a8017014c02a80c3055e362c53390650132002c028801f0a6e150c09e802b028e138c3e8809f058e088c0b0401f80aa002c00f81810e36014c06182af1b1629947f88a6d20161d747748eb9063e04b40a540c3803e02640618153030e05d40b2812b0337001411690a6830f0154005801f03021c6c0a98fe100c6038c029875d11f6032c74482a5086e341c11b8eb906b6052a0b2c0550016007c0c0871b01c6066c0618053030e00ac53285371fe228342558383001205640a541538186014c04c801f00aa002c028816502a61f4443b87551d4e061c0158a670a6e34bc2b58d6721d1059600580e303460154005801f03021c6c029875d1b163ae4532831f02ca052a0d1c00b01c6007c0c080c300a6066c6b38099045a001402a871b006a0aac0a5838314ae04e40c384cb02ea12b42d885c31281066e02a800b003e060438d8053142234bc5068a670706362c18f82ab1fa10606720822e81fb08b487440c380c6002c071805300aa02640a3854d1ee244ec06b808b054a170c0c48d8b14ce29948328ff102b20c547d5405380aa23ec04c800b00a21cdc0a3805301c6018c2a68f71011640d48d6825909c61f4418a835b1c6e0d8c6f4405381321cdc0a3805500160144061853700a6011c163809f0fa2138c015409f83260abc47d8cdd1b6e1a7c8b681c080a7026439b8147003e014c3778055001645dc07e80ff013d03f60a880f5062a193c8fb835501f9027e37280990e6e051c00f8053029a064c0618fd922ee1ccc29b84c50996014402a800b09c61f4415786f111f604bc4d4906508ae44a44f9819b034625ec0308315234e060404f41a38dca026439b814701863f6415780550eba002c0018487026a1dec1c1827b135d066e09789a908ae295424784890362000c28786a1026a16c2061c0990e6e051c0c982af029a23ec10e824714da299453780d3201628344fb86a5018505868bb84a08187026439b81470dca23ec02a838301fa0c548d340538e6e002c002822d004713840b0401f80aa1d7447d8099001622ec38c801f086a014c5328139141a2a948d7893304fe2184434806700461cdc0cd854b0f1e01342ee85a30185008e00f843500aa23ec45d805302722a94499886914da402c04c800b0346008c77485370a8604f2011c02300aa007c38c8eb88347015400f8053086a23ec45d8139154a24cc4348a67227e2c12011c055003e1d740298a65141a46bc13f80670f7e143c4f58023086a22ec00582a5055e09c40718353011e05b418083a480a7008c00f843500aa1c6445d88fb0016014c6c5818721520a9415782ab099614dc0718063019609c409f8353070637840b68a5b14c244a42878e41107627b45558489074a1ffc499405391f6002c0294023803e015438c88fb001609ec5af8a570272008c029c7370336153429b91968047007c21a805511f622ec38c827b16be44a4555893310d2295c8a581391b160abc582401f80aa1d740d1801f04f637b48d782ab101d007e0d180550016007c0118d8b055e33a2011c53700aa22ec47d80990016299409c8a0d154a1efc2878053126621a409e85432365007e0d188fb0132015400590a914da29948058a0d1dd21efc2878de10112023c0a6801f0042008c4c785a11d19068e47d809900161cdc0a3819b0a6e15340a681931166091c069919700aa29b4532900b141a263c7d487be83371cdc37780550eba0264005813d0346289c0cd8a7904f644a48d741a38b7e12020cdc055117623ec4f28869144e143c5028053154e24ca0c3c8fb06f242a2029c00b086e014c8be409980aa1d740058099086e03d4029843501fa0aac4b78a6502cb3fc4096c35b01df282412f827b2041027e07a80fc8133015404c80ef055e027a077c0ef013201543f0831711f20abc39a812d02c903be02a800b10ce06cc38d846f01321f8415787350eba274c0b2409991f20154005806301320d4c07783170fc20d6c1aa91630e6a37b43808271054a027c0b28a6714de29444fb883910620fe42e1886703121e9c0d9864308e214dc0a0409f9176218c47c809f02c903be47c8041153a3f8204cc0630016038c47c8055013227d452980ef054a059639a8d8a81df27d452989f31a5e3dc439c80ee8133018c00580e311f201540c382a51ee21ce40b28fe1063a29c41fa8d2f0312299c04c80cc82cb05940c3c8f9062e0fca0b2c00b11f2038c03182a5018e062418b83f481df29c47f080cb013314dc8544055801614ac04c80e312ea0152037c18918e20fca02ac16501de05a404c80630016038c037805511f2350c7b282a71fe229bc4f88b970a6e0fcc1fb831d1a0e3a220b2c0990016038c29582931bc103be077809982d20262092c52b01ea430204fd1751265026602a8317013201bc02a88f9030e0fcc4fa911d001614ac8688a748133) (ReplayFast.packedGroup 6 0x22dc8f742bf89ea0952154ca19209e284480d80ff006a0dbc09b82f302a2062417e80d909ea07da099c5c30016036c15480ff062a00d4003824f1432413c09982bb826e05440c481f6856700d409585c3001603dc43a802b0a6e1a5425485f31422406c823898505fa0f2a154c2a3001603dc00e81431fc20854095800b10ea036c16682a916722b0c30e8b28855305d4003825485471cdc1518d2f14ce150c06d875d055e1eea151c0f7029a002c43a87370a8626ac25784cb0b8604ac31e42199406123a0c3c3170fc220e45428a8714fe3f2c10c40f7862e1f8406d800b01ee001c47e8735030e3f2c0de8839150e29fc10cd0152036128453891b7011506f62e185c90b96001444481bc830f1cd447e80f701fe0c5c3f0800b13be2a14608883106aa218482340f7862e1f8406d875d000e23f439a80f708e2061c54286f503fb1c6c0c04187907220c42e185c510c2196207bc0f706b6456207bc0db000e073c38d8ff70e6a23f43ae83170fc203dc2e18aa10e061d0c0c382191822003c00981fd22b108664ef80c9151220c443080d9034711bc38d86f4830f0c1c19884d681ef0c5c3f080db0eba001c47e873510722a1453f911d1f96406c608800f0026086437a871b15da3e2c73a40db8016235c06d89df034605a407b87e1062e061a14ec02f006a0132147c35306ae1f920d1c0db150a002c430887511fa1cd40cac7e11311061e17a82fd096d05660f784b681b7061c5298fcb223a002c46b80db06b643443b082ab02b2097c509800904f623647028df912de013206dc00b030e222446b87250dbe036c7e5819514e229f400581871112001446b8725051e14dc29c8f2b207a068c4b68463069612da147cfcb032a002c0c38889000a0a3c2658632851f002c146c889043f0014320419581b6061c3c7800b1112294c46b872505260c0c1bc84e9043e12dc1838de681b7061c529800b01b604ec12183030a7e14aa06dc889000a3f2c019854313561cdc06d84ae830f002c46b8725030e0654139c31501fe1cd43f085c915022a1c53f9015203612848db8c0305f5061e139800b0e4a03dc47e87350fc20c5c146828f030e0c5c3f0911d14fe406c17d800f052f05648ac418780160d4c1ad8355207a0a4429f8186851f20e4418820110c212f2146ca53060603da139cfcb0e4a03dc2e2827302564422139c7371f9644740058539048200242528159241e40f2127c7370b8e00d412040f78fce002c07b4231899614dc0ba871913c505862a6848081ef21d4408401d828e093c139801d00731564146401d8fce21d41278273051e051c26789ab1a5e299c50c896914223fc42a1814d01ee179c2f6801d0abe163c23b806900723f0c3b3829d0eba0a5c37b884f02c23fd43cc41618e761bdc0ff814710ea150c39b8161043e08c412b85b50fee3ba4227421f861e087a0b0c1ff137e247c0b042978fce21d442b829723f1058643a87e70dee1cec12b830706a225640b042318f9608c43db8257054a0abc47a8320853b1fc418c401d828e133c3f38875135628644b48a111fe2150c0a6802b003a00e4382885723f223d40fd403982023e9403082ad0ec2028c0698fbc803b051c26787e710ea006c00e803909f61d2c212885723f21d6c14bc8f503650a3e0a384cf135628447f88a010a8621d42f385ed0fce143c1428289051a14ac38d8489020200ac2cb90471fea08541478fa5007213ec0878d1508490a3e5a38615169d0a3627a802a851314740038522850b140c2af4273828e093c26787e710ea1cdc2f385ed0b863f841398101070a215c8fc88f5120209f42538d2f14ce3de47d286fd08ee37ec5fe81ab028909f67f085370a72095428e85290356198a139c147099e3f840a387e710ea1cdc080838510ae47e447a890104e600f429c84a704eb2fac7bc403d8202018c0718a4708ee1524286870d007909ce03182431f4a001c23b80e3148d093e117823d9c82001c72b40f7828e1cdc2f685c3047a05342a184af142203dc12780070301093e46b87c70532395c21f40f79fe228b401585590abe03dc3e6850300d212cc0438089063e3fd4143424b90ea1f9c408423d828e1f9c43a87370496215c8fc88f5049e09b4516802b0a6e129c6978a671ef2085411e870b0599093e127824d0302001c27e849884971c1438382cc847b093c126824b047a0acc5b9426d8996133c269825c84d317bc06342678a6e1534267899884cb11bc38e8c311ee609762a6802a84b3038c7b1425580c6190a123c50f09161244266871b0a55090e39288d71b42200a120c4af140e12b211fc4cb09a6126211bc7371ff108d686f8737239508ce2658f911f1508c610e87bb11ea1ccc39a8bc0845316d40ba85b0844b1ce401984ac843f0a2c10f422185b60b1a052c0d3014a063c07a42018b86080210dc7330e72137a10cc7610556099a10bc45d10fd08367b482a111b1081e37a8a848403171455041ff81e2173a0fec2ab0ec2460c13341fb855e449a0fcc2a906ae3dac8b790d083ef1b5c0fac0f5188107ce8fa8463086616fc58d82cc83db009c10386da83cb26ac7dc80148243156c34a812083a3177c0904171800a03541f240b58056001416683db02e2133456180b5033e3a5462040b583a2079456a80b5156907ae2a691ac83b71bb4379883083af)) (q (ReplayFast.packedGroup 6 0xa2429b817d063e2c4c219847901761cdc2aa852b0eba1f045328a6f1fe227dc7b383f9062a0b3208ac02b0482099c2e1811480a307cc061802b0a6e2404482890711ea05340c78289050a156c23a81470a5614a42c485850326423c028801f00ce3e941aa802b097e011c0a3855b055e06cc0428e1b036e31044a78d6f1aea35cc30391a0836f064c0db8cdb1932077c5bb41b3964a2c4a0c7c02b0366063c46e8a0b0419063e06d814d055e00ac29b828f031e15640dc418f9e56063c36b80f50b69063e14782af031e07e47b586d500ce27d40448457014906ce0158537000e06cc0a3854703f60614589908f0fde178c4d841fb8326001c0a682af03f6029407a899308ae3fc44fa8e3900ce0234459835505b907ee0a6808700a2007c03341b38eba001c0a6873703660b242678a671a5e466c12041f3818608f424b40c39202241448388f50996030c11e822f01ba07cc1aa830104921cdc52681fb0a7a3e9c576821308660aac1b68b0b15c60b5c160424986aa08f4117814709b21024003901b1a8627c416e811f03263e9a0f9c23d099607cc0f2806700c61d840d941e5863e060c46e808704f637b400381e501c507ce11e87b309b2001c46e8d1114c503764c380071425030e483803d0b1e132c48388f501860c7c12c81f301ba0b8c106813d0eba06ca06ec31f04b207cc38e858f08de132c031878f0e6e0b6400390031ed20a8404280dd09f209243a887550f3e379c385870d04ea0b3216cc31f041a038c3ae814b219e0aac4e680ee84b30c7c38e858f099609643ef81f305b2477c10682e90a1e072c50190b684b30c7c15784cb03e60b64106875d036606e20f9c35b02d237b403380070b21030e2658901120e23d41aa825901860abc0a681b90e6e26ac2a18a111b52406c81740c386aa0b64180858f0996038c1748737149e28b45268c5d018610cc0f9846306e22c2a174c0e3028e069c06b82ab0312047a16cc58f000e13d41718d43028e010408f8189031a0baa12cc3550b1e132c12c82e305b21e3c58282e582320202171c0071a861f7c38e814d05c206e60dc814685c314fc00384cb1f92276c86a82c7218d096600287df0e3a04f439b8259055e05342a189ab21ae28647b189690149096600287df04b22c1416fc75d0346277a16ec18d244509d639b8d430ec206cc16e800504b2020429c827485bb1c742df917e81f3150c07c4239800a10244ef8fcb04720902073c4f301cd0b667f083550bc226ec5828afb1602406c0c4843307bd0b563ef80ff05ee0bec09b82fd06a6063474683d285a705848da8007211e3da4688851f17590b3e0028239026d0b2e2ae817285930abc162c5430f810afe002855d12c5066606980d503310ace38e846f0e6e216c3b090cf13290aa652d877e8547053439b921883eb001445b88bb120e479a0e6c0050312062c0fa4199800a24920adc5dd00e5043602680470032177426a831f000a112431f810d1eae220c4428309033103de00280d9099603fc0e6817d0546056c3ef871d000a132c26680f5041e3db407b81cb14e50a8e18087df0e3a001426590011a7e0be431f914b0bba29cc26680f7120e3cac84c41cd81b20c0407f87df099600ac29b814d039a09e486387e5200234fc20c841105f221644ef85c30bba3f2c900427980ce0c043ef871d0056230c8c380070eba177413c827d14e629e48a59129073610e447583831d42378c1a581c284fb230c18087df1d7d09e646183010fbe161c8228f97010e049c0b68a5714c2452c4f69091073507360c5814d06b2054e03082ad039903de002827921b9036606c84cb02a503660a384cb099e13448f0406f8082001c412403d80de036c00380db004e03dc0a380d90b86073c38d8355062a1d7401e814d0326128415785d71352419489489f307e20e441c78778807b009c07b8147007a03642e1813306aa0c5406d800b034e153413f82ab1eca038c12a89cd1fe2062483289f102620fc40a884310dae3d72099c4b9097e00aa06cc355007a03dc0138147062a03fc39f800b227628f45478381055e064c00c804707f60cbc4f9834520ca273c7c9810c807b03dc01381470e7e036c00580050bba01345478047000e13840b1402781ee00f40028027001621d431d406f801603dc43a9046807b03dc0058875208e036c0038181004e0a8c06c8b0108660d54099812b01ee002c06d88750fce00f44f881011fc2036c005800700c6038c1c28a8f070201ba01ec71b02021cdc003800b14023fc47b382cd070a11e442a8905120200f4287827d14b21232099c0270546036458081011fc2036c07b800b000e21d450c89f700c6038c1c28a8f0702411c1aa843300df0c4c03783f481b3036c005800701fe0c542e38035049e28648278137031a1b5c06f40278b860a8c00580f710ea009c00289bb0bc2411c07f829d06aa03641208a111432406c82782f3026e0bf40c68d4a81b303fc00586ef05f6278480a8137031a037a013c2a3025604cc01382b302020d6c06c836d02870c347ef40d9961e2c3416640278546002c07b817501b2093c7f085ed020200740a1810f00c631743218185069a009a06cc13306b6170c151800b01ee21d43f380db1422036418a82a881b327ac0ba88750fce3f84080801d02860afc39580d90f323f1408782fd04fe) (ReplayFast.packedGroup 6 0x419489f873f08ea00bc3dc86ef03f628f48bb8849108203fc17c89a705fa0c040be8725011e1e4c40d41fb802e006c044808704f61e140b6817d0f563dd2049c0270016008c09c814d031e01840d581f121a2274447a90df03d607cc80591e903f6005c043817d030a024a0fdc0270016008c09c814d031e01840d581f121a2274447a90df0ec2077c0d981eb03e6402c8f489cd20ca24344858a3d22ee178c07f89a702fa1b340438069216507e626c849883e714fc10e41f18046400401741eb8272009c0058023031e00bc5328ff103d506ce0d98beb049d077e09c80270016008c0c7876121be00bc0ef81eba00243420efc8f5054e29bc0d9821d037314dc29f813c83671cdc16241ab804e002c011818f0ec204e486f802f11ea051c80087370a8609aa0c7d0c708321f9209cc02f0046009c00588f500c62a443b081390e6e063c07181ab035e47d47f090010a6e031c15287c114ca3fc44ba825e8357009c00581ab099600ac29b8139006a1cdc47a802315221d840c780e30f6e299c69784af0b861524031890d121621aa0d5c0270016008c09c80350e6e2a443b088f5035600ac29b8fe68357009c00580230272063c50980e30b1e245c0938de100b200fc0d584f1036633c20dbc84f10921c4a0dac7ef238506ce4428005031e038c0318027001624344858a470ba618ea0d5c0e300c6002c2c78087024e016427d87551f4e06140498e70831f009c00581390e6e008c548876111ea14e43db8a671a5e063c01a8bc70ac612aa0c7c0270016008c01781390e6e23d429c8a910ec21edc5338d2f14da3c6c5328ff1031e06bc0ae418f8a721cdc0058a910ec2018c357823f049e15fc25581af1fc2034c004900104d104e60318023004e002c486890b028e01443c78041017603ec0938551148d049e03180cb084644c207dc23f0d5e010423a80631d2a03840da815101f6318408ac1b50d5e163c2d2843d1dd903ee24c86c50b4a2d6a017c0230d0a008c15080270016053486f8ebb005e14dc2a1853f027a051c092815101fe062c074899523d22752074d065025e0c2c0c140c38eb61d841db402f804e002c01182a11d76437c0a688f5043a29b480580a301a62752011c007005e008c059c4d9092d008e013800b000e00bc028814d028e23d401180b301a603d406180fb027a14dc82287a3011a045421c80e9080610341384115805e008c05980c3030503ee0c588f50d6605440c188bf087224dc4e181f08187051c013800b000e01440a6801700be019c0269177055a03fc8fe40b38046009c005802f121a242c0478089002e01a451e85e31625008e013800b000e00bc028827b00450146031854d01c63dc421180d680471c6c0178147004e002c003890d121601447c782ad117e2d7c033828722522aac01180b3010e05f4816818b030a1acc45f88ef0dba3482059c02f004e001c00284e10bba16d43e888830c7d008e01388f5137e03d421c8933126e2184359802280a31c6c017802700161d74003890d11ea014445f8b5f14ae44a409c900f1556087400a8537050e00ac09e84e30fa202cc07a86b3087224da059ca150b6219d436e817c80a3053438d802f028e009c3ae80071bda005403089d10eda402c45d91e9061a0c7c4648fde805f014447a802f224e030c26780050996150c39b875d0f72299c697814d095e170c059822d0c7d02ce061871b00a223d439b875d01661ee2061c02f00a223d489384cb0e6e1d743dc8a6708e2001c87f8ea681631784546406f854a1cdc3ae80070016150c7c782ad215222fc0338a6714ca34bc50689ab099600ac2af850921e209ec0eb877d0ef211fc7534051854a009c00587370eba243447a802f0a863e3c15690a9117e019c5338a651a5e28344d584cb0056157c28490f104f6075c3be877908fe08ba017c0270eba001c47a80631f4e038c8ef8087117e10e47cb82ef01ba08bc4348bfb024d009e47a8907120a2404061802b0a6e07cc0288063004e3e9c0588a5d1bc2021c13d818500de001c3ae81eb0a92291c8478479005e0aac0c79188805f11e40f58737005614dc3e08a6714ca34bc7f88115005e099c002406f84f6036c6a18293051e3d9403782a70e6e03ea058cfa700c600ac07180b7000e036c6a188dd051e01bc2aa84cd0cbe0dc46b7406f828e063408f402780a2030c0158901120a241c144802701c602dc05880070aaa01346a1853308ea08fc573908f09ed009e14481f308de030c0158537120a241c47a81ab00de051c01387370aaa1c743ef852b0eba274c3e0406f80de0624144805100c6030c0158905120e06340be8085036606dc003855505421e3c35e828f062a0db411f8de4836f240c62041b380a2018c483806f031a05f404281b3052506ae037818900a2018c48382a51a860aac06381b31fc101be02881f3018600ac4808905120e23d403782a51a860aac00382150a5206dc03182cd1fc211e406381ab130106de48388f5120a240406181f300a201bc6a182ab0367241c0f9800700a2069c0c7d187004d01be031802b031e021413d81b30e7e051c03780db05420d5408f41b38512143c237802b0a6e1cdc2aa852b0eba1c6c3e08a6714ca20ec6978a0d0efe06cc000824710de1fd401341b380560904133919a822b11e408a802f805e00241308d44831f)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc679418581fe064c18a80a91706084a084c73f00ce0a4c3f290c7003603ac6d090930822105c1ff802704e2026c2ee89df0df616fc2698a5523a206fc54940498fca431c6888e570932473c86683cd044601641108049082212e401340eb9b4203ac08483b682cf1c94472816701721e92084c1c101d6368429587e50526019c1b5808d011206142d3810883833cac29583cd0e3e1ca437b829311b222dc0e082430e3a083418087df01d6431c3f283ff05620adc0c78067011226fc07887f704ae21844498881100e16fc049873514e60b5c1ae82d1187245620b9c2911bfa3efa056c0ad048104f615f80e281d7002c10682c103821c7423787df060203ac0458173067a04f40a381a5062a03fc10089e12296405453989cf0c22202a09ec3010fbe21948e2813c82e713840b18317027a23f439a89df01921bd454481db04b2231a0b1c00b028e157402685dd008e058c01340eb80160b6c075855d05821cdc0b98225806a08e2075c2db000a0b040058f2b03821ce409e89df01923f2c54482250996163c0758001095614ac2a18e70844b1f7c0cac317032a218410f41958e7202b441a40eb827a0324544914b14e6277c52a8739062e0c043ef871d091e123428782dd04f603ac3fc88fd032903ae09e914b14e627a44ef8fcb000a0d5418087df100e0e8c1d48861086210cc0b68659041e170c11280ea85bb002c795871d087e22dc40388610cb2170c89642db80160704160833d05a20b5e14991d1116e2362160c72505810b2647b8a9c858b13842ef807280df151c03742c18a560a4c03383cd0b4e0222077c75f01dd0afe01891fc850b001c8b041d583aa39d20dfc1bf1cad058e002816284eb1c941a04271860216f2135c71b1f0509a61d0915a84cf1ce491242638ec24862130d1e901c5096e3a08744828311bc0a040f9806603e2108c4f50421047e08f803c84b321142ee424d8a0a1c92124c7390e61091e41b82fe843b0ab42614213a31600f2100c0310bad07ce39a918e83e300c44d34135826a038a0f5c031205107a633f803c83bf00742f041dd820248720d8c7e7036101fe03f800483930c3420a408b811611d440241b988e61b120dbcb05007906d623387e683671ce413141ad8e3243ca0d5c0051a79010e021830c8353436401e41a5881200f20bdc01b057d05de653800482af132c0ab416f803622620b5cda1223d05961aa916282bf165475d4143964e001209ec9f9007904e66b0803c824f019c28c40fd8036370a076c01b1781026e00d8856812f006c813409580362152049c5c9040101c600d880880df1dac038402f8a92245a013c01b10b1008e42e801b804e002c4868023047a0a24017806f003615542dd802a8037009c0178007004601bc3c187910f2a08f423a873f012a00ac0768755049a0b6c17384ff0f1e01340dc90df0126006c09f8da301aa3dd445e8e8c812b11d4013800b005e001c011806f0f1a1e0c0af8289047a2434451855b0f1e44ec13686af165e06da037c027004600bc0af800b051208f4486806f114615542ad878f04da05ba037c02f004e002c0378095012e14fc0208126812f02540378027001600bc003802302be3c0c35786b50f1e437c6cf842318810256013800b005600bc003818f0ec2008c0af823d11ea1cdc29c84f51e061edc35a8a670b5634bc5e3406f804e008c017815f01a6024c74a806f0d6a14e47814093804e002c0178007031e23d40a6853f0f4501be0a38e950f1e1ad48a4402f804602e40e480270016008c2958529121600bc0378051012a024c7c788bf11de3c2c04d8bee812b009c00580230a520a24486890b211d024e011852b005e01bc09e8097004e002c2948903051224344858095012628f204ac0950055025e0138023047a143c3ed87e70b7e2792049c0270016008c295852912060a24486890b1082178c3318065012622fc4778f351e3a185479e4095802e12e44d88663012622fc4778f3522323cb2049c00b06c205dc0bd86b302d6108c6d7406f805e009c005802b0996008c11e852b0e361d74287890d11ea1cdc0378063024e006404987b914ca28344a883830285024e013800b005e049c00c80230a52240c144890d12160a9406681ad034a103c20d8663012602545f3409381263a6404ac6b30369024e005843903d207743568e5b1982096c0418d5880df01bc893402f804e002c011823d0a561c6c3ae850f11ea14dc017806300a21cdc8548a65141a1efc8ab877b116e22fc13d8093035e3f840638419081a0c341e84093804e002c011852b0a1e23d429b802f00a21cdc8548a65141a1efc5338d2f0b06240c2b5824f01f900be29b80270016008c11e852b0e3614a4481850f121a242c47a814d050a051c049802f00c2025410e8a65141a1efc8ab88b7117e059437c83b6812b002c7c78095117e23bc5f740938016297c5369157043a22fc7c7402f8e36002c47a900b005e3e3c45f88ef17de025c692840f083640b47508e5d06fe3312017c00b043a02a45328189031628348ab88bf0351008e013800b11ea008c09c814d21be063c3b080610356077c0d981eb03e243444e8900b03e647a40fc8093005e07ee2da858f0b6100be013800b004604e40a6818f00c206ac0f890d113a223d486f876103be06cc0f581f3201647a480789e9139a) (ReplayFast.packedGroup 6 0x1cd418d813113521f8437a406d857a0ad412b4037834217ea000c001006e2a42000c00101b501663ef803c80931c640004039861a0f5a01bc00101d6431c152853f0092299c01b813b0e6a091c01c87ba80930004075913f1a5e01240ab89aa80931f941a9800102761f840919158807300041218e570a1e03ac06d853f218e1f9420b835307fe0a9437386f3006e04ec8ac8031063603fc17d89df14aa115c64e818b23c608fc0c8403781d6000406d853f0e6e055c01984ab155a288450c89690ab200ac3f290c707fe0ac4152818f193a00dc06a818b1886044c46b8889000a259a01bc00101b6431c3f2841707fe03ac0be812709ea001410440018002019c14990c701d6085472b8127093206e4044817d00b2268c0574001809203ac6d0871d000214fc01c800b048e218c1db858b14cd00063f28353218e0a9402487dd01d6085454882b911fa00040369159023e06240c68e95006d01b647e84cd0a721e0416680b51376163c801833115fd00060248a9111fa1c7439a87dd01d6219411f85bf00da171429c826700023192036ca91009209cc8ac4039809203ac29f80b110ca08fc2df803922b200c4024806d0636029c40040b181d614fc38e87e506a6431c15280490fba02c401985cd0ab20a145088a190056062480d896905c205c405180a7001e0be2058c0eb0a7e1f941a990c7054a01246d0821522b200c405888fd066e0c7489c40b1a2b200c486382a50fca01243ee80eb07fe105c053839b23c6277c0c584571939020612281e30c9205da02fc5c91ff5016e4f78830809301240758da100b614fc86387e5076e0ffc20b82b1082202c404081470ab2017c01540818092016c075853f1b420edc3f290c707fe105c20880b1054a019c149814d003609c44ef8a551f96115c0408c9d031605f404681270b7e06fa058c01b01ba057407b80ff04e234fc4ef80271f9610842ee40ab90fa21ca053c2fd060205ca02dc049029a03ac02d81470a7e01b618a80ff01d6368410a821317060cda02dc7df009205340758559014e00ac06e871d05c1012602d913b0b8617a43c78147009203ac3ef80ff01560bf40588301062a002c60282911ed20bec4f08ab100da134c5bc821680db3da4036812d1a220b4c2968bac8157016c0a380ff0fbe44ec2f4878f0e7e11d4024801b01d6368410a8a910016301418a82fb13be452c52a8a73049a1c4c3f6883d109a37ac6e280ab1ed22eb41d6850f12ce451435f86cf05a502ae020847501c9016e02d80ab016301b418090928157002c02d804901d61f7c1808c0501560c5404080ff037502ae036816b01d62bb405584f5016d02ae0808aed1fc201b40b580eb0a7208542ae85e10c7a2bec2c78b4f1319016e02d80ab020202c4062c00b059502ae07580ab0102284480d8315114102ae03680c501d5016e036804901d6016c05580c5a1261f7c17281088157012402d85c7006a03ac2688737049e284450c8aad2036413c5188b79149a002c7b4845d062a0b5202dc0eb09a201b46d08aed0fbe1c742df880b14e629e48a58a55216e123c1498a9102ca143c3d681828093045c024806d0156368487d8c050fbe016c07f831505f6277c7e58a5500163da409680eb0102031489d878f0bd22eb428791450a5a0b4a08bc04900da02ac6d090fb180a1f7c02d80ff062a0bec4ef8fcb14aa0a4407587ff01021e3c0df818281570c0402480ab00821cfc23a8da1042a031438987ed01c9042607f89850e5903963f28a911f4a040c1b840c580b6218402480ff0fbe44ec2e1878f0e7e03ac38a86fb1a22026c26985bf06260bdc4ef89e114aa405424781bf1522415c7d340ab80b6012407580ab0a721cdc3ef8301180a053c25840ab80922a4202dc04915220124863805b015602de01580b7029502ae024806d1b42016c148804500163da4075814710c2006c576810109ea00144b381c723c9016e0a3804900b6031408b80eb0a721cdc10a8aed099a02ac2198b170599031602490c700b6031407581470a721cdc7f08a7d15da040426680ab09820512055cb010156170c18984a7023204e202dc3010092301400580eb028e14e47f08a7d00da218400d802b01ca23340c2810912b2118c0cf901300b607046e38dd918560dc431185e10f9d061601581db030a400c57641db833e09bc2198e42830b00ac1808fe100da404c02d818503830c4454c8aec830b37746e783e919c90396024802b001603ac0a38861003603944b3800509ea2bb2072c0490056002c075814714fa218400d80e4821304240a340e581ca118c084c25104a60d1c27e85e1004d03960158fe100da03ac0cf901301ca080c4b187c309f22bb2024c8610092431c0a3801b0212002c05380050bc2009c19682c704424152053c0eb0ab2431c152853b046e28644b480a7005605f427a81268213051c0758559218e0cac01582b1004e178402fc4f5024e044c0be404981d614fc0a688611b420424001805f0b2a011487890df00920d4c0c281c10996134c2ee81630822009a0e0c71d1b4201141a980ff0fbe03ac0e082f913be295422b848f091a32742df850f0fd231120e0cda10e3a03ac10a83010ffe37f42478a77066d061638e87df0e6e133425887ff18a504263ef80eb0a7e05344308da10fca019c86f83530092061484981090602)) (q (ReplayFast.packedGroup 6 0x8c403a84cf0e36278a03ac0130a7a1bfc24d401d802604047f08009035e00749034059806e004c004914c803b00043b0803705a204040098fe1001206bc1348a111f963fc4542801d00ea065c02c8037002600ac03f8b2d16560b3203fc6950aaa195c2f840758002018c071852b041a031c6f09001054a09ec12f4059820200dc00980090b86171454640378026002401b85df014100de080803700260e1455085eb00b2015c0f68c5c80b3004c0808385154217ac01b8007047e11d41668063000200ac1bc807500b209140bb86bf0c96193446e83590801016600481af02fa016203ac101028e007481f824680b33a547b68204806f004c004854d23e9007639a87e100263f8400481af11ee219c0f988310b860dea009c01309960074003853f00021d8415680370e6e26ac024cd2f0087299c3dd4037803a001c00082ad0a7e004c0048ff700ae00dc00285df09ae3c645148afb1842101c6ce81e71af900de00e800714260404009801d04220a0a019c00700021d8422087ba803b004c2658101003a13ac27080330a8626ac50b804300921d7486b89d90fbe066a00ec0130996002401b875d00b21cdc0198543135628446978a0d14ce02941958093030205d438d801d0eba1eec03d838301ea26fc2d386b31e05016601b875d002600240a384d90fc21cd4044846f0e3601ec8ac886f0102299c8e340378026132c01b80330a8626ac024c52b00b100de00081010026136429580490e4a00dc79588d70f3a1c043b28aa10bd601d2024c52b0026136423781470e6a3fdc23a80010ec21c748678527139a169c7de40378a563fdc23a800100c21d8401b8d3b21a23ef41ac85a703c100de0a3886711ee1cd43f08ff7139a294456481f2803b007405840138056004c2ac810103a20404004802b002615647fb8475000e437c000803700fe08fc090817d034207747b6820501e601a419382c315ce00a2009c02b0a6e004c39b80490eba02440568093033502b6024809109061d7400980330e6e276450b80ac812301243ae801300661cdc0ff8009005614dc052832b01260604095871b135628446978a0d14ce02440ef80b081231d7429b87bb00f60e0c07a859301221acc76940a588e21f842e284af142223140fe90308093004c019802b0a6e14ac024805901b226aa02cc0010ec2284450c8ff112d243447d7835901a643d2024c0010ec24604009873708e2040401585370fc20124021886f14ce08d2021c71d00860442024c7e10002018429580330e6e171402c84af231a08347958a110e2a3fc46e64013858a004c8ac802b028e14dc02491e1010301843b087350fc2002423780890e36068c18f817f0d0229e415380150ffa09ec1ea83cf11b60bf443283e280931cd40a0804880274564015854b0a8e051c080853703f201d400982c480eb11bc2958761028e1cd43f08ff708ea0834795835921a2273443787150e3a235c46c879d0e021c343b18aa10052179403280750cc61b2c1144013855a1d8439a88f700261f041ac91ff14c901fe2ac8080806f15640a387350fc2001c00087611fee040429b8009154601fc4338a67048a294401b4093806603643ef87191c5501663f088f710ce1714133404983aa20da009c46f00021d8439a87e111ee1f045338a5110de07cc38e82a101261c040b34009821203140098059007a00242df84cf00e60004024854304d501ce39b847100b246e48ea80030431002608081090e6e11c4062801300b211cc052835b23721d8451f800f0012018437a8a1114fe0b341c289df048201cc38882fb0b860c4c07e40a582121cdc23880c50026016401e800115da1d740e58007055e00cc2a190cf12fe29cc86b8995142e0294120860101d50426062801300b200f40a3831710ca1cd447e8831150a29fc88e810900220a5a084c6f5147e1d7400040c5807a1c7438c8a1280e700f418b85c51ff5004e01e801300e61c7450940738026041c03980c4820f11c4237810680e71d8403940c5818a086c18b807306b6016437a89df237d004e062821b062e0404039835b00b200f438c875f00260f6c23886f513be06dc81b82f480271d7c01e871906b6016482f8a090026433c4e6407788e20d6c01e800b0e6e01dc16c4073801601cc16540f7860207a2024c03d0092000402c81cb000e29cc07180eb835a052a039c0eb0436000407b807302120c5c000805921160b7c09c4109800e000207bc007058901ce000803d00e628443ae88c480e70164033821b01d60c5c07b813900e62a140ca84cb135501ce0198fcb04822b342e180730b1e015207bc0eb0436000402c82de81d70c5c0808067042a11cc576810f00523fdc0758139063d03ae02c89df01923f2c5448233032902d62e48972816321d401e849c80bf11bc38e87dd0dea2a1418d805e81131c6c3ae873508de02d4044882f016102d638d80070eba1cd4237826d016a0c6c3f080ff0dea40c44ef8a1105f609a41ac808a81cb054462f40b78fc2081c61c40b5a3ea14dc4f1854c81632a9452b800711ee219c1c188bf126610e407a40898e36001c23780b1016a022405740b58eba1cd43f0903110de28444e682691fea4562058c71b000e1d7439a846f099e02bc04491590fc2460c7fa40898b9205440c58088815f1b5c053cf6d02fa03d410740898eba) (ReplayFast.packedGroup 6 0x43b087e71f4e054402c827b0532097c152805502ea009408584ff022a034404d87c311ae24fa02ac00f00123e9c35890350176018c1af873f08ea00ac2a88055001e021c523814300271d8c00940598012003c6f0805581f6092a010c009001e1cfc23a8f6f08de1f9c000803100c2434410e89cd01a603544bb817d005a023c0438017004245dc3d38f750bd21e240ec8025146d0146007852b00a2018c05d90350a9a00bc0718a47006e234404b40518012003c295873f0fce000401890df00c243444e689d120ca402c13080510f4e03f404a80170076011c191887721790146004800f0a561cfc23a85c30bd2178c0f8817d011e021c01080691eea1d8c3c290b30d9a08a2025c4710e6e279c12740398012033c87080cc8053003c39f85dd02dd006e00d800f801200a43ae800f006a172c39c8241142211c4819800900521d74003800f006a172c39c8241142e060438d89d88023019c02a400f801200a439a800700b223f400780410a9a3d540c3400f8012016447e8029000e1cd401c8009032600c418e800b00521d740038735009601445338a65001e00448329033037a04da02cc0090052001c02c804100c6024c2a6816101c6095401b84851eaa0c6c26584e10112016c7b8840b01220c7c18683aa80b30024014875d000e1cd4018805909c2136405a846f0e36022418d87e1016e068c43389a90b52089c07a86d70312067202cc0090052001c02c802b0a6e03740e6848300be01d2040c005014d017e004805f0fba11bc01880290eba1cd407f831b152a433c0d18301132a277c18f807b02fe0c1487280a880eb00ac29b8029000e23cc02fc735028200a202cc02b0a6e00a4003805923c2016e004886500521c642e4875d0e6a11bc05b405980121724014875d000e1cd418d81cf011201ec05087e1015e068c4d485a8807314dc01c405180120abc0c980310052485c0254039805602d40c34029801200043b080290e6a036c3ee91b704e6277c08380dd0e3a1bd2014c00900521cd401c805101ba395c03f88651f4e1a8c0a8805880a30024000876100521f7439a805b08de1c7437a8a9513be0c0418f82a102fe11a2014c735005200247b7805b11ae00e45388a111432406c82781ef00be01fc02884f50a563e9c0a8902280bf222425b40518012172c08e8ed11baa002481181b302a20d4c1c381c8805300247b7803900c6016c46b831b00821f8402f8175090a014401480051112139c27484bd096e05648978307061e03242e1806d15120344065883901c223d412b8967080e08aa014c009008211d408581510d6213fc39e8c8d225e2b0461e80290d1a17e2028c1750082018c46b80e31e56236427184e500a20954065829f081601b4445896480bf016c1468009007200ac2a9805b018e03fc46b8725063601d4581405b8012020443187dd00be23dc05280ad001200e402f8081014a23dc39a88630fba010402b848501fe0c6c02d86b510620c0453f835d063e0a8480d8aa5060a10c449c40a591ee00043b0873510c60292056c5390491029600487dd016a2a6c058408180123dbc02f8175063600e439a88f7014a02b40d580810d6a10e4004831b01fe1f8480082fb229603245528a89127224dc41c8861116e170c24f40ad8012132c2e484f50122010424240a580120c6c02f84cb007214ac05a8fa701220b2427040918012219c2c68cab2175020600488e5061a239c25b86350369017e000805f0fba1264237871d005614dc39a809080bf00e40048725063600ac29b873511ee091c533913f14a203fc3f0808106720bea01cc039014a00045098009015a0ab43b0853f0e6a1f74030803108de1c7402f8a3f000a264c0f580df015102b6004853f0e6a00c447b8247015a1e8c1318a67031204a452890b502e100e6004831b014a000405688d700120c6c00080ff0fc22774704835320020c7c01c40c78012170c2e4823a815b002415687610a7e1cd401888f701421e8c131818902e10296004852b0002018401887350ec20ab405280ad099602d4058824101f228440c58ff1018b05f48fd40b1801207e402f84e0815b002405287dd00020ab43b0873500c200c401591810a6e11bc38e805f147e07345ac40a58012000415687610a56018418d80a50a6e150c01580b509c202b42c688d711b209ec00a89cd13a2419480585a9026a1b5c7b140ad80122a14543911d08ae405409a85a902fa2852052c00900021cd401880a5039a098a052c0090636000415687610142235c46c827b002a0a9c53790b8814300242e487350b1a23dc5b44093800e0972048c247147e2992040c0090fc2398c41c883105fa170c43081b5103501fe265826d093101d600487030fd617d48974059801217243158cab187100de07180d7082e3dc200ed0631ee5004e5978f748013002400981af003a057403a8007003a00dc39b847100263f8400481af0fc2018c02c91f501c603742c780c709060a9429080ce80eb00740048013035e057450980590026018c0008761003a001401b873708e23f8400481af0fc20404050870f0bb617540a28075023628447e58d2f20622a14533871d0bf6091c430881080eb018c071802f0a56031c6f08a4703f6104420f87850f2622d200ec0131fc200240d78101240e004c004801d000e47d43ae8059006e))) (q (q (ReplayFast.packedGroup 6 0x34009801d8b7e0024002831501ed004e01e8004801b00240028193006211bc000828f01b61d8450e81530e3a273429f854306f220ec89f801c800b0024002875d01fe003438c88c306021f7c009827f06b20be44ef91290ef1004e004800f000a003438c80070026261c8c385dd09c209e413e808101ea29e48948382802700343ef80050e321d7400380190026022a00cc04b0011004e004800f00ce00343ef8301000a230c38c80ff0e7e00643d380130076011c430880714e629e48a5912905f20bdc18980fd0e1209dc13d828b050e075c0554019801e002423a800d0fbe0014461871901fe1d7400385c30bc604cc2f48fa5013e00bc23785bf04f606b45398a79218a403c7a6912903e23e1c0be80f50a1e2852009c00f00121cfc3ef830101fe1e9c013801906260bdc4f0901500ba0a0a006c00f001203fc002875d000e1f9c0c0871b0026038c006827f06b2008414e822d00521cdc01180950136170c18982411422286480d8ff1209e0bcc12f82cf05fa0a940c4847b0221008e004800f00521cdc00380e7045a0a743ae86f70e7602fc0d882fd061e01b401188530049008e0078009045a0a7407f80270c7a0c4c0ba82f3019a27840c49015059d0086007800901fe004c0068359000a09fc00380e300c6060438d846f0fce09b401180350e6e093c5088a1914023fc44f58a0d147e413c8998383091a21d42878fa7010e05440b6836f00420bb4507809c8047002400780e300c61cfc020854d1ee2121401b825502a2107420580ed0872311a006c009001e001400380e30302069c06780350e6e008c1168059031200340664023801e00240028007034e00d406780e303021c6c3f3826d0b8e093c5088a19141a413c1c1803910ea153c2c78281004617cc08285791a8a00fc0608051004205440fb4051801e1f9c37b87010e76207c1838b728047003c43a80cf1e72009c01187410e760c8c8d58b72802700240028007030203fc01880510052073439b805906b2004a02cc009001e00a411687e700b6170c1208a19209e0b3c189809b043e1bdc27980bf0362016202dc00f045a05bc01380710c7a0c8c05f84f300b30c3c12d4051801e00240188005000e060438d87e701fe014413f8ff5139a403c8328d2f14ae093c5af873f10ea026c04a80210626170c15d4051801e0024002800703021c6c07f805110ea01641278a11143228348278383189a03d202cc009001e006c00280ff00a221d443d8877042a001c0c0871b0fce11d439f805b0a1e2efc52b90c500b204cc2f48fa5008a0dac3b480bd11690166007873f0f4e03f401d80470626016402e817d0cfa04fa02ec00902a2052202dc00f001211d407f805110ea001400381810e361d7402d85c30bc604cc2f48fa5005e09ec5af8a57218a403c0f880c480b7003c004873f000a014443a887b00ce001c0c0871b0fce03f41898059010e0e0c0be8a5702a243140a440598012169c07a81c302a210e462c40518012006c0338005000e060438d80510b8e093c5088a19141a413c0f8817d01ea021c1c180b912064262028c00f0036019c3f3800708ea1cfc04d809506460ca42f181330bd23e94017828b050e015401580510b1202e4481804501060dac3b48fb3116a101420e88cb02aa082c3598f3680ab138c272825680a3003c23a87e70e7e02542f485e300ce0854015854700a2095c39087590e2641143b48a4680a303c402e402f80ce00bc022808d00de2c4a022c5290512423a017c36b0ed20112016c00f0bc617a43314025801e1f9c04d8027013a170c45b824115061de2010c00f0012026c04a831303a500362c7821e800b002400780010ec2003407f9001020e284c00283010fbe1c7417c89df223a1bd4868806a800b002400780ff001a284c69f9001053a001400087e70e4a00a405f824b146e0bf445b88d1002606ac21c8021004a37e429c86b514222ab485689eb1442143c1d18c4304f637ba012c52b01c63f941144021801e018c50984cb099a00ac31e852b005e038c2a785d3148d004e0078009053a43442a189cd02a634bc08d81cc801b0034001c0090602400407f87df05f2278455889df1f96447452a800121a2093c02091770006004c28791450479004e004807f1f4e1a8c0a886b10c51000e295816101c609946f080031a750036004900100023dbc00985c705a2093c5088ff121a2008427a802b001a3e9c29185550ca6195434a83751ca50036004800f0056093c5568a3105a2171c3f381510d622de41b788610626026c013809d04961a54471800d18c1008600d800900024004009824f14223fc486880631432413c16885c7006a1d8407f852b01c63e9c6f0808702a209ec0bc836f025e097c1898189054a0334217817506ea444407240138012003c7b787250fce400407f800108ea1cfc028835f004244ec2e18013139a20ec89f80550a1e00b42468fe905fa207c4108275004a1e4459940558012003c7b78fa700b201540a88299022a092a009c00f001244ec2e18041206a02ec031873f08ea1f9c02d801302ea0094242809b02a21afc3588c4918ea104c20887468027003c291806306be004c02f80850f2a1e2c5998f7480bf002474a81510d7e1ac46304013801e0d7c0be814316261ac4009405b8012003c00d913b0b860104031873f1ede) (ReplayFast.packedGroup 5 0x28640c0812b0a1e240c5008ff1209e1c6c009848d038a00640a882f0802b000c006800f001200140498057008212140a8873f063e018c00a800723be038c810851d0a52240c05c8f71052a0a6c00b82bd00aa1fb428886b31915006e3ae87190fbe0062002c009000600340078001000a0a743c7801b0fbe0c7c1508a1320421c74266853921a9006e001800f209100160078003001a00544e0806300fe0c7c15088dd010a40842878e570a66148c0698e950d62005c27a802b0a6e426c0024017801a003c04c4015801a000c0818870802734f4006c013000e00240068193002600c4000853f06b6054a006c0090006003c18f8013002a06640068031000e01ec29f80dd0036028c4ca90851a5e288408d804d002e2374287857b0afa132c35a810c802b004c00380030542004c11f831f0a7e006c3578021210a288400a91cd0aed00860048003001e004c29f807b05422704006831f006202a405181eb0312034c2248f7d2182082c010813f0a1e19c4856802d1479006e00480030542004c00680ff063e05fc7b483d907aa0bf418683530ffa1f7c88d40158d5e15fa009c0030012004c005803d041a005400887df23ed005600480030026002c1068193006214dc027801e80270024009801b002a261c0e682b3230e000200dc0090006003c00985430e6e030c07f8031002a07341518058802b002400180130a861cdc03d80c30092093a009c00f002613840ad40138026002400180ff006201ec01187df0e3a16fc01b8151031600a4015801100c2006c2cd813d026a45dc4ca8017135a03a446e8a270029006e00d800f00060044030802b006e1f7c03d873f063e008401c802502fe00540298079011e04fc032859912061e9c01690870fee20f44548530802b003c004818b02a203fc13d802f002a0c8c44089cd004e41942e181f08073000c6a640298006002403d80ff006214dc00f8061015226544c980291fe2162400a827b01d100de00187df00f60c7c09280f5029601840128e76805f000c00480ff006209ec14a829b002a01544e6804720ca45dc0974029800600240a5831f006226544c990651fe204bc00a917704f604fa012c8bb13ca353c4064023800626e2010c28900d2021a00fc003029637b40338589030500764698044801b000c003815e800b304c00440038012003406e80050006093c508901b0349000e0018007001a004e11e80b28007003411e822f00060372006c00f0012004c006801d0f1e1cdc002800b0aba089200ec005003e007401e401f800a000c06d400d801200140188193001a001c00980210046150c00f91868047003c27081628043)) (q (ReplayFast.packedGroup 4 0x2c3c78737053a004c26580070a7224240008d2f05561d84021400b8012008c00680050016093c508901b062a03fc00d87df180a0bea005c00d0006002c0b0800700c60a8411e81828017002400680030046004c265871d0b7e002c01a85c70e6e13d4627850f23bd002e0068003000a008c00485bf062a002c00380630542060c0b480ff0029002e011800d001e16fc0d380090006002c00282ab0026132c0d4911306b6273418f80ef0419004e007800b0026157410f40138026006400384988033003401180132302006c0b04013801a0014001800f005614dc009878f00fa006400384cd00c60c7c1508d4303ca021428780d3006500660118005001a003c001878f0e3a005c03b801e802f000c007800b1e563da40bd401380060034002802300121c7401585bf04da0c5400980070002018c46e80ff180a01cc00ac7df085a06fa009c023001a0024002826d0b7e1c742a685c718ce06a400f400b80160016001800f00260014186822d002e02fc2ec8070800b0034001800f002a001400380e300c60c7c042827b23be143c38d80130f1e1cdc3ae847103ea433c1544017801a003c0018005000e477c009830d045a3f7c00e84b6802b00140038987002700340018009002a171c01a80050eba0c7c07f8007049e006c8ef90211422) (ReplayFast.packedGroup 1 0x3c011800500060034009800b0f1e000427580170e3a163c03b8010800300240068005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529141 : (runProg 6 (evenMask 217) (s529141,get4 s529141 0) p529141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h10 h25 h55 h56 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u55 Z2787 55)
  have u70 := (R Z5873 u6 6)
  have u74 := (R Z5875 u10 10)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s529141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2963,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,Z3620,Z819,Z819⟩,⟨Z1582,(R Z4927 u76 76),Z1582,Z1582⟩,⟨Z2244,Z5616,Z2244,Z2244⟩⟩,⟨⟨(R u70 Z289 70),Z3085,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1099 u6 6),Z3853,(R Z1099 u6 6),(R Z1099 u6 6)⟩,⟨Z1726,(R (R Z5041 u76 76) u106 106),Z1726,Z1726⟩,⟨(R u45 Z2383 45),Z5729,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3238,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u25 Z1295 25),(R Z4442 u106 106),(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z1871,Z5266,Z1871,Z1871⟩,⟨(R u113 Z2511 113),Z5827,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 Z712 70),Z3326,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1504,Z4776,Z1504,Z1504⟩,⟨(R Z2056 u56 56),(R Z5460 u56 56),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z2760 u56 56)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2997 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z967 84),Z3689,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1598,(R Z4958 u76 76),Z1598,Z1598⟩,⟨Z2260,(R Z5637 u106 106),Z2260,Z2260⟩⟩,⟨⟨Z322,(R u45 Z3108 45),Z322,Z322⟩,⟨(R u70 Z1122 70),Z3881,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z1770,(R Z5098 u56 56),Z1770,Z1770⟩,⟨Z2435,(R Z5748 u56 56),Z2435,Z2435⟩⟩,⟨⟨Z520,Z3268,Z520,Z520⟩,⟨Z1373,Z4552,Z1373,Z1373⟩,⟨(R u70 Z1957 70),Z5305,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2550 113),(R Z5851 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z756,Z3399,Z756,Z756⟩,⟨Z1521,Z4836,Z1521,Z1521⟩,⟨Z2072,Z5485,Z2072,Z2072⟩,Z2783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3031,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1010 84),Z3759,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1631,(R Z4988 u76 76),Z1631,Z1631⟩,⟨(R (R Z2294 u76 76) u106 106),Z5654,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩⟩,⟨⟨Z344,Z3175,Z344,Z344⟩,⟨(R Z1177 u119 119),(R Z4070 u76 76),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z1812,(R Z5183 u56 56),Z1812,Z1812⟩,⟨Z2468,Z5767,Z2468,Z2468⟩⟩,⟨⟨Z556,Z3294,Z556,Z556⟩,⟨(R u20 Z1411 20),Z4626,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u55 Z1989 55),(R Z5366 u106 106),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2616 113),(R Z5871 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z776,Z3472,Z776,Z776⟩,⟨Z1538,Z4870,Z1538,Z1538⟩,⟨(R Z2159 u10 10),Z5516,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u55 Z2813 55)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3052,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1046 u17 17),Z3817,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1652,(R Z5016 u76 76),Z1652,Z1652⟩,⟨(R u109 Z2327 109),Z5708,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 Z382 70),Z3200,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u84 Z1221 84),(R Z4298 u56 56),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1849,Z5220,Z1849,Z1849⟩,⟨Z2486,Z5787,Z2486,Z2486⟩⟩,⟨⟨(R u109 Z657 109),Z3310,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1476,Z4706,Z1476,Z1476⟩,⟨Z2030,(R Z5427 u56 56),Z2030,Z2030⟩,(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨Z793,Z3560,Z793,Z793⟩,⟨Z1559,Z4889,Z1559,Z1559⟩,⟨Z2225,(R Z5577 u56 56),Z2225,Z2225⟩,(R u49 (R u25 Z2908 25) 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2969,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z826 u76 76),Z3637,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1586,(R Z4932 u76 76),Z1586,Z1586⟩,⟨Z2248,Z5622,Z2248,Z2248⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z3090,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1106,Z3857,Z1106,Z1106⟩,⟨Z1733,(R Z5046 u76 76),Z1733,Z1733⟩,⟨(R u45 Z2396 45),(R Z5733 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1331 74),(R Z4456 u56 56),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u109 Z1911 109),Z5271,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u113 Z2515 113),(R Z5832 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z724,Z3330,Z724,Z724⟩,⟨Z1508,Z4791,Z1508,Z1508⟩,⟨Z2060,Z5464,Z2060,Z2060⟩,Z2769⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3005,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z971 84),Z3694,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1602,(R Z4966 u76 76),Z1602,Z1602⟩,⟨Z2264,Z5641,Z2264,Z2264⟩⟩,⟨⟨Z326,(R u109 Z3139 109),Z326,Z326⟩,⟨Z1143,Z3889,Z1143,Z1143⟩,⟨Z1787,Z5129,Z1787,Z1787⟩,⟨Z2446,(R Z5754 u106 106),Z2446,Z2446⟩⟩,⟨⟨Z531,Z3276,Z531,Z531⟩,⟨Z1385,(R Z4564 u106 106),Z1385,Z1385⟩,⟨(R u70 Z1965 70),Z5311,(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R u113 Z2555 113),Z5856,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z760,Z3427,Z760,Z760⟩,⟨Z1525,Z4850,Z1525,Z1525⟩,⟨Z2076,(R Z5493 u106 106),Z2076,Z2076⟩,(R u55 Z2801 55)⟩⟩,⟨⟨⟨Z139,Z3037,Z139,Z139⟩,⟨(R u84 Z1015 84),Z3764,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1635,(R Z4997 u76 76),Z1635,Z1635⟩,⟨(R u109 Z2315 109),(R Z5659 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z348,Z3182,Z348,Z348⟩,⟨(R Z1181 u119 119),(R Z4104 u76 76),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z1817,Z5191,Z1817,Z1817⟩,⟨Z2474,(R Z5773 u106 106),Z2474,Z2474⟩⟩,⟨⟨(R Z561 u76 76),Z3298,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1429 84),(R Z4634 u56 56),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2007,Z5370,Z2007,Z2007⟩,⟨(R u84 Z2661 84),Z5877,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z780,Z3517,Z780,Z780⟩,⟨Z1542,(R Z4876 u106 106),Z1542,Z1542⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3064,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1051,Z3822,Z1051,Z1051⟩,⟨Z1656,(R Z5023 u76 76),Z1656,Z1656⟩,⟨(R u45 Z2332 45),Z5712,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z387,Z3205,Z387,Z387⟩,⟨Z1232,Z4334,Z1232,Z1232⟩,⟨Z1853,Z5239,Z1853,Z1853⟩,⟨(R u49 Z2492 49),(R Z5801 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3314,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1487,(R Z4736 u76 76),Z1487,Z1487⟩,⟨Z2035,Z5438,Z2035,Z2035⟩,(R u113 Z2725 113)⟩,⟨⟨Z797,Z3598,Z797,Z797⟩,⟨Z1563,Z4895,Z1563,Z1563⟩,⟨Z2232,(R Z5594 u56 56),Z2232,Z2232⟩,(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2976,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3644,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,(R Z4936 u76 76),Z1590,Z1590⟩,⟨Z2252,Z5627,Z2252,Z2252⟩⟩,⟨⟨Z300,Z3095,Z300,Z300⟩,⟨Z1111,Z3863,Z1111,Z1111⟩,⟨Z1737,(R Z5050 u76 76),Z1737,Z1737⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R Z3259 u119 119),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106)⟩,⟨(R Z1336 u89 89),Z4494,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z1927,Z5282,Z1927,Z1927⟩,⟨(R u113 Z2519 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z735,Z3382,Z735,Z735⟩,⟨Z1513,Z4805,Z1513,Z1513⟩,⟨Z2064,(R Z5469 u56 56),Z2064,Z2064⟩,Z2774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3021,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),Z3725,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1606,(R (R Z4975 u56 56) u76 76),Z1606,Z1606⟩,⟨Z2273,Z5646,Z2273,Z2273⟩⟩,⟨⟨Z333,(R u109 Z3147 109),Z333,Z333⟩,⟨Z1157,(R Z3974 u76 76),Z1157,Z1157⟩,⟨Z1796,(R Z5144 u56 56),Z1796,Z1796⟩,⟨Z2453,Z5758,Z2453,Z2453⟩⟩,⟨⟨Z535,(R Z3285 u56 56),Z535,Z535⟩,⟨(R Z1389 u89 89),Z4572,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u70 Z1969 70),Z5329,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2574,Z5861,Z2574,Z2574⟩⟩,⟨⟨Z768,Z3437,Z768,Z768⟩,⟨Z1529,(R Z4855 u56 56),Z1529,Z1529⟩,⟨Z2080,Z5502,Z2080,Z2080⟩,(R u55 Z2805 55)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3044,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u84 Z1019 84),Z3771,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1640,(R Z5004 u76 76),Z1640,Z1640⟩,⟨(R u109 Z2319 109),Z5664,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z352,Z3189,Z352,Z352⟩,⟨(R u20 Z1194 20),Z4179,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1823,Z5212,Z1823,Z1823⟩,⟨Z2478,Z5777,Z2478,Z2478⟩⟩,⟨⟨Z572,Z3302,Z572,Z572⟩,⟨(R Z1443 u76 76),(R Z4654 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2016,Z5376,Z2016,Z2016⟩,⟨(R u84 Z2670 84),Z5882,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z784,Z3524,Z784,Z784⟩,⟨Z1548,Z4880,Z1548,Z1548⟩,⟨Z2217,Z5541,Z2217,Z2217⟩,(R Z2888 u119 119)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3077,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1070,Z3830,Z1070,Z1070⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),(R Z5718 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u70 Z392 70),Z3209,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u25 Z1248 25),Z4350,(R u25 Z1248 25),(R u25 Z1248 25)⟩,⟨Z1861,Z5245,Z1861,Z1861⟩,⟨(R u49 Z2497 49),(R Z5812 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z3318,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R Z1496 u89 89),(R (R Z4747 u56 56) u76 76),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2043,Z5446,Z2043,Z2043⟩,Z2751⟩,⟨⟨Z802,Z3608,Z802,Z802⟩,⟨Z1574,(R Z4900 u56 56),Z1574,Z1574⟩,⟨Z2236,Z5602,Z2236,Z2236⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2993 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z897 20),Z3651,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1594,(R (R Z4948 u56 56) u76 76),Z1594,Z1594⟩,⟨Z2256,(R Z5632 u106 106),Z2256,Z2256⟩⟩,⟨⟨Z309,Z3101,Z309,Z309⟩,⟨(R u70 Z1118 70),Z3875,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨(R Z1761 u66 66),Z5058,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u109 Z2421 109),(R Z5743 u56 56),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z516,(R Z3263 u119 119),Z516,Z516⟩,⟨(R u25 Z1355 25),Z4523,(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨(R Z1949 u6 6),(R Z5295 u106 106),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u49 Z2527 49),(R Z5844 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z751,Z3388,Z751,Z751⟩,⟨Z1517,Z4812,Z1517,Z1517⟩,⟨Z2068,(R Z5481 u106 106),Z2068,Z2068⟩,Z2779⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3025,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),Z3730,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1622,(R (R Z4984 u76 76) u106 106),Z1622,Z1622⟩,⟨(R (R Z2290 u76 76) u106 106),Z5650,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩⟩,⟨⟨Z340,Z3163,Z340,Z340⟩,⟨Z1167,Z4030,Z1167,Z1167⟩,⟨Z1800,Z5164,Z1800,Z1800⟩,⟨Z2457,Z5762,Z2457,Z2457⟩⟩,⟨⟨Z550,(R Z3289 u56 56),Z550,Z550⟩,⟨(R Z1393 u89 89),Z4580,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u55 Z1983 55),Z5347,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u49 Z2589 49),Z5866,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z772,Z3454,Z772,Z772⟩,⟨Z1533,Z4862,Z1533,Z1533⟩,⟨(R u109 Z2122 109),Z5507,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u55 Z2809 55) u56 56)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3048,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1023,Z3811,Z1023,Z1023⟩,⟨Z1646,(R (R Z5008 u56 56) u76 76),Z1646,Z1646⟩,⟨(R u109 Z2323 109),(R Z5683 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z375 u6 6),Z3196,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u84 Z1214 84),Z4270,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1845,Z5216,Z1845,Z1845⟩,⟨Z2482,Z5782,Z2482,Z2482⟩⟩,⟨⟨(R Z591 u10 10),Z3306,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u25 Z1452 25),Z4683,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨(R Z2026 u119 119),(R Z5408 u56 56),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2675,Z5886,Z2675,Z2675⟩⟩,⟨⟨Z788,Z3553,Z788,Z788⟩,⟨Z1552,(R Z4884 u106 106),Z1552,Z1552⟩,⟨Z2221,Z5561,Z2221,Z2221⟩,Z2892⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3081,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1075,Z3847,Z1075,Z1075⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),(R Z5725 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z399,Z3218,Z399,Z399⟩,⟨(R u25 (R Z1260 u17 17) 25),Z4402,(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨Z1867,Z5258,Z1867,Z1867⟩,⟨(R u113 Z2507 113),(R (R Z5819 u56 56) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z3322,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1500,Z4771,Z1500,Z1500⟩,⟨Z2052,Z5451,Z2052,Z2052⟩,(R Z2756 u56 56)⟩,⟨⟨Z812,Z3613,Z812,Z812⟩,⟨Z1578,(R Z4918 u76 76),Z1578,Z1578⟩,⟨Z2240,Z5609,Z2240,Z2240⟩,Z2958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2965,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z823,Z3632,Z823,Z823⟩,⟨Z1583,(R Z4929 u76 76),Z1583,Z1583⟩,⟨Z2245,Z5619,Z2245,Z2245⟩⟩,⟨⟨(R u70 Z293 70),Z3086,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1102 u6 6),Z3854,(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨Z1727,(R Z5042 u76 76),Z1727,Z1727⟩,⟨(R u45 Z2384 45),Z5730,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3241,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1314 u10 10),Z4446,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u109 Z1899 109),Z5267,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2512 113),(R Z5828 u56 56),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z3327,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1505,Z4779,Z1505,Z1505⟩,⟨Z2057,Z5461,Z2057,Z2057⟩,Z2763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2998 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z968 84),Z3690,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1599,(R (R Z4962 u56 56) u76 76),Z1599,Z1599⟩,⟨Z2261,Z5638,Z2261,Z2261⟩⟩,⟨⟨Z323,(R u45 Z3121 45),Z323,Z323⟩,⟨Z1124,Z3882,Z1124,Z1124⟩,⟨Z1771,Z5101,Z1771,Z1771⟩,⟨Z2440,(R Z5749 u56 56),Z2440,Z2440⟩⟩,⟨⟨Z522,Z3270,Z522,Z522⟩,⟨Z1374,Z4555,Z1374,Z1374⟩,⟨(R u70 Z1960 70),(R Z5307 u56 56),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2551 113),(R Z5853 u56 56),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z757,Z3422,Z757,Z757⟩,⟨Z1522,Z4838,Z1522,Z1522⟩,⟨Z2073,Z5486,Z2073,Z2073⟩,Z2784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3032,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1011 84),Z3760,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1632,(R Z4989 u76 76),Z1632,Z1632⟩,⟨(R u45 Z2312 45),Z5655,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z345,Z3176,Z345,Z345⟩,⟨(R Z1178 u119 119),(R Z4084 u76 76),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨Z2471,(R (R Z5770 u56 56) u106 106),Z2471,Z2471⟩⟩,⟨⟨Z557,Z3295,Z557,Z557⟩,⟨(R u20 Z1414 20),Z4628,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u55 Z1996 55),Z5367,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2617 113),Z5872,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z777,Z3473,Z777,Z777⟩,⟨Z1539,(R Z4872 u56 56),Z1539,Z1539⟩,⟨Z2189,(R Z5517 u56 56),Z2189,Z2189⟩,Z2877⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3053,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1047,Z3818,Z1047,Z1047⟩,⟨Z1653,(R (R Z5017 u56 56) u76 76),Z1653,Z1653⟩,⟨(R u109 Z2328 109),Z5709,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u70 Z383 70),Z3201,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u84 Z1225 84),Z4322,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1850,Z5221,Z1850,Z1850⟩,⟨Z2487,(R Z5792 u56 56),Z2487,Z2487⟩⟩,⟨⟨(R u109 Z659 109),Z3311,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z4710 u56 56),Z1477,Z1477⟩,⟨Z2031,Z5431,Z2031,Z2031⟩,(R u113 Z2712 113)⟩,⟨⟨Z794,Z3561,Z794,Z794⟩,⟨Z1560,(R Z4890 u56 56),Z1560,Z1560⟩,⟨Z2229,(R Z5582 u56 56),Z2229,Z2229⟩,(R u49 (R u25 Z2911 25) 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2970,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z827,Z3639,Z827,Z827⟩,⟨Z1587,(R (R Z4933 u56 56) u76 76),Z1587,Z1587⟩,⟨Z2249,Z5623,Z2249,Z2249⟩⟩,⟨⟨(R u70 Z297 70),Z3091,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u70 Z1108 70),Z3858,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z1734,(R (R Z5047 u56 56) u76 76),Z1734,Z1734⟩,⟨(R u45 Z2398 45),(R (R Z5734 u56 56) u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u74 Z491 74),Z3250,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1332,Z4470,Z1332,Z1332⟩,⟨(R u109 Z1912 109),Z5272,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u113 Z2516 113),(R Z5833 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z729,Z3331,Z729,Z729⟩,⟨Z1509,Z4801,Z1509,Z1509⟩,⟨Z2061,Z5465,Z2061,Z2061⟩,Z2770⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3009,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z3707,Z988,Z988⟩,⟨Z1603,(R Z4971 u76 76),Z1603,Z1603⟩,⟨Z2266,Z5642,Z2266,Z2266⟩⟩,⟨⟨Z330,(R u109 Z3141 109),Z330,Z330⟩,⟨(R u55 Z1144 55),Z3890,(R u55 Z1144 55),(R u55 Z1144 55)⟩,⟨Z1788,Z5138,Z1788,Z1788⟩,⟨Z2449,Z5755,Z2449,Z2449⟩⟩,⟨⟨Z532,Z3277,Z532,Z532⟩,⟨Z1386,Z4566,Z1386,Z1386⟩,⟨(R u70 Z1966 70),Z5316,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2556 113),(R Z5857 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z761,Z3428,Z761,Z761⟩,⟨Z1526,Z4851,Z1526,Z1526⟩,⟨Z2077,Z5494,Z2077,Z2077⟩,(R u55 Z2802 55)⟩⟩,⟨⟨⟨Z141,Z3038,Z141,Z141⟩,⟨(R u84 Z1016 84),Z3765,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1636,(R (R Z4998 u56 56) u76 76),Z1636,Z1636⟩,⟨(R u109 Z2316 109),Z5660,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z349,Z3185,Z349,Z349⟩,⟨Z1182,Z4131,Z1182,Z1182⟩,⟨Z1818,Z5197,Z1818,Z1818⟩,⟨Z2475,Z5774,Z2475,Z2475⟩⟩,⟨⟨(R Z562 u76 76),Z3299,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1431 84),(R Z4635 u56 56),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2008,Z5371,Z2008,Z2008⟩,⟨(R u84 Z2664 84),Z5878,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z781,Z3519,Z781,Z781⟩,⟨Z1544,Z4877,Z1544,Z1544⟩,⟨Z2209,Z5527,Z2209,Z2209⟩,Z2883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3069,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1053,Z3823,Z1053,Z1053⟩,⟨Z1657,(R Z5024 u76 76),Z1657,Z1657⟩,⟨(R u45 Z2335 45),(R Z5713 u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z388,Z3206,Z388,Z388⟩,⟨(R u25 Z1236 25),Z4335,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1855,Z5241,Z1855,Z1855⟩,⟨(R u49 Z2493 49),(R Z5803 u56 56),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z665,Z3315,Z665,Z665⟩,⟨Z1488,(R Z4743 u76 76),Z1488,Z1488⟩,⟨Z2037,Z5442,Z2037,Z2037⟩,(R u113 Z2726 113)⟩,⟨⟨Z798,Z3599,Z798,Z798⟩,⟨Z1568,Z4896,Z1568,Z1568⟩,⟨Z2233,Z5595,Z2233,Z2233⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2979,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3645,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,(R Z4941 u76 76),Z1591,Z1591⟩,⟨Z2253,(R Z5628 u56 56),Z2253,Z2253⟩⟩,⟨⟨Z302,Z3097,Z302,Z302⟩,⟨(R u70 Z1112 70),Z3866,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z1750,(R (R Z5051 u56 56) u76 76),Z1750,Z1750⟩,⟨(R u109 Z2412 109),(R Z5739 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z3260,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1341,(R Z4498 u56 56),Z1341,Z1341⟩,⟨Z1936,(R Z5288 u56 56),Z1936,Z1936⟩,⟨(R u113 Z2521 113),(R Z5841 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z741,Z3384,Z741,Z741⟩,⟨Z1514,Z4808,Z1514,Z1514⟩,⟨Z2065,Z5472,Z2065,Z2065⟩,Z2775⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1001 20),Z3726,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1609,(R Z4979 u76 76),Z1609,Z1609⟩,⟨Z2274,(R Z5647 u56 56),Z2274,Z2274⟩⟩,⟨⟨Z334,(R u109 Z3151 109),Z334,Z334⟩,⟨Z1158,Z4010,Z1158,Z1158⟩,⟨Z1797,Z5147,Z1797,Z1797⟩,⟨Z2454,Z5759,Z2454,Z2454⟩⟩,⟨⟨Z536,(R Z3286 u56 56),Z536,Z536⟩,⟨(R Z1390 u89 89),(R Z4574 u56 56),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u70 Z1970 70),Z5335,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2575,(R Z5863 u56 56),Z2575,Z2575⟩⟩,⟨⟨Z769,Z3439,Z769,Z769⟩,⟨Z1530,Z4858,Z1530,Z1530⟩,⟨Z2081,(R Z5503 u56 56),Z2081,Z2081⟩,(R u55 Z2806 55)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3045,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1020 84),Z3773,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1641,(R (R Z5005 u76 76) u106 106),Z1641,Z1641⟩,⟨(R u109 Z2320 109),Z5666,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z353,Z3191,Z353,Z353⟩,⟨(R u20 Z1199 20),Z4195,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1829,Z5213,Z1829,Z1829⟩,⟨Z2479,(R Z5779 u56 56),Z2479,Z2479⟩⟩,⟨⟨(R Z588 u10 10),Z3303,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1447,(R Z4662 u106 106),Z1447,Z1447⟩,⟨Z2021,Z5392,Z2021,Z2021⟩,⟨(R u84 Z2672 84),Z5883,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z785,Z3525,Z785,Z785⟩,⟨Z1549,Z4881,Z1549,Z1549⟩,⟨Z2218,Z5543,Z2218,Z2218⟩,(R Z2889 u119 119)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3078,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1071,Z3842,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2358 109),(R Z5721 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u70 Z393 70),Z3210,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u25 (R Z1256 u17 17) 25),(R Z4354 u56 56),(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨Z1862,Z5246,Z1862,Z1862⟩,⟨(R u49 Z2499 49),(R Z5813 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3319,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1497,Z4751,Z1497,Z1497⟩,⟨Z2045,Z5448,Z2045,Z2045⟩,Z2752⟩,⟨⟨Z805,Z3609,Z805,Z805⟩,⟨Z1575,Z4902,Z1575,Z1575⟩,⟨Z2237,Z5603,Z2237,Z2237⟩,Z2949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2994,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z3654,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1595,(R Z4954 u76 76),Z1595,Z1595⟩,⟨Z2257,(R Z5633 u106 106),Z2257,Z2257⟩⟩,⟨⟨Z310,Z3102,Z310,Z310⟩,⟨(R u70 Z1119 70),Z3876,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5064,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u109 Z2422 109),Z5745,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z517,Z3264,Z517,Z517⟩,⟨(R u25 Z1357 25),(R Z4528 u106 106),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z1953,(R Z5299 u56 56),Z1953,Z1953⟩,⟨(R u49 Z2528 49),(R (R Z5847 u56 56) u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z752,Z3390,Z752,Z752⟩,⟨Z1518,Z4828,Z1518,Z1518⟩,⟨Z2069,Z5482,Z2069,Z2069⟩,Z2780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z3732,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1627,(R Z4985 u76 76),Z1627,Z1627⟩,⟨(R (R Z2291 u76 76) u106 106),Z5651,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩⟩,⟨⟨Z341,Z3169,Z341,Z341⟩,⟨Z1169,Z4032,Z1169,Z1169⟩,⟨Z1801,(R Z5168 u56 56),Z1801,Z1801⟩,⟨Z2458,Z5763,Z2458,Z2458⟩⟩,⟨⟨Z551,(R Z3290 u56 56),Z551,Z551⟩,⟨(R u20 Z1396 20),(R Z4606 u56 56),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z1984,Z5363,Z1984,Z1984⟩,⟨(R u113 Z2603 113),Z5867,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z773,Z3456,Z773,Z773⟩,⟨Z1535,Z4863,Z1535,Z1535⟩,⟨(R Z2133 u106 106),Z5508,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u55 Z2810 55) u56 56)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3049,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1025,Z3813,Z1025,Z1025⟩,⟨Z1647,(R Z5011 u76 76),Z1647,Z1647⟩,⟨(R u109 Z2324 109),(R Z5698 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z378,Z3197,Z378,Z378⟩,⟨(R u84 Z1215 84),Z4271,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1846,Z5217,Z1846,Z1846⟩,⟨Z2483,(R Z5784 u56 56),Z2483,Z2483⟩⟩,⟨⟨(R u45 Z622 45),Z3307,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u25 Z1458 25),(R Z4694 u56 56),(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R Z2027 u119 119),Z5411,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2681,Z5888,Z2681,Z2681⟩⟩,⟨⟨Z790,Z3555,Z790,Z790⟩,⟨Z1553,(R (R Z4885 u56 56) u106 106),Z1553,Z1553⟩,⟨Z2222,(R Z5562 u56 56),Z2222,Z2222⟩,Z2893⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3082,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1076,Z3849,Z1076,Z1076⟩,⟨Z1712,(R (R Z5037 u76 76) u106 106),Z1712,Z1712⟩,⟨(R u109 Z2365 109),Z5726,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z404,(R u55 Z3220 55),Z404,Z404⟩,⟨(R u25 (R Z1261 u17 17) 25),Z4422,(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨Z1868,Z5260,Z1868,Z1868⟩,⟨(R u113 Z2508 113),Z5823,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 Z705 70),Z3323,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1501,Z4772,Z1501,Z1501⟩,⟨(R Z2053 u56 56),Z5453,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z2757 u56 56)⟩,⟨⟨Z813,Z3615,Z813,Z813⟩,⟨Z1579,(R Z4922 u76 76),Z1579,Z1579⟩,⟨Z2241,(R Z5610 u106 106),Z2241,Z2241⟩,Z2959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z824 u76 76),Z3633,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1584,(R (R Z4930 u76 76) u106 106),Z1584,Z1584⟩,⟨Z2246,Z5620,Z2246,Z2246⟩⟩,⟨⟨(R u70 (R Z294 u66 66) 70),Z3088,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1104,Z3855,Z1104,Z1104⟩,⟨Z1729,(R (R Z5043 u56 56) u76 76),Z1729,Z1729⟩,⟨(R u45 Z2385 45),Z5731,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3243,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1326 74),Z4450,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u109 Z1905 109),Z5268,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2513 113),Z5829,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z3328,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1506,(R Z4780 u56 56),Z1506,Z1506⟩,⟨Z2058,Z5462,Z2058,Z2058⟩,Z2764⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2999,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z969 84),Z3691,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1600,(R Z4963 u76 76),Z1600,Z1600⟩,⟨Z2262,(R Z5639 u56 56),Z2262,Z2262⟩⟩,⟨⟨Z324,(R u109 Z3134 109),Z324,Z324⟩,⟨Z1129,Z3887,Z1129,Z1129⟩,⟨Z1772,(R Z5123 u56 56),Z1772,Z1772⟩,⟨Z2443,Z5751,Z2443,Z2443⟩⟩,⟨⟨Z525,Z3271,Z525,Z525⟩,⟨Z1377,Z4558,Z1377,Z1377⟩,⟨Z1962,(R Z5308 u56 56),Z1962,Z1962⟩,⟨(R u113 Z2553 113),Z5854,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z758,Z3424,Z758,Z758⟩,⟨Z1523,Z4841,Z1523,Z1523⟩,⟨Z2074,Z5487,Z2074,Z2074⟩,Z2785⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3033,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1013 84),Z3761,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1633,(R Z4990 u76 76),Z1633,Z1633⟩,⟨(R u109 Z2313 109),(R Z5656 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z346,Z3179,Z346,Z346⟩,⟨(R Z1179 u119 119),(R Z4102 u76 76),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1814,(R Z5188 u56 56),Z1814,Z1814⟩,⟨Z2472,(R Z5771 u106 106),Z2472,Z2472⟩⟩,⟨⟨(R Z559 u76 76),Z3296,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1422 84),Z4630,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u55 Z1997 55),Z5368,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2626 u119 119),Z5874,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z778,Z3475,Z778,Z778⟩,⟨Z1540,Z4873,Z1540,Z1540⟩,⟨Z2197,Z5518,Z2197,Z2197⟩,Z2880⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3055,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1048 u17 17),Z3820,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1654,(R Z5021 u76 76),Z1654,Z1654⟩,⟨(R u45 Z2330 45),(R Z5710 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z384,Z3202,Z384,Z384⟩,⟨(R u84 Z1226 84),Z4328,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1851,Z5227,Z1851,Z1851⟩,⟨(R u49 Z2490 49),(R Z5796 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3312,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1481,(R Z4711 u56 56),Z1481,Z1481⟩,⟨Z2032,Z5435,Z2032,Z2032⟩,(R u113 Z2713 113)⟩,⟨⟨Z795,Z3564,Z795,Z795⟩,⟨Z1561,Z4893,Z1561,Z1561⟩,⟨Z2230,Z5588,Z2230,Z2230⟩,(R u49 (R u25 Z2913 25) 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2971,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z828 u76 76),Z3641,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1588,(R Z4934 u76 76),Z1588,Z1588⟩,⟨Z2250,Z5624,Z2250,Z2250⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z3092,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1109,Z3860,Z1109,Z1109⟩,⟨Z1735,(R Z5048 u76 76),Z1735,Z1735⟩,⟨(R u109 Z2409 109),(R Z5735 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3256,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R u74 Z1333 74),Z4474,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z1920,(R Z5273 u56 56),Z1920,Z1920⟩,⟨(R u113 Z2517 113),(R Z5834 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z730,Z3337,Z730,Z730⟩,⟨Z1510,Z4802,Z1510,Z1510⟩,⟨Z2062,Z5467,Z2062,Z2062⟩,Z2772⟩⟩,⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3018,(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,⟨(R u20 Z994 20),Z3716,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1604,(R Z4973 u76 76),Z1604,Z1604⟩,⟨Z2267,(R Z5643 u56 56),Z2267,Z2267⟩⟩,⟨⟨Z331,(R u109 Z3143 109),Z331,Z331⟩,⟨(R u55 Z1145 55),Z3891,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨Z1789,Z5140,Z1789,Z1789⟩,⟨Z2450,Z5756,Z2450,Z2450⟩⟩,⟨⟨Z533,Z3280,Z533,Z533⟩,⟨Z1387,Z4568,Z1387,Z1387⟩,⟨Z1967,Z5319,Z1967,Z1967⟩,⟨(R u113 Z2557 113),(R Z5858 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z764,Z3430,Z764,Z764⟩,⟨Z1527,(R Z4852 u106 106),Z1527,Z1527⟩,⟨Z2078,(R Z5495 u56 56),Z2078,Z2078⟩,(R u55 Z2803 55)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3041,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u84 Z1017 84),Z3767,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1638,(R Z5002 u76 76),Z1638,Z1638⟩,⟨(R u109 Z2317 109),Z5661,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z350,Z3186,Z350,Z350⟩,⟨(R u20 Z1188 20),Z4159,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1819,Z5210,Z1819,Z1819⟩,⟨Z2476,(R Z5775 u56 56),Z2476,Z2476⟩⟩,⟨⟨(R Z563 u76 76),Z3300,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1435 84),Z4638,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2010,Z5372,Z2010,Z2010⟩,⟨(R u84 Z2667 84),Z5880,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z782,Z3521,Z782,Z782⟩,⟨Z1546,Z4878,Z1546,Z1546⟩,⟨Z2210,(R Z5528 u56 56),Z2210,Z2210⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3075,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1058,Z3824,Z1058,Z1058⟩,⟨Z1658,(R (R Z5025 u56 56) u76 76),Z1658,Z1658⟩,⟨(R u45 Z2336 45),Z5715,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z389,Z3207,Z389,Z389⟩,⟨(R u25 Z1239 25),Z4339,(R u25 Z1239 25),(R u25 Z1239 25)⟩,⟨Z1858,Z5242,Z1858,Z1858⟩,⟨(R u49 Z2495 49),(R Z5807 u56 56),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z671,Z3316,Z671,Z671⟩,⟨(R Z1494 u89 89),(R Z4745 u76 76),(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨Z2039,Z5443,Z2039,Z2039⟩,(R Z2731 u119 119)⟩,⟨⟨Z799,Z3604,Z799,Z799⟩,⟨Z1571,(R Z4898 u56 56),Z1571,Z1571⟩,⟨Z2234,Z5599,Z2234,Z2234⟩,(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2983,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3647,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,(R Z4946 u76 76),Z1592,Z1592⟩,⟨Z2254,Z5629,Z2254,Z2254⟩⟩,⟨⟨Z303,Z3099,Z303,Z303⟩,⟨(R u70 Z1116 70),Z3868,(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨(R Z1759 u106 106),(R (R Z5052 u56 56) u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2419 109),Z5741,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R Z3261 u119 119),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106)⟩,⟨(R u25 Z1353 25),Z4510,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z1938,Z5290,Z1938,Z1938⟩,⟨Z2522,(R Z5842 u106 106),Z2522,Z2522⟩⟩,⟨⟨Z742,Z3385,Z742,Z742⟩,⟨Z1515,(R Z4809 u56 56),Z1515,Z1515⟩,⟨Z2066,(R Z5477 u56 56),Z2066,Z2066⟩,Z2776⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3023,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1003 20),Z3727,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1610,(R Z4980 u76 76),Z1610,Z1610⟩,⟨Z2276,(R Z5648 u56 56),Z2276,Z2276⟩⟩,⟨⟨Z335,Z3153,Z335,Z335⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,⟨Z1798,Z5149,Z1798,Z1798⟩,⟨Z2455,Z5760,Z2455,Z2455⟩⟩,⟨⟨Z537,Z3287,Z537,Z537⟩,⟨(R Z1391 u89 89),(R Z4575 u56 56),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z1971,Z5341,Z1971,Z1971⟩,⟨(R u55 (R u49 Z2586 49) 55),(R Z5864 u56 56),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩⟩,⟨⟨Z770,Z3451,Z770,Z770⟩,⟨Z1531,Z4859,Z1531,Z1531⟩,⟨Z2082,(R Z5504 u56 56),Z2082,Z2082⟩,(R u55 Z2807 55)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3046,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1021 84),Z3774,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1642,(R Z5006 u76 76),Z1642,Z1642⟩,⟨(R u109 Z2321 109),(R Z5676 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z362,Z3193,Z362,Z362⟩,⟨(R u84 Z1209 84),Z4216,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1831,Z5214,Z1831,Z1831⟩,⟨Z2480,Z5780,Z2480,Z2480⟩⟩,⟨⟨(R Z589 u10 10),Z3304,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u25 Z1448 25),Z4674,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨(R Z2024 u119 119),(R Z5393 u56 56),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u84 Z2673 84),Z5884,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z786,Z3527,Z786,Z786⟩,⟨Z1550,Z4882,Z1550,Z1550⟩,⟨Z2219,Z5545,Z2219,Z2219⟩,(R Z2890 u119 119)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3079,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1072,Z3843,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5031 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2359 109),Z5722,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u70 Z394 70),Z3211,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4366,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z1865,Z5247,Z1865,Z1865⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5815,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨(R u74 Z698 74),Z3320,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1498 u89 89),Z4759,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2048,Z5449,Z2048,Z2048⟩,Z2754⟩,⟨⟨Z807,Z3610,Z807,Z807⟩,⟨Z1576,(R Z4915 u76 76),Z1576,Z1576⟩,⟨Z2238,(R Z5604 u56 56),Z2238,Z2238⟩,Z2952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2995 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z922 84),Z3671,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1596,(R Z4956 u76 76),Z1596,Z1596⟩,⟨Z2258,(R (R Z5634 u56 56) u106 106),Z2258,Z2258⟩⟩,⟨⟨Z320,Z3103,Z320,Z320⟩,⟨Z1120,Z3879,Z1120,Z1120⟩,⟨(R (R Z1763 u66 66) u106 106),Z5077,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u109 Z2423 109),Z5746,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z518,Z3265,Z518,Z518⟩,⟨Z1360,Z4534,Z1360,Z1360⟩,⟨(R u70 Z1954 70),Z5302,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u49 Z2530 49),(R (R Z5848 u56 56) u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z753,Z3393,Z753,Z753⟩,⟨Z1519,Z4832,Z1519,Z1519⟩,⟨Z2070,Z5483,Z2070,Z2070⟩,Z2781⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3028,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1008 84),Z3733,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1629,(R Z4986 u76 76),Z1629,Z1629⟩,⟨(R (R Z2292 u76 76) u106 106),Z5652,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩⟩,⟨⟨Z342,Z3171,Z342,Z342⟩,⟨Z1172,(R Z4034 u56 56),Z1172,Z1172⟩,⟨Z1808,(R Z5172 u106 106),Z1808,Z1808⟩,⟨Z2466,(R Z5764 u56 56),Z2466,Z2466⟩⟩,⟨⟨Z554,Z3292,Z554,Z554⟩,⟨(R u20 Z1402 20),(R Z4607 u56 56),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u55 Z1985 55),Z5364,(R u55 Z1985 55),(R u55 Z1985 55)⟩,⟨(R u113 Z2604 113),(R Z5869 u56 56),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z774,Z3462,Z774,Z774⟩,⟨Z1536,(R Z4864 u56 56),Z1536,Z1536⟩,⟨Z2139,(R Z5514 u106 106),Z2139,Z2139⟩,(R (R u55 Z2811 55) u56 56)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3050,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z1044 u17 17),Z3814,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1648,(R Z5013 u76 76),Z1648,Z1648⟩,⟨(R u109 Z2325 109),(R Z5703 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 Z380 70),Z3198,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u84 Z1219 84),Z4272,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1847,(R Z5218 u56 56),Z1847,Z1847⟩,⟨Z2484,(R Z5785 u56 56),Z2484,Z2484⟩⟩,⟨⟨(R u109 Z648 109),Z3308,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u25 Z1464 25),Z4698,(R u25 Z1464 25),(R u25 Z1464 25)⟩,⟨(R Z2028 u119 119),(R Z5414 u56 56),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z5889,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z791,Z3557,Z791,Z791⟩,⟨Z1556,(R Z4886 u106 106),Z1556,Z1556⟩,⟨Z2223,Z5565,Z2223,Z2223⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3083,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1080,Z3850,Z1080,Z1080⟩,⟨Z1723,(R (R (R Z5038 u56 56) u76 76) u106 106),Z1723,Z1723⟩,⟨(R Z2381 u106 106),Z5727,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z406,(R u55 Z3229 55),Z406,Z406⟩,⟨Z1288,Z4432,Z1288,Z1288⟩,⟨Z1869,Z5263,Z1869,Z1869⟩,⟨(R u113 Z2509 113),(R Z5824 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z3324,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1502,Z4773,Z1502,Z1502⟩,⟨(R Z2054 u56 56),Z5456,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z2758 u56 56)⟩,⟨⟨Z817,Z3618,Z817,Z817⟩,⟨Z1580,(R Z4925 u76 76),Z1580,Z1580⟩,⟨Z2242,Z5612,Z2242,Z2242⟩,Z2960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2968,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z825 u76 76),Z3635,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1585,(R Z4931 u76 76),Z1585,Z1585⟩,⟨Z2247,(R Z5621 u56 56),Z2247,Z2247⟩⟩,⟨⟨(R u70 (R Z295 u66 66) 70),Z3089,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u70 Z1105 70),Z3856,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨Z1730,(R Z5045 u76 76),Z1730,Z1730⟩,⟨(R u45 Z2393 45),(R Z5732 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z443 65),Z3244,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1330 74),(R Z4454 u56 56),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u109 Z1906 109),Z5269,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2514 113),Z5830,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3329,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1507,Z4788,Z1507,Z1507⟩,⟨Z2059,Z5463,Z2059,Z2059⟩,Z2768⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3002,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z970 84),Z3692,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1601,(R Z4965 u76 76),Z1601,Z1601⟩,⟨Z2263,Z5640,Z2263,Z2263⟩⟩,⟨⟨Z325,(R u109 Z3137 109),Z325,Z325⟩,⟨(R u55 Z1133 55),Z3888,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨Z1786,Z5125,Z1786,Z1786⟩,⟨Z2444,Z5753,Z2444,Z2444⟩⟩,⟨⟨Z529,Z3274,Z529,Z529⟩,⟨Z1384,Z4560,Z1384,Z1384⟩,⟨(R u70 Z1963 70),(R Z5309 u56 56),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u113 Z2554 113),Z5855,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z759,Z3425,Z759,Z759⟩,⟨Z1524,(R Z4845 u56 56),Z1524,Z1524⟩,⟨Z2075,(R Z5488 u106 106),Z2075,Z2075⟩,Z2786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3035,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1014 84),Z3763,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1634,(R Z4991 u76 76),Z1634,Z1634⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z347,Z3181,Z347,Z347⟩,⟨(R Z1180 u119 119),(R Z4103 u76 76),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1815,(R Z5189 u56 56),Z1815,Z1815⟩,⟨Z2473,(R Z5772 u106 106),Z2473,Z2473⟩⟩,⟨⟨(R Z560 u76 76),Z3297,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1425 84),Z4632,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2004,(R Z5369 u56 56),Z2004,Z2004⟩,⟨(R u20 Z2648 20),Z5876,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z779,Z3509,Z779,Z779⟩,⟨Z1541,Z4875,Z1541,Z1541⟩,⟨Z2198,Z5524,Z2198,Z2198⟩,Z2881⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3058,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1049 u17 17),Z3821,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1655,(R (R Z5022 u76 76) u106 106),Z1655,Z1655⟩,⟨(R u45 Z2331 45),Z5711,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z386,Z3204,Z386,Z386⟩,⟨(R u84 Z1227 84),Z4330,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1852,(R Z5231 u56 56),Z1852,Z1852⟩,⟨(R u49 Z2491 49),(R (R Z5798 u56 56) u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3313,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1482,(R Z4719 u56 56),Z1482,Z1482⟩,⟨Z2034,Z5437,Z2034,Z2034⟩,(R u113 Z2714 113)⟩,⟨⟨Z796,Z3572,Z796,Z796⟩,⟨Z1562,(R Z4894 u56 56),Z1562,Z1562⟩,⟨Z2231,Z5592,Z2231,Z2231⟩,(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2973,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z829 u76 76),Z3642,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1589,(R Z4935 u76 76),Z1589,Z1589⟩,⟨Z2251,Z5626,Z2251,Z2251⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z3094,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u70 Z1110 70),Z3861,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z1736,(R Z5049 u76 76),Z1736,Z1736⟩,⟨(R u109 Z2410 109),(R Z5737 u106 106),(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R Z3258 u119 119),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106)⟩,⟨(R u74 Z1334 74),Z4476,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z1924,(R Z5281 u56 56),Z1924,Z1924⟩,⟨(R u113 Z2518 113),Z5836,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z732,Z3341,Z732,Z732⟩,⟨Z1511,Z4803,Z1511,Z1511⟩,⟨Z2063,Z5468,Z2063,Z2063⟩,Z2773⟩⟩,⟨⟨⟨Z88,Z3020,Z88,Z88⟩,⟨(R u20 Z998 20),Z3719,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1605,(R Z4974 u76 76),Z1605,Z1605⟩,⟨Z2268,Z5645,Z2268,Z2268⟩⟩,⟨⟨Z332,(R u109 Z3145 109),Z332,Z332⟩,⟨(R u55 Z1149 55),Z3892,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1791,Z5143,Z1791,Z1791⟩,⟨Z2452,(R Z5757 u56 56),Z2452,Z2452⟩⟩,⟨⟨Z534,Z3283,Z534,Z534⟩,⟨(R Z1388 u89 89),Z4570,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u70 Z1968 70),Z5328,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2558 113),(R Z5859 u56 56),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z767,Z3434,Z767,Z767⟩,⟨Z1528,Z4853,Z1528,Z1528⟩,⟨Z2079,(R Z5499 u56 56),Z2079,Z2079⟩,(R u55 Z2804 55)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3042,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u84 Z1018 84),Z3769,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1639,(R Z5003 u76 76),Z1639,Z1639⟩,⟨(R u109 Z2318 109),Z5662,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z351,Z3188,Z351,Z351⟩,⟨(R u20 Z1193 20),Z4170,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1820,Z5211,Z1820,Z1820⟩,⟨Z2477,Z5776,Z2477,Z2477⟩⟩,⟨⟨Z564,Z3301,Z564,Z564⟩,⟨(R u84 Z1438 84),Z4640,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2012,Z5374,Z2012,Z2012⟩,⟨(R u84 Z2669 84),Z5881,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z783,Z3522,Z783,Z783⟩,⟨Z1547,(R Z4879 u56 56),Z1547,Z1547⟩,⟨Z2212,Z5534,Z2212,Z2212⟩,(R Z2887 u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,Z3825,Z1063,Z1063⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2338 45),Z5717,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u70 Z390 70),Z3208,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u25 Z1242 25),(R Z4342 u106 106),(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨Z1859,(R Z5243 u56 56),Z1859,Z1859⟩,⟨(R u49 Z2496 49),(R Z5811 u56 56),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z3317,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R Z1495 u89 89),(R Z4746 u76 76),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2041,Z5444,Z2041,Z2041⟩,Z2734⟩,⟨⟨Z800,Z3606,Z800,Z800⟩,⟨Z1573,(R Z4899 u56 56),Z1573,Z1573⟩,⟨Z2235,(R Z5601 u106 106),Z2235,Z2235⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2985,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z895 20),Z3649,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1593,(R Z4947 u76 76),Z1593,Z1593⟩,⟨Z2255,Z5631,Z2255,Z2255⟩⟩,⟨⟨Z308,Z3100,Z308,Z308⟩,⟨Z1117,Z3874,Z1117,Z1117⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z5053 u56 56) u76 76),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u109 Z2420 109),Z5742,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z512,(R Z3262 u119 119),Z512,Z512⟩,⟨(R u25 Z1354 25),Z4516,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨(R Z1946 u6 6),(R Z5292 u106 106),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u49 Z2525 49),(R (R Z5843 u56 56) u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z747,Z3386,Z747,Z747⟩,⟨Z1516,Z4810,Z1516,Z1516⟩,⟨Z2067,Z5480,Z2067,Z2067⟩,Z2777⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),Z3729,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1616,(R Z4982 u76 76),Z1616,Z1616⟩,⟨Z2285,(R Z5649 u56 56),Z2285,Z2285⟩⟩,⟨⟨Z336,Z3158,Z336,Z336⟩,⟨Z1166,Z4019,Z1166,Z1166⟩,⟨Z1799,(R Z5161 u56 56),Z1799,Z1799⟩,⟨Z2456,(R Z5761 u106 106),Z2456,Z2456⟩⟩,⟨⟨Z538,(R Z3288 u56 56),Z538,Z538⟩,⟨Z1392,(R Z4576 u56 56),Z1392,Z1392⟩,⟨Z1977,Z5346,Z1977,Z1977⟩,⟨(R u55 (R u49 Z2587 49) 55),(R Z5865 u56 56),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩⟩,⟨⟨Z771,Z3452,Z771,Z771⟩,⟨Z1532,Z4860,Z1532,Z1532⟩,⟨(R u45 Z2084 45),(R Z5505 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u55 Z2808 55) u56 56)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3047,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1022 84),Z3810,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1645,(R Z5007 u76 76),Z1645,Z1645⟩,⟨(R u109 Z2322 109),Z5677,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z374 u6 6),Z3195,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u84 Z1213 84),Z4234,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1843,(R Z5215 u106 106),Z1843,Z1843⟩,⟨Z2481,Z5781,Z2481,Z2481⟩⟩,⟨⟨Z590,Z3305,Z590,Z590⟩,⟨Z1449,Z4675,Z1449,Z1449⟩,⟨Z2025,(R Z5404 u56 56),Z2025,Z2025⟩,⟨(R u84 Z2674 84),Z5885,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z787,Z3528,Z787,Z787⟩,⟨Z1551,(R Z4883 u106 106),Z1551,Z1551⟩,⟨Z2220,Z5549,Z2220,Z2220⟩,(R Z2891 u119 119)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3080,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1074,Z3845,Z1074,Z1074⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5032 u56 56) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2363 109),Z5724,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u70 Z395 70),(R u55 Z3216 55),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u25 (R Z1259 u17 17) 25),Z4367,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨Z1866,(R Z5254 u56 56),Z1866,Z1866⟩,⟨(R u113 Z2506 113),(R Z5817 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z700,Z3321,Z700,Z700⟩,⟨(R Z1499 u89 89),Z4769,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2051 u56 56),(R Z5450 u56 56),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R Z2755 u56 56)⟩,⟨⟨Z811,Z3612,Z811,Z811⟩,⟨Z1577,(R Z4916 u76 76),Z1577,Z1577⟩,⟨Z2239,Z5607,Z2239,Z2239⟩,Z2956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2996 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z934 u66 66),Z3672,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1597,(R Z4957 u76 76),Z1597,Z1597⟩,⟨Z2259,(R Z5635 u106 106),Z2259,Z2259⟩⟩,⟨⟨Z321,Z3104,Z321,Z321⟩,⟨(R u70 Z1121 70),Z3880,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1765,(R Z5084 u56 56),Z1765,Z1765⟩,⟨(R u109 Z2424 109),(R Z5747 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z519,Z3267,Z519,Z519⟩,⟨Z1366,Z4543,Z1366,Z1366⟩,⟨Z1956,(R Z5303 u56 56),Z1956,Z1956⟩,⟨(R u113 Z2549 113),(R (R Z5849 u56 56) u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z755,Z3395,Z755,Z755⟩,⟨Z1520,Z4833,Z1520,Z1520⟩,⟨Z2071,(R Z5484 u56 56),Z2071,Z2071⟩,Z2782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1009 84),Z3756,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1630,(R (R Z4987 u56 56) u76 76),Z1630,Z1630⟩,⟨(R Z2293 u76 76),Z5653,(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨Z343,Z3173,Z343,Z343⟩,⟨Z1176,(R Z4035 u56 56),Z1176,Z1176⟩,⟨Z1809,(R Z5179 u56 56),Z1809,Z1809⟩,⟨Z2467,Z5766,Z2467,Z2467⟩⟩,⟨⟨Z555,Z3293,Z555,Z555⟩,⟨(R u20 Z1403 20),(R Z4608 u56 56),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u55 Z1987 55),Z5365,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u113 Z2615 113),(R Z5870 u56 56),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z775,Z3469,Z775,Z775⟩,⟨Z1537,Z4868,Z1537,Z1537⟩,⟨Z2150,Z5515,Z2150,Z2150⟩,(R (R u55 Z2812 55) u56 56)⟩⟩,⟨⟨⟨Z194,Z3051,Z194,Z194⟩,⟨(R Z1045 u17 17),Z3816,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1651,(R Z5015 u76 76),Z1651,Z1651⟩,⟨(R u109 Z2326 109),(R Z5704 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 Z381 70),Z3199,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u84 Z1220 84),Z4294,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1848,Z5219,Z1848,Z1848⟩,⟨Z2485,Z5786,Z2485,Z2485⟩⟩,⟨⟨(R u109 Z654 109),Z3309,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1475,Z4702,Z1475,Z1475⟩,⟨(R Z2029 u119 119),Z5419,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u49 Z2688 49),Z5890,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z792,Z3559,Z792,Z792⟩,⟨Z1557,(R Z4888 u106 106),Z1557,Z1557⟩,⟨Z2224,(R Z5573 u56 56),Z2224,Z2224⟩,(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3084,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1085,Z3852,Z1085,Z1085⟩,⟨Z1724,(R (R Z5040 u76 76) u106 106),Z1724,Z1724⟩,⟨Z2382,(R Z5728 u56 56),Z2382,Z2382⟩⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3234,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u25 Z1293 25),Z4440,(R u25 Z1293 25),(R u25 Z1293 25)⟩,⟨Z1870,(R Z5264 u56 56),Z1870,Z1870⟩,⟨(R u113 Z2510 113),Z5826,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u74 Z709 74),Z3325,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1503,Z4775,Z1503,Z1503⟩,⟨(R Z2055 u56 56),Z5459,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z2759⟩,⟨⟨Z818,Z3619,Z818,Z818⟩,⟨Z1581,(R Z4926 u76 76),Z1581,Z1581⟩,⟨Z2243,(R Z5613 u56 56),Z2243,Z2243⟩,Z2962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529141 ok529141)
