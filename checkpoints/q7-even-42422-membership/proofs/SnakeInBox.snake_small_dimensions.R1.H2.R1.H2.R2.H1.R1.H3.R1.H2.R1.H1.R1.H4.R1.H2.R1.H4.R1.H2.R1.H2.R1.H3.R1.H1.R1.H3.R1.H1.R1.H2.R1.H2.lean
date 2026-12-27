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
private def s529141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116061638510497148659564608) (lf 57349) (lf 57349)) (node (lf 860217) (lf 86867055984664) (lf 860217) (lf 860217)) (node (lf 112163609419970) (lf 1144027563506171982) (lf 112163609419970) (lf 112163609419970)) (lf 9445746397716005126304)) (node (node (lf 112161729937546) (lf 3162431) (lf 112161729937546) (lf 112161729937546)) (node (lf 855780147877691534) (lf 7084324430306089467934) (lf 855780147877691534) (lf 855780147877691534)) (lf 130306960629957) (lf 16846250155)) (node (node (lf 1237015) (lf 3342711) (lf 1237015) (lf 1237015)) (node (lf 138001528627387) (lf 8265006131814288850990) (lf 138001528627387) (lf 138001528627387)) (lf 65426915254343) (lf 139104933028083)) (node (node (lf 122608365609119) (lf 1008923975214694486) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691372719) (lf 9371954895824997842998) (lf 106115691372719) (lf 106115691372719)) (lf 2056413) (lf 8523849851))) (node (node (node (lf 1335435) (lf 1157563659344150720) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1008905279020367896) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 1228822) (lf 127008023109831) (lf 127008023109831)) (lf 1925351)) (node (node (lf 87420906365063) (lf 3211591) (lf 87420906365063) (lf 87420906365063)) (node (lf 1378164161762459666) (lf 7379562407478526738462) (lf 1378164161762459666) (lf 1378164161762459666)) (lf 122609439662223) (lf 9298226494919463764140)) (node (node (lf 118208171532423) (lf 100066497314840) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723570860085) (lf 9150593962542034059310) (lf 68723570860085) (lf 68723570860085)) (lf 118211661586583) (lf 113039213253971785714155574)) (node (node (lf 35736342749213) (lf 7084324422609508073488) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084410014100092207262) (lf 7527172407557188288576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8389369885) (lf 141304224768237))) (node (node (node (lf 13355901063) (lf 3326223) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865974057410596) (lf 927847081589604376) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 128106595147973) (lf 16443580645)) (node (node (lf 7600842271574581174406) (lf 3473761) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407757334) (lf 6862999537914772619308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 53331750412305) (lf 13503584173789402480686)) (node (node (lf 2080612379) (lf 95668451049518) (lf 2080612379) (lf 2080612379)) (node (lf 139100906021021) (lf 8265069185507607035956) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603545) (lf 9372063017957968232630)) (node (node (lf 87046201075363972919820312) (lf 7527136352371890192400) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744825) (lf 963875879145603136) (lf 141300197744825) (lf 141300197744825)) (lf 14967038159) (lf 9335178535360133824700))) (node (node (node (lf 1269899) (lf 3195179) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 138546787287064) (lf 1433647) (lf 1433647)) (lf 13893214411) (lf 16577781927)) (node (node (lf 14027202705) (lf 3260783) (lf 14027202705) (lf 14027202705)) (node (lf 4362543129) (lf 6862999539014284247086) (lf 4362543129) (lf 4362543129)) (lf 114912858284177) (lf 16577880275)) (node (node (lf 1548445) (lf 1008911880586788928) (lf 1548445) (lf 1548445)) (node (lf 35738356244511) (lf 7896125297933001785398) (lf 35738356244511) (lf 35738356244511)) (lf 103972048106303450790821912) (lf 141303956300009)) (node (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9371864833728054919240) (lf 1630403) (lf 1630403)) (lf 123710025179345) (lf 9445881521099733975230)))) (node (node (node (node (lf 90119) (lf 141304358969569) (lf 90119) (lf 90119)) (node (lf 1368201) (lf 864785690750451736) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 9150593980134220103758) (lf 1630279) (lf 1630279)) (lf 942181)) (node (node (lf 1171471) (lf 3326271) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 783713202218582046) (lf 11879702701) (lf 11879702701)) (lf 8707854109071898132676) (lf 8389501005)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844155546) (lf 7896125293534955274286) (lf 855787295844155546) (lf 855787295844155546)) (lf 103367511432038939215151174) (lf 1135043461982863540)) (node (node (lf 122606218043535) (lf 783705503086870544) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200686117039) (lf 7527136375461634375738) (lf 140200686117039) (lf 140200686117039)) (lf 2056415) (lf 16980598971))) (node (node (node (lf 4630585349) (lf 3227907) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 100061195714584) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8486430125394151096454) (lf 1556542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990891)) (node (node (lf 113810124972175) (lf 3342663) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236853) (lf 8265006123018195828766) (lf 7852236853) (lf 7852236853)) (lf 999913480378728590) (lf 876591)) (node (node (lf 963857191810515078) (lf 878307491057238046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738221912093) (lf 819754093865517108) (lf 35738221912093) (lf 35738221912093)) (lf 135804653068439) (lf 140204444672231)) (node (node (lf 53328528793617) (lf 783705505637187600) (lf 53328528793617) (lf 53328528793617)) (node (lf 9371810785588483047582) (lf 7600977398250670227520) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16980353229) (lf 139105067180221))) (node (node (node (lf 1140924421) (lf 3227927) (lf 1140924421) (lf 1140924421)) (node (lf 130303739125925) (lf 1135012667535654936) (lf 130303739125925) (lf 130303739125925)) (lf 114912455614601) (lf 15906676901)) (node (node (lf 82209907429036952849072136) (lf 3228003) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 7084387488397454164012) (lf 105015642742935) (lf 105015642742935)) (lf 44535388905489) (lf 1056849)) (node (node (lf 10671579275) (lf 900827140072210486) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472861) (lf 7896044233139708969014) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882121) (lf 2039929)) (node (node (lf 106113677910161) (lf 9298023783451228373008) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728441) (lf 1144019866924777536) (lf 141300197728441) (lf 141300197728441)) (lf 14966972575) (lf 70927023792191))) (node (node (node (lf 11476787339) (lf 3326251) (lf 11476787339) (lf 11476787339)) (node (lf 4228243471) (lf 1144037459110920216) (lf 4228243471) (lf 4228243471)) (lf 8634004080183119200394) (lf 860233)) (node (node (lf 188435) (lf 3482023) (lf 188435) (lf 188435)) (node (lf 16711622839) (lf 7896026214343152943150) (lf 16711622839) (lf 16711622839)) (lf 123709085556881) (lf 64329148440629)) (node (node (lf 18144022421519) (lf 109964249694280) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 7896134305132256542774) (lf 69823216672815) (lf 69823216672815)) (lf 136904298930391) (lf 141303956283625)) (node (node (lf 15369347237) (lf 8265105194513416765456) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 9298086864632337252424) (lf 46734412161093) (lf 46734412161093)) (lf 141302345474265) (lf 2105473)))) (node (node (node (node (lf 548875) (lf 141304224751809) (lf 548875) (lf 548875)) (node (lf 1908901) (lf 900815587817930776) (lf 1908901) (lf 1908901)) (node (lf 98530627489893313900199942) (lf 1144050653250650196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 843843)) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (lf 5436465167) (lf 139104127639725)) (node (node (lf 84023517438318590189256710) (lf 3178881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126003273486385306) (lf 9298086850338686091310) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 119311441748119) (lf 2023543)) (node (node (lf 8191075032088930599054) (lf 5829873768000938803216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866551) (lf 9150449853951027707962) (lf 140200551866551) (lf 140200551866551)) (lf 1728667) (lf 9372081034555501134010))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 102816082649227) (lf 1135007169977434136) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535120453701) (lf 1769560) (lf 44535120453701) (lf 44535120453701)) (lf 1990819)) (node (node (lf 113811198697611) (lf 3260753) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443220149) (lf 7600959365160463040542) (lf 16443220149) (lf 16443220149)) (lf 44535523156041) (lf 1040463)) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919687708) (lf 7600896326860307644468) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 9076798002144061571222) (lf 136905775308983)) (node (node (lf 53328528777241) (lf 9371729694952907980816) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862583869) (lf 9150503900445091135552) (lf 70922862583869) (lf 70922862583869)) (lf 6510338127) (lf 141304224653533))) (node (node (node (lf 4899151881) (lf 3424537) (lf 4899151881) (lf 4899151881)) (node (lf 12685025453) (lf 1008916274136809496) (lf 12685025453) (lf 12685025453)) (lf 128107668971721) (lf 1892455)) (node (node (lf 11879456911) (lf 3178861) (lf 11879456911) (lf 11879456911)) (node (lf 855785096552431766) (lf 7600923344060025405484) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750363153) (lf 1990771)) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 864791189650931766) (lf 139100905906333) (lf 139100905906333)) (lf 66526426865737) (lf 70926621122649)) (node (node (lf 123708011454609) (lf 8265042144118633463824) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 9371954901322555981888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332287299617) (lf 141304358985919))) (node (node (node (lf 11611021451) (lf 3195187) (lf 11611021451) (lf 11611021451)) (node (lf 105015105904807) (lf 9371729701549977747484) (lf 105015105904807) (lf 105015105904807)) (lf 14027432139) (lf 1117020816129425608)) (node (node (lf 10403111059) (lf 3277173) (lf 10403111059) (lf 10403111059)) (node (lf 1116998273120780468) (lf 7379535394676855488558) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1008921229322190992) (lf 66528305913909)) (node (node (lf 88521357615255) (lf 1008916280780783688) (lf 88521357615255) (lf 88521357615255)) (node (lf 96114251527134608856891422) (lf 1008906378532257846) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 136354476007638) (lf 136905641107641)) (node (node (lf 15503581351) (lf 9371954874934276915216) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 9150593976835685220424) (lf 55531042086981) (lf 55531042086981)) (lf 141302345474209) (lf 8658083937)))) (node (node (node (node (lf 1204359) (lf 1157564759124410560) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 1135002771930857496) (lf 1515657) (lf 1515657)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (lf 1925349)) (node (node (lf 81605370723245044590043146) (lf 3260741) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7717969973) (lf 7896026205547059920926) (lf 7717969973) (lf 7717969973)) (lf 122609573945543) (lf 1135037413930598604)) (node (node (lf 84023517546408279781031942) (lf 819744752043212816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738222026797) (lf 1116988373153251374) (lf 35738222026797) (lf 35738222026797)) (lf 135804250415303) (lf 113039213253971786519593046)) (node (node (lf 8191210140077751713934) (lf 6862900443329807499280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015642808479) (lf 7896107285733515526202) (lf 105015642808479) (lf 105015642808479)) (lf 9224371956932425629850) (lf 70926889492541))) (node (node (node (lf 10134610055) (lf 3211535) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 102260219002904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 2097280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852630117)) (node (node (lf 6420178585566483398790) (lf 3293529) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228309015) (lf 9371909846634584522782) (lf 4228309015) (lf 4228309015)) (lf 53331750412361) (lf 7181295663)) (node (node (lf 10330573015638421454856) (lf 819750800632234030) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115557187765) (lf 9371810779537410097204) (lf 106115557187765) (lf 106115557187765)) (lf 1777753) (lf 140204310323415)) (node (node (lf 35736342700049) (lf 8264961079325340647440) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421881) (lf 8265069192104676802624) (lf 106115691421881) (lf 106115691421881)) (lf 15101321431) (lf 139104664527037))) (node (node (node (lf 109960827576454) (lf 3178785) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304812884133) (lf 963883575726948376) (lf 130304812884133) (lf 130304812884133)) (lf 8560226109437932765320) (lf 7986798663)) (node (node (lf 114910844559503) (lf 3309933) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 114912858317001) (lf 16577896691)) (node (node (lf 12684861595) (lf 1008908582051905594) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 9298023804341949300790) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769369) (lf 141303956300021)) (node (node (lf 8265006124671624773776) (lf 9371864802941729341456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602263833815416992) (lf 7896125307828606435400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 106389051217826615441096736) (lf 140204578889919))) (node (node (node (lf 13758734481) (lf 3326259) (lf 13758734481) (lf 13758734481)) (node (lf 855780697969082534) (lf 7600959364060951412764) (lf 855780697969082534) (lf 855780697969082534)) (lf 130306155323589) (lf 876587)) (node (node (lf 1278098) (lf 3228023) (lf 1278098) (lf 1278098)) (node (lf 4094124075) (lf 9150422825756193669166) (lf 4094124075) (lf 4094124075)) (lf 14430134419) (lf 112434676557187077582389300)) (node (node (lf 105014166282391) (lf 1008919579315667022) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691405495) (lf 9150548930943806783542) (lf 106115691405495) (lf 106115691405495)) (lf 778333) (lf 9445854497302812229816)) (node (node (lf 319497) (lf 783713199668314136) (lf 319497) (lf 319497)) (node (lf 97926681115941660810297348) (lf 9371909871923351961676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141302345375905) (lf 8658067521))))) (node (node (node (node (node (lf 90117) (lf 141304359002361) (lf 90117) (lf 90117)) (node (lf 89464347826477860477239304) (lf 1008893184392282136) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 1026932878649893058) (lf 8265105228598277226574) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9445746397715736690848)) (node (node (lf 918828892453732490) (lf 3211583) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 3288719377) (lf 6862972508620426952734) (lf 3288719377) (lf 3288719377)) (lf 14832738501) (lf 15772246187)) (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916399583387) (lf 9371810776238875213870) (lf 103916399583387) (lf 103916399583387)) (lf 48934106488855) (lf 139104933028021)) (node (node (lf 87421577519247) (lf 1008923970718318659) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691372703) (lf 9298276005921082507318) (lf 106115691372703) (lf 106115691372703)) (lf 1810587) (lf 17114833147))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833034) (lf 837769590141796376) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 118211393151111) (lf 1310752) (lf 118211393151111) (lf 118211393151111)) (lf 1990887)) (node (node (lf 96216999387271) (lf 3227975) (lf 96216999387271) (lf 96216999387271)) (node (lf 1378164162030895122) (lf 7527136360068471586846) (lf 1378164162030895122) (lf 1378164162030895122)) (lf 999913480378728646) (lf 1135037413527748780)) (node (node (lf 118209782210711) (lf 109964249595928) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570860077) (lf 9371954891426951331886) (lf 68723570860077) (lf 68723570860077)) (lf 135804116164759) (lf 113039213249465437307715638)) (node (node (lf 18144022437905) (lf 6862972500923845558288) (lf 18144022437905) (lf 18144022437905)) (node (lf 9371810785588751548590) (lf 7600959383852160712768) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101305037) (lf 141304224768189))) (node (node (node (lf 13356032135) (lf 3457297) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 105558753935384) (lf 11879686315) (lf 11879686315)) (lf 110514274869385) (lf 15638241477)) (node (node (lf 7600842271574514024582) (lf 3539297) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015777091735) (lf 7084360466799689891884) (lf 105015777091735) (lf 105015777091735)) (lf 5436465169) (lf 1056877)) (node (node (lf 10671595675) (lf 1008901984982138926) (lf 10671595675) (lf 10671595675)) (node (lf 106115557138605) (lf 9371873829932193398836) (lf 106115557138605) (lf 106115557138605)) (lf 53332287348809) (lf 9150697582724241866934)) (node (node (lf 87046201075363972919787536) (lf 7600923328666862616592) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691323553) (lf 1008911876090396736) (lf 106115691323553) (lf 106115691323553)) (lf 17114587351) (lf 9445872510601273245884))) (node (node (node (lf 1400971) (lf 3244331) (lf 1400971) (lf 1400971)) (node (lf 34637770743823) (lf 139646433132568) (lf 34637770743823) (lf 34637770743823)) (lf 15772262603) (lf 15503777959)) (node (node (lf 114910844690577) (lf 3285391) (lf 114910844690577) (lf 114910844690577)) (node (lf 8120639513) (lf 6863008546213539004462) (lf 8120639513) (lf 8120639513)) (lf 123709085573265) (lf 2007157)) (node (node (lf 1810589) (lf 1144021520621748288) (lf 1810589) (lf 1810589)) (node (lf 69823350956091) (lf 8265060179407863906358) (lf 69823350956091) (lf 69823350956091)) (lf 103972048137830297584074776) (lf 141303956299993)) (node (node (lf 1400995) (lf 963849490866536464) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 927851480038883400) (lf 1663171) (lf 1663171)) (lf 141302345490649) (lf 1153061709118423230)))) (node (node (node (node (lf 155655) (lf 141304358969537) (lf 155655) (lf 155655)) (node (lf 1908903) (lf 1008900880973791256) (lf 1908903) (lf 1908903)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (lf 827459)) (node (node (lf 25840603766799) (lf 3350935) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460911) (lf 7895990176750040891422) (lf 12953460911) (lf 12953460911)) (lf 1695823) (lf 7315497005)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261226) (lf 927837186387722286) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 103367511432038939215151126) (lf 1117027414004498612)) (node (node (lf 122608365592727) (lf 927820693310210064) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200686117023) (lf 7600923351756606799930) (lf 140200686117023) (lf 140200686117023)) (lf 1826971) (lf 17114816747))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601226) (lf 963870381587218456) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8486466154191170060422) (lf 1605700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925315)) (node (node (lf 113811198713999) (lf 3424585) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685090997) (lf 9298023791147809767454) (lf 12685090997) (lf 12685090997)) (lf 999913480378695822) (lf 1040487)) (node (node (lf 963870386419851410) (lf 900827138461597726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723839311901) (lf 7896026217641687826484) (lf 68723839311901) (lf 68723839311901)) (lf 135804116066455) (lf 140204444672215)) (node (node (lf 53330676293663) (lf 8264925050528321617936) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371806279240076607646) (lf 918839882737614912) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16980353181) (lf 141304224719085))) (node (node (node (lf 1677795333) (lf 3277079) (lf 1677795333) (lf 1677795333)) (node (lf 12684992683) (lf 1144019866924613656) (lf 12684992683) (lf 12684992683)) (lf 128107668906183) (lf 16443547845)) (node (node (lf 10035389090458612408328) (lf 3260771) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135802505322663) (lf 8264979109117012951084) (lf 135802505322663) (lf 135802505322663)) (lf 6510223437) (lf 1056817)) (node (node (lf 12550660251) (lf 927848737836482614) (lf 12550660251) (lf 12550660251)) (node (lf 103915996946589) (lf 8264979114614571089974) (lf 103915996946589) (lf 103915996946589)) (lf 66526426882073) (lf 70926621139061)) (node (node (lf 123705863954577) (lf 9371810759746200797200) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557105825) (lf 9150548936441364922432) (lf 106115557105825) (lf 106115557105825)) (lf 17114587295) (lf 8658083903))) (node (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 6420178592157042720796) (lf 105015240155307) (lf 105015240155307)) (lf 1679437) (lf 15638257865)) (node (node (lf 1237139) (lf 3178869) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 8264961095818015064110) (lf 12953526453) (lf 12953526453)) (lf 123709085524113) (lf 68727597867093)) (node (node (lf 34636831121431) (lf 963880282359513160) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 8265069186607118663734) (lf 69823216607263) (lf 69823216607263)) (lf 136903762043081) (lf 141303956283609)) (node (node (lf 1026919682631049378) (lf 9371909838938003128336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505183301) (lf 9371873840927309676616) (lf 55530505183301) (lf 55530505183301)) (lf 123709890961569) (lf 8658083965)))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 548883) (lf 548883)) (node (lf 1515697) (lf 918829986595848216) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 9298167937122211463254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 942187)) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460881) (lf 9371729702649489375262) (lf 12953460881) (lf 12953460881)) (lf 5302181903) (lf 130307900154029)) (node (node (lf 84023517546408279848181778) (lf 3211649) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1126004372998013082) (lf 9371873826633658515502) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 122610110881991) (lf 69827109511255)) (node (node (lf 8191210140627843104918) (lf 7526974222785304559632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911243935) (lf 9298023806540972556346) (lf 105015911243935) (lf 105015911243935)) (lf 2056395) (lf 2072701))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 1144014369366392856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 1933420) (lf 48933166964805) (lf 48933166964805)) (lf 8929278100447367282850)) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 9150503881753393463326) (lf 16443154597) (lf 16443154597)) (lf 53331750412365) (lf 1040431)) (node (node (lf 31338296188951) (lf 864785690951942188) (lf 31338296188951) (lf 31338296188951)) (node (lf 95509714830349899919622172) (lf 7896044232040197341236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9076770979996205891734) (lf 140204310421719)) (node (node (lf 35736342732817) (lf 7379517363785671557136) (lf 35736342732817) (lf 35736342732817)) (node (lf 70922862583841) (lf 9371864829330008408128) (lf 70922862583841) (lf 70922862583841)) (lf 8523620447) (lf 141304224653501))) (node (node (node (lf 9731907719) (lf 3490073) (lf 9731907719) (lf 9731907719)) (node (lf 130304812916909) (lf 1008918473160097816) (lf 130304812916909) (lf 130304812916909)) (lf 119311039013001) (lf 974951)) (node (node (lf 14026940559) (lf 3195245) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974287311014) (lf 864785692092792876) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 5436416017) (lf 7986913395)) (node (node (lf 10478164998020239958042) (lf 864793393975787578) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7084401006900703232156) (lf 7896071254737473241142) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 48933972287513) (lf 70926621122617)) (node (node (lf 864779649745649808) (lf 7600977371862391160848) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545760) (lf 9372062987713613070400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70925010280481) (lf 141304358953183))) (node (node (node (lf 13758505099) (lf 3227955) (lf 13758505099) (lf 13758505099)) (node (lf 96218744414351) (lf 9150404801462079504412) (lf 96218744414351) (lf 96218744414351)) (lf 130305886871749) (lf 1925227)) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (lf 1008921229322158224) (lf 68727329300565)) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 96114251527134608856825886) (lf 1116992771199762486) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136354006221000) (lf 141303956054201)) (node (node (lf 12282290311) (lf 9372062961325334003728) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943860034904130) (lf 7896134317226884448332) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 141302345441489) (lf 8658067577)))) (node (node (node (node (lf 1335431) (lf 9482770506747171569856) (lf 1335431) (lf 1335431)) (node (lf 1908921) (lf 1144009971319816216) (lf 1908921) (lf 1908921)) (node (lf 127007486189767) (lf 9372063005305799114848) (lf 127007486189767) (lf 127007486189767)) (lf 1990885)) (node (node (lf 81605370723245044590043142) (lf 3293509) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7718002743) (lf 8264961087021922041886) (lf 7718002743) (lf 7718002743)) (lf 114912858267791) (lf 1135037413930598572)) (node (node (lf 118208171532435) (lf 900827137522073616) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723839311931) (lf 1144009971320127534) (lf 68723839311931) (lf 68723839311931)) (lf 119311441649815) (lf 113039213253971786519593014)) (node (node (lf 1318945) (lf 7084261372214724771856) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 7896125300132025040954) (lf 140200551833775) (lf 140200551833775)) (lf 6510321749) (lf 68727329366077))) (node (node (node (lf 11208351879) (lf 3244303) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1008908577555300376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 99135754527527676485861384) (lf 7315693637)) (node (node (lf 7600770206283894702214) (lf 3342681) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7986470967) (lf 9372062969021915398174) (lf 7986470967) (lf 7986470967)) (lf 5436465225) (lf 8523669583)) (node (node (lf 10330573028833030774806) (lf 837765199141748782) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115557187757) (lf 7600959377255090946100) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348821) (lf 140204310192311)) (node (node (lf 53328528744465) (lf 9297978747454954586128) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691421857) (lf 9150512907644345892928) (lf 106115691421857) (lf 106115691421857)) (lf 15101321423) (lf 139104127525053))) (node (node (node (lf 1138699) (lf 3326241) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 1008919572671741976) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 16577798375)) (node (node (lf 14026940553) (lf 3162479) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220062870) (lf 9298023798844391161900) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709085573325) (lf 16846332147)) (node (node (lf 1319069) (lf 1144016570873266234) (lf 1319069) (lf 1319069)) (node (lf 9298010295745849426076) (lf 9371810780636921724982) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426767385) (lf 136905775554793)) (node (node (lf 1008911880453079184) (lf 927820693713305616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 565315) (lf 8265060189303468556360) (lf 565315) (lf 565315)) (lf 106390194929471084095537184) (lf 140204310257855))) (node (node (node (lf 13758734493) (lf 3359031) (lf 13758734493) (lf 13758734493)) (node (lf 792729753094504590) (lf 9150548916650155622428) (lf 792729753094504590) (lf 792729753094504590)) (lf 14027432133) (lf 16846266603)) (node (node (lf 1474706) (lf 3252619) (lf 1474706) (lf 1474706)) (node (lf 4228341803) (lf 9297996778346138517550) (lf 4228341803) (lf 4228341803)) (lf 1089988771729391762) (lf 112434676557187077582258228)) (node (node (lf 122606352326807) (lf 1117005970372755534) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691405487) (lf 9298122883533751631926) (lf 106115691405487) (lf 106115691405487)) (lf 1827037) (lf 9187586568371679461560)) (node (node (lf 303113) (lf 837756396002066456) (lf 303113) (lf 303113)) (node (lf 97926681115943859833552900) (lf 9372062994310682837068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9445746397716005191888) (lf 8658034785))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1116979577059786776) (lf 1450151) (lf 1450151)) (node (lf 125357748953282) (lf 9298122896727891165262) (lf 125357748953282) (lf 125357748953282)) (lf 843877)) (node (node (lf 112161730035850) (lf 3244351) (lf 112161730035850) (lf 112161730035850)) (node (lf 4362477585) (lf 7084333437505344225310) (lf 4362477585) (lf 4362477585)) (lf 15906480325) (lf 1126029664986939562)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393259) (lf 7600959373956556062766) (lf 138001394393259) (lf 138001394393259)) (lf 65426915254295) (lf 1135043461982863588)) (node (node (lf 105014032031887) (lf 1117015863829921888) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 9372062982216054931510) (lf 140200686117047) (lf 140200686117047)) (lf 1827027) (lf 16980599027))) (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 864791188308672536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8486466157489772093634) (lf 1392682) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1892547)) (node (node (lf 113809185431687) (lf 3260743) (lf 113809185431687) (lf 113809185431687)) (node (lf 1378164162030911506) (lf 7600923336363444011038) (lf 1378164162030911506) (lf 1378164162030911506)) (lf 8191291231262545068174) (lf 1040491)) (node (node (lf 118209782145159) (lf 123156241842200) (lf 118209782145159) (lf 118209782145159)) (node (lf 35738221977645) (lf 9372062977818008420398) (lf 35738221977645) (lf 35738221977645)) (lf 135804653068487) (lf 140204444672243)) (node (node (lf 53328528793625) (lf 7379481334988652527632) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371810785588751548574) (lf 900825484228100160) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16980386013) (lf 139105067245805))) (node (node (node (lf 7305658333200028598407) (lf 3162391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 1008911876090232856) (lf 130304007577771) (lf 130304007577771)) (lf 119311039013063) (lf 16443613413)) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8264952087519248678956) (lf 135802505339063) (lf 135802505339063)) (lf 53331750395977) (lf 893009)) (node (node (lf 12550643867) (lf 1144009973803499566) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 9372080995515052818484) (lf 106115557073053) (lf 106115557073053)) (lf 66526963769431) (lf 9372063017957162926262)) (node (node (lf 88521357631633) (lf 864770298930003984) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197744817) (lf 1116998268757901376) (lf 141300197744817) (lf 141300197744817)) (lf 14967038111) (lf 2089087))) (node (node (node (lf 1663115) (lf 3260715) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1008923970718318616) (lf 4228243499) (lf 4228243499)) (lf 15772278987) (lf 1108013067185733798)) (node (node (lf 7674638256168252850312) (lf 3309935) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 7527091332868290822190) (lf 12416639157) (lf 12416639157)) (lf 123709085556937) (lf 66528306159701)) (node (node (lf 14832607389) (lf 927851485340483656) (lf 14832607389) (lf 14832607389)) (node (lf 35738356146207) (lf 9150503894947532996662) (lf 35738356146207) (lf 35738356146207)) (lf 103972048137830297449857048) (lf 141303956299961)) (node (node (lf 3020201989) (lf 1008885487811330064) (lf 3020201989) (lf 3020201989)) (node (lf 1728707) (lf 7896134315027861192776) (lf 1728707) (lf 1728707)) (lf 141302345490641) (lf 1153061708849987774)))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 548871) (lf 548871)) (node (lf 1515685) (lf 819750793317302296) (lf 1515685) (lf 1515685)) (node (lf 43435608825863) (lf 9372081009808703979598) (lf 43435608825863) (lf 43435608825863)) (lf 876647)) (node (node (lf 43432789811215) (lf 3506497) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 8264925058224903012382) (lf 11879702673) (lf 11879702673)) (lf 5436465223) (lf 110016824868412175078228012)) (node (node (lf 47832446984199) (lf 3539325) (lf 47832446984199) (lf 47832446984199)) (node (lf 1126004373065261210) (lf 7896134300734210031662) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 119311441748167) (lf 1135041812513980596)) (node (node (lf 122608365592719) (lf 963849490866044944) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911309487) (lf 864793388674187322) (lf 105015911309487) (lf 105015911309487)) (lf 1728715) (lf 17114816699))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 102816082665643) (lf 1008906378532012056) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 1622086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925283)) (node (node (lf 96217938911371) (lf 3178833) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443187381) (lf 9371810767442782191646) (lf 16443187381) (lf 16443187381)) (lf 999912930287337614) (lf 843855)) (node (node (lf 963870385950048390) (lf 927848736225869854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95507501207548606221221916) (lf 8264961099116549947444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9076798002144061571270) (lf 140204444672183)) (node (node (lf 18143888220177) (lf 9150368766067990708240) (lf 18143888220177) (lf 18143888220177)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (lf 1135030266232406172) (lf 141304224719069))) (node (node (node (lf 4899020805) (lf 3293463) (lf 4899020805) (lf 4899020805)) (node (lf 130304812884139) (lf 927851479636181016) (lf 130304812884139) (lf 130304812884139)) (lf 119310502125705) (lf 15369543845)) (node (node (lf 9731956873) (lf 3309923) (lf 9731956873) (lf 9731956873)) (node (lf 135802505322647) (lf 7379562415175108132908) (lf 135802505322647) (lf 135802505322647)) (lf 53331750395921) (lf 663601)) (node (node (lf 12550627467) (lf 100066497560630) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971885) (lf 9150422830154240180278) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769429) (lf 66528440393817)) (node (node (lf 123705863938193) (lf 7527172381168909221904) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197728417) (lf 9298122889031309770816) (lf 141300197728417) (lf 141300197728417)) (lf 1843297) (lf 8523800639))) (node (node (node (lf 13624500363) (lf 3440941) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510351) (lf 7084324429206577840156) (lf 97318524510351) (lf 97318524510351)) (lf 59928820162629) (lf 15638241481)) (node (node (lf 1269907) (lf 3195253) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 9150404811357684154414) (lf 16711622837) (lf 16711622837)) (lf 1008921229322191048) (lf 68727597867061)) (node (node (lf 34636831121423) (lf 963880284506996808) (lf 34636831121423) (lf 34636831121423)) (node (lf 96111964126363120197550110) (lf 9371873831031705026614) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136904298930377) (lf 141303956283577)) (node (node (lf 12282355879) (lf 9150593946049359642640) (lf 12282355879) (lf 12282355879)) (node (lf 55531042054213) (lf 1144024264971288648) (lf 55531042054213) (lf 55531042054213)) (lf 141302345474257) (lf 70927023841377)))) (node (node (node (node (lf 9518817189505810874372) (lf 141303956119745) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1450121) (lf 927837185984806936) (lf 1450121) (lf 1450121)) (node (lf 98531217821732469624815622) (lf 9298276023513268551766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13060808272824844976194)) (node (node (lf 81605370651179753903570950) (lf 3195205) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 864788446912544912) (lf 7600869293167915466782) (lf 864788446912544912) (lf 864788446912544912)) (lf 114912858300615) (lf 139104127590605)) (node (node (lf 84023517546404981246148614) (lf 3244417) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 963865983540953134) (lf 1548349) (lf 1548349)) (lf 135804653084887) (lf 66528440148023)) (node (node (lf 8191210140627843104910) (lf 6420178585559972954128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866543) (lf 9371810782835944980538) (lf 140200551866543) (lf 140200551866543)) (lf 1663131) (lf 70926889558125))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 864793387331960856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933703852103) (lf 1998964) (lf 48933703852103) (lf 48933703852103)) (lf 1876069)) (node (node (lf 113810124955783) (lf 3178841) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 8265069173412979130398) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 5436465229) (lf 647215)) (node (node (lf 48930482233367) (lf 878307491996762156) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714816837451367415836) (lf 8264979113515059462196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9076798002144061472918) (lf 140204310421687)) (node (node (lf 53328528777233) (lf 819734302656217104) (lf 53328528777233) (lf 53328528777233)) (node (lf 70922862567457) (lf 927847081992372288) (lf 70922862567457) (lf 70922862567457)) (lf 6376054863) (lf 141304224522429))) (node (node (node (lf 13490004103) (lf 3522841) (lf 13490004103) (lf 13490004103)) (node (lf 15906250925) (lf 1117004865827602456) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 843847)) (node (node (lf 114908697059465) (lf 3244397) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 7896071249239915102252) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6510223377) (lf 958579)) (node (node (lf 10805813403) (lf 900822190994817082) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808194401697964) (lf 8265006136212335362102) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526426865689) (lf 113643491687329514818043960)) (node (node (lf 1008894837821505680) (lf 7896125277042280857616) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595480224) (lf 9372081002112122585152) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70925010214945) (lf 141304358953151))) (node (node (node (lf 13758603403) (lf 3277107) (lf 13758603403) (lf 13758603403)) (node (lf 105015105904783) (lf 7379562406379015110684) (lf 105015105904783) (lf 105015105904783)) (lf 13758980293) (lf 893035)) (node (node (lf 12147990675) (lf 3162487) (lf 12147990675) (lf 12147990675)) (node (lf 4228358203) (lf 7896044228741662457902) (lf 4228358203) (lf 4228358203)) (lf 1008921229187940496) (lf 68727329169461)) (node (node (lf 105014166282395) (lf 1008918477656555596) (lf 105014166282395) (lf 105014166282395)) (node (lf 96114251527134608588390430) (lf 1144014369366638646) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1117015867454570696) (lf 9445854497302812360920)) (node (node (lf 15503646887) (lf 9372080975723843518480) (lf 15503646887) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 1144026463994544204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123709622460577) (lf 70926889590849)))) (node (node (node (node (lf 1597575) (lf 1157564759124213952) (lf 1597575) (lf 1597575)) (node (lf 1908873) (lf 819754091852234776) (lf 1908873) (lf 1908873)) (node (lf 113812943986823) (lf 9372081032898448162936) (lf 113812943986823) (lf 113812943986823)) (lf 1876163)) (node (node (lf 81605370723245044522893318) (lf 3342661) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378133375436881938) (lf 9371765731446508404766) (lf 1378133375436881938) (lf 1378133375436881938)) (lf 122609573945487) (lf 1067481769849749676)) (node (node (lf 118209782145171) (lf 1008895936393117712) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064504365) (lf 8265105211006091182126) (lf 33539064504365) (lf 33539064504365)) (lf 135804250415255) (lf 113039213253971786519461942)) (node (node (lf 18144022470681) (lf 7600770206279531741200) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551833759) (lf 8265060181606887161914) (lf 140200551833759) (lf 140200551833759)) (lf 6510321741) (lf 114852675792889672658419804))) (node (node (node (lf 13355835527) (lf 3260687) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 900825483422728216) (lf 1417261) (lf 1417261)) (lf 114912455614661) (lf 7852564549)) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7986405399) (lf 7084333445201925619756) (lf 7986405399) (lf 7986405399)) (lf 44535523123217) (lf 6912860207)) (node (node (lf 10330573028832560988168) (lf 900815593925050414) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187741) (lf 7896107282434980642868) (lf 106115557187741) (lf 106115557187741)) (lf 48934106603593) (lf 9372063017957968363734)) (node (node (lf 53330676293657) (lf 7084387473004291375120) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744829) (lf 9298086860234290741312) (lf 141300197744829) (lf 141300197744829)) (lf 17114603743) (lf 9445872513900345131228))) (node (node (node (lf 2885804043) (lf 3424553) (lf 2885804043) (lf 2885804043)) (node (lf 15906349229) (lf 123151745450008) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769480) (lf 15638257863)) (node (node (lf 11879587985) (lf 3211631) (lf 11879587985) (lf 11879587985)) (node (lf 3825655861) (lf 9371810775139363586092) (lf 3825655861) (lf 3825655861)) (lf 114912858316945) (lf 16443662547)) (node (node (lf 12684894365) (lf 900827140743299136) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808193998979228) (lf 7600959378354602573878) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 103972048137830297584173128) (lf 136905775554777)) (node (node (lf 1008911880453062800) (lf 7896134284241535614992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 581699) (lf 9150503904843137646664) (lf 581699) (lf 581699)) (lf 106390194929471083827036192) (lf 1153061709118619870))) (node (node (node (lf 94568470151306) (lf 3178813) (lf 94568470151306) (lf 94568470151306)) (node (lf 855780697969082510) (lf 9371909845535072895004) (lf 855780697969082510) (lf 855780697969082510)) (lf 14832771277) (lf 15906726091)) (node (node (lf 12080873618) (lf 3277175) (lf 12080873618) (lf 12080873618)) (node (lf 105016045559979) (lf 9371783754641110941742) (lf 105016045559979) (lf 105016045559979)) (lf 64327403610181) (lf 112434528969722038816768052)) (node (node (lf 105014166282383) (lf 123156241842260) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405471) (lf 9371909859828724056118) (lf 106115691405471) (lf 106115691405471)) (lf 1810643) (lf 9445854497302006923448)) (node (node (lf 401417) (lf 900806791724777496) (lf 401417) (lf 401417)) (node (lf 125907840344261) (lf 963883575726997582) (lf 125907840344261) (lf 125907840344261)) (lf 8302034753247350751392) (lf 8658034753))))) (node (node (node (node (node (lf 548869) (lf 141304359002305) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 1144001175226662936) (lf 1515687) (lf 1515687)) (node (lf 125358017388738) (lf 9371909873022863589454) (lf 125358017388738) (lf 125358017388738)) (lf 876645)) (node (node (lf 112161730035856) (lf 3277119) (lf 112161730035856) (lf 112161730035856)) (node (lf 401425) (lf 7600842271570151194654) (lf 401425) (lf 401425)) (lf 15906611405) (lf 1941613)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610987) (lf 9371846805035894243374) (lf 138001528610987) (lf 138001528610987)) (lf 65426780905495) (lf 9298276040563618513076)) (node (node (lf 105014031999119) (lf 1144037461594194016) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691307167) (lf 9372080996614564446262) (lf 106115691307167) (lf 106115691307167)) (lf 1827019) (lf 16980599019))) (node (node (node (lf 873787397950750854) (lf 3219847) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 10994736874783114616842) (lf 918834384642424856) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7896134315035445444742) (lf 1540156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892515)) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 864777995511398430) (lf 1482805) (lf 1482805)) (lf 936862535504150670) (lf 876623)) (node (node (lf 819742003734659206) (lf 1008895937198424092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723839311925) (lf 9372080992216517935150) (lf 68723839311925) (lf 68723839311925)) (lf 122609976533143) (lf 136905775538391)) (node (node (lf 35736342749201) (lf 7600842263873569800208) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751483038) (lf 9371846814931498893376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101304989) (lf 139105067245757))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 1116998268757737496) (lf 11611234469) (lf 11611234469)) (lf 128107132035271) (lf 15906676933)) (node (node (lf 44532435656719) (lf 3195235) (lf 44532435656719) (lf 44532435656719)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (lf 5436448841) (lf 1056873)) (node (node (lf 10671579283) (lf 1008905283517022260) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 7379535399074901999670) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348761) (lf 9372058511608756486326)) (node (node (lf 123705863954589) (lf 8265006115321614434320) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 1135012667535818816) (lf 141300197744801) (lf 141300197744801)) (lf 17114587343) (lf 8658083959))) (node (node (node (lf 10403045515) (lf 3309867) (lf 10403045515) (lf 10403045515)) (node (lf 3154468879) (lf 1144031961552699416) (lf 3154468879) (lf 3154468879)) (lf 13893197963) (lf 991337)) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 819750795330633774) (lf 12953526455) (lf 12953526455)) (lf 114912724066449) (lf 68727329415253)) (node (node (lf 1302559) (lf 927851487487967304) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 9298077847537477845046) (lf 69823350956063) (lf 69823350956063)) (lf 123709622509769) (lf 136905775325369)) (node (node (lf 12148121765) (lf 1116971880478834704) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 8265069196502723313736) (lf 1613893) (lf 1613893)) (lf 123709890961617) (lf 1148555360443547838)))) (node (node (node (node (lf 155659) (lf 141304224751841) (lf 155659) (lf 155659)) (node (lf 1351817) (lf 837765192095219736) (lf 1351817) (lf 1351817)) (node (lf 98531217821735768226848834) (lf 1117015860944044116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 942183)) (node (node (lf 43433863553039) (lf 3522881) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953460909) (lf 9150368773764572102686) (lf 12953460909) (lf 12953460909)) (lf 44535523106831) (lf 139104127639757)) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 8265069182209072152622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 135804250415315) (lf 1135043461982748852)) (node (node (lf 7010483411371519295630) (lf 1008885487810838544) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015911309471) (lf 8265006138411358617658) (lf 105015911309471) (lf 105015911309471)) (lf 2056403) (lf 16846250171))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 129204361732267) (lf 1116992771199516696) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 1704016) (lf 1646665) (lf 1646665)) (lf 1990851)) (node (node (lf 113810124955787) (lf 3211601) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058213) (lf 7527172388865490616350) (lf 12685058213) (lf 12685058213)) (lf 1712209) (lf 843823)) (node (node (lf 963870386419851398) (lf 1008895937332641822) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95509714830349899919687724) (lf 9150404814656219037748) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8191327264458147414166) (lf 136905775440087)) (node (node (lf 35736342732825) (lf 9297942718657935556624) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356260897) (lf 8265060184905422045248) (lf 35738356260897) (lf 35738356260897)) (lf 6510338135) (lf 141304224719037))) (node (node (node (lf 1677860873) (lf 3326231) (lf 1677860873) (lf 1677860873)) (node (lf 15906218155) (lf 963880277192015896) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 9003074085041038983332)) (node (node (lf 10805715087) (lf 3342691) (lf 10805715087) (lf 10805715087)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (lf 5436448785) (lf 8657936465)) (node (node (lf 6862900449933387776138) (lf 963870386754863158) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 7527136373262611120182) (lf 139100905971869) (lf 139100905971869)) (lf 53332287332377) (lf 70926621139033)) (node (node (lf 123708011454621) (lf 7600959357463881646096) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 9371909865326282195008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70925010280529) (lf 141304358985975))) (node (node (node (lf 10537279627) (lf 3162419) (lf 10537279627) (lf 10537279627)) (node (lf 105015240155279) (lf 6862972507520915324956) (lf 105015240155279) (lf 105015240155279)) (lf 130306155323595) (lf 16712016073)) (node (node (lf 1728659) (lf 3228021) (lf 1728659) (lf 1728659)) (node (lf 16711688377) (lf 7084387489496965791790) (lf 16711688377) (lf 16711688377)) (lf 941365585509941392) (lf 66528306045013)) (node (node (lf 34636696838159) (lf 1008916278633300040) (lf 34636696838159) (lf 34636696838159)) (node (lf 96114251527134608856891438) (lf 963870381587464246) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 123159866687688) (lf 136905641238745)) (node (node (lf 11745419399) (lf 9298167898639304491024) (lf 11745419399) (lf 11745419399)) (node (lf 46734143692805) (lf 9298122893429356281928) (lf 46734143692805) (lf 46734143692805)) (lf 123709890896033) (lf 8658083961)))) (node (node (node (node (lf 1138823) (lf 1157564759124410592) (lf 1138823) (lf 1138823)) (node (lf 1908913) (lf 95663149137944) (lf 1908913) (lf 1908913)) (node (lf 98531217821735768159698950) (lf 9372062999808240975958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892581)) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873589) (lf 7600878300367170224158) (lf 3959873589) (lf 3959873589)) (lf 114912858300559) (lf 130307497500845)) (node (node (lf 84023517546408279848181766) (lf 89619861536784) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738222026805) (lf 1008901980485746734) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881943) (lf 69826975031351)) (node (node (lf 8191210140627843072142) (lf 6715326490739862650896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 7600959380553625829434) (lf 140200551866527) (lf 140200551866527)) (lf 2056347) (lf 70926889558077))) (node (node (node (lf 13355786375) (lf 3162383) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 918836583665713176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 2015350) (lf 48933703852101) (lf 48933703852101)) (lf 7047258181)) (node (node (lf 113811198828687) (lf 3211609) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 1116979577060229150) (lf 1499191) (lf 1499191)) (lf 44535523155985) (lf 8523702351)) (node (node (lf 48932092846103) (lf 1008900885470511148) (lf 48932092846103) (lf 48932092846103)) (node (lf 95509714830349899516968988) (lf 7600923348458071916596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9076798001593970114710) (lf 135805995245751)) (node (node (lf 53330676293661) (lf 7896026197850478526480) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 7896134310629814681664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8523604055) (lf 139104664527069))) (node (node (node (lf 13490069641) (lf 3490077) (lf 13490069641) (lf 13490069641)) (node (lf 12684992677) (lf 1144026463994478616) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 843815)) (node (node (lf 114909770817679) (lf 3260781) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107986675685179542) (lf 8265006130714777223212) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 101553310987325458780586000) (lf 974963)) (node (node (lf 1286299) (lf 900827140340645946) (lf 1286299) (lf 1286299)) (node (lf 9298023808194401697948) (lf 9150449851752004452406) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287234073) (lf 113643749955258445145505848)) (node (node (lf 1008911880453079196) (lf 9150503874056812068880) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933327044768) (lf 7600977402648716738632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 106390194929471084095537232) (lf 141304358756543))) (node (node (node (lf 13758603409) (lf 3309875) (lf 13758603409) (lf 13758603409)) (node (lf 105015105872015) (lf 9371810766343270563868) (lf 105015105872015) (lf 105015105872015)) (lf 15906480331) (lf 7315742763)) (node (node (lf 12080873618) (lf 3211639) (lf 12080873618) (lf 12080873618)) (node (lf 34638710399019) (lf 8264979110216524578862) (lf 34638710399019) (lf 34638710399019)) (lf 5839167571) (lf 112434676557187077582389332)) (node (node (lf 88521357582479) (lf 1008919577168183374) (lf 88521357582479) (lf 88521357582479)) (node (lf 96114251522628260181950494) (lf 8265105215404137693238) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136354476007624) (lf 9445854497302812360888)) (node (node (lf 8486322024707295297670) (lf 1008892084880637976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141302345441441) (lf 8658067553)))) (node (node (node (node (lf 1204363) (lf 1157564758855778496) (lf 1204363) (lf 1204363)) (node (lf 8560118009300832780424) (lf 927840484519739416) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 118210990497927) (lf 1163278) (lf 118210990497927) (lf 118210990497927)) (lf 1876131)) (node (node (lf 113809185431691) (lf 3162439) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378164162030911540) (lf 7084387480700872769566) (lf 1378164162030911540) (lf 1378164162030911540)) (lf 113813078204559) (lf 1135037413930401964)) (node (node (lf 100615985488007) (lf 1008913528579162128) (lf 100615985488007) (lf 100615985488007)) (node (lf 33539064504349) (lf 9371909855430677545006) (lf 33539064504349) (lf 33539064504349)) (lf 135804116164807) (lf 113038991888536552793096246)) (node (node (lf 18144022470673) (lf 8264852992934283558928) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551768223) (lf 9150503897146556252218) (lf 140200551768223) (lf 140200551768223)) (lf 8389369941) (lf 141304224768245))) (node (node (node (lf 11208417415) (lf 3293455) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 918839882200645656) (lf 59927477723179) (lf 59927477723179)) (lf 119310502125765) (lf 15906709733)) (node (node (lf 7600842271574581174410) (lf 3440993) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65425170161687) (lf 6715425585324827770924) (lf 65425170161687) (lf 65425170161687)) (lf 6510223439) (lf 8523472943)) (node (node (lf 10330573028833030774792) (lf 927848737299611694) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 139100906021037) (lf 7896134304032744914996) (lf 139100906021037) (lf 139100906021037)) (lf 66526426882133) (lf 9372063017957968363702)) (node (node (lf 87045020344130017658339344) (lf 7600896307069098344464) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691389089) (lf 9371873836529263165504) (lf 106115691389089) (lf 106115691389089)) (lf 15101321375) (lf 9445872513900345000124))) (node (node (node (lf 1171595) (lf 3162411) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488486564) (lf 136347495596056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443753096) (lf 16577781959)) (node (node (lf 14027071633) (lf 3244399) (lf 14027071633) (lf 14027071633)) (node (lf 3825655833) (lf 7600959372857044434988) (lf 3825655833) (lf 3825655833)) (lf 123709085573321) (lf 16846348531)) (node (node (lf 14832378013) (lf 107215269298240) (lf 14832378013) (lf 14832378013)) (node (lf 1564735) (lf 900819986669961270) (lf 1564735) (lf 1564735)) (lf 103971162662587912732344344) (lf 136905775554745)) (node (node (lf 1351843) (lf 8265069165716397735952) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9298077857433082495048) (lf 1614019) (lf 1614019)) (lf 106390194929469984315408416) (lf 1153061709118619838))) (node (node (node (lf 112160656195722) (lf 3195197) (lf 112160656195722) (lf 112160656195722)) (node (lf 855780697969049742) (lf 9372062967922403770396) (lf 855780697969049742) (lf 855780697969049742)) (lf 15906513101) (lf 15906726059)) (node (node (lf 1474716) (lf 3309943) (lf 1474716) (lf 1474716)) (node (lf 105016045559963) (lf 7600923345159537033262) (lf 105016045559963) (lf 105016045559963)) (lf 1761367) (lf 112434676543674628493180980)) (node (node (lf 122606352326799) (lf 136350381572180) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200686117051) (lf 9298167919530025418806) (lf 140200686117051) (lf 140200686117051)) (lf 1810635) (lf 9445854496202495295672)) (node (node (lf 466953) (lf 927828389891653656) (lf 466953) (lf 466953)) (node (lf 1026932878649893058) (lf 1117005965339295822) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9445746397716005191840) (lf 8657838145))))))
set_option maxRecDepth 524288 in
private def p529141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c03181bf046e08ec12582f3184e336466488270d7221c4677864b186a08ce36a8ca6837f099c61282691852338c130802918560124025800300021864310862919da05840ad8c27184633d404a8837104621640df83b51872012c00280010092000c0148c2b19ea025441d882b1092044427f806303c633bc11982f319920adc15e8c370faa1d1a67ac3df0922124c679cc2f185a33c623d843d080533be1ef807b080d33b61348c290092012c002800300021ad404a883b1056212435c810e99d7192c3194ce9854e0a82671c04900960014001800119c6043c424882b10761ad404a4ce78c723132672c47b185d338e0bf81510d71335e1ef8483080d3336001823d04ba08a435ec67718651ae61338c25056e00a461583df0092012c00380050006000466c82bd104e30dc4638ccd09fe0444424882b1076025424886bd09261ae46178c2d08f610f42018c610c6a313461a4ccd805230ac1ef8ccd0916335a66ac43d0849333603180291856012402680030002025441d882b1146333c66a847b010a093c6198ccd0e8e1f543618c3899c3141c2828c2d186210fc2024cdf80c608ea66ec6d30c72336e41388c70c2933660148c2b07be012402580050006000441c8847012a043c088848b057a13fc61b8cd78922124c6178c2d087a197c2124cd5985e018c0148c2b19a63346042848519a1334e617824f19a31b146194ccf8ca2197c2098c2c999b0f7c30d84069997037c23d807e999300a46158049009600140018001021e211c4248827105621c441d82a5012a1b542488493186a30bc616843d18c1331e00286d7054933161528cc3908e33064858870997f12142034cbd905e213265dc2bd186d32e633c822a996f054407f485f9212217a65ac867012e32ce417883e996301741278c24995f1f54656c6c9187109261248c2498f331e46124cab85ea0a7a654c6090c0a14043914ca785520a8a652c8611947242c41c4ca18e9a1c7a64fc435091e104a63cc01b002e31e264ecc2d00823082646cc8d1841326e11c8c24993318a43824c979216218264ac0cf02fa076a649c60905f20a8a648c01b002e19fc1278236991f0bcc6354763878e308a255c763186d129e25385870955323601c8c1e9917227c48488ac9813322c60487fd1771322e3fd87ff1775322614987ff15fd321e00c80f8990b1c8c641c8fd1903238c4524c7f846e30921d4c3a9185131f63828c3498f700fc6104c798cfe08da2fbc5f7184531de40e856d103131d615c82a498e72184638c90b114131b61d88797065d31ae11d8c2498d310bc24584ff081630b41f0803d084d1c7632287ab0d35020e0348c2101061c74634488185fa08ca38ec27502ff0ae4614415f8bf20f340ee41178f261a32041c06902fe30dc01e849b07c2197c21685191862308427f81170106044c09a8c2301ae311c1308c6b185210a463a815b075a01f40af824b1046309c17a888106d9020e635803d07c2126c0bf8c370cbe10b4292806903c62114411808302be08e406980bb029631140c9422f88fe13c20b9c6d90c8a18ca0afc03d07c2126c0bf8c370cbe10a4223871d04e611241368247043e08f4216852500d2078c069824f017630cc33a802702be051c0c9415f807a0f8424d865f085210b421e8c2b112618ec06980bb07b6147c292817302b601fc235847d08e2312c2cc8c350dbe1d7c31d88d10d1a1e4c156870881071c7401e83e1093605fc61b865f085a147c292806903c61a04341822f01a602ec63681930b3211f40af808298db051c013471d80d231a208bc49b007a01a40b38117018609d461444f98cfe30ca0bfc17f057a30820bfcc21007a126c63783e100d231ac614811718e61f340bf8621085210bc21e8445185630c409a8c2301ae311c130871c82ff30846358c290f9a31cc03481170ca600f424d8c6f18da09840bf8375110a20ac47c8c7082ff126c6108c7318d631b41308c7704e630a403481170e2205fc6118135037a0ecc6188c390be613cc05382db153505fe01e83e1093630846398c6b18da098463b842700d21c440f180d7017605fc27985f50a6213e40134c7798d630a43e68069022e00f424d8c6f085e10f42228c2b186204d461180d70e3b1c741ba83ad18eb056c03f84e503b91c761ed865311022214411882b112623e4391871d0c1215543a783f3187211ac2fc84f098db126c01e83e100d2078c6108c47018608ec06b814b1846064c09a85c518d931ce0348c2118d630a408b8c21007a126c6378113109a20bc47f8c290ca61f34638c6d70e4531be1f084ff0a0a31b62138445186131ae034827518d3034c6234c6785e60a9208bc49b007a059c0b580bb01ae308a089c1130016045a632c6790c291c7638e860f0e41318e61987b3184d318632583df0809317e32c848f18bb00bc2094c5b87be101a62cc42f087a113c6168c3107ba196401785010829315e616843f18613156302860d0d19314e06984f098a3078c1308269046e01a460f4c4f8cf209943604c4d8daa1852625c42f088a0fcc27e8c30989310bc21e8445185630c427e83f888270f742094c47807a126c05e4c4582b601f2621c3af02da0dca620c03901ae05dc05d4c3f8cea078c612823f187b099417b82249877031406980df183e308c134809b82da026604c80090135) (ReplayFast.packedGroup 6 0x44427f8cd51a0a342a0c0c685056e07240df8029185601240268003000232fc611815b030230940318ccb185e124404b8837107620fc411882b105e23ac42488a311ca333c56089a5045a33424d2c0291856012c0028001134a0e940b3811095830f1c65649a580c6078c27f8d050e8e1d1411c89a50db21d246838c34830332fc611815b039206fc044802918560f7c0248003000208840c082f3197233e4430827b104e07bc0f88839012e19362458491092630bc61683bf887a10a20c0c221197e308c34282b7005230ac0c086170c36191c325864d19fa30cc61a8167074a0eec1df83c3184e0ad412f82f9055208fc56041818d0a0adc33c8cbf1846056c0df80291856012402680030002335c67a8097107220ec413882b10c2228c65c8227199e0be411e8c2707760e940b3818102ea33f436f86e10b3211d40328084997f1a1415b81bf005230ac024804b009a0014001800102d2024c41b8839107620fc4118827105620bc42c88eb10c221c442488a311ca044427f8cd5199e34143a387450c3618c436886d90e9230d465f8c2500c6341c684c23905e60bf41198c269a0f093c1258c33184e18e43cd82a90df132fe0148c2b07be012402580030cf232e4511822705e60a5c613823d02c2334c1ac87930df218e465f4d01803e03e2670c485186532fe65f8c3299a70f7c1d683bd1a0e070a511c2f9046526ce17680fe8d0b07240df802918560124025804d000a000c0008d0302d2308c34287c5073626cc04b8839107620fc413882b105e218442488e5022a34146698c390faa30dc3298d0f1445334e0ad80291856342c6844685837e00a461580490096001c002800300021a1461b8653144618d4323864b186630d433a86d30c2a231c4138839108e025c08a84ff19a9288e0df8029185601240258005000600046708cf5022a340404b46858d0a340c0b48c2302b6059c0e481bf005230ac024804b009a0014001800119a626cc04b88391076209c41588711092228c08a8ccf09fe1d1c36882a505e6288a4d9c491092630bc61680df087a26ca511c3a507760f1c6138c3914460be4684cc2500c633ee66586c9185d334e0ad8089005230ac1c681ed19f209ec0f180631996334c11c4cf981ba0a240438cf188f633b62428ca699d70b9407f49a587be1b4436a8cea8d7b001400182a505420be41538c2706a608f412e86bd044d1a1668181691846056c0e481bf011200a461580490096001400180010c3233d404b8839107620fc413882b105e218442488e5022a34141c0838d03da33e4339815b005230ac0018221044e32e413d823d05f20374613807d010e0d6403284850f0e1a120e4c1bf005230ac024804b009a000c0008ced056e342461189a5012e20e441d883f104e20ac4178861114623946788cfb0392337c3e28c251a1619e461c86c10faa34363298c3699f7056c0148c2b05e633ec65cc003197133c60148c2b07be013400380010c3219cc6828411185a34343e286c10ca630dc3ea8c390d9233c2686c67302b600a461580490096000c0e482f3045633e661280630cfe33e2684cced056e06fc0148c2b0092012c0028003000205a40498837107220ec41f8823104e20ac417885910c221c442488a311ca044427f8cd51a0a34243e28d0d18721f5461b865319c2343e36086470cea30ca686cd0b184a078c35c8cdf184e0e5c1bf83b51509342e0148c2b000619e4113823d0d921b0c6178c3308f6191c34e4d0989fe0adc026800300020af461b8ccf0e8e186c31886d9186a34241798233184e1ae465c8c249a1300a461583df0092012c0018cdf074630941d686790456070c17c8c27077a341e61c85d50ba630bc618847b089e100a682c4ff07be186431086290ce6338461b8d050e8d33b60df8d0302d2308c6768d070f8a000c0008049009a00a461589a5012e20fc41788e51072209c438886102b63424002800319be309433c822704561b0411e82f90c1e309c15083bb054e0d4a683c1bf009201340148c2b1a0605a461189a519da059c00180010092025c41c882710e2012c6838d0985e6331c6848c36934b12442498c2f185a037c21e89a49a1300a461583df0092013400280030002025c41c883b104e20ac430887111460a9466786130da21b541158c35184a192c0f186329a0f0e9c1dd8c2719be309417c8a0e99bf078c66f4cd587be122c248849319ea30bc616861719a933b668181691846059c0df802918560f7c024804b000a000c00086190ce633d404b8839107620fc413882b105e218442488e5022a338461b8ced1a0b1f143ea86c118721954679c6c919e533c66788c2e99db19cc0018ced184a08ac17982f9074e0eec6134d03837e0124025800500060004049810f1a0320ec4c4c8fb109107261d183ab0392262267fc5d10ac9213e418884e99d733ac61a4cfd837e0124025800500060004049883b105621240878111056e13fc15e8cef8e8e30da0dfc029185609840df81691846056c677826719f730940f180631996334c11b4233800a08ca67ccccb194d33861ef8ce099ef24244754cef837e05a46118267184a33b633f8c33005230ac0ad806319962202671c8f9199323ec46f4ca7986622063628c2e8d73018c125888084770f7c07784fa837f09840148c2b000a09a41338c29184a)) (q (ReplayFast.packedGroup 6 0x338c2cc815701f1344e0b4810e9a23154437f4d0f82de09a404e4d0590ea238c465424b8496309a67ec909108933c60678c1e99b3168c2fd47998f32332611f868c997704d42e98562995f13f431e83f299431c143a48c918dae1c7a48bc6d31941207633f87b3049a1a6a374c0030cf2089a060c00518e902fe05f8017018110fe0028001026a05ac088418185ea08ca025c7b3079a2072023c2b9023100a60148c2b07be060460f8047007a33641df804b184203ac02f8c90877f0f7c21f84008097012c1df8c36809730c40148c2b19b20b0461a86d50096001400082bd0a0a194c3a681150dd21c7a1dfc181183e011c01e802918560f7c32f891709360efa40fc81f1865245e66c8029122e30aa45cc82f1171245e65d8c2e903f19ec31946e9909a22f447f464d903a30e20d5c749009b207c61c4047805230ac1ef8cf10356011a024ccc91145011e0c08c1f0dd200e4610864d186e011c000804d009200a46158c2d19e2342c61182c1186a195402f804b000e00146188503082a2294416884b19760444617816b01a630a403f87d90fb61f540b08163187217fc3df8c270ba61e5c4f746e98c9a30dc02387c50302307c000804d009200a46158c2d0caa017c1ef804b1a0a33f461080eb19a2009c6128917185e123420988a31056237c6278caf185119366168181183e1ba401c864d18411ba60148c2b185a33c40c08c1f00be0f7c3268c2101d63242023c029185633c41ef8047186206ae20384010c8e113c65340478302307c000804d005230ac6168cf11a16011c01c8c2118460b0461a865500be012c00380050a06105444f88a1114a208c413882d10fa22d4463884b197604540888c2f056e034c03f808102a2058411e8c2718b6185c30d86350c8e1cfc61987490cea1e6c2b185610c2a06ac37483369a17017c067815b00fd011e0148c2b07be060460f805f1a0a30c40248cf10096011c6118cfd184203ac013861f0c4e18c448b8cd7080630bc22e85d10cde1cf429485fd124934160148c2b000201346168cf1058230d432a83df000e101c2008647089e30cc6178675091a339c2098d0398e2231a67ec101005230ac000804d009230b467886550302307c02f83df0096001c0028c310a061054452882d109604440b38cbb185e034c48b80bb004e1274077852f131932ee3628cba99f7242444f447b88f6308a458c8e31161322e64584d699f301dc07c491781a6245a67ac187024d33ce0138ce381de03b42cc4c91804e187c203464d8096013400380050002196428382bd022a1054640884a83f31d746184181805230ac1ef8049000e000c0008181184203ac0fc8c370ca63244616804119a230941338cd9058230d4369864d012e20e441388c718ca18d4203464d99ea185c3264cd9805233566788c2a99a7242441b4cd183c6018c0134c9183f230dc3298181184203ac0148c2b07be012402680070006000424984131142228c413882b118e20ec04b826104ce30940f18063004e3244619867503f60b0461a86d30c721852667c7c9187132ee62d8ac18c8e30ca43dcc27054e058407e486b8a5603f241fc8a70c2a20bc4664747810e14ae0b08c2683ff018401341f983f230a40c08c2101d600a461583df00920134001800104d207fc04b88391076209c4158861114614ac61281e300c6009c0208c2d0d7b1954209452b85f632e20fcc181184203ac0fc847b82b603e20fcc181184203ac0148c2b07be01240268007000600040fc8c2503c6018c0138041185a07fc32a84131142228c413882b118e20ec04b8261192230cc33a81fb0582339c61a42c187be192c20341fb88f622020fccc23030230840148c2b0092000c00082670cf207fc04b8839104e218411582f303f21f143ea81fb187107fe66a849303fb14ac61641fb83023084026883b1056228c0fd852b1976124c61641fb907e20bc472883b1056228c0c08c21005230ac1ef804d0002335466786c10caa1b246168c2f008210f421541f98442060461082cd01d602240148c2b00920134001800103f2059c1d583a5051609ec0f781f10262193404b89a5197507e60c08c21059a19e41af8711009207fc0fe81fb03f2001c0018001012620dc41c8823104e2164475886110e2231c115822705f208f461381610e8e0d641a98793054e0ac461a86d50d7a0b0443d883510d6090467386390ca2195437c8c2d0e9214ac3a24747859a00a461580490096334c56083b9077a185c321864b0e8e1cfc28e877e999703ac0954cbb800e000427f852b082230b2560c02918560124025861b0db2334c61a8a23184d072630d86df0dc207224d2c83b0d0b23ec45141c999ae16620c0c181185205bc15c8d0283031a140c08cba837f338c3604181805230ac0c087d5187226946128063037e05a4611815b19f506fe4d28c2500c6078c0c087d5187207241ca8685056e06fc0148c2b0092012c00280030002024c41d883f105620bc42488e5022213fc66a8d050472093c66549a583021f5461c8685037e00a461589a502162b043238ccb8d8630ca65fc83f117a2392326c3df0c992b060148c2b07be012402680070006000467a8097107620ac451841119e5269634282b703021f5461c81bf005230ac024804b000a000c000809319b220ec41f8827105620bc430884911ca) (ReplayFast.packedGroup 6 0x30c461a83bd18721d4461785cf000e11ac2b28c31186a0ef461c8c2f01821d443078605000e0014235848504ba05846158437195e21246a88893054e1e4c411835b10de319a1decc31077a309c0038c2f08d612146158437195e224c68e882310de08ca1dec6cd0182183c6178c310f660ae461483bd000e0014235848504ba0584615835d06b210dc65782a705e622745e682a28d9b30bc61886cd184e001c2358485185610dc657889d179a33b2366c0c10c1e30bc6188ca118521ecc003846b090a30ac21b8caf1126208c42286cd18460f3460a4ca18f6603043078c2f18620ef460ac007000a11ac242825d02c230ac1ae8437195e0a9c44e82a1179b20c443c4bcb8aba225448588b696bf10bc21b8c61185529ee1de8c28911b0a9469d889290af23ec477447588ea30aa426c831108121263078605086e13f46578d4f0df920be416883c86070c1418185988faf307c02f807c8e6705bc60f46cd800a000409a816b021d1a5e67b886e8cff346c150417f906221a2060c0c1195904de32287b905621c1a060c17f0f8a30bc6188137194e19143d5867f18521a5c61b8505057a1b3461386d705ea1c8c69980c08d9b0ac415e85050f561b5c39188f704ba0584413835b10e20bcc66346978f5619143e283e1000a197c36c87d30eb205043838153184e0a9c15c82f508ee351414e8c1f10e600f44158d2910c63494612467f8f8a00140008c3102021f543eb8c370a0a0af436b867f0e46309c47b88ff104e20bc438884d198e0a8408a8321062e04d461183c7179a3284298467f877a1ebc36b8d470e451686430890b11b9054e2d4870482831d6436c82b10f5e1c1a09bc67f186e0af461a867f186e1b4c0bf87c5186214143a6871911ee209c4388005020204dc2e18696826f00040028c370da61f14282874d0e3223fc417884d022a04d461181370232059c47b882710e2218461786c51866050461481530fce16f42d0815d879a05740eb415398521e343c181530b4306046134153879a057469041419846059c3f4835f078e056c0eb8809100a30545e58a7b0d9a0edc2d0832b028222340a9883310ad1a5e29880ef19d203ea33fc17f0faa30a415c817f0faa30a43e787d30cbe11ac6188c2f186a1b1461987c50e661a5c402867f10921a6c1278d609093001c31a8647185610dc68f467f87c219fc61282fb1a4a35144308c1f104e00f446e842d0916313a399c65f186a0f84618873b0e6635840f1867f0c66191c615843709fa11dc2438ce319a2107c5af4697985e05fc2358c310d8a30cc3ea87d30f9e1a5c614865f0f8a0f840038d671092308c6848c271abe18c46b082f519da35144378c1f104600f40348893085a10ac0138461085e338c65784811855357e614865f07c204043a18d5f0c8e18fc34a8d4d10420b9c1684d5f8c66078c6af4d098f660f34410484987c2001c002800108d604d40b5810f108a2124411882b112620ec6848c1f007a10ac2178caf1aa9359e614867f1abd35964308d639216220a34bcc290cbe1f141f087251ac2078c33f86330d2e11dc243806319c6009c11c803d05e6351460f4d619852357e6128d5d8daa0bec0608d2f1a49356e41388c70cea18520bfc17f1959355e68e8cc699431b740028d5719420a9c47b88270dae21c41504cad995a30ba6acc1351459355e36e870c8ef303bc07c47758eea086c3bc45658aca35562428c2a8acb10dc27e8caf112a209c45b855d021215926a9c3010f5234b205dc0bb183d354621b84fd195e1bdc6a7c89911c623c26a6c3e1041207cc22f842a9a930ac40b084750906192c38680fd0f4e338a69dc82310dd34d643c86f9106223ca0bfc17f194e34d461b8c29057e30c428286d71a9234ec6134d49986230dc2828c29057e04046a483cd0792308c16a87cd026a28ca69acc3102fe329c61b82bd1a6905d60ba8c229a6f0a9c69b4d4b91f621ca69ac5051a96309c69a8c350f561b5c00280011a3a331c4388827108e23dc08a871f026a1d2461183c71031352e1de8d498f661b5c6a389170e3e30d43a4864505621c3a6a3c6d7000a23dc41388710542331c15382f302c20d5a6a2c2691a12350e0b783771a8320f469fc8e3110d34f60018677047e08a269dc2f5198e21c441388f71a731f343914ce7904e231c67348d7905a235a69bcc2302b603da69ac91719da34ce66088f69a6320b44324d2f90e623ec4314d279a4e06142cc4d2d8dbe19ec3c84d2b9a4e307a694c1e30cfe01a431980270dbe338a690cd2106b1349e01e865f07c21494250842c9a4b099465c4d21847a093461282650dd108ee370851f04750bf617e8c249a2305746114d0f85f208a2684c0030002343a682cd05054133b600286d505520a82440c79b0552344437c417f8cbe001c6178c3108d633b4615843711020adc68b8c350c7a32bc449882310de23146908c331a1205fa687c4911a1d342600386d5189a31943398c2503c6018c1278d089a43001c673c67519cd22066188c2f19da30ac23588811866348461a8d238db21d6432287ab0e09347617982f9184a078c031867f1a39348621b80070c7a347e6578893104621bc4628007000a1b546268c65054a19cc61282f303c6018c68ec24f047108de61281e3046d346e15380fe9a330ac43d787089a2f1b643ac873e9a2b))) (q (q (ReplayFast.packedGroup 6 0x21213ac151010d04f6074863b1866182c30486050ae215dc27f842f088a30b401884151142209c4388d1d0545030613a8c1e808317cc3d5876b0ae2205c38285770b861b6436e84450a6d00fe0958c2b0c7630cc15982ad184e0a9c61080eb007e0104217844508a230b406085f30ed615c427f851d072216d461b40c1855a04ac6158c21007e010431d8c33187204f419687030ada0302196cc3914be1fec3fe87ef14ba290c53185f507a6241c1bf8a38827b30e4156812b1856308401f80410c7630cc61383f1065a04f42fa856d09ca0f4c4838a55146e1fbc1bf8a56827b309c610803f00820ab4159812b185603ac228845318720fc4196813d051e18ec61986350e2e294c35187fb0e062952196c32d147e139452287f70ff629243818a46865b0ec41da8c29184617d40bc81db09ce1ffc529413d8eaa0f62020c0eb025630ac61380410ade15dc28e851b0ed61c0c61b8c2d18721fb41f680c194c21fdc52e4041825630ac31d8c33055a03ac23f85f31872309c2fa8c23076a179c28b88350c7630cc31a8041027a1b3434e86a30cf61c0c2b9851d02f630dc06084ee827b28fc1f58a3c81831c4461c8c2718460ed433e84ad0fba16643e3803900ce060c525812701720e041e9404187c2010428d842b0ae61884416403f984204ac615863b18660ab431a80c1027a0cb401f8c2d07c2010428d8427085615bc2b9862109b620b63818698807f04ac615863b186611fc01f47ed854e1824302856f0aee13fc3a4876b07221c643e38c38807f04ac61583f107da03ac1568c27054e1824302803f17b20e44416857717b61d243b587030e3230e43f68bde905b309c2fa85f30ad2308c61c8bdd076a2e841e9817b139a068c55787ef07162f82196c13d025630ac1f883ed0c7630cc15982ad184e0a9c31a8717007e1ecc61c832d0bea159c2b68c2317ee212448383b50fde2e6c5d6837f17f10cb631a812b185618ec61980eb088a30b461383910f6630e43058605105a0adc15d8c29106613c42458d1d081e03e444f815102b6208c611887d076a0cb4198823d0f261a8a419c45308a221140bc80e31066049a422cc39184e308c0bd83b5175a2ebc2b587fb176120b630486050e3e1fbc3914717825621121c8c60b0c0a23dc47e8827105a21c445288530829062e60e87f7183504ae2278c60807f0a9c15684ff10920acc61383910e921dac3b78703187200fc1608c2b0c7630cc30486050f8e1c6c47b882710e2347414f403f987213fc38880eb0c6a0adc38b812d025600d401f818b02f20b0410f8c2318560ed431d83f118661a64351867b051e1f745d9439189fe03ac2b98571089e17d42f985e109d630ac31d83f11866241c1c882b70e2e1c540958b9f072e2fea1c8cc390e2218d4304829f10de208c43e87c70721241e68e8c26872330e46138c23076a0e441ec828f0d3a1a8c33d87930fba0cc40d689d887232d3c5d9839117112126613860918520aec17a829f10e2209c44188f7120e15cc2b88849089e17d42f984eb1856308c1e98c3907e20ed43e4837103462702483c6090c0a1d243b58ccf0e3521262b984e50ae104f609e8849089e21164228c2a913b0aec38d48538c12002c015802f05460a8460f82f5056e33d461445b58c6a182430287ab0ed6208440b87050ae21f1431484ff0e3a1c8c2da82bb185121266308c2b027a211631d847f186520d61f285110dba13ea2dac5b5051e00d4419c03f043d1b3614783d88b6b0e2c1c2812686fb0df4614456598d2307a28bc5e10a2e15ba09ec711055a309c31a813d18c230ac31d8c330aca308c3d98c39076a16d41ec828f0d3a1a8c33d87030ae61f1c36685170fb91b365fa83eb17d916d65d283eb175515962fa80df09e90f0e01a8058827b03ac15982ad184e18d4227845108a630ac31d8c33027a13ac3d98c390b6a0f0c071821f007e15941d886cd185116d661c8c2718460ed40bd856597861fec3fb8bc50e062f1a0bdc29307b104f62298451088a1c4407582b3055a309c09e84f10f6630e40bd8c230b6a0ed42b2828f0d3a1a8c314867b0cfa1c0c3e385710e0a145c28887b7095a1f742cc80670072060c5e4828b01711ece3d5876b0c6f326434c417b8e22309c61c83c303b605ec0bc8c290f9218da1e1cc390e221d54102828f07861a7461482d30cf61f2415d87df16e91d5610f83d1007e1b360bc82c9024d18de3f283b1179116d661c8c2718460f641da8565938a06ec5e1413d8e22309c2fa85f30ace17842b684df184630e41da813d0aca27145e081a30fde1fcc38a8aa717922f1c5a88783073a1f822b2cc390e220f64145828f0d3a19ec3ee87c716361ad4600413d9872309c61183b5178a2ffc1ec828b0d6a2c62060cc210a721b8c6138c370db21d7428e85710ae617d42f9844f09ca13ac26f8c23187230ac1da80c10aca0fc45e289e707a6068c166813d156d159661c8c2718460ed45d889d707a6068c1668ab3027b0e2c3a040c18c6e0b8c3aa8903120e20d441988b310a604f4027856507e203044ea45659872309c61183b513b627141ec828b0d6a26a2060c3f109ee274c2da850a800f30b465380c1000e32b46918d0c890b025c1dec839104e21841134007986a03043078605000e30bc618846b077a30e43a88485184e1e5c6a88d54890b) (ReplayFast.packedGroup 6 0x3960cd84af01120392271c4e3185d13862708c2e81bf308c06f8c2e81a7307c0698c2e81b7036c617409f813e307a06acc2f01aa307a523cc3918ee30c21d2c3a518510eae1d58c28861f0c541af8221061d0c4e1af822106250c26110835f062a0c22186c35f062a0c32210c4211859106e20d8c2c816f02dc60f44a58112102425784a4895b102404484ac8953022425784a8816b02d460f44a3881212bc25140a98152307a052c0a5183d02be0578c1e815702ac60f4423884630b220cc4191859107620e8c2c892f307c24b8c2e892b30b424a8c2e893730b4617849b183d12666168499185d128661684a1183d1276617849d183d02f605e8c1e874f0e9c61440bf817e307a11ac2351849290e63c8c32947f30ec61747338e6630da215c42b18591cee39d8c368e6f1cdc61b472d8e5a30da39ac735186d0b1e61b82c718410b56388810106be0b521cec39d1851047e08f8c20824b049461042d38e220d7c16942d78e22040416b42db82020d7c38882da86f30de461442c5986e0b14614438f871e30a2165cc37059630a21ccc39918510e361c68c2887370e6c614411d823a30821c0c3811851206640c8c38819b033460f4a3d9846307c64a8c2882fb30a4611817d183d127e616849f183d00ee01d8c1e806700cc60f403d983e00f46164427884e30b216cc35f0e22040416c42d182020d7c16843c598720f1461443cb984e0f2c611426b985209ac61240dd81ba308a071cc2301c630ba06ccc2f01b2307a068c0d1183d03860708c2e84df30a41378c1e84db30941368c1e9037206c61c47078e0e30d2386c70d18691c3e3878c348e131c2461a435986b2309a1abc357184d0d561aa8c268d371a6c61946a18d4230ca348c691186508b61168c24849309246194245984a0914619425184a2309a12ccc2704b230ca129cc3304a6309a121c2431849095612a8c3284af095c613425b84b630ca12ec25d1865097e34383150442097a15ac6e3062a0ad21a6c34d184d0d3e1a78c26856330d41588c2686970d2c61342ab8556309a157c2af184d0d0e1a18c2682eb05d4614415b82b6308a51cccf1184507160e28c22946f344461345ef985e17bc61145f99872308c2fc8c2e8beb308c61785f51861035e6118c1f01ae30ba4f3cc231842307c6208c2e8ae315c4618415f984e30e4617815f1845049e0938c20825304a4610412f825e30823bdc5390dc61c443bd445d8a7212bc204845c88b310241f384af08b1193e371868707ce193a22dc53908120f9c22d44558a7212bc1f3840908a9117e29c83e7095e117a212c425185927666158c61186915be2b78c3089e713cc61745778aee30c22b9c573186110062008c2a880b1014615465b8cb630da330c661186d197e32f8c2c8cbb197461646d9986a1b6461b451d984230dc28e8c3083fb30840fe8c36859b308461482cd186d07e661a81f9186d1466616851918611a6634c8c328d3f1a7c619469d8d3a30ca278c4f1185d275e60f8c53185d13be2778c2e93ab311461146938d2630ca347c68f1865136e26d8c2e89bb137461744d989b230ba274c4e9185d120e2418c2a890330ac2408c3288e730ac2398c3288f330ac61784791865121e2438c3288df30bc2378c328d2b1a5461944e789ce30ba23bc477186511c62388c2e89131a1c1f384af091111fe619847f185d274e6708c2a87fb0ff461549cd99ca30aa272c4e5185d1f963f4871106be1f92332c4090e221992253c089095e1024253404582020224204804488af14e420484af07ce115a126cc33184e093461242fd984e0bf461446818d023092060cc2901823092125c24b1849093e612824f1865091e1238c2489f313e46124083985a04046128c1f010630ba118c231184901a660f80691849078e0f18c24938b2b04615464b986a192c61543df87be30aa4e0c031105926a63e68c4e920f0b9c0ed485383da09e2424c261017302e460f46978d2e1bfa28cc519186d21161ed83f910560f1a098c131184120ce1ed83f91056103a40bc817187120c661886c309ea17cc61c482d87b60fe4209882b99f6224a413c831115115d62ba8c30904705a408847ed9a2e30da1aec35d184d1e6633b879885870b24161821e8e7f1cfc61b437f86fe30a239ec73d186d1d0e3a18c368fb3194c63247558caa1d52216c42d18591d7636b861487270e4c614412d825a30823aac49318b91ba61d6836e86f70dec614435b86b6309a351cc370fb230a20b0c1610109191e46288c9104620ac44988630dd20fe2201c6470805097612e8c2687ff0ffc615469f8d46186434f4745803e01f2056c0b3015a009a01cc03900be009a3a0c6210c521cf2399c7410c461d1238bc49b0851197e32f8c36878f0f742458655081d033e0b3815b03ae07541e380cf0e6630a2382c4610b8e1662305c211042e097a2dacd3305490fc607580fa87db009407d42398ada08e21c8cccb184108e626f85fa827b0bcc17c8041984a078c11c403f808200fa095c02d1a2501060748101025630ac31d8c33054e18d43048605008230e409e87490eba30dc15e82a110e2209c47b83318f8e1c6a09ec635025630ac31d8c330202010461c8c27054e04f42fa8c23076a03a468e86350c120a8c437882310fa0cc43c9847f0c6d0cc61978331047a054423f832d9a02)) (q (ReplayFast.packedGroup 6 0x309c61a813718650f9e2578539185a0f9c6a64b9f9aae30ca5cdcd1d18650c0e6128303184d05066138c35186e050461c40078a7212bc0034b5f96be30d25a7ccb118650efe6188c2b077e30b258cccd71855012e61c8c271866012c61141c9986e072461548059846342c60f47e799a230923f0ccdf18491ae66138c250d7230a20fdc1fb18551c466668c268c07341c61241c7838e308a0e5c1cb184505e66118c2902f230820c3cc211852061c60f4177984630840bb8c1e8c031fa4257819b0c0117ee29c87e9095e17ea2ffc7e9033614e42ff45fd833614e43f484af0c05064e3f4871106be1f82080c19b02020d7c0c941998a72066c25785fc811304041af8089033106460cd8101011206420cbc19b02020d7c04481968bdb30bc2f68c388be330e42f88c228bd730c42f58c228bd330c42f48c388bcf30c42f38c2e83a7074c61147e3900a30e23efc7e906be1c443ef47dd86be1c443f347d18fd20d7c3f147cf8fd21c443ee4397872e30a20c1cc210306307a0c2cc29030a307a0b8cc2302e230823bfcc390fa230a239ccc370f9e30e2036c06d184901ae0358c1e80cf019c60f4307984a0c1c61442ff98520bfc613430198520c046134305984e0c1461240b38166307a1cfc39f18510e561ca8c28816302c460f4523986e148c610412382463082395c739186d143e618850f186d14de3958c368813102438881010a6d15a62b48c308acf159c618452198421484616451198621444610412182423082296c53908121c4429645318e2214e408085308a5f040429c84090a5d1436616850d186114d629c840902021c4429a451f985a147c61b43a3874630a2371c5390dc61fa43bf47778fd21c4437187768efb1fa438885390ef920264048c38901f203c61c472f8e5e30da398c731186d1ca63948c368eeb14e437187110fd21dd2393c727186d1c963928c368adb15b4618456b8ad630c236dc6db18691b7636e8c348e071c0c61a477398721dcc618476798621d9c61b4765986e1d9461c42ad855a30d23b6cc350eda30e23afcc370ebe30d23b8cc350ee230c2159c2b3186909e61af822104f109fe044835f04fd09ee110808904f509f61af8221011209f20aac155184505960b28c2682b305646134803900630e23d1cc270f4630e23d0cc390f4230ca3dfc7e90dc60c543df47a7984e1e9c61a479f98721e7c61a47a5986a1e9461947b798661edc61a47018e0230d21a0c341184d1ebe6138c390f5e30d23ddcc270f7630ca1a8c351184d1ee66138c330f7230d23d4cc270f5230ca19fc33f184d1c7661a8c390e3a30ca08dc11b184103ce0798c2081e303c461040eb81d630821a9c353184d1c2e3858c34832b066c044835f0329063e0cd810101120d7c0c74273984a09cc60f42c998520b2461042cf986e0b3c610476998721da461a476f98621dbc61a475b986a1d6c61b4035806a3082223cc2d088e30ba220cc2b088230b226fc4df185d13ae2758c2e88a730c42298c2e889730b42258c3088a330c42288c2e958330bc62c8c2a82e730cc61a8173186d1b863708c368dbf1b7c61b46418c8230d2322cc350c8a30ca31fc63f186519263248c328c87190c6154ab398b630aa203c407185511f623e8c2e80c7018c612405f80be307a20fc41f1859198e3318c2c8a3730b4610851b1861110e615844318591136618844d18591126617844918592abe6168c49185d29ee62b8c2a887b30ac617843d1859010e0218c2c806f00dc6164429885230b2222cc2d1862111461743e187c230b2140c35f01120884140431184420c54188430b84420c541af830a94c731446124271984a09c46144277985209dc60f444f986230bc2278c2a94c330b460f8c47185d297e6168c6f185d1ef63f486870dc61ef233ec67d186519ee33d8c328d071a0c6124a57985a312c61743d98fd20c540cd83d887070e0c6144345868a309a1a3c347184d0cee19d8c2687af1fa40cd835f07ad205640a8c3886730ce4613438b871630a21e8c7e906be0c541e84385870a30a21e0cc29078230e21dccc27077230a2406c80d1871202e4058c38879f066c1af8315079d0f4e3f4819b06be0c541e943d58fd20d7c18a819b07a90d261a48c26839f073c61143bb984e308c1dd8c2883a3074461143c998720f24613433d867a309a1c3c3871851201e4038c389027204c61c4811902230e21c4c3891851075e0eb8c2283b7076c61141d983b2308a0eec1dd184507560ea8c2289eb13d461744ed89da30ba410c82118711ed661c87b5184d1ec661987b1187117de61c85f718610f3661c8c23079a309a3accc39186e1d6461a47ab987230cc3d58c348ed730e4618876b18691eb661c87ad18691d8661c8761186d1f566148c390faa30da255cc39095630c23b1cc390ec630a252acc3914f6309a524cc63187108be617822f186517ce61c8c310be630ba1d0c3a11851030e0618c1e8a2b30dc28a8c308a4b30b42928c368fa730e43e98c368a4f30b42938c20831330840c48c1e8a5330842948c368fb730a43ed8c36831b30a40c68c1e8a2730b42898c308bcb30e42f28c2e8bc730e42f18c308bc330c42f08c2e8a6704043888539081214ca3e1c7e90dc60c5434387c28f831a1c18a86e30f8107360e68c22814f029c60f40a18142307a051c0a3183d) (ReplayFast.packedGroup 6 0x14c43ab428395a212ec56642018b9a02844d081bb03e7056c0ee41b18db61662050c4dd08c2028402285c10b922b540ceca81020e04fe0758128814312a4050413b959a2b5c26c84e715a226840dd804f097a16c409d88e911821f0a09dc2870197210c06541218f061efa050c053147101de15e811880a704844d0805300ae2b3403b8ad7034a131425c8a81159e2b4405485c9011d01de09089a100a6015c56680a100ee12ec56885bb011d048602281ad037629b456b85a701660b8c2698acc80a7014c0908ad7034a06c45408a6d01522b4425988528243014c03b411f81d600e203bc0450142168c05982e3159a12ec56880a91502067403b8a6c816704d40cc80eb0b7216fc09440a1959e102c25a84c70b4a2b4456685bb0165014e072828d157a014c56b85570b7e0284567840b098e169456680b383320b8a050c5bf0b4606641718acd09762b44047c4610951014e0d880a0808b014c56b808f008a06ec0d889a1014329b403b84cb159d01160228c9d011e323424784a715a101160508acd011e014c56b8045158e04240828ad51502171420f8c87038a268426084cd15a22b3c05a8461094901160508acd00aa014c0f980b31502076c0838ad5083e011451c40b383e60284566808f00a62b5c0598ad1098226840e28c868167015405a804508390286047805315ae134426289a1159e01dc643408f8bd6023c08f8ac705be048456a84e90142014c56b813b0b5e215444888c30f85023e2f5890309d202cc5668453088a17ac0508017008a07bc55e8c87038a26840478ad109b20202059c4e900a610bc2b78713040201442f584e90142014c56b8ad3190e166c0a181c513420e742ec88bf118224144748851108602cc1418731158e0b7c09f42838b8a02244d084090b1a0a0c55e839911650a0e04784ad15a102ce05980c905062af21cec5c50b6616c456e8ad10a6e02d4044839c8e2710bc27480530aed15962b280148403014c56b82010b6216bc389420189d202840298ad704021f0e2ec859b15a5080602884e9014222fc4828851115610e4100813e8bd7014c05080df03b51596638882489d3014c56b84bd8a9e2b4a050c05315ae069454080a1026a151c0908ad48143014c56b81b114da06ec4d0807700a62b5c0dd89a101422b44270872888172b3c56d86890d3d02860298ad7034a2a040dd89a101421ca4249844480a7102c02984eb09d21ca2029c4bd0816014c2f580e5051a2af42ab85bf190e169c03b8199159e0b8c2638acc8aaf2a040b6819d012229b456885a70b7618043f444bd8816155c56a8c8d0142041c540440b8bd626840d681a314da2a042d385bf0816031c0cc80b505c62b4425e8acc881717ac4d081ad14da068c54081430aae2b5400b80810b7e139426d8acd15a2102c2b281911939155e2f585b90aae159c64387290f8601dc4d081a31502050c0c88903816a02cc56886b515790e761ce88b3857a2b1a3e1c5570ace1ca464385eb02422a040d1807713411ca65668ad3126a2b3c1f484008aaf16e42f58557026a32340908a81034606744d08a6d0b4e0664271849315a117ae4818729007a32344878ad50b7217ac29785350ef22b4c0e38757150117ae4878ad512061ca401e89350bee17d42f585690ace2b4c6438ad9159a10c445989c50c961bac56d87c3146d243e4818729191a041c54081c7190d240e0e68c869167159c2024729802e26844598729150202040468ad10b7611842528c9d0846041c56a48b39342005c4598ad1011a2a040e3807c8aa7154c56948b38bea155c49a84db09be2b3421984008eaf04142aa8ac70e622b62394c017038e072c03e45578aae00f464e8a09026a321c0e681c713422a04083808d0e272b542118ad08aaf2b5c2ab8ad50a8e28222abcad7083e2b342ab8a088ddf188430b87d50e521b243618ad90d3a1fec372c4db15ad199e0318c9a8b6f00f421542e3885e0b8a285c8cd07ee142645e889a89ef1b6439e42e3959a28242b68ad905c6159c56a8ad309ee24cc33386c90d8a2ec43f187ab15ba1b9437785b70e261ac435286ab0c2a1d5c46389031216243c45088b30a1614245e0c03108252ec656c8ad315b61bac322869b0c5231f2483c42f08d60fa420147e98b762824540819d14da169c0cc81a313421fa456684c710a701dc56747e994122a040d189a10ace15b43f48ad515b22b740838713106b0b341c8483184c2099c25484f908ce31fa3f4c19d034a29b456b87e309c61b1403b869e86bf327428d812c862b241c611422186be0884429419b906230ba01fcc31186a30bc18a803e819f308c0678c3882f71fa418a819b02f51d063a08c368d9b30d461888351841145e6178c310a2e30821f8c3f118410b0661a82c1185518de61a863718651a1e3f4819b062a1b32201cc2b080630ca0b0c161184d182e34383150442182a1e1c3c318410b0e61482c318411ece61c8c3518661ecc61840ad815a307a01ccc210072307a38bcc2f183e1c5c61642398fd208e23f6cc350fda30e20aecc2318720574613481d9872309c619881d18492ebe6168c37183e349c6144bad986e34ac6164bab985230cc6138d53186d14e661b8d2d186512be29c87e9095e33620a9c153186908ee6168c2b047630da5d2cc271872346461a4ba1984e30d46a48c2a826f)))) (q (q (q (ReplayFast.packedGroup 6 0x16c43de87bf0d3a0d441a680fe8b6728dc04345b18d9e1a622d7c5a50b4616bc2d886ed0fea1e543cb86eb16521a841a18b508b632d9c23686988b5f2d945c1846d0f2e167612e86a08b3712bc3a88b730af313f455945538b760d9420d84190e8615b411c84af0b4e19bc4d986e30582117c02b80f9003e01fa265c365025e106c20c863119de1d0c265855312a215b44a685411241154e0ef80230b9e17540fc876709d303ec07c82b5146d132e0f0861f0c5a078c3ea8809100609944a889390d8a135413c869b052224621b2c12f0836107420c83e109be136424d8499088a0d9426584e903c618c40f0826719de24e414087d489d310f422284cb09fa2dc4222843d09fa111c224842f0a8e151426884e905521f54134855314921a7c1298259049a09f40fb8aed0aaf1d9410f45538aa61d0c4018a270d1228c22a9c4fd0e4a2dca274c6d5087a18f422284fd07b633bc314861b099a19d427486ab189a233446288bd1212226c4758a570d121bda274c4fd16e9134636a863d07b61bf447588f11212238c4378899054200141fc44cb888a10f422384ca899b10f431e844509fa0f6c21786990d3a1e4c37b88eb11e22424471886f11320fe41278a2304b9132e3a884fd16e22dcc2a387ff0dc60bbc51243658db233bc3a1875906ca1f443c1878b0d861316322869886cb1d643618759098a05cc0f1895104ce0d92262c75909f2099c1b28aeb07120e545aa8b4b0ff22dfc3dc87030d220c6418b8abe86cb14ec57387ff07122d42097c41b08320f844a7812f06ca137c24d8447093211145bb87fb0fe21b0c3ff87f716f22df45a98b7b05de1e0c37187d102e60e2427c826715d110ee27e89c515650d96364812e86c7171c3e8412f8836106409787430e662de436c87d506ca13142e3836316a6201c21d44c596ee1f8c21dcb7b0dd62dba1b2c4cd088904be20c84ab0eb204bc2e387d51012202c5bb8b53098a0d8e26584d516c226dc23084a9015602a45748365153104be3b287590956106c20c8cef16fa18a430d86df0dc2133409784d10b7620544078b5308760d8c1b384610b462d2454c814b0b3113465be8b770ba213445bd864d079a0aa43cd8b2b0d36134e0f382b489a320445a9836306ce132c5a48a9916c217240a584610b521662266c419098b10f427e8b6e88772dec30d8629099a2d8221cc6f911d62e6c484886f053d04be20c84c5083204bc21c841b08762ddc36284cb09aa2d844db805708be274a21dc43b0b7612a42bf846508c217ec5b087d5101e33bc5bd861b099b1a2434c44c78ba22ddc2dd8199096715fc254412f883a106425984c50972061c09744c58d92130625587d50e6512ce259817d015612f636487630977056c0e944b9826a28aa259c17d0d921f543b183a888771d0c3998b790db21d443ea44398cde1ccc205c6c90fa90fae33c826505f608aa1cec3dd0a0600c4208434f8c961c2a196c2e90cde1b8a143c7490aed0a0e396813b81d604b209cca3703b9032e2c28534819324244628614808b011456886b115b9013e0a2830e808b011402780c915ba1fc456b84db09be1ca2064c139009e171c3c180cb01922b5c3fd8ad90f9e1cb209cc04f008a2b6c20587f70dc9032e2e3804f0f06032456b81390fa204ec02787830192032c14187290b521ef434a428394da2b5c0228286819704ec536804f0f06032456b85c7008a24c449a82830d861f3c37786330d1e032c143c4e1134206d40ee40c98b4a0322141c7830b8e013c3fd8ad90f9e1c9209dc783158e013c2d580c915ae04e43df8341069e2b2414b8ac28273013c3fd8ad90f06171c56987cf0a6e07e429d8ad481972b3c5698935159a0fa41ff40c995a6013c022893509b6137c5678acd07d2241c1ff87bd0c9501464678614809f28240288ad9019201142f98577008a28240288ad9019217cc56b84e113420a1c0dd804f073a230447480ca819301142ac855b15ae137c5664051808a01440648ad709b6203c20540c9897a2822028ca09008a17cc2558ad700a22b3409d84e1088a15ac56789a115aa16740dd804f0b5e141c2ed82830271014602285f315ae2824028832d09ba11844d081bb03b61724064839d8bbe15e42ee40c9850e19a445f88c1120a23a44558843087212b4064432d8cd212ac3b586d3008a17cc56b874912662b3c205859d0f26200c56e85b30bae22fc48288ab087610e41f483eb0cb21bdc4758909118a1a9430a428390aa2244461420189fe15ba0e2c031082d027e052809f004d06c636e81b08143005c03e40538c4631f2022c39d008a2b5c02980a10659014e0228ad71412014c1ce82830659011650484b3097226840228a09040212fc5684045959e01140e244b9899a1304567820115a112ce0508ad11412014c26082831341115e07580f8865b28240298456838b28240298ad109662b5c25b8457134106762e384a8808b2824029804501422b5419681c50339115e504804515aa072c0ce445588aa087422b40a181420e761ce815b08131d1407c40a181420e760298a0881430e7405086c90bed0e761ce8acd0aa628221cec419094e28e216fc01f0251028656b84cb159e13544d080a114110a0e06f8ad1050612fc56b428381be0a0c0e681cb0ace16e416f8a8085c71eac34d42df94122b4c07c877901d6) (ReplayFast.packedGroup 6 0x1384220c52b00fd0dfe17982fd06cb19e4133822a8507059403f42498e9207e436a82a90f2e18f469a82a2808b011412486c908890926022841b083209243a186290c361b4436c87510d92136418d4249850602c41b282b901d2011420d84190e920dfc1248cef074a186c36886d905e60aa43cb82a310f2222c47986fb0df213f431c89d3156509261bf828306ca01142e382490d92137c27081da86ff19bc14180b106ca0ae4022841b08320f8417782390dc61c941c4837f0d92126c22086c30645110617c826715ea042c541432383c6191427c8632850702c41b282b9008a106c20c828307161ccc177823885071724058836505720114124817d0506137c25985fa86371b0c266428386ca01142e482490d9213840f942498ba60ed409a8a450bfa137a11cc73319de19bc37186d8825f1e3418640458162106402284c105720436075835e808b106420d85dd05521b54058841d091610bc09782830e9219bc3b2836501d20ae43ea8cef0c52186c31884410bd601141d28763026a08e437e88eb11da2424485886f116e0a8c2b082f90216043434480c084731d8c40a863d0bae10f411c8276808b098407482a90daa122c0b380b7070e00b434486390c7a10f422186e5107623ec43988ef0546324c37d826b06360c8c022824904e2087a372c099013a0314063805b169e2752344c26105521b5421786fd11d623c448488e310de20dc44c82a3013a0be4001801100b609ac13883f9027a110c303c247043d17ae3ea80e90eca1d2415486d503ee0e8c2eb86fd11d6242443782a305f21f822ebc8110cde18e431e843d088617aa220c6310c3618a4074866f0e920aa436a841b083a10bc17982a310e221d443c890b11c6222c45b886511e61bf437d86070c7218f43c9843d0886175c0fb85eb0752110409a8cfe8bd720543b183c50d3604d42e8821f03ce28822ebc61b0c521a6c265c26105e608f4112822c888317240be84a908c21a621b2c419083a04ea141c4190162107414141c982960c32097c41908361774058841d085e13f421e844308820724097428385061cca0e4c57f0b0615ec2ee84fd02760ae43ea81c919dd051e15481df056a251a097c5dd09fa08ec2eb83e1024204bc0a38cef05071f54118c2b90275051e3b284fd04760aa436a83e10c3618c43928ab308d611840a38027050608c409885c902921662118c2b9046216640a4814d04721d8c1d242318b16172411c8763074a0ea41888230828f122c67180eb0b922eb415c81470ec608e62e88135035f05a4501414781da039c1d283a905e60c4411682a304e209ac438821f121607ac45780f503ae174406384d6825f1d0c39982390c621f5401382b901d504862ee84fd0bae04843a182390c3618c42f58026824316ec2ee84fd0bae202440a8cef0c3618c455985eb08c2009c2cc8149029a04c415c83a48163051c20c841b035e04840978809102a175c265841d07c2009c1b28067016202bc03483a904ca0c4c17d8ae286cb132c0a3841d07c2009c09785bb0b360d920a3c419083604842eb81af028e04bc4048cef0c360f8420385df8b76177a2f5c5bb1566177e23085a319c504be09081af095604bc2ef8a2d0a7628a22efc5410a8e2dc20a3c121035e12ac33787490832106c2ee85d709960d94097841d07c210bc27e845f00ae051c67786290c36134415485df101e1b1412e869a8bbf177c52a85eb0d8a20722efc6890bbe04e42e880c71371177e2e483e1093e02bc0138ce301d6059433481dc828f12ac2eb87d51012202c36285eb09f21a2434785df04d2298c034824d004e31ac0a3830c8d1f082410a827f016d1a260ed83910cd317446ac45eb8412085413282790bbf28342a38aea835f106420d812106ca04bc2ef81ae86971a5c15041af8e661f543a1861b0c5217742b887e3101a17dc2f586690dea1bac5978a2f16ae06bc1d786c514e60d2c34d466994622d6436281b90d321a6c03c89ba8bd728a45a881b90d8a26d434c80790d35177e2ef8a2f0a822dca2efc54b0a7e28a22eec6d90eb21d0a2edc4a9015d175e39c86df19dd166e23384a8869b0bcc1d2428388ce128403385988473119c3a187330dbe171c2cc84a900cd04861a68a7b02421b64368823906ca107420c85af0506166c15082a7055217622cdc6d90c7a1b7c3688879111623cc2b887490e4a1d9c5c0859b0bae1e5c3df8b7e8baf175c2ecc52b01fd175e15387eb0df10a0e20c841d02420d3453d823906ca0a0c09745af81ce03a409642838baa1b6436885710e921c9414182a70552102651b80fe850718f4204828301ce040c09644098fe228ca090c34d14f608e41b2812f0836107420c8cef0e8604842ea81f90c7a1d240ad80ff01f20a9c07386d505070a8443c888b11e61fdc37c41218ece07e45168283020e2a6c2cd81210a5603e400f86cf08120974230808482431e5c0908b7e8813171c295825d081212a4054459b8b3616a45bf8795090d166e0b1859b16c616b423687bb01f2007c042825b0569166e5b88b2d01fe1bd42d58b7e869b0d942e78239025e28b42a08b708473106c20c85bb069a1ccc677866f0ada08e436c86e30aa7169c4d9434d8b760d942a986290c361b7c36c86e10e4a166c53d85af0c020d34230870502aa0d422d8c8e311310d4667180f8869b)) (q (ReplayFast.packedGroup 6 0x106c02280fd035e041c10b820b0422086c337866d06960f8405882d10faa013452a876305520ad42e88135144102c627e82b701d60b3409480b10e7a013431886df029205c41e682a905ea0ad418684d11666151459a41498292009a058c5c9059a03ac39a80b109fa151a1a5c5bb0fe20d2c3f44547895209a413f8465128218ca1a5c6d509fa18f415b80e905a21f543b188190f26151c153834a8fe306642d285a701fe03e407582b505a229543ea8818820f06bc07e80450836107420c83e1085e117c1f38057020d1fa60758129038e03e2347c3cd0271041e15b8219041e1a3c16687d501d21fa43f881070a8e1fd42e881350d6629a23fac76303e51fc61c0839909fa151c0ed85d1026a29723f4c6d507b60a9c15a82a110ea238c44c8caf08d611b43e1c52b04ba021a2a3c5bb01fe169c0cc815a820f13f458a8a170a9604d4083854709a22a2458b82a7038e03fa347c21909fa0b4407581290d1e08e401381e304ca25023ddccd311250cb63c587d0835f10bc02282b701fa1d4427e84d105520a9c19685cf01fe303c51b85bb0bf903f622281af01f910e636a82a90f2e10e23d8c15b01fd1c462558b9b049107a613284f9049e298a0ceca3902b605f40ea40fd94f6112c2228045056e106c20e841907c210bc36a80fd033a127c25087b10f86007c01187bb0e221cd43f4878b0f1a18cc64d81e90c9e093a3f4c04507c2106420d8a7b089610bc15b80fd083a11140ce849f09421ec436a87c3003e1eec3888ce30fa21ca62f485708e2303b43a0873d0e521b7c0f6871119d60b423ddc0e90daa18f41ed82fb1aba099433c87bb054a1f1443a873d11c61b7c43288990e2208941fb823d08d602123e1c0e90f7a0bec3dd82a50f8a21d439e88e30c622194013805b07d51ef60f18069004d1eee07482fb04ca0a94438890b11060ddc364816b0f6b17dc06740b1815e02dc01381e30c620bec132873d1276052c05847b181d604a40c180af016e009c0f1863105f6099439e8757816224ea0cec6d5056e0f84245819d01d61f9c09482fb00ba098c0b387570e7a1f141bb8885110e23ec4718873107a0a94005809c8eaf03ac09485c90c621b7c01384670e2234020cec6d5056e0f8424586070fce03b40ce872903da0b44109827e8e53078c03187e118fe091c127824b0c9e0c3436f8632833b11940ce87408c0f05bc01680e905f601741318379854a0274157cca310e10a46157825703d506de0318c7f0486181a07ec419008a0b3407486d5085e0adc53d863d07b6112c2268445091603f401681b70a56056c15480c702d20a8443888751216238c41c88990d92025404c87d50006016c02e82610e820fdc0f18c7f08da2d3a0dbc2c5059606dc254846108ce01fc0428291043e1b1412d41b7859a16ec2e485c70e8206dc1bc86ed83ae1b243b1437981ca0a4c364804c836f16b40ea8169133e26442ea81b713360e041bc8a550fc20be44cc45ad818a031c0ea40fd8916011415b844514f60b3420c841b0dda03a416282cb085e112c226841d07c2127c250805f01fa03142d687110e4b01f4389c25504b6087a388c15702c6338c2cc86e109f516b6362844481fb017c07e846b08da1b242d646ef8a56097404245ad8dda1f5439e8631004e338c0b187b10bd216b2376c6df0d461cf207ec6d501fa0aa41508871121622bc26b86c90d8a17343ea873d102e18c436f87b119e503f636a852b0dda22b4484886f054a0a8417982a701fa1b1412e808506b6121c3d48ce28ddb135c36485cd0faa1a2652a804c899b0bec27c84cc8bd7061c09845df84ba0d62260c2b90981176e12e869e8baf2244447455380ba098c11544cd85e60bec17a824d193512ce2408406881723ec44b433f93a6093c04242839116239a118c711049502c63c68312808b02c420e8419046201120a4c5c9015e05240ca42398b92119c2ed414d8aa617ea022c14d0832106c022840b19dd011602287d50d920532022c419029a1ccc02281af8d9212aa085c3bb02fa075a022c4190e6619bc30d841b0bae053402283e1021608e4266821908be101c23089b301f605942ef8ce30b9206ba085c631008a10741f0810b0966009a085c10b008a295420c841b0bae05342ef864d0d8a29220d7c0eb02ca28dc67185d1026a06bc5d6410b808a295420c86e10c62106c2eb841d07c2122c2f5802701d6042c0b3833f07461a2424f80a905062eba344c2fd005a099c02e837f0753329404e433f8b92059c318841d07c2009c07580ed09160e4c05b802d032228dc13086310c520cfc1258c9a867f19e402e809d1072242c4308227047a0212085c045029a106420d85eb083a2954058842f074a0ea417e810b02ca28dc1a0864d024316ec0cc410b85e6042c19f80848217098431883e1004e03ac39987490dc2193408580ab00fd042e2dd85cd0cf2122c254802d00ba15fc115812110c2242c41c88b7013a042c2ae45eb808a12ce00f831b8a5603e20a6c0450162106c20e841909be13642238499092a111411885d70966007c34486e1063617ac52a864d0f6a16640a4814d074917ae2f587328637111436c86d10c3618a43ea875106351a2620c841b083a02c40228445046212cc00f844719de1d0c3ea85eb899a21aa2ebc6df0d4633ba266c2b105561b8a259c04509b2) (ReplayFast.packedGroup 6 0x752392c83901391bb603484f904da091463f45ad8efe1e42263c90911e912f61bb8d3f11c112e63b181d681631b14058440980d213321f3c5d1026a158a1bcc6d718fa1c343a482a70e3e34cc1504235856210220ffc1e3018213e40348c7e81630f842a3804503fe0af420d841d08320f84058849f094208d428283e7129e16b425c8a390c8a017c0ad8805004e01f4243869301da24c211ac0b100be0f6c02281ff14520af407486d70ca61074226844b06f228e40be80b904ee12f431e815b046a01f225eca3900be056c49c872486f302c4250849f008a07fc51482bd01d2107420c83e1085e0de20a7c05f030a056417f814e86f3122c1bc864500be1b243b587ab18fa18c436d80270e52338a1bcc05f07b61b5c329863d046a0de430a87d90ce6078c0608c7e86f3231c465890b11c622bc43a82a1054a0a9c15482f30a560d4c39a85d514a908d612e824f0552341463240b1808a07fc51482bd01d21b5c20d8419077602c428283e70b5a131c11a845f06f2015c25e42358832131c32280450cde2de4504874f0b761eac25484650d3502c602281ff07b628a4245844d046a02c41bc86d701d20af41dd89b7095216ec0ad86ec9083056c04243bb84ba093c5a78b9b054a34bc1b24379805a0af407486d70916059c2e484a9136e09741278b4f1736099c1bc40b189160f6c11a82bd0dae194c31e815b108203e400f80b108c212a42dd81d70ec60eec21cc74b087102c615e815b0c7a0f6c36b865300fe0214062824f01621ed44a248418916059c2e482390952118403f8085018a25141274235805a0af4074865302d2031c4cb867900ba099c04b883b108223ec445882910e6239c00a86c10d922e7c3e28234932f031c0f184f9049e018c64d8c7f07260e3413580e5132d28a615e80e90dae194c24587cd03d2207c0f184f9049e018c2668c9b054a21c448588f711061c8c38d837706de1b24282874902de05ac1d685f7094201343c687dc944f007c05c486994aa1932141c869050626a2512c7130101207e36b8653057626a417d881f11bd2836133822694131b243b187ab1041142e1ed86530cea11b431d850b0eb92756078859893771d8c02649b98e0215c24dbc64508ca118434e49b591be268647d88c8933f352c44247578f5613120ffc0eb008a107420c83e1027604a411c81ff071e061c1cc80eb08ae1f9c013852b04ce0be449d41ff81d604a411c85c907c21f340ff83e10ead21be075886e92b7078c635494584ce319404c8ca3118d1d5e05b818301d61f9c01c826505f61d5c4a241ff8f9a12a42c985950fba1f9c01382fb0626256a0d8c63103fe06c24ccc7631035264617d882502e1101e3258483080d2536145804c928f0ac43d78ba51283186c3874939855a03fa49ac15b02ae064204dc0c7013502560638169012901be03780f885b708f407e42d585aa081c16d49338f721c1a498c1b10c6524663dc869a87cf243c22f83e704320b5a487c20b04360b5a479c2a706a523a60ab81630b31230658c80610b3121be0bc8128900f19bc174877a8dd30984131806318fd1a2e51b835c8b5b1d342828b790a8b19bc3bd821908bd0c560ad85ac846b29545248a4681631d2c31e84390dde007c05841ed83c608d2058c63d0e9610e418d4045883610641f0848b008a02c446084df09b2138424d8449088e126422288f30dd2226c44786d90eb21cf439c82690d16201c0b781ed040e0b9c13f882111d21ebc17a891903920c5409a89f883db05bc16881ed10de23a448182f5123207245458545151d240e3d783cd104123a65908b1d0a7e2c5a345c2b71206018c13482cf11d21a2c29582f5121e2464432808092332be42a28af48d1714ac13482f5121e2e7457b868b10ca2b2a487c1450619240e134805d05f60fac430890b11060dbc1bb83ad02ce05b40ed48f38d861ba2477c247010123a6031807e8dd31b64191826700ba0adc477888f05f60fac47488610eb21eac485882111061ba2477c2cd05960b14016826700ba1c4c07e808717360d94430890b107202740b4815a91d3223c17d83eb10c2242c441836f06ee0eb41d883b302ce236e51b81d8911f1b643e287cb111d233e48488da91831b1446048c3826a056a460c0b1117f1b6432286c90eb222aa459c64503f21b24455c7ab18f9226e36c87590faa1cf244cc9d30581225e02e82fb06c9224617d8170911f1d6439e464f847a020207ec7b90d3d02c602280fd01621364270849b0932193a437c16f026a065c4fc4865851209fa327c43d0c9e0adc27e852b02b6055c42a82cd02d204d40c88a0090ab09a442982f5075e05b44388d6306d9214e36a82a919551a5e3a886f68c9f1b5415b843d0c7a0f6c2238449010e01fc11e805b0042018c1338679044e218c47d8873112e2abc0028ced054a097412b82fb0c9e0b2c162869690a300b40b7810e90870174131809c8d2f0a4434b483d81ba087a41bc839012d2096431881f9a960a92403c20504260b42259c9c50966008c67186df103d200e3518baa8feb1b144e947f180be02023f4c0f5004d1cd6042807d08d6031426b469784a2087a058c0b107c21b142a3c9c513a6101a1a5c177027d09661298259043d06be075847a82e319dc2a941498c721b5417a879b0d2e0a7a083c5a3033102c62178419083a))) (q (q (ReplayFast.packedGroup 6 0x231c43084a709b2137c32a83dd091623d44db83c70f56131434f867309f208f45a78d0f09f526de02283dd0caa10bc05887551142242c46388f50c8a229447188fd10c2129c27084d909be114422989b70b8215ac256863708ca1ee44eac69d169e26e611e824f173619e411449b78caa0fb43e389a10dae15c43a487710e360adc09d801718f628924d0c6d70a0e0af439148d38f26205a434c0010825208648588d28fd3237c3abc9a10c2913ee32a83dd0dae14043ae840f114a238c47e84fb0e921c643e287cd10d113ee40b88210f8a295415d8ca882ab31c443840b18eae05540588497093a138426c80450caa122c21782c10fd219d431d875d0db226dc3c987ad0f3e1ebc671875d07ba017c3f8807f129e201411e815107ca13ec27f8523081e03a40188135113e228445289091216238c43e88c71096185408a829905360cd24dbc757085e122c022865502aa02c426c84e1093a125c3f48675058218ec3ae87590db2137c40b88210faa0b044cb88c9174a0f3c402475d87ba14043ae8d03081d1fa63d586450d3218a43f48c7c8eaf1b0c3ab444180be11024dac24f03fd15961ee80310aca0e724cbc2190436116a4a7c8e900fd232610a821708b51d5e217848b008a05541e386d90162125c24e84e109b21d5c3f4c66f0582116c02a87e90f4a1edc3818ce301f51fa632286990e1a18ac316805f0fd201fa3abc0b109b2191431b87b70f721e943c9842f091601140aa83c70db21c2c24b849d09c2137c32a83dd19c61d5c64688c50a4613fc2cc840f00ce060c45180b911f609844428127056e0b343e583b105ea0dba462cce310f2209c2cc487987ca13ea3abc2a7073a227c4508909121621f443087570fe11ece15181e309f201a40608c8e878f19541ee86d70e9e1f1c28087191906103a0aac1550f661e7c3d680b1089e137c26c83ed0c7619d43b580450caa10bc1e38878915f0bd415c829c90f3125c24e84df0ae2143c68a47b38162113c26f84d902aa0114217876b102e0fb432a848b0f661b643ea8709054e1b643b583dd174a0bd42b884ff0a3a103c07482b911522f3414e47b38c7619d432a83c787ba1d74463890b11420f1c288c4ff0ae10fb632287b282ab02c424b849d09c2136426f8045091610bc288856b03f21f1c36188790f4a1edc4dc87030f9e338c1f680ff09f61664413814302aa141c55c8a67034627aa43cc6450dae195434c869f0c5219cc27c823d0e1a0f7415882f9007e185446388c9121623ec45088630826002411445118d8614423bfc23d0fe11a4616687328a23144436c80b1092e127427084d909be011432a83dd091610bc322877f09fe143c20786370e16227c4508909121621f443087a5054e1ee43c9864510f21a44474808690f31d5c34e4827991a060c07881288fb321e441384128a2302c424b849d09b2011432a83dd091610bc36b87c70d8619143bf84ff081e18dc45287a50f6e238c47e8723056e0af415d8c8d0a22061c4ea81268eff02c426f857081631b1405843a18cda196c31940b181620e8402288af0fb2118425185c70d921d643bf43a18c8a02c436c80450caa0f74245842f03f20e8427f85c10ace103c251870b18fa227c450846508c20a9c3c987ab0f722424485869d10fa21843abc23d1736093c1978679187a0eb41da8a3c874302c40fc8045118a011405881f90c020e843ab460188ca1d042e384a2874302c40fc86d9008a0e84646894f0c4213142b887b70b7618041a5494f8e7a1d0c2e382cd0946164c3e843a1816207e432286d9008a1954245842f01d200c4209889f11422424485887d10c221c431b870b0f261e943dc87b7054e24e42dd8601094616542328b9b0d3a0a74151823d049e0adc15c8613065e0894188817d075a09841d0493983f215c2498c2b70e3d231623084a30b7615c2058c6c5016122be2dd84a30afe119423085fb0ead02c6058804508aa274c3ecc04508aa0b02141c187024d02c60588c8d008a0a0c23084a30b82172409f477f8f56205a20ec24f0d39106612e80fc8507191436487b28163191436b80450caa0f74245850701d20af40e288a1114a242c471887111fa0a8438f8723054e1d243e387ab0e1d011620e80450162137c26c84e109360a0c21e863d07b6194c1f08419083619d44988c4c883710f422284fd0e9a0f84217841b0c8f03ac3f3441b8c7a1b4c1ed82670fb223143238909047a23ac34f87930ded106621e863d088a13f43a686d307b6194c21782bd0efe134448582a9118e23b463280630c060582141c0b1087a01142228499088e112424d84e109b2137c20d841d08320f8424588af07b6194c14186750c761d74498c8c911f6218c29dc0eb0fce0174133822b044e0be411e8746850724c43e6828309f20c8c26286db0f561c043ee874f1836304429d8c168507194c02e828307d524c607586530fce19e402e826712621b0446e890b10c208ac16dc22705f20b6a498c7c50f8e1eac262869f0c9a205c12a825b05de0b0c10f81310c5a0e1c0fb48af816210f4222849b09c2136426f804507b6194c36b80e9057a1dfc4858871118e0a9445788f58cea18ec3ae48af877621ce5cd80fc8eff0af407486d70a0a00b442388f7022a046438f813502ce1d3c0ed816f0ec51cd63e686530fb226d4627472982b6) (ReplayFast.packedGroup 6 0x13b62f984ec96cb24d407c4b638be615da5b0c5f309e52d662368bd70f362fa42d484890b261f025abc4ff0a0a32742134b558b12163c2974b53886a123456b440393a6100a5a8c4f900812d2e32c840e969305dc1c84b3583ce03ea56cc6d505522b62462c5990dc22312599c4f9165701a459045098a1220a2590c0c112b529b60748a6c963b14ac44f4823805e140c270c135104504b6022812d016213f431e842f09161b5448284e0962f1b54154879b0dfd241632a867510c1138605886d5008a04b422a84d909c213f431e842f0916195448288610fe219e41274aed8f261932575cb9b04652ba62818659057a245a571c6750d812b7602e824a95b709841338ad48447210c652822295b31e5c37c4a2b8caa19e447d412d891610bc02280b10c7a1b54096802f14562b5e32a867511f528ae058863d0daa2414096490b82b6021a482c045005e10bc2458655094e23ec27084d90cf222f247dc3dd107e104a108c21108b104b602f80b10daa04b431e804507ba10bc245865511f619d466d882911421424209840f0056000401884ff07ee03ac22b813f027611ac07d852b01520b1c269808091f7011432a805f01621b541ee842f091623ec295825d0dde01f423b84d9015602a405284a315aa1704228813f11422f0247dc0450caa02c436a83dd085e122c5cd82a90fb21474646813f027602dc15b8ad5053e19e447cc61510e91f6607480310fb20a8a476c67719b523863e688e091b3229c46c48e382ce05a439448e1857e1c8a45ec0631117093c04044518cf2336a096c045085e122c096845090c30f7466d882911421424209800107f104b60968045016218f4217848b05521e6c33a86d30cb20f7466d80c90c2a228447588750826103c37c800b0e2a0a82228c52b10e10b0e3c9833485070aec429412d81621b4c31e8045025a14ac12e828309c21364043428384ba14ac32c83dd0916129c02f86ef00fa11dc05580a9014a128c56a85c10cf204fc66d850711420712096c0b10da618f402283dd085e122c5cd886101d604b427084d908a6114414187551272228464b8acb137228aa141cc8d0fe2096c12a824f0e6a0b0c141412d891610bc0228b9b10c203ac05886d30cb2129c5148a31191a04b42e084a301f6228c23b84d301521fc2096cc8d01d604fc09682d3030d2226445888890b7222c42d48a7917a229a30ac8e30c29233647188e0802b23ec00a48cb91f623e244ac90b11d921fe485889490bb242c43f4203920a080a30ac8cb0c2920a646686148407217410140159052005256ac06309f2093c11b4ad3993a10aa259c65f085710ac022842c8837327420d4025804a12ca0d8c62f03611d7632c875c836f078c0db4249849212aa460c065118113ee32984fa937326e412e44c1856e13020cdc6c5033518de32286368c071b543014ac380622b0a4d0c659134122be07488ae911f1f3444741c587ba0712568c6791879297e2838a5e9353194c4d4471787c21c5a567c3db195d0fe61ed83f887eb0f6c1fa43f787b60fda1fdc3db07f50fce1ed83f2882f0f7420b441587ba1052566c02f193d10461ee8410881f0f742074acb80ba0d92564c3df0fcd298e1328a628d73078c35c440187be1002201c3df08050ffe1ef83fe88570f84215442d87c210b22dbc3e10b6d109e1f08426880b0f7c20241eb83be07aa0fbc1e103ed11a61f1846888530f84214442587c21092376c1e30dd9101e1ef8406958f01540944ac381d20af42838114957f08fc02e86771a1d2af6671886a8bb30ac42ec4a9b87620dba54cc59900c2253a545c05d0cee0be411f82291a5e0a72544c51d0ae12a06337877c94e714ac22b4a6d857a0a82333c1e30ccd297615380fa914b085445245638b9e158a52bc167027d28ce0fc86d9026d28c610c821b08b128be17282d094530824105845894130f7c01c49098f921c6a47ac7a50f6e1662469c183191a19641ee8827024e13fc15b8c85081d231e3188026914b085c22c487188ae1b5c32c80e9057a00c420988a1121621c433f48a381d60f7409f80fb024e13fc15382b7081e055414f454787be151a430c6d70cb203a415e80310fb20a92390c51d0e651a460b4811289f71d3c3e387208163011405884a709b213ec16045658faa1a4227dc0b1008a129c26c84e1085e1d54450890b10c228a433a88f50c76227c27d86d9114623ec44284df0916056c29585650d86231c45285c1095a0f8c232853b003601541d0845a918f10bc3aa88a112162184312865b141214ea452c89b111e09a417a8c42913f01fc043805b00c608f450645658a0603a43aa88a11216231c33a83dd0caa185445288e31096218444f890910fa00bc361875911a6016c031856505f234f2515c063010128a6217804501621d54450890b10c2129c27084d913a9282602a845a93ab191449c8419136f2e6c4dc836509f21a7249cc05b169e020247ac4fb085e01140588755114a238c42588a11216231c44f890910fa129c27084d909be00bc32a83dd03f223d433a863b0c2a24e427f85c10a3a12b423388d381d2020403f823d02a2056c29581690d86046415c829905361f54469833491eb07e436c87551142242c4308645026e15c42e084ad08ca275220ec4f9083913ee02280b1094e1364160842f008a02c43aa88a11216)) (q (ReplayFast.packedGroup 6 0x330447b871e96af0bf40f68041002e2c6e09d8399027d2c2e31e843309fa20b252bc63d184d23ce21a839c91db30545fb84ff14ad1ff607583df17bd16d615d865501d2141c2da88e08d77331408c45ad8f261a821dfc26104d20bf40f6431b80320c6a1dcc7a30b590a5e15282a105e623ca006c00d0d8a19e43fe83e10daa100c1ed863d052e0aa417c8c4b0ca61854028887502fe29b456580eb0557327401c862708510a5e201863d001a1ff436a8297122a197c27e842916ca00f214bc25d0a56100c1ed86790ca601440bf82971596225c36482f3149229541ac42978cf2194c30a88750a560f8401e805f0852109c03e86170c4e198c32e84ff01a203341488027043e039c07582ab057a2dfc15283b905e60d4a006c7fd0daa30b431c8677001a0aa417c823f1896194c14b8abf10c6352c3ab801305450a5e1f0803d01a6017c2148a610176189c13080ad044a039c61d400d985a1ff41f0852b0d7600340758c9d170210a45ab86170c4e00e414b89cd07fd0a5e3a686530cee18e436a83db09fa2eac476875711d623dc43186fd122e0a5c565400d8ffa30b429586bb0ca619dc31c86d501d20af41df8b57183e23f447f8d310c2a32f400683db022a273409a8c370a27037c44f43bf8ffa30b429586bb0a262c2c1ed89cd077d2c2e36a8c4904ce017432986770c721d5c0288863179a0dfc1138a6d047a0a9c3618a5506a5144e3fe8c2d0a560f8401e80d3186e017c3eb8429084e298405d847108fa094431086230c4e198c28980ad04f2338c1cf83930f221b0c3d146bb8cee1b5448a865f084a10a427f81fd002e00ac021803d01d2312402e826718a201fc03e823d04a2089c13d8863139a099c33b863907b613f436187d516361aec5854c5181be311409a8169107626240884c4d990e10a2624c0e905722642616c7fd0daa2f5c1ed863d185a0aa417c86791896194c3ab805110c62f3456582831891312e32f8425085207f401e80e900ba0d9461dcd2f054530b623f825d0dde005c21486170c421a722d6c3010b5920de09a81108ffb1b541ee8c2d0c721ff432c8bab11da21f445088371876054429582a90f360be411f83349877196424684570a0e071241bcc2d0cee0f7436a86390ffa1964028817f0c2a21d461d883705522afc624ca6d188d20de36a8c2d0c720f743fe865911da23dc61d883717622ba46238be3805e2f8a623c0d300be3234620c187017520de29586d5185a18e41ee87fd0cb223b447b8c410be6311c02e8837018a13ca623c0d309e5310632c86d50e96115c15e85070e3d1ff63fe86c518592e7e52a8c408ffb30e461686770c721b545cf82a905f2311c47587fd09fa2c5a623c3dd0daa2ea632a80c88ffb08fc3cd863910fa2344475832f17521be423587fd09d92e7e616863907ba1b5462384fd086619544828bab0926224c5cf8c36988f30ec61686c30faa29542f984ab00991a5e31c86968faf034c3eb4c45818a037c0b48092988312ac40d4c3b85f630b431c86d518760aa46174c3d867203da61dc52b185a19dc31c83dd0daa115c61188750caa185261cc9cd08011a5e3ca8696986f034c2204c33823213fc2b94c2d986630b417c82a90daa100c31e84310caa19e42468b770fb223ec4b280eb005e00e2619cc2d05521b545eb863d186530d633c80c898670be41ee86550cf21854028887502fe0a8c565800f08fe034c4dc87f0986318f415486d50dfe23ac4788d3b0b622bac1fc4c2f87ba195433c8c250c2a003c43a82a2906f00bc1ee845104ce124c41b4c2d880618f436a8c2d086230bc017848f145530be21883dd00be1bbc32a8679091a11ac0648a2b112600041fb4c2d8a5609741ee865508fe1bbc043845100b6017c0628839005e099c2498096985721d464084148c0f0ae4303493189fe24c20acc15902ca166252eca5d053d30563a587c90e3e24044448c1506dd24263a5890898530a9c14f4bf78e961f241d98bf70e35309e27e843307f130961ee86550cf22f641f54c2381d20ae417d82a498430f8401e87bc97db194c369874b0f2e1f1c37c8bed0e311aee35d8756983f2ec448b40d581aa305e0198058982b0ddc1d683b302ce28dc2fa81d696ff2dfc4704c1183f21c2a607c4ab0be615d25ffc4ab0bee15da5fdc46f08d10c3e2c4858b061d2fde480888906e12fd60bb812691b3124c33a841711b21a325f6c89511ed2fa63e3871897c70f7424984511142105a5f0c435091e29e25efcc8d0f792f76531804105e60dba5ecc17f00a12f5e4e2847907fd2f1e47b8718978b07d402184288d2304d43484bc3886619542818031082a228464b887f19720fe25d8c50116ad065e28e8564831f065c2c5818e975f018c1258040975719dc0644b8395b608f41278b4f0cf22e0a5d4c67719912e9613c824e90570fcc415841496cb124421b8be2940304d40b48b6514012e7e2358ace922b197c48a417b876a2e7c5d2817b09dd2e965da83e917512e7e1da8ab1160a2e8c1e98386973b124c21886e5134b26943aa49158a3210922e9c6450e161c343a487930f561f1c1da85d309f624544004b838eae218c1134b81993a146c2134b7f88a223da5bdc46d16f310dc5674b77891a10c44b34b73919622125b8c16916df017c05d4b679906105248ac8cb12292d66246843116b1) (ReplayFast.packedGroup 6 0x1aac01e86270176109c013818d0a6b03bc29844b9857a234a1e3c00d16be2ec436b89d9185212445f284b90b0a03bc36e85350a4200bc0fd83c71142325c2e986658c762d4a2e9c967189600343228b9b15b61eac5658b0518fa0c8c13887690cc914d60068b5f176230a42488be518960af429a86c516ba03e45e282d702b60ab42e944b9801a2d7c5d88c2909222f9462c8965078e14b42dc85c517ce17440ad84b892cb03ac248896712ca00346298c9d0a4e099c3628429004e2c1432286210cc60194030827b11ea0a2434d4c59801a2d7c5d88be50a6216e42e28be71562173c2e880ce9853194c0068b5f17621b5c6258b7701d20af4362864517360a944698cc10d5623dc3118be90f560de25bbc00d13b203ac1558b77091a259401c42ab81d60f841554beb8c4e00e25b9cc2907e12a6e32c802f09261f341348beb09fe15cc3a4876b0e362dcc54d4c2b882e320c38c4beb990a105a469c6d701d200c42838c2b054904be62582f50dae16d407587cd001a2764218848d172e234c0978bea96c71dac5b14bc1886212345e04c57875e0dca1a5cc8d069517fe2de85fe906f059c41b817c96c3196436b82f505762d82626c179024d2fa63a78be8989700342ec4bf7997e02725f6c51d0ae52c8603482fd16412d9636b82bd0a0e268438f87c70e922d8a5b0c7cd0e462a7647e88f71902330454e4b598cbe05ca574cc9d03fa109a2f5cc8d059a17aa54ec2a50016105254bc05f022a046409a816701ee28e400c80ba94e70ac407f48a3992e2b2a440c7d50fd9215632f86aa904b209456547e188fe30da355c03d08510e8e2b987490df107ee0178435091e1042051c8af1986011e0748046801b028c31c800d0daa19d418d83dd0caa032447583a303f6180c53982a90f362d6437c87490aee15cc2f984ff17da1472301c3dd0cea1b5431c865519b6228430a88750eae237c41d80c911d603a401885490c060aa43cd88af14da0a8415186f9056e0bcc3a486ab04c2030424984170d8213fc3e287328d571f8431086290e7e1b0c3ea460380c6092c295807d018a1f5c06f849302d228fc04c82610d71152632a848d086223ea0fdc1fb08010e8e18d83dd014619d436a86390caa336c45080c911d6224c00683a309fa10cc5bd8b170eaa0e9e125852b0fad0e8e006806306360f7405186750daa18e432a8cdb1142032447583a30ffa00bc2498755159a105c4e6853d0a922c5c301816087471b54051831b07ba19d431c8655019223ac36186ab19b622845bf888106360f7405186750daa18e432a8cdb11421854425800d0062140c5a98417092603a442a82fd01821f5452a83a3074e0adc0b3811890ab03a415c811902d628dc06b815e8d570c6c1ee80a30cea1b5431c865519b6228430a88fd001a2ec457487fd005e124c20b431b814619d431c800d0daa314c42a83db1146245427e831b05522c5c4758d3b019222bc35546ad8d0223a2355c6c30faa1ab43558c008637228c32f831b0851228e42a83db001a314c0748063014619d431c86d50ca60af430a887514da0a9415482f3049614ac02086211899215661c86c501451aee08a813514711ade2188c5e887305bc35d40a3801a13e436a8ad5049e018c201826100820bcc21c865501460aa435b802f0926228c54b8a9d16c221540b682b705762e7428e847f0276020463d80e104fd2d8636a800d049e018c2018ad504c213e402082f30872195405182a90d6e124c54b81ae953b100c21c865501461adc017849311461b54006824f00c62b5413084f900820bcc1548a970c7a0dec1c9838d072213fc28e8bed082e075c45088a919822134151800f012e03140638b60952f03a43ec82a3086221d423f882f0102031406f81690131228e2198b0b0826055457546b781460aa421c800d09f2093c031804105e62b5413084030daa030435b88a301d62f7c5bb847f01a61fc2451c655057222bc660888317ee123437fc4310fb11ade0068ad50182028c15484390caa100c12784f9086613f4618879303de03ac5ef861d16ee11fc35041ef96fe055445740a38872195400684f9049e018c02082f308062b5413086d50a561bbc17e807d08fe0a34246843116ee028c017827f173a07bc0b3816f1145028e0518a39014e1ef4558816b01d510e600684f9049e018c02082f3080618f41ed8ad504c21b5462980e918960aa41518875198223dc44186ff122a194c15e861508722d9435b87cd02de0dda35bc37b07260e341ca81d702d22a7435b8a9683af056c2fb81d696cb194c01e80c1084e13fc47046ff8552003462984f9049e018c020840315aa1bfc5b24c4b801a314c07484f9049e018c02082f315aa098420186d505fa312c15c8915054a194c3e68cc111ee220c470837709fe05bc01e842698a70f840758c9d0fcd1bfe15484fd05e618f436a80e9005a0a8c43b8d3b197a23ac37f86fd0f261e5c3a4874d0cbe109427f8c53008f05bc0234c5386f60e5440c4b65801a00f4610842901d619445b2865e98970f8427c824f00c601041798ad50daa14ac37782fd00fa11ac23f828d086e2b3c4498d3b185a30843f3804304fd30b60738c7501d5309e04e8c1f9a820dca60ac4ff181d2fde54d8b6101ae05ac1d7836c95371f2c54d4b7f8062140c20a4b658daa2ec43a68a6d057a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e0978c4b001a276408b80eb15d210cc0ba82f5031209a42498755160a259c5cb88a1192e225c03187e7045a31ec13f828d051601f45d183af02b50626625817505ea00344ec812f022e2ba421980eb00be323418b8b7713ce034c1d780bd0176059c0c18189031a0c7419482b7078e00e45ef830912a90f1e1d783e307ca255c4ae88e905161e341ea87ec865309841d7836d110e34c461f803912ba25241458327858e0f3a18ec6750c760984069805f0caa1f5c03f846b063a218c64b86850816220c1fb837300021ac4209431d847a132c56889570fcd063623f84ee82eb00344ec812f022e2ba421980eb18960b340c6802f09261d544b38b5d1142325c0ba831d0c762afc56b87e7053231ec01a8b3b05660ab419286c311010c96310865b036e09ac10f431d989600341b241758d8a04bc08b8ae9001a2764219818d0eaa228464b849312ce03ac6258b9b15b605d45658b0517c21f9c135815b006a031c07289ce831b00344ec812f022e2ba42198b77188d045e625800d13b2045c17a82b9031a10cc32a850300622dfc45088a91982213c023831c831b045c15c8c4b05ea003409786d907c2215432f802d04d205bc2148425002e13fc0518047078e212c4c486090c2634c446b88850aa60db41918327075e0c94362815b0d1a037c235807e822f03a40978c4b001a27640c6802d022e10cc24986550a061d5445088a9192e213c411815b14f205d431d8abf00c61b1406f807f00fa11ac11e88d90d861e4c3ac87d50bf226620bacc4b17362b6c5cb8acb160a093c1bd8adf06522e8a08bc18d01d2003409783e10cbe10a42128017003613fc292851f022e0adc44086c90d8610e208bc117025e197c212851f0a4a13fc214801b0032005c1f0818d01d2003421384390d861d643ea88810a2e056c2fc876301be206c03f81d90f5a1e7c23881750b31145e07481350d2205a44238cc1053a0a9c07b893513f627fc503838d0d7e27e221cc02d0db22b6c23f832302e6017433d867d18a2253a213c117031a00345af84910d8a2d745cb8adb071a2c1208bc12f0cbe00346258117056e109c440411798962e6c097865f084a149427f84290032005c0c6800d0d8a045c423869108f5045e5cd867513b218ec64b8821084e1d643ea843902b6037c2fc8763113e01f440d846b047a045a21cc759026a05a407c8a01126a27f42a88a04884f1b0c5cd431f902630320c6c0e9025e312c00689d910aa10cc32a850300622dfc45088a9192e21fc4278837031a0c7c3048613084e034c05f8261018232e411283f7047a11ac3f84427825e215428180310caa00344ec843316fe228466088a9109e0c742468ab1020a293218fc12f10aa140c0188655001a27642198b7f11423304454884f1896063418e80e9106e325c1ed82a3054e0c7c06980bf04c2030433c8451044a18ec11e847f0fe10c7e32a800d13b210cc5bf8cfb116a00c4281812f0db2123455881050cca1914386870b0f561d242b1431d81d20a7408a82a7026a056c54b418d81d220dc1ed8b9b05f218ec33a80c119b602fc14d86ba825f0c7c15d8c4b05ea04bc006818d0dae0c7454d8b80863f04bc006818d0dae312c4ec83db0ca60c740758b8108f600bc24980fb054e0c7c5cd83310d6e105c01f847f09fe2e0c2b987030d3d0cc656d88a11152325c660884d15960a8c031824f09f22b540078041013a025c1bd81a7834e068c520431f8dae18ec33a86c30a922d8a18ec653025e00340c686d701d20af418e82a510ee330465e88f7063e13fc2b9874906621daa18fc02d0ca61c8c08c87c702d21ed218ec2bd01d2194c0c686d7189600344ec83db173618ec33a8615019221d446882a106420c7434686c50d8611ac27642ab84c202f2097cc4b05560bd4006818d0dae1f3418f80eb1702323423d812f16c603ec1d78517054e0ab401f87e5185e0f4c4b187e6863f1f3415d86530dae03a42da82a5007a330421388f709fe1c8a155c18d001a27641558b81188e10c45bb42ab8ca600340c68c4b13b20c7c355803d055613fc213431f857a03a436b843917360a9425c8cc108620c7a21cc0310dae0f6c31d86750a92336c18fc8f716c90aae15e80e90dae0f6c30b86210c460de415582a510ea330447b87230f8e1eac31d86750c290aae17982f9165506366258bb1031a0c7c15543c781d200b421c431f85760bd436b86530f9a09a439188f7120233044448c2d053e310c69b42ab831a0aec62582f517621b5c32982ab1a710c5e3128bea855700344ec88f719820a9407482ab08662a720c6c3c717621b5c625800d13b2063418b831f086600bc24987551142325c1b2863b15ad0d963228b9b08fe2b2c20e431f81d6194c36b8c4b001a27641ed83e118a6327402e82f90cf210a421383650c42189c293852110c6009c3ab806500c218ec47a847f09890c5e32986d713b20f6c07482bd005a16142e9863b0cea20a466d8615197a23dc43a84e109f629b4152815b0ec60c7c18b8a748ba70af407486d717360eec1528875198234c447b8acb09f613e438e4585857a03a432986d707b6174c1528b9b0c7619d44148cdb0b09174e43b8cc10b0b32f447b81150ab61c7a0c6c653078e1b5c625800d13b20f6c623818d086612e45bf8b9b114218ec6ad418d878e311c069805f07c2) (ReplayFast.packedGroup 6 0x6be1ef85c1091600bc0fd84a5115233ec2c6846708c2213445a852f01d6049c01381670c3e078c2bc88430aba17440bc4105814e19bc08680b1008a117410c877b0e62015410785c1020a12942bf858d033214bc0d741058b8204140758127037205da082c5c10a5e15f4077819909d1029e0868749085e0b5c2e680a7091602c4022812d0b76041412c8031073a33ec45a855d094611842bc86d50c6a2b5c4e24259869603ac0dcc4ed01f1041616b810d014e011409685bb094a15fc230819913f611ea059c1cd01f1029e337810d0372015c22f845d05ae0a14364810d0cde015c22e8491007a10ac33186210c2e0b5c407881510121ac45e78a67183212d436286b517f21a6c58f85a3014e02cc55c81cd020a29f45be832b05d20962142ca590d92203c4048c070d661b14586828d050a005c0218c9d007a04d413d815b067d0a164e2842b0c42274c34c41b985ae043433784bf08be115410c8037096615143be880f102a20242eb89dd14b230145db8c0705c206e414283b70b3e2ff20bec17d031912fe25f84cf09aa0b5c0868491129215ac54088090baf130c35889ea8ad71b243b644d5899e12fc1ef810d0cde124401e894908561dec31389b3021a201c16b842f0276135400f80bb139e071a26ac05f004d133e4ee84cf0d8a274c5f944bf897e123426a84cf17e513562468a59097e0434337845d00aa086416b842f0b4602cc26a86c917fa203c40a88090eb230145db8c070b3e0b8414283b78f021b143e6879d0bae0eda26acbfd07ba1b8c40788090caa3014603840f0de61b9c352883e897f12344ee42d7821a19bc25f845d00ae0b5c26a856a8baf175c48644bf897e011408682d714b2153c5fe44bf897e0b5a2b5c98d0a9e278a16bc10d0cde0b5c22e845500ae27a42b5848f018e300c2a380b10d9e1a3c0ad879b03ba2044609456b821a0b5c22a8a65130215ac09a85d581d628222b5c15b0cde043416b845d08aa151c367805713d20864107820903ba07543b183cd02ee03fc15a82b905a2130c0588b6a85b30ae442942d7821a19bc0228c03098627a402b845f03cf1b142a3410d8ad615b40868ae914f6011460189830e92079c4a486530d621b24353876b0c7a1b4c66d8bc683cf1244601410d95d2079c582856b0baa0b5c08684bf1015043608682d9057a2d2216cc4bf16d104362488b69057a043216bc5d514f6079c582856d0ad61d2417486f50ed618f436982b707b6194c38f88fd11ee114416c880b092200f4215866305ae314a405ca59037a2eda16cc82f0ca618f436983db05b2124430a867518a6033c56d802d0dc90b6601e85b5147a10ac33182d88deb12fc3ff8bb68bab15ac2ea41e7960a15ac3378ae9089a079c2eac4ab0966175400c847a83cf1b24177876b101620440f38491180e13543e689dd078a03943b141e7807a10ac30b86210cc612fc5fe8c07180a1b143e686f50d360f1459f81e7043d2c165748044820b0adc0b3810507212ba6582848d0ada15ac5748c02960b04b40588655085e123420788a107ba339c2a34ae98cde15ac24686c50a8e116402b84d513b92b7e66a82c0956310bc21989d883fb07f42594a9d859a049a54dc655082d2a5e0a8833494db1b545364a799a7623ac37e48d3808a234a53ac05701ca085c22e4a6d90a628141524a4d89fe141428184b2940f00b40234a0585e60bec5d743bd8cee098c02e83bd1085268664088fd134127ee4fd854686ab292452a835494032b6c02e809693ff0af464849fd81a602ea4fdc9fb0d8a19d407582c10daa18e4200842f087a0f7432a883f16fd27ee362844f080127e62518044939f194c3a682bd07ce174c48b499f858a1f543b2873e9333140432a8755081e259e245848d188d25961ee8ba88907120c23a85989293197c49ac03d085524c632a875500921b0247cc24d046d23661ef83e10412082c22d46098816352c1fc86091845234e32f81fd193a10b2140c281040a09f21e9c6290c420b3428e83d291a31b543ab4667849e199a2d9c25d0b6522ce27c82fd1047093402047e58ca61b5c47c87988fbf018c125807c8d73098413386b88f5b016c3d647b5812e005441d47ad80ba0bf45a8443988da192c21c479f8b8a14c23ccc6d714d91da632a8bc08e3b00ac01e8719886210a2381c4f90d351afe12e81888d7719f40358bfa8d571f942c487de8b3b188430b846b0b3919960b3816b191a02ea2e9c4c7116916d664681770319161636b82bb0549158e4cf82a48aa304a449881268a930bec204c1e30811145e39c87d30b310ffe32583fe89df093427c86a089db169c0cc44cb8dc221e221cc46b07fd046e02f8a09023602ea214c655091a104a213c6230c420ee2212c47f0d3d0f5615e837885370a6c08a43d383f21d0a1e3c51d072107fe12681fe86531b5c15e8296863b1d2c3698718831b017c51c80ba82eb18ec0ba8798831311fc043417b805a31120bac63b11a2235442f840b1a7a0fda097c3d304260f5208bc12f001a045c0fc831d022e00340ba818d02ea045c006812f03f22fb40c48169122a124c36c8c4b13b2191456d847f182213b4156817a82eb1b140ba431d97fe15dc36485f48313062400681170d8a06363618b62831304bc006811703f21b643228c7d0f561b24069818c82eb003409786d91166)) (q (ReplayFast.packedGroup 6 0x75419e833901fd07561e7828f05161a6c531879b162106e60ba86c50f4101e62b685e30be617dc03c880d0fc61f742c9878d0f1627e40ea848d14f6077c1d782f50371077e5d7863d07b61b4c32986790eae1854431887507d60aec0078a6c83ab1f343298175075e2ebc62788dd192e0fac007881e80f31f342b68567085e17cc2fb81d5075e077c0228a7b007a10ac30b86210cc608d403c8bcf17a62f2438a86f116b62ce417282d280f318f41ed87cd0da6194c409807904b212d4353850907e501e660e879b09861a6434d807913e5096637886eb168a0bac26183cf052627d211acc0b18022efc375831e83bf0ebc3e6848d03ce04b40d88bbe83ab1f3432981d5191a077c246823505761ff409f8265189e0bec0b384bc846b04b45188a29180e302c38a82d316d9077e6468ad30cc603ac09d82d305ca21aa0eac7cd057e0b543628b75170a29243758b86839719640188507057e2d9c39141c184c20dd20dccb93171a1bac5c841b1946222941e74175976a2eec3758bbc80a7185c029411b8a362b4a086cacb0b421b02082c2a70f31032e0658532814f015c4c74023804a19bc086802302e901ee02f82c108ea274c20385d101d6149c6298a09036206640ef8ba1047e24dc03c825f051202f2011c10d00461744012866f014e0a14082805700f6101c22181b9033206bc246897714b604d408d41b98b8a16e45b781af891e096203dc057021a008c2e8866f014e0a14082845500f6149c2e285b9026a2dc4501407b814e043422a805700461744012866f05d20a14082842f00f603ac62980f90a56055c27681af00be124412c41af81d6009c17c891d12b2031c1848c4080f717443a4813507ce22ec42d81af02a214ac0ab84ed131e296c06384b700be02ec05e8a5302ce04041c9807b038228ec18c8a0a835f1de407c8531003e1d6403f84af02bb263c2618a5a80470094337810d05d2029c142815b00461f9c03180ef01d606bc02b874500fe093c0ae81b90a621b3c3ac41b98af6161c244415d80ae110c0ae852f0b8a07520d7c66f021a00940bac45f15bd008e0ad80250cde04340538285020a1de407c80e701d6008c22f82c113a608d407f82a70d9e1d6429882bd0b8a2a2c0c64023821a00940ad80f901d6008c00f80a70ef206bc174842f00ae07543a2807f0b8a11ac298852f0eb21cbc221823505f205d43498172835f056c012866f021a029c2dc877902ba117c07c801f01d614c43ac8057095e01fa0aec7790b720b0407c84af01d614c43ac414d892202ce02e8679196a08aa025c3cd11b50096337810d014e00943ba877b100e0534176804b016604e429885b9057a0aa45968b290a9e287209cc0ef01f502ce08680250cde1dec17683f080970bb41f8804b0b7206642988a370ef1012e15e8669146e05743bc879e804b19bc08680a70e9206bc05980250eca072c2e881b9009607840ef8291079a04e402b883c8523077c01182b501f506e62e88291037218d436a80e906560aa417c89c505461e6c69a41b9879a04e451b805708be06e407c42918ba20ba414287e7069a06e2085c06d08d1012e08681cb0ba2009405981af014e1cbc393866f05d20a1408287490c660d34155815d0b8a012c34186811632338c564404b816604340e585d1004a1d2433780a7020a1cbc29b81af05d21c9c31982850e620aac0ae8167079a04e402b8a3701d21b543b28291109621d44788c23021600b4088854f1a361b5437e863900950a460ae8167079a04e441780c514720374148802d00ba087c049826103ed0aae07486d50ce60a141548369073a0be41518875198234c444180cf02b607741d687630572154c1b6805f05550da615486d506d20e7636284f886d30be415188751a622b2c51c434d88be015c347832b8c7a13f436a80e905521bf447588f11a7616c41518b7b17350ba61f0845507bd0b8631a89c505af13f437e41cb8166029c29b81050396296c3588a688397009405981af014e14dc0868749085e04d40e584fd03cd072e36a855d116a22dc69d88950396012c15488af0df61d8c57641cb8daa18e458b86f7079a2bb2012c0a70e5e1c9c337810d0dc60864176845d08be0f8429280fb004606e4559863308c61b3c01241b987fa27ea0a6c163136502ce053810d0cde16e4059814d0dc502ce08680a70b7206e40e581cd033202ca0e6c5a701f1072e0e5866f021a06e402b845f13f5072e053810d0cde06bc2dc81fb0372015c22e851f08be205429b872f0e621c9c2d183fd0332072c0e680f9004603b431986d51472120c248878f0d02181c1d24285883e015422e41fb87ca14bc1f041b9814e16e42e6810d0e9210bc0dc801f03f6056c03f846b0fea13f45e58ace83f703bc00f81990b0215fc2d1894e8373029c2dc810d037220540fd84ba84131b5407482a3115e0d320fdc0a70b7207ec08641af814e1cc4337810d020a234c29480eb08ba115410a820900aa015c1ef8127035e07ee07c84ed038d06be0b381af005e07ec24788a9109a09640bc88430fcd09662e880c713bd06be0c3805f0f7a09e405e4105814e04343378749085e02c4022812d08ba0f7c107821900aa1dec3988537020a06bc12c80eb024e02bc05b8177030e009c2e88951130e0da44a142598b82122c1ce852f19f603bc45a83e709d1) (ReplayFast.packedGroup 6 0x8f40ef43c982ce05a41e443698cf218f41ed81030da6194c30a88750d8a040c295831b04ba0ca6074832885ab0fdc235846d077d0a1603c863d001a17cc2fb848b091a12441b48117020618842178b210a16065c52488930b3a0fda005c0790c7a00342f985f705aa00140058285091612342488369022e18842178b2107f2065c44943c9993a146c09f428594aa18f4295839d032e224c14283fb016611ac1dfc05f0ddd0b5600680790c7a178c2f985f705aa00040018351091a10c41dbc39d0daa28aa1a8c52b00f200342f185f30bee17a41db849106d2017c21386c506a211dc37743b78a5629541ce83b70ca602cc081439d85fa0e745d743b78a56295431e83db0cf202cc08186d30c2a1d5c43a886306360ca436289b8863703ac18b811a8167031c13380b30d8a0bcc52485de85ab18f41ed831b05aa03ac36a83b70236327428d86210ca204a45ab8167030e031c2488944876f123432a8431105a2184482802f0cf207fa16ac31b0c7a0b5424686550862270218dc31b1126065c125431b850a097216ac63d07b60edc449828507f20fec21784c908d612c418d86ef0042018c02f883105a90ede66986c5032e07fc27c80c709221eb401683bf012d065e1db80c70922065a1d2c2fd03bd0b5601682d4832f334c1338099074a05a42558196876f33ec1d284ab032e1da408143a58c7a0f6c369865318690a1631d846d07f508d621487690eaa103c015818709fe04fa03cc76b0be601e411a8285023508d603c876b0be608d4004802d02061b1432287ab18fa1c3c31482a70f3221d469889b90d350c663d58052846b08d418c43698be6122c2488117007a159c215431980f21dac2f985f70b9a19143d580530e1e31f415386d90db61b7415e80e90f3221d443b88b1197a0c641d2842f0162159c1b4842d092200f21d2c5e30bee17a408b8c3302d2127c68a436989ae11ac1f64319818e00f421584ff0232068c08a40798ed617cc03c86d90d8a0aae32288aa80f317cc03c84310bc61b143b589470caa123432287ab0e1e31f415386290c5e18c436886db0dba21c45cd80f511d21f6423b80650072129c234407983ce17ca006c00d0ed617cc03c848b091a124408b803d0ace10ac142c0530d8a1eaa047c88306e101e6006876b046a19143d5870f18fa0a9c15886d10db20aec17a829f10ea23344d4806b89f2093c34d400d80d60034155808f0bc617cc2f4807882b3093c350407986560a1443b88530d8a045c0ac84a308c201e2142c6d5114e0a14005801301ce03a464686c5080618f438c83e102061cd43f3415994920562142c32b022e0a141f0803d0206127c40f831914da1a0467187e6850b229c1958117094611945368875050a0d36362840286570adc15c82bb063f323428e813a8633229c36a811710ea2f3466088cd11061b1420183db0c7a0a14081865313520aec3e6805103c601a435484cd06dd0a163b4843109460f8c142400d8556023c03585e30be617dc0b68269013620bc443831904d2026c41c8c97112e078c00684a908ce1b14266431986da0dcc15b82b905761f14255872085ab01743da42ab80d60962047c06b011e09662458116811f17dc1d7808f149208d636285f283bf14ac1ac41d587ba196466e41c3847a092c1de825c83731b5407482a0811f17dc1d7806b0bc617cc2f4808f03721b140acc1030da6045c24f805f080609740ac83db0c7a237c39a8d4b09f2010450282bb053e0c141538abc837301ac04785f70be6178c02f8117075e128c23086c50ddd06c632984ff11c2146a0acc103135201a427c824d00820c0c286869b0c2e16da081c5191291023e2f986c50bc617cc08b808f0be617dc1d785e3022e12a403cc4670ddd01ae2f985f70b9a10bc03580c7092209a404d8cd3115a135c362846b00f20ebc52485da80f310bc03585f3092217dc134809b10761a143aa80450ada01e440687e302e901e62fb85f300d6031c24882690136334c42c85cd02da070c217883b0d0a1d5402289891a9615b42b382350f9a234c3a0802d0982011c0818a6c80d715b42b385e30be617dc2f48079129212340dc815905aa1d040ef81d500d607d412c812d036211a40ba87c108ed09662c6859509062aca0fac6170c361cf20eac5670be6178c2b680791292056416a8733056e17a40dc81df0caa10bc24681d50062104c4508cc110a5077e399874112921954246842f04b2075401884130d8a22845248cc1148e077c1e4873d03ea0b4212cc2b7129210bc15586c51492291c1e4825914520b4212cc47304b10b56246880d0fc605d409684a30c0211843628259938a1a620acc5e90bee17cc2f1842f0ace01e40dc815900d60ebc1d689490caa123412c82ab02d600c420986c511521a14524867d1112237c52387c5189e078c12684cd14c60dda155c94907c61b54075828510ea0a4417d8a5c852303ac5ef428581d632346988c81085200241f587e684b3159c15b82b9191a04ea0acc3af1292195424681d50062104c4508cc103be0ae44a48655091a00c420988a119820ebc1d686c519c621e40ac86d501d2308c126829683bf1b4437084c101d2056433f41d5904e23120dcc56700f225242f9848d0ada178c2fb85930e721b7c4fc87410e661cf430b81d503720ebc3d18a4683ab123440982e70f22))) (q (q (ReplayFast.packedGroup 6 0xc0c5d740f3815e08d40338c8d000a07e421383a50bc202ec0c186c3095d03c603380af03f20e942f385e101e614742f583d301e2007c24b846881e70e9405780f300ce07e436c8427020619542fa80050062017c0e283b50fe201fc11e815102ae1b0c32289b50c6e304433c87930f4a0a9c1568311066e2e6c343887d171a2e2467d885f07d2089435a8412838b0e9461b40f3889e0ffa057c0af01e603a415b8427074a17d4002805f0daa30dc1da879705521fc403f82a1047a054469d887d066d070652589cb035a29da0c2caa1154e2a8c49481c082130b9c1ce40f380ce1784002810901e6045c2b3856d09ca1ccc3e886df0f161e0c3a186170d861a62079c109015e0ae407941758f1a1f42079c4db091630dc00281090f9617d41d98067020619542f0812f097a2d6c07987d08213019c2fa80050b9a0424203818502ea244c0e284db09be30dc1da8797100209263a48572838b019c0c284270bce178400281170ada139439986a30d861aec1b441098212061605780670206195427f8567022e122c0e288a1080e05d636a81030caa0f7431e8cdb08a219d44da410982ea06143e280670e6615b408b80b709b6125c2458103015e00c42f385e10daa03a4203863d04920b7c17f830107d21acc58a810915cd0c063598ae502122c2217fcad714562cca16fc2df0d66284c1f48a1085bf1acc50b424985e6092418083510b3105d63e280670e6615b408b84e309b6125c05785e70bc205d41d582f301d2066c200824906020bfc1db419b8032289a0bac7c500ce1ccc2b6811709b61d2420086d50182045c27184db092e019c081865507ba179c2f080050c7a30d44758ad90336200c1b440af80ce001428e80af0f96061c41a40af80ce147464681030bea0014057848b022e13ac227863d0276122c646865507ba0adc16683b305be1b5418e80bd04c20dd444286a70ead02be6468067020617842fa8005015e045c2b684eb089e18f418f82cd058e0ecc36a8175073a02f418ec05b184a01a20bacbbf02ea04c63c187d0815f019c28e8c8d0bce17840028497063a1d2407880eb08c61ccc09887d10f161e343c180af016e256c13282fb0fe62bea231c0670a3a209c033849701d617842f3851d076e019c15b85f5000a17842f3851d092e0c743a480f10766136c081865501e612f461b40f390ea34ec66088cd10fa220c3618c4f0cf6078c0348bdd099a08f4231824c81e317ac16680f101e61ccc3518598863b136c033851d0bea003428e81030caa00142e683b30d860c7462784bb1002244469d8483097b0cac429448389f2323424180b7027d12ee3c98797049a1a7a18ec8cf122220043c981ff8f2e176a0e0c19b120d019e0e081170936138c26d8497091600143e386530bce17842588c8d03fe08d4361831d0c8a127c47e80670306233405c82610d8219e420e431d800a1f1c0e08117093612c40ff82350dae136c24b86530bce1784361831d0e4613fc413849f8c8a166447a867b0d310c7611a8c8d056e0aec0c383910ad2049c078849e83ff00143e381c1022e126c2588c8d0dae194c3a581ff063a12de38d84ff056e04ea0ffc00503821b0c0ff863d17ad07fe32980050f8e070408b88fd0d8623dc44a874b093612c464686d707ba17d430a845115b219cc0f18069049a07fc2668a63057623b20e0c0050f8e194c2b3856d088a113c26f83dd0dae12c40e0874b0c7a003419586ab1212302c47e86a70c2912c64d0848883831b5c22283dd09be139422784eb0ada159c00287c70ca617842fa8c8d104e08d425786750c76185402f8c47110e02f415d83b305be0702257c6bb093f23d431b44898a0e00c432c83ed08ca0712241c06911f10b7e646816705be1992232c42f04b1118e1548c6c88af18bc463444387ba196436b8828885b03ac07d82ed08ae14ac1ee801718f6020459a84d303f200fc3b786590dae1c4c10f8bab0485109e27584e3022d101e227840109b6045a1fec44f187101de074807687e3141c22243ef829602221f6c6590a0e10521dbc4cb0b310e9626d84e5022d0e7614583d686d32a641a8cce309950cc60fc84f6844708f41278b4f04ba098c17b822285ab317c35b8285885e100a11ac0f30d99053631c863b13b102ce27f840f08221964018851c80f31dac2b9400d991a0032002c5f3000a079a006c187027d002e15b8130800b01e400685f30bee0f6c31e8005001602cc36a82f9055208d408185190966099c01580c7029908d633c86530fca1d5c18d8863159502ce36a8c530c7a0f6c154819710ea02cc08189b50cea1f92059c0c7079202ca0cbc0e90f320a8428c84c08167124441786c515b60262005c00500f218f400685f30bee123421881df114221fc00583f708da02cc4da84a7005e1b545cd82a9066102ce2f980790c7a003424681df114219541ed86d508a1002e03c85f3001a12340ef88a1198200143628aea800b01e431e800d0be6002c05980050002000c1f78351091a0eda059c0790c7a0f6c00685f30bee0a140598cfb19a6065c0ef8235018e0f2435c8098846b0bf40818b330da6194c33a80c883bf195421882348167295431e889303be10c416a852b005e02cc1ce41df83be1b1452a8a49049a0e920efca550cf20da4063826700ba1b1452483c9013220e464b837f044e) (ReplayFast.packedGroup 6 0x1eac32284a90d421704310842a863b26144b7874d16bd0c2e03e84e7010900ce01987bc861303a42818031022a212c4238c8119820a9430786d515622dfa180c3090b2e0c2a17fc43d022d0b7e51b83cd05b71ebc1ab422d80620fb2105c4fd138a11e42bc420782de088c37486e483ff005c52641fb885e10cc21a8bd6838b02c44b685c103f5001e235847f086e001c1fa41ad94f6100a0d3c03d16dd068e28c84b28323194c3e6826915c5050e02e86791419042618889548203198432d821e81e7195408140e7822e02be2dd84a880cf1a7434f87bf0c89001603386c90009019e00285f50bce019c05783a5084e03cc073842f0ada111426f875511522134084861902860ed435c8101030b0bf45d741438926270c5208bbb0d86068c3f9864504422ef40d681c08213124c08483b51386290436181a304421072084c6b902021b0c20e4101805e124c02e8221034e025a073c10901ce109c1d287c281cf001436185f500ce00141da80af084e03cc1d285e70bc2151c0a181c503fe039c0c28169078d039e08081910a3a1ccc0fc863d0e9214743888ad901ce16bc475835f078610b20ffcadb059a05a45cd8185071e0e6457741f187522b2a0e2c1430bea00141da842701e60e943e38bb3174e258c4838bc88287019c2a383db074a179c2f080050286194c3e7858f0b26165c3c1849f0d3e18f43698b828287050c03385f5000a0ed421380f3074a07140b48184838b050c05781458a3a20d20a1c0670bea2b6c00283b5015e109c079839f072e2e6c57740f3800a019c05783a501e60e1c1c5810902860df42f38adb15aa071431481450db21f1c17c8afc838b019c0848adb000a17d405783a501e60e1c1c5814306fa179c2f081c50f8e2e6c57e41c587060e2c08081910a3a1ccc67787670c2e1884343869c8287176c1a48347010d03ce00286c301e60a2c057837b00ce050c13d81c189f2199a0a2c61b0d321a743c287bf068d050e0a280f3051602bc1c08389074a17d4002820b040e07c41ec81430382186c34c83470d39070600280f3051617d410383d903e2082c0a280af07020e241d281c10e7e1f1c3a589f31576067c12e8a7f06921a7a0a1c0670bc217d400286290cfa070439f87c70e9627cc55d808d02d2050c60541c1800a15a43bb8cee828b03cc14583a500ce17d400281090c8a051413d820707b21ee407e84c5068618a438641458c8a0e9420e41098d860012079c0050d86019c084826701e602bc1d285f5000a05140e08385038a1f1c0fc82cd02d21fbc54741c595fa2e6c20c41c180ce01741338679015e0e942fa83ab0f8a071416d806700ba099c2fa886702fe32cc473822d02d207040ff8493046b00bc04b422d80ce01741338221088a07fc08b802d09160272110c05d04ce124c017809c83ff146c1c841c184ce19e40b4808d03810716133867915962a0c4d1817f02d2023447381c18d82194432a811a828b0e9403385f5000a0bcc565885f10fa051419d80fc828b19140a284c50d3e18a434382eb0ee21c1a0a2c2f30f261e940e08087028a0c420e0c3ad047a1a1c19982eb196d04260848004828712b408d40f380ce00140a180f2835b0bf418387be8287099c084c6c315a904062cb85910b2a2a62079c0050d86019c2fa80050bce02bc0798169074a040434f8109034609743cb8a18821302bc00289af0fe61fac4d689b10ad20e141c84101815e0e942f385f5000a040403385f5000a179c05780f302d204240a187bf0692021a0a1c7830f1226c41d587c70599042603385f50bce1784002808d0346021c1a487bf0b260f242568a1481e71b0c23f8ad501e6040404383490f7e1e2417c8a82820309743df86870f061e2417383aa81e707fc54840af80ce179c2f085f5000a09a40b680f302021f443c6858f0b26165c3c58783032a042409780af140a2a0a084c19502da0ecc1348aab150a1e5c14081c4820300143e585f50766019c078818f020202bc08484eb09c62e042498bbe821300142fa8067020202bc2f080f1032a050c3e583b30381040603385e10bea0014078819502861f2c1348a71020226c40d68a1a820317d4033800501e2063c3e5826909d6138c5c08493162503ce03385f502da00141d982690bc203cc08481010d561f4436c851d0b26165c3c1819500a6046c3a18493095a0b1c543839d1549040603385e10bea0014078819502861f2c1d9810100ce17842fa800501e206540a1812f14e5042600287cb0bea0ecc03382690bc207e43b886ab01e206540a1810107ae0e741498a1b14e206b44d84101884e0702079c0670bea1784002818f01e21aac3e886d90f0607e463e86c30c8903c60b687cb076609a45568a93015f0e74145820704fd019e00283a5015e019c21385e70bc203c42b3850f022e042424b8a9881e3040407980f1074a02bc03381f90db2179c2f0800502121f4439981f506621c2c3308a2e8213164c2cb86c3093d04062fa80f101e605ac00287cb0766019c05781f90db2109c2f0858f0b2221e43e8810103361ccc0848aac81e703c403380af03f21784002851d0442017c0794221865a1d02079c0f3092e02bc11a80670a3a323400280f10f9617d41d983a5084e179c2f086c30c8a131434e849f0f4a1ee40c187d1025e0e4405c82f5172a08b41448220838b)) (q (ReplayFast.packedGroup 6 0x2c1a0e3c21704261df42b7418b81ea022406280910f961bb4134824509f2078c10b821303da0bb418e846109b212b41f0818b0d36071c3dc83b100da0c7c380877d0c6610842b7406d811202443e586ed04d201b414587fb164501b604887fb00d90c7e5e9828b1649071e10b82130eee1d2c0e3418b842e084c32286950eee1d2c0c5431d89ea1a7409689c485db031427c84a9038211dc2c9857f00ce064a0f6c08901ea031404887cb0dda09a412284f903c607b40ec831d07c2197c176431d894e12b423784f5060704b422742ed8dda09a43e580910112078c27c824503da0764109820503fa068c28c801700820bb430d82d119dd0bb627c81e30d3a1a6c31984610b521e243df86e1060507b6322869d08c212b41f08b5883b3085c10987510dc6071e60d8b250ffe0a2c5e94089848a13e437686ab038e171c3e885930b2e1e343c184a9095a010434d81fd002e19140b780890966068c29b875103d9071e0e387d10f1a07020e3c1c705161aac07a80c5012213e437681e3042e084c2e581d90922124c04684f307c2197c22281730ea21b8c0f6c20b156d07662e185cb18121cb40ec8aa50ffe2ad20ecc6ed02de0e420e3c4f9042e08541098205036d03d604887cb0dda09a412284f901ca1aac07a8a4303da1e343e885c70b8612cc2498b0f1912269a07ac2690f960394355828d051603d43c187d10b96171c2e181c707660ec40ec83410082005c2598493133a0d844df41c79336270c0b7849303f903960e3828d051603944e541c7964626c414987ff160502463e586ed04d200140e3809105d2191412284f90d3a1b241d242e9842e084c371875113e60a3459241c7800a09142de87d10b021e0c2fd80e7874a1a7a048c0c5000a09143768217042a2b540e0828b0122064c23b89d308fe117c07341938d3e0d0404340918d9202442df81c108fe021c0a58195038d02463e583b10d9213e40788aad0bde02345df84db0d3e019c3c481c081171f2c3768269048a13e4036828b052607b44d58a8d164602343c68363161d01b61d886ed09f2091403682e9155101b60b7806d051a1f2c4e38bd1011a1aac5dc81fd0b8e1f442c984ac80db05bc0b68b0103da08dc048836b011601b45dc8bd1138e171c3c680e3094a064c0fe42e987621f2c5e885cb0fa21e3417a8b8e852b0ec456a82e9025e2c0414a826301a10ba636480dd08fe242a11ac48f046909d64218839192e224212fc5fb000908e628f894883fb32740fe4129993a0f845698627004e08e4094421d8a3215ba107c1030c4218a449a811b09fe0f52106c4ab0ae9073613486b883431d640d041b38a561f7a0d7c12d0ff9068636c8c7c833f1cec4a44107820e00120aec0050ae1051e17d8b9281ff25043844093983e024a07ac0f5138e1fdc4e440f58ffe1fe44f740e58ffe27c2053c199000901ee6468b6e80eb327401280eb003e0ba422f82170cda19ac337842b0b7206642d185a500ea008e00f80c701ca008a03acc9d03fa017c01c845718fa1d342bc897e80e7009407581cc8047007c03980230cde1174022849113b615044c54073804a007c03a845508ba123c3368ab30b4606642dd85b900e501d601280eb003e0ba464e804500ea01ec27685fd0332251c2d185a50582117c31b846d132609d430587e680f716e4248807280eb32740fe874d09222782039c9e113ba152c4c5401f80aa015c2e88073026a007c03a80a7018e01ea03aca4d026a13b403a85b902b9007e02a8073149a04d402b80f901fe007c07780f5028e16ec2df85b901760576063898c828f03e400f81990b4601fa07ac055149a04d402b8219041e08542e880a713ee29940d9819f00fa291450183430b8a0ad41ec83cf0a6214bc3ea83830cbe1fb203dc055026a015c17485d100ea249402f852b004e03d451082a90162057203ac4ed0b7616fc5b7407381d6009407c84ed0b7e16e45634025804a015c2e8807301ca29d4146806f18a612441338b0e80e7009402b82e901d617445ef803900e6117410d866f130a01d405880a90156051c3a8892f128614ac49381a112c2099452a4075891a25da039c2e901d600e418b8c8d004a015c2e8806f041a07f4215845f09fe01ec011874d1309009601280c705d203ac01c85d112fa009406382e901d600e42e88073130a008c2a0892480e71554492402581d6174448f891d00e600940138055193a323422e8455035e19b433789ed156611d44f284a50a7e17044f440738ba2045c4e8843500dd0096012845500e5009607585d100e608744f6866f08ba029c03a802513c908762e889e50aaa263a012c5550a8200944f64075858201d407c420d80de087410b80eb07c21744106807301ca00e44bb84b519f225d2106c0c70072130c4bb407380de03ac1f085d113be2474248803880df03ac1f085d1008a01bc10b821d063e25bc01c80c701ca2742037c073008a03ac64e81fd07c217443f3820d086e25bc0138039018e01bc4e8420d81d617444ec8403063a1dec10682ed01ee14ac11f825f05522b1218fc4370c860114202431d8426085c3bd4073808a03ac64e81fd07c2174418e80270ba232740fe8045063a03ac1f0831f17e210dc01c80c713da01cc200431f81d632740fe83e10ba21d3c3a68b5f0072119c02280c713a201c40398bdb0872) (ReplayFast.packedGroup 6 0x47a10ac217042a03c4362845d0805084e3128627023d081610b82150426081413681b6871710bc219843706f90e26245849b08661af21c2c3db0c7a295c557837d8936045a1b9c0d3045d0dbe02f89fc86d711ac1fa83fb086218ec23f41598c8a1eac27c815886d3105c232841486a3194c36087c706a10d8e217843708050d8632a8acc86772b6c017875509261c6404b847f018a0cea1afc42f18be2b0219dc42f08660cea1a8c5f9069313d405884f0868f1964017841483d7091c0f54099818a02640b680de867b13fc19e411b8ca2196408d422b8cf209941154345879a1a2a1a1ca4904ba10921a0c61511f90cf62808ad28677001427a433781b60f0a199c2650cf22f64115432d8c3a18ac2498269052624fc33a886508fe1a72131c26305ee310c6b28aca864717e418ac0df0e51066662383cf075e13f44af811e80e70094039819883771d546398142825312a42e08128834b146c094412f800a031c18a40a9822e001408f831b025e10c449180a902ee28e439440a9834a06ec49580a912350c7e24d8854863b1834309871a862713fc08a42ef938a0bba187c43d13b10c1633a896486070cf41a2804085df11e455942ed8db200140fc8c1115120a9c45742eb888a15d2174c15505490a560b780e2852709a42498930851f0ab4608428d810607f2144c75f18f90a16002851d0add0a0633d8305104501ee0c1807a84fb27344fd425392922eb428f859883db092c0edc52b0616045a0cac08d04ea06ca0a5c23f077904c600281f9151103c64e682c0809f1b0c027409182e2089411e87d6809f1b2423f809101a61dfc027406d82ce21241b7404f826203c4072809100be1b24069806d009e1f240f48ad102fe325c47388831352122c1b78373057e19944f3413181221b24069847f049e1fc2078c1ed01230394048409388fe037c2d94091809e0aec048806d009e1f24098836f110e34c4364847f159622f2048c06d009e1f24098836f110e34c4364847f018a037c0b686ab01222b2c07881c1083a063c0a581950c2e149c569406d8d920ecc06f806c809f1b240ed8131009e031406f83b302da039404687cb0122024c1f0865f03fa017407186d90645039617982fb038102463e5849301c90236017802d03f9013e0ed81310d9211fc027825302ce05b40b785b305020bdc13e809107a20bac17782e7072214741808a0f13462b8457c855b011a0aa457880b115e5024613e86c908fe076c098825302da16cc14082f700da024213ec1db0502013c13e42818d9211fc45e413184c204c2129c6c903b609a43e5806d08fe24e412981fd0502221c698889711790a0615c837484a709a401784930caa309c04e82f3109a0704122c8e7189d08064d2809c83b71b24069805f08fe076c44586c90936195424587cb00be034c23f8c4f11ba325c0f6864f15a107b636487e080db1b2423f806c83b7017c36480d308fe076c0b3888b03d2017c36480d308fe07b412e808083db1f2c36480d307620bdc1b988871a621dfc56841db80be1b24069847f009e27f405f803b174a1fc20ecc0050e51073e0fc86d90e1506a6362803108521da4142419381d632345fa418b8c8a1b64499418988aa151a0bac51d02b905960028200828f00142b7413184c62b52097c3df025a10c44b840f585a21d9c2ba40e7885e10c420140e5983e0262071c2b901d21b542b1837681b317fc002408988fa0594043404f8d861b24027406d87660ec42d9404f8112013c129806d01c6039a036c089074a013c1298089000a01b413287cb042e084c07e82e90dc61d44062831f076616ca027c0890f9601b41d882f701b20a341458289074a1a7c04380e3172a1e2402740e38b7a04c206cc06d0112062c1478293025e073c0c4408980da09943e5808905160a3c14980d901ca2c8c3fb8b2701c60bdc0ed8afc81c70a2c1e58349036a29c206cc08905260a3c145806d04ca03641e5814705f62bdc4d187f7036a2bec1a48a6e81b30224149828f051601b413282f7052a03d43fb847f010e2bec27884f50b561e0c3df80b081131f2c036808901b20ec417b8bd101ea2e3a06cc08908fe094c03682650f961a7c0c987a90fa2172c2e384f101b20a34071816d15190226036808903521e340ba858b062506a604481ed04a601b413287cb01ca03140a3419381ca031412980fd09e213d40ec8302828f11fc0c9408980da1f2c04487ff05f62e52044c1ed04a601b40a385cb01120ecc07188da811301b40f68253028e172c13282fb15de2a7c14689bd035202220a3c7d10f060d640a383b3146d051e3fb814683db1f2c03683b105ee062c1468289050207b45ca87f7172611fc4eb8783093a1f420f6c3b10f960c3c0ba87f717aa076e23f8789009e021a0c5c2f7076209943e58b0315de03d6187817481230c04577408b888a2452044c28b051a076a036c09101ea031403686c9045d01b604480910f961bb4134818b0b9203c40f6808b063e01b41e587fb17a107b604486ed0316172407880f5018a02441d681da838f191448c408b81121bb40c585c901e203d4062809101160f2c0ed408b831616242bd80890f961bb4134808b0f7e1e5c593828b17a9022e0c585c90122022c2bd858909f2091403380890dda17043e582690162071c0fc85cf093211e42198ba70516)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6401c888301d6323401a804f0d8a017c06983170bba223c03640398c7603ac32a86c5009e21fc64b8c3f023e0c5c1f2873d0fa61ce401c846b04aa21a41fb40a7804a011c02a834b01d6323401a806b009e1b143ac88a91112017c06983170bba223c4a382f5075e01b615b806d06e1015601a804f0d8a03a415c850300620a24454884f023205ac2fc80ce804b13fc023804f00d61d640128005065614744a380e9072e0bd402a8369114222a4660884f053a0464153816b0f610156074804f0c1e0a9443b8cbd023205ac0674025808e2ac402a802501c203ac17d80a706020ac443540a792ae255408f4025808e013c03580b1022a0a24646852901d6006c09180f900be16d44fe8163014e009208ac05505f613fc023804f00d61d6436c80351142049415c8114824b217405887590db23234075801b02460494325834f028231f407c82a7047e1e4c54b412588aa0dba08ac8a9109e228466080e900620c2408c829d026a059c153834f08aa0c8a02ac4ff009e00d402a80e9057200c436282891152213c08a811d823204d40b3832281c300c455884ff009e01ac3ac811709161704208852f114233044a388af054e04e202ac047009e01ac00d8123191a078c558804f0eb200d408f805512e6248c2aa896880ab02c4362836e808f01ac01a804f011a0e7445088a9192e213c448805509fe011c28e852900360474092812301c2045c55887e707c624ac252816d06450386035808d073a22a4427805509fe011c01a88a1192e224405886c5009e147400d8123024a047424987e7064605b44964055806a0e744508c9711221a1446f8cc100d6013c3ac86750d8a195424982690d821f14447873303ea189432d866101c2050417680f108b6265c02a82d10c8d0386035804f0caa0e7434288df092600d433a82690d82223c330865b0eb21f143a081f50e661b144508c97112222a44278cc102820bb40f580e10a06281a070c9d90eb20cdc16381b7043e038414585e500990e76035808d009e1d6432a84930eaa105c21784ff156215ca1c8c89307f1083e15d86d70e4623f447f88f719020e42035c2bb0dae00d4027806b0d8a1f34329820f19020bac39188ff11ee0e4665e8cc1140e1224611808285d713fc2828507000a1dac175420f8ca61f3403580e905761b5c027887511fa161438d82f50e92251a035c2bb0dae00d433a86c50f9a194c03583dd041e23f430a83338c7603c2107c7230e3613fc280874902b901ae03582fb18a501ae01a86c5061e18ec64e86530f9a19d415d86d700d613fc56986230cc6083c1c88585001e004c1998c52872321d45e689010e361d241a7822b87b618ec30a420f855a0b4c09d406b85761b5c01a86750d8a1f34329872311fa23dc6988c811982161400780130456185431d87fd1582276201ac04f0f5601ac43a839101ca00d436b82bb041d0e5e015803103450bde17982f703810e4603588fd009e1d243ac87cd0ca60e3e36b889c841f0a7c15380fe8343041407f406b83423204698804f0f56191403582fb159619e413283eb044a151c0078009047a109438e87190346194c107869a865b1dac178c0050aed01ae02787ab0c8a01aa0d0c04f0f56191417881a105ff0ae407486530dae141447088ff11ee32f46608a071846102415242f185e2013c32280350f9a194c36b82bb05fe0cb415d86d71a6223dc66082a5001e0d961f58c52865b013c17d82f510390bfe391871b067a1d2418c42f19902191401a850105e22ac45a542f18caa3204698804f06d2002420683eb16c22072144c6550a0600c41b440358db2013c01a4205885e122c05886390eb9054e24d82fe826f17e448140358eb20aaa00dc1fd15be054c00d801d894e0e3a00dc6d90eb22b7c0a9839103fa10cc3aa88a9109a228464b8493011a0814294801b095a04b41f18065003a31ec01a86750512185c3958137157e050209bc65b0c2e0cdc0fe8759092604dc0f5821f09ea013451f83c083d70acc0f54137866e109c477813685131b643ac873f072e220209bc7590db2185c32d821f055a0bc44098288806b0d9409b401b83fa10cc36c87590eaa22a442688a1192e124c04681170036007431288d90e7e22043e2832c803b03ac3f3805d04ce19e404b80c50a75006e0fe84330db21d6400d801d006a116c33583a10e7e220433983978f8a0a4a1c8c1fd08661d544508c9710fe124c3ac85230a521b64235821504da0e3c23f863b07e603ac08b84e5128e2afc0f183910fce00d422d80f90d5a0e821c8c9790a9a25ea1c7c455022d09b623886c508ed085623084ac82a707f456f84330db21d6432a85230a5213fc646821501d60c5c39f88810f8a1ce412a840f0d0a237c62787e70c3a0f8c0a985170306049a12acc8d091612341b7847108fa060c2cc421583fa10cc64681fd0db21d6432a80eb062e1cfc44087c50e72085401c848d081e085e0248c4e807303ac02f80d3129e0f8c24b84690c5a00e210ac05f02b21f9c36283e301a6253a102c1fd0caa14a427f8205011a124c20b88a101c2085436280f0842b1eac12a89d30d3d038664b88c9022e129c25680e108c201944ea807f010214ac55f824284271d6436c82aa840b07f436c87590caa084c39f88810f8a08541c588c9022e122c207868511be313c0f182050c56) (ReplayFast.packedGroup 6 0x11e11e803503d2093c17b8ad1008e05fc32a8244813f201402f811701a602ac362803503d21bbc17b8047094610c42ca830d15e1011e0fe816b01c500960b6807b022e1ce43e987d504da009406980ab014a1b1425181a303d2121c1f08363127a338c04f402584da03341ed807b022e122c3e987d50f8a060c02381fd004a1954251863d0daa11fc33a87e90d81011e023816704da05b402f807b022e1f4c3ea816b02b601f40ca81990d8a128c12e8103033e0bdc15c830106c62d1a0ccc3a50e5106560b6805f0faa011c0b5815b00fa06541274183808e059c0b6805f0faa09840f4826501720654646404782da033403d81170e721f4c3ea87c5008e09840f482650d8a078c23e819900be047c64683e50172060c38241998faa1f143e9873900f603340b6804703d209940cac7d5019a1b140b6828d031f180c012404780be045c0c7807d047a065432f81fd008e00d412e82f501c50656136846b07b6045c2458655094611fc33a863b0d82237c46e840b0d0a2084346819500020dac3ab86e70049065608b8369071230520c0c3e5030200ae0158009044e1ef20c7c26d0916056c29588e9075e0f9411c8655094611fc33a86c111ba239c64b8889187e0dd415c811e8303045c1b4838909fe08320b6c0cd00f6045c24587390fa61f543e2808d02da09b410a84a907c207f423f847d09ba136c0b78ce3032a052c03187e705ea045c211804303fa12a4134818100fa21940c7872907de2bc457b8af50a86303a0c7c16f031e2a3453581b51329060626588e882db045c0c0816d0dde166c1a1416d806a0234134811709160bdc0b684a7052905b60b685f901be13d20b6c2f704d205b41318c430446018c4438081105e02620c0c11709161b140c081fd092a06640b188e919c61b8428f8878833305bc362808d04d2066404c80df107220bc64b88871122018c04281c305ea0b920ccc08d00fe06540a58062830319d4362808d0caa0a4c110843311be1a1460a8368819b01ec66a840080f71ce43e987d50f8a10bc03d8cd50582023c06682f50552060432a81ef0332175440287fd03c20ebc132830112a624ec14582788333335414986790cea271420e418185ea335416081fd087a0b643628cc103d2220c17280e302de2012066ccd5085e03340c0806300be19e414941818a560584377807f047a092c36281bb01a5033666a823b087a1b1437789c51181023e0f383fc80f71f5401c812d085e1f543e2807b0a56060404780cd069e0d0c0458675052503362958181011e18f409683db085e017c0818655031a1b14524825d00fa033422c866d0d361c0c315862d042e047a0c6c52b0686034c33a81b311a209944318090830314ac31e812d085e060436a808f031a30dc1a1831508d60c144498ace830314ac134842f011e06341a1867505260a52047c2fb01ca092c03186c5061501ee21787390faa1f1417a808f00f609a404682950caa1d5424988a1161633040c0407b85ea0634154812d085e034c18a8655132e23240f785b500f60ebc0cc83cf061a254a18ac0d303fa0a340d3826502ce038a0c6c12d0d8a11541a781e903fa00f4071816702d60632047c2f5025a10bc18a834f011e040c25e835782aa06a21a7c6c503d21b5431e808d066e0a5614a81fc866f1244362842f14522294515827f15a90c5600286d50c7a022c32a831504d20234249875515ae22a4117884d01310c5600286d506e612f4176c675045621d2172c16b18ad085e32a81e90cf20a4c172800506e606a4246821685cb18f427e8bc28403124c10042d1800a0b6443a8c810a220da206ac45301a9023e64682f50a3a0cac25e813f069633040b383af011d0b1e36a80e905420a9408c82a705e605ac51b8356850f054c61086c519c629244e2847309dd0a160028511023109562558174844309a410ec4930d8107ce00284ab102d07c631e83db0caa088433c88d1107507ae46a868c828300142558688827300143c987950faa2e7a092c00502ce05a418a412380ba0014113811510ce031465988e30139045602e848481c314640a3406b800a015421780e901c2056c08a821d0daa18f4002842f0862037c0ee876300d60c14475411585521b5431e8005085e2e6c38882a31a7623ac03587d51375038602a82a901d21b5421781170916023407080f715aa07045cd8711072a0e34151873310ea13fc28c8c81153503de15486d50c7a180c28c80f711d634ec361819681ef1e6c15486d5074503860b4808d05f2029e02e826703e101ae002828715b1015602a842f050901560fe842f086610d461c4047807a1b1438b4039808e00d4362802500d607f402a84ff05ea0ae40278759007205bc5038269131222141bb836d0f8a0eb41d785f9009900e6012806b03fa00e402a84ff00da0bd415c8035009e0a3424d823f04ca2b44069836f10c6325c0b389891106044c1b68135075a17e40f9406d883e108c08b405585ea00e4035802503fa0ae4074865f009e252425985dd111e09a40b7801900860ddc168888505ca262442888c301ed00e6035802503fa197c01a804f000a14640d185dd00861b1422280f4804b01ac01c8005004a013c3ac8570808f013c0358759128d00e6035804f0eb2251c01a86c501e20094023805506960ebc17a80a7156201ac02780350eb2)) (q (ReplayFast.packedGroup 6 0x49a051c34b032613fc15b840f02aa066202bc2a900b61524027806703fa123464686ed00d21d2400a811701461e840ac810f10260f3c0bb80bb00ae058c5988b41143e0c342ac851d104d056608b819f02b228c43fe419f82ee07241d78b8a82b3045c1548c8d00d202ec02b815902c70ad410887fc82b32d0c59b83671529028e02d8117009e019c0fe8749002a028c40d800508aa1ff2051c05b022e013c03381fd0dda1d2400a80a2821f043c0fe40a381460f3c087c21904360b9c22e851d0055028e646806902ee02ec0e8881680b71d2402d8ad503fa0054051804f0136001428e802b059e253413f409b80ce129c56a8261091e0d84454884d0136045c0ad84550329028e0fe8067094e2b54166811704d600ac28e802388aa0654011815a80b7019c248808d0e9213e4051800300b62d3c020823715b60204179810f02b210bc21b851901ea0e3401541598c7a13e402082f301d21b540338159054621d42d8882f07f20fdc37284fd08d60f24420415989f218f403381e305521bc417e83f90f76081a087c63d0daa195421887d90de220b2051c6d500ce1244046874909f207040318adb05e6020408788b301460aa432a86fe821f03a40b782b9013a0abc11140a38cbe018c12781c115aa005403384f911660e341c9837b005608240c0851910ea186c27e84370b6230c400385ac810327144e9841c80cf13e405181850102028c27c847f0382093c0318307010a058c033408188fe107431f86490c2e093c212879305de056431e834305521b540518ad503820dec1358271021e018c040842701b6013410f87490ee61d9437c84fd01b2194c4758293098e07ec4ff8c5282eb093417e835482cb05941b440d78506034a051c04f06860a2c177863d07b61b5415480d7010605d4105819f03fa07a415c80e9014621dc69d8cbd11d621442a586fc833f0aa436a874d14f2067a0bac44501ea0aec0cf87cd0ca621d45e6861512020c740d8824881eb013c0fe84ab0346146402180f50055035e027829501ae12ac145865502ea0b4601882d081af0a54002828b05de19640cf8875179a320448082d9085e04b406b8001082611fc24989d685b31b540aec2bb02ba1d24178415d8cb2059438f40d7833e2f344808d3b11d621d42d8865905760aa436a863d07f20fdc23582d9047a035c37587cd071d035e0cf8d3b11d621f443a8c81000a0bd415486d50df20cbc19a8749075a0ebc0a8815d03ba13fc1a380d685b318f434f87930df21d240ae84ff1a710a56177828b041607ec149c24f18621e4c212428b8c8a0a2a148c7c709610a3e222851b028d022e24a808a851711fc20e40918cee0242141c02d18a109e63628b9c800f001c4e940f5800a03d2104c2a90411098e31d8904845b08b44cc42458cb230aa120cc4501a508ee3308324840300bc100407588aa01d2071c0e3007106c60d88518844f0b84322422394da00e2051c02d014508863298be8843b00b4270417b82f6034a04ac02d012905260a480388037006c28e421781d6313210ac6d9051d083615882de8107020c1f08290840712f401c41ff8cb212e20fac639162d00fe01f82b083e7357401c41e985b200e20f3c01503e50486090800483cb005419841e189f223e20e1c2f5140906d65a787ac833f0a0c01c419990a600e20cac063067d063e00a8cee830700543f64181802a1cfa086c0150a71042e00a873c81b3141419e40a5802a07d2045c6830215012624b86ba8057005439940258e82005601286c9004a0054361847e802b009402787c5005602940468adb021e19e402e810d0116012400a8acb10ce32cc3648c45026603640b6c4f5025a13c206cc025009e00ac052808d021e017408680151596219c56d86c9196631140b6801700fe056c0b180d882db0094027802b014a0234087805d021a005456588670f8a2b6c33c808b00921b246598c4510c626243ed86a30966293428f80e909c2056c2f7807f00ca2a62099c43d080500560158b9b0029012609980490511022e0528025009e00ac087805d0cf22b6c00a808b17362b2a045c005011a00943e2886702fe32cc47381330116025c06286c9088a13d2045c48b0922022a099c65504390436012804f0056043c33c80a515b600543e281fd17361954249810c821f2b541ca81c0814b009402780a501a6017c3ed86a3021e045c24b84f5100a253c2be80d8821f009401580a50a8e034c02f812d00fe20140b180d913ad02963648024802b00ac1df802b04ba0094027808d15b61eb400a848b0926124404581fd012604d40748169005220ec62287468053262408881ff02c10056012804f005609743d68adb011a03343e286c90d8e1b2c34f80fd01261e4c05286c10c0a183c30886550cae07f40748169013a20ec41c898910ae005464b802906fe07040a181e5048221b410181330ea6043c16e86f8819b19cc33c8184814b0094027825d0f5a2b6c04687c511ca23746598c97013a0dfc0b481c103fa015433c8930813f10f4200407b80be126c0698a61073e069a023c51d0bd500ae36180258f8a1f543e9873900f6045c24580cd02da017c0128805013e11043f8807f047a058c02386c50cea0c7c24b894f19c60f940158265031e2f7a015c3e5063e195408b848b0d82237c46e8685192e060401583890009) (ReplayFast.packedGroup 6 0x237c4658757044218f412e80d90c42071a000c0bb0166004c02d8039001213f42198099003a00042498262813319541ee805b184a30d40018390801303ac05d865507ba02cc009805b07be026417d8c250cf21144007800900ba185445088f7023e0c5c43a8369015218c415284ff056e063a04cc0bb0caa0f74059801300b600e400e87fd0cea0c143628269005e124c468882911d62b5c41d88a701320da429e80aa817702cc009805b007207f415d874d0ca61f3438d88fd11ee34c405d801106c902ee30a84510cea0072059c0390c7a18e42a340a980720aec2808916802700e400980a90c7a151a054c013016e02a405940b787ba0f6c0d640a98cf202a2059c0b702360aec05482fb00b6185443a8b72802702dc08d82bb01d602a417d805b007218e433b801306360f7430a8875040621ec14f40138cee00e431c82fb00b626440b8801311a2218a057c3dd05f600e402786550d8a0632054c04f01520952056c2a90291000601c8001003a016c18286c511d6034c055c1f5036502a6054811b003a02b405580af0576007402d83a705da0662057c6c5003902b6362828e8157007401c80ab114219d40ea40ab80b6018c08d80a9057602ac0cc80ad11fa05742178754815b00bc64083690d6e13fc0a3812d03d902ae054811b003a016c17640a9857603ac03181e307be1ff407c8027193a02a40cc852a8153016c43a8bcd190224041af815c814714141f840818eb200e42b2404787b618f4369861511fa0af4023406981021b0c03440818c761b1433a865307b60e2c04082bd0dae03a430a8cdb10ea2284152822d05f2020a04bc135149d023636b834113fd0206623848b0eba126a034c63b0d8a0f6c040808d00d201aa046c6750ca61b5c66d87571142218c1168abf18a5020631d86c50cea194c1ed843300d601a462986d717b22afa034c505026a05a4034406b8bf21d8c0ad80df03b901a633a8653057a044c42586d70c29019e13b826f043d016e36a8038800318e4000402385620d6a00ec001049e191403384f90d920b8a000c08100ce0004364801c800307041798ad504c2008c369806703c626d413987cd0002016c62980e302ce05ac51c81d880b71f34218848d0396047c054832b025a28c4169894a8003008c4da87cd0c7a194c36980670e9a0d8c27e805b0a02123412280011065016e4da802305fe314a00ec02300ce1244035874d06c613f400e8c53005a008c02d82bd00d21342035c067092218f40e082f315aa098401186d300d600bc16a84a704f22284454811702ce33044268337025e025c034800f054501ae033849103820bcc56a8261004613e40f18c53005a01ac3e68207057e350a035cc53005a2b5413081c100461b4c033837b072601a40cb81d710ea05a441786e480af01bc057857f0241011e28289168047011c03384f900ae124456a81c1030a0dec1c9826b071a01ac04681fd094e008c08b408d808e015c033849109f206140e08ad506f60e4c1c6806b04c2018c127808d002a082443a85b1190220bc0d486e502d2056c042819509fa001a035c015011e051403580e904121c4443a802b190202cc28c409b8ec2155a034c2a7055205d202bc047011a019c02b81fd0922016e15c80e900ce13e40f18223055e081a02bc6d5008e023403384a70136045c047863d066d011e023894909fe149408181fd00ae019c36a80e900b60a9c05182a90572013c2a4824d14920a9443b88b900d210dc1f3834480d329240348281138a0a1c24084ee80b7011c0fe80e90daa252429281030cbe0f8402b801500ce13e40f189b5009e152415c82a510ea34ec2d888eb044e18cc36f87270e6e2d34597805b149213bc19c846b10362de408385f1050d016e01e83e10175011e023805b014701a415488b280b7013c023805700ce1b54154854900b60ae40d480e905d1016e03481e100ce1ff402d84550155016e07587fd191a01a40f08067091a078c255851d0ae604fc096897b0159011e02d80a301d6011c05bc04f04a9028e03380a30352228466082b90371028e03480b700cd016e034805700ce016c05180b791661b541ab80e68147015c02d85030062019c21a8655051222844548cfb1982213c45a83e703de013c52483cd05720b1a02dc067086a01a427c87fd0daa18f427e86fd11d623c469d85b1159e0fe412789b5038611ac119816080af043c02d8069014613e459085490daa015c07482b9054a21d464085b1009e29241408067035202dc4a481030a4a13bc2358b7909020a1a087c05b00d2028c27c8b210a921b5402b80e905720a9443a8c810b62093403386f10352040c003816081470aa402d80a3007a197c1f084f903c602dc31986df0175039e07488af0f6502ee0e089b50fce03b418640b780ae1d2402d80e90daa252427f81030cbe019c31a861b138a060421b84fd056e0a8443a88770b6232f41fc8007136a10fc40240a380ae016c03380a3091a195436a82a90a92039c3ec40a380b626d202bc05b136a016c56a8057014602ae08b80ab0365028e02d806909f2015c1268041009e292403381fd0e9200543fe80eb08aa001440d83031879015e0fe805b00ae02dc0d78067091a19540f187fd0862028c1d7895d023d02de02d8ad500ae02dc03381fd091a195464686ed0ffa03ac21880a3064e))) (q (q (ReplayFast.packedGroup 6 0x1a42009c48b0025007e000826902de00b40068bf70321004e08b80a3041d0036000801d0cf2003432980350da6308c17f8875016e023c31e8614801b000400986530046007c04789d300361d34402843b026a003200fc001003a19e400986d30ca601141ed863d0c2a1f9443a82a90a56097452a83288027194c0098001113201143d58023091222844548cc1109e0414013801b003e115423f8805026a2b0a013c76b01fd007e000850701962fbc59e8001158607fc09a82f306420832009c0011132008c02f80450f560af401e86d7002602c40be8051003e00143b5844b089a0c6407f81a1126a0ab41598bcd09fe019c48080c3017a1c8c06887c5043e206c1c181f6803f000401e83e1003e04d42e8845f0cba243c49a8921145a009c2dc853480a302c401e805f0f56034c2128447089201ec1b780bd04b60e1c033876d1031004e022832d0002008c08b84a1008a014407487ab0c8a0af40098378808b1b2400082bd008a10bc011847f0146201402382910889011e000874f09f6174c65d404580461b24000829106f9008e0118045003a151c00086c904ce19e424886530da6017401683db0c7a011c228800510720254067809c8047011436487ab00020af400e80e90dae0eec41282f3173614ac0114051800213fc2828078808b000423f801d00ba00b4329867904ce0114028842f0146015c1b48201114205a464b815b0a25015e0008133008e1112028c001008a1b4c00e82670cf2194c02e802d022e2f5c24583db0c7a011c22881250e490116000801d04ce19e423f805d057a01142458493022e028c222805109f61eac212823d0286218c433898919661a440bd85f9045d014600088fd11fe34c44178cbd02f61a440ad889e808b000400e82670cf211fc0168045024a048c053823d10e5011600082bd003a099c33c847f005a141401f87ab084a08f40a1811510c605fc062898911ce1a441a8403f8002141432984fb0f8e06fa017c6c506f9006e217838b0805004e00086230dba14c449a400d800214142b085d313fd002e06981a707262982004ca23155d00060008009030e002c0a280130d8a19d40058005001a19540048c8d0002061c36b80eb024e017c069808f0d8602e4115839b070223f40d585508027002c0008009030e05142a380130012017c00e867900160014006865507ba323400081870dae03ac22b801b03be22846408cdb11fa18f42a886c90e920aaa00dc0d308fe05b2005c009191a00040c380eb153a0024000800b0d8a311c33a8013001a081400d84330c761d7200dc0090baa187c202400b801203ac6468001030e002c54e4013801a002400089668017007433c800d03f603ac0048c8d0002061c11688a11902325c47e800b00360624009800d0012045c017896d12d6047a017c5c109461634296401b803a017c069847f068602e43f88b9b04c208f4112401381d60034004800109fe14042f5400d80120004009851b0019004e075801300120c5c56985270036011403985b480370024075831715a6149c00986c506c60f8408f805f003a045c017801b00de048408385810b061bbc17c8108803700040c3815b003500be3648012803728e43b181d280270024000849b188d002e32986d70012323400081870f8e1d3c110871b09fe002a004c001001210bc00986c5003a099c02e801b0eaa06ec45088a9047a325c4268acb046a0bcc17c80c70d9228dc3b180a88037004c362801d04ce12440048001193a011400d80050a3604ec58d886f027e28541c18b0f037a2bfa00dc0130d8a151c0758009002601d423d4013801210bc0758013089e111401784930eaa229c01f80550cea2b5c22186d50261004e00080130cea014432a802f0926006a028c013001207f421e8c530d860142009c009085e004c01784930eaa015623f80aa802700740758009087a11fc02a864500261eac34c86210cfa2b4c293807080ab11fc004841b03f9004e23f801d00ba004c4dc8acb05f203f2009c1fd0e9e1f1c32986d7193a218c46584b70441002608b8009094e03ac0d280eb0002045c00484a7193a0f843628adb003a1b2402b83630252056c0bc82170ec6074c06e8065059209ec49e80268013045c24580090caa004c33a80550102016c0984081802601540a68675001200bc32a8443114e059202ac0130cea002401786550002045c245801b80aa0b3402d86c30036020202ac3dd0dae140420b88a103aa0ccc66d4013801200bc08b848b08fe004c05580550ea902ae00e8679114222a464b884d1596280417c80c51639004e00e805d0cf22f5c00480eb022e122c009803f0886229c659833a807f18f401f80fa80271b5c00e805d08fe00bc32a85010026105c5f18343114218d464b89b680130a3c0048c5303fa1b0c61c805180ba19e432986d700020f6c034863b045614ac52a805111e205fc0a1837f047a0d641a987af054e1d3416b400998a6045c24c849503fa03ac245813300e20024147407187b611fc33c81fd0ca61b5c64e83e106860be456588630eae18d431e87ab084a1a64310862d0cf62b4c013852100c201c42cc85ed0691002613386790ca61f1c00486c105f2228c46e40a994920d6202bc4a700ad016e01780550daa18e447d40138dae1f1c3a78501048900261ed801d0cf2194c36b87c70d82) (ReplayFast.packedGroup 6 0x18c26e816080231e9c024400980061b140da400591e60002001c0010012023c00280030512228466081e88007000c36280090017335404f4003801233541608003011d002600680010016002400881030caa001402784ab05a100460028019002200e200cc005000600d2004c001000a00b40b780090d8a002c00c801f0926052c301401f801a111407a40198012002c008c4fd0002001415c80ac801700e40024009800200140b7802d07b6007417b80350cf2154c053863d10c6124424982590816352c00440058002008433a80e9000a18e415486d5001608fc17c82a310ea34c4114822500221abc30a400b8002003401080050d8a002c1fe8603088a03da005c0050daa008431c86750d8a00540058082802b008c000400b8002003403180050daa0aa4010879b0c7203a432f80150856002c01b80430e921be44758d3b05460a8415b818f0c5204f412382430d86026a00ac00d00020f8400286d500421e6c31c80e90cea1b1427f851f00da14943f3827d00820f6c27e823d03ea23ac4788cfd10be032446b821d18aa056c06f846b113d002e00680010cbe1b5415480e9085600ac00c82b7054221dc65e805708f50016006800101d2008433a86c50db2009c069801f047e0be4005839703f2005432a80050216060427f82b706d222844548cc1192e213c14e8225050a0a9c1308167033603ea002c00d001e1b1406a81f9000a185c0e782150566040436183c50099002e006800101d2009c00f82f9004208fc36280d300be03c431d83db0db20e2c00580310caa0a2445088a910fe325c42e8451109e34f436183f70eb211ac402807f026a0544184804505320b0c029400b80020034069805f0cbe00f424d8a6102fa002c1b7813507320e1c0c183b51469007e000800d00421b1406980f1051a03040188655003e07e402c8167007e02fa00fc00d00020084362828d0062030406980f10db20e2c28182891152213c361801f0eb2127409681c5004a14bc07780330f7a00ec05a804b008a04d4191404b801a1b6430b86210cb61c2c15681b6804b00343ac80c1113600ac01286610cb60b1460b81b6804f000401086c501e203a4016804b002a049432a805905f2009a02cc001001a00540fc86d900b613fc1b488a9109e0a1415b818105e2185c22981cf042a016202dc00d03f2079401580a50ae60b140e7845300b30acc11d404b801a000401680210d8a1b64074804b157e218c4c4868505121b0c32f87590302042c02282b709fe0472025c001001a0084074804b0d861d6202bc001026a04aa025c001001e018c01086c50096140c14488a9109e08740ad80df00fe1b0c1d289ba8097003436c86c507c2197c0c0810b058a0b2c28f806d0a4a1f9c02082470486012c028c4470892087a025c00d0cbe012c10f86410ce1012e06d80588083018c0208049010a022c474404988fa09b46714041860e1a040204047801a147c2928598808b0034000818102160adc189403f825a0bc2010c001001a007433c802101d22e6c05b8547007e0aa436a863d054621d46988615159603ca01fc00d0042151c5cd8005003a005410980270d9211fc0698348804f003400083971596124c43180a70d0a077c09240218042000e00082a9173603a436a82a310ee22e443a8c811a6216c400e8acb051200f45268003004e11ac5bc8cd4804f000400d8805087604d42e8855e800711fc0a980d3070a1fc400189b8804300045cd801d1132008428181fb0512228464b8acb004e115408b803f100a11dc25185890b1617041888b98807f00040068117051233ec45a81fb0a061b6409a85d107ce0c243a482b7030200ac02982130b821edc12f8a50804f003c000801d1736008414488a1192e2b2c02f88a9109e07ec28180310cf203a423f80d3100a1fc403f8135047a055c1848111044a0adc0b38261017e0eac058831116aa025a010c001173603a4010800d117d0086006847f0042017c11c8bad09360124069894f00161e9408640218002003423f865f0db200740168adb00ba2b2c4318867131232cc12080210856063c0858017006e010c162875b14490086000800d08fe197c1f084ff0a4a147c10e815b00fe008403281730cf62a642f7834880470f7432a883f0511007e00080c1106e02fa00ac00d0cbe14640f2400f802a0036000800d0cea003c01885070cb20da445083dd19ba000400686750d8a003c01885070cb20da445380f10c76110a009c06303d9003e000800d0ca61b1401187cd001e00f424d8a5f041d003e00080230f9a00343628653002600040b7802d057e013c00686750d8a194c0c8801f11be237400780111312337417581188047000400686c5004600f402f802f0936054c069836f001605f452f82bd085e1114034802714c20e1c023852b05620b6a011c001001a19d43628653005a008c222843d01460f6c31d8069057a1b5c046822b0e9e212c348807701be17e40b3804a8047000400686c50046045c245808f024a05340228001007e1b4c1ed802d001a19d432980e9057a1f94468822b055220ec43a852b039a295414b8add0139011600686c516c600fe361800c8047045c245800d0d8a008c61c802780021d3400686390a0a19d432983db0119008e0008505001a19d43628653057a0c3c03481cd007e1b5c035822b1096)) (q (ReplayFast.packedGroup 5 0x182417d88630a5602441a1400f801a002c00784ab05e1003e007834d001200840078bd70036054a007c003001a002c08b800f002e00463628010802f00840028009001a000c081863d002a02bc00c40158006003400580119492079a007c0030012001401080010c7a045c27e838b0572003c362801d00be1bbc07485490132001e36a888d000d003e0108009000200141c584fd0c7a126c281884503e60062005c04f000b000c006800b000a0ac40fc8011039e145405240058012000c006800f000a1b14069805f0a5601f411e8c3708d618ec00581030caa19d41ee813911a207aa008c009001a000c00286c5186e002c15881f910d6004407f400f800a1b141fe800b8012000c000800f0a0600c400286750a5603a43628289003630dc3eb88a1115203c4558846b074a21fc64b884f0c76002c1fb8231002a04d414d400f800600240068005005e197c295805f001e1b1461b80d30fae11c423e8a6104a2095c00b827700a21b7c361899e803719d431c86d50029001600080030012003400e8005072e040c00d86d50a5609742a387d70c7a10c42468a2a8037000c0068a32800b00340018009001e200c02f801b0a560974377807d0fae11ac4e9848708ee031451c85d1002e115408b848b1916001200bc009001a094a007c009000603b40a7400b833a002600586c5000200240b7800b005a007424882fb014d002600586c500161b24000800304ba002c00480e90a562954524835d06b20a9c15882f306fe1b5461d400b80060004005804f00720d0c00780130daa3122007c0010006002c027834302de00b424582750031002e000800b001e005c1fe812503e2180c00e40178006000400786d50016124c066802d0512005431c8054801f003c001800d0562005c0fc81410d86062a00bc001001a000c005849301d200b4281828911520154427821d0d861d6409b400b801a002c22280e08017002c000800301d200b40e680210daa13f4013813502d2008c08b801300ba007c27380d702f6293441d801710ae00a437786970049007e007800d0006004c08b80270cbe14ac00f80330d86295401281db0112021c0508061074a10ac023864d009a1c9c3c383b8804b00340008169026a03a411e802502860b143b288630056262427f821c8067000c35f4023800600040e680e9005a122c00c805d013a20ec41c8023192e13740a1823d0051009e001852b0126037c361815e804b000c00080e9005a08f41288257028601444318043131229340884023800600040d9852b005a20ec41c8989192e04440a18a4d047a0282010c0030bb1007e136806500fd006600181b30496) (q (ReplayFast.packedGroup 2 0x330415c80e900361b542a482a4800f0024001800702a61b1402f825d19aa0582003c0010012000c010800f085e18f427e80070062140c32a8455105611ac61b40078012000c0028021000213f415c80170d8a017c12e816101ca03a400340178042002400684fd051a0004001800b000a0994007842f03e6) (ReplayFast.packedGroup 1 0x3401080050006002400780010206001c22780150c7a04b40578012800f000c006800b0022000600080210012001400382891142)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2840 56)
  have u70 := (R Z5873 u6 6)
  have u74 := (R Z5875 u10 10)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s529141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3287,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1004 20),(R (R Z4930 u76 76) u106 106),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z5822 u106 106),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2485⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z3606,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R Z1181 u119 119),Z5197,(R Z1181 u119 119),(R Z1181 u119 119)⟩,Z1967,(R u113 Z2725 113)⟩,⟨⟨Z512,Z3857,Z512,Z512⟩,⟨Z1477,Z5459,Z1477,Z1477⟩,Z2197,Z2973⟩,⟨⟨Z760,Z4674,Z760,Z760⟩,⟨Z1584,Z5646,Z1584,Z1584⟩,(R u109 Z2316 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3316 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4974 u76 76),Z1023,Z1023⟩,⟨Z1808,Z5876,Z1808,Z1808⟩,(R u113 Z2511 113)⟩,⟨⟨Z331,Z3644,Z331,Z331⟩,⟨(R u25 (R Z1259 u17 17) 25),Z5258,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,Z2021,Z2785⟩,⟨⟨Z556,(R Z4070 u76 76),Z556,Z556⟩,⟨Z1507,Z5500,Z1507,Z1507⟩,Z2230,Z3024⟩,⟨⟨Z780,Z4788,Z780,Z780⟩,⟨Z1600,Z5708,Z1600,Z1600⟩,(R u45 Z2339 45),Z3186⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3390,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1102 u6 6),(R Z5004 u76 76),(R Z1102 u6 6),(R Z1102 u6 6)⟩,Z1847,(R u113 Z2550 113)⟩,⟨⟨Z351,Z3761,Z351,Z351⟩,⟨Z1366,Z5328,Z1366,Z1366⟩,Z2039,(R u55 Z2813 55)⟩,⟨⟨(R u45 Z622 45),(R Z4342 u106 106),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1536,Z5561,Z1536,Z1536⟩,Z2246,Z3048⟩,⟨⟨Z800,Z4850,Z800,Z800⟩,⟨Z1639,(R Z5732 u106 106),Z1639,Z1639⟩,(R u109 Z2419 109),Z3209⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3519,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1129,(R (R Z5040 u76 76) u106 106),Z1129,Z1129⟩,(R u109 Z1899 109),(R u113 Z2616 113)⟩,⟨⟨(R u70 Z395 70),Z3822,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u20 Z1411 20),Z5419,(R u20 Z1411 20),(R u20 Z1411 20)⟩,Z2063,(R u113 Z2933 113)⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4534,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1556,Z5619,Z1556,Z1556⟩,Z2266,Z3083⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4880,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2466,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3296,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1010 84),(R Z4941 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,(R u49 Z2492 49)⟩,⟨⟨Z300,Z3612,Z300,Z300⟩,⟨(R u84 Z1209 84),(R Z5215 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z1971,(R u56 Z2748 56)⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,⟨(R Z1494 u89 89),Z5475,(R Z1494 u89 89),(R Z1494 u89 89)⟩,Z2210,(R Z2995 u106 106)⟩,⟨⟨Z768,(R Z4736 u76 76),Z768,Z768⟩,⟨Z1588,Z5654,Z1588,Z1588⟩,(R u109 Z2320 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R (R Z4984 u76 76) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1814,Z5881,Z1814,Z1814⟩,(R u113 Z2515 113)⟩,⟨⟨Z335,Z3651,Z335,Z335⟩,⟨(R u25 Z1295 25),Z5263,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z2027 u119 119),(R u56 (R u55 Z2791 55) 56)⟩,⟨⟨(R Z560 u76 76),Z4212,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1514,(R Z5514 u106 106),Z1514,Z1514⟩,Z2234,Z3030⟩,⟨⟨Z786,(R Z4806 u106 106),Z786,Z786⟩,⟨Z1604,Z5717,Z1604,Z1604⟩,(R u109 Z2363 109),Z3193⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3425,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1109,(R Z5010 u76 76),Z1109,Z1109⟩,Z1851,(R u113 Z2555 113)⟩,⟨⟨Z378,Z3769,Z378,Z378⟩,⟨Z1384,Z5352,Z1384,Z1384⟩,Z2043,(R u56 (R u55 Z2848 55) 56)⟩,⟨⟨(R u109 Z659 109),Z4432,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1542,Z5592,Z1542,Z1542⟩,Z2250,Z3052⟩,⟨⟨Z811,Z4857,Z811,Z811⟩,⟨Z1645,(R Z5737 u106 106),Z1645,Z1645⟩,(R u109 Z2423 109),Z3218⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u55 Z1149 55),(R Z5050 u76 76),(R u55 Z1149 55),(R u55 Z1149 55)⟩,Z1920,(R u56 (R u20 Z2647 20) 56)⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3830,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u84 Z1429 84),Z5437,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2071,Z2956⟩,⟨⟨Z729,(R Z4564 u106 106),Z729,Z729⟩,⟨Z1571,Z5626,Z1571,Z1571⟩,Z2274,Z3089⟩,⟨⟨(R u84 Z922 84),Z4889,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,Z5766,Z1723,Z1723⟩,Z2473,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3303,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1015 84),(R Z4956 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1787,(R Z5851 u106 106),Z1787,Z1787⟩,(R u49 Z2497 49)⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,⟨(R u84 Z1220 84),Z5220,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u55 Z1987 55),Z2769⟩,⟨⟨Z534,Z3887,Z534,Z534⟩,⟨(R Z1498 u89 89),Z5486,(R Z1498 u89 89),(R Z1498 u89 89)⟩,Z2219,Z2999⟩,⟨⟨Z772,Z4751,Z772,Z772⟩,⟨Z1592,Z5660,Z1592,Z1592⟩,(R u109 Z2324 109),Z3153⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1063,(R Z4989 u76 76),Z1063,Z1063⟩,⟨Z1819,Z5885,Z1819,Z1819⟩,(R u113 Z2519 113)⟩,⟨⟨Z342,Z3692,Z342,Z342⟩,⟨(R u74 Z1333 74),Z5269,(R u74 Z1333 74),(R u74 Z1333 74)⟩,Z2031,(R u56 (R u55 Z2795 55) 56)⟩,⟨⟨Z564,Z4270,Z564,Z564⟩,⟨Z1523,Z5524,Z1523,Z1523⟩,Z2238,Z3035⟩,⟨⟨Z790,Z4812,Z790,Z790⟩,⟨Z1610,Z5722,Z1610,Z1610⟩,(R u45 Z2384 45),Z3198⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3434,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u70 Z1116 70),(R Z5016 u76 76),(R u70 Z1116 70),(R u70 Z1116 70)⟩,Z1861,Z2575⟩,⟨⟨(R u70 Z382 70),Z3810,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1388 u89 89),Z5365,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2048,Z2893⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1546,(R Z5601 u106 106),Z1546,Z1546⟩,Z2256,Z3064⟩,⟨⟨Z823,Z4863,Z823,Z823⟩,⟨Z1654,Z5746,Z1654,Z1654⟩,Z2453,Z3241⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3555,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1166,Z5101,Z1166,Z1166⟩,(R u70 Z1954 70),(R Z2675 u120 120)⟩,⟨⟨(R u65 Z443 65),Z3847,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1443 u76 76),Z5444,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2080 u120 120),Z2962⟩,⟨⟨Z751,Z4572,Z751,Z751⟩,⟨Z1576,(R Z5633 u106 106),Z1576,Z1576⟩,(R (R Z2291 u76 76) u106 106),Z3094⟩,⟨⟨(R u84 Z969 84),Z4897,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1729,Z5780,Z1729,Z1729⟩,Z2477,(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R Z4964 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1796,Z5862,Z1796,Z1796⟩,(R u113 Z2507 113)⟩,⟨⟨Z324,Z3637,Z324,Z324⟩,⟨(R u25 Z1239 25),Z5241,(R u25 Z1239 25),(R u25 Z1239 25)⟩,Z2008,(R Z2781 u120 120)⟩,⟨⟨Z538,Z3998,Z538,Z538⟩,⟨Z1502,(R Z5491 u106 106),Z1502,Z1502⟩,Z2223,Z3020⟩,⟨⟨Z776,Z4772,Z776,Z776⟩,⟨Z1596,Z5666,Z1596,Z1596⟩,(R u109 Z2328 109),Z3173⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1074,(R (R Z4995 u76 76) u106 106),Z1074,Z1074⟩,⟨Z1843,Z5890,Z1843,Z1843⟩,(R u49 Z2527 49)⟩,⟨⟨Z347,Z3730,Z347,Z347⟩,⟨(R u25 Z1353 25),Z5302,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2035,(R u55 Z2803 55)⟩,⟨⟨(R Z587 u10 10),Z4318,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1527,Z5541,Z1527,Z1527⟩,Z2242,Z3042⟩,⟨⟨Z794,Z4833,Z794,Z794⟩,⟨Z1633,Z5727,Z1633,Z1633⟩,(R u109 Z2409 109),Z3202⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3469,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1120,(R Z5030 u76 76),Z1120,Z1120⟩,Z1867,(R u49 Z2589 49)⟩,⟨⟨Z389,Z3816,Z389,Z389⟩,⟨Z1392,Z5370,Z1392,Z1392⟩,Z2057,(R u113 Z2921 113)⟩,⟨⟨(R u70 Z705 70),Z4494,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1550,Z5606,Z1550,Z1550⟩,Z2261,Z3079⟩,⟨⟨Z827,Z4875,Z827,Z827⟩,⟨Z1658,Z5755,Z1658,Z1658⟩,Z2457,Z3250⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3561,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1177 u119 119),Z5149,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z1962,(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),Z3853,(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106)⟩,⟨(R u25 Z1452 25),Z5451,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u109 Z2122 109),Z2968⟩,⟨⟨Z756,Z4632,Z756,Z756⟩,⟨Z1580,Z5640,Z1580,Z1580⟩,(R u45 Z2297 45),Z3101⟩,⟨⟨(R u20 Z994 20),(R Z4922 u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z5806,Z1736,Z1736⟩,Z2481,(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3291,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1006 20),(R Z4932 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1761 u66 66),Z5823,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2486⟩,⟨⟨(R u70 Z297 70),Z3608,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u20 Z1188 20),Z5210,(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R u70 Z1968 70),(R u113 Z2726 113)⟩,⟨⟨Z516,Z3858,Z516,Z516⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,Z2198,Z2985⟩,⟨⟨Z761,Z4675,Z761,Z761⟩,⟨Z1585,Z5650,Z1585,Z1585⟩,(R u109 Z2317 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u17 17),(R Z4979 u76 76),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1809,Z5877,Z1809,Z1809⟩,(R u113 Z2512 113)⟩,⟨⟨Z332,Z3645,Z332,Z332⟩,⟨(R u25 (R Z1260 u17 17) 25),Z5259,(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,(R Z2024 u119 119),(R Z2786 u120 120)⟩,⟨⟨Z557,(R Z4084 u76 76),Z557,Z557⟩,⟨Z1509,Z5502,Z1509,Z1509⟩,Z2231,Z3025⟩,⟨⟨Z782,Z4801,Z782,Z782⟩,⟨Z1601,Z5709,Z1601,Z1601⟩,(R u109 Z2357 109),Z3188⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1105 70),(R (R Z5005 u76 76) u106 106),(R u70 Z1105 70),(R u70 Z1105 70)⟩,Z1848,(R u113 Z2551 113)⟩,⟨⟨Z352,Z3764,Z352,Z352⟩,⟨Z1373,Z5329,Z1373,Z1373⟩,(R u56 Z2040 56),(R u56 (R u55 Z2842 55) 56)⟩,⟨⟨(R u109 Z648 109),Z4350,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1537,Z5565,Z1537,Z1537⟩,Z2247,Z3049⟩,⟨⟨Z802,Z4851,Z802,Z802⟩,⟨Z1640,(R Z5733 u106 106),Z1640,Z1640⟩,(R u109 Z2420 109),Z3210⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3521,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1143,(R (R Z5041 u76 76) u106 106),Z1143,Z1143⟩,(R u109 Z1905 109),(R u113 Z2617 113)⟩,⟨⟨Z399,Z3823,Z399,Z399⟩,⟨(R u20 Z1414 20),Z5431,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2065,Z2946⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4552,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1557,Z5620,Z1557,Z1557⟩,Z2267,Z3084⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4883 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5761 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2467,(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3297,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1011 84),(R Z4947 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,(R u49 Z2493 49)⟩,⟨⟨Z308,Z3613,Z308,Z308⟩,⟨(R u84 Z1213 84),Z5216,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1977,(R u56 Z2750 56)⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨(R Z1495 u89 89),(R Z5481 u106 106),(R Z1495 u89 89),(R Z1495 u89 89)⟩,Z2212,(R Z2996 u106 106)⟩,⟨⟨Z769,(R Z4743 u76 76),Z769,Z769⟩,⟨Z1589,Z5655,Z1589,Z1589⟩,(R u109 Z2321 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z88,Z3322,Z88,Z88⟩,⟨(R Z1049 u17 17),(R Z4985 u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1815,Z5882,Z1815,Z1815⟩,(R u113 Z2516 113)⟩,⟨⟨Z336,Z3654,Z336,Z336⟩,⟨(R u74 Z1326 74),Z5266,(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R Z2028 u119 119),(R u56 (R u55 Z2792 55) 56)⟩,⟨⟨(R Z561 u76 76),Z4216,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1516,Z5515,Z1516,Z1516⟩,Z2235,Z3031⟩,⟨⟨Z787,Z4808,Z787,Z787⟩,⟨Z1605,(R Z5718 u106 106),Z1605,Z1605⟩,(R u109 Z2365 109),Z3195⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3427,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u70 Z1110 70),(R Z5011 u76 76),(R u70 Z1110 70),(R u70 Z1110 70)⟩,Z1852,(R u113 Z2556 113)⟩,⟨⟨(R Z379 u6 6),Z3771,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1385,Z5358,Z1385,Z1385⟩,(R u56 Z2044 56),(R u56 (R u55 Z2849 55) 56)⟩,⟨⟨(R u109 Z660 109),Z4440,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1543,Z5593,Z1543,Z1543⟩,Z2252,Z3053⟩,⟨⟨Z812,Z4858,Z812,Z812⟩,⟨Z1646,Z5740,Z1646,Z1646⟩,(R u109 Z2424 109),(R u55 Z3220 55)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1157,Z5058,Z1157,Z1157⟩,Z1924,(R u84 Z2664 84)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3842,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1431 84),Z5438,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2074,Z2958⟩,⟨⟨Z730,Z4566,Z730,Z730⟩,⟨Z1573,Z5627,Z1573,Z1573⟩,Z2276,Z3090⟩,⟨⟨(R Z934 u66 66),Z4893,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1724,Z5767,Z1724,Z1724⟩,Z2474,(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1016 84),(R Z4957 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,(R u49 Z2499 49)⟩,⟨⟨Z321,Z3632,Z321,Z321⟩,⟨(R u84 Z1225 84),Z5221,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u55 Z1996 55),Z2770⟩,⟨⟨Z535,Z3888,Z535,Z535⟩,⟨(R Z1499 u89 89),Z5487,(R Z1499 u89 89),(R Z1499 u89 89)⟩,Z2220,Z3005⟩,⟨⟨Z773,Z4759,Z773,Z773⟩,⟨Z1593,Z5661,Z1593,Z1593⟩,(R u109 Z2325 109),Z3158⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1070,(R Z4990 u76 76),Z1070,Z1070⟩,⟨Z1820,Z5886,Z1820,Z1820⟩,(R u113 Z2521 113)⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨(R u74 Z1334 74),Z5282,(R u74 Z1334 74),(R u74 Z1334 74)⟩,Z2032,(R u56 (R u55 Z2796 55) 56)⟩,⟨⟨Z571,Z4271,Z571,Z571⟩,⟨Z1524,Z5526,Z1524,Z1524⟩,Z2239,Z3037⟩,⟨⟨Z791,Z4828,Z791,Z791⟩,⟨Z1616,Z5724,Z1616,Z1616⟩,(R u45 Z2385 45),Z3199⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3437,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1117,(R Z5024 u76 76),Z1117,Z1117⟩,Z1862,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u70 Z383 70),Z3811,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1389 u89 89),(R Z5366 u106 106),(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u56 Z2049 56),(R u49 Z2895 49)⟩,⟨⟨(R Z694 u10 10),Z4470,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1547,Z5602,Z1547,Z1547⟩,Z2257,Z3065⟩,⟨⟨(R Z824 u76 76),Z4868,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1655,Z5751,Z1655,Z1655⟩,Z2454,Z3243⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3557,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1167,Z5124,Z1167,Z1167⟩,Z1956,Z2681⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5446,Z1447,Z1447⟩,(R Z2081 u120 120),Z2963⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨Z1577,(R Z5635 u106 106),Z1577,Z1577⟩,(R (R Z2292 u76 76) u106 106),Z3097⟩,⟨⟨(R u84 Z970 84),Z4902,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1733,Z5790,Z1733,Z1733⟩,Z2478,(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1020 84),(R Z4965 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1797,Z5867,Z1797,Z1797⟩,(R u113 Z2508 113)⟩,⟨⟨Z325,Z3639,Z325,Z325⟩,⟨(R u25 Z1248 25),Z5242,(R u25 Z1248 25),(R u25 Z1248 25)⟩,Z2010,(R Z2782 u120 120)⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,⟨Z1504,(R Z5493 u106 106),Z1504,Z1504⟩,Z2224,Z3021⟩,⟨⟨Z777,Z4773,Z777,Z777⟩,⟨Z1597,Z5674,Z1597,Z1597⟩,(R u45 Z2330 45),Z3176⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z4997 u76 76),Z1075,Z1075⟩,Z1844,(R u49 Z2528 49)⟩,⟨⟨Z348,Z3732,Z348,Z348⟩,⟨(R u25 Z1354 25),Z5311,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u56 Z2036 56),(R u55 Z2804 55)⟩,⟨⟨(R Z588 u10 10),Z4322,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1528,Z5543,Z1528,Z1528⟩,Z2243,Z3044⟩,⟨⟨Z795,Z4836,Z795,Z795⟩,⟨Z1635,Z5729,Z1635,Z1635⟩,(R u109 Z2410 109),Z3204⟩⟩,⟨⟨⟨Z194,Z3475,Z194,Z194⟩,⟨(R u70 Z1121 70),(R Z5031 u76 76),(R u70 Z1121 70),(R u70 Z1121 70)⟩,Z1868,(R u113 Z2603 113)⟩,⟨⟨(R u70 Z392 70),Z3818,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1393 u89 89),Z5371,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2058,(R u113 Z2924 113)⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4510,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1551,Z5607,Z1551,Z1551⟩,Z2262,Z3080⟩,⟨⟨(R Z828 u76 76),(R Z4876 u106 106),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5756,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2458,Z3256⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3572,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1178 u119 119),Z5180,(R Z1178 u119 119),(R Z1178 u119 119)⟩,(R u70 Z1963 70),(R u113 Z2712 113)⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),Z3854,(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106)⟩,⟨(R u25 Z1458 25),Z5452,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R Z2133 u106 106),Z2969⟩,⟨⟨Z757,Z4640,Z757,Z757⟩,⟨Z1581,Z5641,Z1581,Z1581⟩,(R u109 Z2313 109),Z3102⟩,⟨⟨(R u20 Z998 20),(R Z4925 u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1737,Z5815,Z1737,Z1737⟩,Z2482,(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),(R Z4934 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5826,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u49 Z2490 49)⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z3609,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u20 Z1199 20),Z5211,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u70 Z1969 70),(R Z2731 u119 119)⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,⟨Z1482,Z5465,Z1482,Z1482⟩,Z2199,(R Z2993 u106 106)⟩,⟨⟨Z764,Z4698,Z764,Z764⟩,⟨Z1586,Z5651,Z1586,Z1586⟩,(R u109 Z2318 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1045 u17 17),(R Z4980 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1812,Z5878,Z1812,Z1812⟩,(R u113 Z2513 113)⟩,⟨⟨Z333,Z3647,Z333,Z333⟩,⟨(R u25 (R Z1261 u17 17) 25),Z5260,(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,Z2025,(R u56 (R u55 Z2789 55) 56)⟩,⟨⟨Z558,(R Z4102 u76 76),Z558,Z558⟩,⟨Z1511,Z5507,Z1511,Z1511⟩,Z2232,Z3026⟩,⟨⟨Z784,Z4803,Z784,Z784⟩,⟨Z1602,(R Z5710 u106 106),Z1602,Z1602⟩,(R u109 Z2358 109),Z3189⟩⟩,⟨⟨⟨Z139,Z3422,Z139,Z139⟩,⟨Z1106,(R Z5007 u76 76),Z1106,Z1106⟩,Z1849,(R u113 Z2553 113)⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1374,Z5335,Z1374,Z1374⟩,Z2041,(R u56 (R u55 Z2843 55) 56)⟩,⟨⟨(R u109 Z654 109),Z4366,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1540,Z5586,Z1540,Z1540⟩,Z2248,Z3050⟩,⟨⟨Z805,(R Z4852 u106 106),Z805,Z805⟩,⟨Z1641,(R Z5735 u106 106),Z1641,Z1641⟩,(R u109 Z2421 109),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3522,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u55 Z1144 55),(R Z5042 u76 76),(R u55 Z1144 55),(R u55 Z1144 55)⟩,(R u109 Z1911 109),(R Z2626 u119 119)⟩,⟨⟨Z404,Z3824,Z404,Z404⟩,⟨(R u84 Z1422 84),Z5434,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2067,Z2949⟩,⟨⟨(R u74 Z716 74),Z4558,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1561,Z5622,Z1561,Z1561⟩,Z2268,Z3085⟩,⟨⟨(R u20 Z895 20),(R Z4884 u106 106),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5762,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2469,(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1013 84),(R Z4953 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1772,Z5837,Z1772,Z1772⟩,(R u49 Z2495 49)⟩,⟨⟨Z309,Z3618,Z309,Z309⟩,⟨(R u84 Z1214 84),Z5217,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u55 Z1983 55),Z2759⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,⟨(R Z1496 u89 89),Z5482,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2217,(R Z2997 u106 106)⟩,⟨⟨Z770,(R Z4745 u76 76),Z770,Z770⟩,⟨Z1590,(R Z5656 u106 106),Z1590,Z1590⟩,(R u109 Z2322 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3324,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1051,(R Z4986 u76 76),Z1051,Z1051⟩,⟨Z1817,Z5883,Z1817,Z1817⟩,(R u113 Z2517 113)⟩,⟨⟨Z340,Z3689,Z340,Z340⟩,⟨(R u74 Z1330 74),Z5267,(R u74 Z1330 74),(R u74 Z1330 74)⟩,(R Z2029 u119 119),(R u56 (R u55 Z2793 55) 56)⟩,⟨⟨(R Z562 u76 76),Z4224,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1521,Z5516,Z1521,Z1521⟩,Z2236,Z3032⟩,⟨⟨Z788,Z4810,Z788,Z788⟩,⟨Z1606,Z5719,Z1606,Z1606⟩,(R Z2381 u106 106),Z3196⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3428,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1111,(R Z5013 u76 76),Z1111,Z1111⟩,Z1853,(R u113 Z2558 113)⟩,⟨⟨(R u70 Z380 70),Z3773,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1386,Z5363,Z1386,Z1386⟩,Z2045,(R u56 (R u55 Z2850 55) 56)⟩,⟨⟨(R u109 Z664 109),(R Z4442 u106 106),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1544,Z5595,Z1544,Z1544⟩,Z2254,Z3055⟩,⟨⟨Z818,Z4859,Z818,Z818⟩,⟨Z1648,Z5741,Z1648,Z1648⟩,Z2435,(R u55 Z3229 55)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3530,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,Z5077,Z1158,Z1158⟩,Z1936,(R u84 Z2670 84)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3843,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u84 Z1435 84),Z5440,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2077 u120 120),Z2959⟩,⟨⟨Z732,Z4568,Z732,Z732⟩,⟨Z1574,Z5631,Z1574,Z1574⟩,Z2285,Z3091⟩,⟨⟨(R u84 Z967 84),Z4895,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1726,(R Z5773 u106 106),Z1726,Z1726⟩,Z2475,Z3267⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3309,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z1017 84),(R Z4958 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,Z5860,Z1789,Z1789⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z322,Z3633,Z322,Z322⟩,⟨(R Z1232 u120 120),Z5227,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2004,Z2777⟩,⟨⟨Z536,Z3889,Z536,Z536⟩,⟨Z1500,(R Z5488 u106 106),Z1500,Z1500⟩,Z2221,Z3009⟩,⟨⟨Z774,Z4769,Z774,Z774⟩,⟨Z1594,Z5662,Z1594,Z1594⟩,(R u109 Z2326 109),Z3169⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3341,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,(R Z4991 u76 76),Z1071,Z1071⟩,⟨Z1823,Z5888,Z1823,Z1823⟩,Z2522⟩,⟨⟨Z344,Z3725,Z344,Z344⟩,⟨(R Z1336 u89 89),Z5287,(R Z1336 u89 89),(R Z1336 u89 89)⟩,(R u56 Z2033 56),(R u56 (R u55 Z2797 55) 56)⟩,⟨⟨Z572,Z4272,Z572,Z572⟩,⟨Z1525,Z5527,Z1525,Z1525⟩,Z2240,Z3038⟩,⟨⟨Z792,(R Z4831 u106 106),Z792,Z792⟩,⟨Z1622,(R Z5725 u106 106),Z1622,Z1622⟩,(R u45 Z2393 45),Z3200⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3439,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u70 Z1118 70),(R Z5026 u76 76),(R u70 Z1118 70),(R u70 Z1118 70)⟩,Z1865,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨Z386,Z3813,Z386,Z386⟩,⟨(R Z1390 u89 89),Z5367,(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u56 Z2050 56),(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨(R u74 Z698 74),Z4474,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1548,Z5603,Z1548,Z1548⟩,Z2258,Z3076⟩,⟨⟨(R Z825 u76 76),Z4870,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1656,Z5752,Z1656,Z1656⟩,Z2455,Z3244⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3559,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1169,Z5138,Z1169,Z1169⟩,(R u70 Z1957 70),(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨(R u74 Z491 74),Z3850,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u25 Z1448 25),Z5448,(R u25 Z1448 25),(R u25 Z1448 25)⟩,(R Z2082 u120 120),Z2965⟩,⟨⟨Z753,Z4602,Z753,Z753⟩,⟨Z1578,(R Z5637 u106 106),Z1578,Z1578⟩,(R Z2293 u76 76),Z3099⟩,⟨⟨(R u84 Z971 84),Z4903,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1734,(R Z5801 u106 106),Z1734,Z1734⟩,Z2479,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3314 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1021 84),(R Z4966 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1798,Z5872,Z1798,Z1798⟩,(R u113 Z2509 113)⟩,⟨⟨Z326,Z3641,Z326,Z326⟩,⟨(R u25 (R Z1256 u17 17) 25),Z5246,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,Z2012,(R Z2783 u120 120)⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,⟨Z1505,Z5494,Z1505,Z1505⟩,Z2225,Z3022⟩,⟨⟨Z778,Z4776,Z778,Z778⟩,⟨Z1598,Z5675,Z1598,Z1598⟩,(R u45 Z2331 45),Z3179⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R Z5002 u76 76),Z1076,Z1076⟩,Z1845,(R u49 Z2530 49)⟩,⟨⟨Z349,Z3756,Z349,Z349⟩,⟨(R u25 Z1357 25),Z5316,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2037,(R u55 Z2806 55)⟩,⟨⟨(R Z589 u10 10),Z4330,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1529,Z5545,Z1529,Z1529⟩,Z2244,Z3046⟩,⟨⟨Z796,Z4838,Z796,Z796⟩,⟨Z1636,Z5730,Z1636,Z1636⟩,(R u109 Z2411 109),Z3205⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3510,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1122 70),(R (R Z5037 u76 76) u106 106),(R u70 Z1122 70),(R u70 Z1122 70)⟩,Z1869,(R u113 Z2604 113)⟩,⟨⟨(R u70 Z393 70),Z3820,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u20 Z1396 20),Z5372,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2060,(R u113 Z2927 113)⟩,⟨⟨(R u74 Z709 74),Z4516,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1552,Z5609,Z1552,Z1552⟩,Z2263,Z3081⟩,⟨⟨(R Z829 u76 76),Z4877,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5758,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2460,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3598,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1179 u119 119),Z5182,(R Z1179 u119 119),(R Z1179 u119 119)⟩,(R u70 Z1965 70),(R u113 Z2713 113)⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z3855,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1475,Z5453,Z1475,Z1475⟩,Z2150,Z2970⟩,⟨⟨Z758,(R Z4654 u106 106),Z758,Z758⟩,⟨Z1582,Z5642,Z1582,Z1582⟩,(R u109 Z2314 109),Z3103⟩,⟨⟨(R u20 Z1001 20),(R Z4927 u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1750,(R Z5817 u106 106),Z1750,Z1750⟩,Z2483,(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3294,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1009 84),(R Z4936 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5827,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u49 Z2491 49)⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z3610,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5214,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,(R u70 Z1970 70),Z2734⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,⟨Z1488,Z5472,Z1488,Z1488⟩,Z2209,Z2994⟩,⟨⟨Z767,Z4706,Z767,Z767⟩,⟨Z1587,Z5652,Z1587,Z1587⟩,(R u109 Z2319 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3320,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1046 u17 17),(R Z4982 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1813,Z5880,Z1813,Z1813⟩,(R u113 Z2514 113)⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨Z1288,(R Z5261 u106 106),Z1288,Z1288⟩,(R Z2026 u119 119),(R u56 (R u55 Z2790 55) 56)⟩,⟨⟨(R Z559 u76 76),Z4170,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1513,Z5508,Z1513,Z1513⟩,Z2233,Z3028⟩,⟨⟨Z785,Z4805,Z785,Z785⟩,⟨Z1603,Z5716,Z1603,Z1603⟩,(R u109 Z2359 109),Z3191⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨(R u70 Z1108 70),(R Z5009 u76 76),(R u70 Z1108 70),(R u70 Z1108 70)⟩,Z1850,(R u113 Z2554 113)⟩,⟨⟨Z362,Z3767,Z362,Z362⟩,⟨Z1377,Z5341,Z1377,Z1377⟩,(R u56 Z2042 56),(R u56 (R u55 Z2845 55) 56)⟩,⟨⟨(R u109 Z657 109),Z4402,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1541,Z5588,Z1541,Z1541⟩,Z2249,Z3051⟩,⟨⟨Z807,Z4854,Z807,Z807⟩,⟨Z1642,(R Z5736 u106 106),Z1642,Z1642⟩,(R u109 Z2422 109),(R u55 Z3216 55)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3524,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 Z1145 55),(R Z5046 u76 76),(R u55 Z1145 55),(R u55 Z1145 55)⟩,(R u109 Z1912 109),(R u56 (R u20 Z2646 20) 56)⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨(R u84 Z1425 84),(R Z5436 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2069,Z2952⟩,⟨⟨Z724,Z4560,Z724,Z724⟩,⟨Z1563,Z5623,Z1563,Z1563⟩,Z2273,Z3088⟩,⟨⟨(R u84 Z920 84),(R Z4886 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,Z5763,Z1712,Z1712⟩,Z2472,(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1014 84),(R Z4954 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1786,(R Z5844 u106 106),Z1786,Z1786⟩,(R u49 Z2496 49)⟩,⟨⟨Z310,Z3619,Z310,Z310⟩,⟨(R u84 Z1219 84),Z5219,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z1984,Z2768⟩,⟨⟨Z533,Z3881,Z533,Z533⟩,⟨Z1497,Z5483,Z1497,Z1497⟩,Z2218,(R Z2998 u106 106)⟩,⟨⟨Z771,(R Z4746 u76 76),Z771,Z771⟩,⟨Z1591,Z5658,Z1591,Z1591⟩,(R u109 Z2323 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1053,(R Z4988 u76 76),Z1053,Z1053⟩,⟨Z1818,Z5884,Z1818,Z1818⟩,(R u113 Z2518 113)⟩,⟨⟨Z341,Z3690,Z341,Z341⟩,⟨(R u74 Z1331 74),Z5268,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2030,(R u56 (R u55 Z2794 55) 56)⟩,⟨⟨(R Z563 u76 76),Z4234,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1522,Z5518,Z1522,Z1522⟩,Z2237,Z3033⟩,⟨⟨Z789,Z4811,Z789,Z789⟩,⟨Z1609,Z5720,Z1609,Z1609⟩,(R u45 Z2383 45),Z3197⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3430,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u70 Z1112 70),(R Z5015 u76 76),(R u70 Z1112 70),(R u70 Z1112 70)⟩,Z1855,Z2574⟩,⟨⟨(R u70 Z381 70),Z3774,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1387,Z5364,Z1387,Z1387⟩,(R u56 Z2046 56),(R u56 Z2854 56)⟩,⟨⟨Z665,Z4446,Z665,Z665⟩,⟨Z1545,Z5599,Z1545,Z1545⟩,Z2255,Z3058⟩,⟨⟨Z819,Z4860,Z819,Z819⟩,⟨Z1653,Z5742,Z1653,Z1653⟩,Z2452,Z3238⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3553,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1163,Z5090,Z1163,Z1163⟩,Z1953,(R u84 Z2674 84)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3845,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u84 Z1438 84),Z5443,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2079 u120 120),Z2960⟩,⟨⟨Z741,Z4570,Z741,Z741⟩,⟨Z1575,(R Z5632 u106 106),Z1575,Z1575⟩,(R (R Z2290 u76 76) u106 106),Z3092⟩,⟨⟨(R u84 Z968 84),Z4896,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1727,Z5777,Z1727,Z1727⟩,Z2476,(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3311 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R (R Z4959 u76 76) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1791,Z5861,Z1791,Z1791⟩,(R u113 Z2506 113)⟩,⟨⟨Z323,Z3635,Z323,Z323⟩,⟨(R u25 Z1236 25),Z5239,(R u25 Z1236 25),(R u25 Z1236 25)⟩,Z2007,Z2779⟩,⟨⟨Z537,(R Z3974 u76 76),Z537,Z537⟩,⟨Z1501,(R Z5489 u106 106),Z1501,Z1501⟩,Z2222,Z3018⟩,⟨⟨Z775,Z4771,Z775,Z775⟩,⟨Z1595,Z5664,Z1595,Z1595⟩,(R u109 Z2327 109),Z3171⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3382,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1072,(R Z4993 u76 76),Z1072,Z1072⟩,⟨Z1829,Z5889,Z1829,Z1829⟩,(R u49 Z2525 49)⟩,⟨⟨Z346,Z3726,Z346,Z346⟩,⟨Z1341,(R Z5295 u106 106),Z1341,Z1341⟩,Z2034,(R u55 Z2801 55)⟩,⟨⟨Z575,Z4294,Z575,Z575⟩,⟨Z1526,Z5534,Z1526,Z1526⟩,Z2241,Z3041⟩,⟨⟨Z793,Z4832,Z793,Z793⟩,⟨Z1631,Z5726,Z1631,Z1631⟩,(R u45 Z2394 45),Z3201⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3456,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1119 70),(R Z5028 u76 76),(R u70 Z1119 70),(R u70 Z1119 70)⟩,Z1866,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨Z388,Z3814,Z388,Z388⟩,⟨(R Z1391 u89 89),Z5368,(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2052,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4476,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1549,Z5605,Z1549,Z1549⟩,Z2260,Z3077⟩,⟨⟨(R Z826 u76 76),Z4873,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1657,Z5753,Z1657,Z1657⟩,Z2456,Z3247⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3560,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,(R u70 Z1960 70),(R u49 Z2688 49)⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3852,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨Z1449,Z5449,Z1449,Z1449⟩,(R u45 Z2084 45),Z2967⟩,⟨⟨Z755,Z4630,Z755,Z755⟩,⟨Z1579,Z5638,Z1579,Z1579⟩,(R (R Z2294 u76 76) u106 106),Z3100⟩,⟨⟨Z988,(R Z4916 u76 76),Z988,Z988⟩,⟨Z1735,Z5804,Z1735,Z1735⟩,Z2480,(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3315 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1022 84),(R Z4971 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z5874,Z1800,Z1800⟩,(R u113 Z2510 113)⟩,⟨⟨Z330,Z3642,Z330,Z330⟩,⟨(R u25 (R Z1257 u17 17) 25),Z5247,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,Z2016,(R Z2784 u120 120)⟩,⟨⟨Z555,Z4032,Z555,Z555⟩,⟨Z1506,Z5498,Z1506,Z1506⟩,Z2229,Z3023⟩,⟨⟨Z779,Z4779,Z779,Z779⟩,⟨Z1599,Z5677,Z1599,Z1599⟩,(R u45 Z2335 45),Z3185⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3388,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,(R Z5003 u76 76),Z1085,Z1085⟩,Z1846,(R u113 Z2549 113)⟩,⟨⟨Z350,Z3760,Z350,Z350⟩,⟨Z1360,Z5327,Z1360,Z1360⟩,(R u56 Z2038 56),(R u55 Z2807 55)⟩,⟨⟨(R Z591 u10 10),Z4340,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1535,Z5560,Z1535,Z1535⟩,Z2245,Z3047⟩,⟨⟨Z798,Z4841,Z798,Z798⟩,⟨Z1638,Z5731,Z1638,Z1638⟩,(R u109 Z2412 109),Z3207⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3517,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1124,(R (R Z5039 u76 76) u106 106),Z1124,Z1124⟩,Z1870,(R u113 Z2615 113)⟩,⟨⟨(R u70 Z394 70),Z3821,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u20 Z1402 20),Z5374,(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2061,(R u113 Z2930 113)⟩,⟨⟨(R u70 Z712 70),(R Z4528 u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1553,(R Z5610 u106 106),Z1553,Z1553⟩,Z2264,Z3082⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4878,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2461,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3599,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R Z1180 u119 119),Z5191,(R Z1180 u119 119),(R Z1180 u119 119)⟩,(R u70 Z1966 70),(R u113 Z2714 113)⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),Z3856,(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106)⟩,⟨Z1476,Z5456,Z1476,Z1476⟩,Z2189,Z2971⟩,⟨⟨Z759,(R Z4662 u106 106),Z759,Z759⟩,⟨Z1583,Z5645,Z1583,Z1583⟩,(R u109 Z2315 109),Z3104⟩,⟨⟨(R u20 Z1003 20),(R Z4929 u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1759 u106 106),(R Z5820 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2484,(R u56 Z3284 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529141 ok529141)
