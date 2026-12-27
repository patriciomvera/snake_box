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
private def s529996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816703) (lf 57349) (lf 57349)) (node (lf 1515685) (lf 6641539514444890226704) (lf 1515685) (lf 1515685)) (node (lf 15302492360) (lf 9371864819434403758126) (lf 15302492360) (lf 15302492360)) (lf 123710025179297)) (node (node (lf 43433863667727) (lf 3162383) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 9150503874056812068880) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 7600977394952135344186) (lf 44535523106831) (lf 44535523106831)) (lf 15638241481)) (node (node (lf 30238247673863) (lf 3211601) (lf 30238247673863) (lf 30238247673863)) (node (lf 103916399583387) (lf 9150593952646429409308) (lf 103916399583387) (lf 103916399583387)) (node (lf 16309182611) (lf 1135019264605814860) (lf 16309182611) (lf 16309182611)) (lf 16846348531)) (node (node (lf 122608365592727) (lf 734173610343907344) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638307647519) (lf 7084369473998944649260) (lf 34638307647519) (lf 34638307647519)) (lf 778333) (lf 141303956299961))) (node (node (node (lf 73733) (lf 70926889590881) (lf 73733) (lf 73733)) (node (lf 10994736881380318601226) (lf 6715389541134645952528) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 127008023060679) (lf 7896026217641687826484) (lf 127008023060679) (lf 127008023060679)) (lf 9445746397715736690848)) (node (node (lf 113810124955787) (lf 3408153) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171301) (lf 9371909838938003128336) (lf 7852171301) (lf 7852171301)) (node (lf 13893165199) (lf 8265060184905422045248) (lf 13893165199) (lf 13893165199)) (lf 62129722712109)) (node (node (lf 963857191810515078) (lf 3375457) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95507501207548606221221916) (lf 7527082316872943042590) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 122610110881943) (lf 1144027563506401358) (lf 122610110881943) (lf 122610110881943)) (lf 139104933028021)) (node (node (lf 18143888220177) (lf 900814494413422636) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117047) (lf 8265006130714777223212) (lf 140200686117047) (lf 140200686117047)) (lf 1663131) (lf 16980598971))) (node (node (node (lf 9731907719) (lf 141304359002337) (lf 9731907719) (lf 9731907719)) (node (lf 103915460059301) (lf 8264925050528321617936) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512009) (lf 9150449851752004452406) (lf 13490512009) (lf 13490512009)) (lf 1990887)) (node (node (lf 5436088337) (lf 3326251) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 918833285130780696) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192781) (lf 9298122889031309770816) (lf 62128917192781) (lf 62128917192781)) (lf 139104127393965)) (node (node (lf 12550627475) (lf 3260781) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138589) (lf 864777997390446622) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076798001593970114710) (lf 1117015860944175200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113039213253971785714155574)) (node (node (lf 106113677893777) (lf 1008911880586788928) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371806279240076607646) (lf 8265105209906579554348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510338127) (lf 139105067245757))) (node (node (node (lf 3020038149) (lf 3187075) (lf 3020038149) (lf 3020038149)) (node (lf 11879702671) (lf 7527136352371890192400) (lf 11879702671) (lf 11879702671)) (node (lf 15772278987) (lf 9371909859828724056118) (lf 15772278987) (lf 15772278987)) (lf 7047274567)) (node (node (lf 188435) (lf 3326271) (lf 188435) (lf 188435)) (node (lf 12953526455) (lf 138546787516440) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573321) (lf 9298086864632337252424) (lf 123709085573321) (lf 123709085573321)) (lf 139653681889454)) (node (node (lf 34636831121423) (lf 3252619) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 1008893185466564638) (lf 35738356244535) (lf 35738356244535)) (node (lf 48933972287513) (lf 1769560) (lf 48933972287513) (lf 48933972287513)) (lf 9372063017957968363702)) (node (node (lf 1026919682631049378) (lf 1135043456478969976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744801) (lf 837765193840148526) (lf 141300197744801) (lf 141300197744801)) (lf 14966972575) (lf 9445872510601273245884)))) (node (node (node (node (lf 90119) (lf 2105473) (lf 90119) (lf 90119)) (node (lf 1450121) (lf 7379409277394614468624) (lf 1450121) (lf 1450121)) (node (lf 47834058006599) (lf 963865985285799982) (lf 47834058006599) (lf 47834058006599)) (lf 141302345474265)) (node (node (lf 81605370723245044590043146) (lf 3293455) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879686289) (lf 8265069165716397735952) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423038629232654) (lf 1008908578629353530) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7315742763)) (node (node (lf 84023517438318590189256710) (lf 3227987) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004373065261226) (lf 7084324430306089467934) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1531274456747122770) (lf 1117005965339295822) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 68727597867093)) (node (node (lf 8191210140627843104918) (lf 963849490866397200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1827037) (lf 136905641107641))) (node (node (node (lf 4764917767) (lf 70926889394241) (lf 4764917767) (lf 4764917767)) (node (lf 102816082649227) (lf 7527046280379342618640) (lf 102816082649227) (lf 102816082649227)) (node (lf 1035945575865450695) (lf 918833285667848244) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 942181)) (node (node (lf 113811198828687) (lf 3178785) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 9371954874934276915216) (lf 16443220149) (lf 16443220149)) (node (lf 53331750412365) (lf 9371864829330008408128) (lf 53331750412365) (lf 53331750412365)) (lf 68727060930605)) (node (node (lf 48930482233367) (lf 3514795) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714816837451367415836) (lf 8264961087021922041886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 135804116164807) (lf 1008923970718318676) (lf 135804116164807) (lf 135804116164807)) (lf 1117027414004498612)) (node (node (lf 53328528744465) (lf 1008901984982138926) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309487) (lf 9371810775139363586092) (lf 105015911309487) (lf 105015911309487)) (lf 6510321741) (lf 9372081034555501134010))) (node (node (node (lf 1138699) (lf 141304358772929) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 7896017190651223769104) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14564335817) (lf 7896125297933001785398) (lf 14564335817) (lf 14564335817)) (lf 1990819)) (node (node (lf 97317584773263) (lf 3277107) (lf 97317584773263) (lf 97317584773263)) (node (lf 855785096552431766) (lf 963875879145439256) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53331750363153) (lf 9298167925027583557696) (lf 53331750363153) (lf 53331750363153)) (lf 1135037413930401964)) (node (node (lf 2214830107) (lf 3375473) (lf 2214830107) (lf 2214830107)) (node (lf 139101174472861) (lf 8265042151815214858270) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526426882133) (lf 9372063005305799114848) (lf 66526426882133) (lf 66526426882133)) (lf 136905775538359)) (node (node (lf 864779649745649808) (lf 1008919577168183374) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862583841) (lf 9298167914032467279916) (lf 70922862583841) (lf 70922862583841)) (lf 8523604055) (lf 141304224719037))) (node (node (node (lf 3020136453) (lf 3260675) (lf 3020136453) (lf 3020136453)) (node (lf 12819226795) (lf 864770300809052176) (lf 12819226795) (lf 12819226795)) (node (lf 7315529805) (lf 9371954895824997842998) (lf 7315529805) (lf 7315529805)) (lf 1908967)) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 7084324429206577840156) (lf 16711688377) (lf 16711688377)) (node (lf 114912724066449) (lf 9371954905720602493000) (lf 114912724066449) (lf 114912724066449)) (lf 62129722695761)) (node (node (lf 88521357615247) (lf 3375481) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211759) (lf 1116979577060458526) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426767385) (lf 2097280) (lf 66526426767385) (lf 66526426767385)) (lf 9372058511608756486326)) (node (node (lf 12282290311) (lf 927820693310210064) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695649) (lf 9150422825756193669166) (lf 141300197695649) (lf 141300197695649)) (lf 53332690018385) (lf 14093889002893577273406)))) (node (node (node (node (lf 9518817189505810874372) (lf 70927023841345) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1908873) (lf 7895918111459421437968) (lf 1908873) (lf 1908873)) (node (lf 98531217821735768226848834) (lf 9371954891426951331886) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 141302345441489)) (node (node (lf 113809185431691) (lf 3522833) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378133375436881938) (lf 9371873810140984098832) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 114912858267791) (lf 1135009369001164858) (lf 114912858267791) (lf 114912858267791)) (lf 15906726059)) (node (node (lf 84023517546408279781031942) (lf 3178841) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 9371720695450234617886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 48934106488855) (lf 9298122896727891165262) (lf 48934106488855) (lf 48934106488855)) (lf 112434676557187077582389332)) (node (node (lf 1318945) (lf 117653516083224) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 9150422824656682041388) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1810587) (lf 9187586568371679461560))) (node (node (node (lf 10134610055) (lf 70926084087873) (lf 10134610055) (lf 10134610055)) (node (lf 8633913991695749628042) (lf 8264916043329066860560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035945575865442438) (lf 8265105214304626065460) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 942187)) (node (node (lf 7600842271574581174410) (lf 3260711) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4228309015) (lf 9298275985030361579536) (lf 4228309015) (lf 4228309015)) (node (lf 62127843434569) (lf 927847083871420480) (lf 62127843434569) (lf 62127843434569)) (lf 110016382146554406048989228)) (node (node (lf 10330573028833030774792) (lf 3228003) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 139101174472891) (lf 8264979101420431556638) (lf 139101174472891) (lf 139101174472891)) (node (lf 122609976533143) (lf 9150593984532266614870) (lf 122609976533143) (lf 122609976533143)) (lf 69827109511255)) (node (node (lf 87046201075363972919787536) (lf 963870386754863158) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551833775) (lf 7896125292435443646508) (lf 140200551833775) (lf 140200551833775)) (lf 15101305037) (lf 70926889558077))) (node (node (node (lf 10403045515) (lf 141303956119745) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674276) (lf 8264961079325340647440) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564270217) (lf 927841586313281590) (lf 14564270217) (lf 14564270217)) (lf 15906709733)) (node (node (lf 114910844690577) (lf 3195197) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653869361651826838) (lf 1008919572671741976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553310987325458780586000) (lf 1144019866925006912) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 15772278959)) (node (node (lf 12684894365) (lf 3195253) (lf 12684894365) (lf 12684894365)) (node (lf 139100905906333) (lf 9371864810638310735902) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332287348761) (lf 1163278) (lf 53332287348761) (lf 53332287348761)) (lf 136905775440087)) (node (node (lf 1008911880453079184) (lf 1008923975214694486) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96718788228421268019740704) (lf 9372062976718496792620) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15101321431) (lf 139104664527037))) (node (node (node (lf 9887797121271134814218) (lf 3326211) (lf 9887797121271134814218) (lf 9887797121271134814218)) (node (lf 12819226767) (lf 7896107262643771342864) (lf 12819226767) (lf 12819226767)) (node (lf 14832771277) (lf 9298276005921082507318) (lf 14832771277) (lf 14832771277)) (lf 1892551)) (node (node (lf 1278098) (lf 3227975) (lf 1278098) (lf 1278098)) (node (lf 34638710399019) (lf 783712104586002460) (lf 34638710399019) (lf 34638710399019)) (node (lf 941365585509941392) (lf 8265069198701746569292) (lf 941365585509941392) (lf 941365585509941392)) (lf 13577380161131920359472)) (node (node (lf 122606352326807) (lf 3219847) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956079) (lf 6862972516317008347180) (lf 69823350956079) (lf 69823350956079)) (lf 136904298930391) (lf 70926621139033)) (node (node (lf 860217) (lf 1116971880478343184) (lf 860217) (lf 860217)) (node (lf 9445602264933595480224) (lf 7600923345159537033262) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70925010214945) (lf 141304358985919)))) (node (node (node (node (lf 1204363) (lf 70927023743073) (lf 1204363) (lf 1204363)) (node (lf 10994520702001000833034) (lf 9297870661063897497616) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 98531217821735768159698950) (lf 9298276001523035996206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9445746397716005191888)) (node (node (lf 96217938927759) (lf 3277079) (lf 96217938927759) (lf 96217938927759)) (node (lf 1378164162030911506) (lf 8265105194513416765456) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 113813078204559) (lf 900825486107148352) (lf 113813078204559) (lf 113813078204559)) (lf 16846250155)) (node (node (lf 118208171532423) (lf 3342681) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723570860085) (lf 7600842271570151194654) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441748167) (lf 9298167932724164952142) (lf 119311441748167) (lf 119311441748167)) (lf 139104933028083)) (node (node (lf 35736342749209) (lf 1008895937332641822) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405471) (lf 7527136367765052981292) (lf 106115691405471) (lf 106115691405471)) (lf 1826971) (lf 8523833403))) (node (node (node (lf 13356032135) (lf 116061638510497148122693696) (lf 13356032135) (lf 13356032135)) (node (lf 7315234859) (lf 9371720687753653223440) (lf 7315234859) (lf 7315234859)) (node (lf 12101532535098593320968) (lf 8264979114614571089974) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1925349)) (node (node (lf 2214731791) (lf 3195179) (lf 2214731791) (lf 2214731791)) (node (lf 65425170161687) (lf 1008893184392282136) (lf 65425170161687) (lf 65425170161687)) (node (lf 62127843434513) (lf 1135012667535818816) (lf 62127843434513) (lf 62127843434513)) (lf 139104127639757)) (node (node (lf 10537361547) (lf 3457383) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 7600923336363444011038) (lf 103916399599773) (lf 103916399599773)) (node (lf 8191327264458147414166) (lf 1144031961552912470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 113039213253971786519593046)) (node (node (lf 123705863954589) (lf 1008908582051905594) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751548590) (lf 9371864818334892130348) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14832738461) (lf 141304224768245))) (node (node (node (lf 13624500363) (lf 1157564759124213952) (lf 13624500363) (lf 13624500363)) (node (lf 105015240155307) (lf 7896044212248988041232) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 8265105215404137693238) (lf 5302231115) (lf 5302231115)) (lf 15906676901)) (node (node (lf 936845490254913678) (lf 3162431) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825639449) (lf 117655261069336) (lf 3825639449) (lf 3825639449)) (node (lf 101553901350691461164236816) (lf 918844282663174216) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114456239)) (node (node (lf 990895282853224602) (lf 3342709) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401632412) (lf 9298086841542593069086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332287332425) (lf 1540156) (lf 53332287332425) (lf 53332287332425)) (lf 140204310421687)) (node (node (lf 1400995) (lf 1117015863829921888) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 9297978763947629002798) (lf 106115691421857) (lf 106115691421857)) (lf 14967038159) (lf 9445872513900345131196))) (node (node (node (lf 25839664226315) (lf 3244301) (lf 25839664226315) (lf 25839664226315)) (node (lf 4362477613) (lf 9371846788543219826704) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815690) (lf 8265006138411358617658) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8121098345)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 8254906427) (lf 7896044218846057807900) (lf 8254906427) (lf 8254906427)) (node (lf 5839167571) (lf 9150548943038434689100) (lf 5839167571) (lf 5839167571)) (lf 974963)) (node (node (lf 87421577519247) (lf 3473791) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 783720900679024684) (lf 69823216705591) (lf 69823216705591)) (lf 136354476007638) (lf 141303956300021)) (node (node (lf 1515687) (lf 7895909104260166680592) (lf 1515687) (lf 1515687)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (lf 106390194929471083827036192) (lf 17249067199))))) (node (node (node (node (node (lf 90117) (lf 17114783967) (lf 90117) (lf 90117)) (node (lf 1351817) (lf 6715326490739862650896) (lf 1351817) (lf 1351817)) (node (lf 1867976) (lf 8265069182209072152622) (lf 1867976) (lf 1867976)) (lf 141302345490641)) (node (node (lf 81604190059559036492267526) (lf 3211535) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460911) (lf 9298077826646756917264) (lf 12953460911) (lf 12953460911)) (node (lf 43435743043599) (lf 8265060181606887161914) (lf 43435743043599) (lf 43435743043599)) (lf 16712016073)) (node (node (lf 47832447000599) (lf 3260753) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393259) (lf 9372062967922403770396) (lf 138001394393259) (lf 138001394393259)) (node (lf 133055269986450) (lf 9298276018015710412876) (lf 133055269986450) (lf 133055269986450)) (lf 16577880275)) (node (node (lf 122608365592719) (lf 783715955024183312) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672815) (lf 7896026213243641315372) (lf 69823216672815) (lf 69823216672815)) (lf 761931) (lf 136905775456473))) (node (node (node (lf 1105927) (lf 70926889590849) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 6862963493724590800912) (lf 102816082665643) (lf 102816082665643)) (node (lf 118210990497927) (lf 8264961099116549947444) (lf 118210990497927) (lf 118210990497927)) (lf 9445746396616225063072)) (node (node (lf 113811198697611) (lf 3424537) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685090997) (lf 1008885488885170192) (lf 12685090997) (lf 12685090997)) (node (lf 14966972559) (lf 918839884616663104) (lf 14966972559) (lf 14966972559)) (lf 68726792478797)) (node (node (lf 963870386419851410) (lf 3440993) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95509714830349899919687724) (lf 7527091324072197799966) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 135804250415303) (lf 9298276019115222040654) (lf 135804250415303) (lf 135804250415303)) (lf 1135043461982863588)) (node (node (lf 53328528777241) (lf 1008900885470511148) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691307167) (lf 864785693971841068) (lf 106115691307167) (lf 106115691307167)) (lf 2056347) (lf 17114816755))) (node (node (node (lf 13490004103) (lf 141304359002305) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884139) (lf 783705507516235792) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013063) (lf 9298023804341949300790) (lf 119311039013063) (lf 119311039013063)) (lf 1892515)) (node (node (lf 82209907429036952849072136) (lf 3162419) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 100061195714584) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395921) (lf 9371909865326282195008) (lf 53331750395921) (lf 53331750395921)) (lf 1135037413930598604)) (node (node (lf 12550627467) (lf 3309933) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472885) (lf 9150449838557864919070) (lf 139101174472885) (lf 139101174472885)) (node (lf 1777753) (lf 1135030259722092640) (lf 1777753) (lf 1777753)) (lf 113039213249465437307715638)) (node (node (lf 123705863938193) (lf 1135012670153392192) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 963864885774172204) (lf 1581121) (lf 1581121)) (lf 8523620447) (lf 139105067180221))) (node (node (node (lf 5167521797) (lf 3195139) (lf 5167521797) (lf 5167521797)) (node (lf 105015105904807) (lf 7600923328666862616592) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 1008906379606097974) (lf 13893197963) (lf 13893197963)) (lf 7986798663)) (node (node (lf 1237139) (lf 3350935) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 6420178592157042720796) (lf 16711622839) (lf 16711622839)) (node (lf 114912858284177) (lf 1008916275210747976) (lf 114912858284177) (lf 114912858284177)) (lf 139653413453998)) (node (node (lf 34636696838159) (lf 3277175) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244527) (lf 9150593953745941037086) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426865689) (lf 1933420) (lf 66526426865689) (lf 66526426865689)) (lf 9372063017957968232630)) (node (node (lf 10847144912193109417990) (lf 711647907975200784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197728441) (lf 7896044228741662457902) (lf 141300197728441) (lf 141300197728441)) (lf 17114587295) (lf 2089087)))) (node (node (node (node (lf 155655) (lf 70927023841401) (lf 155655) (lf 155655)) (node (lf 1908913) (lf 7526983229984559317008) (lf 1908913) (lf 1908913)) (node (lf 56630151028807) (lf 1008901981559586862) (lf 56630151028807) (lf 56630151028807)) (lf 123709890961569)) (node (node (lf 81605370723245044590043142) (lf 3326223) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953460881) (lf 927820695592353808) (lf 12953460881) (lf 12953460881)) (node (lf 14027448523) (lf 9150593969139103825978) (lf 14027448523) (lf 14027448523)) (lf 1941739)) (node (node (lf 84023517546408279848181778) (lf 3391829) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1126004373065261210) (lf 8264916051025648255006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12544308438262711230546) (lf 8265105228598277226574) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 68727597867061)) (node (node (lf 8191210140627843104910) (lf 1008895936393117712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891438) (lf 7896044227642150830124) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1810643) (lf 9445854497302812360920))) (node (node (node (lf 9597689991) (lf 70926621089889) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 7600833256674315042832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 963883583378350214) (lf 9298077846437966217268) (lf 963883583378350214) (lf 963883583378350214)) (lf 827459)) (node (node (lf 6420178585566483398790) (lf 3244321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443154597) (lf 1116971880479064080) (lf 16443154597) (lf 16443154597)) (node (lf 62127843434573) (lf 927847081992372288) (lf 62127843434573) (lf 62127843434573)) (lf 62129722466349)) (node (node (lf 10330573028833030774806) (lf 3539297) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115557187765) (lf 819742001116659742) (lf 106115557187765) (lf 106115557187765)) (node (lf 118211661586583) (lf 117655261069396) (lf 118211661586583) (lf 118211661586583)) (lf 1135041812513980596)) (node (node (lf 53330676293657) (lf 95668451278894) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309471) (lf 8265042159511796252716) (lf 105015911309471) (lf 105015911309471)) (lf 8389402717) (lf 2072701))) (node (node (node (lf 122891) (lf 141304224751841) (lf 122891) (lf 122891)) (node (lf 8707709976289488486564) (lf 8264952072126085890064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 918834387058524214) (lf 15638077641) (lf 15638077641)) (lf 1089999768121016482)) (node (node (lf 114909770817679) (lf 3309875) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974287311014) (lf 1008911876090232856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 62127843385361) (lf 9371954901322555981888) (lf 62127843385361) (lf 62127843385361)) (lf 1135037413527748780)) (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (node (lf 103915996946589) (lf 900806794409476126) (lf 103915996946589) (lf 103915996946589)) (node (lf 48934106603545) (lf 9372081019704308629600) (lf 48934106603545) (lf 48934106603545)) (lf 140204444672231)) (node (node (lf 1008894837821505680) (lf 1117005968225271886) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 70922862567457) (lf 1116987273641852972) (lf 70922862567457) (lf 70922862567457)) (lf 8523604047) (lf 141304224653501))) (node (node (node (lf 9887652997286160580612) (lf 3285391) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 11745452175) (lf 9298023783451228373008) (lf 11745452175) (lf 11745452175)) (node (lf 14027432139) (lf 1116992771199991862) (lf 14027432139) (lf 14027432139)) (lf 16577798375)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 9371720694350722990108) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709085556881) (lf 1135017065582559304) (lf 123709085556881) (lf 123709085556881)) (lf 70926084186193)) (node (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211743) (lf 1134993975838375966) (lf 35738356211743) (lf 35738356211743)) (lf 103972048137830297584173128) (lf 2039929)) (node (node (lf 8486322024707295297670) (lf 79170474541072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7121298999747529801888) (lf 9297996778346138517550) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70925010280529) (lf 14093889002893308837950)))) (node (node (node (node (lf 1138823) (lf 70927023808625) (lf 1138823) (lf 1138823)) (node (lf 8560118009300832780424) (lf 8264852992934283558928) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 98530627489893313900199942) (lf 1116988373153480750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 123709622460577)) (node (node (lf 87420906365063) (lf 3162391) (lf 87420906365063) (lf 87420906365063)) (node (lf 1378164162030911540) (lf 963849490866536464) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14966989007) (lf 1144016568390123578) (lf 14966989007) (lf 14966989007)) (lf 2056427)) (node (node (lf 100615985488019) (lf 3211609) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 6715398556030482104350) (lf 1548349) (lf 1548349)) (node (lf 65426915254295) (lf 9371909873022863589454) (lf 65426915254295) (lf 65426915254295)) (lf 112434676557187077582389300)) (node (node (lf 18144022470681) (lf 123156241842200) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251522628260181950494) (lf 9297996777246626889772) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1827027) (lf 9445854497302006923448))) (node (node (node (lf 13355835527) (lf 116061638510497148659695712) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 774698308261478416) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 963869283820683316) (lf 1646665) (lf 1646665)) (lf 876611)) (node (node (lf 7600842271574581174406) (lf 3424553) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7986470967) (lf 9372062961325334003728) (lf 7986470967) (lf 7986470967)) (node (lf 44535523123217) (lf 9150512907644345892928) (lf 44535523123217) (lf 44535523123217)) (lf 110016824881924623630434348)) (node (node (lf 2080612379) (lf 3260771) (lf 2080612379) (lf 2080612379)) (node (lf 103916399665325) (lf 837756399626174494) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653068439) (lf 9298167937122211463254) (lf 135804653068439) (lf 135804653068439)) (lf 69827109511223)) (node (node (lf 87046201075363972785569808) (lf 963870381587324982) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 140200551833759) (lf 8265060173910305767468) (lf 140200551833759) (lf 140200551833759)) (lf 16980386013) (lf 70926889492541))) (node (node (node (lf 11476787339) (lf 1157564759124410592) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965025444) (lf 9150404794865009737744) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107668971721) (lf 9150512902146787754038) (lf 128107668971721) (lf 128107668971721)) (lf 1908965)) (node (node (lf 792721505079378056) (lf 3244349) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1107989974220062870) (lf 113257214492696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 101553901283135817486237712) (lf 9298276011418640646208) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114652879)) (node (node (lf 14832378013) (lf 3228021) (lf 14832378013) (lf 14832378013)) (node (lf 7084401006900703232156) (lf 7896134291938117009438) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426882121) (lf 1228822) (lf 66526426882121) (lf 66526426882121)) (lf 136905775440055)) (node (node (lf 1008911880453062800) (lf 1008923970718318659) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96718788228420168508112928) (lf 7600878309163263246382) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 15101321423) (lf 139104664395965))) (node (node (node (lf 9887797121271134765060) (lf 3350935) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 7010555477762724118670) (lf 8265042144118633463824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906513101) (lf 9372062982216054931510) (lf 15906513101) (lf 15906513101)) (lf 1892519)) (node (node (lf 1474706) (lf 3260743) (lf 1474706) (lf 1474706)) (node (lf 4094124075) (lf 9371729701549977747484) (lf 4094124075) (lf 4094124075)) (node (lf 1008921229322190992) (lf 927853680941187148) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1990771)) (node (node (lf 105014166282383) (lf 3416479) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 7084333445201925619756) (lf 69823350956063) (lf 69823350956063)) (lf 136903762043081) (lf 70926621122649)) (node (node (lf 89464347826477860477239304) (lf 1134986279256260624) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9445602264933327044768) (lf 8265006131814288850990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 106390194929471084095537232) (lf 17249067255)))) (node (node (node (node (lf 1335435) (lf 70927023743041) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318609451) (lf 9371657637358869921808) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 118211393167559) (lf 9372062977818008420398) (lf 118211393167559) (lf 118211393167559)) (lf 8302034753247350751392)) (node (node (lf 113810124972175) (lf 3293463) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 963849492611383312) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 9298059838636526469184) (lf 13893197967) (lf 13893197967)) (lf 1941613)) (node (node (lf 118209782210711) (lf 3440987) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738221977645) (lf 783713204097630238) (lf 35738221977645) (lf 35738221977645)) (node (lf 135804250415315) (lf 9371954909019137376334) (lf 135804250415315) (lf 135804250415315)) (lf 136905641320629)) (node (node (lf 53328528793625) (lf 837764099630121004) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117051) (lf 7600923344060025405484) (lf 140200686117051) (lf 140200686117051)) (lf 1728715) (lf 17114833147))) (node (node (node (lf 7305658333200028598407) (lf 116061638510494949099438144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 6862972500923845558288) (lf 7315365933) (lf 7315365933)) (node (lf 14027399367) (lf 837769593765707830) (lf 14027399367) (lf 14027399367)) (lf 1990885)) (node (node (lf 3288473615) (lf 3244331) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091735) (lf 1134993975837704216) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (lf 130307900154029)) (node (node (lf 12550643867) (lf 3178861) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 864777995511398430) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076798002144061571222) (lf 9298276023513268551766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 113039213253971786519593014)) (node (node (lf 106113677910161) (lf 102265521045562) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 8265069181109560524844) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16980353181) (lf 141304224768237))) (node (node (node (lf 909820593553129611) (lf 1157564758855778496) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 97318524510351) (lf 8264979093723850162192) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 963870383332311094) (lf 13893214411) (lf 13893214411)) (lf 2007269)) (node (node (lf 7674638256168252850312) (lf 3211583) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4362543129) (lf 123152819290136) (lf 4362543129) (lf 4362543129)) (node (lf 114912858317001) (lf 9150503904843137646664) (lf 114912858317001) (lf 114912858317001)) (lf 139653682086094)) (node (node (lf 1302559) (lf 3162487) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8265105202209998159902) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66526963769429) (lf 1556542) (lf 66526963769429) (lf 66526963769429)) (lf 135805995245751)) (node (node (lf 12148121765) (lf 1135030262339436640) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744829) (lf 7084387489496965791790) (lf 141300197744829) (lf 141300197744829)) (lf 17114587351) (lf 9445872513900345000124))) (node (node (node (lf 25840603766799) (lf 3260685) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 7896125277042280857616) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 864793390553235514) (lf 1695823) (lf 1695823)) (lf 7584161865)) (node (node (lf 30238247673875) (lf 3359055) (lf 30238247673875) (lf 30238247673875)) (node (lf 105016045559979) (lf 9298023790048298139676) (lf 105016045559979) (lf 105016045559979)) (node (lf 102158438002440724053245970) (lf 1008918474234003532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577896691)) (node (node (lf 105014032031895) (lf 3178881) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 9297942734051098345516) (lf 34638576082975) (lf 34638576082975)) (lf 136354006221000) (lf 136905775554777)) (node (node (lf 1368201) (lf 8264843985735028801552) (lf 1368201) (lf 1368201)) (node (lf 15369609417) (lf 9371810776238875213870) (lf 15369609417) (lf 15369609417)) (lf 106390194929469984315408416) (lf 141304358756543))))) (node (node (node (node (node (lf 155653) (lf 17114783935) (lf 155653) (lf 155653)) (node (lf 1908901) (lf 6862900443329807499280) (lf 1908901) (lf 1908901)) (node (lf 1867980) (lf 9150512897748741242926) (lf 1867980) (lf 1867980)) (lf 123710025113761)) (node (node (lf 81605370651179753903570950) (lf 3244303) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702673) (lf 927820693713305616) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 9298077849736501100602) (lf 52232104501263) (lf 52232104501263)) (lf 1117020816129425608)) (node (node (lf 47832447049751) (lf 3293521) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610987) (lf 6420241643651337650206) (lf 138001528610987) (lf 138001528610987)) (node (lf 64327403610195) (lf 9372062994310682837068) (lf 64327403610195) (lf 64327403610195)) (lf 1126035163149394130)) (node (node (lf 7010483411371519295630) (lf 79170474893328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672799) (lf 8264961094718503436332) (lf 69823216672799) (lf 69823216672799)) (lf 1007709) (lf 136905775325369))) (node (node (node (lf 1543626759) (lf 70926889525345) (lf 1543626759) (lf 1543626759)) (node (lf 96218878664843) (lf 7084324422609508073488) (lf 96218878664843) (lf 96218878664843)) (node (lf 127008023109831) (lf 9297978767246163886132) (lf 127008023109831) (lf 127008023109831)) (lf 843877)) (node (node (lf 96217938911367) (lf 3522841) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187381) (lf 9150593946049359642640) (lf 16443187381) (lf 16443187381)) (node (lf 8191291231262545068174) (lf 9150503900445091135552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68726792478765)) (node (node (lf 963870385950048390) (lf 3473761) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919687708) (lf 7600878300367170224158) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 119311441649815) (lf 9372062995410194464846) (lf 119311441649815) (lf 119311441649815)) (lf 9298276040563618513076)) (node (node (lf 53328528777233) (lf 837765199141748782) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200686117039) (lf 9150449846254446313516) (lf 140200686117039) (lf 140200686117039)) (lf 9224371956932425629850) (lf 17114816699))) (node (node (node (lf 13490069641) (lf 141304358969569) (lf 13490069641) (lf 13490069641)) (node (lf 130304812916909) (lf 9150368766067990708240) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906183) (lf 9371810780636921724982) (lf 128107668906183) (lf 128107668906183)) (lf 1990891)) (node (node (lf 88520417992841) (lf 3195187) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505322647) (lf 963870381587218456) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843418129) (lf 1008911877164236864) (lf 62127843418129) (lf 62127843418129)) (lf 1135037413930598572)) (node (node (lf 6862900449933387776138) (lf 3342701) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 9298023791147809767454) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332287348821) (lf 1144037459111051360) (lf 53332287348821) (lf 53332287348821)) (lf 140204444672243)) (node (node (lf 123708011454621) (lf 1008916278633300040) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356260897) (lf 1008900882047959084) (lf 35738356260897) (lf 35738356260897)) (lf 6510338079) (lf 141304224719085))) (node (node (node (lf 3020136465) (lf 3219847) (lf 3020136465) (lf 3020136465)) (node (lf 11745452199) (lf 7896071233846752313360) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576194228362) (lf 9150593966940080570422) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 6912794663)) (node (node (lf 1269907) (lf 3375425) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 7084261378811794538524) (lf 12953526453) (lf 12953526453)) (node (lf 123709085573265) (lf 9150593976835685220424) (lf 123709085573265) (lf 123709085573265)) (lf 1144042963649282222)) (node (node (lf 86441664234464075638292494) (lf 3309943) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35738356244511) (lf 9298167906335885885470) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287234073) (lf 1998964) (lf 53332287234073) (lf 53332287234073)) (lf 9150697582724241866934)) (node (node (lf 12282355879) (lf 774698303697911824) (lf 12282355879) (lf 12282355879)) (node (lf 106115557105825) (lf 8264979110216524578862) (lf 106115557105825) (lf 106115557105825)) (lf 9371954918370892693662) (lf 70927023792191)))) (node (node (node (node (lf 155659) (lf 70927023841393) (lf 155659) (lf 155659)) (node (lf 1515657) (lf 7600770206279531741200) (lf 1515657) (lf 1515657)) (node (lf 56630687899719) (lf 9150593962542034059310) (lf 56630687899719) (lf 56630687899719)) (lf 123709890896033)) (node (node (lf 81605370723245044522893318) (lf 3375377) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 864788446912544912) (lf 9150512881256066826256) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858300559) (lf 9298167921729048674362) (lf 114912858300559) (lf 114912858300559)) (lf 16846266603)) (node (node (lf 84023517546404981246148614) (lf 3490133) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 774706004842872862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1761367) (lf 963883577471844430) (lf 1761367) (lf 1761367)) (lf 66528305913909)) (node (node (lf 8191210140627843072142) (lf 89619862257680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856891422) (lf 8264979109117012951084) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1810635) (lf 9445854497302812360888))) (node (node (node (lf 10134560903) (lf 70926621089857) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 774698306382430224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035941177416278150) (lf 7896134304032744914996) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 876647)) (node (node (lf 7600770206283894702214) (lf 3277089) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520925860) (lf 1134986279256981520) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 44535523155985) (lf 7896134310629814681664) (lf 44535523155985) (lf 44535523155985)) (lf 110016824881924623630630988)) (node (node (lf 10330573028832560988168) (lf 3162467) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187757) (lf 9371765731446508404766) (lf 106115557187757) (lf 106115557187757)) (node (lf 135804116164759) (lf 138546787516500) (lf 135804116164759) (lf 135804116164759)) (lf 1135043461982748852)) (node (node (lf 87046200935750735069642768) (lf 1008905283517022260) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866551) (lf 900814490990870572) (lf 140200551866551) (lf 140200551866551)) (lf 8389369941) (lf 68727732084845))) (node (node (node (lf 352267) (lf 141304224751809) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 7527091316375616405520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027399305) (lf 7896134305132256542774) (lf 14027399305) (lf 14027399305)) (lf 1876069)) (node (node (lf 114910844559503) (lf 3326259) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 1135012667535654936) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 62128917192721) (lf 1116998268758130752) (lf 62128917192721) (lf 62128917192721)) (lf 17114685647)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971885) (lf 9298059819944828796958) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287348809) (lf 1135043453861691504) (lf 53332287348809) (lf 53332287348809)) (lf 140204444672215)) (node (node (lf 1008911880453079196) (lf 117653516222531) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 1135001672419770412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 6375989279) (lf 141304224522429))) (node (node (node (lf 9887797112474236436484) (lf 3293443) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 12819226791) (lf 9371810759746200797200) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 1135007169977909302) (lf 130306155323595) (lf 130306155323595)) (lf 15638257863)) (node (node (lf 12147990675) (lf 3162439) (lf 12147990675) (lf 12147990675)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 123709085524113) (lf 9372062992111659581512) (lf 123709085524113) (lf 123709085524113)) (lf 62129722499121)) (node (node (lf 88521357582479) (lf 3506553) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956087) (lf 1144001175227334686) (lf 69823350956087) (lf 69823350956087)) (lf 103972048137830297584074776) (lf 70926621139061)) (node (node (lf 466993) (lf 963849490866044944) (lf 466993) (lf 466993)) (node (lf 9445602264933595545776) (lf 7379562416274619760686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332287299617) (lf 141304358985975)))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 711647913478176784) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1135002771931398190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141302345441441)) (node (node (lf 96216999387271) (lf 3211543) (lf 96216999387271) (lf 96216999387271)) (node (lf 1378164161762459666) (lf 1008885487811330064) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 14027448463) (lf 7527172407557188288576) (lf 14027448463) (lf 14027448463)) (lf 1925323)) (node (node (lf 118209782145171) (lf 3227993) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738222026805) (lf 7084333437505344225310) (lf 35738222026805) (lf 35738222026805)) (node (lf 65426780905495) (lf 1008919573745631310) (lf 65426780905495) (lf 65426780905495)) (lf 112434528969722038816768052)) (node (node (lf 53328528793629) (lf 123151745310744) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691405495) (lf 9371783753541599313964) (lf 106115691405495) (lf 106115691405495)) (lf 1827019) (lf 9445854496202495295672))) (node (node (node (lf 11208417415) (lf 116061638510497148659695680) (lf 11208417415) (lf 11208417415)) (node (lf 4094009387) (lf 9150359758868735950864) (lf 4094009387) (lf 4094009387)) (node (lf 48933703852103) (lf 9298276004821570879540) (lf 48933703852103) (lf 48933703852103)) (lf 13060808272824844976194)) (node (node (lf 7600842271574514024582) (lf 3457321) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3691307031) (lf 1008892084880637976) (lf 3691307031) (lf 3691307031)) (node (lf 62128917192783) (lf 9298086860234290741312) (lf 62128917192783) (lf 62128917192783)) (lf 110016824868412175078228012)) (node (node (lf 10671595675) (lf 3309923) (lf 10671595675) (lf 10671595675)) (node (lf 103916399665309) (lf 9150422816960100646942) (lf 103916399665309) (lf 103916399665309)) (node (lf 135804116066455) (lf 9371954913417183887446) (lf 135804116066455) (lf 135804116066455)) (lf 66528440148023)) (node (node (lf 88521357631633) (lf 1008906383028650038) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551768223) (lf 918828889500385324) (lf 140200551768223) (lf 140200551768223)) (lf 15101304989) (lf 68727329366109))) (node (node (node (lf 13624270987) (lf 1157564759124410560) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 7084387473004291375120) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 963870381587464246) (lf 119311039013001) (lf 119311039013001)) (lf 16443613413)) (node (node (lf 936836693155233928) (lf 3277117) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543159) (lf 1117005965339246616) (lf 4362543159) (lf 4362543159)) (node (lf 101553901350691461298487312) (lf 9372062987713613070400) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114652847)) (node (node (lf 121508719763613) (lf 3277173) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 8265069173412979130398) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 48934106505241) (lf 1310752) (lf 48934106505241) (lf 48934106505241)) (lf 136905775308983)) (node (node (lf 1351843) (lf 117658683834454) (lf 1351843) (lf 1351843)) (node (lf 106115691421881) (lf 7896026214343152943150) (lf 106115691421881) (lf 106115691421881)) (lf 17114603743) (lf 139104127525053))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4362477615) (lf 900799097828081680) (lf 4362477615) (lf 4362477615)) (node (lf 130306960662733) (lf 9372080996614564446262) (lf 130306960662733) (lf 130306960662733)) (lf 16577781959)) (node (node (lf 12080873618) (lf 3293511) (lf 12080873618) (lf 12080873618)) (node (lf 4228341803) (lf 7896017197248293535772) (lf 4228341803) (lf 4228341803)) (node (lf 1008921229322158224) (lf 9150512914241415659596) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986913395)) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148527) (lf 7600842279266732589100) (lf 34638576148527) (lf 34638576148527)) (lf 136904298930377) (lf 113643749955258445145505848)) (node (node (lf 1368229) (lf 6346382602065745772560) (lf 1368229) (lf 1368229)) (node (lf 9445602263833815416992) (lf 864786793483468846) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 106389051217826615441096736) (lf 141304358953151)))) (node (node (node (node (lf 1335443) (lf 70927023611969) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616842) (lf 6420241635954756255760) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 127007486189767) (lf 7527091336166825705524) (lf 127007486189767) (lf 127007486189767)) (lf 9445746397716005191840)) (node (node (lf 113811198713999) (lf 3326231) (lf 113811198713999) (lf 113811198713999)) (node (lf 7852204085) (lf 9150548910053085855760) (lf 7852204085) (lf 7852204085)) (node (lf 14966972615) (lf 9371846814931498893376) (lf 14966972615) (lf 14966972615)) (lf 68727060930667)) (node (node (lf 118209782145159) (lf 3473755) (lf 118209782145159) (lf 118209782145159)) (node (lf 68723839311901) (lf 9150368773764572102686) (lf 68723839311901) (lf 68723839311901)) (node (lf 122610110881991) (lf 1117005965339525198) (lf 122610110881991) (lf 122610110881991)) (lf 139104664576181)) (node (node (lf 35736342749201) (lf 864785697394393132) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115691372719) (lf 864785692092792876) (lf 106115691372719) (lf 106115691372719)) (lf 2056403) (lf 16980599027))) (node (node (node (lf 1677860873) (lf 116061638501487749844697152) (lf 1677860873) (lf 1677860873)) (node (lf 103915728511147) (lf 7084333429808762830864) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 7896071254737473241142) (lf 14564270279) (lf 14564270279)) (lf 1876131)) (node (node (lf 5435957263) (lf 3260715) (lf 5435957263) (lf 5435957263)) (node (lf 135802505339063) (lf 864785690750451736) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843418185) (lf 963875880890449984) (lf 62127843418185) (lf 62127843418185)) (lf 139104127590605)) (node (node (lf 10671579275) (lf 3195245) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021021) (lf 7896071241543333707806) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076770979996205891734) (lf 9372062999808240975958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 113039213253971786519461942)) (node (node (lf 123705863954577) (lf 918839888039215168) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751483038) (lf 927836088755142700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1135030266232406172) (lf 141304224768189))) (node (node (node (lf 1946296331) (lf 1157563659344150720) (lf 1946296331) (lf 1946296331)) (node (lf 11879702699) (lf 837748703044780048) (lf 11879702699) (lf 11879702699)) (node (lf 15772262603) (lf 9150548930943806783542) (lf 15772262603) (lf 15772262603)) (lf 1876133)) (node (node (lf 936845490254913672) (lf 3244351) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8120639513) (lf 1135030259721961496) (lf 8120639513) (lf 8120639513)) (node (lf 123709085573325) (lf 8265069196502723313736) (lf 123709085573325) (lf 123709085573325)) (lf 139653682086062)) (node (node (lf 18144022421519) (lf 3211639) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808193998979228) (lf 963857189192777758) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287332377) (lf 1622086) (lf 53332287332377) (lf 53332287332377)) (lf 140204310192311)) (node (node (lf 15369347237) (lf 1144037461594194016) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744825) (lf 7379535394676855488558) (lf 141300197744825) (lf 141300197744825)) (lf 14967038111) (lf 9445872513899808129212))) (node (node (node (lf 43432789811215) (lf 3293453) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583834161) (lf 8265060158517142978576) (lf 7583834161) (lf 7583834161)) (node (lf 44535523139655) (lf 9150449853951027707962) (lf 44535523139655) (lf 44535523139655)) (lf 15638257865)) (node (node (lf 30238650343447) (lf 3539279) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559963) (lf 9371810766343270563868) (lf 105016045559963) (lf 105016045559963)) (node (lf 16309215443) (lf 9150593979034708475980) (lf 16309215443) (lf 16309215443)) (lf 16846332147)) (node (node (lf 105014031999119) (lf 3211649) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 7084360466799689891884) (lf 69823216705583) (lf 69823216705583)) (lf 1117015867454570696) (lf 136905775554745)) (node (node (lf 1908903) (lf 6346391609265000529936) (lf 1908903) (lf 1908903)) (node (lf 15302492360) (lf 8265042160611307880494) (lf 15302492360) (lf 15302492360)) (lf 123710025179345) (lf 17114816759))))) (node (node (node (node (node (lf 548869) (lf 9445881521099733975230) (lf 548869) (lf 548869)) (node (lf 1515697) (lf 7084261372214724771856) (lf 1515697) (lf 1515697)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (lf 123709890961617)) (node (node (lf 81605370723237347941498886) (lf 3260687) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12953460909) (lf 7896134284241535614992) (lf 12953460909) (lf 12953460909)) (node (lf 12322848423588720623630) (lf 8265069188806141919290) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 1925227)) (node (node (lf 84022336846697872777953286) (lf 3342673) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844155546) (lf 6862963501421172195358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 64327672078421) (lf 963883575726997582) (lf 64327672078421) (lf 64327672078421)) (lf 2007157)) (node (node (lf 8191075032088930599054) (lf 963859940119330832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216607263) (lf 819749697698054188) (lf 69823216607263) (lf 69823216607263)) (lf 104576584825608356753915930) (lf 141303956283609))) (node (node (node (lf 4764852231) (lf 70926889525313) (lf 4764852231) (lf 4764852231)) (node (lf 129205167038635) (lf 7379472327789397770256) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211393151111) (lf 8264979113515059462196) (lf 118211393151111) (lf 118211393151111)) (lf 876645)) (node (node (lf 113810124955783) (lf 3522847) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 9298167898639304491024) (lf 12685058213) (lf 12685058213)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (lf 68727060930637)) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919622172) (lf 7896026205547059920926) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 135804250415255) (lf 9372081009808703979598) (lf 135804250415255) (lf 135804250415255)) (lf 1135043461982863540)) (node (node (lf 35736342700049) (lf 864786796906020910) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117023) (lf 9298023798844391161900) (lf 140200686117023) (lf 140200686117023)) (lf 6510321749) (lf 16846315707))) (node (node (node (lf 109960827576454) (lf 141304358969537) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304812884133) (lf 9371729694952907980816) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 8265042165009354391606) (lf 119310502125705) (lf 119310502125705)) (lf 1925283)) (node (node (lf 114908697059465) (lf 3227955) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 1008906378532012056) (lf 135801968320663) (lf 135801968320663)) (node (lf 62128917192777) (lf 9150593972437638709312) (lf 62128917192777) (lf 62128917192777)) (lf 1067481769849749676)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 9371810767442782191646) (lf 139101174472877) (lf 139101174472877)) (node (lf 48934106603593) (lf 9298276029010826690656) (lf 48934106603593) (lf 48934106603593)) (lf 136905775538391)) (node (node (lf 123708011454609) (lf 963883580894396494) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862583869) (lf 9150593961442522431532) (lf 70922862583869) (lf 70922862583869)) (lf 6376054863) (lf 141304224719069))) (node (node (node (lf 5167620113) (lf 3252619) (lf 5167620113) (lf 5167620113)) (node (lf 105015105904783) (lf 8265006115321614434320) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (lf 13208400238713586106406)) (node (node (lf 1728659) (lf 3506497) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 123709085556937) (lf 9298167929425630068808) (lf 123709085556937) (lf 123709085556937)) (lf 70926084186217)) (node (node (lf 88521357615255) (lf 3342711) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823350956091) (lf 9371954882630858309662) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769369) (lf 2015350) (lf 66526963769369) (lf 66526963769369)) (lf 9372063017957162926262)) (node (node (lf 11745419399) (lf 918813493921251344) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 837765195719196718) (lf 141300197728417) (lf 141300197728417)) (lf 1843297) (lf 14093889002893577470014)))) (node (node (node (node (lf 548883) (lf 70927023841377) (lf 548883) (lf 548883)) (node (lf 1908921) (lf 711647911599128592) (lf 1908921) (lf 1908921)) (node (lf 56630687948871) (lf 9298167915131978907694) (lf 56630687948871) (lf 56630687948871)) (lf 141302345474209)) (node (node (lf 96216999387275) (lf 3457297) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873589) (lf 9298086833846011674640) (lf 3959873589) (lf 3959873589)) (node (lf 14027448519) (lf 9371954898024021098554) (lf 14027448519) (lf 14027448519)) (lf 15906726091)) (node (node (lf 84023517546408279848181766) (lf 3359063) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1126003273486385306) (lf 9297933719155262193694) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 65426915254343) (lf 9150548944137946316878) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 8191210140077751713934) (lf 100066497314840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856825886) (lf 837764096207568940) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056413) (lf 9445854497302812229816))) (node (node (node (lf 13355786375) (lf 70926620958785) (lf 13355786375) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 7895981161854204739600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035945575462789254) (lf 8265069185507607035956) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 942183)) (node (node (lf 7600842263877932630150) (lf 3326241) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1143993478645940240) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 8265069192104676802624) (lf 53331750412361) (lf 53331750412361)) (lf 110016824881924623630630956)) (node (node (lf 84628054252200188107210760) (lf 3195235) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187741) (lf 7084387480700872769566) (lf 106115557187741) (lf 106115557187741)) (node (lf 135804653068487) (lf 1008923971792142422) (lf 135804653068487) (lf 135804653068487)) (lf 2023543)) (node (node (lf 87046201075363972919820304) (lf 100066497560630) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015642808479) (lf 7600977387255553949740) (lf 105015642808479) (lf 105015642808479)) (lf 6241820701) (lf 70926889558125))) (node (node (node (lf 2885804043) (lf 141304224555201) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877965025450) (lf 7896026197850478526480) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15638143177) (lf 8265069186607118663734) (lf 15638143177) (lf 15638143177)) (lf 7852630117)) (node (node (lf 114909770817673) (lf 3178813) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986675685179542) (lf 963883575726948376) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 101553901350691461298487368) (lf 1135012667536048192) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 17114685615)) (node (node (lf 12684861595) (lf 3178869) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971869) (lf 9371846796239801221150) (lf 139100905971869) (lf 139100905971869)) (node (lf 66526963769431) (lf 1144050653250650224) (lf 66526963769431) (lf 66526963769431)) (lf 140204444672183)) (node (node (lf 8265006124671624773776) (lf 123156241842260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 9298276000423524368428) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8523603999) (lf 139104664527069))) (node (node (node (lf 9887797121270329458692) (lf 3318163) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 11745419407) (lf 7600959357463881646096) (lf 11745419407) (lf 11745419407)) (node (lf 15906480331) (lf 1144014369366868022) (lf 15906480331) (lf 15906480331)) (lf 2023655)) (node (node (lf 12080873618) (lf 3211591) (lf 12080873618) (lf 12080873618)) (node (lf 4228358203) (lf 7084333436405832597532) (lf 4228358203) (lf 4228358203)) (node (lf 1008921229322191048) (lf 7896134317226884448332) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 13577380161132188991536)) (node (node (lf 105014166282391) (lf 3187075) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356146207) (lf 9372062969021915398174) (lf 35738356146207) (lf 35738356146207)) (lf 123709622509769) (lf 66528440393817)) (node (node (lf 401417) (lf 1008885487810838544) (lf 401417) (lf 401417)) (node (lf 9445602264933595545760) (lf 7527136368864564609070) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70925010280481) (lf 17249067259)))) (node (node (node (node (lf 1335431) (lf 70927023808577) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 9150296708473952649232) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821732469624815622) (lf 1144009971320356910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141302345375905)) (node (node (lf 113809185431687) (lf 3227927) (lf 113809185431687) (lf 113809185431687)) (node (lf 1378164162030895122) (lf 79172354080784) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 13893198023) (lf 8265042170506912530496) (lf 13893198023) (lf 13893198023)) (lf 1925291)) (node (node (lf 100615985488007) (lf 3277145) (lf 100615985488007) (lf 100615985488007)) (node (lf 35738222026781) (lf 7527055295275178770462) (lf 35738222026781) (lf 35738222026781)) (node (lf 103367511432038939215151126) (lf 9150593980134220103758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 112434676543674628493180980)) (node (node (lf 18144022437905) (lf 1008895937198424092) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691405487) (lf 7379562415175108132908) (lf 106115691405487) (lf 106115691405487)) (lf 2056415) (lf 8523849851))) (node (node (node (lf 13355901063) (lf 116061638510497148659564608) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 9297933711458680799248) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 7896044233139708969014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1892581)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 7986405399) (lf 963857187447488536) (lf 7986405399) (lf 7986405399)) (node (lf 53331750412305) (lf 9371873836529263165504) (lf 53331750412305) (lf 53331750412305)) (lf 110016824881924623227781164)) (node (node (lf 10537361555) (lf 3342691) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021045) (lf 7527136360068471586846) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076798002144061571270) (lf 1135024762163953750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975031351)) (node (node (lf 106113677910173) (lf 963872585778118714) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084410014100092207262) (lf 9298077842039919706156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16980353229) (lf 68727329366077))) (node (node (node (lf 11476885643) (lf 9482770506747171569856) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 7527109330774125920272) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 1008906378532257846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941733)) (node (node (lf 936845489248256136) (lf 3326269) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825655833) (lf 1008923970718318616) (lf 3825655833) (lf 3825655833)) (node (lf 101553901350691461298454544) (lf 7600977402648716738632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 15503843503)) (node (node (lf 14832607389) (lf 3309941) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401697948) (lf 927828392173748254) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66526426882073) (lf 1392682) (lf 66526426882073) (lf 66526426882073)) (lf 140204310421719)) (node (node (lf 1368227) (lf 123156241973344) (lf 1368227) (lf 1368227)) (node (lf 106115691421873) (lf 8264961095818015064110) (lf 106115691421873) (lf 106115691421873)) (lf 15101321375) (lf 9445872513900345131228))) (node (node (node (lf 1171471) (lf 3195149) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 9150485859658302554128) (lf 3288719377) (lf 3288719377)) (node (lf 15906611405) (lf 864793388674187322) (lf 15906611405) (lf 15906611405)) (lf 15503777959)) (node (node (lf 1474716) (lf 3342663) (lf 1474716) (lf 1474716)) (node (lf 4228341787) (lf 8264961085922410414108) (lf 4228341787) (lf 4228341787)) (node (lf 1008921229187940496) (lf 963882477960216652) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 958579)) (node (node (lf 122608365609119) (lf 3383707) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576148511) (lf 8264925065921484406828) (lf 34638576148511) (lf 34638576148511)) (lf 123159866687688) (lf 113643749955257345633878072)) (node (node (lf 1450151) (lf 7526974222785304559632) (lf 1450151) (lf 1450151)) (node (lf 581699) (lf 9150449847353957941294) (lf 581699) (lf 581699)) (lf 106390194929471084095537184) (lf 17249067231)))) (node (node (node (node (lf 89070240874630) (lf 70926889590897) (lf 89070240874630) (lf 89070240874630)) (node (lf 10994736881380184383498) (lf 6641602564839673528336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 113812943986823) (lf 819754093865517108) (lf 113812943986823) (lf 113812943986823)) (lf 9445746397716005126304)) (node (node (lf 96217938911371) (lf 3375385) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852236853) (lf 9298122862643030704144) (lf 7852236853) (lf 7852236853)) (node (lf 122609439662223) (lf 7600977398250670227520) (lf 122609439662223) (lf 122609439662223)) (lf 62129722712141)) (node (node (lf 819742003734659206) (lf 3318163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723570810909) (lf 9297942726354516951070) (lf 68723570810909) (lf 68723570810909)) (node (lf 135804653084887) (lf 1135020364117442638) (lf 135804653084887) (lf 135804653084887)) (lf 139104933028069)) (node (node (lf 53330676293663) (lf 864785690951942188) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691372703) (lf 7896071249239915102252) (lf 106115691372703) (lf 106115691372703)) (lf 2056395) (lf 16980599019))) (node (node (node (lf 4899151881) (lf 141304359002361) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577771) (lf 7895990169053459496976) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012103) (lf 8265006136212335362102) (lf 15638012103) (lf 15638012103)) (lf 1925351)) (node (node (lf 44532435656719) (lf 3309867) (lf 44532435656719) (lf 44532435656719)) (node (lf 135802102669463) (lf 819754091852234776) (lf 135802102669463) (lf 135802102669463)) (node (lf 44535388905489) (lf 9150548936441364922432) (lf 44535388905489) (lf 44535388905489)) (lf 130307497500845)) (node (node (lf 12550660251) (lf 3244397) (lf 12550660251) (lf 12550660251)) (node (lf 106115557138605) (lf 8265006123018195828766) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076798002144061472918) (lf 9372081014206750490710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113038991888536552793096246)) (node (node (lf 123708011454623) (lf 963875884313002048) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588483047582) (lf 9298086849239174463532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510338135) (lf 139105067245805))) (node (node (node (lf 1946296325) (lf 3162371) (lf 1946296325) (lf 1946296325)) (node (lf 12819243183) (lf 7379562399781945344016) (lf 12819243183) (lf 12819243183)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (lf 1892455)) (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1144037459110920216) (lf 12416639157) (lf 12416639157)) (node (lf 114912858316945) (lf 9150512912042392404040) (lf 114912858316945) (lf 114912858316945)) (lf 128658297176238)) (node (node (lf 34636831121431) (lf 3228023) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 1704016) (lf 66526426865737) (lf 66526426865737)) (lf 9372063017957968363734)) (node (node (lf 15369412773) (lf 139648916504688) (lf 15369412773) (lf 15369412773)) (node (lf 106115691323553) (lf 7527109347266800336942) (lf 106115691323553) (lf 106115691323553)) (lf 17114587343) (lf 9335178535360133824700))) (node (node (node (lf 43433863553039) (lf 3326221) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 918813496337596432) (lf 7583703057) (lf 7583703057)) (node (lf 52232238784583) (lf 9298023806540972556346) (lf 52232238784583) (lf 52232238784583)) (lf 16712016101)) (node (node (lf 47830836387863) (lf 3178833) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528627387) (lf 8265105201110486532124) (lf 138001528627387) (lf 138001528627387)) (node (lf 14430134419) (lf 1117004865827897420) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 122606218043535) (lf 734172510832263184) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705567) (lf 7527082324569524437036) (lf 69823216705567) (lf 69823216705567)) (lf 136354476007624) (lf 141303956299993)) (node (node (lf 1450149) (lf 6420178585559972954128) (lf 1450149) (lf 1450149)) (node (lf 1671368) (lf 918829989012013102) (lf 1671368) (lf 1671368)) (lf 141302345490649) (lf 140204578889919))))))
set_option maxRecDepth 524288 in
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c756c865112a043274dc94f0c9e1a6c33a86f71d3635643db829f1d761c4c23c876b0b6216dc4294e9b8dee357c2338ecf1aa202f447f8675000e00141ed8ecd1be21c3c14a88c910d624cc20a8e0f0d0e1a746ab84d304d211ec3724df19d8a1bdc49d8875000a3b2c497893310ca21ac44a88c91d660a546aa870d1d223a6c7568019003a1a1c3448df11aad3b361ed86f70c9e3b3c6a88ed105363b32768c94f0e2a1c5c3b587ab10a93b3e250827101653b3643a86751abe119c05e8ecb125e219444a8eb31aaa3a4407b4ecb8dee001c20a8e0f0d0e3b266ab8ec784d21b72762c6f7000a0bb417d82991aae2334761ce0f10e624da70cc7ab1c323b061aa8147046601c275fc6fb0ef219543e28722845b355c0ec822c9d7b0a6c07b4ebb88ba3ae622d86da8e4f0aa43e487269d6f1bec3bc87609d6b058c6ad4eb3800a00040948eb182ba041a2afc55f0e2d3abe14d87149d5b1bdc3278007000a18d4499886b11920a5414c829b0e1e0bb435a823306a53aae0198d509c9b19d400280011d4e35440ae8e4d020e23fc754c96f11253a9e01984a10861393600280030002057405f810709a2225c23d8867016622147264ea58b621862751c7b31d4308dc35a4e9f825217bc2b64e9d8dea1dbc39c4e9b8c9e21d44a78e911add3a667078e789b8701c46e188929d2f1c8c3b58e958df21cfa6efc6f51bbd3a4e00280f705361be414a4e91828e0544038823b1ab139d611982391aae07640298e749c2b1ac4359864d0c9e1eac3d98d651ab21bec70a4e8f892a02ca348c6910f96090c3624e8d800a3682059c66f0dc502c60588013016521f648f887c9d1708e47414e89800a0004094815f02113a1e1778de69d0b1f2c1f388589d071a24001821d1d031ac473fc8b712de24ea73ec45d08b61b9273dc2b1022139e61358d569cef006402a80f102a611e273ac697045939ce21a85eb09a139c612a82571cdf1b7c736c6971aad36363d787b71ad235640a88d8c9cd738c40464e699c6202126ecc0030db61b8c343869704aa3762267c5eb0dd6133a27fc4ff01e110f621e83fe9ccf358c732c68d0c95398e44d891f12c938a633a85231c51398642c8d689cbf216c6b44e5d9b3e24ba72dc96f11d9240e4a389029c1f001c3278e0e9cb30abc14c4e5781ce03942d24e559b5e22623bdc77b1ac1394e0438e5191fe393e4b788809c9b09540414e4b92de2442724c7f91ab5391e32b8d629c7710f4292842e806f00dc71d493591ea18d443789349c8b196c20245358a6a3572091c0e30245390e4428e4192c223c271fc3bb1c7b056c0844e3b887610b271cc29f0e2538de35886ad04661eac1ae4e35803203c2719c2f31bcd387637986f71c3938c64428e2f92c2225a716c8731139387670e8d649c571da46b34de7800a379a24bc4971ab938a621e842e9c4f194c32e82129c4b0f0c1914e23893a1692710c96f129d387e07385029bcf1bdc6f34e1d8cb6192a70dc29b052938663d587af06ae0f6c6b44e178c8a18e470ac2a90e55105632784149be719bc6f94e138d66384623384049c1f1a2431a4e0d8a2a144c6ae8d61087a100a705c6f50c9e3826432892f0c69381e00286f90531381614c8e03912a38064b888c49bff143428985151ac2357421e84289bfb21bc44d4b1385622c4a6fdcd670cde20143b486450dc937e643a8df792de22da6facdf5117d36e61798db89beb021c444c86f111137ce40286e49be309a41184da79b4e355a6f7c6b90c9537b605e806e9bd70bbc14940318c4a008c0188ddb1aa1377631482ef1bb937a615c81109bcf0a7c14b4de58512035a6f1c8b91bc325c44414ddf8ede1cfa6eec0e11b41376e21a848100e9376610e8d569b4f005c0098da69baf357401b8d52806318ac3128023006200cc6a98d5d0a2210d420b4dc59b8a354a6eac22f1aad374e32287229ba325c445c4dcf8c520bcc14b4dcd85da364a6e5c3e11aa91dfe3bf8d669b931a2c3624dc782b602126e2c0311aa121c643988709b8725bc43a4dc1828e36d26dfc075099e36f6476896f11fd36ee6dd8dbd1a2e20b46574dbd905620c46594dbb9a3a34544178cb0873705bc1cd81d09b7308d410f4db791da01d26dac01501e136ce3a18db192c636be4a388f29b5b08b46ab43bf877e356a6d5c68b0dc136a63918d64806b00d46a94da78d2208b230ac6151aa936961428da494df29bc26584cd19b93696020809501ad29be54484c714dd368e42c857510a9368615882989b3f25c44774d9d9aa2366e05e80869b33189c1198d97809a087a6cac3c70f620c8a6c9c2311aad21fe439887e9b2319bc24a86de9b1f0ac46ad4d8d8c2e0f9c0e94d8b847601ca6c4c7ab0d69361e37d86550c9536163488d6289231244338826b0d2e1b7a087c50d0a2610ac2218d608217042c005810e8e7b1cf431787409b070ffc20185b70cae1f7a6c0cd630f9635626bfc65b080535f63318481004e01d26bdc433087611246ae8d6107ee198c013850f082d35e601984a10ce210b26bbc65b08060adc3a185150a2635d66ae843d1ac135ce312862d0d6935c631486310d6935be389829b01e935b632f86631aba1284019843d085935ae37a876f0a261cf220ac6f70c69022e0ec830100ae08ba03ac3f7082901c6038800300e9022604480090115) (ReplayFast.packedGroup 6 0x357c3758d610bd63b146a1889d8b6218642ca8478863710546b48d5f1ac61bac6b085eb08ce22746b385130ee20c6c6b28ec31ab20aa437c873f12b635fc07b8861086605447074ec38ee2144c6af8d630dd617ac00287b30df21cfc4ad895d10c221944bd88c5107a0a5418a8e069c970aa407b4e0f92223a7c6aa492f9c96224a18dc7710dea377c32787af12b6257443088651276253c4bd892f0d6e1ab4389883d1c1e08cc343831b1aae35640ec82fb04d208aa44ecd631ac2357c20a8d690bd619d444e8ef50df6196c75d84790b6216dc39582a91ab21ecc7618d329deb35a46af8d630dd635842f58d650ee61ebc7628d370a5e3a9463387551a8d3b162db84790b3e1f5a761c6fb18ce1d543914eab8c961d544da489d8cea10546b48d5f1ac61bac6b085eb08ce143444e8d590f663b0c11d8d651afe196c2198e13127a219448084cf09b211ec05e8eab0861384e35b86271c2522762868675113a1bec154865b0e5616dc23c845d08b6192c759c0170861227620a8d631aca3b142868d650dee35a46b187af1ac21dcc3278d5f0bd6119c77a8701113a35540a883d91d6616dc3eb4eb38dee00141ac835704660a6c71e8e63852a393643088c2913b19d42868ea71aa239347598547113a398c3884ef58cea1d7c3b482e30f2a194c21f84029ddb16dc6a14ee582522b6a761c7b30c9e37c414f87730dee3a2646687131cc721cc4ac4e4d8252393220acd5f1ac210546b38ec31dea356c32b82b90a2600140008e631ab20bbc7728e071aca23143e28865112a25740888e9702c619043228d5109421b6a731c2b90a26119c7768ecf07ce35946aa8ddf1cc63a2277acd61082a3b0c6b38d5f056e3bd20b5c16b1aa936763388d9c9df319c434586dc9deb144c77a8d591dca359432a87c51df13bee4b088c69df3000c338868b1b3a372436e88830466095413488651aae22e477bc2f304313bd61ed8eed8f96119c37c8ee11bbe1cfc6b2876b0caa0aa43964ee18df23b82761cd670a26119c6b18ec31ab63bb4778cef11ab13bce443894711bd3bc615c800500023bbe1778ee91c0e355c4628865112a04440ad81631aa200cc250805304d602d2776cd671ab6357c7768d651d9f1f2415486f90572144c32d872d0ed61cfc4ad895d12ca2184432886f10ea231444d8ecf1d120f9c6aa4eed8df20ae428980050002377c4ae896510ca21bc462892f1136381c7078e890222355c6aa816306f60dfc1b283e71aa209ac5fd494190d62502761c4671abe358c7618d59056e3bae7748d570ce23b1e34b8ec69dd3000c344823705e6381c773cedf043d3b966ef8df11dc738044ae4ec387b6144c37c82b71d86359415487c90cb61cb43b5873f1dc3256c4ae886110ca21d44628ece9d870adc37c8513000a00046ef8ec512ba2594432886f125e226c70781111aae056c13483bc9c33087c45ec86b117910566b08675082a0abc75b8d651d86356470c8ec99b1e19d475b8d651d92357a76fc8c712c222ea764c68b1b3a1b74441826910ca355c4628e329c33356415786751c32363a71ec64f1276253c6b887129c33119c6b1864f04761edc764893f10ce254c49d8861118622dc4498e190f6e193c00280010dee0a7c6f387130e2e0bb42a485631c7a0f02764c6b50d0e1a247644ec3882a19d46af84670562356c76184771d9621844408d9d8006000434586dd0db60954138847b1b393b2e33a8eca9dbb1c0434687a89db73b5c6a84ecb91fe1f2c1ed8d5f0d161b7442c86db04e211ec24e8d510c3602f47654ec38562356c1578eb71aca1bdc6b18edb04d238646ab8ec311813b6e1ed8e7d08f216c42db88589c33000c12a82691aae1a2411c821c882b119c6b08d5f082a38646b14ed988ce386276bc0330cea14bc24f84309dab1c0c2948e1e9da70bec6ab4ed19cae03d2767c00505320a54176829b1d820d5c0608ecd82a2355270ccebf1aca19d400180010d161b7436d825508f612846a880bd010e2204441888510c2219443388ff118a225c70c8eb31aa9386670c8ecb8cae3a142f38eb989a210cc2014e9b85e6087a2a9c3e71d36057c6aa44158d3619d420a8d651afe1bec32d87790e461d7c2db841b08f2117436d44158aa6218444088c3125a105470ccd591be3001437b829f0529105633a8d5f1c32356c0038003000210546f886871aa202f40b18085010611ec12a86e49c331a6c00380050dee105476282951c1e1a1c14d8d5703b209a473e823108f200642dc80f48aa719d443a88a9129e154c6ad864f000a000437b8e191ab21edc14f8e870e261c5c46285491d5b158c7564e198dee1a6c0028d5f08ce37c46a880bd02c6386414a829905360bb417a8d570d2e3a6c76085b71d7211e2760cec106ad3a6e1e183e71aaa04a42f681b09be31bdc00284a11d4e14346f8892f12662194435889511923a2414a8d5505363a660a880f69be31bdc00384151d3237c270cc0070006000446288c910ca21ac4418933010a020c20a847b04aa37c634386e48aa7253c32786751abe119c7678d51017a1bdc74d85531ab21edc14f855f8abe1c4a2a9c6f7000a00041ed85530a8e15846f8810d0e1e226c14a886f1195154e76286f7129e21d4327800500023b3414d8e191d961c442a9892e9d9b1bdc0028001052a1c5446285538ad2)) (q (ReplayFast.packedGroup 6 0x119c7838b010caa1f143ad8d5b1d7e359c28982b71d9e3bc66ac86f905de1d0c7718e8c8eb71f8c00280011ac203e43fa87fb1ace144c15b86f91e1e1d0c6ac895d12ca219443788c51136381c14a810d06320c540948d5507c233043ad853a96033c1c18d8d611602119c6af8d631ace144c3fc8d5b1d9e3bc2787c3db0f921be477087429e1b1de437d87269e1716dc3914f098ef21bec15487c90e493c1e5808d67056e35945808d670dea0c6c3f18d610a261dbc39c896510de226c4ae8865118a00140008eab9d56044277ac3e71d7305440e64eab800a03e433887f70ff2356c0b18d511d4e14ec0738e1b01e53a5e3458d6296031fcc18d49cf85c20b224c9c0c109a11e3e45c897111b5105632b864a8637357c6b080f9082a0c6c58083971ace144c15b89930f1e35846b486550bd619b42ec868b135a190436d49ad9ac235a46b38771139e26b4732c1d7136a0b8c16749939ac235a46b387710caa357c2f58ea50cda14ec07386ff0eb61ae44c989cf93b226b6338864a93271c84079475b8dfe001476e8e970536257443286f9118a0a52336cd611ad2359c3b886551a6231644e88e6505c61ae438c87930cda192a1cbc6551ac2357c6b485eb0cea1bec1cb87610ebe14bc75289930f561ae43ad8d8713ae204c4ee49938df6195439143978df619d476186551ac2357c6b485eb139e14bc3aa8ea513263ae435c87211b0e3aac4eb89ad13ba0ac440d828f1ab627044dc83970db9264e6ac8d690d16361c0ec89b513ba355c158881105e6356c4e089b90732266407e8992939f19d46b48ef5139e174c21880171e0b1a2c6c349cf8cea35846af85eb139d3bd67528d611abe35a42f58675139f1a2c6c389cf1326152c4e84ec38caa35846af8d690bd603e43e882a9184a359c2898771056e3b0c77a8d311a92351c3928c651dba1f9440886410c8a14ec6ad8cc70bb20e743724ef59ac230946b48ec31abe17ac6b382b71ac20aa46bf80f7087e05443c98d5505c63bb60948ac69dbb1bfc3954ec3855216c474c86229ccb35a469a8d33101a34ba612c2a90fa2195437d872a960335846af84151ad217ac07c8d650ee62c046b385130f16309473285890b1616c429d8d309ccb35946b48d590f621e2c6b087731abe17ac7328ec30b2e17443ed8d469d8735946b48d590f621e2c6b087731abe17ac752853b1a8e16743ed4e659aca35a46ac87b11ac21dcc6af85eb1a6234ec30c85970fb530965808d67056e1054580878b1ac2359c2898d691aca1dcc18d8d5f0bd6001400080f91bbe2594437889b021a0444094815b1aaa05446128def0a7617440e68d4907b21f946ad4def81ce03c2612cd611abe35a42f58d310b6218643c7c5d30ce21a2c36d478b8f16083c3c74b019ac210546b48d650ee60c6c6af85eb0cea30941578477186a3b5432b852f1d4a265c6ac87b116021d846a387010fb52c066b28d691ab21ec46b085eb0e8e3ae435c864b1bde0a7c4d649979d4a35846af8d690bd635943b9865708ee11bc1588d5b1dba1694580814f0e8e399476186c10d72192c4cb806913453b0e6b08d690bd63ae64ed8eec9ccb35846b485eb0d16192c4eb880d13b937be17382ad040a1e5261ac2af0cea1da4322863b08ce35846af8d690bd6000c0008ea70db61b746a8847b04aa02f4043888110c223fc75c4c258cea358420a8d691aca1dcc18d8d5f0bd639946ac87b1184a14bc75286570eb6319463389b50e8e37ba3adc75b0eaa27646f78d46984b359420a8d691cca35643d88675063635846af85eb0cae11dc61a87690ece1c043ed829f18ce309430c85d305ce3b0c2144c359aca35a46ac87b10cea35843b98d5f0bd63bd43af87010fb60a7c6a38c350c320b7c1568ed703fe080c6a880d7017a2ac2732c6751ac210546b48d650ee60c6c6af85eb1daa195c781852f15ef3a947828c6515ee26d43a38e649e0b3a9432b8d611abe35a42f5875b0eaa2c044ec8e649e073c146ad84770cae3b5433a8d611ad235943b98d5f0bd63c0c77a87690c8a1c0457b8ed71e0e35440b18b290bc21b6a781ced50cea1d7c32287011e053bd617187491de93c1676a8d611ad235943b98f050a5e3b7457b875516013b7617f87c31db93c1676a86751e0a1da432287011e022bda783c5d30c4610c40a88db495ef11dc2378d611abe35a42f58ea50b4a31a40a78af700d22e143608c67101a318a782cd650cae3b5433a8d611ad21dcc15e8ef50c8a1c043a48f0396023c0624e86da9cc723fc14d8e62960311dc2378d611abe35a42f58ea50b4a35240a78b0100d22f1c3608d47101a350277ac6750ebe1e54341842f002e3bb6345864a863735846af84151ad217ac6b186eb06360abc77a82b71ace19d437d87690a5e3a9477f8d590f663aec77684789dff0adc6b386fb0552196c75d872b1c2716dc23c4741815a354218dc4151ad2357c6b186eb1ac217ac00280010636356c7098d670a261dc43f2874112b625744b2886110ca21bc4bd88c5113620ec08883651c0d384e18d8d5b082a35a46af8d630dd600142338ef50cb63acc14d82a91ab21ecc11d82ef1c260a4477ece4d12753ace37d86751ac2357c6b485eb0e561ca42db84790b2a117422d8ea50c963acc755c6fb0e3e3aaa77ac4151c1d3b0e21f87949c1f35a46b18d650f5e) (ReplayFast.packedGroup 6 0x21ac23385eb063218b431281511ab21ecc356893d10ca240426c80b712fa244c32f86fb05f60abc3b487610a1a14bc3b582b11d4a3a7c41e8d5b1aaa0f0c3ad81d285f7358c6af8d690dd618b423386251ab21ecc356893b10c2230c31780050cb6386c759426b82a235646b183190cbe00140008d6105f6359c28982b71156356c1778ee91c0e355c462869710ca225408881631aa2128413586e491570bec6b382b702a235647758d6285f705446ac8d630632197c07c86fb1d6e1de417d865b0e523c2c1528479059211740eb864a85f70c6432f8eb7055e1de437d862f000a119c32d87290e460a6c3d582951dfa379a0a8c3190cbe3bfc1548d611abe358c07c88ab1ace144c17d8d690bd61bac07b81510b72188c23c8d2f0b2a166c29d42fb863235846af82fb1ab6154c72543db88f216542cd845b0a7603d400a843085f71f2415483db1c320bec2dc847891570aa4786865b1d6521ae2198d7e90b3196c395483387b6356a1aecd631aba0c646b08d6506ba383c4198d5910d621646b382b91c9121663fa8d8e9067383c3f18d651abe358423388331ace144c3b782b70e7a2594437889b07c221044248ee090671fcc707455382a222ac2f68d5486bb35946b18d5d063235841ae8d670aa6356415b886a8aa7359c15b8e0f1ac2357c2a98d5b106616c42db8f1490673a4c18c45539ac60c642338e1908f216c42dc83db1ace35842898d6507c2384c3d5885887c30014000810d022204a40ad8ef51aa90d767078d651aba154c1ae8d59106616c46b182af0632119c6c787b71ac2379c4a983e1109e2aea6f3c65f0c5a189435a82371d8e355a4a9c29f0c5e18940028001127624fc43088671126230c4a98de70e2e1c4c17685630a9238fa55dcd611aaa186c0948ed70bae35440ae8aba9067358c6af8f050b1a167c3ef88331b1d3c166c78d631abe11e42db88339aca35643db883307c22162778c93f15bb25844a948339ac2355409485ed15b90d766ae883306ba0c62745c873111520ce6ae83190aa63bc44194e198cbe3aea419c2b11066356a6f8c8c9047238622a9cd651ac6357418c8d610aa63564435c7b710b718bc312800500020a7c6f88e8b118623144308865129e225438b85630a92043238ac86b110d154e6b08d5d06321c541ae855286030c0c18085a486bb16c474942fb8c5e18b4002800306ba0d5c11982ed05f60a647738d568aa70c646af8d611e0a356c2a98d5f1ab622ac78a87ab10b61dac07b829b1d15384e3178625112621844a7885b0ed61c4c14d8e129157051c0a88d550252057c78880c1112e06b443388aa9e2b21642a9c3e71aaa3c444498861115203042a94f11800a0004094815f020d3c1618c88331de316dc749c65f1d7611e2745c62f0c4a0014711ce890529388671088c29c2718bc3168625000a224c44a886110ca24ec46286b5053208cc176835291833af414a483387b621623adc5b908f2197c31284671cfa09541348e8b1aad1c566b1862d0c4a357400280010e2a356c4198d590f6e230449d875b10c2153c2b38893021923063db8467118120ce6af85ed1aaa179c6b1865f0c5e18b43128d5d00060004233815107ce384c41988590f5616dc3de875b0d5a133436d86dd08b6127425082551cae35446b781630106393c4a748339abe17b46aa83e70bce117441947159abe17b46aa8d630c5a189423383e11c261c546ac87b70eb6230611d86b48e2b119c6b18d5f0bda35541f08e130bce197c316862502a21c54460829b10b21eac2db87bd1daa1d6c35a823306a61b6c17e845b1c451d6e3178625000a000449d893f10c2219c44989530eb5384e2f3876b10b51d6e3ad8710918311746af85ed1aaa0f842f388339c26216238ac62f0c4a00140008295118623144308865129e225438a875b8aba15140864415843e0c6e43988c0863300140008d5f1ac2119c18d87e30eb635a42f5841510663c146b385130ee20adc39e895d12ca219443788c5113604340948d55062a356c18c81511de10c6615b8e92862b257443288c512b621844bd87e3000a1be470382951e22356418a8319106d3c463e883d91dc13c1620a883306361d6c7838d611abe35a42f580f90cea20ee41d82b1139f20146ad483b8df635a441d8ecf1ab23c146ad83c70d16361c0eb89b5139e2702782c6fb10763b3c6ac8f051b0e07644da8d57075a0bcc4dc4f058caa1ae43914ecf8caa1f44154872490771dac7878f0490670c6c3ad8f071ac2357c6b485eb0fc600140008d630dd63b3c6b385130ee20adc39e895b12ca2184437897b113620cc41d8111021a1ecc1e1815b02523ae66ac8eb91aa93b3e20a831b0eb620e64028d5b056235a46af8d630dd63c1c6b085eb0fc63c446ac87b3078e20e44bd886111863b3c789c00505360bbc1484f119ad2357c7838d610bd60aa4767c65b0df63b3c3b587289d9f35a46af8d630dd63c44631441586361d6c7838d611abe35a42f580f91aca1dcc7678e0f082a359c3c585131a62176c29d859d100d10566ad82b10cea1dcc2f58b011e1e1052788c74f1a813c3e4ec874f13693b3e6b0875b1ad235943b9831b1e0e357c2f580f91c1e3b3c6b3878b0a26276469885db0a7613f433884158d161052783c5d51d493b3e402831a96031d143ac8c648eb70c6c3f18d5f1ac2))) (q (q (ReplayFast.packedGroup 6 0x1cbc3c844578a86129c2038456885310a46ae4c359afe35922bbc5771ac1309618987071b0513d627a8d5e8aff15fc6b0457b8af63582335c66b1acd19be3378d668ceb19d46ae46718ce2357237dcd650df6359a4e7c9cf1acd149e6a98d670a4e358229acd530a6a359a162cd531ab60b146b3477b9aca1dec6b345239aba148c6b046c38d86358a364c6c91ac51b1e3638d6289e713cc6af44f189e2357a35dc6bb1ac51ae635c8d6289bb13746af44df89be357a26dc4db1abd13ae2758d5e88ef11dc6b1447188e2357a237c46f1ac511ae2358d5e88e7357c2398d6288eb358c23a8d5e88db357c2368d628d7f1afc6b146bd8d7a358a274c4e91abd11e634d84a708f1139e2738d5e84a71a6c189825284a31a6c10a831304a1093e34d8313042a093a01dc0f900ee101c01d408b9ab2022c6ab42439ac635641218d5695fb35647698d5a8d331a646ab42679ab6099c6ab42699ab609a46ab4af79b0a355a248cd5d1aae35442488d5e845308a46ab4225844a355a029cd5100a6355a0ecc1d91aad2bce6bb8d648cb7196c6b24ae79aa235b46b04ae39aa2359c6c88d5e815702ac6a848059c421c5a291c5231acd1d862ec8541100a1d82093c1271aa52aee40c881319fa1aac5e3485390a635a22bec57d1ac104260ae8108935b09541348eb50111265e75b8d6692a71a2475149138ec2359a466c2b318e51d7e3af8d668ecb1d946b348ab8cc601d244dc689043510c62188d5c91271be431a48818c7218dc36d4125824a354a1adc35b1ab11ffe6b387ff1ab521ce012801090df050428085a48d9708e473c8e7481b3036410480d4845f015c09d822e8d931b2c31c86c8879b0f340f683ce90cf029404f801e90cb14444328d5c8ecf18fc322875e8ec71d8c320876690cb143428984310ceb19d46b3486187ee11ec2098027092a3542091c5e30bb6048a42dc45b0bbe169241ec58f0b1219bc403483b85d2211c1f64839907220ec579836f15cd20ee1b8837315c520e657e8aef070e2b92246c46b091a1192113c1d9044e192a118c139027608c23fcc2030412092a3e5c0e301e51c8e2ba87228ed3048c6a9475b8eb6353c40e8d408eb720bc40b8d448e47138430c46979aae0764117468b918625bc467466d804a3ac2133c2671aa1195e0ad817d02de35446aa804b017202122a9c4491afd14863138d9687eb15ec273857887b71f941ccc2b30e750e5e14383f486330e646ad43158bfa14842bb426b805a011a056cdd30d85000e6ae8d5f1ac2119c18c80ad04d621ac1ed8d59000635a42f583971ace144c15b87710aa61f8c39e895b12ba21844328911118a3a7c7038d5505de0c546ad45538632197c13583971ace0adc6b085131abe0f6c6ac800301f211dc2a9868b1ac2357c6b485eb0caa26b430c85d30db5154e34586ff1e0235846af8d690bd63a9429d866c87c31c8c39582e70f250e5e6b08d5f063209ac1ed8d59000635a42f5865f01f20e5c783883a800719546b0865f0c5e18b4002800101f21f1475f8d670a260adc00187f90fee356c34b876b0e461cb437f82a51e2614ec16688c51d5a31521edcd611abe09ac435831905520f6c6b48ec30fc630946b38513056e1dc439e895b10c2244474f8e991aa90f6e15487d10caa197c3168f091ace0adc6e486910466355c1ed87f90fee1fbc6ad846f08ee154c768426b9ac2357c18c8d6504d60f846b485eb0f16359c345876f0a26197c07c82b70cae1d6c7838d3113b2176c29d84fd0c951d6e32b8d610f161a2c6b28d670ede3c046b08d5f1ad217ac75289ad1a6213f429d43e19ace35843b7865f0c5e18b41f08d59056e1a5e6b08d670a26001400080030fc61cf44ae896510ca21bc462889b1d55000e34580050006000477c86db04aa11ec2508d51017a021c4428867112e04440b18d5b04d2355c11a83da87c31dbc289865f0c5a001400180010f960adc32b8dc90d2208cc6ab83db0fc61fe439e8d5b12ba2594432886f1172226c10e821f06f604421edc68b0006000477c86db04aa11ec2508d51017a0d7604382fb9106219445c821c84d7359418c865f0c5e18946af8d6104d635a42f5877305f635643d8865708ee1a2c14f885b0e26253c43088c31c66355c0ec864b0e021f6c1ae8c351e0e1d146a3435d9ac2357c6b485eb0a5e1d1c7528d4685f70bec1588d5b100a09ac17d8ed50632197c61a852f132d0bee6b08d6504d635a43b98d5f0bd60c6432f865705f63c1c580868b1e1e192a17dcd611abe0c646b2826b1ad217ac32b87730cbe3c0c297852915ed09ae3f9826b055e0bec7648d5885f709ac6af84670562356c23b8ecb10c222046ce426b9abe3b646b0415190e62332056cd5d1abe358407c8d6306ba02b40a88d670a2609ac6b48f070bd61bac69785db0a76162c2cd847884d705446b382b71ac2144c0568d63000a00043fc8d5b04d63bbc6ac426b9ac2357c18c81511ace02b43fc8d5b056e154c3e482a90a261f8c32f80f907b616c41f0865b11361cb4437876b12ca1cf20a8c0ad10721fcc056cd611abe21ac6b183190c5a1894002800108ce05446ac826b1ad217ac37587b30d5a24ec49e886110ca224c4808913099e136423d80b705f6359c28982b70ee2044474f815b00fa35546a880331cee02b217dcd5f1ac609ac6b486eb1ac2) (ReplayFast.packedGroup 6 0x1f466ac8d630fa235923e1cd590f86358a19dc33b1ab103ae0758d5281d303a46a940e381c6354a1a9c3531ab11ca63948d648317064403b835f031506160c880f900ee0d7c0c2426584ca355a160cd5b0582354a163cd67058e354a137c26f1aa109b61368d5a8f0735843c18d66805b00b46a9443f887e3572270c4e11abd13b62768d5e88a311446b044559ac211546af44459aba11146b044539ac2114c6af444f889e3582226c44d1abd35ee6bd8d5e9b0f358c6b28d871acd1c0e3818d668e031c046b3471f8e3e359232acd650caa358a328c6511ac5196632c8d6284bb09746ab4d9d9cf235426cbce491ad1122e2458d5e884310846ae44238846357233bc6771ab914966ae8d530a4a3582220c4411ab9111e6b084471ab900e601c8d5c805f00bc6ae442d885a3572221cd5d1ac2110c6af430f842a0c4c1874309842a0c4c1af830880b7085403b805a84c7355c1318d5a8897112c6af44499ac211246af410f9aba043c6af424d8d36085412647d790121a6c38387d68fb3202418987070d361f62347c68f1ac51a363468d628877357c21d8d5c873f0e7c6ad4345868a35621a3c3471ab10cb61968d5887e720240c8835f07e521464288d6886870d0c6ac432b865635621d3c3a71ab50fb6404835f06260fb20dbc1b71aa906fe0df8d5487430e846ad43dd9ab60f746b443d59ab20f546ad4849909235a2423c8471ad10cc61988d5887d706441af831307d50fbe404819106be0c4c1f743f190120d7c189819107e10d261a48d58838b07146aa43d99ab235541ec8d5a838f071c6aa43e39ad20f8c6ac432f865e35621d1c3a31ab5210e4218d6887d335a41f48d54909f213c6b4484d909a35a21d2c3a51ab507360e68d5483a307446aa41cf839e35520e9c1d31aa9072e0e58d5489ef13dc6af44ef89de357a42ec85d1ad11fce6b487f31acd1f366b487cd1ab118566b486151ac10f9e6b48d5507ce35623bccd691ace1de46b247c59ad2358c3e28d648f0f35a46b087871ac91f1e6b487c71ac91fd66ad8d690fea359a3bfcd690efe35826c8cd691b96356a419cd69106635626c0cd811ad118466b48d610c22357a1dbc3b71ab502d605a8d508a3f359c28f8d608a5f35742978d668fef1fdc6b448039006359a298cd5d0a62354a0c0cd5b0302354a0b8cd5502e2354a0bfcd5302fe3542299cd530a66359a0c1cd5b030635423fdcd5b0ff635a2302cd550c0a357a300cd610c0235520bacd5502ea354228ecd5d0a3a3582249c4931abd180e6b486031abd17fe6b485ff1ac117f66b085fd1abd14f607c872f0a86101c29e47e190121c1c189869b0fc11f76404869b06261f723efc69b06261c1c3ef41c1838235520e1c1c31aa9026604c8d508127024c6a84095812a35420ddc1bb1aa9034e03b819101a5036e0c884a700ee036a06ec4a70322037206cc191094e01dc06c40d580ee129c0c880d481af01dc25380d689cb13946af4d8f894e3692062cd55018a3542067cd5f019e3552271c4e31abd02460488d50818f357c0638d509b0b35a46d18d6087770eec6ad43c18782356a0acc31303220562186c31306be0854186431186be08541884307842a0d7c18983068e0b1cbc383870486170d7c189830a884b10946ae449b89363542251c4a31aa1107620e8d5c815302a46a8449d893a3572252c077080e129c25240a7814e354204dc09b1aa1025e04b8d50814302846a8409d813a3542213c4271ab9106e20d8d5c891f35742478d5e883f107c6ae44a19aba12846a8449f9aba127c6a840af815e35421dec3bd1ab5360e6d58d62816302c46a8422b8456355a6bfcda71ac51d8e3b18d66885f10bc6ae475d8eba359a3a4c7491acd1d3e3a78d668eb31d646b342bf9ace0afc6a947538ea6359a166c72f01f20d7c16643b38766356a08bc1171aa5047608e8d5285971cbc1af82ca859f1cbc07c82ce85a703e41af872f05a50e561ca8d5a875b0eb46ad42bd9ace0af46ad42bb9ab60aec6a943ab8756356a161cd670586356a1d7c3af1ab50ea61d48d5a87630ec46ad4115822a354a1cec39d1ab5215642a8d689af335746bc8d5082e7356c6aa81731aa112666ae84991aa109c66ad82711aa112566a884951abd00ae0158d50806735440198d5c885710ac6ae42d186be1cbc07c82d0859303e41af82c884930854189824887bf35541ef8d5a87cb35641f28d5484c309846a840c99aaa03246a843d79ab20f5c6ad425f84be356a12ccd5b04b2355a068cd5501a2357a066cd5f019a354212dcd5704b6354242bc8571ad11c963928d648e571cac6b2472d8e5a35926bbcdc91ac50d661ac8d5886af0d5c6ac435586aa3562362c6c51ac51b063608d629adb01dc2538de48447088c6ab42419ab209046ab423f9aae08fc6b1423d9aae08f46ac42479ab2091c6b142459ac609146ac424b8d360c4c10a824a8e3b1c746b242ad8e0e0c4c1564337866e35621a6c34d1ab10d3e1a78d5886830d046ac4335866a3562154cd65055235621a5c34b1ab10a8e1518d58854f0a9c6ac433f867e3562199c3331ab105de6ad81771aa905ae0b58d5a836b06d46aa4c559d9a3562306cd5f0c1a355230bcd691aaa185c6af46139aaa357c3098d60819735546a880cb1abd15e62bc8d60823f047c6a941218242354a3c8c5430e0e)) (q (ReplayFast.packedGroup 6 0x2cc0c981a189da13ac1ff4193832602cc06c8d52832702cc0c98b9f1b8a024c07f8b088167354c51281a115d2065c58481350bae064c5cf80b90066371405380a50a2a040c0c48b81076602ca0c9cd530ba2064c2b8856f1b6a2e945cb83ff09ca355c5128197161204d40c38189014e2e6c25986111746204c5d489cf1abf0ecc6adc2b71701355e27580d9012e2e8c2588b9a89cb064c2b783ff1aa6371408c8b09032e289406c84ea832717446a981291b8a04645848161032e064c5128ae90b6a063c30e84e509da13ac6cb88810801354e6ad8d53006637146af8b9f0ba2355c29c853f1bde2e740dc89691611355e6af8b9f1ab62894309860b0ade2e5c2598d5707fe2e6c7238d6188b611e26afcd5b1aa6371407f8b09037236d26adc1c31b69355e2b784029aa7289405e8a250c2625b45cd807d161206e457480671732139c5cb8d518ac22e724b6c4dd09c20ffa4b4c0fd0ac62e043aa8ba4921b02f451247778aca2af22e4c4dd174110de2f9892312d623e421b803f157916b620484288a1715d45d28abd0ade2e8c28586eb102626b45d485b30baa187a285cba5174619e416e8b9f173a13e42e4877712da24a4486896910822e9c2d6850a92d32e945cf8ba90e6219bc3bac6fb0ebd17265d28ba30cf22e7c27c87090e1a2e9c5be88411752172439887630cde1a6c3ba82df0dba25a40f28977121e25d428b82c90fd526b65d28b9d174e1c2432a86c50c8a36a24b9c43311ab119c72383fc9143174c55e8b0903262ba42da818f032e365c5d488d5097a2e5c2b78575173e22845d248d59b2e28945cc845b08f203640388e97013a21ec72386c5077a251c3d58d8105da235419348a181fe1cc441ec2c50ed120262638b97083635d42a88b9e8ff3375c29281248f97051c07b476192e62282203c28710b903e620380f90ec2356a3b3c9ad1aad08be1178d56846308c46ab41238246354a34dc7671acd12366af848d1aa10c566af8d61062a354a32bc7cb1aa5154e6b08d650aa6357a1face451ac90e5e6af83f51ac10d7e404835f107902b66b280ad1ac50c4e6a986571ab50646404819106260e5a10ac21506261a6c3fc426b84d6354a113c2271aad219e4338d5090c321846af46cb8d96354241dc31306be20ea391c8090e4535667608d589ad338546b349979aca265c6b44d559aaa35a477a8d58816702cc6b34d5d9aba3be46b1489d9ace357c7478d508d2335a46ac8d630d22355a42ccd5d1d4e3542397cd671db635722a1c8591ac90f8639788091aca150c1f044a78a861a6c253880911391c1e253869b0e0e20247624e1b9012150c2538f069c33150c40484a71d49385e7858d649c273b746b24b019602359a707cd5d1daa359a6fdc72f01f23992393cd591ad21c9c6b24df39ab235947678d628603355c1808d589bcf359c6b28d691d7e358a6f2cd591aca359c7848d689ba73a446aa40038a86129c001486b90d635926c6cd551b1a357a21ecd61087a35726e5cd531ac238ec6ae4dc99aca385c6ac4dab9bf6356a6d3cd691ab2358c7428d549b4b35846b38e291ab9368e6ad8df31acd201e71b8d58806f354c6af80371ab9188e2a181911012129c31141b9837235520dec1bd1aa905be6aa8d5b02de354a0becd531ab605f46a841138226354a0b6cd551aa605b46a8461f9012129c0c8861e8c33150c40484a70c31187640481910a861872310c1910a86202425386208c372024397835f100d06260c880f906be06220c7c5430322129c30d407781f20d7c03b818e830f064407c8077030d06360c880f906be01dc0c6460f9ad2183c6aa460b9ac2182c6aa46099ac218246b446079ac2181c6af41c983923552420c8411ad105e66a981791aa105ee6ad817b1aa5059e6aa81671aa505a66aa81691aa11fc66b487f11ab51fb66b387ed1ad11fbe3f78d688ffb1ff46b348019002356a02cc0591aad015e02b8d5680ab01546a8405180a235421cdcd5b1aaa0e6c6a943059aae0c146ad42fd9ab60bf46ac42ff9ab60bfc6ac43039ab20c0c6ab40a5814a35421dac3b51ab5027e04f8d508147028c6a8408f811e3542296cd670a5a354a08dc11b1aa5146e6b0851b1acd1d5e3ab8d668e9b1d346b34541880e1cbc07c85408ae315c46b0456f8ade3582295cd530a56357208cc1191aa514de2a184070e5e14da29dc72f0a8603e429d453981f2150c20385388a33357428c8d608a7f150c20380f90e5e14fa294cd5d0a52359a1dcc3b91ab51e562a1870710121e523c6c8090e5e1c1c3c6479390121cbc2a18792908b21146b4484b909635a23a8c7511acd1d563aa8d668e971d2c6b3478b8a861c1c39788090f151d1e3a38d668e8b1d146b345758aea35822b9c5731ac11bf637e8d648dff1bfc6b247218e42359238dc71b1ac91e166b087851acd1e066b387811ad10a961528d648efb359c3be8d648f1335943c48d6085570aac6b2427386be01dc10a827282a7054c6aa414d829a35520a7c14f1ab10ce619c8d5882ab35640aa8d5482af055c6ac483f907e35a23decd590f7a35a23ddcd690f76358a3edc8090e0e0c4c3ed47c19ab21f046b247b99ad21ee46b247bf9aca1efc6b147cf9ac61f3c6b247198e32359219ec33d1ab11f266ac8d690f9235923e9cd650fa635623eacd590faa358a1a8c3511ab1) (q (ReplayFast.packedGroup 6 0x12ce4b588a2887301e43088ba1157a2e8c01f843909be28940d484b30bf616042fc44b384fe19ec492894d12961bc221ccba30cf601e43088ba11732355c2d4883f1752170c21c85f2893314342bb44898e662e02212c02908310ed60f282c882cb16dc23c4097812e024400f41338b6e215a098c6ff04ed04ae3208da8814b038c0784079814a2e6c0958abd00f204cc2128133173e02945cd8abd00f200ec512803d017a12cc5cb8b9d09f2152c2ba8ba505ba04c457481b916121d0407f888c826316bc28481310ec2242a099c133173202945cd8abd00f220241da8a24826702945cd84ab1745030e09985cd02ca229c47588fd091102960528b9908d2391c0618400814b2af4280845b174216c423c8e47080602945cf8079173a152c42d8d74876b12e45d140c3814a2e6406183b51745109e74b864a884b2af401d8b9f037a109a1dacb9f098213145d08a250a1606f455e8b0900760ed2061c0a5173e2af42a58b9c814b030c512871d093210942ec845b07f62e7405285b11c3211e46bb884b174a158c55e44998186289405e8425172e132421a84bf174212645cc85b108f2223e72384028e3b2e642628ba2884b030c2128ba1144a15bc5cb84cb174510960618a2509861092061c0c300f22af2212cb990a022af2061c8a1111e2e5c4ce8ba3014a12f40e186150ae22e6406186eb174a148c21289ad1d2e1db435e864b0e3a03da450c88f11232e5c6a88abc911f106c061c0a501862e5c21a86150ae22e745d28c350e120ffc2018ba70e0e391a061cabd008a15bc061845690b702942e98ba3173e2af42a586150dd6391c74b888f0d8e116c252885a911f174c51284c51732116c2528b9f133a2af401d854b0c2a15d43758ba51d2e204c5d486d30db2192c44781030a2a1d645c0488f82da02ac446c0190241216e01d899d037a0244584801f01fe038a052cba1174613045cc84cd144a029455e48098b8a2e6c404812b82562e82404c5c51012070c0de856f0ba2216c58440c38d06030a42dcabd173a03c46f780e30a7625a2061c0c3174920265cd8b9709622e8a370cb9f081210aa2e2c4eb17462e6c5d085c1157a07b433d8565007e2e742d385f50873248c4b588f9087116b65cb8b9b0b5a2e7a2c1c4dd0b06136c5cb8ba108b6169427e8b9d0ab215da2c1cba317421e743d18ba7104a3982280c0a5144a13345d142778dfa1692052c4df1746131c5cb85e708f609dc5cf803b014a1784213cb09076b03fc16bc0e3024102962f3847b08b60294252880884ef2e6c22d85d90836129405241ed97421b8c2248b96826f0ed403f8b7281f707b40f886f08187158c5ce40a580f202945cb8467016e00ec4ce8b9b08b6026c04881cd028e16e41fd807108f2007c43b813712e224042698e970d8a030c3cd86d310b6140432540c397422ea440c87bb1cad02ce15b811080f3030403c8a24814f19c4216407981b201e45d0819b1612026c13b407981b200ec5d180790b62024c2858b9709622e6c2e9809b08b6027430f8b0916e622841c38ba9108a210423c89ac812704a40c780e30ba2175c090407997462e646ab84ab097a16cc5cd8b970ba6063c285403b81662e8403c80c3172e010c01d81a90336289458480d5012500ee03c803b1b8a243401d8dd700f237142408b9b018602cc07d845b014e12942f081cc81f701e40598ba1173213045d140a7816e051c240802308ce116c2dc84a508f2363c03885df1d2e21d436e896f0cbe36da01dc0c3172e01e40598ba100762e0408180fd173e2c242ee84231b6a06d451284b709862e6c5cc80a708b6129201dc0c3172e010c03c80b3174207a407d8b0903a203fc5cf84230076025c13bcb9b025712d45d140fb83d2030c5cb807901662e8407d8b9b096e28940da8db481f7010c053803b083d030e03c80b3014b2e842638ba280f3109c03c811717020b5c08c8b9f1ac61b840598ba1025616fc45288eb1256171203cc4271ac61b840598ba100f2032c0538a25173600f405285c1111a22444bb88eb11f624ac2fa8583090d01e66b180c3172e115422184270dc2008c4cf803b03d2079c5c08b73020603ec6da81b5144a01fc03c8b9b0826136c4778b9912e2018c43180108187358c05984330aee359401f84271ac61b840598ba1173a36d42d38135036a289470a85f5124624944b5894d1146223c4a580a501861d545c082d70261030e2ee8077144a10cc5d08d5f1752030c5b983af1ab5030e13b8ba30cf6206437840a5814a030c13b8b729abf357c03b849509e938562ee85c30b822ea45cd874d014e01dc6af4d658866358c059857e9243359400845c58bea169c5ce44279ac61b840598ba1161207442e280410196385407f80fd02c62e7c5c081e90076109c5cd808116e60ec41d48ba917121e645ce85a70bea2e8c49088191c4325dc4ba87e89c2b02cc6b18e15089215da70ac6e101662e8458485c51ac604745c082d7173a169c2fa8d67924625ac451812a9acb367c4314d6381662e84371c55d17391b860598ba103362c2437081290aa204645cf46e181662e840cd8b0903462ba409a81a9144a024c0208015032616e426f80d302b22e8c1428d6309ca18fe371863f0dc1358e4128ba7069e03ca6abcba317322e9c6a9c6a70d9113963fb818b1b2d064e22483fe8167) (ReplayFast.packedGroup 6 0x127c2e2c0510b49145e28b8d748b83037c07081248b5f315407b4517891e17ac28b81f1158e152c62b45ad8b6a140228bc5d3091e145c31d85651ae916ae72b80f08b270d441a680f68b0705cc0e445659c32101228bc5d3091e107420d87650aea1c8c70c85b50d0614043ca83f48a030b9c07b44f9891e07c420e841b0c9238ac3b287f309f226d42ba89af0a96263a27cc1d5003a17ac2f8877b0f0a10de07980f1055a315213cc6550d8507c62478279083626c420e81f10bd631642e98e190c3216cc62f843709db1ebc243ce47080910de37d8e2b0cb616a20f8c41d083607c43bd86fb0ec907c60f88279083626c420e8437090e1d942ba8c5918b61bac41284c10b52317c35e8c48886f1d8c21b8c6089130d0c1a480f6890f1c0c38086450bbe1d1462e8859092e1b645ea8c5b04ae20b4415881f187a316462f85b30fb616941a3808a84f3106c13c82d98fe61d8a13cc7f30f021de43bf841d083638ac63086450c761c04381843b03e209e42e98851109630f416c836706e6116c2d88c37164e04fc2d2427998c231642f6827918be39841f3829f0f6e308436283cf83b60ab213cc84d187a316c1b38373098230dc5938c490bc204fc22d85b70b4907c620e841b093a273c3b18e2b18c21a0c37d848709121e040f88c590bd217b43f58d9112ea30f44bb88e5079a0a7c61082ad03b62e0c13c83d105b62b120f8c6fb139e31843b18851109630f462f8c5b0f2e09f43f3897512ee23944a482d90b62063c1e783d10f6e07c437742d998b6317c31d864505b23122244c5eb0f2a31641748619187a16cc4088c5e890f09fc21bc57518b2206462d43fd850a035a16ec97712e90b6635386c284ff1dfc3fa8762832f36441df413787ee14440148412807b196c394403b807a00ec2198079091104b60718124807b00ec5ce80fb02d62e6c03c85d509ce13b46ab8a250f3604dc2b786130aea2e7c55e8ba50b8e13e401e819705ba2c2413f8517121e25dc44f812c84ff07b407d861b0e6a0ecc5c04137807601e42738d5701f62e740f68abd0ac6152c5d28b9f0e9a1e2c01fc7210cad00ee55e81ed007e2e9c01d8ba5103e2e8a01dcb9d0076160c5cb856103da15c45d08825174500fe01d8583172e2e742b085250a4e198c2868079062a07b407d87e302d61e6c30d8137174a15c45d0803f0dea1ce44b1894710f613d427780b70b8a119c0d18070807f2e745cb85610076160c0f6852700f20c5407d879b0c3604dc5d285711742169c0b58b9b0b821494331850d007e1f8c390827f16fa119c16c812d01ee229437c814711d61ce449589630bea251c0d48436826f00ec2c18b97173a158429381ed01f605ac5cd80790ed61db42bf861304fe13ac5128197161204dc0be427f8cb60ff20f6c0fb04fe210441f8ba1174a07b42b38abc83db03ec13f883f157a210403c81ed086615fa13fc079090e184413f885c890f09fc5d28079157a15a42b38b971742139c6ab427f81f601e4422848901f6355c233884517421dac3f1816b173601e421984f5016e09fc204840b173e1d343bb87870dea2af42e287390346258c4a3843790f601c213fcba7173a03ec5d1816b173619ec4228ba10b56170403c8559086d03ee2c98501090e2e5c55e803f04fe2e842b2816b17362ea42e58079173a169c2f98923124a25ac4a688a3129616bc2d68ba309ea13bc07d85c50c7e066c07b812d1612177409a8187013116be13f85011cc116b655e848704fe2e840b5807909ea13bc2db85c50336068c5848ae9026a05641a74593957a00ec2438583972e05ac3708b9a8a032ea413f85011741160662a81d28a7f164c29f450b92de24b431a450190322e8a244c1ed1579121e03c827f17421404224443981c6007a13fc16b17362ea42e580790872185c301858109ce13b45cc8d57174628942858459109609fc5d2863f0cf21bc44a4897711f625d4243807d161204d40c583af09121faa2c0c07908722244308443988722e8a285ca250a162e6221ccba900f2204c5d2843909ce160444885708b032e5c0b58b9b173e16b4204867088730fd40b58ba9110220345d385b310262e941fe85750f1619bc36d879f06eb1f5c74b416b80f22e8c21c816b175220644b68ba082d70dd421c8ba300f2177c3cd816b0b022e8441585af174a0b8c3a7861b0f1a125436c83b30d0619fc5b98b0907fa01ec26f8a2486eb10e45d18079174e355c41285c882d72e042ef8439174601e44ce879b0b022e844158ba50b5e05ac30d84950db21b343a68b7306ea0e0412b8b89161236b409f8013003201dc092416b8b9a10e43cd858102d6160c1ff85b70fae1af22c1cae9174201e42c1416b8f3616045d0899d02d616a22c1c4e3144a06940e945818b6616020b5c5cd15d21e6c2ef8439174601e44158ba50e8a1e2c36c85f909be16dc2c18a250fb60bf40d2816b076d17e603c844907f917363cd8b81087216ec2c08ba10b5e1f6c19e834f17120a3c5be45af88722e8c4158ba5133a1c7c38c85a98da61b343254581887201e426e84e117322e5c4b983fd0fae196a285c06715d1142649b863488732af421c8ba50a1201e4308857f00f22af421c8ba50892142603c85670ad22e842708b96887301e421c8501174213744258d568a031b8c55e4439957a01e4308843903d9))))) (q (q (q (ReplayFast.packedGroup 6 0x11a405e804b01c20abc49b845b000611e42d885b7139e2524462892512e2035c48083df099e39824a4c6f7052a0a6414d829f05da0f641ab493791f210cc23d80ed1aea11043f68891110e11a415e80e1083a24dc6b680d703fe0f7c1428949053e08ec1568b7e929311a44a4494b85da2bf414c86891be1252637b82af080a18e44a4829b052a23144b88901099e1fd436e494986a60eb436e493781fe23e405e88ea925b15243894925918a23244b88947112a2404434810d09a200442a2898481ff03fc250490f87b231540e4490d809a36e247ec1d5042503fe3f68d75110e038437b8891088203b4157841d083611ec219804b017a23e423480ff11fa116c00184791216054c460490b809602f407f80e1118a23244b88947120221a426887610aba273247ec469017a29ec6b680d717620a1411c89cf11f739b436e40ff804a154407f84d11ca2021247cc0bd00961fb46ba80e10dee224407682af1c8e23e40a38c55053e0a54464894710f61014233800300d923e620e849d092e222e44b80f0910f11ec07682af0fda222c44384a0918f22ec77d8298910f03840128163020e22644a38887113f012c44f488b81da1fb44488d75055e11ec44584a0914b07dc10382c8912f391c2fd801d1cae1c04733488b81c21bdc21980250fce058c02580bd03b20214442888b12c2238c44b88c7120e044414a82990aa22294268801908d219e2448c0ed1aea1fb40608129055e11ec07088910cda1282475c46913cd22463f6815d094119b6012804b1cd219b23f6cd7501da0b1444887ec91d336046bb4891883e106c44847ed883e106c3f688c382da0b5a3f6c0e30fd9229e122824704251fb60768d75057e0b1445382af083a107c20d8121114a056c2f0816701e21bdc3f6829305de31523f6c8c512e2220c723847b1c1e054c05e808904ae125c74b81d90fda1692453c41f08362244071812102da195c07881b518aa054c17787b7055a02f411d81db146e288c3d087de914b0a6c14f88a398aa03ba450c6890de1227e05e8084900b193c37b82ef0f6e201414948918942038c439c5ed024217842f9818b003e164409f81d9031e0bd44dc485b8b62063a41fc3e70b01202637b80f701e20a6c06f8e228fff0764029801e8fdb1c0432547e782c6009407082f5009e095c14c808d1bc223123bbc17303a11d8602588728cf30bd457b86788e3b23ac47446f1809e095c110467985da0bd417782431ba917ee23b840483e316e420241438f4a0c42076c1f1083e106c0a180ec8be71784050813d031503b620e841b01da273c71545ad8b5a18622e6c3f50a86116c2db84790fa10bf649e8971120103b64e780ed1ae909661ec8173039903b620d87630d0618ec20e85f9091e03b417e85cd09f2101422d850101e6055c33c8e570bc2096217ec41b0e06192420e80ed083e17ec00f849d05fa04f42f9815701e117ee2fd845b01da20cc20d841d0bf2123c33c8e610f9a11e46c0425981c6055c62a8e570bda04a412c872e8ddf011406b46e38ba6063a2fdc63b08090bf641985fb08c60eec57e82fd00b517ee05080a3077d17e638087ff1c5513e615482a30f2903b66ba81f109f20ac420d80ed139e1d8a076c5f903e213e415880e101da107420d847b086617ec3718e2b0b9a0efc1dd863b0de61c0437d82e705da0a7c14b88c512e2240407b843b080a04ec2f58467061e134405e82668dc707c427c82b1139d17ee0f884f9056203b420e841b05d217ea370c1d90caa2bdc325467b88ce0fd22fcc1f109f20ac4076841d083617e41d3876305d217322fcc5e103e213e415880ed083a106c2fc867b0372273c3b185010b9919ee27c81f1056203b42f085f902e6107420d848f0bd611044e787631c56173437d820705ce0a7c06b80bd149517ee4e785cc8bf317bc1e581291596188427045cd8ec638ac34187950df503b60f8841b01da09fc158851781c61fe227cc41b083e04b2131c13f061503b620d841d03e2107c219843b088210fc07684f904c61d8a27cc5f9053e1bdc3b5812d01c20ac43fa8e2b0c8a18ec202846708ee1edc11d8e3d12de230c14b82f3093f09a436e42d98c7638aa076c5f91c1e17a427c82d901da38ac131c7f502870ac409640ed8f02383c14f86f70c7619243a2840508ce116c076801f093e050c09385e1027a16920a1c2b10a2e169409e814304c636441dd45178b3217841318d9107760efc187822881db11ec72b80e30bc21cbc15880ed1b22098e2f6812904b3057455c40ed81ca037c1dd83bf05da0c3c111829704c60964462821312e2078448080ed039a17b405f84d089f30b642e985e9108a2144715863b0c92101433d845b003e169409e8143024e0ac41dd41f1894213e4370841f003e106c20e85fb0a2e07c44228e2b0e06174c2f38441091e10cc2e646e18836107428b85e90bf607c44228e2b0c7619ea33cc5d30cf119ee2e984050cf3116c2d88e5683e3145c2fd877f03e219e45638545158519e62a5855118ad180e2f68eec8bf7106c28b82d88bf31bec3bc87648beb21a400845e98fda17a22f9c4630fe616942f4c7011c551736231847b0fe638ac322863b0de61c0420284670b9a169405e85b114a2035c14286dc8b9b04f409c8127017a03d40708e6309a1172677d82948b8f0bb41dd449f88c6) (ReplayFast.packedGroup 6 0x39163bd8df38df637ca71fc5b70fb938ee01480e107ee0a6c6ad88c512e223bc209850d0eca38de16f82c89c5319bc00e80fe9c471f9439d4e158f661bac35947cf8f7e1f3c2d24df18ed61e1c3f2873c9bd31a2402682f51dce0a626c9c1d91cda364a38cc1d900a6367438c4869803601444344b99809a0bcc11a829700e625fe464887b928e21ea2e6c4950946126c06a847b08660fd42e685b91183029437c866301c20adc014807511de25c446288c08b9b196c23d8de901c625fc15485cd173203d24bfcdc501c61ffc23d8df10142026c0bc816d003e05640a580c112fd37c617986f90cc637c2707c14b018201c26f8c0e307ee0b5c079811f0a1a0a6c15784111b3e0a4a6f4c6f90cc6038415b80290a2a01d447788f312e2251c4628963052a1cfc14d876b01e61ca437e8e569b2736746c94de183ae19cc0f54dd59b8a05f413880aa9b9b058c6f44db982ba042a67cc7f519f136de18987689b5b1be428a82b70e8521c64388010927b25c449e4931926218d269acd391a7e209469a4d9f9b3e23126c2c9630e71224e1fb850f112639742084d6582da0fcc0be492187ee00a449081369ac7395c28180e90b49357e3148dcf052e076457b805304ce37326adc2ef05620a426abc50d0af135460f282ca9a77002410f4cf9858a1d8a074cdc502f203a40904c618fba1d6c1a18cd1199a2054662466b8d0219ac3254c5f855e1cfa62ec46919ed315e2c48478987b371416b4c378f0e15e2610c7c50f0e214a5eac7c510a5035606a848e84b7014c57b825b047e36b23f8c7f10f51256e4b7895a97630f640e4466d82ba04a43364ba98bda04a42b64ba78df236a4395876b05361cfc7718294974b0aa42d748d992de23625d1c6550fa20aa439582a901e603dc072815702612e7e1ec83bc9733053c0984b839b2239825bec7710bd63502584cd911cbd26466c881d092632584498490b9df62372463c7c504f121de06c8a7c90e70364552476183b2364a38cc2431b59107e38c87c70bd633f220ec97110ed09de07480eb04ee1a4c2d2441b8df20acc17a88c7114103b62dc847881ab21cc6ba80d5092e106c20e885901da11ec219841f055e0fd423c85b9014a000c0708513009602f423486f901ee0a6c5be82951cda242c4c8876095970a6c5cc82a8883f35d406a84970836107442c80ed083e11a405e812d0a260adc6248a4f08f201146b685b718b62e0c3548c5e9307365c0cb487381aa11a420d841d10b235d4076876f087e110424b849d083e2c2455e898310e6144c1668b9f19f2365c6c884790b6204ca439c41b083a216424e8d7501da1dbc06a8469083e110421f8b09157a260c07188731595260e05e85ed01b22a9442d8a8090e7038c0768d750836107c20e885901aa1dbc220843f16122af405e8469092e260c439801f024238d40da815308f22a025cfc76f0dd617ac3d78d2f1a762e762d9861897330bcc1494b97827e062a5c4c16f0ed11c9e15487c90e4e18ec3964b81854a03da5bec68905360aa414a823705e63b9a574c0bf153b057404249b383fa083c16545fb8caa17ea4d7c7d104f1262610682ca930702f40ec81d704ae26bc1658ae913050b4e6cb86dc859b0b340fc82d284ef007407480eb04ee192a06ac0d51d2e107424b849d08362164076841f08f635d422083f508ce02f454e82b70a26000c3b089b316fa262254ec3f508ee19540968a9d01c6048407880f302de05ec5bfc15905512a76071812101e203cc15282cb03ae192c37e86ff153921a6098864a90c71f44362476180961be40708025056e1d84431885f10d225c44b78947110621d4464808700de0a6412a8233042e0bb41154ac385be03ca54ec1350b4a062c0a9435385360d4a06acac301da35d43b7843f0882127420d841d10b2107c05e8b09157a03542898a9d16fb035c0fb8207059d035607180d5159705bc09040d5817a17b406a8aa51596063a584c0bd0ede04b415b851318ba293c3c88ae9840e035a565c477090d2b0e20d841d10b2012c05e80ed1aea391c20f847b05662b0c07188730242056c5628891118a23244b88947110621ec0428001080a03c4233814700d92b1662a80f095870acc070802502c6144c0428e3102212af634182e30f212ae61d983af0db9292e1348d5c939b20cc6c08d848457076411549af83ca09cc10382ca81db03b4247498f82760c2a4b4c21d1cfe1aba07fce971b0d03b625080ff01da107420d847b131e0b0c15e89690df610cc4e7875f0d061dec22089ad0cb611a437584cf133a240411c868912e224f46b449ad939e3a5c6c381d50426269612f86dc931f03fc32d8d75017a012c37d841d083611ec2198925131e11a426788ff12de22dc4ce82390d12267e17a821e933b0764736864a931f35d420d841d01fe24942f5849d0cb61bec3708e971b0e095c0eb85651352262c1428272930b0c244dd497787d60cba4bac7c51b5125ce22d840492d31bec3bc87f50ebd25262e98e18920b247c482493785ea2282492c6fb0ef21fcc3af48f984ae0c244d240ff81fe123a3b0c0e10ec1224637b829f1bd5221e3b987108fdb058405c80888b93013c12b808c81ff12843f680e10dee224407682af11f202f423480ff18aa374c14f85c910f103fe47c843308f603b46ba84410fda224444380ff004a)) (q (ReplayFast.packedGroup 6 0x25ae2d287031ac5258657b805304ce1d820a2c0e10289257e14f83c50296254672688cf064125360138511021304a4084494784aa095c72847178dee0a7c3db871692731fcc3bf875e926b1ec4389493387ee24d403a49298cde1c043fe875e924f0584042491f804e14546e6491d8dea198c1fb8e090a1618d4477894f119201d4208871300161cd414a491b85662242471c06b00da08cc23386c691c3238c47048d791c6235a457c8e3115d004648f801091eb247c47a4635928e18d22fac9470be9078e4a381e287f325841fc491592c22452484c96112bd23464b88950916b25c4468485f92de217a459c929124d199e4a6866683e725340f9486d92d621b2333c9390ccd18d649986348b0f24742c348b19236161a1fcc90907f107ce45a81f290db22cc0f941e39162078a008c86d0021217e42f80109bd3375c2174ddb8cea10be21780d50861372e6f9817c883f16dc20f4dad847237a2434c05510d1224e33188928cdb02e43364c6198c221726cccdf10ef51d9e3b38d9c815b19540564d5b8cc636b262bc0e11ab5308633780fe884b0fdc2124ae39d2e2b8a44ec7f3113921be6cc8242821f145408747a78f4e21ba27dc7e311010fe61fc84fa88330fdc20c441787ee105a5cdc0271bb5104e1fb841288230fdc20849859cda2612492c66f1249123602a848c95e7375c6e5422f83b208ba118c1d9046123ce0b58b9a83c307540f041eb83ae07aa12dc1d904b523c6338885891db099412e82128fa708dc70a42798086048207cc0f904f20fd43e3c0d509b61efe22d8c5709491ee611b8e4a84f3196c07c8e9715e623b437d866f01fe1b840ea87c709b6112c22687b90d8e09e412487bf040e1f4a3e3c66f01fe1bec07c80d5017a0fd422d84a50ba617643e389250d0617ac22b8045131523b657980d501f210cc1fa846708b6136c025847b004e198c03a88f3128e258c4788961110a23b44b788ff0df202f4043808509a239cc25285e70bda1f142ef8e6117aa36443b582b3070e1cea579c65b01f20354219844915e61bec337877b0f8e25ce4b984a495e7012c05e802708f6198c37c8d7d11da23c4479896f12c2251c47f888512c602140ad83f508ce116c26884d3094a179c2ec85df184220644158af30e760abc3b44e4b809e1a2474d4dd5853603ca463ce97118d34ee349864a9907097c1094c61999e33244158cd2935f14b428149ad8cde0abc47c85270ec9261633789cf093d2486027868905e608dc10f8edf052123e633782af056223164e78912916f149c2bc47d38cde1bec37082f31d2e195432581d503ae084c4d6828111f11f1e2ec85df0ebd1ee674b89ae8e471a0c3c945cd8fc6206c3ad451b817201aa0a2c2b7052903e62e6866f0df6125425180d50cb6267407c8723118a0514341877908ae17ac37580450aca146c4eb8d450c961b443498c0b0f720b143aa82f501d20c4464447b99b8a318c1c1817d1baa085600c811e828b05142e6865b042a37922e2c64b003e1a4c2e2451b93ae16a210ac723092a1bac2e680f9118a051432d86fb09461ca46d487c10fa60cdc30c851b18c1051624a85cd01f21c8c462866f0df6196c4ce84a301aa08ec0a286830ef2115c2f586eb042a15945e241458b9a19bc37d865b133a0bcc391823b0d1203e424a84a30936035423d8433130a143429689210fe6244c162811b022a22dc4b788cf05e61ca46d4829b0f561f1c3dc83290b4a0c240a38051028922de1fb88ed116e34ec2094921892a173407c8723118a17ac33786fb0cb6267417984a31b52248420285651c2e26e44d1c7a10fb9248646285eb0cde1bec32d899d05e6192c2d4869312261f741628e170b660c242348c82918b196c33786fb0ef638ec2938729124a26143af86eb066e146a391c0f91b8a173433786fb0cb6267424a84a301aa38a407f801b0bf6231449089a30d061de43be872308ae17ac10480451baa37cc0908755023d37ce0b68d65079227024d1c5cd1be524862e6866f0df6196c4ce80f901fe23142fd801b1c52371424a84a301aa0bcc49089a30d061de43aa872308ae17ac02289b91baa047c0bc83069347173433786fb0cb6267407c80ff118a125425185fb0cb610146d487c50d8208d42f5861913452486179801b0cde1bec49285eb0c3226e4490868308ae01146ea80e9060d248633787650ebe0b143fe8308918b196c37d877b1c76149c20287650fa21efc36082c505e608d445cc309133503e632d85cd092a035423d8433124203e4462813711da25bc47f88b90ef2384426748b98df622e2462c0f90cb6173437d877b11730aa4394451b8cde26744e785a905ea26ea07cc5cd0cde1bec32d899d12421a2424a80d508f610cc07c813711de25c445c890c81f319bc37d865b133a0bcc01480e107ee11ec3bd872905362614286851b082623bc4b888c51ab60a4415780f8930b19bc37d899d05e624943af86eb139e1ff44c285a89243196c2e6866f0946035407f89210fa238ec2888e4b0a720aa47094e3b8cb61bec3bd8da8924317343378e9701c21bec32d899d01aa11ec21982f31c7604dc47789711172231411a804d121a248410c863104aa3a34728c9cf0db9392e32d85cd0cde125425189250bd615944e84e3b8cde03fc0eb8e970cb61bec3bd87291c7639264e782710db9) (q (ReplayFast.packedGroup 6 0xa8c0f142f98566194c4d9899d18b613f438242f781c60a866ea8712853b1dbc32787af0fca221c6b7855918aa0f2441b41e39cda1a5c3b0824111da3cec1f18c550172356205dc42b1eba00a428886f71ec23d4c7ac8e7b1132120c07082b1112a380414c82f705f20bb414a829d05422344754816307ee223c02581e30bea006405d44838cde39b473c41e38c9e3d5a05dc0210096250438a80291cda193c34b87610466095478a8083011a02dc05e80bb00c6120c2428eb50f5e3c4c44386b703c6141c28286e710da22c27a9cf5d0cc63d4a7b0c0e11cda014c6ce8f5b0ec208b415882ed06660ce414c88cb1bfa04440ad80b5002a03ba7aec671085a375c0118015002610a42868d79085639b40788f5d053e380c7afc2690dbd3d767ad8c551cf6012c44c87151ce23c52701cc571c0639ea7adcafd1da13d5e3d78f569eb339b41348da29cf7038473d4f578ee622a44a78d6f028e3154094815d017217bc0d64f5587720ef4157815b02210eee57e8833077507ce150829d03e53d4e67c82b71d8a3c3c14d89651bfa36e42d74f518b2a11e27a7c2e507d9247e070891e9e9b19bc7384f4b95fa09a41154dc382c6370a73dc1631cf5368606f8da101c53d260468f419de60e3a79fcdc500a6099c79bc17d01693c5e0148511082d3c4600888ca9d8b1bdc67c876f028a0adc700895d0e7d3a8621a81369c0b038c7664dc39c0a04424abcafd04550d4e14c829505da0d4a278c637080510ae4ab86f7009a10ac14f82f3046a19c46bc842d1bae038414b88c9117a1ee410c8e9704aa1b7a215c42b12ae223c32786711af210b40118dd709e23cdc4ab888f047210ac2348671085a375c0708d7900460054214850d017a0adc078814718aa01c40ae88751d5204423f8cf171bbd1abe77d829688573b24327868908561edc4868df712763c44750451985fe1fc2215c42b1d9208e44ab86711af210a4216850d002a375c28c82b707fe03c4233814718aa02e46e18db88a33255c338842d1bae3b246bc802309e23cfa215cec90d121bdc215829f05e624346fb86ae88571bdc4ab842b01c23b2475982b71b5a08e402686711af210a421680250a1a146428e8015087a11ac0788c551e52057440081111c5e3b1279ecdd7014d3cd613880b49d4b18dc7524957911e1a2402683f70dee193c7a086630a120c6c11c821d04aa3b0449d8f3507fe119c79e48579066215a357c2370f6e1a2432788cf1276253c1918ea10d5e1c4c233882d12ad3b1634488bb1d8a08727a3c50d0249221e32788869e8b149c0924f438a3e179279bcf33047201343448f371b4624ec12a8df704393d0679a8f3f9e7e100a42bc77f10ad3cfe4e788809e7b1ad43d78e8e9e6b223c344864f07ee1bdc17a8f350cc60acc31a850911920c6c14c800d1e153cee07182a301dd221e3d788869e7314342bd4f3585ea223c344864f07ee1bdc0268239043e22ec6fb893112763cd279bc4690d62399c2014f358cde3c4c73c8f338c72100a798c14700e13cbe28687689e5b05840414f2b919236bc20b47e785621f9a62fc50d18bd3ca60a781570b493bfe05b80b91dfd3c9e0a380a49c471db47114f2591ee3a2c0434e53886a3a5c7568ed71b4617ac0138481017a09547294e598a1a002c72c81269ca7394c2684f238516037276ec66f1db93c8607082b105ea0a6278fc07d00dd1ffe01987fe9e3b37dc49d8ea09e37051c07844f184721a24026864f04ae058c10e88bf1bee222449d8083016e02f405c8eb50f5e13c435a4f1980de37e410e4f178636259a78ac15d0172020a789c7af1ae63c4623383fe9e1f33e46ef4f0d809a1a24785c239043d031e063802b008d3c2636d86df0fc609541c94f0782be0f241c84f0582be0f241c64f038ef61ca2780cd9d0dc93bfe30984f49df31dfc30a857e88db11b42324ef59b3a3bbe029822c9ddb1dfc30a857c9dd702dc0414ee782c6020a770c21904aa095c5714edf8aee1d542bf4edd939e3b6e74b86da9db309546d14ed78cde273c74b82710dc93b56026868900e637e410f4ed382da047a768ce6d04d21d82767c8d712b13b366e287fe9d9721d472789269d7f1f8c31f422f88060ffc052864d0c72197472384670b721edc75f8159045e08c4140825289e3119c2784ec99c8e11cc2004ec79b3a1b7a762c2550c7d3b0e20c8e4301093a3e6cb863e8f1f1e3c1c64db9825236e267cc50f1d1d06362938cf8830b06342cc81849d831a242854ebf8d123a84498893e9d431a247504eb78572057c0884eb58c2e13d2759c6750a4610a2758c2710c7d3ab674b8eab8cde39e2215cdd70a4a10aa753c4670d693a9631c86e492fb253c4688e4f12fa020c41b82550fc61b92751ce971b2e1b6a74dcdaf08313a666d884168fc315fc2bb876b0a1a1c4c3f0841892af184427748f584e202c23f0c8f512ad1f663f0858f0fb13a4e1388e919b2e360a747c50d0a26375c2154e859cfe1ad273cc7f30db539de2cb859d0a7139d612e822c9ce7098436f4e678dd61fcc4404e498cde3922732c6630821398e0b68768924f012c05c8926953b012c05c8a9c9cbb076c0794e51828e3af2725c0b9031605845054df380261d826f8c66f042623b4163803503d5373628185a4928f19bc4a349718fe61b724b7c257043124d637b829f1269) (ReplayFast.packedGroup 6 0x82410381ff05020a1413088ed05061b1c0e880bd0fce11bc5438171094939ce74b847b090239ca4d2ce970cde273c4d24fb381ba03044f68a99035629927d8c2af02e62e2407e8b5c9f5f076400f8fad88be11e27d5c0531b3a02ba7d4c76b0e5a1ca43e487710df53e9e094890d17493e9607081109f4714342878f7e8a6b14d46ed4fa1858a047a792c2f90902009c7924f9f8bb212927cec663190537d60278df504311f363e685bc9f37051c1944f998c96267417d8e968ecb19bc3b24f978b4212927cac65f1e2e19c27c9c6fb0e493de606a8f789f2314c47bf4f8f808a036c10584569f1b143428985111bb53e2e0128e7a9f13095c7c342fb8d12095c02782fb0b913e1e027821c9f0b36bc4b18d5a9e6b006400a8f3496fb1bac5be4921853e24821aacd8110660d5274ac2b71d293e0e15e87f50f02244a1eec2bb07ba0efa7c0c6891c153dfe338842e8a170fdc331850a90b319d442c4f7d848608b27bdce370e513de633a85351bae10c26cdc04b1b3524c637b89309eef221472084189ca33944325462b8c56217a79bcdc504e23cda44dc255113636727bac5dd0a75051637c814492fb02dc060897c9ee7005c6104f7188ce01c27b7c7ab1edb233c1944f6b81ba02ba7b4cdc502da3c6277ac233046a3bd27b3c1cd0132074a7b2c2ed05e2364a7b1c2f1009a14227afc6eb1d1d3d7600d8c209eaf18943584f538fca3ce63b8873c8a131a2410f44158d12013420a85089e5b1be415982989e570bb417a8d9380a6364a78fc46900e125fe4bf82989217242c14c4c5f8242317c08f4f1980a6367405a4f138b6a063a788c7030a053c3e49e86b09e0308e47634eff828e0732763c04d1e313b160298f5a9d7f19342014eb5858a149c5c443538df20adc1a94e8d8eda1bd439c4e7584aa0efa47ac17311e9399e2d987dc87df0fbc10383f09ca31a642d24dc381c200946e14e1f9cda3c02703c2b7179537c605d8c349b673afc39c4d5995961dac3944cd7883236c439c4c839b6610625e5c6f901c200a428a8f2b053126ce728832692fb05cc058496591762432352c6f90d49238607080291e223c82461cdc5118522c62ea861c91471e4c171811e910f05bc08f451b8096052c28d486d9b4609b464146e78096051c62a80b900d91a963a1863592c625746d78e010c691a8e33a8d868d3b19bc16288c48c6b0a64283c00b082d0c56322831489f7056c0e444eb855203da241c7f5132d10ae01280e11cf604241ec43158fa21954154872a85ef056c6aa422f98aa121479d81e3854e084a0a7ce6d00a63674116876106660ce407b40bb9eba0fdc447864f08561bdc05d84030c6e19740a787b703c6038c70280f3004e0ab4173857f0af61434293866305ee23bc20c8481045e184a17bc29f1cda1bdc70088d112361c4c134876d1b2e1b920f1c7b7053e193c37b802903c63d641778c571c9a233c4a787130ed60bdc79c8e0285ef3d647368d9d04761b946ca87f283c739b437b81451c0225746ad87e30db5053e05d83ff08061974329842b1cda223c0f180e31c0a02940798c55029e055c19a82a306963d2c34b822b0026016413288ed08f209ac18a84eb031615dc08f82cb0a4d078e05d83ff080618ec31b8f5d085639b444781e31eb20bdc241847108d613ec2868e1f0a0e38ac372875f03ca1e14164450790061ff4282cf290b5513ee37b842b0176100c1ff8f5d0052223c0f182f70906012c7368f5902c60ac407083f71cf6226444a87150bea3804746829505da0a6c27d84fd803203ca27dc04b0ec2095477f808289073d64233863b0c6e39b42408e670906143449c87af0db6347c3fe85b70fad120e158802901c2193c37b8e7b113222546d789411c02106414a862d0d5a1ebc385870f0efe342217bc6371cda3b1a0f1c0290c6e39b437b85151ec23d7c48f84fb1bfa25946ad40bb9eba10ac736888f01760a7c0f182f70cde3d641778e790c6a256446b823b1b290bde3db829f0c9e1bdc3318cf90ede1c4c4a7895b1c9a1ce448d87e304d218fa0f1c29f03c63d641778c571c9a08ec4678d950905078e3318ec481773d740f1850f0cde02ec2158e6d09fa10ac05d8e0500963d740f1850f1eb219bc17b41e383c619bc05d842b1cda141427ec5070c6a253c72784fd0dbd1a161638de089fb10ac7ac8f5d1c0a009c12a826504ba13c427e80cf04d518d62158e6d0cde39e43b9888f0f5e038c32786f70541141e2158059017638147ae888f086a12042348cd708f2055c71a4505885602ec702804b03c63d643378f5d05ef009c0718e6d111e193c0ec86f7003e00d4016824109061ebc3b982f709fa02e40b085ef079225f227ec66f085639b462a84851e760a9c6f88e27133a1a143a286da89e3012c05c8f2c890b038c45142f9804e10d42408412848339b411e8e7483c71dbc7ae8663085602ec1fb8e6d111e193c37b81e304820acc787896312ba18d446884f10dbe099411282f70d3a1a941598b8717960a7617182ca848339b413484030c6e1b7a0f1c42b01763814025876f1eba198c01380e307ee39b4447864f03b21bdc7ad801f056600b4787896312ba259c4ad8daf10f618d470088d111c225ec20b841909e20a7436d86df0fde0bdc3d586a30d3a0be40f186a505da381c78f8f0883c739b434b824111da)))) (q (q (ReplayFast.packedGroup 6 0xc5c62a8cbb039a3d9c12c816d180e0dc403443178cc632ec18e8aff039a0c5c703816c863b02dc213841d0cc62b5c0a381b516b622cc39f89631b5e105c011800100123c6411a806a85ab2a6425c8d2e84fb0f1c62a412f802e15cc2ba8cbb03de120423d86830ed610cc228812f0ef61e2432d82d50eee09c4064840504fa3a5c69786df104e19cc69982130e421b040f0427d8dd634ba097c1ef090215d42b9801715ae1a0c3b58433063a0b543c6817305c604ba0f7c0170aea15cc3b584331a1603e40f7827d0efe0c763c281a884fb32ec33186f5082236bc4b187390e7e0abc4db41ef8ae615d400b8d0b01f234a417481a9109a0f9c69987b70e1e3a5c72386c5079e30c20d4c573002e15d469789d115ae1a0c375878d1d2e391c337864b0e8a1d244d8812f98b222cc5ad40179aea0cac00b81a90ae610cc0978cad1a1a1dac41887870efe198c37a84111b5e258c39f827d0e7104be3418d750656005c0d485750ae61dac219848108fe12dc25a84a919ee32f469583fb025e1e1c3bd882905aa34dc0b98f350e4203ca097ccf713aa04bc40e88291a7234dc3838e9703de19bc57a41ef95b21dac16a878d1f620b8c62d412f8b4e2b6467b876b0efe17dc37a89231256109c259871d083a122474b8e93025e3bd45e180710d820c7469b412f85b6369c1e987e303de01a40974489927a107437a866307ee1b2c7c0864f00e21adc7b4831d00523d82213c66311de257420b873f00520abc731432b802e06a42b9832b096a32f40d58ad886572b3c0d58cac802f005c6ba41db83b6084a00bc2e9035215cc3418433002e0cac3c38847109a18fc44082550506109c6ce826f091212dc25a8a9b15b234ac69b804501321c3c1098b5d1866076c0cd8d770f6e0f9a244c66307ee341c2088d1111de1c3c7c08c2d1aee0cfc0ed8248884f009c24083cd9afa23dc7458d9a86571a0c17480170f1a06a42b98433065612046be8daf12c60f341598d98879b17c41e682af056e2e221e6cc4d07420e7431f432b802e17c40d485730ed610cc16a88f502e6070479a80f085ab198c3f2806902da1da41578f2b0d4901a633180290572105c6d8873c802f1a0c2b981a90ef61dfc00b82d50902109c25b85f105d211441e686f700520fb452483f71e563d8407b804d067e0cac4708af900d22e2a213c9cf09123b5a1e6c5f107990b563bf85f10ae610cc16a84130052009c46142d585aa1dac2b9877b0efe0f0c00b8e5b12f620d474b81a9138e19bc2288e470c96035c3a285f885ab1dac2b9877b0efe0f0c00b8e5b12f620d40d485f105d210cc76b83ed05a90f360b6842685ab3b5c62a8a9e835315cc341876b086611ec07c80d508a206a41e682d505d216143bf801707da3ad44e780290bf2122414f80e1082623bc06b8e0111a2357c49a458585d211ec3b586630f1a1bd42088d9111ee36bc74589630e7e1ce415782b9070a0e0c3b4816d02e2022425284cd0986116c67b42d58352114406a80f908f615cc3b5843311ce1dfc33186f5082236bc4b1873f0e7226fc266827d1592299445989f90192009c0258ec284fb170c1b682d504fa16141e849bf8efe198c37a876b0e721cfc1578cbd136f0db474a8b8891cf035407c847b0ae610cc4738663082236bc4b18e8d1032207465e48e781aa03e400b81a908a215d42b9866f156e239c0ad81cd136e2064375883119863a5c72389bf15eb1d143254ab7835215d42b981d3136e13344188a64936f03e41e687b10ae626dc3ec8d36936f0f3407c85731c8e26dc3a289d50b510f360d48575079a02dc2c083cd0986133405b81a901aa03e42b9868307ce0ba42fc878d0e8a275467b83fb0b510f360d4845101aa03e423d85750ae610cc1e68017156e0f645248a9e906b1bac3d784890fc620d2213c78d0cde1da416387490e9e389c109848903aa109a54fc0f701e2029414d80df00520ac437b82951b3e104a524c34103820d245248a930e1e2a7a55bc58111ce056c75c48e793f220c44738b5c93f32cf4473c0d701350f363b5877f07ce198c37a84111b5e258c39f8739079a2b2445989f914c922ce157815b01fa1da21e6c5c306da0f342c2c8e511ce0b7445987e90b0a17da4fccb3d036a0adc05241a988a2035407c847b0ae61dac21985f10efe198c37a84111b5e258c39f8739035227e457a8f23156e066c0d58d34835306a42668ad893f311442b989f913da3c8c55bcac9033e302455b49f981f211442b9819b035627e47918d35967a302606c809a93f3068c0d5819b0be2284453289f9109a04d454f8a9b0f6e130453d847702b12bd62f880c113da2a4c0d58a65109a20cc54f837914b2068c387832f06562bd24dbc7b1181216ec3ed87010f4219bc74b8e47133a192c17989b68bf31a0c2b9801709123a5c2ba82e90f1a19bc69f8e470dba17e43628d35068a0f3c40c829f186517e61a485bb07da1f6c1ce85f89a7f19bc2f881cb13633a5c21986db0dba11ec0548255004e366c721841289131bac3d78d371a721f6440e84891979005e2f885750ae61a0c103878d002e1bac4d84c099a7e207466049b18f5e34dc3ec83e5197a207469c874f139e1ff462d87d706d216ec604828503a5005e3378e471d2e1bdc4d28e731f6a1b743a787450c96005c00e89b1056204927dace971c8e) (ReplayFast.packedGroup 6 0x3f456043a98bba0ea4211829f055a30a42ae8ac088471ef418187a887530ea41c143d380b211921d4c7b7053e0ab461580f702a61f7a1c1cc5501e21f3472b433780ba1d443a3864b1cda07bc00b81010bda0c7402e805f0ea21d3404f87470c961d541c183e70b02011462a80e10dee1a1c19b88c91e423af462a825907ce160402286f7052e0bb41fe83b8866f35540ad8c5507ce160407086f70e2a2504026833704b20ac46d68eda866f02dc1f3802501ae020c0428da71cc20a1473884b50952193c403833707710e0e070829f0dee1a1c736832b85e60a5c15ac8c9117a2432080c31d03de027c02e874d0ea21d5402f80170d061dac21986f7020215b45688adb158e2b7c4ca891109720ad415885cb0fd627bc76d863f04d225e4022864f0dd23b0422b866682031bdc18e878103de027c02e874d0eaa1a0c00b805f0ed604a4756864f06560f9c2c08c551aaa398405b804501ee056c3d5833705360a9c3898809129e0ac40808e4f04b20ee412a82850106084c02782648657193c07086f7053e1edc389894f1c9a315c14b82f31eb10c760f7805d0ea21d1c34180170bd61e5410682e708ae14bc16a80f3003a0c74202864b08ba395c44b879f0dd61ebc6a1431d87f6391c375846919f50b5610082070a0207c40ab85bb05a907be02e80170d0617440f785ad0f290c5e2da80f083df07bc02e874d00be0b720f7c05d002e1a0c13d85d103de16c40c781c3062e03c213dc4230086115a0f7c05d0ba2027c3a8801703de09ec3078317803a01742e8874d0ea21d1c02f82dd07f6192c22e8479112d0b76440840484f704a40c7858d0b620304475889683df01742e88017034e21443c0805d013e1d343aa8683002e07bc0e4814718aa03cc14d86f701c20ab413d820303aa19744648457003e101443d80030092119c0368b99017a1ffa16ac3fb1c8e11a43db823b04a62eda13dc6f701c20a5c62b85c683df01742e881ef002d027e02e874d0ea21d54341801700be3de429980e308ae010c022811f013e07be0788f130371027e0ad809f004e0be424088f71d16227a097c5ed017e2a2204fc16d02fa17b4097809f018229445208383155104be00f80938c8e1b6a02fc05d002e1a0c3b5843301f2035422b8203041a010c3c887550e9a017c049812f01c6047c05080a902da05f400f85ed136a27741c189a8825f176423d81370a72396c0738911175210da049c5d9094a166c231845b0a72038c00f863d0809017e02e8683002e03e406a8457041a1e443a687510eaa010c10185d908f6017c01382f9094a024c47b405f8bb2017c071811f034e05b202fc5d90a72162c073818f086d017600b86830ed610cc02e805f08f603e406a85d308ae07ec101820d0f2a1e4409781a9026e396c4888ba90c1e174c0d480f9093619bc21b8e570d2617a41648e488353230c07181a79e2603c2097c05d002e017c07c868301aa115c1068795108a1e442e9847b004e0be425288f70cde024e2308e8b0dba09546cd405f80ba005c341805f008a115c7bf86711bae024c4228d8f0c7d024e00a812f01261bac56c412f8252070c07840939d2e363c36f40658b6211e202fc06500be017400b8f7f11e2375c05e89ed0252024c0dc8c55142222cc0408163149e28fc1d4826905e62962049c05f00d336d47bf406580be2a1c05e88f080bf01a4032805f19de1314686405f80ca2b3c4e38069002e1a0c22b8043041a07ec02e84330b62024c02f812f0f2630843758d0c825f212c42888450ef234446568d130cc61e5c16d827b082223dc745863f025e0db41658c4c825f09541e888f504d22394013804f05ba02342e787e880cb01a400b868308ae010c10681fb00ba120425c84ad19ee017c0978851108a1de465e8ad90c7e34e40d3827106e60db45ae806518b504be3c98e190bae1d042538f5c80d3005c3418457150e12040348a7b09562a6a034c98713da010c106805d002e1a0c2d8809311ea017c03487930c323d446104069841a07ec42888450ef22994550836d06e6293c508806585a205b202fc5b10f2a1e444228ead0cde3aec23c405d802e1a0c0348457008a017402f84cd00c901a603480d5002e0174567855d1a0d01a602e84b5002e0196695855d15b1017e4f6855d1525017600b8683025e115c0228a99017a005c341812f08ae011454c80c1002e1a0c0978457008a2a644e9806915fe074c0e5805d00be01940b68173178203c407b802901be0a6c19f801105620bbc465829080d3005c3418457008a083456b843300d2342c07c87951186315409b88ef1c0206a45ad81d1116622446c841a982e6060e158889080d3005c3418457008a0b5200bc5730aea005c034812f81aa23c46858d2f09722a647bf86711b1e301c36f8e711ebe3a5a034c0170aea15cc034812f017e036454c412f80d215d42b9801715ae04bc54c80451e4632ec0cc8b5b03de0f2c1e481831f66081c69781a90dd60fd42378ba283df15cc2ba8017025e2a640348ad7008a3c8c65d819916b6026404d876b0f0e1dfc37a8663180e10cc31f87e31b2e1ce41b483630c6904be06080698ae615d400b81ef08f6120403482e905aa2b5c0dd81c116b622cc62c88c301e236d400c8f35016a09bc164406983de120423d85730aea005c3b58433025e1e1c3bf86f505aa)) (q (ReplayFast.packedGroup 6 0x19c457940bb817635841ff456586de0d9410c41418282050a29fc3f70cc6382a283c52310b1139631b863b0ebd117672386c287a73804790414f81d225aa050c5750ade10cc2ff86110c2a182422e80a107a623c4272814f0a7e23c42838dc5024a04842f98507003e03cc0eb82a30595053e4788433029e14fe0708504829f10cc478850708a2198c1fb8dc5024a0484157853f029e3b6c6c1864310cd053e06086f508d2053c6d6453f80a636741208f6a829f1b2c32786f5000a003403788751d82053a283c0df01c6141633180290a2a105c72a8eb689cb19bc49c89290c921c0c2728ead1c3e04046e280e90b4a015421c44e5893614121e9c0a10aea15bc2ff861107a619bc49c869b0ec618ec27289730db513967bf8f79002a00e456182c887a718540b08611017e15d42b7843309120f4c06a84470a5e284450d8731142d02862b784330bfe184430a86090fe602846ba84898902009c6be88f71d16249a050c7f30dea1fbc3f1843311e21224283843701c6028221bc6450d2a358a050cf2b08661bd4478850709ca14fc0508055086e19046b1453f88661bd447885071b8a14fc24d8d630c92007a29fc4330dea23c42838dc51e5610dc321801e8a0f198c014851505723a643a144e591e2198c7958e07187912260ad815f187911762ba856f0c2a0f14244884910821fbc22e8f6509ca141c0af80e90615141e2ba8615078a1224424884108ba3d9427287ef04c6141a272cc7f18ee1c2463e445d891221044248615078a15d42ff861102c2141c1e984e509021684252845c8a0f2d0c59d87091689122630a83c50c22122405f81610a0e19c41e980d5088e3b6c3db852f1432213c503452f81b60a1431f45078c2a122430884330bfe18242978507046608ec29ece471aed14be0b080bf078a179c427853d0fbe3a5c297814b115206ba29ec48102c2167c2d184a503162ce2283c6110c2a122421980270902058405f83c50a0e1edc17d8e6d0a5e233c17785188a5f120472d8e4f1afa0224337852984aa1b72283c02709023b2c28344898c2a15d42b78f650966122228cc9b30645141e74b8e470d86052c0608f708913257c24444b384763a5c77a44898dee0a7c48d8293055e1d8a22fc14b064111766558cb30e1232d221bc6f505663c2446e8efb052636846ea412b8c6e04aa1e9c6710752061457943a99af215bc47843839b22160a13dc1d711f906ce6fb899e8263076400f805700b204c472840b5847211a476a405f8cb61cac324813108be007a02ec65b0ac9005e00b868300ba09ec02f876b0866024c05a81b301c603c40a98c55029a196c1fa80f305ce1c6c39082ab070611bc1e983a90a5a14ac33186f9084e05bc08f8c5f055e258c5d38daf0a0d109e37c866305660bbc211c6350e7d10860b7899087a71a0c13d85310bba17442998457023e1c8c0fd8045059626421d4c5a50d1a0ea437086c504920a0436f43a98ea214dc210438388f208ec7d7859f08be0bcc128830f1336007a18ec29b02890b562ca859b0a750ad637581ef83de2ed20d9c0b50126005c02f805d0cb60fd423381b30412080c2208ba51cee0ad43bc87470ea22674026824905e608d40f78c211172394a15ac53f0a7907be2f584a70dd62f120d9c09307ea196c05a8683002e017c02e876b0866115c21081b3056a1de43a3877d0eaa14a42f58e1903de1bac4ce83f508ce1a2411c8d69127624fc6fb89151f4e15b20f7c3f508de225c37081ef0a8603d40a687ce83df0aac154823503de0ac474b886c83df26d40f78b84856b0fd432d853b056e162c2cd86ff08f21b8407086f905aa384c5d382a9159618b415a42d58f8a1ae42f586191bf6192a0d9c09307ea0174210805f0b1216542ed81ad88f23b6a05ac09300be017400b86830ed610cc2f680c105aa0e0c0948ba91222245c48c8ea912b6240c43d88af016a16242ca85d1062a115c210852f07ea0adc1d4846708f2042c39e81b309b2057c40d8ea2816b04a42f680b50b1614ec3bc86210752196c0f88ab4816b06b405a4315808a27ba0d6c68304f6115c29c804501ce0c7205ac3f508ce04a406085ed0d0609ec2108003062a0ea403681ad009a056c0af826701690ea60a3814b09d50c561fa84670cb60304024805510d201b423c814b06290e0e16a80170126017407186831d9a17b413d80f107063c4c18e804501ba0a2432d81f101e60aa411a82f302b204ec5c6438381c616242cc8159066f0aa407942d58126005c02f805d0ed610cc16a80d9066e14c42e8812e866f1a0c06c80e304f60c7632d80c10bda03c407981f11e260aa44c581590272007a16acba901c200944888ea9021104be240812e83df1aec6c341018dee03841e9409f8426229c15381e081271a0c00b805d01261e2c3c88abd05aa0b9c04f810103de14ec2e882b7053e308c60f855d157d07be07380f28203005c04986830f220b9c32b409f85ce195c04f85d1031e14ec62a8dee813f0adc3018c551aaa37bc7ba4093802e017c02e876b0e8e1d543a8874d013e07bc18e878102020e0c0498336870717b41d483830c9a1bdc070829f05e6391c14b87b71d110e0e31c8c551aaa1bdc07085dd1c8e0fec078801908ca0e0c3de851907a70ac46d643a98c7217b472383fb0cba11a41e983a91aaa0a7c1568c1d1642) (q (ReplayFast.packedGroup 6 0x6b63bd866f0df61d7c4e785d50eca053405082c9114a07ec0d685910c16181c0c4815f07920fcc06080dd140d06b60a6877b0cde1bec3af89cf0eca0b242ea89290bf211240eb80a10c3e38ec61087dd174906363318515084a36c474a414d829a063430585e90c2505360c686010c16184c00a83a9014210cc2b78575029a06b4113865b054a1ca2113c0a1002a0ea40c684330ade184c30586010aea05340d680f9044e23d40e18b80844f1bf432086450c361b6a0d6c6f90eda1c8c461414d8cde1c8479581ad01c20ac40a681d91cda3674029822d1c3a08cc14c88c91c9a250446782270eca1bec3868f7d0dd6135e234864f09ad089e73680531b3a08b41198d931e5619bc16f82270e061bec3ac8e1f09361c3418042278466089c01e864d1c8e1bac23484d78f5e1ada0a6c721125219bc0a6876505be135c01e8101090d135e1fd8729020211bc44b80f2829b0ac4070863b0de61c0c6d6840508de169444b814d01e106b60b682bf0ed1063600a80a1031a1e1426b856f035a112205dc66f017506b633786b90b62187c2ca84a30baa06b235cc72107921ae42da861f0baa1ba627284048d731c74103820d01ba0304530850585ca03da26bcdf10eea12520c6c0a1031a1ddc103820d031a037406086f9002a0ea433180a1086615bc26b802901c21c8c70385150a0a1ae43b682ed04e223bc6c98a3f07ea2e0420e821708ce3cc226bc4d705760b8479583c90fca295453687a50baa186a2e0c4950dd1135e6e287690b82056c0be8f2b0792135a3bbcdf10eeb174c30f87518b620ffa3a3c6551b511c8e33180290a2a0adc2b88db10e7d1c864e782bd0ec516b621985ac8e1b0a7c6ca45f98ef615ea2c1c7e51e5a3b8c6ad44d785661f9421ec5f91e5907167368f4a80d3149c7b98e290241005600a80e30ada171c05085e70e0e0c5c052818d017a17a403484330aea180462a81c3038a10f45468a63078e20b475a84d71b7a22aa21ec0bd0142160c07c859f08b61ec43ed8405150611a4723418d889214ba034c0b9002a038c07980a5062e15b438380a100d2187c06c85990bae174c4f48a8502b22834546819905520d3c1a0870914d5005600a843d1aea37c42d885e9091d005600a85c70cc61454383842511ee396c74588ff0e1a179c54e80bd0c1617a40c684670e3b11a4243470d953a184a383c47b09021ba62248df08dc3109447b8e2d0167038405946bb8ba6187a35cc4330ae235d2356c13f00ed1a7e23488d48d1b39b41154667856e0a62304c46900dd15c63318515082d005600a86130c0e17f433785c7014218243f189cf0ffa15c4158866704aa095c736868d1e0a0bb43b0801900ae016478885a48d1b237c38a8a9d08f639c2333c4f11de63c1a30ac4dd0c23139c6f84609802a19bc2b886091be215d405dc69b0175182600a896c8ae300542b7852f9be213741ff442985060fca05dc4e10db500562e38015017610cc05086eb0bce11a405e84d9120224f46ba84810a5e36fa05dc0a1002a1bac33785c70bce15c42148469009602f426a88ff1c9e2a74042860b02c6273c05d86038ef61dd22b8c0150a46120428680a10dd6179c23480bd09aa23fc4808e5b127a1094297c6250c5a1ab43d587af1c75005605e852f0c06058c2e380a10c120f1c2b880148c13171c62a80148ae3070c0e281b9140d14be06c8608803b0114297401582c603dc078829b002a037c00c801d1c520ac433c86f7052a370c464850d0e2a376c240846280d302842ba85711be2174c30f858d0b6a129403446098c06061405083c9017e058c74b866f140e260450783ef1b0e182450b8575111d1826384870d14320d0c50046039d2e171c2f38603017e012c3048e4f11fe391c447840508ce0632304c15d017e2ba4041847b1db1180e30089cf1d2e19bc723888f080a35d423784a50db517fe0b181d905ea1f9c2e4863111063744378446380960212230c6370c721b72214c47b090219c4214418d886606346ba44138a1a104420986630052149a0c6c48109a102860508d970bfe184430a85e70c0610cc2b785751aea1144230818d0052118c1388e931d4a3d7c20284670c1218f428a84171cb623fc06084d88c7b1a6c6d146098cbe198c34d86e488c702fc240815d0a5e28340c380e5026a03c20c6cd97031a0f1405f84810a5e2a445438731151911866ba843308f603e423080e3031a03cc14d83c5017e160c6be845b1cb6101447f864d1c8e134426b86a70d3e24721e2cdc50789118607c847b1aea11442198d970052118423186370cbe101403a84671cb623fc4c9446384e2365c2318e970db9118e6ba802901f211ec2198d970c9e118c343869b0dea2b9c499446384e20b4a230c3f7017e12940ae85a108c2116c2318187080a391c27285151afa198c50888ef1f02036c14482690459180e30886090bd317a461a43c582fa0b5a1a9c0e106a506be237846481d319544ba40a181421e1c39380a10c22185430485e70c0630d42b781af1eca24943318c3508660acc5e580a501d205620d7c0c1078a12042e381ae8c0702846ba8c348bf3380446d838c8143028430886090bd302ec44745cf865a1b122e5c2af05620acc6e28527025906be0b0814b124e06bc38a88ac8b8f009c012856c8b5b11ec6f8458585fa13522c1c4a50adb) (ReplayFast.packedGroup 6 0x37a42988cb5081201fc2408c9b17f20e3c36788d90c9625ec41b85e707f613ca298c7451982270c2d48ccf0a62391c3758cb909c211242a28cc88a63330464d843f199200542aa8acc887f326c660854d0fd1040e3a78c43085e330421f8b4502da040c566443f988633040ad8381020a2fe46e2812700321b643a040cb8f4a186c2ea85e3199210fc0e887a50c36178c2ea8cc9087e032c667443f968a066c56640cb8f4a186c2ef8cb50baa332425a85e3168a10bc065816301022fe43b482e31aa110be2ed861b0e990c5618a8a6714d220945354315862a20c44148aac862b2a8c4138aa684f32aa44188aae834f063c00a41998b1e1644188412f8126038c18b40e78086039c00b86830a1a115c40440e78126010c097845709021a0420285b1031e174c2e880e6825f04bc04941399bae3e42097cdd701c63e440d340e7951a2a1c2ab89e88087010c02285ed025e04a407381390331039e021812f1f1a005c094804501e2006413c80e70ba6175c2e88741017e27b2073c0f101ce04a4310818f0b6216cc06089ed13ce27ac4f889f30a7611a43848de684f304a42f6819981820c5209ccf8d02523c4c2e880c113d904be071809301e23c4c2eb85d104f1024e07185ed0126011406c80dd1b8a3b3410582850512115c39985350ce23e447bf86df1f4614ac31c86450c8e1a5474b80170b8a08e42028e170ede2f1a049c0c100bf038c2f6898b0126017c00f80431bae371422b812f0416083c340868301f22a943b9876f0fe6214c72f8405025e03e43b787730bda1f1c54a8e971b0215241f58612812717b46f88a73086a1cca02fc0e30bda017c0cc8aa50d06115c18a813901262a520ccc5ed152a158c4f740938ac6152c0498aa48273196c07880f303e204e45bf405f8026038c39985351be221141fa80e3002610fc29a87331be221142f68a890332014402a83fb106a07c41fd801301c611e40ac82a90fa21cac02f86410a6210ba422c5ed0ede2a9400b8abd1e8d20d64fd80f502960a8c154876f0f222a9221fc733087e37c2399c8350e6603546eb853501c617b441e886b0f220b9c079483d8182271453980d9012d20d632980d508051cce2f68dd70a6a035439980e3106a20f405f8872907b025c0608aa4906b03540718dd70a6a17b43b7886b106a025c0608a72906b035405f80d914e51cce4ec89c50ede21aa0cccdd70a6a17b405f847b1e7a3e8c7bf801701b22a943b88733023627bc509816103320204533839d14811cce52882b30e66365c55448098ce237a2403c0cb1f55011e0678455008d1ffe736825304551fae0178da48fd300542bf87cf8e9a15da3e6c7730f2a334c1438bce8f9719bc4b847bd84aa09a43448f868f4f1eac3d786171cc11e5e3b587730c2e2c223c4c6890cf61f4a3bbc0e10a2200a40868899112a36bc70082990c5e1bdc4358f168eeb10cc21a8765892a37c2304c0cb001a001405b8608861319bc34987fd0db50c1e18385a306111c86247871d887637c238cc2ed04e2077c2d546e98fc6365c15c8d6a8d77144c15c8f528d73365c6ae468b9c8e18f623984048c3f10cc7644613930a013c4a38f248c1710cc21a8ec88c0f009409b857108f63b72300c043008a02ba055c05302e6099c05545fd8cf23cb22fcc433111d15d63eb856f88d23402232c6c70d921f6c32a44378a4e20f21d4c63b0d861b1c3ce87db068d0d260138086835b090c36440a19f0a0bfa00ac01501421702072c7e30fca3ac2050c0150752039433180a1035a00a428a82ff11de23dc6d78e011c5a258c0a280b31ab63a5407086f9056e0a6c0ad87e30fca1dac3b6829904e20bb40ef83bd01ee0d241cbc65b0e590bfe28a80290cc615c42d68424835b06b46f8856f002a371405088c301c60b5c0bf83170c3d06b600a81ad0c16230c2b785e8835b174c07280150752028430f85b50b620ffc23d84331181039605082ff0ba6005424a81ad0c3e16d407280a48713149c46142ff81ca149c00a82ff11850cce1fd864a85ff0bfc2fe860706650bfe0728527002a371405080a50b6a0bfc30f433381ca149c00a8df10aea24a4050814f086e187c02a839708c90bfe2eb82d6835b039429380151185053602280dc81cb039400a856f1be212543a885e881cb19bc00a80a1035a038437b80e5029a0ac479582991192250417f83330c26180411381af9d2e1c6474b866f0712126c02a81ae8713040462a888a8667038479586f705620a6470088db02be0f2478283890fc6095419986bb09290cce70f86e502023a5a17fc0e1002a3cac37b82b10532380446d80a10b12163c2c8860b0c0e16d42d8818902be0f241c4825501ee0bfc18883331cda3bba17fc0c1140a2cbc1ff80451e45053600a82ff029a12522d5c173173d05360a682ff0ba6273c050861f0b620ffc2d885750dd10bfe4e7801504e237c42ba863c829b039400a8ec5009a273c13881ad0dee0384305860102e60f641de83bf05fe0abc4a58ed7093631542d540e5835a1bdc070866f029a0054050829f0f6212cc26b89cf03be0a5c72688cf0652052c305860101c9077e17682f31b2503960b9827109660a7c37b82971c9a233c1948323028e0f0c1de87cb055a07540ef80f101ce039479a849b0b4a1e9c69d44d7853e3cac62b868b1b29089e37586cb09ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db425d430195ee076436386c50c96116c2db87a10fb61c0c18044bb9a9e352460d883105063352244cb3916aa20c45ab427989120a14141827914d912266088a470516305c4188bfa8907082c10387950ee62acc1428c1a8693178c2f0863e860b3a5c18687a10f4a118436242c789020d2213fc0251dcd092e23d84810ce239c20c3cccf05162ab20bbc6930b3e165c31f86dd094a19c20b8c6dd04ae39b207ec66f0b2e167c3fe84a50dc9036e0fb81fb0226378401a80fd017e057406d8171030a0ac4501417181fa044c6f0803502ba00e42408023058626140898de1004600d401c848101fa02fc0ae82c3139e07dc0fd80db009e2ba444288831c5e374407087b9129a005408a883304fe0efc1dc851f027e061a08ac6eb0be22a8a07ec1131bc200e42408035004603f40ad82c30496044c6f08013022a05c47ad80fd02ee00e433981f903ea07f40fd81f710da273c2528e7d049a11a405e80d7047228a2125c17101fa05dc0898de10072120401a86450d2a12947af824b18a10b0e28a86630dc1092e15b8dab11f2143400b8df082e303f40898de10072120401a8171111639b412b82b117a505c62f084a50b4201da08ac0fd02b6044c6f080390902008c33981d7022a05c436f86390c8a39b411b8f9882e304540898de1007212040fa81f71ebe225c12582371779045607e81131bc200e401a80130ce607d40fb82310bc212942cf85a10b361a5422d80770bc20b0c08a87dd0fbe05c2161c7b30f6e05c62418515056e15042348c48822b0454125823705e60c3c5c9411584a608b207ec1131bc200e401a801301fa04547368761046205c47ad8983060a1bac3d987dd130a0adc63641718226378401c80fd02e200d2118c5890b1a12920b8c16308d21efc1588b22822b044c6f08035022a058c12b8b12822b03f40898de1007200d433981f503ee260c37581150dba0efc34a869307b2129412582370f6616243ee8bcc822b177c4e784a50a2a166c22d854118b903f60898de10072120401a8897022a3d7c6288b5701fa2b4a08ac16304ae2c62089c1e905860b0406f8e6d022a08c4089889703f607dc16384a50b2e16642ec8121003205c2163c1fb03ee167c2d0805902e308b43b0830b06720cb406b81c8822708c408a82c301be07a40eb81710226225c2528059003d08c616180df1cda19cc36f82c3022a02fc0fb81fb01b60b040b0823101be39b4163860f0912005450984bb0f7e282a307c5f30bc22e5c3b04231858e07f40fd8457086a143c504811b14e1045616182c103d207ec0fb8f7f1f2215b408d884f022a02fc06d81610bda283450980d50c260ffa08ac851092e0b0c0f48f7f022a046c295856d1f22037c73682c1058e19cc0fd81f7017a035c36e81fd04621bac4518771155508c673681f503ee1fbc11883e710921ffc4c781ca846307440e4860f04621692428c2c301be225a427c2c301be39b4339841b88f61b7a06fc2c70df20b04157841b126e0bd406f88bb1df60d6e6ea8292858700941ad84810586058c42785c91106374449b484f9cda0b0c1ad884f0ce60b344288803094a1b7a428ce6d0ce61b721d6c59906150b0e1ad8481004a0abc0fa81f70586038433185150df2109464188ef11ee36bc3f18e011c5a0a6408882ed02b605741de88590ffe0f621adc02503d20abc0fa81f71efe143442882c301c21be41ad889708f60eb443987ff05da0eac1ca82991192232c43d8dfd022205740fd81f708d202f406b8dd3039121ce6cb80251eb62bf44198049017a0ef40ad88699cd202ca1d6c35b1cda214407081e91efe0abc33981f503f607dc3758ab90dba0eb43ff822b08d202f406b8a1510d221ca44bce6d111719cc36f487382b605745d84869846602f42868025028e0d1403888751d5204440ad815d077a07440aa8d970bb6216e30c801486b7214416186f901c207a47bf884f055e216c44c8895117a21ec70087b9028a0a6414d82ed03ea07ec0fb8469017a035c11c824d00e228a40a3835b08f1216e070850d004a04440ad815d10b222f443d87b907b207ec0fb8469017a035c11c8071028e072242cc6f903f607dc464896305320bb417983d9077a1f8c6cb873d0ee2005406b81d090a307a47bf850d0ce63e2c16688990eba22f449b88fa909f19cc34a884f092e1b7a427c6950ce61b7c240859b0b42165401282af08b611a4427850d0a821d74161816300ee3e2c5a88b1711320df46d78dc30c5e1062427c45b0b4216540fd81f7017a035c53d85150586058c03b8a0a908b0ac459548378092014c11c8072906b2eb42648a328fd31ebc2b745359bae14d23a5c0390cee10b2399c64f1869199e029876105da1be4070866686b716dc1ad46818eba2162309c85b0029171633a8e6d0a93367425086de887f00542bc410589d237c2081c0cb0e9e310c3a587a5085e040c1588de88207032c401810302c22e5c5a24103887e009c3d2842f01961d2c3a78c4319821f8c1768103016e012c738853102b604143b445319e82020a21fc0cb0e9e310c3a287a5085e270c2ef86d90b522fe46678381168a04fc0c58103037a332421f840989c61bac723410394d6032c3a78c430f4a040c204838100fa2fe436c8cb488131e94065810314d61d143a5842f19821f8c176876b13862d1409f85e300ee) (ReplayFast.packedGroup 6 0xf1c11e8689009a073c12b836306d2087c45d8e41121209e419c8015071e02c46f881b902da05a421986bb1f2a1ff436f86450d2a151c30685a51cae13fc2814547802a11a403286eb08ae1a04625438f802a128424a849b086a11a403286eb08ae336219cc3c7039e0d8c1e4828705120ce41a881d286730e3c19c81d2871f0e3c644882719190e3e4148831192109e62f185df0161073e1e383c9050e0a241c7879b06a209e40e7861a84f30f1c1c7833b04f220b441882810a8e30345f2874f06c22f5a2a3c3c7071e0d4419d8279105a085c375823d05020a2417a80150f362fa451d8aed085e019c5f08be317be151c2738bdc871f09e4416882710620f1c11e82810416081c6078c19002a1e4c3fe874f17b20dac1b08b1f17d604fc1884279842e0f1c11e86890466013410e8df712760a041448a4304f2188c60a838f1052186c2ea8c0a8c4708cc3d583510d66019c578438f8cde085c1e38281135630543d786fb0cb637243254279878e08f414087a505ea2f9a12dc3c9171e2f341b28829161a06e45e24245817231520e7c5e30baa073a11fc79b0fb603e210bc23f0416082410381f71d2e096c1308217019a1254571863f0dbe02c431b83490c361e943cd86c50d86229c1438615078e0bc463d8c79104a31fa10bc23f04b6098413c8245071e0a2c1f28217060a17c474b851f106a262c3118aa4906b09e41c786c181820f9210bc3050be203045518a311482207c10b8aa70662296a1c7ce9704f2091428f825b04c20a3406485f107920c144e0838f0c461fb46638ccb0eda19bc723864b0eae15e2311c2611d2e082c103878d0cde1b7436f87450c43391c2d4438f8416081c3b98795198d0c1600a86230b12188213cc25b04c208fc1e38279060a08d403c82890d820fbc18a838f198a333c25b84c90f6232c4265c0f919310fbe00a84651c36128c31f438f862a133426584b9192e332465787b101f10c1613c823f05e2096c13083ef050e0a2c44b838f046a288c182813f0276072a1c7c28b050e09e411f825b04c221cc25b84cd046a0bc474b8bbd171e20d407c83051c8e11dc2d1838e90e7096c130827907de0a2c44b8287047e08d45e284cb097221ca44bc1bf08ca128c0584873847e0bc412d82611d2e08d45d58b8d17760c1407c85a30b22391c1c7c7db0d8909e611f83c704b63a5c13c8287060109e61058209046a01e4144827914d2298425584c1097a298c533838f14bd09e6105820904f2328c25684c3097e32c46628c99071f128422b801484f3082c10484cd0996131425c8ca1192a327c00a845701a9096e11f825b078e09e41c78283050208d403c44659c3200521c7c27904b60f1c11f8257071e0a2414380bd14790e3e13c825b047e095c1c78235017a28721c7c23f04b60f1c12b828b071d09e612d83c7047e095c13c828b050a0a241c7c23516e509e611f825b05e20f1c12b804f04f20a0c1408235007603ec10c81630fc6374446d838e84f308fc12d82f1078e095c13c830717b509e611f825b05e2095c74b83ef050e08d450e8b71060a168c2c8813f02761194582807d16ea13740e5425b9d2e091428f823f04ae096c1428283112e02f413c87e30fca19bc36d8483002a174c30c8e190faa1b22241c4831032206c533448395462074534427985060a1474b820b040e228c241831504f21b6436a88ad15462a2c4c6882f09522aac53f878d0e8a21ca456c20b040e20b4418898b154a2a243c687450956192c35e8a7c89070a141058207002a1dcc3ca848315561b6470d8a8d09562a02451ca6d14d21b6453184b50956299c530889f9c36005244bce97048a1b82439c6bd0c951fb62e687ed199a206466347ed902a204c66246e188e60c0672386c684b73a5c122851f047e095c12d87ef02c21b84180863f0dbe18dc33786c50eda1e6c58e85e30c350c061e480b902c208fc12b8e9708f60c043f6866f0e2a1b7446f87e310c70bd41c746e18792058412b804f0416081c3c687950cde171c36e86df0fc611ec17a8f4884b73a5c122851f047e095c1058207017a096c180866f0dba177c43186e10e8a1e5400a88731352222a439ce970dba09142f883e5051a21cc41889ab1117391c3254873934e2fd42d484c708122fb2431c773002a213c14583e50be22902427c84f17e620ac5fa484f905e20b460546e1948a304c1458bf71062209c6068c190a832e7400a43018416081c3f2878d0eda29146098c1b0516177c5fb861b104e1e6c60c425b8416081c36f866f0ce21e343b68481180908fe105820704b62bdc11f825d045608b402c85410f4a1b8428f8301109e0f9443186df0cde19c430d878d090217546dd48638bbe2166252885181aa223a427c3010dc208fc57b825d0456096c06c828d0662212672386c48603097457b86e1047e147c2a0822d003235fc12d820703ee0c042f185df0bb6200c087c10f0fff0b2c093430195ee08ac3d2861b0cde1b7c72383008fdf03441f2828c8dc308fc57b825d045615043d2822d00ae0c2a087c20703ee043a2cdc4f7051603440a5816103162b92087c10f05a20ae40b18b268a8308fc57b825d045a015c11584610d8a15043d0830a8b1b252400a454195ee097436e866f0fca08fc105820703ee147c3c6876d0596233228fc65510c512ee10582070f1a)) (q (ReplayFast.packedGroup 6 0x178c2ed810e82d3085c065807f079201f412a80910fc61a2412b8239019a02c413c815b0c3619bc36f864502f1032e03f807d04aa024403d82170b2e163c2ce859f0d261e943fe816b08f208ac11c86df1be219c422485ef0a6e143c5e0407f80fa095403d8217019601fc2c7859f0d261e943cd847904561fbc11c87b305e22e4a065c07d04aa024403d821701a2032412b8e711cda08b402c835f08f101fe03e825500f6085c03f85b70fba032c7d687ee80ff06cc03e825500f60a3403e8255012201ec10b83e50f6608ec13b8bbf146e1bac03f8807016205a47b2830d172506ce03e8255012201ec10b801301960a341f287b304762efc51b807f016205a47b2830b1725032e233807d04aa01ec10b87ab0b6e1f743f782410dd61a2411c804d0d6606cc49d407d842e01ec04880cb00fa06e412d87ef0f6608ec0e78b7a84b7085c03d8091019601f40dc86eb16f208e4736822d002600647d7835f0dbd06e612d86eb0371096e06884f30fde18443d9823b16f506e62348bfe80fb085c10481ff0416081c4768261126e08240ff820b040e23b410b823900fa0a0c14280cb037209f40e441b980fa0f1c14180cb00f6178c18a861b0f4a1e6c1ac81b904b620c44138bc8862b056c6e888db00fa08240ff820b040e23b436a86cf0196024403d87fd05ea3c2415881670622266c5c78831104e20b45c68b93172200543a287950e3e192a03ec20903fe082c10388ed04c2013c10b868905060a1403d87e3062a23cc512821d00fa374446d8862862b08240ff820b040e23b411c8216819701ec10b820b0412081c0ff83c9019623b4142828304c208e405c8a2481970f2403d821701962dcc11d8315051a033411c81611cda022c58a834903150c562f8830517e5032e1e4809100f61f8c10b828b01960d7c36f86871cda08e40268a1d043a02e46e880b111b6056c43140cb842e032c145809100f605ac27a84490bde2ddc52080b90d9505ae4588014812301ec36c816b051a0f0c04886cd0bbe085c19d831507ca1ecc11d8b7b16f21e6c30887d90fba1bac07c85910b6e16ec2cd433b8d9612543758b78862b058405c89ff143a08e4307416b81221b342ef86d900f61f8c10b80b702d61b2c11c804b045608b417687a50026016430d8315091e034401383c902c214c218ac5df0dd611a42528bff1b4a227c2f58c0a82d70a2c10b8b7902d61bac1e480d081971bac2f8830518150246065828b00f6085c048823904ae05ac1e480c88123085c03d80cb05161b342ef86d9045608b43d280130122016402b861b062a0cec1a680d109be05840c58b370d562d021a6c5df0dd611a42528ca31b4a227c2f58cc48677177c36c807b0d9a08ac3d2861b045a015c02c80cb0122004c10b83c906d20dbc06886eb094a3dfc29a875d00ee2caa18ac28b042e05ac1e4836901a21bac2528b87114a14d2065c6cd0bbe1b6403d82170196125412b822b045a1e9402b831506760c2c3f7433b82c202e4725818b05121aac4fe4315851a085c18a830b0fde0cc40b080b9031627f43548a18862b085c14487ef1c7e09da144c1610172062c50a42778f6608ec5e640cb80f6085c3758251113e032a128c469176a29fc05e86ca8197085c375807b0db20a3436685df08b611e42c7861b019608b40098053017a1f1c3df8a7515462a5c2ac8da481971bac11c80cb0d8228ca065c7b3046e073c5e6407b819601ea0e7c79b1c7d01ee03d81cf05020a1c14482170416081c5fa8bf3134e213c375882517ee2fe43cd825104ee13cc2db87dd047a0cec17a8bda84ef124c2d4861b0e89094638f87950fae11242db84f6819701ec0e782870512085c065823d04ae094418a8277092a1bac6678cc50f5e1324265427785120a04065823d04ae09e410b807b039e0a1c0b284f3067211c413b43398b3e1a5430d866f0dbd09de03d8289042e0a1c0e7816509e637c412882810416081c1fd844904ee1b7c320866f0f260f843d78c6084ef032c11e8257042e0a240e782810162056c13c868904661f8c32286930c3605e619c8dc502f202bc2d28019135d09461448281019608f412b8279042e1a2403d81cf050e08cc3f1879b069a186c33781030dbe02c431c86450d2a056c0b284f30b6e1f5c3948339085e05e413b8dcc82cb1bac5348cb1096e3312081c495093611a437581651945032e03d81cf05020a1c144821703fe094473680cb0f361f643ee835f0b6e1b7c07c84f708d21bac65140cb842e07fc12887b300f6073c14082870512333c63083150dd6032c24a810305de31fa065ce6d0dbe32d4337807f0196364a03dc1cf05020a1c1448217041608242ea83ef047a39b43d9861117f229ac03d86df196a19bc03f861b0f4a364a03dcccf0dd60e3c26e807b0172329c5a2806703722bea1f7c1cf0c1a0fba308c79b1ccd183614082870512085c105820903fe09441c7825717ea28f437584dd0c450fbe10b81cf05020a1c14483ef04ae2fd45f88a3d0dd601f458a80b903722bbc033861117dd0fbe0e78281050e085c30684690dd60fbc651460d8c2a183438e462397de1a9c0338bf906a22bba306c5d5002a073c14082870416081c2a3861b0f261dc4287859d0a6e32fa2a3c66f0dbe18e420243398562013417a878f043d073e14082890466085c10582090792) (ReplayFast.packedGroup 6 0x32c06f806702f206cc0b58481096a12e42b68dd71e7a1dc403d86ef154905ae0b5861b0b461e6c0dc818b036e20942668831151e06ec65a41b780ce3464413881f195e345c0dd81b705d220ec53786830f1a13aa0dcc1e9039e06e20f4c56d1bae17ac3b8807b1a2d073e0b5861b0f361e8c3758e970fc6009c33181cf0a1a10646d789631d1a19540f4882b104a131c691801719c107a64e48c870c960dec36a8c02839f009c0b5861b0f461bac74b87e3030e2724643837b18061b54445416b8fc6178c2ed8809004e06e40c38c8706f60d943b48c0302d632ba0dfc2e10595061e4048663030d06e60138b55099a131c2318e43115506ce0b182b9036606e42f185db09122c945a982e10a2a0b440f48f7e8373058c30d85a30f3601dc5ac882516a906ce0b186eb1d2e019c24084b5097212c433886df0366186c2d1807714261bbc5a441b382c6178c2ed8a131b1e3dfa0bcc10301961f8c06f87a50c36178c2ed817902c60ae40d984b5059a2ca20d9c06716aa1224592882505c20fb41988b5882f32024240806703661da405e8179151106ce3318027030f20ac263876911560abc6d789630df21cea0bcc0d703f626220b5c2e11aa1040e08180df1a2a17ac03380bd1516035c2288df0821f11e433c410381be120408185eb021e14d46eb877100f63502087c0cb01be040c2f5816316c2178c03b85910b4204fc09e84791912275c33c41038902032c2b681030bc601dc2d1861b1aea3aca081c48101be15b40b1806716c212bc25b8b4b142a111c06b40d18eb22112065c0df00ce18fc08780cb0a1a034424086711db61b6c3228e6d04e607943a5801712261f945be8c6f057215b2068cd151a4217ac3f2880f102a19bc68f8d1d1db61b6c2db816b0ef5032e06f810300ce18fc08780cb02f2120406841799a421f94407866f0c06347c76d86db0b6e05ae34987d6821f019c3758edb0cde19c433487e50902346c4158825106234946938cb705d21e341f687d0820717ac06586eb1db619bc33884810121032e31f80671a8a34543f284810cde032a06fc01508ca227c064c5d70ba2019c31f80c901a319c4065cf7f0db600e41398e6c819318fc0338481012219bc76d86db0dd619147368b571c5609cc0b180de81231f942878d1280f719c47bf842d0a1a005a033c21700ce1bac03d809104c203247368053045a090414383c70f6618fc0818cce8193085c04886cb04c2019c23486eb00f6082c1048689019202dc06080cb1bee24ec70a863f071e043a065c04d0d123d8c10f821d07ca0d8c1be8cd08193085c048826100ce01ec31f8461080611ec23486eb086603e426982fd044d024610b806708d21bac05e80c90d12095c11c80911f12000474188bf1bee193c444893b0f1213c45d240c980f6097473680c90cde1b72064c21700ce1bac03d820703ee1f9416582b318dd024634482571e01019e03d807f00ce024406484dd01a2043c0b083c9091e009c23d8217019619bc05c816b0506118436e86450c8e39b411c8f9882d7120c536410f87ca1602065c0c900ce136c61a87e501a2019c06484dd00f6024403f820b040e12ec3c6876d04ae2acc05c80ca81a301ec03f80c900ce136c10b80d104ba118420140d188ce1a2411b8f891bee24ec3998952819301ec10b820b0412081c0ff863f11da0a0c14080c9078e08dc07d40c9842e08240ff820b040e01ec31f88ed05060a04064823901f503260338df109ce01ec31f828301220f242c04091850a137c31f406780f6019c142863f08c2138c200406780f6085c10582070122019c27b80f908921dcc3ca80c901a217343ad88311a910346068810f02d633541438bd082d72aec14387ec82d333f440c8d04821f08cc3558abb1a0903466a08ccd0bde0f92064c20704161e543b982170f5e0f1c3ec87cd1a061aac6a640678122019c1e384e100f6085c11d80c901f60a0c23084008193005403d820b040e0a1c140860d1cda1b7433787e50f261dc466a40678122032403d807f0196095c10b868907ca123c013847b009608e41ae82fb18aa056c10b823900f60344140860d10720dcc0338c0081a303ec1b98bb900ce2baa065c23d04ba1fba064c0150122124c03d807f042e058430e85910b66062c05c8e4b05121a9c50c409180f60b7203fc26100fb125431f407b812201f412a807f00f616242c7861b0a8d01ee03f807d04aa024403d8217040e07dc0648e6d045608b402982ed0f4a004c00c80cb01a2043c73884ef0cbe19bc33884330c36178c2ed8e070ffd043e05c85f108d221da068c0cb00f60324736807d04aa08b4029807f0122085c06886eb08d2092c67940d181a213ca065c07d04aa01ec0648e6d04561e9411680530122175430d8f4c819301fc03e8255012201ec10b82570472032c06480b104f2043c2348baf145212dc42d8bb2821f13cc0df828c8197085c11c807d04ae01fc048807b079205ac06585f1019a13ca065cbb3174211a414584f280ff01f412a8091042e043c03f817908f101fe10b810f00fe030437580cb0792082c2c485b70c36061c3d987af0cb638ec37d8e1709f21caa087c07f00fa0954048810f04ae03340bc80b104f205a42c885b9031202920bcc5950671043e065807d04aa024403d820703ee39b411680530dbe004c00c866f0c36))) (q (q (ReplayFast.packedGroup 6 0xcb412886c8836f071c17a80bd14b9037e00a80c90c3216cc2c8858f00d2019c1e381b70372095c178830d17ce037c63d41b983722bdc22e41b98f6615ba0dbc015019218642d9806902ef1bac087ce9708b9032600a85d50ba6032206fc27303f20fb2020c06700d2037c05e810f01ae010402280a719e2345425e8cdc814f1204053410f95462a242558a7c81bf037c375806900ce02f40878a7d1c8e032a087c0bd01be1bac74b8067021e01a425e8e4708ba1b1c0658a7301f2035411881b7068e0ea43ed85a90c961b5c0bb41b794ce0f241e385808287019c1f683468207083410884510f2a1dcc55240df80d2019c67d8469017a391c55180cb81ae0114200406981be032c034858d08b6040c2ef84a501aa338c033810f017a2a8c06b80411efe2b6c0dc861b028606da0dcc7eb0e9a15a46a0410381be032c034858d08b611ec23380671a8a1f94337810318c606e40f2825504e602f402584d511fe393c3b382c70a6906e60b88c0a82070e141bc8b611912178435684a50a69037e06580690b1a019c06f87e503721b64081827303f602f406b8aa882071b643f2858d00ce09940dd85e10bb22d9c0b18769017a040c55441bb8dd6116c42c41b981be1f94375806700d21634065810f036e02f42308aa901ae011420141b78bbe186c3d18620830f1f9460885df0c361e8c3cd85a9181e19543288827103e2fcc60682e90f19043e0eb81d904ae09cc4d440df8dd63a5c034845b00ce19bc08784a50bbe1b7406f816b83ae09cc0ec40df80d2163406586eb1d2e19bc087823108b612942cb85df0bc230840c385d90b32037c157838506ee0dac7158c8f199618ec18583310b9d037e3758e970cde222c034845b021e12942ef80cb0b1a037c0b5880d103e31a43a48d4882d7319c6a587491026351a06fc0690b1a032c3758e970cde043c118845b094a165c2ef85e11842061c23d802702d61f6c0db8c690e9235243b980de836f206c409837f03661d246638331191506ce61c8331187d061e5b3881b1026203459f8b6316ca1af43ed83310c962cc43a48379165105ae0b185ff16ce204c4068b6316ca1af43258749027f0ac4594410f8dd6214403440d19c8e0ac458085a8819701a422d847b0bd6171c06586d90bbe1b3425280d50ada058c2ff80d10dd6209426684c708c6220c45a813f0c3630846d2810f0026095c3b08d7f1efa0bb4119870c827f058c2d1879b00ee2d32068c5eb00d2116c06585df094a035403380d1027e186c0a1c58f08f104fe2b681630fd604fc5a584c901ae285209fc0770b2211e2068c5eb0b8e01a423d845b0196177c252856d0bfe1b3436c813f0c36369400980d10d5a1d8412b867917cd03460b186d91636034412b85a90d7e35fa09fc1630d9a177c36c85a30f4a1e8c03b85a916361afc12b822a819701a422d847b0196095412b8e6d0dba197c339866f0ce21f9425285e10bb204fc5b6816306de1da40df8cd0827f1f942f585c7099a131c03a88f71d16118c0b18186819717ac2e380690196131c09f814308f60f3406a4143898e20c426688190bd6171c2f8845b08f629e464e81bb169e058c2b68f9f030d04fe06586eb1d2e131c41588190bd601a42c6847b00ce19bc36e813f021e03e43bd8cec827f056c0b1813e821f131c41884cd104a20ac40c85eb0b8e050c04488850e2a390456e88df03660e42065c5eb019605dc60b87e5101e20543378c1518261b742db83750ef5032e2f585c700d2163422d847b01961f940b585e1094a03542b68da50a4617fc3568077002600e42c881790562043c61d417985921e142be416b81962054407881d0fca01a436b86d10bd61634033813f02c62d045b58b690f0a0fb41988b3306f20ed4595413f8a4e1da40f2827303b2037e29a82310a4e116c23c8e470c961d242bc40cb80d2116c06584a50bc2176406f41039312035a06fcb6d02c602f45578d8f05ad032e4ef80690bd6116c24e856d02c62db435680771926164409e810e80d3032c06f81030dd63a5c0b5866f0ffa39c436f817900d204fc64381b90e9e06dc627837716a906e64e48d871b76345c40f8d190b6e1f6c35e83430c9630bc3ac828f189d06de643874f189e0d8465782e9085206ec05e8a88827f19bc3758e970fc617ac4158825099a20c426385c7027e050c04488850e2a390456e88df072206cc37d877b135906ce158853500ea1bdc14786250e2504fe0ad81630a4e1da43a7875913960ccc66f406981be032c081816b0cde39c43758e970dbe05e43fe87e3036604fc0ad81b70bd620ac41280690a4e1da43a78dbb0372348a0dbc13f02d6037c06581030dd63a5c3378e710dbe05e43fe89c91b0e06dc6578dbb06d61d3c62741b7837234643d8832d036d06e62db87db066104fe17680df0196040c0b5866f1ce21bac74b86df02f21f8c0a189c9027d050e26688311e82022209fc0df02061bac74b816b0cde032c73886df02f21ff45aa813f04c6050c11181b706621af457a8dba836f1bac42441b385da058c01285ff036505e6401866f0dd63a5c3f18481096a12e4258853502c605e417686ad133206ce6c382b101c21bdc485839282f314d40b1880302f2284c4c58a5b00ee04f433c41798a6a363c7bf807b1b4a1d740bc877318420ac44da417980ce1bbc672416b8206) (ReplayFast.packedGroup 6 0x264033806908f600ac3758df10bd602bc056845701860254478820103ba093c06284a70ba233fc3b9805c815f37c46ce80531cda02bc36f80330cd2115a062cd410b021dcc3b8833f02863e4a04cc067008201a423d809104060264061c6cb049a025204ccdf11b3a014c300409588d20ad2022c0910dd601a423d804100ce025410180451ed211a4365824d03dd0116033809100d211ec6f88045041a0f2418283f302c90256020806908f602440158df1012a0c1404c8b7d08ae14d204ac067008201a423d809100561bac6f88f6908d21b2c05684570a6a1dc404a8b7d113e33fa056c4690dd617ac102824d176a129c5e24099841e024437585eb00ce0f2418283f3198900ae6f880170d06143447884570a2200ac022809902da0c140608114813322343a04091808201a423d8df10bd6019c04880170a1a23c40db850f0a2230847148f730efa04842fd8dcb02fe186204ac06908f617ac02087e51a920c1404a85d10c3211942c585b51a0a14dc29d8b0301921164061409591e2143c69e40919d2e01a423d8df101221b6c33786710cd21f943b884571a9e011425c8ab281233a5c0dd80911d2e01a423d85eb0082350425c84ab154a33f404a80990bb623c42878d30813317ac02080ad0c3502566f889d90cde1b7c6ce809501320ccc58087570eb23cac15881270282322a056c7a5029d024602085eb0ee61dc432a86fb0cde3084401899d1e5602b4416881f012226e44e089db060e0cc2048c61908ca0242056c5eb13ae26ec0cc8618812316cc0564069818a040c0688041012200cc250807b00d1031608180c50082024401985350df61cbc07f8f8d0c3216cc0dc8747002e35e20dcc0330dd6128403d8d1c8207031404880410ed61dc437d872f01fe18642d9865b1b5103fe02080910942024433a80c50bd637c44e48433037203fa068c0c50082024401985eb0fca12846bc807b0e5e10cc06888131016040c4e481b91841040e30c85b31a3d034668b89cb08ca30842348cf4818b010404880330bd61dcc06287e5094201ec3978d170c3211942d984ed1a4503163b98041012200cc06285351f1a034406a80171a4a1a041588c5281a301046bc40c58ee60244020878b094201a62f58d1700d23492048c435018a1dcc04887e50cc61bd428787391b621042048c091018a1dcc2f58435037e06dc68b81c708ae0834022810301a2352402081c1029f3cac64540d18082126c25189d90ffa350437584c51c8e034467e85a908ee1d5c0a741c793b20104033820f1a821bac74b866b1e56322c0e08d490db22c040688c0d07020da45b18d65198d07066a08067101a1fb46a383ed066106fe33787730bd601046f88ce5138a338c3758e97037e1e5433f864b0e8a1d2467486dd188e02a41c28b48837f0b8c1748c47192e0db41b48ce90db22ff2062c5eb086a024406281b91842272407c89c483731bac67180f91a29031621a86630a1e10446d7896305663d4a048c041037e07046f8865b0122115c341867d03721dc437d80c50c3216cc6d440c58baa17443af4091808206fc0e08df1060a00ac062805d0baa05d42e887410122006437d812110ca19bc00b875e8383174c30c85b301f2163421a81c10dd611a466c41c18caa3a5c36141bf837e06dc0e08df0836f1a0c0db41c18b1a0ffa0dfc773037216342e986190b661dcc2028e470dd61ebc6a641b99be206e422b867d1a3a1bac74b8edb0377227c2ea8b9d08b906e618280c5151a2b540dc8cf5098a34720dcc4651a1217442a58d0e836f1e541068456835b16647cb4169806a1a120aac527087d04f600a849881bf00542bb40cb80ee1ab409e8760819334945b784ad037a2aca034c5d50c32163c30d404180d20ffc065846900d2032402080df02d217ac033815482d3032c06f806901f203543d7823102ee15d2065ce9701be01a403381691c8e02f40658a7e82d3019c03480c90082037c22e84c302d203e406a8e4704621b1c0bb87db04860d1c06582570906071a0bbc5970b3e12920b4c0c9008212a426180df00ce1bbc545415599e6120425b844701ae29fa06fc0690dd63a5c22e80690192010426088191056209441884c7096a037c0aa86eb1d2e13343e18169192a26f46528ca914c2327c2ef86d30c36102457a41698dd601a406480410982206441588251062131c25a80df02aa3a5c1a3830082ab019c0aa83ed05d205a46818cdb047e33d20aacca7192a32a411f8c9e81bf1bac0648041096a131c41884cd104a13042f8806901be05542dd8177192a06ec64f417780ce14141f641558b7a2a0c0e08ca681bf1f540aa85bc819301a400a80c90c3216cc0bb80df002a032430c85b3060a01a40db81ad0fd22e920dbc0df002a032430c85b30b6a163c182806904ae06dc0dc81bf104620440e780bd04ae163c0338a4315562abc5458273085e0d7c24081e70861073e05e81c794861b6455741bf9a022ab425684bf1a3e33ac0ddc23101a906e612b801500ce06f40dc8d2d182a2b84139856309d607f40fc87951a9906e612b8823102206ec58d8c13182e06e4275878b0e9d06ee411806704e607f40fc81e503722da43ca84ea83732044411816306d61da4637842f18d506de0338069060a005406486190b66037c0db825717ea09cc0fd80d7017a29a20dbc1c7036e)) (q (ReplayFast.packedGroup 6 0x1dec78188b70536315a0b5c0cf05661cec3a1805b0ed6143421f414180163cb402240cf82821bdc067416595ee07643514141828200ec37b86f90de6048a0a0c6f70cb6050437c86f30c6218a407f804d05ea087c6fb893b07ea053c2338d88829f0aa42a141418de61be411c86f70247196c07f40418b46010207fc66f133903de17788cf1c9a3684159835a81331dc404c403b85de00ac02682350076233c6fb895b1c9a24347b18ee101fe18b431887e50566246c39d86370c82356201dc23505de1c3401d8123046a3d8c73f80f6824708d4177870d019d03de33d895280b71f9415987710e7500ee1e3823505de1c3429088bb1df6377401d86291212193431280f7028e0c9c3d5872b0e5a1bec3b583da807708d41e3806700b60aac124803a81ff08d402682ef0056243410c868704aa095c24a86de819f00ac03bc47307e90106020814080b7019c7a7404180821a4c33780670ffa1b740b5859f01c601dc02d8273006a007a03bc7010d2619bc03387fd0dba05ac32586530cba00ac13280cf089a01dc47640cf8cde019c3fe86930dba05ac380864b0cb6194c01581430ee6048c49480ff057e046c713826b019e0f240b083f31685050e00a85270aed048e3ca807781c60afc07982e701fd010601580410e41011e7bb85c8808305040b1859700ee012c38080670082095c33786930ffa1b740b582730c9607f40fa81f903ca1934723865b01fe093434482390f5e1e545888969002a2064585404182860c0c34c814102c6165c03b87010cde1ff44ce865d0ca6196c0a7822b008e0994020816502460ac459641238ffa058c020801516ce048c3aa882f16dd05960158449002a1ff4337870102f238aa020c59d0b2e14e4020414f8e021a640a183030ffa164c3d4414d802a3b7a023c7fd0cde0c0c34c80450e0200ac115869704aa004c0a680ff1c56143473b8f8b0f0a226447680470e2a13c20a6c16306061a64115826502460d9c40b881d166a2cc417187950029048e3fe814d02c60b241718929024639dc00a414d85c20b220a1c14102c6165c03b870100ce19bc4ce8e470cba196c11d87b304a61f64587414180561254184413f8b76268a07fc66f0e0203fa091cb3f168e20545a141219ae6119c27b41158562370a081c23705f503fe3fe891281a31c4c7678d9481931bd43b68e2301320316331856c81331f9439e86bb0a1a143c404405d844200347964045804e009429a40418a222d7a015c05d008a1bec015804100ce19bc04c86551c8a30844ce82ef060e12cc057c1d50492266a04cc04500ba19bc37d8099008203841588f2b015e36b4061c65b133902be3148631015e07647368e1c808b02640208045044e24ec72680e1056202b637b809b9e560a62022c0410056011402e80ad0132026c0d740ad802a200c0ba84a31e85026e04c80410966135a04cc02b00820174022838880bb0114020809900ba05b43b4850d056602b202ec09b00b9026602e87e501420abc04c850d015902be02686eb08d21b2c740821e815b017433187e5008202b423d8df11e5610cc35240ad80ba198c3f286f90e86257470080411906002c7958f2c8133010402288c280bb0264022802b00820174579816d0a4a19dc165876880bb0104019802b002a0ae4166805d0dd623c4250851d00f602b202ec2cd0572010401980990fca00ac00a80671d2e19c447884a11af2147403d8445088e017413d83ed015e186c3d1864b0cb2084c1378de0815f31a4639876d10421f4463a40998056010404c8d751af102b63f28c6f18c631ac30d88210f3631b204cc0450082026c6e2816d012a026404dc7e50141026616f8656812b038c08f409181c601a66e28ed280bb00ac00a804111e215b428e82b9059a1f9402e8c69188a20bc639405d8c361e6c3d187470eda3194620882918e1011601580150be20114033805d07e60b8404a820d00d203741588a510972313a034c02b002a17c4022806700ba0fcc1708041012201a204ac2b118c502460af809b027d01a6033805d07e60b8402285f10056005406082b114a10176022815f0be20f2401580150082019c59f805d01360304533405d81323312022c0450be20f2401580150082019c03483f3198a270402e8c3f1e5631e404887ed19961e947238095013337c465784b9029a299a04ac4a30b52186c3ac409180ce01a41f983c9005600542f8805d187e011474b89c101221d4c3a4888a812317c4015801500ce01a41f983c9198a01047958c7900ba30fc0228e971b8a1f941658091199619cc13787a50dbe0b5c2f0861a812300ac00a85f107921f9466589c10ae610bc08d8df10f4a2cfc36c818706f631e2034c069005617c41e48015198a024404a82e70fda331c665881f024631843cd861b116d025600a8c3f05d60acc3c24091879200ac00a85f1198a011402082e3057e3cac3f68cc70eda31e4665881f0f4a318430d83ad0fa101a62f883c900560054020806707e20ba4170805d18c6319440f8f2b0366319a02ec02b0082172a022c5f1079200ac00a80670dd633141f982e505c2318c1588656805717ac04886eb008a00ac1828ee4805700ac05b804101221b2c23480450dd601a423d8df1086617ac26c88ff1202396c4ad893d1f2a1aec11386fb0cb626743448d688057010404886cb08d2) (q (ReplayFast.packedGroup 6 0xa6c1cb420980561f1432a8d7702d6010446480e105623cb414886fb0ef20a6c392416b85ea0bbc12140e9805603a46f34167863a0e5a074c02b0f8a19546bb804112c6232437c8663056603a43a1873f0fc61dac42a8397053637ac19f40e98a1a143c00a8c36808303a417a802b00821e1c00a88bd0f8a19546bb8e9717aa08cc42e87e30fe6074c1e186f90566059c2b6867109423c8436f8e0104aa236c1c5416781d200ac3e286551aee010400a878717aa1fcc42e8daf05fe059c19f839682cf00ac00a87870f8a101c12480e31cb903a601580410f0e00546d78af701d22f5410787f305fe38120b2c0150afd03a601580410f0e00546d787c50caa35dc5ea824310ba1f8c3f982ef078603a42b681eb186903a615980e102c610f2020c8bd00561f1432a80e90ce235dc463823308ce08244ce81650dfe1bf4020807381aa30d2020c02b1d2e22f46bb82330412083c12182ef056619c40ec887b0db61b7c3fb822500823cb470088db1e12058c6eb8438808335dc02582331d2e0014070816b00e601bc0a380b7017a185c02081670395083e338854884133a5c015867105ea074c2508ead0dbe082412a800d0431082615986f90ce20bd4796815112ce074c01984a11f461b6c36f87e304aa1d0c316821a83a7013c4b740e980561f1432a8d771d2e08cc10481d301d1082621a803a83a7198c2878daf117a104420b81e708f6002479581d304aa08646ce40e98df600ac0744205886611ec07c82038c9e224a100c2ed043e2bf20ffcdf71edd03a63bc80e883f70bcc0fd41fd8cde1fcc48941fb9bee3db20fcc6370c721b7a0f7c4190b5a105a05fc15b02de02fc04240358ce600d20f5c4331afa35ea087c7ab021d04960258027023e04940ad816f0a1a02e476141e980c6391c47141e78cc6009c20b41e3816e012c04341bf8a1a06fa0ebcd8110a5070621984351af106fe2878de88133012c04c4035806a09b40f541b383e205620c7c14b118501060c780410d85026611a8098831f1a3c23641698cde39b47ac802b1cf104be73686da824f00ac13440699b8a01a404980ed0bae174409340ed812604bc0c740e7804e12046cd40d1886a17b40688df104621b8c41e40d19f1e039a00ec01d019f02fc07340cb846608ec11a853d00ae1eec2d240c988060ffc07880ed1c8d026612b82f10431018e11d8f1e808311d42d2403b9d2e11cc22e402b813206cc32787af005618e43438e6d009a0bd411c821f1bee24ec70886b4805702640d987af0c9e033c015803b00821c846f880e308f6125401380c9129e032c0a1877300c635bc0688715124e3152065c0e301321ebc32780cf0eda0a82064c02b0e4237c424a802708f606cc04c895b1c9e249c06582b30191032e071809902861dcc0688ac480cf14340864041813206cc070803b00561c846f883f7005211ec24a84930916012c0b180611132225438a85f51c0202347438255008101867c5805b8a1a144406f4041805237c423d81630586010404c81010f5e00ac06583ff08e2137c72b87d701e2091450c403b813206cc3d780cf005610cc21d84490076019c080851100b601847c582ed04aa22543b088d100320702033c1b3013200ac224877301a200ec21d8027089a112c03380e303ae018c33788bd0e2a24dc0b481bf045d05a6132816881a302643d7864f019e0bbc14f823b01a1077615181e280c725540e04061804e012c1fb80e10a223e2c44c8daf0e2a25042fa8f1704fe018c0308d7283af026401582b31af636c4064405b856214446e1403b813200ac224877308760fdc21981b30f5e193c06786cb1e561254246805b1b42074c6ce889b0076040420a88bb0cbe198c56e86db0082200c6b78f290e0626ba0e9c6df0c7e197c33787e30566143c35241c181321dcc3d7864f019e0a8202dc02b092a3cac0d986cb1192054445e896711361b7c067865f00b619ba07bc4491d910266067809901c20ac40e080f71d2e0a644648e01117a236c0eb85830cde074c0b18f0901f2223a0e9c099038203dc07082b1019e0a6446488bd1c02236c0eb858300563a5c57182551b3a013401d81d283af00ac74b8671091e050436d8f0904aa1f8c0b1838b09220f1c02681d3843208cc28f41c1986a026401580e1019e0ac46d68721005239b4033843301f2154c28881d31f16370c44c82ef1b5e0aa42b88f950381074e736809901c2367479586df0b0619ba04cc099039f0bbc0db41c7802a07340e9815b1dd506ee1548484806f19c4247803681ef0bbc17a86550fa2090c57b86c4813302640d987b300760f1c06781bb01ee048e37d8122837708ec28c41b98cde3b6a0b5c04b0172052c47141418ce2123c36f40998372012c0a088c902a222f44b380991d2e147c119896f048502660dc89370056019c73681bb0fca0acc04c856d0cc605aa008c3f7004e00420ddc66f055207020a0c1b9055205040dd86871cda1bc412b88bf111213c424241bb837619bc154802b00ce070637d865b186a00f4225844d0c961df413d41bf89e2249c12a841a837706e40a082a9056616bc3f2802b079205841c688dd11be390438a892708f635ec6f841b99c0a00ec0dbc0e3066d041626f8104836700ac34541af8526066614d8656830f315471a417f8cf2009473d80131f1a36920bac6fb002a) (ReplayFast.packedGroup 6 0x202409c878b0bd614ac44583698eda1c142c7879d10b6351a036c00b000a012c3b6836111de107446889350c9a10142338f2700d90d8633185f900e9090e57b824312ad0d566cb849e849702f402580250495098e05e827e8497058c15c811111321c54042824b010505fe0bf898483d30a6c14f835482ff1bdc13180450d160764015836503d214d407082b106c2366c4428efb1c5e05fc14c436188f63ab20f4c2630d1612041b280451b36220c20e88851df6391c02580bd00562bdc1b081e886cb00ac12a828a86c700ac0aa4263930a00ac6ce828a83d31a4413180e31e3607a21b0c68b017a19bc10f802b1db60a2c23d8767110a391c77d81830d210d561218afd06a9071e1f381c686bf1e041644179805614d43bf8da50a4600e40bc825086b70acc1ad835d8ed605921adc663027a1cfa1acc2691d210d5e0be8dc51f4101a6071806882f300540bc41a98352005205fc0bf02f9011e0138046869b198c35243438472105219fc66319ad0cf60138ec2867716cc20f433984ce199a19bc6e9043d02ee10f80ba86670094701433180963c52084c02502110cb60128ae8864f08e476a431d8d121f4a18ac805001908460158210861b0134785410f8f6e043a184c0e3110d0c0e3de82708603258c6d781ee85d73cac38c410182020032174c6f90e450b9e05e897c85cb08d47b142d98cc6381a168c02515390b0e15b88f88583193c38b42b5802a072a0c1c1830019083e736820e827f04fc19e42918dc60052053c47b014d0a2e74b87ca850f087c30142859e26005213ec91b001909ee448800c84f31bfc2814277843e38aa135c21f132d099610f891284c73a1c006425d843e1d7a061c21f018506fe28981be806b0b0401a425b8b1a1372129c21f09c9094610f8762849b087c34d42459c8e0bcc31e823f846a3a5c02280bd0902251c6fa421b87b2086a11ec43b1d9108de23883fe84430aa401e421f8fe600ac4e740c788aa031a10ec2af1e5d086e62a8356842f00546ab8110842300540ad815f1aa905563bf815484131c1c54e41ff802a0f6475c41fd802a1eac3d787f510ad079e027835c839f10cc0ccc0151dbe05d620186390c6e0ffc233888f1d7e012c0ba87af03321b744c282550d1208e4742821c8333100c31b863b118a00543e741758c7618dc3fa877f1225050e1ec8c550b02073405b8dc6824710cc0a18535086a048c14f86f7058a01142198df10c3e11ec32787b70476157c4a789591bee393c46b87bd0626273c1e083bf05da3892091c1230866050a0abc8f71d1636da091c535086610d409185331d9204c64c281571e6604c20abc239080618ec32e86530d3a13e43ca8485040e083479d85ef0172034c12681570c3a28c2098c2390d12273c337864f009614d41fb8045106639e423d86dd128e1ef41ae88bb1bee02dc05c893112761e9c30b812082470b142198403139e030e31b82d8801b048c00680c30a6a00ac3bc86fb026214340ba80450332380a0bac0c3094200ac00686fb0ef207f43f98535110218fc0f28f7a824700ac00687790e4d030e006802b124a1434061802b001a1de402081230b96149c393816b02ca03e40e781ef11de380432d8174839f0384015865f0c5e1fcc6d68e1e8247048c17a886b0056003402081cf03ce038c078814703e31a243bc86fb0472013432d803d1e1637946d4829b03fd079e07082b11e2e18bc6d641cf82460bd4015800d0ef21bec02088ef03ce0ac40e741e7916a1de437d80e30cb600f46f28da901e20a6c11b87ab1f35073e4778e0101c20a440ccc29b0079048e0068122818730d400680c3008223bc6e8893701f205a2098c00d00562492061c00d0082030c736893711763bec01589250a1a1bec3bc81fd055e01140f7862f159600f2061c02b001a1bec3bc81fd055e2494286804503de18bc06185270e4e0bbc6e140c3924a1434337886b05f2218473c400d818619c400680e105661be4020802b0cb630d41fa87211c1a03e423380170e4e0bbc7968dc3119208ec45e8941113604c46b987ab1b52191436f4131801a0384015865b1c1a30d40618721002e1c9c1778f2d02a2259c46488bd0df20acc6e180f90ce201043a187e30262387a061c00d0df200ac3318c350866381c39182ef0ed61c9a006c2b3008200ac00680150f0e1c9c2bf857905de10cc28680c50ada038c37c85530cae0a6c14988c9117a36bc6be84171d9a08ec0048508801b0acc37c81990cbe18b40e7800d0cae0a6c1548293119222f448680c28333195c15986f900820a6c15482ef0526232445e8daf033221ac287841103ce1a9423d823b0fc6226c31f41998df20a6c15982a905de0a4c46488bd001a0104338865b133a04c6344890c801b04c4006871b0cad04c632086ff0c9218ec07182b30df20104796815112ce06643318dd71f2236b4098801f03e238d20ccc641037e191415986f90421003632081bf0c8a0acc37c8005001a066414988c902a222f443d8967041208463a187e3186a03e436d42098c92038c020802b0c5a198c6eb83f50e421c9c00f8467047624346f6805282d7008c0148da481d30f0c0e640738df20e62020c04112c63a5c0748671041214d42b682b3037e05ac3b5873d0fc601cc36d416b80561f1432a8d7701d205ac10485350566010446486f90526))))) (q (q (q (ReplayFast.packedGroup 6 0x28d439b8a2105c600fc51885e1145605dc0ca84b5146508764f281ab144906562f08df1088614540c082cb03ca0d220bbcabd19f10566517803f146205640bac1750efd0566128824d02b205dc4fe85e11d5505de01f8a31033e06541bf838702be07b44fa8a23143a0afc141897682b3093412885990b1200fc518817713fa067c0ca81ed13ea056441941778bc20ebc6d1407980f2249451c8a2f007e28c43988a350f0e05d62a889e480f300343fd403f807e05d44258a35002a08744f2403f82ee05d400a803f146a01e43c5822c807f05d400a8773007d08260158a350ee61dc437d869c82ef14bc5198177034f138427382dc82ef05d400a821f1082082451a878b007d05d629e81751be205dc26e824282ef00540ba8a271be210d416b849700c905d651b801502ee0b4c12581a70ce20b5c13381750ba204e451783fb1c1a08ac4924175802a11940df817485af11a4514424b82ee28dc00a826701f1069e00a8177146e28ac2408a2d04960fd42d8800d11ea09c40d385d7016106fe00b81bf0ef10b4e0bb8a37002a28b412586551aed099e516824b8e1228d400b854b13c9090e5198a371aa628a203cc22b146e16cc10f8a3900560c1442d8597045a1f6c1ec8079103628ca116c03f002908ae10f8a39101a28ca0bbca3709ce28a46a98a32807f27940bb821d007e28d210ec563145908263b8881303af087c51c417793ca073c51885b302ee075c51785d110b628b42b08a2709ce0fd20ebc54b145905de09481cf1462212c30b8a3502ee155c51741cf8aba28b20bbc50d186a005c0baca2d146a158c4f2414d9d2e0b4a093c4df07fd022610f8d910a2230d46f8847b004a049c47f893b01123b2432787a7130a0ffc34482391d4d022610f8c351be211ec025869f017a10d417c817709a223dc2f380891d1630940a141278a2200940258e5b1bee393c21282f90c5a185c0a1890d1309016e02d8df10cc6393c23d82d1024e396c28882f9026e182c10f865f004a00ac201863907fe11ec7278df70096137436e814304760c0a093cc351df20534015817480b7393c72d802503de08740f4850d0a22145421981cf041200ac77640079c9e396c0128d731ae2049c003821d0c9e1ad435b8ec10d0e08ac6f8847b03ae016c0f741d7804a012c0eb87208457393c72d804b086607a421d80d50ce202f437583551ce209fa0f4c02503d108760128c350866000c0f4c0751e2e1c1a001c3f5186a10ec0018d74824f009402580e1024d075e05e86eb0ce202140b18354824f18ac35a863310bd01b6036886b00da30d409381d712c20bb4133806d15ee03e46d18f3f05b2083a0ebc06d186a049c134868b017a012c036867b15ee10cc07c8e911b46055c0bfc6710dbd055e37c86630902009c45588f71cb636bc74588ff12c6021426884d302b6206441580a10e72087439d412780da0102092c6f700190346327806c819f375c1578308819703640674001809621e44428000817f012c47f89011c9e1074000c087000201ba044c5e70bda2e0a036c1271c0a049c044850d101201b406581e901121434025868b017a049c0bf86f515ee009c240836111de23dc0ab8e011d160abc14982c7017e0bb412a8df305ad032e044812700da05fc159850d00961a2c05e8809004e12041b0850f11de23dc00a8e011d1609ec042892705ed0226025868b017a049c036817f03b2034432f8663018a0dd46f48dd702721dbc159852b024a2574441873d0fc63b6c6ae847b092e09540438089001600041bf8f2d119221ec2438e4708ce11dc348806f01c6032c00f412582fe01b41ba82b304950346345812700da05fc06881d71b2e1a2c09380d104560abc09283590a2d049611582af00da1a2c0bf812701a2075c57b88f71d16012c05e80e30ff2009c2408125058e02fc0098255077603cc11683dd079d08ae036868b02fe049c06881d703d2012c05e86f515ee0ce439f876b06ba0a4c14a82ed000a002c1b9848106b20cf447788f702b610747458d9b04aa090c11583bd0466146c6c843738a4a10fa1b7cdaf06de05921aec8c91b5e0dbc1ac85250af50d6601384810831075e00a86f505660ce439f87430ed61f8c0eb856d0b8e09ec2408e9b11910ce64b18daf06de223a068c06d02fe03441598ddf12ba092e700827b1c8e1a42068c17f0ede1bd412587390fc60344525419782de065a068c17f0dea1dbc125873f055e012c34580bd024e01b42408f25067a0954071815b01a2260a125c06d0d16258c6d782f9111e03541ac412780da05fc34582b701c2049c19c8513049607a41ba81451dc6063219cc12700da05fc345835d03d2051446481511b5e0dbc1b9837512ce0ce21bacaf70cbe0d521b9c68b02fe049c036835d03d205144648daf027a0dbe2198d7d1ae90d76093868b02fe03841258e471c19049e0bf8127119236bc17f820e86730d7474a418d8a26377a093c05301c22bdc0ec85fd067101b60bf868b00561db403680b7017a030413380ab05ce00cc6e2847b031901b60bf876d0056049c121829f00da05147268151129e259c49a86250c9a383474a406d9c0a00ac0938243053e05fc3b686f50d162bdc1b78663090201b40138361009623bc47b8daf1c023a2c4b1829701c602fc1768df318bd0dbe3d8817f0d162bdc0ec86710ada) (ReplayFast.packedGroup 6 0x3202029c53d051608cc12a804d0431007600e82f500da00dc23481d91e560bbc6eb813901c6007c02b8053030d0076006800f0a6a1dbc00e806d03b2038c6eb81390056381401b8469003e015c029807300f220fc14f87b7047609f47268e3c80f301b407185351bae02a403c8095036a03c2054c207041a035a039c00d001e14d43b780e303b2375c00f805900da11a405e806500e606f40e1811f01de0b7c03cc2cb03ca036a039c06d0566295c5268a810452044c14e4053817a003c06c8e4b0c26017a00ec125001e14d4159802b00a609ec149829b003a0c6c01b848500ba074c45082331b0214f202ec13901da35e200ec1250a6a0acc029829305363cb4005827b001a003c3b78dd71f46259c6ef873d0c5a1f8c02e82570de222fc4448dd7001e00dc6cd848508f60074053405d801e04e46bc843b01da1212029c00d001e14d43b78dd71f4619c415988c902a222f44b38ddf0e7a18b43f186f109420c3476d4031801a193c00780531be20174305803080bb003406882f50c4e189400785351bae0acc2508fa30fe21bc2029c00d01a20bd432786270c4a003c02985351bae03541598e970ce23e8c36f8ddf04aa258c4ae88bd1c020172029c4330063038c007800d0062014c3b7850f084d014e006829f01a2193c313802b1d5a11ec4b286251df639046e7800b00e900c600680d105ea193c3268625001e04940158d8111d200ec43788bb1df639044848b9b0062008c1458ead015211ec03a8e590821008e00682b30a1e377a007c1250056008c17a83630566003c02986270c9a195c14d8293119222f4290890d046623a2029c3630566008c17a812500a601cc45d405386c60acc01182f5024a014c039cefb035d014e4698885001e014c7268151129e259c03c813500e6038c32b853d069603c2039c00d053e0d8c06282b300460bd400a81250056013411a821900e61dac429885d0fc60f0c3a183210a1a063a039c023046a003414f8dc506c6031407182f5024a01cc62f837108be05b209ac00f00560d8c06282b300460bd400a8125001a1eac6c0829f0e261dac21f850d0e861f8c08dce5f078612cc19140798b8e008c0278257005602642788c55038d014e09283630566008c17a81ae801f0d8c062802305ea00343278689001e22ec186400f801a3bec498800f1e59008e015802302a9012614f831480470acc071804900da07640068e050cae03c400f80231bae1c1c029827b18aa0cd41a58697124e1a1c29f888280a7049446481511b5e259c08d4049824a00ac009801900a601e405281470092001432b829b052a23240a88daf12ce05542b6811b83d60d6a03cc2af05663d12024c053009201b4052811b10ea01e423384690325046e32b829b024a3934727827b052a3154005816101720214383856c80f3362c373403f807e28c44f28079023604d409f8a390b8605646c88a2503a20b6c1d583af144604ec50e4159807e279403c811b026a04fc51c8177146104fe1d983a103a104ee3cc827507a2388447241358102288415b89e5023601e401f8a31043e28e409a81771b2104d64f2803f1462073c4f28079007e28c410f8a39144a207408d877f1611046e040811b144a04d451082b906da075a09ac081059a046c512808113ca01e401f821f14720dc450e81e51c6e287c2c0829f0019046e015808113ca01e41f383e9001a0ac414f8a21143e0624164408193ca01e401f8a31010204d40b7811b0056003451082b3043e149c51c856706da0de451a8a25144621341f38307146e1edc036413593ca01e401f89fd039607440a383c3026a00ac1f381f7070a0acc0eb4135807e279403c81d1039628c421083d9026a28840ac813f032a288c1cd8a39101e28dc09d87a1061d04fe03687b3146e16ec3ee813f0f3e1a5a0acc013042904d61ce8395026902064f28079007e02040b78b8903a20e741ca83d9026b0564511408193ca00fc5188a2f0aa201e4015800d010205d409a83e707d20a7c1658a1f031307d4156413593ca00fc5188a2f0aa20204157802b0b7e01e451282db026a169c6b385f6826b279403c803f026a16020bac9e5007e28c4517855100561dfc21f4135801a0bbc14f8a23062a0c1c036408180562884159877f04a101e601f8a310356066c51289fd00f202040cf4079807e28c40cd89fd00f2046c51081750566073c2934079807e28c44f281ab0336068c51289fd13ea01e409a8189033f0e7c0ba40798bba01e20cac28f05e60d0450f4175944200fc51889e50356068c51289f507460c64511828f143e0d040acc2f30d1902060ac8a2f007e28c40cf8a390102288439b817504a102060ac8079010207b401f8a31055e06544f281a313ea07dc1978f2b144507de006827b053e0bbc4a8419f807e28c410e821f02b228bc01f8a311086211c51b8a350e6a2884170800d0596279438581f70346287c1f5834113e9020601f80811461065601f8a31031604d44fa81a313c9056601f8a3102b228e40bbc81914650566015803f14620e9c5128831146502060d589e480f328bc01f8a3100f200ac04085e30bc228e440e8a25073e0e8c51087371b55020601f8a3100f217c401589fd033e289424989fd007e28ac2f283a5143a020405840798fee01e45178a3902b205dc4fe803f1462066c4f241778e62)) (q (ReplayFast.packedGroup 6 0x14ac00d88010e0a192a010c01d1b8a3e8c0e0800104e2195437c8e970ee217ac361802101f2005c09586de8043198c6f8847b04b610446738ce31b5e20346c2401d800209c474b84a1027219c479b86e500a20154400801c803f30d40a787270c8206fa00ec01d0bf6169200ec0eb0a5609e2007c90f00030074007802b0042009c000802300ca007c0368e970c163ab4145836505ea11ec03a862d0de222fc44484f103c61b8430b883f050209240fa8272803f015c007801d0042009c011866f043e00ac000804b00620494006803f08f6007c30b8073107e363414f82ef047601fc73686dd04aa022c4a789591c9a393c46b827b011a0dac191408b853e24b4160407f800200ac00f861700e620fc01f847b00ae143400e8021004e24dc08188bb02b63bec3b482af04f501ce01f800100e5007e000803f003e01ce2718126807f003c00e8021004e008c1fb8031024a05a403982f50685007e01080b902c2015c000801d004e038c018800f024a003423d8927110a220c56e8dd1126e076401f87c709c2022c2f9807f003d022e50a8a0b14261a9c2a2854f0e2101fe02b850d001e007401080270046045c0618404807f008400e802708f6249c4418dd1126e00040078023043e19bc73686dd03b2221472788a9092602e40b080570a1a038c018803f0446089400f807f022e030c201407f94362824502854d0aaa0d9c0d8403f817205841fb800d007e08ec045818b05122824350840d1261015e032800f003a008401380230cde087c000805700e62184219807f1cda1b7404781610172049c04c8095007d02660ec80e30446089400f8099022e046452c8a4f06f22a8204cca1b1422281408e83791405025602b807308f600740108027011e249c4428add00fe00040078e6d00ca21843058433092600c4092800d046608ec0458127031602e40b0828913c61aa42b085690e21023e007801d00ca000402b807310c2182c0188125001a00ac30b8095107e08ec047409580020074032805700e621842198126811f185c219883f1b1a0a7c0908ef10abd01fe007801d00ca000402b807310c2182c219847b0042009c006802b05ea095c11c82fb126e37d40b08df7016e185c49d8d8d024101ce007801d0042009c011866f043e00ac000800d1be205a47568e71110208e449b88bf1bee222449d84f10c2e01cc274840480e7363427984671ae50196007801d0042009c011802b11de3744032847b02d224dc756406591ee3a2c477800f003a008401380230cde087c01580010096249c30b80650b920234736852880cb22d46e88e01001a00ac0ad8d55053e0bbc13d809906d601b43db823b0645015e007801d0042009c011866f043e00ac000804b07ee00c4092800d03de23bc47b8dd1116a382474586871d561b7423d825503c6249c046861702b6072c41f81d1028e0a7c1778099078601b43db83248047198c287830100450006010804b003a009c0078125086a120405e80010566198c28780731f3a0dfc19e4001801e00c400e8021000200ac0328e971b020d9402b846708b90196337821f004211a402b825502e1015e0078031003a008400080bd090210d40258027024a00346cd8f25110a393c56e88ff09a217b42a2854f1d5e1212000c481086a009c00682ef00e6015c0328e6d00fe08ec12a800080ff00343db84690cde087c17780fd0dca08c40d687bf0fbe0c2c64240018f6e11a414f80bd1b36000405f8e4f15ba134471e855b0581015e11f806c8043003c071801d1e561dd4039802100ae12cc6e28031001a00ac702830700ca3ab41458261014602bc00f406588d21edc78e82e480af12cc337821f1e5600ac24a889d00fe1b6c0978ead0c8e0b94127830710ce22ec5838b951df60e1413d4021801e0074795877500e619bc10f8dc501c60fdc0188125001a00ac702802100f2015c3458765092a227403f86db0d121b2c1a1844b089a220412a826f0c8e1a4c1868405003e22ec45f8df708ce139c0288efb10fa24ec1888d730f561c3c730829707c600141098ec7106e0a9c0d28c2680af003c03c801d1e561dd403980e30056019402b407981c62b12032c0791d5a19bc10f88810db6101434a806480f30c5c1484057801e17b40718093107a37c2010c00f003a3cac3ba80730056015c0108e971d5a360414584a3013a01e41f380c100be391c30986c280f300ac007801d1e561dd403980211d5a128c6c080571c0a087c42a8e610ed601e445d805280f3179c00e800f0eea24542b5850d0351008602b8e05009a003c00e8f2b0eea01cc10f83f700620494006802b0d121b2c1a18469061a22ec45f8df7120a21f449d86b11ae61bb43d587ad0f6a008404888c307ce1d5442a40219df6198433285ed018201bc03884d1000a00840a4840f08fa11fc14b83f903e6161a02bce05001e0074795877500e6087c6e280e3006200ac3b28495113a220403f826f08961134117805707c6084c15381e1068a03d202bc02b092a3cac3ba80731d561a4c3238ead0d96227400f80510622023c433821f00ae03ec01f819d160d01ce09282b30cc6143c31a802280af08cc24a876500561dd479583f7024a1a241a1830d0cc622ec6fb821f1d56245449d88810c8e1a4c00f805106223844331821f1ae61eac42a8e610ed6179c273856b081e) (q (ReplayFast.packedGroup 6 0x195c1ff802d1be202941a584df0101008e00d8023005b031437c85c70ada005400585530e0e112432787b7053e1f82013c00b0476009a00dc001006205f46e280e31f42006c01881c100160004138817d006e3b14344802d00ba00ec102804308ae02c410580dc8077002c6f88c3508f6080a016c031000200dc762804d0df2038c00d800b0d9609c40be84690122230c62a800f005a0abc12c86090ba2252c18b85ab10b6365a01bc01b0062070400586cb000209c423480370bda03040a5807110fe241c01ac03509a100de01881df01c6006c0058091055e38147748f1b016900d626c847b1ebd00b643a887f1bee256c4a2802c8063002c00d84690002012c05e8031043e0b1429a80350196036402f8df104620a4201ac481086a002c000816f0ed2143417c8f251cb6095447f84cf032d00c600d80bd0062032c06c805f1be21d44148403180f2006c05e800b08d208ec01880cb01b2017c0a58df10ba6184c14289f68063038c005800102de00d401880f10f7237e46e940358df2002c3b7864f0f6e0a7c3898e3d12aa396c4ad89411ae62e6c6eb8c5e8063038c00583f501e2054c6e98faf10ea375c72d850f05f100b637c800b000205bc1ec802d0d1208041de83b70fc6365c15786eb0ee23d5c39d402d80020f640b78afd1eb60ef41db80130fc6365c1578fa31e71009e0058001046608e40e2401b8002006c0be8271092a02c408281f90809006e0718001006a009c10f82c50cde0114018802d017200dc00d88bb117e2b74444803b106600fc225844d00a211ec36d8e8f0c8a1a4c34a825f04ee3e0c299852d04263ca415380f480a3012c00083131cea021a01fc027006200dc00580011be2124c098403b8016193c37b80e30ee61ebc150401b8016009c018802d0172000401b803b04721a24162821f0096006c10083c10772060441983d707aa04c43b987af089611343ca80d304120d1c55840378cde000416280e30df60aa41fa8277029e03d423585330a5a1f047944031804e002c11d80310172052c01b87b7053e00ec0fd87b8807700044c240378cde000416286fb04d630d41fa869d0bde0f2c27484e70efa28c40c88a668063009c29a8001058a087c005816f00621da437b864f02461edc14f850d006e23bc4308f590f7222ec56e87970e2500de005864f0dee0004162821f1ba2234400d87130ee6065a013c0e30016000437c803707ee198c287802703de23bc6d78dd111a2258c00d803b007e1dbc3278e9d1bbe3e043f182af038a2bf41dc8833068a1ebc6b7403f8cb60aa461a80f91f5236ca016cc55005900ee01b80270a1e198c0f788ef1ba2006c0058daf12c6234420e86f9047600ec05c814b00e2119c1fa810f0ede193c71c403b801600040b780310ede193c49a8ddf055e260a018c00102de038c01a8c3507ea112c22684e909ce03cc0e882a505560f7c109402d800205bc1ec800f0342073200dc00b00020c0c11c82688017000400589a5058a00d400d8eb50a4e094406187850f0610dc096817b005a36d40d9809e8037006c000800b134a14d4018803b111e032c0b786ef001d00ee03682f3047d00c6071800100160d5a00dc00b1d2e00044d2803500623b2401d86e1089611341238351003500c60058e970002392403682450a69007611a8ef680373cec109400b81c63a5c00080350016006c0be8dc5023e0aec00e8e47111e195c228844f014a229c1a786c4803b0074005801b01c600040be8dc5023e0abc1e2850d018a15b437c81df053e0a4c46481511b5e259c62f876d111e3a4c219847b1cc90076005801b003a00041e2850d0062077c15487d1072e005c61a40318016006c00080e302fa371408f82af078a14342b6888f086603e41a680e51d25007600080e302fa371408f82bb04e23a5c01a84950eca031c05881f908a6041406680f303b61b1a00dc00b0ada0054036804d000200d42e3801d003602f4240836111de23dc700841d116a3a2c163831304aa00c401180d91c8e223c32b8451089e0294151834106960a3404f4031809a08d41798e330062146c77f806a804700040b781fe8043051c074401d8016171c2b6806d0036120433d836111de10740db80bd01c608d478d8070803703dc005ce970d16002c6e281c11f4600743b78e470036008c01081df00f1008e345800b038200743b7800104e205f407180c10046365c749814d07ba128c3218669012e1e440768a7680471dbc2f5878b060a024c67240218cc63714000817d01c61be40488c5f055e18d200ec00b0d1600743e88021003d0076345800b1b8a3e8c0e086f90002077c61a801d01f201a43318e93055e1dc4211400b8d1601b402686f9000202f4011876f0016198c287860b004e12046be8f25067e0cf44778daf04aa1f8c0ad8e01083a22d44b18ddf055e0efc1e082ed006220cc1ec80d9060a017a018c3c3000208d414f8e330a360c8c3d88d9080171a2c723800b0806032c03c400b9bae3dfc2958671027201b434580231c8e02f402686f91d2e000411a82f3053e00c435c8ea304aa11ec10c8df51176002c35740318ede17ac3d8878b06d2192c4ec854113c1008e34580bd01c61be4036800110d619ec61a80cb0376195c0788235028e01c443a8e5b1c9a35f40678aca803700041388dc509423dfc3388f370dca) (ReplayFast.packedGroup 6 0x98c00040139bfa085a007c0050002099412e82af00cd002e000860b0c0d000e0028003053e1bdc005898500020384344832a80170004002800700061bdc14f866f01c201b474b804d05e60a5c46488bd0a520072001c0050cde1bec00580030ef6099415e8c350cb60fd42a9803d01f211442278e17055611e434a886c80070004002800b04761bec070886b0006196c1fa80ff08ce1a24179890d117637dc77d8e4112763c5c312862f1ae6254c14b831f03e1000e0008005001608ec37d87210cb6000c23480ff0d1201341798327121a051c0a588bf1bee21f449d806f063a02dc05e838280170014036886b0016003c0168ed6801f0014122400b800a01b411a89a51842075412489a101aa3b72003c21f000b000400280290a2a198c0f788ef1c020adc003800b001a1bd4070809a8017000400380050052145433181ef11ee38b448f40078002001c15b80050052145433181ef11ee38b447783f70046002c7628f81055230d47d280f902b63cd4079400b8002012c00280290a2a198c0f788ef1ba2008c0188303000e23dc71680e1014202cc00587e302b605745cf4007800e000400280290a2a198c0f788ef1c02038415b8042800f000400280290a2a198c0f788f71c5a23bc6e88e010046038415b86f9123e0a640a287b905da0a6c27e8ed0800b00040118005001e0404107400580021c8405e800f02c60ae4166800501b2061450140058002003c0118101000a001c00a8721017a012c0b1802b107e004c7bf850d1f1600dc44c847b00f60dba009c013005e090406b40078e4202f4025800f0036000437a851305723e2c08a88991c5a1c544b3827f06fa35aa002c0010046006c3db8721001e058c01282b9009608ec05e8469000e018c0378005006635d46e080df014e143401b40338002008c2898111113238b44a089671ae6063200dc00d001f000400782710942008c3908f5f006601ec00d8ec50d120adc478850d1af210cc0188469009a35d416a803b0c9e1dbc01f86b1122e258c49d8ba91ad637dc0b983d90fc608041de403b804611a415483f50cb608841cb84791f520cea00dc0230036003c13884a10e423d7c11d84690075006e00082b7001e09c425080230e423d7c019807b11e235e421982e7008a23246ba82d50035011600080e100871be40ef8298803719ec011890309b20fd42f385ed0bd611e46cb8d910265003e0008023004a012c00780d50e4202f401880430c9e11043388dff1aea11a415b801b008a1a2401f8899119236e4059842b18aa056c1a98d6d039100fe45e8941007d01161348e6e8037000415b80e1004600ec490801a8087000401184690062000c03780e110ea21fc42f8df70c562514319803f86063d7c358400f8002003c6f8847b091e30d41ff85e90b72008c23480bd0062012c07082b71c6a00fc49080df0a1a00dc0ad815d03fd00fe338802300363d6c01dc0010046193c3db829f0d6e3bf40a2400f8002008c0188df1091e144c61a80bd001e11ec025802501c20adc336803702b600ec344892103ce0f640058c5504aa0edc0e480a9059d00ee0118df1091e100c31c846908f600c4338801b06aa193c3d785eb0b0a1ada01bc001004a21a2018c233047208ec0e24023800201b401180410dea00c401485150cc607bc1e988ee806319c474b80371af2128436d87e31aea0004036802300821bd415c80311ad500de000806d009a19c4011802b1d2e010437a8257006e37c436d823d017a09fc4428909066e35d201bc00100da11ec3f3403187a62572013cefb1e41008e000806d0046009c01b80310076145417f88ef1cb636bc20e891112c609c47498d97092a118401f8015080610144e6801708ce08d47078b08807f0004138876f038206345d482af02e6260a01dc027004609c435c4037804e008c32f8271029900c601380231d2600b607c8c34804f0004011888f004e1db437a802d05fe14543318daf12c60adc39f402d9d2e09c433880d50dbd009e000888f0866008c013802d1aea145417f801711de380416c816703be1f42016c001111e03e421980230ee20ba474b827102fd009e0008e97004609c444780f901ca02840a040238002008c036804f004a02f44478433004e00b428a866303de120419e801711ee36bc0ad815d1d16258c073825500621db417440318002365c4c18b09055e063400a402d8002009c44780230ce20354751876d1aea11043c582b71d2e02f476d86df07620ff452940278002223c2198023017a01b402780250cf603e401385150cc607bc24088f71d16366c12a81571d21009e00080f90cf60adc05e806d009e19c437c8dff0006005c01387d105520e5a013c00101c208d4179897f00dd008e000823d00ee3b2421980f70ede0ba200dce6d0dd60d52007c26d01b5001e000887f128a21d43db823b000d002e00082b70df2252a000c00b0002006c0118469005a05f46e280e3086e047c1578027016e030415a800f0156051c0ef8ee9064d009e000802d02fa006c6e280e3023e0abc21b86f90016008c23480270ada381432b8689014a051c03888751c9a142c3278aca805b002c0118469004e006c2b68001017a171c24080a5028e01c443a8e5b1c9e0c4c21b80c503d604f41ac40238036170400d80230a4e112406f40238036009c01180b90892)))) (q (q (ReplayFast.packedGroup 5 0x940f382551d4a3d7c6f284d30c9e3c3c480402d800a008c7ac80190866002c05e85eb005a11a401886890dd6136417e8d68805b001400380230371009e0008003001602f402580250662020c62a84fa804700140008019086619bc00580bd009611ec06a8511046200bc79288f71cb6095474588ff0042179c2e984d110b611a40a640199be211ec00c888f080600040038031004a002c05e868903ce095423040218002000c0058025065a050a00cc00300163d6c00c80590191002e0108449000e000c00280010042002c015877f002a397c1f38023004a37c423d8927110a38bc0304021800a0004005802b009600840088ead020205a2008c0010866058c012847b01aa144409b801111ee3a2c2e440218002002c0258163004a37c423d848f0a2200442e48047110a18bc0134011800a001c000866f02c6009473686dd1f160954735400b800a008400280010006001c390866f01c21444005868b0062004423d8df1089a112c0168e8f1bb2097c13688bb03ba38bc08485ae805b0004008847b1be210cc01687210a2203843b98033129a24bc74f40338002000c3b9844b0a220f6462a8033006e001c0028d3d197e02ec40e8d308067000c0008c5509fe14e430285dd039900460008003000e1c8402580e1004a00cc0088433026e23dc74581a702850046001800500020384390803318aa00b404484030022194c01bc5010f2900ce000894d1c620b42008c0050002000c11b802d0e421a2c327800b0dee012c07087730f5e100c02d863b04a6253c1618e770e2619b44a587d70536086a005c003000e000428883f700960384012801110e217d445f88f71132002c0f7842b006218b410083031ea900b60018005000e000439086fb07ea30d4435814f0cb6119c23984db0f5603fc11c863f060622ec6fb8e41127635cc0f44021889206642a9401d800a000c37d82208013001c00083b9077a0abc0ad8106800700140008009000600ac3bf816b002a00b47b28033047603840c1800d05620a7c4658e4d0f6e37f4467821706520c8c0ad815f004100260008005000600b47b28033047603840c1800d05620a7c37b801d1192232c72687b70c9e22f46fe88cf129e0c8c04587130ac61ddc086810b0b8a00242b2402d800203840028001000600ac01b877f02c600940164037800200cc0018183001a0a7c37b8e4d0f6e193c199894f011500ce0008007000a19bc001802b00da010476d82f108f6060c14f86f7119239343f388bd1b5e233c24a84a100a61eac01780150efe046a017cea1000100b60c182b10027004c4654023800a110c0bc401d8002000c15880488037) (ReplayFast.packedGroup 4 0x4a417540098016001c0018001002a144400c801b1d8a013400886890d9609c401480e111de23dc6e8893d1c5a3c34100822705d620cc0948008803730d400b801c8033001c005827100f9005600580071af203547584011800a002c74b8e488017000400280070016009402580bd002a058c33780110036021412a825708f639b43724011800a0004008801500561dfc1588163004a221471780e1042d004600a804b001600640088257126e378c00d4011800a001c008866f025d004600f80150096004200fc005000200540b1802b001602f402580251be211ec04288851c5e39040178f8b080614347c68253018600e41af40198006001400a802b0096002c03683651b02006c4418dd105ea014a00ac00100060014005804b004a007c00a866f004611a40188019086635d42408021110a220c720893d00ea104c6b981fd050d008e00380050cde3b6c0038003003e005400580bd009611ec0108e4f11fe223c7238405086635d4233846f09a212942f089cd0be207fa00fc003000a002c05e80190866008c01688331d5a11a401880330902110400f8f5f04aa0c0c1fe8de3004d007e002800700463d640168ead0d12002c0188469003e193c358893b1bee0c0c31f401f8006002c3e4801e806700040038003000a3d6475686890016)) (q (ReplayFast.packedGroup 3 0x1c00280090a0e0fdc0088ec50d961a2400c8469002a07f432786f70d6a24ec4a18df71d82241478682eb0182003c3bf85f10dd6136420584d4801f001c00280030016004400c84691d8a1a243658009002a193c0fe86b5128621f449d8df71e1a0bac0608071120a09c400b8433001e068c01a400f8002000c002800b00223b1434486cb003211a400480150c9e07f435a893b1d5219bc0b580e1001e191472440178012059200ac0050ef60072004c003000a000400580070022038400a80290a2219bc76282710d961dd4344801908d2006c32786f7001204dc23d8df11b4600fc00b864511322324161800f0532) (q (ReplayFast.packedGroup 2 0xe00080070012000c108400f80020ac40044005800e0014007877e8017001c000800502d5001e00880070012000400580170eea0ac400688c91b5e04dc23d8014802f001c00880090002002c25080159c3e040476d400d80020024005800d01c202b2008c0050cdd00360068008801f00ac004c0030016) (ReplayFast.packedGroup 0 0x60004007800b000e001407080130019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529996 : (runProg 6 (evenMask 217) (s529996,get4 s529996 0) p529996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  intro h6 h10 h25 h34 h55 h76 h106 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u74 := (R Z5875 u10 10)
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u119 Z3252 119),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1013 84),Z4770,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5480,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2468⟩,⟨⟨Z320,Z3382,Z320,Z320⟩,⟨(R u84 Z1209 84),Z4873,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1984,Z5672,Z1984,Z1984⟩,(R u84 Z2670 84)⟩,⟨⟨Z520,Z3690,Z520,Z520⟩,⟨Z1481,Z5184,Z1481,Z1481⟩,⟨(R u109 Z2128 109),(R Z5812 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2930 113)⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,⟨Z1570,Z5341,Z1570,Z1570⟩,(R u45 Z2297 45),Z3085⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3276,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1049 u17 17),Z4786,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1799,Z5515,Z1799,Z1799⟩,Z2486⟩,⟨⟨Z341,Z3433,Z341,Z341⟩,⟨(R u25 Z1297 25),Z4893,(R u25 Z1297 25),(R u25 Z1297 25)⟩,⟨(R u119 Z2022 119),Z5720,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2738⟩,⟨⟨(R Z560 u76 76),Z3758,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1521,Z5226,Z1521,Z1521⟩,⟨Z2222,(R Z5834 u120 120),Z2222,Z2222⟩,Z2985⟩,⟨⟨Z788,Z4274,Z788,Z788⟩,⟨Z1586,Z5368,Z1586,Z1586⟩,(R u109 Z2326 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3293,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨(R u98 Z1848 98),Z5605,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u6 Z368 6),Z3525,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1384,(R Z4970 u76 76),Z1384,Z1384⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,Z2780⟩,⟨⟨(R u109 Z663 109),Z3814,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1538,(R Z5264 u120 120),Z1538,Z1538⟩,⟨Z2241,(R Z5863 u120 120),Z2241,Z2241⟩,Z3024⟩,⟨⟨Z817,Z4534,Z817,Z817⟩,⟨Z1605,Z5403,Z1605,Z1605⟩,(R u45 Z2384 45),Z3191⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3318,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u119 Z1165 119),Z4850,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u109 Z1911 109),Z5642,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3612,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u84 Z1425 84),(R (R Z5052 u76 76) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2061,Z5766,Z2061,Z2061⟩,(R (R u119 Z2837 119) u120 120)⟩,⟨⟨Z732,Z3854,Z732,Z732⟩,⟨Z1554,(R Z5303 u120 120),Z1554,Z1554⟩,⟨Z2257,Z5885,Z2257,Z2257⟩,Z3047⟩,⟨⟨(R Z934 u66 66),Z4722,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1642,(R Z5447 u106 106),Z1642,Z1642⟩,(R u109 Z2423 109),Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3264,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),Z4774,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1770,(R Z5495 u120 120),Z1770,Z1770⟩,Z2473⟩,⟨⟨Z324,Z3388,Z324,Z324⟩,⟨(R u84 Z1220 84),Z4878,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2003 u55 55),(R Z5698 u120 120),(R Z2003 u55 55),(R Z2003 u55 55)⟩,(R u49 Z2688 49)⟩,⟨⟨Z534,Z3701,Z534,Z534⟩,⟨(R Z1495 u89 89),Z5197,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z5820 u106 106),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z2958⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,⟨Z1574,Z5352,Z1574,Z1574⟩,(R u109 Z2313 109),Z3094⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3280,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1063,Z4790,Z1063,Z1063⟩,⟨(R Z1812 u97 97),(R Z5552 u106 106),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u49 Z2492 49)⟩,⟨⟨Z346,Z3469,Z346,Z346⟩,⟨(R u74 Z1333 74),Z4897,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2032,Z5724,Z2032,Z2032⟩,Z2749⟩,⟨⟨Z572,Z3763,Z572,Z572⟩,⟨Z1525,Z5242,Z1525,Z1525⟩,⟨Z2229,(R Z5838 u106 106),Z2229,Z2229⟩,(R Z2996 u106 106)⟩,⟨⟨Z795,Z4350,Z795,Z795⟩,⟨Z1590,Z5372,Z1590,Z1590⟩,(R u45 Z2331 45),Z3153⟩⟩,⟨⟨⟨Z194,Z3300,Z194,Z194⟩,⟨(R Z1123 u70 70),Z4820,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u98 Z1855 98),Z5619,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u113 Z2519 113)⟩,⟨⟨Z387,Z3559,Z387,Z387⟩,⟨(R Z1388 u89 89),(R Z5006 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2048,Z5745,Z2048,Z2048⟩,(R Z2784 u120 120)⟩,⟨⟨(R u6 Z673 6),Z3826,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1542,Z5272,Z1542,Z1542⟩,⟨Z2245,Z5867,Z2245,Z2245⟩,Z3029⟩,⟨⟨(R Z824 u76 76),Z4630,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1616,Z5410,Z1616,Z1616⟩,(R u45 Z2394 45),Z3197⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3323,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u119 Z1170 119),(R Z4855 u120 120),(R u119 Z1170 119),(R u119 Z1170 119)⟩,⟨(R u6 Z1940 6),Z5646,(R u6 Z1940 6),(R u6 Z1940 6)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u65 Z443 65),Z3619,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1438 84),Z5077,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2069,Z5782,Z2069,Z2069⟩,Z2852⟩,⟨⟨Z752,Z3858,Z752,Z752⟩,⟨Z1558,(R Z5307 u120 120),Z1558,Z1558⟩,⟨Z2262,Z5890,Z2262,Z2262⟩,Z3051⟩,⟨⟨(R u84 Z970 84),(R Z4743 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1651,Z5451,Z1651,Z1651⟩,Z2440,(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3268,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z1021 84),Z4778,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1786,Z5502,Z1786,Z1786⟩,Z2478⟩,⟨⟨Z330,Z3399,Z330,Z330⟩,⟨(R u25 (R Z1256 u17 17) 25),Z4882,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨Z2010,(R Z5703 u120 120),Z2010,Z2010⟩,(R u113 Z2714 113)⟩,⟨⟨Z538,Z3725,Z538,Z538⟩,⟨(R Z1499 u89 89),Z5207,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,Z2967⟩,⟨⟨Z777,(R Z4099 u76 76),Z777,Z777⟩,⟨Z1578,Z5360,Z1578,Z1578⟩,(R u109 Z2317 109),Z3102⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3284,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1075,Z4794,Z1075,Z1075⟩,⟨(R Z1817 u97 97),Z5572,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u49 Z2499 49)⟩,⟨⟨Z350,Z3503,Z350,Z350⟩,⟨(R u25 Z1353 25),Z4901,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2036,(R Z5728 u120 120),Z2036,Z2036⟩,Z2757⟩,⟨⟨(R Z591 u10 10),Z3769,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1530,Z5253,Z1530,Z1530⟩,⟨Z2233,Z5854,Z2233,Z2233⟩,Z3005⟩,⟨⟨Z802,Z4446,Z802,Z802⟩,⟨Z1597,Z5384,Z1597,Z1597⟩,(R u109 Z2357 109),Z3171⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3309,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1127 u70 70),Z4833,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u98 Z1859 98),(R Z5628 u120 120),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 Z2549 113)⟩,⟨⟨Z399,Z3599,Z399,Z399⟩,⟨Z1392,(R Z5031 u76 76),Z1392,Z1392⟩,⟨Z2052,(R Z5749 u120 120),Z2052,Z2052⟩,(R u119 Z2829 119)⟩,⟨⟨(R u74 Z709 74),Z3843,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1546,Z5284,Z1546,Z1546⟩,⟨Z2249,Z5874,Z2249,Z2249⟩,Z3033⟩,⟨⟨(R Z828 u76 76),Z4674,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1631,Z5416,Z1631,Z1631⟩,(R u109 Z2409 109),Z3202⟩⟩,⟨⟨⟨(R u6 Z271 6),Z3327,(R u6 Z271 6),(R u6 Z271 6)⟩,⟨(R u119 Z1175 119),Z4862,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R u98 Z1961 98),Z5650,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),Z3645,(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106)⟩,⟨Z1449,(R Z5098 u120 120),Z1449,Z1449⟩,⟨(R Z2079 u120 120),Z5791,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z2865 u55 55)⟩,⟨⟨Z757,Z3868,Z757,Z757⟩,⟨Z1562,Z5315,Z1562,Z1562⟩,Z2274,Z3058⟩,⟨⟨(R u20 Z1004 20),(R Z4748 u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1656,Z5456,Z1656,Z1656⟩,Z2455,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3272,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u17 17),Z4782,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1791,Z5506,Z1791,Z1791⟩,Z2482⟩,⟨⟨Z334,Z3427,Z334,Z334⟩,⟨(R u25 (R Z1261 u17 17) 25),Z4889,(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨Z2016,(R Z5713 u120 120),Z2016,Z2016⟩,(R u113 Z2725 113)⟩,⟨⟨Z556,Z3732,Z556,Z556⟩,⟨Z1507,Z5214,Z1507,Z1507⟩,⟨Z2217,Z5830,Z2217,Z2217⟩,Z2973⟩,⟨⟨Z783,Z4234,Z783,Z783⟩,⟨Z1582,Z5364,Z1582,Z1582⟩,(R u109 Z2321 109),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3288,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u6 Z1086 6),Z4798,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨(R Z1844 u34 34),Z5593,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u6 Z355 6),Z3519,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨Z1360,(R Z4932 u76 76),Z1360,Z1360⟩,⟨Z2040,(R Z5736 u106 106),Z2040,Z2040⟩,Z2768⟩,⟨⟨(R u109 Z653 109),Z3789,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1534,Z5260,Z1534,Z1534⟩,⟨Z2237,(R Z5859 u120 120),Z2237,Z2237⟩,Z3020⟩,⟨⟨Z807,Z4494,Z807,Z807⟩,⟨Z1601,Z5389,Z1601,Z1601⟩,(R u109 Z2364 109),Z3185⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3314 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1157,Z4843,Z1157,Z1157⟩,⟨(R u45 Z1873 45),Z5638,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z403 u70 70),Z3606,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u20 Z1408 20),(R (R Z5043 u76 76) u120 120),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2056,(R Z5757 u120 120),Z2056,Z2056⟩,(R u119 Z2833 119)⟩,⟨⟨(R Z721 u70 70),Z3849,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1550,Z5290,Z1550,Z1550⟩,⟨Z2253,Z5880,Z2253,Z2253⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4698,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1635,Z5441,Z1635,Z1635⟩,(R u109 Z2419 109),Z3206⟩⟩,⟨⟨⟨Z303,Z3375,Z303,Z303⟩,⟨(R u20 Z1193 20),Z4867,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z1974 u70 70),Z5658,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u20 Z2646 20)⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,⟨(R u25 Z1460 25),Z5132,(R u25 Z1460 25),(R u25 Z1460 25)⟩,⟨(R u45 Z2084 45),Z5804,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,⟨Z1566,(R Z5323 u120 120),Z1566,Z1566⟩,(R (R Z2291 u76 76) u106 106),Z3079⟩,⟨⟨(R u84 Z1009 84),Z4762,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2460,(R u119 Z3246 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u119 Z3254 119),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1014 84),Z4771,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),Z5483,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,Z2469⟩,⟨⟨Z321,Z3384,Z321,Z321⟩,⟨(R u84 Z1213 84),Z4874,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1990,Z5675,Z1990,Z1990⟩,(R u84 Z2674 84)⟩,⟨⟨Z522,Z3692,Z522,Z522⟩,⟨Z1482,Z5191,Z1482,Z1482⟩,⟨(R (R Z2133 u97 97) u106 106),Z5814,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z770,Z3990,Z770,Z770⟩,⟨Z1571,Z5346,Z1571,Z1571⟩,(R u45 Z2299 45),Z3086⟩⟩,⟨⟨⟨Z88,Z3277,Z88,Z88⟩,⟨Z1051,Z4787,Z1051,Z1051⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,Z2487⟩,⟨⟨Z342,Z3434,Z342,Z342⟩,⟨(R u74 Z1326 74),(R Z4894 u120 120),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u119 Z2023 119),(R Z5721 u120 120),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2742⟩,⟨⟨(R Z561 u76 76),Z3760,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1522,Z5238,Z1522,Z1522⟩,⟨Z2223,Z5835,Z2223,Z2223⟩,(R Z2993 u106 106)⟩,⟨⟨Z790,Z4294,Z790,Z790⟩,⟨Z1587,(R Z5369 u120 120),Z1587,Z1587⟩,(R u109 Z2327 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3294,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1111,(R Z4809 u120 120),Z1111,Z1111⟩,⟨Z1849,Z5606,Z1849,Z1849⟩,(R u113 Z2514 113)⟩,⟨⟨Z378,Z3553,Z378,Z378⟩,⟨Z1385,(R (R Z4984 u76 76) u106 106),Z1385,Z1385⟩,⟨Z2045,Z5742,Z2045,Z2045⟩,(R Z2781 u120 120)⟩,⟨⟨(R u109 Z664 109),Z3816,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1539,Z5265,Z1539,Z1539⟩,⟨Z2242,(R Z5864 u120 120),Z2242,Z2242⟩,Z3025⟩,⟨⟨Z818,Z4546,Z818,Z818⟩,⟨Z1606,(R Z5404 u120 120),Z1606,Z1606⟩,(R u45 Z2385 45),Z3193⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3319,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1166,Z4851,Z1166,Z1166⟩,⟨(R u109 Z1912 109),(R Z5643 u120 120),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3613,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1429 84),Z5058,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2063,(R Z5779 u120 120),Z2063,Z2063⟩,(R (R u119 Z2838 119) u120 120)⟩,⟨⟨Z741,Z3855,Z741,Z741⟩,⟨Z1555,Z5304,Z1555,Z1555⟩,⟨Z2258,Z5886,Z2258,Z2258⟩,Z3048⟩,⟨⟨(R Z962 u17 17),(R Z4734 u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1645,Z5448,Z1645,Z1645⟩,(R u109 Z2424 109),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3265,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),Z4775,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1771,(R Z5499 u120 120),Z1771,Z1771⟩,Z2474⟩,⟨⟨Z325,Z3390,Z325,Z325⟩,⟨(R u84 Z1225 84),(R Z4879 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u119 Z2006 119),Z5699,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z535,Z3708,Z535,Z535⟩,⟨(R Z1496 u89 89),Z5203,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2159 u10 10),Z5823,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2959⟩,⟨⟨Z774,Z4030,Z774,Z774⟩,⟨Z1575,Z5357,Z1575,Z1575⟩,(R u109 Z2314 109),Z3099⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3281,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1071,Z4791,Z1071,Z1071⟩,⟨(R Z1813 u97 97),Z5557,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u49 Z2493 49)⟩,⟨⟨Z347,Z3471,Z347,Z347⟩,⟨(R u74 Z1334 74),(R Z4898 u120 120),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2033,(R Z5725 u106 106),Z2033,Z2033⟩,Z2750⟩,⟨⟨(R Z588 u10 10),Z3764,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1527,(R Z5243 u120 120),Z1527,Z1527⟩,⟨Z2230,(R (R Z5839 u106 106) u120 120),Z2230,Z2230⟩,(R Z2997 u106 106)⟩,⟨⟨Z796,(R Z4354 u120 120),Z796,Z796⟩,⟨Z1591,Z5377,Z1591,Z1591⟩,(R u45 Z2332 45),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3302,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1124,Z4821,Z1124,Z1124⟩,⟨(R u98 Z1856 98),(R Z5621 u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z388,Z3560,Z388,Z388⟩,⟨(R Z1389 u89 89),(R Z5007 u76 76),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2049,Z5746,Z2049,Z2049⟩,(R Z2786 u120 120)⟩,⟨⟨(R u6 Z685 6),Z3829,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1543,(R Z5273 u120 120),Z1543,Z1543⟩,⟨Z2246,Z5868,Z2246,Z2246⟩,Z3030⟩,⟨⟨(R Z825 u76 76),Z4638,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1622,(R Z5412 u120 120),Z1622,Z1622⟩,(R u45 Z2396 45),Z3199⟩⟩,⟨⟨⟨(R u6 Z268 6),Z3324,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R u119 Z1171 119),Z4857,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u98 Z1951 98),(R Z5647 u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z447 65),Z3620,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1443 u76 76),Z5087,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2071,(R Z5784 u120 120),Z2071,Z2071⟩,Z2854⟩,⟨⟨Z753,Z3861,Z753,Z753⟩,⟨Z1559,(R Z5308 u120 120),Z1559,Z1559⟩,Z2263,Z3052⟩,⟨⟨Z988,(R (R Z4744 u76 76) u106 106),Z988,Z988⟩,⟨Z1653,Z5452,Z1653,Z1653⟩,Z2452,(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3269,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),Z4779,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1787,(R Z5503 u120 120),Z1787,Z1787⟩,Z2479⟩,⟨⟨Z331,Z3422,Z331,Z331⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z4883 u106 106),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨(R u119 Z2011 119),(R Z5704 u120 120),(R u119 Z2011 119),(R u119 Z2011 119)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z550,Z3726,Z550,Z550⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨Z2199,Z5827,Z2199,Z2199⟩,Z2968⟩,⟨⟨Z778,(R Z4102 u76 76),Z778,Z778⟩,⟨Z1579,Z5361,Z1579,Z1579⟩,(R u109 Z2318 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3285,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R Z4795 u120 120),Z1076,Z1076⟩,⟨Z1818,(R Z5573 u120 120),Z1818,Z1818⟩,(R u49 Z2500 49)⟩,⟨⟨Z351,Z3510,Z351,Z351⟩,⟨(R u25 Z1354 25),Z4902,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2037,Z5729,Z2037,Z2037⟩,Z2758⟩,⟨⟨(R u45 Z622 45),Z3771,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1531,(R Z5254 u120 120),Z1531,Z1531⟩,⟨Z2234,Z5855,Z2234,Z2234⟩,Z3006⟩,⟨⟨Z803,Z4447,Z803,Z803⟩,⟨Z1598,Z5385,Z1598,Z1598⟩,(R u109 Z2358 109),Z3173⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3311 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1128 u70 70),Z4835,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1861,Z5629,Z1861,Z1861⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R Z400 u70 70),Z3601,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1393 u89 89),(R (R Z5032 u76 76) u120 120),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2053,Z5750,Z2053,Z2053⟩,(R u119 Z2830 119)⟩,⟨⟨(R u74 Z710 74),Z3845,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1547,Z5286,Z1547,Z1547⟩,⟨Z2250,Z5876,Z2250,Z2250⟩,Z3034⟩,⟨⟨(R Z829 u76 76),Z4675,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1632,Z5435,Z1632,Z1632⟩,(R u109 Z2410 109),Z3203⟩⟩,⟨⟨⟨(R u6 Z272 6),Z3328,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1176,Z4863,Z1176,Z1176⟩,⟨(R u98 Z1962 98),Z5651,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),Z3647,(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106)⟩,⟨(R u25 Z1452 25),Z5101,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨(R Z2080 u120 120),(R Z5792 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z2893⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,⟨Z1563,Z5316,Z1563,Z1563⟩,Z2276,Z3064⟩,⟨⟨(R u20 Z1006 20),(R Z4749 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1657,Z5459,Z1657,Z1657⟩,Z2456,(R u119 Z3242 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3273,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1045 u17 17),Z4783,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,Z2483⟩,⟨⟨Z335,Z3428,Z335,Z335⟩,⟨Z1288,(R Z4890 u120 120),Z1288,Z1288⟩,⟨(R u119 Z2019 119),Z5715,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2734⟩,⟨⟨Z557,Z3737,Z557,Z557⟩,⟨Z1511,(R Z5218 u120 120),Z1511,Z1511⟩,⟨Z2218,Z5831,Z2218,Z2218⟩,Z2976⟩,⟨⟨Z784,Z4266,Z784,Z784⟩,⟨Z1583,Z5365,Z1583,Z1583⟩,(R u109 Z2322 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z139,Z3289,Z139,Z139⟩,⟨(R u6 Z1096 6),Z4801,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R u98 Z1845 98),(R Z5594 u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u6 Z356 6),Z3521,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1373,(R Z4935 u76 76),Z1373,Z1373⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,Z2770⟩,⟨⟨(R u109 Z654 109),Z3810,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1535,(R Z5261 u106 106),Z1535,Z1535⟩,⟨Z2238,Z5860,Z2238,Z2238⟩,Z3021⟩,⟨⟨Z811,(R Z4498 u120 120),Z811,Z811⟩,⟨Z1602,Z5392,Z1602,Z1602⟩,(R u109 Z2365 109),Z3186⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z3315 u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1158,Z4844,Z1158,Z1158⟩,⟨(R u109 Z1899 109),(R Z5639 u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z404,Z3608,Z404,Z404⟩,⟨(R u20 Z1411 20),(R (R Z5047 u76 76) u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2057,Z5758,Z2057,Z2057⟩,(R (R u119 Z2834 119) u120 120)⟩,⟨⟨Z724,Z3850,Z724,Z724⟩,⟨Z1551,Z5298,Z1551,Z1551⟩,⟨Z2254,Z5881,Z2254,Z2254⟩,Z3041⟩,⟨⟨(R u84 Z920 84),Z4702,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1636,Z5443,Z1636,Z1636⟩,(R u109 Z2420 109),Z3207⟩⟩,⟨⟨⟨Z308,Z3376,Z308,Z308⟩,⟨(R u20 Z1199 20),Z4870,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1977,(R Z5659 u120 120),Z1977,Z1977⟩,(R u20 Z2647 20)⟩,⟨⟨Z515,Z3680,Z515,Z515⟩,⟨Z1475,Z5146,Z1475,Z1475⟩,⟨Z2107,(R Z5807 u120 120),Z2107,Z2107⟩,(R u113 Z2921 113)⟩,⟨⟨Z762,Z3887,Z762,Z762⟩,⟨Z1567,Z5325,Z1567,Z1567⟩,(R (R Z2292 u76 76) u106 106),Z3081⟩,⟨⟨(R u84 Z1010 84),Z4763,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z1750 98),Z5463,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2461,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u119 Z3255 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1015 84),Z4772,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z5485,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,Z2470⟩,⟨⟨Z322,Z3385,Z322,Z322⟩,⟨(R u84 Z1214 84),(R Z4876 u106 106),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1995,Z5678,Z1995,Z1995⟩,(R Z2675 u120 120)⟩,⟨⟨Z531,Z3694,Z531,Z531⟩,⟨Z1488,Z5193,Z1488,Z1488⟩,⟨Z2139,Z5815,Z2139,Z2139⟩,(R Z2942 u89 89)⟩,⟨⟨Z771,(R Z4023 u106 106),Z771,Z771⟩,⟨Z1572,Z5347,Z1572,Z1572⟩,(R u45 Z2300 45),Z3088⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3278,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1052,Z4788,Z1052,Z1052⟩,⟨Z1808,Z5519,Z1808,Z1808⟩,(R u49 Z2490 49)⟩,⟨⟨Z343,Z3439,Z343,Z343⟩,⟨(R u74 Z1330 74),Z4895,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2025,Z5722,Z2025,Z2025⟩,Z2743⟩,⟨⟨(R Z562 u76 76),Z3761,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1523,Z5239,Z1523,Z1523⟩,⟨Z2224,Z5836,Z2224,Z2224⟩,Z2994⟩,⟨⟨Z792,Z4322,Z792,Z792⟩,⟨Z1588,Z5370,Z1588,Z1588⟩,(R u109 Z2328 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3296,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1117,Z4810,Z1117,Z1117⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,(R u113 Z2515 113)⟩,⟨⟨Z384,Z3555,Z384,Z384⟩,⟨Z1386,(R Z4985 u76 76),Z1386,Z1386⟩,⟨Z2046,(R Z5743 u120 120),Z2046,Z2046⟩,(R Z2782 u120 120)⟩,⟨⟨Z665,Z3817,Z665,Z665⟩,⟨Z1540,Z5266,Z1540,Z1540⟩,⟨Z2243,(R Z5865 u120 120),Z2243,Z2243⟩,Z3026⟩,⟨⟨Z819,Z4570,Z819,Z819⟩,⟨Z1609,(R Z5408 u120 120),Z1609,Z1609⟩,(R u45 Z2386 45),Z3195⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u119 Z1168 119),Z4853,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R Z1920 u97 97),Z5644,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3614,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u84 Z1431 84),Z5062,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2065,Z5780,Z2065,Z2065⟩,(R u119 Z2839 119)⟩,⟨⟨Z746,Z3856,Z746,Z746⟩,⟨Z1556,Z5305,Z1556,Z1556⟩,⟨Z2260,Z5888,Z2260,Z2260⟩,Z3049⟩,⟨⟨(R u84 Z967 84),(R Z4735 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1646,Z5449,Z1646,Z1646⟩,Z2433,Z3218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),Z4776,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1773,Z5500,Z1773,Z1773⟩,Z2476⟩,⟨⟨Z326,Z3392,Z326,Z326⟩,⟨(R Z1232 u120 120),Z4880,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2007,Z5700,Z2007,Z2007⟩,(R u113 Z2712 113)⟩,⟨⟨Z536,Z3713,Z536,Z536⟩,⟨Z1497,(R Z5204 u120 120),Z1497,Z1497⟩,⟨Z2189,(R Z5824 u120 120),Z2189,Z2189⟩,Z2962⟩,⟨⟨Z775,(R Z4034 u120 120),Z775,Z775⟩,⟨Z1576,Z5358,Z1576,Z1576⟩,(R u109 Z2315 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3282,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1072,(R Z4792 u106 106),Z1072,Z1072⟩,⟨(R Z1814 u97 97),Z5560,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u49 Z2495 49)⟩,⟨⟨Z348,Z3472,Z348,Z348⟩,⟨(R Z1336 u89 89),(R Z4899 u120 120),(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z2034,Z5726,Z2034,Z2034⟩,Z2755⟩,⟨⟨(R Z589 u10 10),Z3765,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1528,Z5246,Z1528,Z1528⟩,⟨Z2231,(R (R Z5848 u106 106) u120 120),Z2231,Z2231⟩,(R Z2998 u106 106)⟩,⟨⟨Z799,Z4402,Z799,Z799⟩,⟨Z1592,(R Z5378 u120 120),Z1592,Z1592⟩,(R u45 Z2335 45),Z3163⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3303,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z1125 u70 70),Z4829,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R u98 Z1857 98),Z5626,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2522⟩,⟨⟨Z389,Z3561,Z389,Z389⟩,⟨(R Z1390 u89 89),(R Z5010 u76 76),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2050,(R Z5747 u120 120),Z2050,Z2050⟩,(R u119 Z2827 119)⟩,⟨⟨(R u74 Z698 74),Z3830,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1544,Z5275,Z1544,Z1544⟩,⟨Z2247,(R Z5869 u120 120),Z2247,Z2247⟩,Z3031⟩,⟨⟨(R Z826 u76 76),(R Z4651 u106 106),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1629,(R Z5413 u120 120),Z1629,Z1629⟩,(R u45 Z2397 45),Z3200⟩⟩,⟨⟨⟨(R u6 Z269 6),Z3325,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u119 Z1173 119),Z4858,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z1953,(R Z5648 u120 120),Z1953,Z1953⟩,(R u113 Z2604 113)⟩,⟨⟨(R u74 Z491 74),Z3642,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨Z2074,Z5787,Z2074,Z2074⟩,Z2856⟩,⟨⟨Z755,Z3863,Z755,Z755⟩,⟨Z1560,(R Z5309 u120 120),Z1560,Z1560⟩,Z2267,Z3053⟩,⟨⟨(R u20 Z1000 20),(R Z4745 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1654,Z5454,Z1654,Z1654⟩,Z2453,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z4780 u120 120),Z1023,Z1023⟩,⟨Z1788,(R Z5504 u120 120),Z1788,Z1788⟩,Z2480⟩,⟨⟨Z332,Z3424,Z332,Z332⟩,⟨(R u25 (R Z1259 u17 17) 25),(R Z4884 u106 106),(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨(R u119 Z2013 119),Z5708,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z554,Z3727,Z554,Z554⟩,⟨Z1501,Z5211,Z1501,Z1501⟩,⟨Z2209,(R Z5828 u120 120),Z2209,Z2209⟩,Z2970⟩,⟨⟨Z781,(R Z4103 u76 76),Z781,Z781⟩,⟨Z1580,Z5362,Z1580,Z1580⟩,(R u109 Z2319 109),Z3104⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3286,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u6 Z1084 6),Z4796,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1823,Z5584,Z1823,Z1823⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z352,Z3512,Z352,Z352⟩,⟨(R u25 Z1355 25),(R Z4916 u76 76),(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨Z2038,Z5730,Z2038,Z2038⟩,Z2759⟩,⟨⟨(R u109 Z648 109),Z3773,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1532,Z5255,Z1532,Z1532⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,Z3009⟩,⟨⟨Z805,Z4450,Z805,Z805⟩,⟨Z1599,(R Z5386 u120 120),Z1599,Z1599⟩,(R u109 Z2359 109),Z3175⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3312 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z4838,Z1129,Z1129⟩,⟨Z1862,(R Z5632 u106 106),Z1862,Z1862⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z401 u70 70),Z3602,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u20 Z1399 20),(R Z5033 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2054,Z5751,Z2054,Z2054⟩,(R u119 Z2831 119)⟩,⟨⟨Z713,Z3847,Z713,Z713⟩,⟨Z1548,Z5287,Z1548,Z1548⟩,⟨Z2251,Z5877,Z2251,Z2251⟩,Z3035⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4678 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,(R u109 Z2411 109),Z3204⟩⟩,⟨⟨⟨(R u6 Z273 6),Z3372,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨(R u20 Z1187 20),(R Z4864 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1964,Z5652,Z1964,Z1964⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z3649,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨(R u25 Z1458 25),Z5109,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R Z2081 u120 120),Z5793,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z759,Z3880,Z759,Z759⟩,⟨Z1564,Z5319,Z1564,Z1564⟩,Z2285,Z3077⟩,⟨⟨(R u84 Z1007 84),Z4752,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1658,(R Z5460 u120 120),Z1658,Z1658⟩,Z2457,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u17 17),Z4784,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1797,Z5512,Z1797,Z1797⟩,Z2484⟩,⟨⟨Z336,Z3430,Z336,Z336⟩,⟨(R u25 Z1292 25),Z4891,(R u25 Z1292 25),(R u25 Z1292 25)⟩,⟨(R u119 Z2020 119),Z5716,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2736⟩,⟨⟨Z558,Z3738,Z558,Z558⟩,⟨Z1516,Z5219,Z1516,Z1516⟩,⟨Z2220,(R Z5832 u120 120),Z2220,Z2220⟩,Z2979⟩,⟨⟨Z785,Z4270,Z785,Z785⟩,⟨Z1584,(R Z5366 u106 106),Z1584,Z1584⟩,(R u109 Z2323 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3290,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1104,Z4802,Z1104,Z1104⟩,⟨(R u98 Z1846 98),Z5602,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u6 Z357 6),Z3522,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1374,(R Z4941 u76 76),Z1374,Z1374⟩,⟨Z2042,(R Z5739 u120 120),Z2042,Z2042⟩,Z2777⟩,⟨⟨(R u109 Z659 109),Z3811,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1536,Z5262,Z1536,Z1536⟩,⟨Z2239,Z5861,Z2239,Z2239⟩,Z3022⟩,⟨⟨Z812,Z4518,Z812,Z812⟩,⟨Z1603,(R Z5393 u120 120),Z1603,Z1603⟩,(R Z2381 u106 106),Z3188⟩⟩,⟨⟨⟨(R u6 Z249 6),(R Z3316 u120 120),(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R u119 Z1159 119),(R Z4845 u120 120),(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R u109 Z1905 109),Z5640,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R Z405 u70 70),Z3609,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u20 Z1414 20),(R Z5049 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2058,Z5763,Z2058,Z2058⟩,(R (R u119 Z2835 119) u120 120)⟩,⟨⟨Z729,Z3852,Z729,Z729⟩,⟨Z1552,(R Z5299 u120 120),Z1552,Z1552⟩,⟨Z2255,Z5883,Z2255,Z2255⟩,Z3044⟩,⟨⟨(R u84 Z922 84),Z4706,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1639,Z5444,Z1639,Z1639⟩,(R u109 Z2421 109),Z3208⟩⟩,⟨⟨⟨Z309,Z3378,Z309,Z309⟩,⟨(R u20 Z1200 20),Z4871,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1978,Z5660,Z1978,Z1978⟩,(R u84 Z2664 84)⟩,⟨⟨Z518,Z3688,Z518,Z518⟩,⟨Z1476,Z5147,Z1476,Z1476⟩,⟨(R u109 Z2121 109),Z5808,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z767,Z3888,Z767,Z767⟩,⟨Z1568,Z5329,Z1568,Z1568⟩,(R Z2293 u76 76),Z3082⟩,⟨⟨(R u84 Z1011 84),Z4768,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5468,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2466,(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3260,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1016 84),Z4773,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,Z2472⟩,⟨⟨Z323,Z3386,Z323,Z323⟩,⟨(R u84 Z1219 84),Z4877,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2001 u55 55),Z5682,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2681⟩,⟨⟨Z533,Z3696,Z533,Z533⟩,⟨(R Z1494 u89 89),Z5196,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨Z2148,(R Z5817 u106 106),Z2148,Z2148⟩,Z2946⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,⟨Z1573,(R Z5348 u120 120),Z1573,Z1573⟩,(R u45 Z2312 45),Z3090⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3279,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1058,Z4789,Z1058,Z1058⟩,⟨Z1809,Z5527,Z1809,Z1809⟩,(R u49 Z2491 49)⟩,⟨⟨Z344,Z3467,Z344,Z344⟩,⟨(R u74 Z1331 74),Z4896,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,Z2748⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,⟨Z1524,Z5241,Z1524,Z1524⟩,⟨Z2225,Z5837,Z2225,Z2225⟩,(R Z2995 u106 106)⟩,⟨⟨Z794,Z4326,Z794,Z794⟩,⟨Z1589,Z5371,Z1589,Z1589⟩,(R u45 Z2330 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3297,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1120,Z4812,Z1120,Z1120⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,(R u113 Z2517 113)⟩,⟨⟨Z386,Z3557,Z386,Z386⟩,⟨Z1387,(R Z4986 u76 76),Z1387,Z1387⟩,⟨Z2047,Z5744,Z2047,Z2047⟩,(R Z2783 u120 120)⟩,⟨⟨Z671,Z3823,Z671,Z671⟩,⟨Z1541,Z5267,Z1541,Z1541⟩,⟨Z2244,Z5866,Z2244,Z2244⟩,Z3028⟩,⟨⟨Z823,Z4626,Z823,Z823⟩,⟨Z1610,Z5409,Z1610,Z1610⟩,(R u45 Z2393 45),Z3196⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3322,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1169,Z4854,Z1169,Z1169⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,(R Z2600 u55 55)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3618,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u84 Z1435 84),Z5072,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2067,Z5781,Z2067,Z2067⟩,Z2851⟩,⟨⟨Z751,Z3857,Z751,Z751⟩,⟨Z1557,Z5306,Z1557,Z1557⟩,⟨Z2261,Z5889,Z2261,Z2261⟩,Z3050⟩,⟨⟨(R u84 Z968 84),(R Z4742 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1648,(R Z5450 u120 120),Z1648,Z1648⟩,Z2435,(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3267,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1020 84),(R Z4777 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1782,Z5501,Z1782,Z1782⟩,Z2477⟩,⟨⟨Z329,Z3395,Z329,Z329⟩,⟨(R u25 Z1236 25),Z4881,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨(R u119 Z2009 119),Z5701,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2713 113)⟩,⟨⟨Z537,Z3716,Z537,Z537⟩,⟨(R Z1498 u89 89),Z5206,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2197,Z5825,Z2197,Z2197⟩,Z2965⟩,⟨⟨Z776,(R Z4070 u76 76),Z776,Z776⟩,⟨Z1577,(R Z5359 u120 120),Z1577,Z1577⟩,(R u109 Z2316 109),Z3101⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3283,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1074,Z4793,Z1074,Z1074⟩,⟨(R Z1815 u97 97),Z5561,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2496 49)⟩,⟨⟨Z349,Z3475,Z349,Z349⟩,⟨Z1341,(R Z4900 u120 120),Z1341,Z1341⟩,⟨Z2035,Z5727,Z2035,Z2035⟩,Z2756⟩,⟨⟨Z590,Z3767,Z590,Z590⟩,⟨Z1529,Z5247,Z1529,Z1529⟩,⟨Z2232,(R Z5853 u120 120),Z2232,Z2232⟩,Z2999⟩,⟨⟨Z801,(R Z4442 u106 106),Z801,Z801⟩,⟨Z1596,Z5382,Z1596,Z1596⟩,(R u45 Z2336 45),Z3169⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3306,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1126 u70 70),Z4832,(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u98 Z1858 98),Z5627,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u49 Z2527 49)⟩,⟨⟨Z397,Z3598,Z397,Z397⟩,⟨(R Z1391 u89 89),(R Z5030 u76 76),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2051,(R Z5748 u120 120),Z2051,Z2051⟩,(R u119 Z2828 119)⟩,⟨⟨(R u74 Z703 74),Z3842,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1545,Z5276,Z1545,Z1545⟩,⟨Z2248,(R Z5870 u120 120),Z2248,Z2248⟩,Z3032⟩,⟨⟨Z827,(R Z4654 u106 106),Z827,Z827⟩,⟨Z1630,Z5415,Z1630,Z1630⟩,(R u45 Z2398 45),Z3201⟩⟩,⟨⟨⟨(R u6 Z270 6),Z3326,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u119 Z1174 119),Z4860,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u98 Z1956 98),(R Z5649 u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3644,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R u25 Z1448 25),Z5091,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨(R Z2077 u120 120),Z5790,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z2862 u55 55)⟩,⟨⟨Z756,Z3866,Z756,Z756⟩,⟨Z1561,Z5311,Z1561,Z1561⟩,Z2273,Z3055⟩,⟨⟨(R u20 Z1001 20),(R Z4746 u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1655,Z5455,Z1655,Z1655⟩,Z2454,(R u119 Z3239 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3271,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z4781,Z1025,Z1025⟩,⟨Z1789,(R Z5505 u120 120),Z1789,Z1789⟩,Z2481⟩,⟨⟨Z333,Z3425,Z333,Z333⟩,⟨(R u25 (R Z1260 u17 17) 25),(R (R Z4885 u106 106) u120 120),(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨(R u119 Z2015 119),Z5712,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨Z555,Z3729,Z555,Z555⟩,⟨Z1503,Z5213,Z1503,Z1503⟩,⟨Z2212,Z5829,Z2212,Z2212⟩,Z2971⟩,⟨⟨Z782,Z4170,Z782,Z782⟩,⟨Z1581,Z5363,Z1581,Z1581⟩,(R u109 Z2320 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3287,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,Z4797,Z1085,Z1085⟩,⟨Z1843,Z5592,Z1843,Z1843⟩,(R u113 Z2506 113)⟩,⟨⟨Z353,Z3517,Z353,Z353⟩,⟨(R u25 Z1357 25),(R Z4931 u76 76),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2039,Z5731,Z2039,Z2039⟩,Z2760⟩,⟨⟨(R u109 Z651 109),Z3774,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1533,Z5259,Z1533,Z1533⟩,⟨Z2236,(R Z5858 u120 120),Z2236,Z2236⟩,Z3018⟩,⟨⟨Z806,Z4490,Z806,Z806⟩,⟨Z1600,Z5388,Z1600,Z1600⟩,(R u109 Z2363 109),Z3176⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3313,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,Z4840,Z1143,Z1143⟩,⟨Z1869,(R Z5633 u106 106),Z1869,Z1869⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R Z402 u70 70),Z3604,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u20 Z1402 20),(R Z5042 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2055,Z5753,Z2055,Z2055⟩,(R u119 Z2832 119)⟩,⟨⟨(R u74 Z716 74),Z3848,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1549,(R Z5288 u120 120),Z1549,Z1549⟩,⟨Z2252,Z5878,Z2252,Z2252⟩,Z3037⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4694 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1634,Z5438,Z1634,Z1634⟩,(R u109 Z2412 109),Z3205⟩⟩,⟨⟨⟨Z300,Z3373,Z300,Z300⟩,⟨(R u20 Z1188 20),Z4865,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u98 Z1967 98),(R Z5656 u106 106),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),Z3651,(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106)⟩,⟨(R u25 Z1459 25),Z5122,(R u25 Z1459 25),(R u25 Z1459 25)⟩,⟨(R Z2082 u120 120),(R Z5803 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z760,Z3881,Z760,Z760⟩,⟨Z1565,Z5322,Z1565,Z1565⟩,(R (R Z2290 u76 76) u106 106),Z3078⟩,⟨⟨(R u84 Z1008 84),Z4759,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5461,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2458,(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3275,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z1048 u17 17),Z4785,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1798,(R Z5514 u106 106),Z1798,Z1798⟩,Z2485⟩,⟨⟨Z340,Z3432,Z340,Z340⟩,⟨(R u25 Z1295 25),Z4892,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2021,Z5717,Z2021,Z2021⟩,Z2737⟩,⟨⟨(R Z559 u76 76),Z3756,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1519,Z5220,Z1519,Z1519⟩,⟨Z2221,(R Z5833 u120 120),Z2221,Z2221⟩,Z2983⟩,⟨⟨Z787,Z4271,Z787,Z787⟩,⟨Z1585,Z5367,Z1585,Z1585⟩,(R u109 Z2325 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3291,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1106,Z4807,Z1106,Z1106⟩,⟨(R u98 Z1847 98),Z5603,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u113 Z2511 113)⟩,⟨⟨Z362,Z3524,Z362,Z362⟩,⟨Z1377,(R Z4966 u76 76),Z1377,Z1377⟩,⟨Z2043,Z5740,Z2043,Z2043⟩,Z2779⟩,⟨⟨(R u109 Z660 109),Z3813,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1537,Z5263,Z1537,Z1537⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,Z3023⟩,⟨⟨Z813,Z4530,Z813,Z813⟩,⟨Z1604,Z5395,Z1604,Z1604⟩,(R u45 Z2383 45),Z3189⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3317,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u119 Z1164 119),Z4849,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R u109 Z1906 109),Z5641,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2575⟩,⟨⟨Z406,Z3610,Z406,Z406⟩,⟨(R u84 Z1422 84),(R Z5050 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2060,Z5765,Z2060,Z2060⟩,(R (R u119 Z2836 119) u120 120)⟩,⟨⟨Z730,Z3853,Z730,Z730⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2256,Z5884,Z2256,Z2256⟩,Z3046⟩,⟨⟨(R u84 Z924 84),(R Z4718 u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1640,Z5445,Z1640,Z1640⟩,(R u109 Z2422 109),Z3209⟩⟩,⟨⟨⟨Z310,Z3380,Z310,Z310⟩,⟨(R u20 Z1201 20),(R Z4872 u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1982,Z5661,Z1982,Z1982⟩,(R u84 Z2669 84)⟩,⟨⟨Z519,Z3689,Z519,Z519⟩,⟨Z1477,Z5178,Z1477,Z1477⟩,⟨(R u109 Z2122 109),(R Z5811 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z768,Z3978,Z768,Z768⟩,⟨Z1569,Z5331,Z1569,Z1569⟩,(R (R Z2294 u76 76) u106 106),Z3084⟩,⟨⟨(R u84 Z1012 84),Z4769,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R Z5477 u120 120),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,Z2467,Z3250⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529996 ok529996)
