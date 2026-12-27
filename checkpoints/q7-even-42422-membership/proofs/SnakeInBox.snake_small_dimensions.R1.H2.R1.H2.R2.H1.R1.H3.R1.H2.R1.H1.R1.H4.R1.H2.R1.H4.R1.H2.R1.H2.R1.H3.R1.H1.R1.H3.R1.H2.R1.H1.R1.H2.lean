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
private def s529996 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 2105473) (lf 90119) (lf 90119)) (node (lf 1515697) (lf 774698303697911824) (lf 1515697) (lf 1515697)) (node (lf 1663171) (lf 927837188266770478) (lf 1663171) (lf 1663171)) (lf 141302345474257)) (node (node (lf 43432789811215) (lf 3211543) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460911) (lf 7600923328666862616592) (lf 12953460911) (lf 12953460911)) (node (lf 120960239378634) (lf 9372080996614564446262) (lf 120960239378634) (lf 120960239378634)) (lf 7315742763)) (node (node (lf 30238247673875) (lf 3359063) (lf 30238247673875) (lf 30238247673875)) (node (lf 105016045559963) (lf 6862972507520915324956) (lf 105016045559963) (lf 105016045559963)) (node (lf 16309182611) (lf 1008916275210747976) (lf 16309182611) (lf 16309182611)) (lf 68727597867061)) (node (node (lf 8191075032088930599054) (lf 927848736225869854) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 7084360466799689891884) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 1933420) (lf 1827037) (lf 1827037)) (lf 136905775456473))) (node (node (node (lf 1335443) (lf 70926889394241) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601226) (lf 6641539514444890226704) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12027664488512367419398) (lf 7896044232040197341236) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 876647)) (node (node (lf 113810124972175) (lf 3260715) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378164161762459666) (lf 9150503874056812068880) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 13893197967) (lf 9372080998813587701818) (lf 13893197967) (lf 13893197967)) (lf 110016824881924623630630988)) (node (node (lf 118209782145159) (lf 3342691) (lf 118209782145159) (lf 118209782145159)) (node (lf 68723570860061) (lf 774706004842872862) (lf 68723570860061) (lf 68723570860061)) (node (lf 119311441649815) (lf 1008918474234003532) (lf 119311441649815) (lf 119311441649815)) (lf 9298276040563618513076)) (node (node (lf 53328528777233) (lf 95668451278894) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691372719) (lf 864785693971841068) (lf 106115691372719) (lf 106115691372719)) (lf 6510321741) (lf 16980599019))) (node (node (node (lf 13356032135) (lf 1157564759124410560) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 7084324422609508073488) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 864791189650931766) (lf 1646665) (lf 1646665)) (lf 1990851)) (node (node (lf 44532435656719) (lf 3162431) (lf 44532435656719) (lf 44532435656719)) (node (lf 7986405399) (lf 1116971880479064080) (lf 7986405399) (lf 7986405399)) (node (lf 53331750395977) (lf 9150512907644345892928) (lf 53331750395977) (lf 53331750395977)) (lf 17114685615)) (node (node (lf 12550627475) (lf 3277173) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 8265006123018195828766) (lf 103916399665309) (lf 103916399665309)) (node (lf 48934106603593) (lf 9371954909019137376334) (lf 48934106603593) (lf 48934106603593)) (lf 113038991888536552793096246)) (node (node (lf 1008911880453079196) (lf 900827140743299136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751548590) (lf 1008900882047959084) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 8523604047) (lf 141304224719085))) (node (node (node (lf 13624270987) (lf 3178765) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 9371729694952907980816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258696) (lf 1008906378532257846) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1908967)) (node (node (lf 188435) (lf 3211591) (lf 188435) (lf 188435)) (node (lf 3825639449) (lf 1135012667535654936) (lf 3825639449) (lf 3825639449)) (node (lf 123709085573325) (lf 9372081002112122585152) (lf 123709085573325) (lf 123709085573325)) (lf 13577312604388730732592)) (node (node (lf 34636831121423) (lf 3359103) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697948) (lf 927828392173748254) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66526426767385) (lf 1135030259722092640) (lf 66526426767385) (lf 66526426767385)) (lf 9372063017957968232630)) (node (node (lf 15503646887) (lf 1135017070347386952) (lf 15503646887) (lf 15503646887)) (node (lf 106115691389089) (lf 9150422825756193669166) (lf 106115691389089) (lf 106115691389089)) (lf 70925010280481) (lf 14093889002893577470014)))) (node (node (node (node (lf 1106053) (lf 70927023841345) (lf 1106053) (lf 1106053)) (node (lf 1908921) (lf 1008885487810838544) (lf 1908921) (lf 1908921)) (node (lf 6778691661) (lf 9150593962542034059310) (lf 6778691661) (lf 6778691661)) (lf 123709622460577)) (node (node (lf 81604190059559036492267526) (lf 3326231) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460881) (lf 9150449830861283524624) (lf 12953460881) (lf 12953460881)) (node (lf 129757137731789) (lf 864793390553235514) (lf 129757137731789) (lf 129757137731789)) (lf 15906726091)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 7084387479601361141788) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761367) (lf 1135017065582559304) (lf 1761367) (lf 1761367)) (lf 112434676557187077582389300)) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 819749697698054188) (lf 34638307647519) (lf 34638307647519)) (lf 1810587) (lf 136905641107641))) (node (node (node (lf 1351813) (lf 70926084087873) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 7526983229984559317008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211393167559) (lf 7896107282434980642868) (lf 118211393167559) (lf 118211393167559)) (lf 1892581)) (node (node (lf 96217938911367) (lf 3162419) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852236853) (lf 8265069165716397735952) (lf 7852236853) (lf 7852236853)) (node (lf 14966972559) (lf 9150485886046581620800) (lf 14966972559) (lf 14966972559)) (lf 110016824868412175078228012)) (node (node (lf 963870385950048390) (lf 3244397) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570745373) (lf 9150368773764572102686) (lf 68723570745373) (lf 68723570745373)) (node (lf 135804653068487) (lf 1144026463994773580) (lf 135804653068487) (lf 135804653068487)) (lf 1135043461982748852)) (node (node (lf 88521357631633) (lf 837769597188259894) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200686117039) (lf 7527172396562072010796) (lf 140200686117039) (lf 140200686117039)) (lf 16980386013) (lf 16846315707))) (node (node (node (lf 9731907719) (lf 1157563659344150720) (lf 9731907719) (lf 9731907719)) (node (lf 846773498580123812) (lf 774698306382430224) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5973352521) (lf 9298023804341949300790) (lf 5973352521) (lf 5973352521)) (lf 7852630117)) (node (node (lf 97317584773263) (lf 3326271) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669463) (lf 9372062961325334003728) (lf 135802102669463) (lf 135802102669463)) (node (lf 53331750395921) (lf 963875880890449984) (lf 53331750395921) (lf 53331750395921)) (lf 15503843503)) (node (node (lf 10478164998020239958042) (lf 3211639) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 7527172388865490616350) (lf 139100906021021) (lf 139100906021021)) (node (lf 66526963769431) (lf 9298276019115222040654) (lf 66526963769431) (lf 66526963769431)) (lf 136905775538359)) (node (node (lf 1351843) (lf 105564055928896) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1135001672419770412) (lf 1581121) (lf 1581121)) (lf 15101321375) (lf 139104664527069))) (node (node (node (lf 3020136465) (lf 3293453) (lf 3020136465) (lf 3020136465)) (node (lf 11745452175) (lf 7527091316375616405520) (lf 11745452175) (lf 11745452175)) (node (lf 13893214411) (lf 9150548930943806783542) (lf 13893214411) (lf 13893214411)) (lf 1892519)) (node (node (lf 1269907) (lf 3342663) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 1008919572671741976) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573265) (lf 918844282663174216) (lf 123709085573265) (lf 123709085573265)) (lf 1990771)) (node (node (lf 105014166282395) (lf 734173610343907344) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 1135043453861691504) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)) (node (node (lf 401417) (lf 1117005968225271886) (lf 401417) (lf 401417)) (node (lf 106115557171361) (lf 7600923345159537033262) (lf 106115557171361) (lf 106115557171361)) (lf 106390194929471084095537184) (lf 17249067259)))) (node (node (node (node (lf 1597573) (lf 70927023743073) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 7379400270195359711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 178127595274312) (lf 1135002771931398190) (lf 178127595274312) (lf 178127595274312)) (lf 8302034753247350751392)) (node (node (lf 81605370723245044590043142) (lf 3375389) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959857171) (lf 7600959357463881646096) (lf 3959857171) (lf 3959857171)) (node (lf 12322848423588720623630) (lf 900822187572265018) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 1925291)) (node (node (lf 47832447049751) (lf 3490145) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 9298023790048298139676) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 927853680941187148) (lf 65426780905495) (lf 65426780905495)) (lf 112434676557187076642734132)) (node (node (lf 18144022437905) (lf 878307491996762156) (lf 18144022437905) (lf 18144022437905)) (node (lf 96114251527134608856891438) (lf 9150422824656682041388) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1826971) (lf 9445854497302812229816))) (node (node (node (lf 4764917767) (lf 141304359002305) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 711647913478176784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118210990497927) (lf 7896134304032744914996) (lf 118210990497927) (lf 118210990497927)) (lf 1876131)) (node (node (lf 7600770206283894702214) (lf 3309875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058213) (lf 963849490866536464) (lf 12685058213) (lf 12685058213)) (node (lf 62127843434573) (lf 8265060184905422045248) (lf 62127843434573) (lf 62127843434573)) (lf 139104127393965)) (node (node (lf 10330573028833030774806) (lf 3285391) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 95509714830349899919622172) (lf 7896026205547059920926) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076798002144061571270) (lf 1117005965339295822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440279127)) (node (node (lf 123705863954577) (lf 864793393975787578) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911243935) (lf 7600977387255553949740) (lf 105015911243935) (lf 105015911243935)) (lf 16980353181) (lf 70926889558125))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 9150359758868735950864) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 7896125297933001785398) (lf 114912455614601) (lf 114912455614601)) (lf 16443580645)) (node (node (lf 114910844690577) (lf 3547567) (lf 114910844690577) (lf 114910844690577)) (node (lf 855785096552431766) (lf 1008905279020367896) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 62127843385361) (lf 9150593972437638709312) (lf 62127843385361) (lf 62127843385361)) (lf 128658297176238)) (node (node (lf 12684894365) (lf 3309943) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472877) (lf 9371846796239801221150) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332287332425) (lf 1117015860944044116) (lf 53332287332425) (lf 53332287332425)) (lf 136905775440087)) (node (node (lf 11611185285) (lf 1135014321366990912) (lf 11611185285) (lf 11611185285)) (node (lf 70922862567457) (lf 9297978763947629002798) (lf 70922862567457) (lf 70922862567457)) (lf 17114587343) (lf 9445872513900345131228))) (node (node (node (lf 1207006483456327690) (lf 3244303) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 7010555477762724118670) (lf 7379535378184181071888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (lf 8121098345)) (node (node (lf 12147990675) (lf 3211601) (lf 12147990675) (lf 12147990675)) (node (lf 16711688377) (lf 138546787516440) (lf 16711688377) (lf 16711688377)) (node (lf 123709085524113) (lf 8265069196502723313736) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 105014166282383) (lf 1008895936393117712) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211759) (lf 1134993975838375966) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354476007638) (lf 1228822) (lf 136354476007638) (lf 136354476007638)) (lf 70926621122649)) (node (node (lf 1450151) (lf 1117015863829921888) (lf 1450151) (lf 1450151)) (node (lf 141300197695649) (lf 9298023799943902789678) (lf 141300197695649) (lf 141300197695649)) (lf 123710025179345) (lf 17249067199)))) (node (node (node (node (lf 1597575) (lf 70926889590881) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833034) (lf 9150287701274697891856) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 56630151028807) (lf 819754093865517108) (lf 56630151028807) (lf 56630151028807)) (lf 9445746396616225063072)) (node (node (lf 87420906365063) (lf 3293473) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717969939) (lf 7600977371862391160848) (lf 7717969939) (lf 7717969939)) (node (lf 14966989007) (lf 9150593969139103825978) (lf 14966989007) (lf 14966989007)) (lf 62129722712141)) (node (node (lf 84023517546408279781031942) (lf 3195235) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548349) (lf 1144000075715706908) (lf 1548349) (lf 1548349)) (node (lf 122610110881991) (lf 1135019264605585484) (lf 122610110881991) (lf 122610110881991)) (lf 139104933028069)) (node (node (lf 53330676293663) (lf 878307492130979886) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251522628260181950494) (lf 7600923344060025405484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1663131) (lf 8523849851))) (node (node (node (lf 10134610055) (lf 141304224751809) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 6420241635954756255760) (lf 7315234859) (lf 7315234859)) (node (lf 7896134315035445444742) (lf 8264979114614571089974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892515)) (node (node (lf 7600842271574514024582) (lf 3244349) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 1008885488885170192) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 9371864829330008408128) (lf 44535523123217) (lf 44535523123217)) (lf 1135037413930401964)) (node (node (lf 10537361547) (lf 3482023) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187757) (lf 7527109338470707314718) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076798002144061472918) (lf 9371909873022863589454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69826975031351)) (node (node (lf 123708011454621) (lf 918836589504331834) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833775) (lf 9371864818334892130348) (lf 140200551833775) (lf 140200551833775)) (lf 8523620447) (lf 68727329366077))) (node (node (node (lf 352267) (lf 3293443) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 7084333429808762830864) (lf 11879702699) (lf 11879702699)) (node (lf 119311039013001) (lf 7896134305132256542774) (lf 119311039013001) (lf 119311039013001)) (lf 1099008067021611172)) (node (node (lf 936845490254913678) (lf 3260741) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9076653869361651826838) (lf 100063074762776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553901283135817486237712) (lf 1135012667536048192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129722695761)) (node (node (lf 990895282853224602) (lf 3449251) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971869) (lf 9298077834343338311710) (lf 139100905971869) (lf 139100905971869)) (node (lf 48933972287513) (lf 9150593984532266614870) (lf 48933972287513) (lf 48933972287513)) (lf 140204310421687)) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421881) (lf 837765193840148526) (lf 106115691421881) (lf 106115691421881)) (lf 1843297) (lf 9335178535360133824700))) (node (node (node (lf 1171471) (lf 3375377) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 837748703044780048) (lf 4362477613) (lf 4362477613)) (node (lf 893005) (lf 1135007169977909302) (lf 893005) (lf 893005)) (lf 15638241481)) (node (node (lf 12080791684) (lf 3342673) (lf 12080791684) (lf 12080791684)) (node (lf 34638710399019) (lf 6420241642551826022428) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008921229322158224) (lf 1117002666804412488) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577880275)) (node (node (lf 105014031999119) (lf 100066497314840) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956079) (lf 7527055302971760164908) (lf 69823350956079) (lf 69823350956079)) (node (lf 778333) (lf 1556542) (lf 778333) (lf 778333)) (lf 136905775554777)) (node (node (lf 1450149) (lf 139648916504688) (lf 1450149) (lf 1450149)) (node (lf 9445602264933595480224) (lf 8265042160611307880494) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123710025113761) (lf 17114783967))))) (node (node (node (node (node (lf 155655) (lf 70927023841401) (lf 155655) (lf 155655)) (node (lf 1450121) (lf 918813493921251344) (lf 1450121) (lf 1450121)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (lf 123709890896033)) (node (node (lf 43433863553039) (lf 3227927) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 864770298930003984) (lf 11879702673) (lf 11879702673)) (node (lf 129756332400842) (lf 7379562422871689527354) (lf 129756332400842) (lf 129756332400842)) (lf 7181262891)) (node (node (lf 47830433718291) (lf 3178841) (lf 47830433718291) (lf 47830433718291)) (node (lf 138001528627387) (lf 7084333436405832597532) (lf 138001528627387) (lf 138001528627387)) (node (lf 1089988771729391762) (lf 9150593976835685220424) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528305913909)) (node (node (lf 8191210140627843104918) (lf 1008895937332641822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576082975) (lf 7084369473998944649260) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810643) (lf 1998964) (lf 1810643) (lf 1810643)) (lf 136905775325369))) (node (node (node (lf 1597587) (lf 70926621089889) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 6862900443329807499280) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027736546106405347334) (lf 8264979113515059462196) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 942183)) (node (node (lf 113811198713999) (lf 3309867) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378164162030895122) (lf 9298077826646756917264) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 14966972615) (lf 7527172407557188288576) (lf 14966972615) (lf 14966972615)) (lf 110016824881924623630630956)) (node (node (lf 819742003734659206) (lf 3457383) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33538661785629) (lf 9150359766565317345310) (lf 33538661785629) (lf 33538661785629)) (node (lf 135804250415255) (lf 9150593979034708475980) (lf 135804250415255) (lf 135804250415255)) (lf 1135043461982863540)) (node (node (lf 53328528744465) (lf 107214061568046) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691372703) (lf 9150449846254446313516) (lf 106115691372703) (lf 106115691372703)) (lf 8389402717) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 9482770506747171569856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 7379472327789397770256) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436416071) (lf 7896071254737473241142) (lf 5436416071) (lf 5436416071)) (lf 1990819)) (node (node (lf 5436088337) (lf 3211583) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 1134986279256981520) (lf 65425170161687) (lf 65425170161687)) (node (lf 62127843418185) (lf 9298086860234290741312) (lf 62127843418185) (lf 62127843418185)) (lf 15772278959)) (node (node (lf 6862900449933387776138) (lf 3309941) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021045) (lf 864777997390446622) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882133) (lf 1117005965339525198) (lf 66526426882133) (lf 66526426882133)) (lf 113039213253971785714155574)) (node (node (lf 8265006124671624773776) (lf 107215269298240) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548574) (lf 9150593961442522431532) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101321431) (lf 141304224719037))) (node (node (node (lf 11476885643) (lf 3195149) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 810727103401459728) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443769480) (lf 1116992771199762486) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577798375)) (node (node (lf 221203) (lf 3227975) (lf 221203) (lf 221203)) (node (lf 4362543129) (lf 918844280247222296) (lf 4362543129) (lf 4362543129)) (node (lf 114912858316945) (lf 7600977402648716738632) (lf 114912858316945) (lf 114912858316945)) (lf 13577380161132188794928)) (node (node (lf 34636696838159) (lf 3383707) (lf 34636696838159) (lf 34636696838159)) (node (lf 9298023808194401632412) (lf 9298086841542593069086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 103972048137830297584173128) (lf 1144037459111051360) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 9150697582724241866934)) (node (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 9297996778346138517550) (lf 141300197744825) (lf 141300197744825)) (lf 70925010214945) (lf 14093889002893577273406)))) (node (node (node (node (lf 1138821) (lf 70927023808625) (lf 1138821) (lf 1138821)) (node (lf 1908873) (lf 5829873768000938803216) (lf 1908873) (lf 1908873)) (node (lf 1459221260487196744) (lf 9298167915131978907694) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 141302345441441)) (node (node (lf 81605370651179753903570950) (lf 3375385) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 864788446912544912) (lf 9298023783451228373008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (lf 15906726059)) (node (node (lf 30238247673863) (lf 3375457) (lf 30238247673863) (lf 30238247673863)) (node (lf 138001528610987) (lf 7379562406379015110684) (lf 138001528610987) (lf 138001528610987)) (node (lf 65426915254343) (lf 1144024264971518024) (lf 65426915254343) (lf 65426915254343)) (lf 112434676557187077582258228)) (node (node (lf 1318945) (lf 837764099630121004) (lf 1318945) (lf 1318945)) (node (lf 69823216672799) (lf 7084387488397454164012) (lf 69823216672799) (lf 69823216672799)) (lf 1827027) (lf 141303956054201))) (node (node (node (lf 1105927) (lf 116061638510497148659564608) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810658) (lf 711647911599128592) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 127007486189767) (lf 9298059832039456702516) (lf 127007486189767) (lf 127007486189767)) (lf 1925349)) (node (node (lf 113810124955783) (lf 3195187) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685090997) (lf 927820695592353808) (lf 12685090997) (lf 12685090997)) (node (lf 8191291231262545068174) (lf 9298059838636526469184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 110016824881924623227781164)) (node (node (lf 7896026205551422750854) (lf 3260781) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95507501207548606221221916) (lf 9297942726354516951070) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 122609976533143) (lf 9298276018015710412876) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 106113677910173) (lf 100066497560630) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 8265042159511796252716) (lf 140200686117023) (lf 140200686117023)) (lf 15101304989) (lf 9372081034555501134010))) (node (node (node (lf 13490004103) (lf 3162371) (lf 13490004103) (lf 13490004103)) (node (lf 1062946280693907620) (lf 7895981161854204739600) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 893029)) (node (node (lf 114909770817679) (lf 3350935) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015642742935) (lf 1008893184392282136) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418129) (lf 9298122889031309770816) (lf 62127843418129) (lf 62127843418129)) (lf 17114456239)) (node (node (lf 10805813403) (lf 3228023) (lf 10805813403) (lf 10805813403)) (node (lf 106115557138605) (lf 8265042151815214858270) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332287348761) (lf 9372062995410194464846) (lf 53332287348761) (lf 53332287348761)) (lf 140204444672231)) (node (node (lf 1368227) (lf 107215269527616) (lf 1368227) (lf 1368227)) (node (lf 35738356260897) (lf 1144008871808729132) (lf 35738356260897) (lf 35738356260897)) (lf 14967038159) (lf 139104664527037))) (node (node (node (lf 5167620113) (lf 3326221) (lf 5167620113) (lf 5167620113)) (node (lf 12819226791) (lf 7896026197850478526480) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (lf 16577781959)) (node (node (lf 1728659) (lf 3424585) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 117655261069336) (lf 16711622839) (lf 16711622839)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (lf 7986913395)) (node (node (lf 88521357582479) (lf 878288798419763216) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244535) (lf 9298167906335885885470) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043081) (lf 1144050653250650224) (lf 136903762043081) (lf 136903762043081)) (lf 70926621139061)) (node (node (lf 860209) (lf 1117005970372755534) (lf 860209) (lf 860209)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (lf 106390194929471084095471648) (lf 17249067255)))) (node (node (node (node (lf 1138823) (lf 70927023743041) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 7526974222785304559632) (lf 58827026571307) (lf 58827026571307)) (node (lf 178127595274316) (lf 1144009971320356910) (lf 178127595274316) (lf 178127595274316)) (lf 9445746397716005191840)) (node (node (lf 81605370723245044522893318) (lf 3178785) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7718002741) (lf 8265042144118633463824) (lf 7718002741) (lf 7718002741)) (node (lf 14027448523) (lf 8265069188806141919290) (lf 14027448523) (lf 14027448523)) (lf 16846250155)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 9371810766343270563868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038939215151126) (lf 9150512914241415659596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104933028083)) (node (node (lf 35736342749209) (lf 900814494413422636) (lf 35736342749209) (lf 35736342749209)) (node (lf 96114251527134608856891422) (lf 9297996777246626889772) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1728715) (lf 9187586568371679461560))) (node (node (node (lf 9597689991) (lf 141304358969569) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 9150296708473952649232) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 8265069185507607035956) (lf 127008023109831) (lf 127008023109831)) (lf 1925351)) (node (node (lf 7600842263877932630150) (lf 3326259) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 8265105194513416765456) (lf 16443220149) (lf 16443220149)) (node (lf 44535523155985) (lf 918839884616663104) (lf 44535523155985) (lf 44535523155985)) (lf 1135037413930598604)) (node (node (lf 10330573028832560988168) (lf 3375473) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 95509714816837451367415836) (lf 8264961087021922041886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8191327264458147414166) (lf 8265105228598277226574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440148023)) (node (node (lf 123708011454623) (lf 878307492936286266) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866543) (lf 8265060173910305767468) (lf 140200551866543) (lf 140200551866543)) (lf 1135030266232406172) (lf 70926889558109))) (node (node (node (lf 900799099506311300) (lf 3227907) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34637770743823) (lf 9297933711458680799248) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (lf 16443613413)) (node (node (lf 792721505079378056) (lf 3178821) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1107989974287311014) (lf 918834384642424856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 62128917192721) (lf 9298167925027583557696) (lf 62128917192721) (lf 62128917192721)) (lf 139653681889454)) (node (node (lf 14832378013) (lf 3342711) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472861) (lf 8265060166213724373022) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526963769429) (lf 136347495825492) (lf 66526963769429) (lf 66526963769429)) (lf 136905775440055)) (node (node (lf 15369347237) (lf 1144019869408149568) (lf 15369347237) (lf 15369347237)) (node (lf 96718788228421268288241696) (lf 7084387489496965791790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 14966972575) (lf 9445872513900345131196))) (node (node (node (lf 1207006484530069514) (lf 3260687) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 4362477615) (lf 7527109330774125920272) (lf 4362477615) (lf 4362477615)) (node (lf 7315529805) (lf 9298167919530025418806) (lf 7315529805) (lf 7315529805)) (lf 7584161865)) (node (node (lf 98966516678788) (lf 3244369) (lf 98966516678788) (lf 98966516678788)) (node (lf 1116998273120780468) (lf 6420178592157042720796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1008921229322191048) (lf 927851481917931592) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846332147)) (node (node (lf 87421577519247) (lf 1008913528579162128) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356211743) (lf 1144001175227334686) (lf 35738356211743) (lf 35738356211743)) (node (lf 136354006221000) (lf 1310752) (lf 136354006221000) (lf 136354006221000)) (lf 113643749955258445145505848)) (node (node (lf 1515687) (lf 1135030262339436640) (lf 1515687) (lf 1515687)) (node (lf 7121298999747529801888) (lf 9371810776238875213870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 141302345490649) (lf 141304358756543)))) (node (node (node (node (lf 1204363) (lf 70926889590849) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318609451) (lf 9297861653864642740240) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 56630687899719) (lf 7896026217641687826484) (lf 56630687899719) (lf 56630687899719)) (lf 843877)) (node (node (lf 96216999387271) (lf 3162411) (lf 96216999387271) (lf 96216999387271)) (node (lf 7718002707) (lf 918813494458548240) (lf 7718002707) (lf 7718002707)) (node (lf 14027448463) (lf 9298167921729048674362) (lf 14027448463) (lf 14027448463)) (lf 68727060930637)) (node (node (lf 100615985488007) (lf 3228003) (lf 100615985488007) (lf 100615985488007)) (node (lf 33539064504365) (lf 6420241643651337650206) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804653084887) (lf 8265105227498765598796) (lf 135804653084887) (lf 135804653084887)) (lf 139104933028021)) (node (node (lf 18143888220177) (lf 918829992434565166) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691405495) (lf 864785692092792876) (lf 106115691405495) (lf 106115691405495)) (lf 2056347) (lf 8523833403))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 13355835527) (lf 13355835527)) (node (lf 7315365933) (lf 6641602564839673528336) (lf 7315365933) (lf 7315365933)) (node (lf 8486430125394151096454) (lf 837769593765707830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990891)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 9150593946049359642640) (lf 4228309015) (lf 4228309015)) (node (lf 62128917192783) (lf 7896134310629814681664) (lf 62128917192783) (lf 62128917192783)) (lf 9298226494919463764140)) (node (node (lf 12550643867) (lf 3178869) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 837756399626174494) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076798001593970114710) (lf 1008919573745631310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113039213253971786519593046)) (node (node (lf 123708011454609) (lf 1008908582051905594) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551833759) (lf 8265069181109560524844) (lf 140200551833759) (lf 140200551833759)) (lf 6510338079) (lf 139105067245805))) (node (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 12819243183) (lf 8264925050528321617936) (lf 12819243183) (lf 12819243183)) (node (lf 1044953874766045382) (lf 8265069186607118663734) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1892455)) (node (node (lf 7674638256168252850312) (lf 3293509) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 1135007169977434136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 101553901350691461298487312) (lf 1144019866925006912) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 70926084186193)) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 9371864810638310735902) (lf 139100905906333) (lf 139100905906333)) (node (lf 66526426865689) (lf 1135024762163953750) (lf 66526426865689) (lf 66526426865689)) (lf 140204310192311)) (node (node (lf 12282355879) (lf 1008916278633300040) (lf 12282355879) (lf 12282355879)) (node (lf 106115691421873) (lf 7896044228741662457902) (lf 106115691421873) (lf 106115691421873)) (lf 53332690018385) (lf 9445872510601273245884))) (node (node (node (lf 25839664226315) (lf 3457297) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583834161) (lf 9150422809263519252496) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323595) (lf 1144014369366868022) (lf 130306155323595) (lf 130306155323595)) (lf 16712016073)) (node (node (lf 12080873604) (lf 3375445) (lf 12080873604) (lf 12080873604)) (node (lf 4094124075) (lf 7084324429206577840156) (lf 4094124075) (lf 4094124075)) (node (lf 1008921229187940496) (lf 8265105225299742343240) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007157)) (node (node (lf 122606218043535) (lf 107215269134360) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823350956063) (lf 7600842279266732589100) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 1622086) (lf 761931) (lf 761931)) (lf 136905775554745)) (node (node (lf 1515685) (lf 139651063988336) (lf 1515685) (lf 1515685)) (node (lf 9445602264933327044768) (lf 918829989012013102) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709890961617) (lf 17114783935))))) (node (node (node (node (node (lf 155659) (lf 70927023841393) (lf 155659) (lf 155659)) (node (lf 1908913) (lf 79170474541072) (lf 1908913) (lf 1908913)) (node (lf 5704884297) (lf 8265105211006091182126) (lf 5704884297) (lf 5704884297)) (lf 141302345474209)) (node (node (lf 43433863536651) (lf 3277079) (lf 43433863536651) (lf 43433863536651)) (node (lf 12953460909) (lf 8265006115321614434320) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472298815690) (lf 864793388674187322) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1941739)) (node (node (lf 17044108140551) (lf 3211609) (lf 17044108140551) (lf 17044108140551)) (node (lf 103916399583387) (lf 9371729701549977747484) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852466261) (lf 9371954905720602493000) (lf 7852466261) (lf 7852466261)) (lf 68727329169461)) (node (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 7527091331768779194412) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810635) (lf 2015350) (lf 1810635) (lf 1810635)) (lf 141303956283609))) (node (node (node (lf 7158066364012550996100) (lf 70926621089857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 7084261372214724771856) (lf 96218878664843) (lf 96218878664843)) (node (lf 12027736550504451858438) (lf 9298023803242437673012) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 942187)) (node (node (lf 96217938911371) (lf 3326251) (lf 96217938911371) (lf 96217938911371)) (node (lf 1378164162030911506) (lf 9371864802941729341456) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 122609439662223) (lf 8265042170506912530496) (lf 122609439662223) (lf 122609439662223)) (lf 110016382146554406048989228)) (node (node (lf 963857191810515078) (lf 3178861) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570810925) (lf 7084333437505344225310) (lf 68723570810925) (lf 68723570810925)) (node (lf 118211661586583) (lf 1117004865827897420) (lf 118211661586583) (lf 118211661586583)) (lf 1117027414004498612)) (node (node (lf 53330676293657) (lf 878307492533633076) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200686117047) (lf 9298023798844391161900) (lf 140200686117047) (lf 140200686117047)) (lf 8389369941) (lf 17114816755))) (node (node (node (lf 1677860873) (lf 1157564759124213952) (lf 1677860873) (lf 1677860873)) (node (lf 130304812916909) (lf 7527046280379342618640) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286983) (lf 8265006136212335362102) (lf 5973286983) (lf 5973286983)) (lf 8929278100447367282850)) (node (node (lf 82209907429036952849072136) (lf 3244351) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015777091735) (lf 1143993478645940240) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535388905489) (lf 9371873836529263165504) (lf 44535388905489) (lf 44535388905489)) (lf 17114652879)) (node (node (lf 1286173) (lf 3342709) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 9150449838557864919070) (lf 103916399599773) (lf 103916399599773)) (node (lf 48934106603545) (lf 1135020364117442638) (lf 48934106603545) (lf 48934106603545)) (lf 113039213249465437307715638)) (node (node (lf 1008911880453079184) (lf 1008911880586788928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751483038) (lf 9298167914032467279916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101321423) (lf 141304224653533))) (node (node (node (lf 13624500363) (lf 3244301) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904783) (lf 7896017190651223769104) (lf 105015105904783) (lf 105015105904783)) (node (lf 1044953874766045320) (lf 8265105215404137693238) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2023655)) (node (node (lf 679955) (lf 3260743) (lf 679955) (lf 679955)) (node (lf 8120639513) (lf 1144026463994478616) (lf 8120639513) (lf 8120639513)) (node (lf 123709085573321) (lf 918844280784126024) (lf 123709085573321) (lf 123709085573321)) (lf 13577380161131920359472)) (node (node (lf 88521357615255) (lf 3473791) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298010295745849426076) (lf 963857189192777758) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 103972048137830297584074776) (lf 9372063005305799114848) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9372063017957162926262)) (node (node (lf 466983) (lf 1008919577168183374) (lf 466983) (lf 466983)) (node (lf 106115691323553) (lf 7379562416274619760686) (lf 106115691323553) (lf 106115691323553)) (lf 106390194929471084095537232) (lf 14093889002893308837950)))) (node (node (node (node (lf 1204357) (lf 70927023808609) (lf 1204357) (lf 1204357)) (node (lf 8560118009300832780424) (lf 6346382602065745772560) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 178126521466952) (lf 9371954891426951331886) (lf 178126521466952) (lf 178126521466952)) (lf 141302345375905)) (node (node (lf 81605370723237347941498886) (lf 3424537) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873589) (lf 9371810759746200797200) (lf 3959873589) (lf 3959873589)) (node (lf 44535523106831) (lf 9298023806540972556346) (lf 44535523106831) (lf 44535523106831)) (lf 2056427)) (node (node (lf 47832447000599) (lf 3440993) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844155546) (lf 8265006121918684200988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106488855) (lf 9298276015816687157320) (lf 48934106488855) (lf 48934106488855)) (lf 112434528969722038816768052)) (node (node (lf 18144022470681) (lf 878304193461829676) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216607263) (lf 8264979109117012951084) (lf 69823216607263) (lf 69823216607263)) (lf 1827019) (lf 9445854497302812360920))) (node (node (node (lf 1543626759) (lf 141304359002361) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 7895918111459421437968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113812943986823) (lf 9371846808334429126708) (lf 113812943986823) (lf 113812943986823)) (lf 1990885)) (node (node (lf 113811198828687) (lf 3227955) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859493557) (lf 9150512881256066826256) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 9371846814931498893376) (lf 1712209) (lf 1712209)) (lf 139104127590605)) (node (node (lf 48930482233367) (lf 3309933) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714830349899919687724) (lf 7527091324072197799966) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 135804653068439) (lf 9372062994310682837068) (lf 135804653068439) (lf 135804653068439)) (lf 69827109511255)) (node (node (lf 123705863954589) (lf 963870386754863158) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309487) (lf 900814490990870572) (lf 105015911309487) (lf 105015911309487)) (lf 16980353229) (lf 2072701))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674276) (lf 8264916043329066860560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013063) (lf 8265042165009354391606) (lf 119311039013063) (lf 119311039013063)) (lf 958565)) (node (node (lf 114910844559503) (lf 3375425) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505322647) (lf 864785690750451736) (lf 135802505322647) (lf 135802505322647)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (lf 139653682086094)) (node (node (lf 103914654638235) (lf 3252619) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 900806794409476126) (lf 106115557138589) (lf 106115557138589)) (node (lf 48934106505241) (lf 9372081009808703979598) (lf 48934106505241) (lf 48934106505241)) (lf 140204444672215)) (node (node (lf 1400995) (lf 1116999922857476160) (lf 1400995) (lf 1400995)) (node (lf 70922862583869) (lf 7896026214343152943150) (lf 70922862583869) (lf 70922862583869)) (lf 17114587351) (lf 139104664395965))) (node (node (node (lf 5167751185) (lf 3162383) (lf 5167751185) (lf 5167751185)) (node (lf 11745419407) (lf 8264961079325340647440) (lf 11745419407) (lf 11745419407)) (node (lf 13893197963) (lf 9371909859828724056118) (lf 13893197963) (lf 13893197963)) (lf 15503777959)) (node (node (lf 10403111059) (lf 3359055) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 123152819290136) (lf 12953526453) (lf 12953526453)) (node (lf 114912724066449) (lf 9298077857433082495048) (lf 114912724066449) (lf 114912724066449)) (lf 958579)) (node (node (lf 105014166282391) (lf 783715955024183312) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244527) (lf 9371954882630858309662) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930377) (lf 1144052852273938544) (lf 136904298930377) (lf 136904298930377)) (lf 66528440393817)) (node (node (lf 860217) (lf 123156241973344) (lf 860217) (lf 860217)) (node (lf 106115557105825) (lf 864786793483468846) (lf 106115557105825) (lf 106115557105825)) (lf 106390194929471083827036192) (lf 141304358953151)))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 702640712344371216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (lf 9445746397716005126304)) (node (node (lf 96216999387275) (lf 3211553) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717953555) (lf 900799097828081680) (lf 7717953555) (lf 7717953555)) (node (lf 14027448519) (lf 927843785336537146) (lf 14027448519) (lf 14027448519)) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 3539297) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126003273486385306) (lf 9298077833243826683932) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 135804250415315) (lf 9298086866831360507980) (lf 135804250415315) (lf 135804250415315)) (lf 136905641320629)) (node (node (lf 53328528793625) (lf 837765199141748782) (lf 53328528793625) (lf 53328528793625)) (node (lf 96114251527134608856825886) (lf 7379562415175108132908) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056403) (lf 9445854497302006923448))) (node (node (node (lf 10134560903) (lf 141304358969537) (lf 10134560903) (lf 10134560903)) (node (lf 4094009387) (lf 9297870661063897497616) (lf 4094009387) (lf 4094009387)) (node (lf 118211393151111) (lf 963869283820683316) (lf 118211393151111) (lf 118211393151111)) (lf 1990887)) (node (node (lf 7600842271574581174410) (lf 3178813) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154597) (lf 963849492611383312) (lf 16443154597) (lf 16443154597)) (node (lf 53331750412361) (lf 9150503900445091135552) (lf 53331750412361) (lf 53331750412361)) (lf 1135037413930598572)) (node (node (lf 10330573028833030774792) (lf 3441009) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 95509714830349899516968988) (lf 819742001116659742) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076798002144061571222) (lf 963883577471844430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 65428660084791)) (node (node (lf 106113677893777) (lf 900822190994817082) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866527) (lf 918828889500385324) (lf 140200551866527) (lf 140200551866527)) (lf 6510338135) (lf 70926889558077))) (node (node (node (lf 1138699) (lf 3260675) (lf 1138699) (lf 1138699)) (node (lf 11142112670088899641358) (lf 9371720687753653223440) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119310502125705) (lf 9150503894947532996662) (lf 119310502125705) (lf 119310502125705)) (lf 15906676901)) (node (node (lf 936836693155233928) (lf 3195205) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974287310998) (lf 963870381587218456) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 101553901350691461298487368) (lf 9371954901322555981888) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 139653413453998)) (node (node (lf 121508719763613) (lf 3375481) (lf 121508719763613) (lf 121508719763613)) (node (lf 103915996946589) (lf 918821192918990878) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332287332377) (lf 138546787516500) (lf 53332287332377) (lf 53332287332377)) (lf 136905775308983)) (node (node (lf 12148056197) (lf 1144021520621748288) (lf 12148056197) (lf 12148056197)) (node (lf 96718788228421268288176160) (lf 7379535394676855488558) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 17114587295) (lf 9445872513900345000124))) (node (node (node (lf 1207006484530167818) (lf 3293455) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 3288719377) (lf 7896044212248988041232) (lf 3288719377) (lf 3288719377)) (node (lf 663629) (lf 9371954895824997842998) (lf 663629) (lf 663629)) (lf 15638257865)) (node (node (lf 10470178948) (lf 3260753) (lf 10470178948) (lf 10470178948)) (node (lf 1531963) (lf 7084261378811794538524) (lf 1531963) (lf 1531963)) (node (lf 941365585509941392) (lf 9150512912042392404040) (lf 941365585509941392) (lf 941365585509941392)) (lf 16443662547)) (node (node (lf 105014032031895) (lf 89619862257680) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823350956087) (lf 6862972516317008347180) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454570696) (lf 1392682) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 113643749955257345633878072)) (node (node (lf 1368201) (lf 1144037461594194016) (lf 1368201) (lf 1368201)) (node (lf 9445602264933595545776) (lf 7527172397661583638574) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025179297) (lf 17114816759)))) (node (node (node (node (lf 1335435) (lf 70926889525345) (lf 1335435) (lf 1335435)) (node (lf 10994736874783114616842) (lf 6346391609265000529936) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 56630687948871) (lf 8264961099116549947444) (lf 56630687948871) (lf 56630687948871)) (lf 876645)) (node (node (lf 113809185431687) (lf 3195179) (lf 113809185431687) (lf 113809185431687)) (node (lf 1378133375436881938) (lf 8265060158517142978576) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 13893198023) (lf 1135009369001164858) (lf 13893198023) (lf 13893198023)) (lf 68727060930605)) (node (node (lf 118208171532423) (lf 3260771) (lf 118208171532423) (lf 118208171532423)) (node (lf 33539064504349) (lf 7084324430306089467934) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610110881943) (lf 963882477960216652) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461493)) (node (node (lf 35736342732825) (lf 1008901984982138926) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405471) (lf 7896071249239915102252) (lf 106115691405471) (lf 106115691405471)) (lf 9224371956932425629850) (lf 17114833147))) (node (node (node (lf 11208417415) (lf 141303956119745) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511147) (lf 6715389541134645952528) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 9150422830154240180278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925315)) (node (node (lf 2214731791) (lf 3309885) (lf 2214731791) (lf 2214731791)) (node (lf 7986470967) (lf 9298167898639304491024) (lf 7986470967) (lf 7986470967)) (node (lf 53331750412305) (lf 8265069192104676802624) (lf 53331750412305) (lf 53331750412305)) (lf 1135037413527748780)) (node (node (lf 10671579275) (lf 3195253) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472891) (lf 7527136360068471586846) (lf 139101174472891) (lf 139101174472891)) (node (lf 1777753) (lf 9150593980134220103758) (lf 1777753) (lf 1777753)) (lf 113039213253971786519593014)) (node (node (lf 864779649745649808) (lf 102265521045562) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551768223) (lf 927836088755142700) (lf 140200551768223) (lf 140200551768223)) (lf 6376054863) (lf 139105067245757))) (node (node (node (lf 10403045515) (lf 3326211) (lf 10403045515) (lf 10403045515)) (node (lf 11879702671) (lf 783705507516235792) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819656) (lf 927841586313281590) (lf 972891882211819656) (lf 972891882211819656)) (lf 7986798663)) (node (node (lf 936845490254913672) (lf 3342661) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4362543159) (lf 1144014369366392856) (lf 4362543159) (lf 4362543159)) (node (lf 101553901350691461164236816) (lf 9298276011418640646208) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 13577380161132188991568)) (node (node (lf 18144022421519) (lf 3187075) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 7896134291938117009438) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332287234073) (lf 1144031961552912470) (lf 53332287234073) (lf 53332287234073)) (lf 9372063017957968363734)) (node (node (lf 11745419399) (lf 1008916280780783688) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 8264979110216524578862) (lf 106115691421857) (lf 106115691421857)) (lf 70925010280529) (lf 2089087))) (node (node (node (lf 43431850270731) (lf 3522833) (lf 43431850270731) (lf 43431850270731)) (node (lf 7583703057) (lf 7379562399781945344016) (lf 7583703057) (lf 7583703057)) (node (lf 130306960662733) (lf 9298276005921082507318) (lf 130306960662733) (lf 130306960662733)) (lf 1117020816129425608)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 4228341803) (lf 7379472334386467536924) (lf 4228341803) (lf 4228341803)) (node (lf 5839167571) (lf 963880278936961096) (lf 5839167571) (lf 5839167571)) (lf 68727329415253)) (node (node (lf 122608365592727) (lf 900827138327379996) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638576148527) (lf 783720900679024684) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007709) (lf 1704016) (lf 1007709) (lf 1007709)) (lf 141303956299993)) (node (node (lf 1351817) (lf 702640708586242064) (lf 1351817) (lf 1351817)) (node (lf 9445602263833815416992) (lf 9371864819434403758126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141302345474265) (lf 17114587327))))) (node (node (node (node (node (lf 141838208024582) (lf 70927023841377) (lf 141838208024582) (lf 141838208024582)) (node (lf 1515657) (lf 963849490866044944) (lf 1515657) (lf 1515657)) (node (lf 6778626121) (lf 1008901981559586862) (lf 6778626121) (lf 6778626121)) (lf 141302345441489)) (node (node (lf 43433863667727) (lf 3293463) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 864770300809052176) (lf 11879686289) (lf 11879686289)) (node (lf 129757137707210) (lf 8265006138411358617658) (lf 129757137707210) (lf 129757137707210)) (lf 16846266603)) (node (node (lf 30238650343447) (lf 3359067) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393259) (lf 9297969746852769595420) (lf 138001394393259) (lf 138001394393259)) (node (lf 12544308438262711230546) (lf 1117002666804641864) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 112434676557187077582389332)) (node (node (lf 8191210140627843072142) (lf 1144003926154002462) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 7896026213243641315372) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 2097280) (lf 2056413) (lf 2056413)) (lf 136905641238745))) (node (node (node (lf 1122437) (lf 70926620958785) (lf 1122437) (lf 1122437)) (node (lf 102816082649227) (lf 7379409277394614468624) (lf 102816082649227) (lf 102816082649227)) (node (lf 12027736550504854511622) (lf 7527172400960118521908) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1594336947366314084)) (node (node (lf 113810124955787) (lf 3359023) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 7896134284241535614992) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 900825486107148352) (lf 13893165199) (lf 13893165199)) (lf 110016824881924623630434348)) (node (node (lf 963870386419851410) (lf 3195245) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723570810909) (lf 783713204097630238) (lf 68723570810909) (lf 68723570810909)) (node (lf 135804116164759) (lf 1135019264605814860) (lf 135804116164759) (lf 135804116164759)) (lf 1135041812513980596)) (node (node (lf 87046201075363972919820304) (lf 900827139937992756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691307167) (lf 9371810775139363586092) (lf 106115691307167) (lf 106115691307167)) (lf 15101305037) (lf 17114816699))) (node (node (node (lf 4899151881) (lf 1157564758855778496) (lf 4899151881) (lf 4899151881)) (node (lf 130304812884133) (lf 7600833256674315042832) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852103) (lf 9150449851752004452406) (lf 48933703852103) (lf 48933703852103)) (lf 1876069)) (node (node (lf 114908697059465) (lf 3277119) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 9298275985030361579536) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192781) (lf 8265105220901695832128) (lf 62128917192781) (lf 62128917192781)) (lf 17114652847)) (node (node (lf 4093911069) (lf 3162487) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021037) (lf 9298023791147809767454) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287348809) (lf 1144027563506401358) (lf 53332287348809) (lf 53332287348809)) (lf 140204444672243)) (node (node (lf 1008911880453062800) (lf 1008913531800387648) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9371810785588483047582) (lf 9371954890327439704108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114603743) (lf 141304224653501))) (node (node (node (lf 5167521803) (lf 3260685) (lf 5167521803) (lf 5167521803)) (node (lf 12819226795) (lf 9297969740255699828752) (lf 12819226795) (lf 12819226795)) (node (lf 5302231115) (lf 963870383332311094) (lf 5302231115) (lf 5302231115)) (lf 1892551)) (node (node (lf 1237139) (lf 3293511) (lf 1237139) (lf 1237139)) (node (lf 12416639157) (lf 963883575726948376) (lf 12416639157) (lf 12416639157)) (node (lf 114912858284177) (lf 8265060189303468556360) (lf 114912858284177) (lf 114912858284177)) (lf 111225898279994892218925104)) (node (node (lf 88521357615247) (lf 3178881) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808193998979228) (lf 1008893185466564638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709622509769) (lf 9372081019704308629600) (lf 123709622509769) (lf 123709622509769)) (lf 9372058511608756486326)) (node (node (lf 466993) (lf 1008919579315667022) (lf 466993) (lf 466993)) (node (lf 141300197744801) (lf 7527136368864564609070) (lf 141300197744801) (lf 141300197744801)) (lf 106389051217826615441096736) (lf 141304358985975)))) (node (node (node (node (lf 1335429) (lf 70927023808577) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 6862891436130552741904) (lf 1400875) (lf 1400875)) (node (lf 178127595208776) (lf 1116988373153480750) (lf 178127595208776) (lf 178127595208776)) (lf 9445746397716005191888)) (node (node (lf 81605370723245044590043146) (lf 3522841) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3691421715) (lf 7527172381168909221904) (lf 3691421715) (lf 3691421715)) (node (lf 52232104501263) (lf 8265042167208377647162) (lf 52232104501263) (lf 52232104501263)) (lf 1925323)) (node (node (lf 47832446984211) (lf 3473761) (lf 47832446984211) (lf 47832446984211)) (node (lf 1126004373065261226) (lf 864776897878818844) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 65426915254295) (lf 9372062992111659581512) (lf 65426915254295) (lf 65426915254295)) (lf 112434676543674628493180980)) (node (node (lf 53328528793629) (lf 864785697394393132) (lf 53328528793629) (lf 53328528793629)) (node (lf 96111964126363120197550110) (lf 837764096207568940) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2056415) (lf 9445854497302812360888))) (node (node (node (lf 4764852231) (lf 141304359002337) (lf 4764852231) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 8264852992934283558928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127008023060679) (lf 918833285667848244) (lf 127008023060679) (lf 127008023060679)) (lf 1876163)) (node (node (lf 6420178585566483398790) (lf 3277107) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443187381) (lf 9298086833846011674640) (lf 16443187381) (lf 16443187381)) (node (lf 53331750412365) (lf 7600977398250670227520) (lf 53331750412365) (lf 53331750412365)) (lf 130307497500845)) (node (node (lf 10330573015638421454856) (lf 3342701) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 95509714830349899919687708) (lf 7600878300367170224158) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 135804116066455) (lf 963883575726997582) (lf 135804116066455) (lf 135804116066455)) (lf 69827109511223)) (node (node (lf 106113677910161) (lf 1008906383028650038) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911309471) (lf 9150485875051465343020) (lf 105015911309471) (lf 105015911309471)) (lf 14832738461) (lf 70926889607285))) (node (node (node (lf 13490004101) (lf 3195139) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877965025444) (lf 774698308261478416) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035271) (lf 918834385179476022) (lf 128107132035271) (lf 128107132035271)) (lf 15906709733)) (node (node (lf 114909770817673) (lf 3506497) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968320663) (lf 963869282075574296) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750363153) (lf 1008911877164236864) (lf 53331750363153) (lf 53331750363153)) (lf 139653682086062)) (node (node (lf 12684861595) (lf 3277175) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 9298059819944828796958) (lf 139101174472885) (lf 139101174472885)) (node (lf 66526426882073) (lf 117655261069396) (lf 66526426882073) (lf 66526426882073)) (lf 140204444672183)) (node (node (lf 12148121765) (lf 1135012670153392192) (lf 12148121765) (lf 12148121765)) (node (lf 70922862583841) (lf 8264961095818015064110) (lf 70922862583841) (lf 70922862583841)) (lf 14967038111) (lf 139104127525053))) (node (node (node (lf 1206988891270283274) (lf 3211535) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 12819226767) (lf 7084387473004291375120) (lf 12819226767) (lf 12819226767)) (node (lf 8634004080183119200394) (lf 1008906379606097974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584161893)) (node (node (lf 14161207443) (lf 3178833) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1144037459110920216) (lf 16711622837) (lf 16711622837)) (node (lf 123709085556881) (lf 9371864833728054919240) (lf 123709085556881) (lf 123709085556881)) (lf 974963)) (node (node (lf 122606352326807) (lf 878307490117713936) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356244511) (lf 1116979577060458526) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159866687688) (lf 1163278) (lf 123159866687688) (lf 123159866687688)) (lf 70926621139033)) (node (node (lf 1368229) (lf 123158389456992) (lf 1368229) (lf 1368229)) (node (lf 141300197728417) (lf 9150449847353957941294) (lf 141300197728417) (lf 141300197728417)) (lf 106390194929469984315408416) (lf 17249067231)))) (node (node (node (node (lf 1335431) (lf 70926889590897) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 8264843985735028801552) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834058006599) (lf 9372062977818008420398) (lf 47834058006599) (lf 47834058006599)) (lf 9445746397715736690848)) (node (node (lf 113809185431691) (lf 3277089) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959873555) (lf 9371846788543219826704) (lf 3959873555) (lf 3959873555)) (node (lf 114912858267791) (lf 1008908578629353530) (lf 114912858267791) (lf 114912858267791)) (lf 68727060930667)) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998013082) (lf 9371954881531346681884) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311441748119) (lf 1117004865827668044) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576181)) (node (node (lf 35736342749201) (lf 864786796906020910) (lf 35736342749201) (lf 35736342749201)) (node (lf 96114251527134608588390430) (lf 7527136367765052981292) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2056395) (lf 9445854496202495295672))) (node (node (node (lf 13355786375) (lf 141304224751841) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 9371657637358869921808) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486466157489772093634) (lf 9150593965840568942644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1892547)) (node (node (lf 7600842271574581174406) (lf 3195197) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675520925860) (lf 9298122862643030704144) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 62127843434569) (lf 9298077853035035983936) (lf 62127843434569) (lf 62127843434569)) (lf 1067481769849749676)) (node (node (lf 10671595675) (lf 3457393) (lf 10671595675) (lf 10671595675)) (node (lf 106115557187765) (lf 9150404802561591132190) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076770979996205891734) (lf 9298122896727891165262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975162455)) (node (node (lf 123705863938193) (lf 900827140340645946) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015642808479) (lf 9298077842039919706156) (lf 105015642808479) (lf 105015642808479)) (lf 6510338127) (lf 70926889492541))) (node (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 97318524510351) (lf 6862972500923845558288) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668971721) (lf 9298077847537477845046) (lf 128107668971721) (lf 128107668971721)) (lf 16443547813)) (node (node (lf 936845489248256136) (lf 3227973) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1107986675685179542) (lf 1008906378532012056) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 101553310987325458780586000) (lf 1116998268758130752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1144042963649282222)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 9150503881753393463326) (lf 139100905971885) (lf 139100905971885)) (node (lf 66526426865737) (lf 1008923971792142422) (lf 66526426865737) (lf 66526426865737)) (lf 140204310421719)) (node (node (lf 15369412773) (lf 918844286085726280) (lf 15369412773) (lf 15369412773)) (node (lf 96718788228421268019740704) (lf 7527109347266800336942) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9371954918370892693662) (lf 9445872513899808129212))) (node (node (node (lf 1207006484530167824) (lf 3326223) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 7583703087) (lf 8264979093723850162192) (lf 7583703087) (lf 7583703087)) (node (lf 7315529805) (lf 1116992771199991862) (lf 7315529805) (lf 7315529805)) (lf 16712016101)) (node (node (lf 12080873618) (lf 3293521) (lf 12080873618) (lf 12080873618)) (node (lf 4228358203) (lf 9371657643955939688476) (lf 4228358203) (lf 4228358203)) (node (lf 1008921229322190992) (lf 9298086864632337252424) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846348531)) (node (node (lf 105014032031887) (lf 107212048302096) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 7084333445201925619756) (lf 35738356146207) (lf 35738356146207)) (node (lf 136354476007624) (lf 1540156) (lf 136354476007624) (lf 136354476007624)) (lf 141303956300021)) (node (node (lf 1908903) (lf 1144037463741677664) (lf 1908903) (lf 1908903)) (node (lf 9445602264933595545760) (lf 7896107279136445759534) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345490641) (lf 17114816703)))) (node (node (node (node (lf 1597579) (lf 70926889525313) (lf 1597579) (lf 1597579)) (node (lf 10994736881380184383498) (lf 6420178585559972954128) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12027736550504854519879) (lf 7379535397975390371892) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 942181)) (node (node (lf 96217938927759) (lf 3244331) (lf 96217938927759) (lf 96217938927759)) (node (lf 1378164162030911540) (lf 918813496337596432) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 113813078204559) (lf 1144016568390123578) (lf 113813078204559) (lf 113813078204559)) (lf 62129722466349)) (node (node (lf 118209782210711) (lf 3309923) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570860077) (lf 7527046288075924013086) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804250415303) (lf 9371909871923351961676) (lf 135804250415303) (lf 135804250415303)) (lf 1135043461982863588)) (node (node (lf 53328528777241) (lf 1008913530592428078) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117051) (lf 8265006130714777223212) (lf 140200686117051) (lf 140200686117051)) (lf 6510321749) (lf 16980599027))) (node (node (node (lf 13355901063) (lf 1157564759124410592) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577771) (lf 6862963493724590800912) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466157489704943750) (lf 9371783759039157452854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925283)) (node (node (lf 5435957263) (lf 3326269) (lf 5435957263) (lf 5435957263)) (node (lf 3691307031) (lf 9371954874934276915216) (lf 3691307031) (lf 3691307031)) (node (lf 62127843434513) (lf 927847083871420480) (lf 62127843434513) (lf 62127843434513)) (lf 17114685647)) (node (node (lf 12550660251) (lf 3228021) (lf 12550660251) (lf 12550660251)) (node (lf 103916399665325) (lf 7600923336363444011038) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287348821) (lf 9298167932724164952142) (lf 53332287348821) (lf 53332287348821)) (lf 113039213253971786519461942)) (node (node (lf 1008894837821505680) (lf 900825489529700416) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7084410014100092207262) (lf 9298086849239174463532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8523604055) (lf 139105067180221))) (node (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904807) (lf 9150368766067990708240) (lf 105015105904807) (lf 105015105904807)) (node (lf 1044949476249747592) (lf 963870381587464246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13208400238713586106406)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 1008911876090232856) (lf 3825655833) (lf 3825655833)) (node (lf 114912858317001) (lf 9372062987713613070400) (lf 114912858317001) (lf 114912858317001)) (lf 13577380161132188991536)) (node (node (lf 34636831121431) (lf 3219847) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401697964) (lf 8265069173412979130398) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66526963769369) (lf 1117015860944175200) (lf 66526963769369) (lf 66526963769369)) (lf 9372063017957968363702)) (node (node (lf 12282290311) (lf 1117002671837872200) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744829) (lf 837765195719196718) (lf 141300197744829) (lf 141300197744829)) (lf 53332287299617) (lf 70927023792191))) (node (node (node (lf 25840603766799) (lf 3162391) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 7527136352371890192400) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815690) (lf 9372062982216054931510) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1925227)) (node (node (lf 17044108140563) (lf 3490133) (lf 17044108140563) (lf 17044108140563)) (node (lf 105016045559979) (lf 9371720694350722990108) (lf 105016045559979) (lf 105016045559979)) (node (lf 16309215443) (lf 9150548940839411433544) (lf 16309215443) (lf 16309215443)) (lf 68727597867093)) (node (node (lf 7010483411371519295630) (lf 900827138461597726) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576148511) (lf 9297942734051098345516) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 1769560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956299961)) (node (node (lf 1908901) (lf 711647907975200784) (lf 1908901) (lf 1908901)) (node (lf 1630403) (lf 8265069182209072152622) (lf 1630403) (lf 1630403)) (lf 123709890961569) (lf 9445881521099733975230))))))
set_option maxRecDepth 524288 in
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb40034ecf8cf21ada280c1410a02167271dc6750d9d1af611c82691c75036606c820301a91ae635e862b0d7103de07b800d01f50f4e1e981e707a9029605480a500493b3600d800b01e91d96319863b0eb91d863b086350ec919ae3358d849d97192c23c82390d493b262458421005e126c6b741278baa17340934b058b0e160433287fe95ef0bc441a83f495e73b245798b0506ee2bda579c37906f62bca764cb1316060e3457a4231827204ec1184ec781ce03e2762c9d913ae1912760c56d1d8134960938d709a433b1469288271a413b1641288291a453b0e7618d6b102a357a761c827101e358a760c4e50c1d08be6ba81cd045d3afe008802301e93af6454895d11693aee01580311af60ffc335851f092e10fa728c02d1ca109961328d6e9d6b35e436686d30cc23ad275cc807100a340275bc15b02f205b46b78d7300ae02f40454eb58d9a19a412d820c9d6718746df4eb19cda0a7a757c57309d615c2756c7df1d570af439e4ea98806145c37a850287fb0a141fe439d873a35e2753c5f10a3a15ba752c027006a014a6f7cdef0d653a8e046885190de214444e821c9d43217c4594e9f8ac623544af890487bf0f7c6bc4e9d854a3a6e42688d2927f253449f487790be21da735c8af047239aa439ce7f0e19215e42b8872860b0c1c182859c9cf339e41504e199c3222a272bce5705413a6610f88a590be22923fdc7fb1af13a5e32987cb05661c820a8cd7702a235ca74ac5c71c993a4e3a3875918e13a466bc8d7705ee073418789a88e3f16b438f4e8f87de05460a881c08d0b1a146c04e8d87223a2e44e895f118539ee1ff8e7a9d1318d43664e87825a2b5a742c6f50e4d1e4607580f48f1b1e3410487909d07387415040b1816235ba740c7071cff236449889409cfb0ffc0fa81df08ca10f2242c5a70c1e16342424e7b8c8a005c21f484d909a22a273cc8b30e12217c4a2416982d235ca73bc6670d0a1b3a73ac94712ba234a739c94d115939c617d82189cdf21cc49888c69257215c4954e679cce087a736ce0d129139ae10f8e6990ae2282733c8ad129a227a732c649124a24ec6c88708894b12946b74e638d0214a611c821c894b00ec33583ff0a52129421f42ff85fe35d2730c1511ae5397e17d821e9cbb24c44574e5b86c20d7c0a2823300ed39666ba81cd0459395e15380fa9cab0acc3e187229ca7058c6bc4e5182ba044a43fc95d10fd393e1ff803b094e10fa726c5a70c1d392e3db8e49846e1aa2723c12d0bc21592722c5050c9a102a721c6ef0e8137de3758df69c8305140a88077047635da71dc233047235d40e6805f1c75385e35286a70c8e19243d687b71b0635dc3788e168f8f126c05b468b8d161f1c12186b4816f199436a40b5816a004c05b4e3f925a21a64848868908b1f1c1f788449137226c4ae89249c7b0aec08c426984d235d271dc691045938e612882530da238de3488d749c6b1ec43dc8d871aee05446d84e339b02360c6c387b10d1a1a443e88d75049608e45294e1b9c36024a718c5dd1c5f1b6c26a4e2d908a361a423c8471b0d38ae4ae88de91eb24c447a4e299bca135a713c0eb01d21672712cdd711091de63bc8d7e9c47257443647f18fe235e2297c52f1af5049e07381269c4321c470fc94d11c5387615380f29c3721c4441c94d1105222642f88888ecf1d9c6c243c7858e0f841e3449d893a35ea70cc95d1275385e15987269c0719947014e158dd61924709c8511232189a708c2a51c1f2204706c95f1155221e428889d1156087c31282a490b7216c4434e0b9b0a19943fd87670c761b5a704c8611c0f257444d4e059c0a228a6f0c2fb1bc13816046887590b621d2701c7fb0dad09061208d749b9b37346ba4e0185ee0a7a6fac61f05ee37d26ffc2c3023137f615482a29bf722746fcc95f10dd37de3b687409beb03846e44dcd802e004c6e6403f9af600fc6b84039807235c26f9c5dd0ede158a6f8c22f1ae937be31d871e9bdb257c44e43e787ce35ca3bec77d1b0937ae34286b49bd3056c0454039807235ba42ec85f10b937966f288de9bcf212c6f2c95d11dd33066f28cc11a7a209465e4cc1904620a46604de59a8634ec4138cbe9bc705b41cf81c49bc308d410f4ddf91be108a6eec015001203d26edc7451bb3253c6ebc93111c937561168d749ba70f1c6bc4dd18d0a1b4a6e7c71f1b0500f601e8d709b9b1a2c116460b8c1635ca678c2831b992a4654884d109a633c26e6c0490136035a548caa9099a2a426e5c8450ada21026e4c2bb0549371e44e8dc592be23826e1c0bf0119370630e82331b7f016410f4dbd879a1ed41964dbb846235d26dccd9508f236de46e807510d7217c4354db58cca126c3684db38ca61f0435a4db18c1a0fbc0e34daf847601d26d6c2f7071d36ae3d686a89b531bc432986449b4f090c6ca8d809b4b1a2c6c04da3892e199c13486910da136861ff85090a1e10e42268d7e8e870bd4152473f8e7e188c3a14d9f9b021f1c6bb4d9d8cba123401784229b371974017850b0849366601d83ff094e199c21d4d978cb619746bd84a707fe00ec21d4d9588f2192c2074d938c3618843544d918c3e18943544d8f8dd61db4287873e9b1b193428284750815362e0e6830500c608ba6c4c441089a35fc2828410812300e4065816b0161023e04780010121) (ReplayFast.packedGroup 6 0x6fe0df8d7289f713ec6be44f389e635f2424c8491b0d1fae6c387eb1b091f166c087c51b0d182e6c3860b1afd0fbe6c38d7307de35da3bbcd871b0a1ddc6c147c19b0e36043e08d828f0b361c6bf87851b051fb66bc8d870fda36123becd870efa35fa1f3cd8707ce35e21efcd8707be35da6cfcd9f1b0d181e6c38d7f0c0e35f21dfc3bf1af102e605c8d6e8a37361428d8d7e8fdf1fbc6c347f98ff23612295cd7b0a5635c228ecd7f0a3a35c20becd7902fa35c20b7cd7302de35c20bdcd7102f635ba296cd710a5a36123fec7fd1af11fce6bc87f31b0d17e66b985f91af917d66bf85f51ae514666bd85191afd126624c8d7c8bef361c2fb8d7c8be7361c2f98d7e8be335fc2f88d7c890712b434a84828a6f03f4395853d082a14da3edc8010df60c6434a87da8faf200434a83190fad1f6634a83190df61f62243c695090d12062568480836b06d46b941b7836e35ca04fc09f1add026604c8d6e8137026c6b741af835e35ca069c0790316034a06dc18b095a01e406d40dd895a062c06e40d9831612b403c80d881ab01e4256818b01a9035e03c84ad01ad13a62748d7c99e312b467840cf9afa033c6b944e789ce35f204bc0971add031e6be80c71add372e6c38dcb1afd0f0e1e18d7882b30c640c5815886270c641b4820f06250c5e1b4820f062d0c36107836906320c32188c36906320c42219c4331af512862508d6e895312a46b7442b885635ea056c0ad1add128e2518d7a895701e420a84ad095502ae0558d6e814302846b7409d813a35ba053c0a71add028e0518d6e886b10d46bd4429885235ea24acd7b092a35f2216c42d1af5129e6bd84a71add125e6bd8d7d092e35ba059c0b31add0f161e28d789ba337446c040b5816a35ba114c2291ae908ae1158d749b9b37346c047618ec2361221ec43d1af51d6e3ad8d848e931d246c2474f8e9e36123acc7591b090b266c282c91ae11d4e3a98d8485ab1cac07e836905a90eee1dd8d788237046c6b84121824235c2169c72b06d20b4a16bc72b01fa0b5a16dc0fd06d21cac16d439b873635e2163cd85058e35e2162cd79058a35c21d7c3af1af10ede1db8d78875b0eb46bc43b9877235e21d0c3a11af121064208d869b3335ec6cc8d6e82e335e46b981711add127e6bd849f1add09be6bc826f1add126e6b7849b1af900ce0198d6e807735bc01d8d7a887310e46bd42d986d21cac07e82d885a303f41b482d08493083c18c824887cb35cc1f28d7887db35dc1f68d7284bb09746b740c99ae603246b743db9aee0f6c6bc425b84b635e2068cd7301a235f2066cd7d019a35ba12bcd7504ae35ba421c8431b0d1c863908d828e4f1c9c6c147298e52360a391c7231b0537ae6f58d8086c70d8c6bb436186c235da1afc35f1aed1ad635a8d808d771aec6c046b18d623602111c2231ae909061208d80847f35d411f8d80847b35d411e8d76848f35dc1238d80848b36041228d769b4f35dc6d38d748e2f1c5c6c142b78df60c6415b4343868635da1abc3571aed0d661ac8d76869b0d346bb4341868235da159cd83056635da1aac3551aed0aae1558d7685630ac46bb434b869635da19fc33f1aed05a60b48d7887d335cc1f48d7687c335cc1f08d78835306a46b94e619cc235da301cd7d0c0635ca306cd871ae618346be46099ae635f43048d7e819735cc6b780cb1af902466b98d711ade02446be45718ae235fa6d8cd771b0e35f46d88d728247048c6b84125824a35c23c9c53d0df61cac3c944638a7a12b420a846288bf1054256845e8cb31bec34a865888c314f420a846088b714f4256841508b5119629e84ad08c910de21b8d7a8adf15bc6bf44f989f235f22bbc5771afd15ce2b98d7e8cc7198c6c246658cca3612335c66b1af5199e3338d7a8de3360c3788d848ff71fec6c245239ae236142918d7e8a5f35c42978d84859b35c46bc82cd1b091de66c187791b09147e6bd851f1afd1ace3598d808d731ae46c046b78d6e360227bc4f71af913d627a8d7c89c313846be44e389c635f226fc4df1af913be2778d7c88fb360423e8d7c88f735f423d8d808d5f1abc6c046ad8d5a3602276c4ed1af9122634a84ad091111fe34a84ad08fd13ae2758d7c849f1a5418c824e849b1a5410783190499010e07e8079082a010a22ec53d082a12b422e4d8b9aee362c6ba42439b0235dc1218d7485ff35dc17f8d788d271a4c6ba42659af209946ba42679af2099c6ba4da59b4a35d26d1cd7b1aea35bc6d18d7c844f089c6ba4225844a35d202fcd6f00be35d20e6c1cd1ae936d66b78d851b6a35f2348c4450a163bca116c00f00161a44116443f80220024333843e9def122c24a8d7b0cba144421340af815e35ba77ace190e1d08b612c822c8a3f147c6c24ef388223bac7644ef187761ffc2cd8184825704ac6b8483f907e361a777c4111ddb108c775ce2b11a5217e42f88e88aeb15d46bf411582ba0452729c25104ce394c0474e2f88e638ba1b3c3671aed392e3408e4a9dd30034004817502493b9e16582c504193b964ae884a8ebf1d7c6c2439f873e35e2771c4bb095e33a2770c2bd18fd1d763ae8d848ec71d8c6c24edf8cba108a76ec461092a119276dc68104353b666b8815b02493b5e21f8d7a9dab1bbc3134ed38c5618a436643b1876235e2094c1291ae10d961b28d769da3)) (q (ReplayFast.packedGroup 6 0x2bec2d586110fe22e9c74984c3172a159c2b68b9d1b0a2e8a749cb971ca711a42404d8582121cb46c1c2cd1a4935f623a8b970902169c2d781c09af700fc29081289aeb051407b4801850a2122348c6911af908b61168d74887f10fc6bd472b9dee35f20c5cef31af901e6400818b0e5601e47784d719ca635d2118c2311ae9049e0938d708ecb1d946c24d7f9b0635fc7548d709d2335f46bf8ea71ae137be7638d70960b35f47578d7e86d320041b48b049b03360c6f78d809af33b3c6c043fd9ae23adc6bc43199002062c18c83fc9d1f35e47748d709cf73a946b84e779af23b9c6b84d6f9afa35fc6b78ebb1b0902960528d6e9cb73b246be46bd8d7a35ba29ec53d1db92bde18c836915ed393e4008ec09aef396c6bb4e179c2e36126c3ce7b1af535ce6b98d871d1e35da05bc0b71b091f1e6bd8e771b011a566c28d7d0f8e35ba345cd871aee36043458d74895b35ec7278d6e894b36142528d7a890b14f434a84ad10021212742c8010a7a12b474a4e4d8a7a20042568e4c8e3f1c7c6c14e7d9d0a360a72ace931b0939066bb8d871caa360a71acd771b063a5c6c04e33895a14f473e8d7a860b35d41828d769c170da418c8e909c0739046b94de39ae638d46be43c79b0a35e41e38d72908b382c6bc48379b0e35dc6c088451ae51bee34a88010df638ca3ffcd791c06361230cc53d031620042568618835b06b46b941b1836235ca0b6cd731af205b46b841799ae235e40bc8d6e82d735cc6b8816b1add185640084ad03161852307c53d100212b430746139002062c29e86128c2f062c29e8801095a185a0c1c8010e560da43ff40fd831603f41b481828c2314f40c584ad0c21062607e836900f206220c0c18b01fa01e40c04187831603f41b48079030d18066be86011b0d18166c386051ae517fe6bf85ff1ae517f66bf85fd1b0d17ee6bf85fb1af906f60de8d72905f20bc6c343b5876a35e20b9cd7102e635ba0bacd7902ea35c20bbcd7902ee35ba0b2cd7302ca35c20b3cd7302ce35ba3f3cd850fce361a3f4c7e91b0d1fd63fa8d848fef1fdc6bc406580ca35d2031c0631ae901860308d6e80bb01746b747579af235cc6f18d70861735d41858d78861335e41848d74860335e41808d76860735e41818d76860f35dc1838d74815302a46b743bd877a35e21d9c3b31af1025604a8d6e8a4f36142938d70823f047c6b845159afe14546c2474d8eae361229dc74d1b09105620a872b01fa14ea2b4c5691afd159e2b38d7e8a4b35c42928d7a8a2f35fc28b8d70823b04746b845318a7a105439585308a6b1cac29e80fd0a6914ce07e853d082a14ca29cc53d082a03f4395853887830f046bc47978a7a1bec40087968f1f200439586fb0f1d1e56400872b0a7a1e52419c8331b0d1e3641b8d868ea31d446c247558eaa36123a5c74b1b091e2e29e86fb0e5620043c647478e8e36122b6c56d1afd15ae2b58d7e8de71bcc6c146f58dea360a38dc71b1b051c5638a8d828f13361c3c58d7e8f0735fc3c18d848eff36143bf8d86855f0abc6c142ad9aee0ab46c1477b9b0a1dec6c142b59b061e246bf4271856a360a107c36900f2083c138415382a635ca0a5c14b1ae5053e0a78d76829b35dc0a68d72868b0d146bb41559aee05546b9415782ae35da416c82d1b0d1f5640086fb06321f523decd770f7a360a3ddcd830f7636023e4cd810f92360a389c7131b050d261a48d768f8735dc6c387c31b051f366c187cd1aed1f3e6bb87cf1b010d6e1ad8d768f9735dc6c087cb1b051efe6bb87bf1b010d1e1a38d769b67360c6c38db31b0103be0778d7081db03b46b840e781ce35c21aec35d1aed1c963928d82830b062c03c8369030905fe0c580fd00f20da40bf426384c635d2130cd7504c235ba165cd79059635c2167cd85059e35c2136c26d1add09ae1358d788f0335fc3c08d848f0f35fc3c38d82806b00d46b8444f9af6113c6be44e589ca35f2278c4f11af911666bf84591af9114e6bd84531afd115e6bf84571af936a66c08d831b52361237cc6f91b091bde37b8d848e331c646c1471d8e3a360a328c6511b05195e32b8d828ca7360c3298d808c9f193c6c046558caa360212cc2591ae909a61348d6e8fe31fc46c34493892635f2217c42f1af510c62188d7a8cdb19b46bd45219af635c42908d7e88ab35fc22a8d7a88a335f42288d7a9b1335ec6c48d7c808301046bd4037806e35ea21dc43b1af511366bd8d7f089a35f21ffc3ff1af50c56107831906290c3e107831906d20c3a6cbcd971add097e6ba825f1af136866bd8da11af9092e34a820f04951f4640086950df61f423e9c80106321bec34a87d28d131a246c046878d0e36021d1c3a31af10d461a88d7686730ce46bb43fb9002062c1b483fa907b20f46c3434f869e35da19bc3371aed0eae1d58d7887eb20041b4831907e906ae0d58d72836706cc6b943a5874a35e21f1cd7907c6361a1eccd7707b235e241ac8351b0d0cf619e8d7687e7062c1b4831907e50fde400818b06d20c641fb43f990020da418c818b07f10d4e1a98d76837306e46b943dd9aee35cc1ee8d78837706ec6b943eb9b0e0fac6bb433b867635da1d3c3a71af120c64188d8687e3361c1f88d72907720ec6c348399072361a1d4c3a91af107060e08d72838b07146b941c3838635ca0e3c1c71ae5) (ReplayFast.packedGroup 6 0x2da21acb1d02130424062c0e7024902de24580bb08d202dc23884810906015c2d6868500e61ad443286470af501f65ca8b9f08e2137c2768b9914822e840d18045038e051410b85b700fa24e4487843480fb09f443d8937018a01f46dc80750dc22194337857b929a235c20744098f3a1f5216fc3bd01062dda090c1e703da1b92083cb9f0b6e2b340838ba10bda243c49c8937024213b45cb827588f207ae36e81eb0dc504865cf85b70bda243c49c893710f62b340838441174229040e3827d008a051437180c500fa36e2083cba1173e2e5433980470aba17b4486890f12b224e444689370dca079c09a40d58ab62e6a05bc07b173211a40508d7c81570bd41e240a98582046203dc0c300f6290204cc667087501ee06c807b173e065458e80a1023901ee06c8043174201ec2d380990b4a2e5425b8b990b8a028423480a30c2a2c745bb8d85071a2e9c419882f08fe3a4a04cc12d0c22039c2e185c9024901ee5d08b97076a12c426185a917322e542e286110b49010e05b8b9f00f602a45ca804b0086068c0ca8a41163a035404c404380f6010c01c8ea7008600fc03d8039091a2e6405480b7020e11a405584ab0ba60702083c07b016e2e7c5cb84c7174102ae05d8145091a00ac23884690b5e12ac23f8cf100ee174434288610d9e257432d8dde808702a45ca807b016e2e7c0218b83021a041c5ce8b1d0b9e10c46ee81a9148212f42648b99172e02ac080c4690955010e0548b95009601ec05b8b9f03be040458e81c502122e742188043013a04765cc811b89762e82080c1df01522e5403d80b7173e04045cc84bd148206a46ee4101809602ac021842c815301ec05b8b9f099a2e82042c79d030501ee090807b02362e0c16f811d173a102404280b7173e04c42da888f11a2245421a407b8242102404280b7173e01ec06580ab14822e6402280a90b6e21e443e896311a223b448a85e70af6124203dc40904ea2e5422c844d02420214015804303be07745c18b77021a04046ee81a91482020c03d84b908411b564af884f000d09d620480b7088215bc36a80470242102404280b7173e2e6c6ee859f026e06a452087350bce243448789591272223443d8937015209d43aa8b8305be04d213ac5cf031229042208b9f0f222e9c13a8b77076e3b1a13ac275174219cc40886e4815302a4062827516ed1e467678189093613e239ac5cf0b7216dc5d38b990a7602ac0c48ece8dab110420480b70aed12e625c80068b7725644ab44358bce0eb62cf8b9a8243102404280b7173e2c740e285bb0092032c0908109020e058c5ce8b8303be010c21a8b99010e2ddc1dc83ad174e2e2c3cd8b9b0b3e179c5d0890b10221b4e4b189610fc5048605b8085038205140e280d101960124204803d0242349402b856f0ae2110422b84ed05d636e410686550d0a1ada090c085016e2e7c58e85bb081204845c182df1736167c2f38633921a25644468130897337144274409816e2e7c10bc5551735021605b8b9f032a2c74042812d0a9604745ce4085816e2e7c0ca8b1d033e2bec09b81a3148202640248015001202142d784e301a605645d082830812085c20ec6d50c661b4a204c81d174a0d6407c4085816e2e7c0d18a41010a2e642738eae876b2e845cb8ba504531a6c35c4085816e2e7c0ca8b1d033e2bec09b81a31482122c04284f30132113410b8ba7108e1df42b58b9d0a221ce408d8b82842f1fbc0c287f0810b2e5c05b8b9f032a2c740cf8afb026e068c52080990056004c4c78b9b1d5e11345d084091022208c5d38ba30baa15ac0c08185173a046c3fd83bd076a10745c18b77171608a439a8085042e189c48f890910b2066e14b8006816f02dc0cd84f109de3aba0cdc19b016e03643c8419b816e12e45ce80390132042458e40b78f2229040cd8afb03222c7409b85c909722e7405e803b007202ac0548511021a03f45c183bb016d12e63c885c31d5215a42b38ddd17462e547578eb71d8229040c88b1d026e060407e80ab173212e43038ba110162e9c3fd8ecf87763b1e1608b829d8313bc06c809d174212dc5cc4eb79d52159c75787910072047458e8191148203642774eaf972a2e6c2028b969d53170c3c88ea5025a047458e8191031a290457d85ab0c2213c4757479180123b0475b803b00723b1c5ce85c31d9e14cc29c8791173606b47548b1c9d9f3b1c5ce8ec11d6e00ec30485671d93110c5ca4ec79d823adc01c8109163a06b46ee4ec1836e377275bca41017e29043048eb71732020458e81ad15f601ac5cb84eb172a3aee2ac8b9a9d6f182475284e51d5f11145ca4ea9820e156c5c1875517453a9e05f8a409d4b3a9401d803f159a04b46ee81b7035a290458e810901022e7421a8b989d4b2e7c7528b9d0a962b32752cb9f08622e5474ac55d1599256e2708b9e91ff1794486895911d6112c0238acc8b7f105c21b45a58ada2e8c56685671742169436d880b1d262e9c2d485c70c2916965d18ba10ce20b945ce8b9b09fa16fc3ba895b122623fc74a882f174a16942834e979212236a74acba3173a2e9c396866512ab1bc43ae45bf97462e843388b9d09fa1bfc3818ba5170220bc5d385bf0e5a1d8433287650ee60b9c367895503b6258c48089610a260b443f24e9397462e6c5d286ff0ca61ad431d8dce9b0b17145668b1d031a))) (q (q (ReplayFast.packedGroup 6 0x193432e85710a1204c4018842511c2257c48c81ea826304840c0882d17462e843388acd05ca09d4486895912ae1dd45cd8703170201ec417890f127224dc4468b9f0f3a04c4099819f03d22bec37385b10fb20d621dfc121030220b4566882f00f601f41d6c4410aed09d60978b99024206044178b9f0b6e01ec1d685e4830301ec13a86070302212213ac181174601ec56685610abe2e545cf84eb07690606090807b10660ed41df8121076a11c44198b9f0ed21f740978b9900f6110427c80bb0302105c20c8b9d0a763a543c286eb159a026439d819f129e24c40d0c86700ed06065d28b9b02422e840978b990ce620cc5cf85a30b6e01ec2a888fe824314e42038275172a2b3402381a1173e15740978b99174e170403d8b9b0b3e1794486890f12b224e444689370b42162c5d084f909e6048404c841d032a03dc0998b1d0b9e04dc0c0809e8b4306842038e2c8b172b3413a81a1173e04bc03d84f909e616b404c8195033e2c7457d813702b20d6229ccacd008609d4083cb95025e2e644c88106880f2e9c0d08407173d13fe73081c68897162c29c443592ba245c313427583422e7c5d38275080f20445d042758882068403d8275077f01f456643b18c461c1a13ac07b025e06841d88b9717422e7c5cc8ba70b8216842f5890f127224dc13a43b183422e7c1d88b1d032a2b321d8c12f00f6068427b8051083a0a0c069809e84fb039c01241a1825e2e645d385c100f6068430685f7076213ac2788b97076a2e84520837d08ce1e3413e8ba3083a19c4372893312c623b44b0849101022c7409b8185076e10d43f243b180f606843718606834306845d0437d9482101c5cb41a1974e01ec4058ba3034213ac1be86e30ad10df65ca812f17322e742df84170ccd06860978ba7100a2e944058ba3083a2e5c0d0871b1d5e2e0433d856d06fa1e5433286cd08f21a121bec67b040e0bac3bd846117061f7c1608ea5051a039c5c583b1024506860978ba7100a2e942d4880b17463abc2b6878b0cca1b343d081698fa21a12097c07b174204bc0b48ba710222e7c27084e51d5d05a60d0812f174201ec2e8879d02d2112c5cf88230b4a2e8c175874f03061e3c24d86cb077619ec5bb8b1d1d5e01fc2718a40834304bc5d0807b174a0ed440e895a82d32e0c2e8812f174201ec4c7879d08962e7c4118ba30b4a05a40c1849b0d961afc29d8b7706fa0e241298b8b163a375409f80130036062409441698bda04bc3ce844b02d2068475785ad0fa21ab20d0cafb173e01ec0d0416988962e7c4c7899102d215e20d0c4e7148206840e341698c7617b457d879d0ba204bc03d86cb0bde138c2d684ff14821f5418081a102d20efa2f7cb9708f21ada2f6c79d170604bc2d8844b173e16943ea834906b22e2c1468b808b4b04bc5d088231746263c4c887190e2615e636286bf0c89112e5cd807b09c213945cb84051729101e0358afa842f2484313412f959a04bc5d1821700f6181c2bb807b159a04bc5d182170c0e2e7c5d0867109be139c5cb8a4104fa068c2bc890f127224dc23c86e6842f01ec2af8561173e13945ca412f80f604bc10b8b9f09c21e341da4217842e2b32097cacd00f6181c3be8b9f080e2e5403e84e7089a15ac5cb8a41173a16840d180450b6a14442f485a5025d101e03d8607173e2b345d08047080e138c52081a3089615e62f785790bd9112e13e8673121e24e449b86e4880f2e84339877d0f0a1bac03d8607173e1da45cb83b50b421eb44168ba70b721794486890f12b224e4475893708961014203865d0e0e24ec4ae891703d7189c34c81ea8b4b223c468891488b714242b744358e5e2e0a219c031084d04760ed82d0823716b423f41098dea19ba05bc6351b9d01ee2198109173e01ec05b843480f704740848b9f159a01ec219811b0869047623a8b96821316940848acd0dba0472084cb9708b613040848b948b4b02dc5cc8acd00f612bc25e8b970236290222ec0e701e910d6566807b0869116e566807b173212bc5cf84b3086a2902219cacd08ea2e5c21986dd08d22e7c2d38480886729045cc84bf1741042605b8b97086604245d04435959a010c5ce81b1086904265ce84c709962e7c52085a503622b3458e8043021110ce05b8b9d159a15145cd40b7816e11245ca842901ab116c105845c816f02dc06a8b9f1482159c5ca84d11741035605b8a410992035205bc0b700f62b3206acb970dba2b3205bc7350dc22e544c78991174202dc26181b70c1615a45cb80d50db62e8c28f84331d261a143b586ad0c8a1c5c07b47358dc21b8e5ca8ebb15991b8621480d5816e3b2456680510ace035423141358036049205bcb9f1742131c5cb84d3148202dc566411b81322e6409a811b173d079e484892c826b2b3404c813500a2159c23280d58cf603545d1413597322e5425b8ba081332e645668043132213bc276807d0132041e5ce8417087102662778acd174213b45cc8043132202645cf85b7159a01f4339855d008e041c4118811103a2e8c5d38ba50a7617342d68b9b0b3e179c486890f12b224e44468937025e04d420a81e70b26121c37045bf972a2e644c885bf173913fe27086e309be2e545cf84690b3a13fc5cd85510add1b8e5d08b9f0f3e1e945d2881d1c591b7605b8a4109a62e82337c6f30b3902de2718ba1099a) (ReplayFast.packedGroup 6 0x1b8626b86dd8d3223522edc42b0852176c3fd87668d8b1a6449345ed8b4611d42f688d48d33257c47845db8de210a424a842d0882176a339c8f3129a235c2d145db8c9a129c2ed85a28bef0f740b881c08bdf081c23245ed92be23c426a45eb80a2035a2f3c04f08c917963e587268bb7015c469895d1096041c29c8ed08b7f001c2decee511a516de2d18057017e23546fc808a8b4b381c46945a388ea103a2d0c1cd0ca63694322453f8352119402881c68353054c0d480bf08ea394c54e449f81ce35ea203c13f06210ed613386ce85bf18b43b341a18576041a0c8c1a105be1df433d8769085210ac29f8407076a125421684410c9a1414232804f00a21fac3b3863b0c5a0df415486cf0b42127c1f785df14da2b5c0608191015a2cca2d0c48b0bb21e342d08473081612b446a895f11e202fc26b45a18d66162e2d38e52893f168424f84ff0bbe0304536449f8ba60ffc24f80a7004a389c07381570b16071a2d0c1c51a4a162e2ef8e8685bf10a40d082de8aa33bd4150453f8de21ddc3b1440990aa001a203c7e70dee1d9a1eac007054a397442a43d39ce60a821dfcd9f0d6506861df83d3092a10b421485390342110420386f0834310a421683bf07aa0f4c24a8409034114e606f80e1025110262f186f10dd215c43b4874708120a9c15484679cc203da204c64d0812119c15088b3119625143848807103a31ea233c0df020604a2204cadd10222b621dfc3d507a612540d0842b085a10a422087670ec61da43bc84670bc610240a981330a7214fc56d85ad077d14fe40e8ad88a7303dc153864d02061bb415088af116624c446588d9128a1c243d685b30a2711c420744098bc61de43268475081e234c4ae88a90a261ed4729840918ad144e3bc8e610dda03dc15382a101c204ca233c77915ae04cc0818407880e11d47298c52880f31843268407054e119c23885ad18e61bf41508e9b081d119e23a8c52880f318460e80f70e0a16c463943d5892a17741e981a115ae151463043d3885610a42e283d50ec21d9c33d856d1c9e1bc43cb85ab07a50f5624a83d50c7618b437b86f10e8e101c72984668a0f24c446c446788ce1f443ea86b706b613f61ab80f6892305c40de44678d6611cc36d87b11a4d101e2d485a7080e119c380881b0f621ed437f8c190d760d2c620446798ae11cc359440788ea31521eac5c5092a068421584290ec615b472683bf0a8a11d462743d385de03da1dfc47515a50ed624a81a1085610a432187670ec61fac1da89af0ada26ac2a28978876b072400780210bba178c3bc878301f203d415b8e6086fb1bb432682e18e1a09d64a0893111b210420f6c6530d65068624a81ed085226b421583ff0342177463285c51c9a314462f85050de21d9c35f84731b510686215842903421de43788762834306840f68429135a10ac1ff827505c21d8c2b68c6518ce1b6c40e84c70af231ac3568c5084eb1d8413a8c6c85cb0d3c1a980f685c31be437b863b0ba21d1c63484ad093a1b2c5e68c6704a6209441188171886319463585a90faa16741a88d8a83db10a40f682df8fd61d820f6c77703da1df213cc1cf056d07b6214850518bd0686215842909461fec3b0876718da19ec37882df05c21dfc0d08c650bb6177c3f283e712c2310c4b188cd07a60aa460d82b7039e2e1c13c83d705c62b520d0c6f10ff631b43b0883d0f1a310c6358c670f3209ec3f0896112c6233449981a10b4e18441ea83d70f7207b436f41a198ce31ac316863b03423142170c5dd0f2e3194178860f188616a44048c6a85bf060413ac56d18ca204463341eb92c625820d0c69b0d6506063be87ed0ec102662868031084101f601c81350121011e175867b0f2d01163b48576808704c40228b9f00862e8c4118ba08087010c0228b9f008e2e6c2b585551599010e0228b9f008e11045cd8131024204bc5cc807b173a14fc27e845701322e8c566804300fa2e5c2338133030206820f4c16b038906862cf85b701ce141c092812911f623f42ea83bb12c625640c188ed121a166c24881850bcd06063c782eb020d04ce3a7810781ce04a204ccb9b008a2e7c5ce853f0ed215c2022c047173604840978b9900f6171c27584f1076a29043ce80990ace18242b68b9d159a2e8c2de84fd008a06441728b1d020e144c4808963111604ca083c1310242060c39983bb17050266023807b09d60ed42d484f106fa290409085c7173604c40978b990c2606b45668b1d0ab615140408ba3173a024429d878b0e36002c6f74047959a04c40238ba501322e8c40b8ba081332e6c0218107172a15640988569173e20745d040478086041c5ca8b9b0ab21484291865d0a1201ec748813102421f74097879d030606045d18569173e011c375873b129e24c443384f909e602ec04c8471033e01da023cb9b172a156402181070262148c03d8e9102421e740c18181174615a45cf859f025e2e642db85210cba142402387dd0e363abc5c0847105c204cc07b888f0dde0514468873b122a253c2f38931034606820c0cb9517361564090812f173201ec3b485770c123abc2778a4103222c7416f8178826304840c0882f105a2e7c5d181310abe2b32098c121030220b45d18ba10ce220bc097807b159a0b9413a890d121e256449c8957126e1dd43b986eb077e2e5c2798441089a)) (q (ReplayFast.packedGroup 6 0xd92215c95f10c510a607680ef0cde1a342ce437d8dde0af417e888b06f90036006886d132a10a421584ad088202fc02b84770916365446a88d712be253447888651c6221ec0398e03046608ec15987c315952e1e1538b87056521ee2ef887a971716a43074b8785f60a7a436c995085210ac220800d10d92b5609f8184915305b4692486d88e612b42458d95017e015c46a88d712be2534478886509b201cc36d823b0f0a10b615987c31c8208ae3168728801b2b5400686eb132a192c2398429085612b4216848b0882365405f805711a6235446b895d12be2534454886d11e2219426c80730db608cc11c8e3704561c4c6b882da845738dc0e680bf0572039c092815b0b6e023c0018251054a0bd41154ad5801a26542398429085612b4216848b0882365405f805711ae25344328073047238dc05f8ad5020d2e0e0608b8182ba022a57dc5af01ed2b7e0fb820905a52b763e581ec95b7081c16942db8fe21b3a16ac2d503e60b6a337c02101da03bc337864495a704243224995932a1a14215849d094610a4256800d085a122c23a80bf15aa039c5698107024a2b6c2328e33040e0b4c1dd83b70f8d2b6e0fb820905a626b256cc7cb0d692b4e25683ff08822b4a56ac0570dde038401682c1045a213c425885512be2574498886f10c222bc0468073054a0944119821105ea2642569c685020e039c6bf8125135a0ae432986ef15a619140e5800f05a60b9c07c4ad38c861bcc56880f501ee002c15387150dca0a7c2b888ab0bb2257c47884d695a304dc2ce818502a52b3e0b68124959b05942ce4acb87de0d9a3c9c67b05d61e4a4cac64d0d0a10a421584ad085a11044ca85a311a62574425822d020e039c09289ad87760edc36749ab84ce1f1a4cdc67b0bde1e4a4cac64d001a1bac3428429085612b4216848b08820af438980e7024a056c23a85b7017e015c2d1800311a6235c4ae894d115221b443282a5011e01cc17a82fd04a208cc4c8c1cd0455263e0ed820f04020b4a006c00d092925e63e183ef109125b609d831092b30f2442446a3843a226c3514919929a235c6ca46999cc2070a0c8c6851b510036253800d032210ac214848b00ae02fc34c82cd005a038448c86f108821fec3ae87790bba25624b0c7fb0d0a36a40e4820d12b7096c367495988ea001c6f384d692af0bf410f471f839a38dc3224699817e00343788191085610a41ff848b088211d434c867b0eee1de471984650bba080c02884d711e6253446b8d950b421a146d48253041e25b234cc6f10eba11d405f848b121e1afc365871f1b2a1b6c34c471f88ea1bc432985a11b52094c4cd871f1ca524de1f9833a92431f046e749198de21ddc3f6875c922f171472648f7921223da48ac2fd06f9243e37887770fd61d72486c253061e2652006c00d092908b6070822c92171bb41548e009203090c35c87ad1b3e23fe3b8870691fb058405e808e822700b40b1811291f7016c129809291db0bd417f82a50d0239aa2a1c5430e1123ae1ee88d99cc206f2468c0591bc1223e0e4820c911b38dc367488b913e39cc152487d83e20804168487b8916135c06084a68dc7367c6f5460582d603122a8c245048e08322a4ce6101e50df634086e68353192437682f70f723bd414f40478b4e1842006c441085210b42158191001a011c0d481f703fe082433d855106fa0b443f6884707be0f9c15482b70bbe04b4568437d8a0a039c16681250fd61d7442386f70c0a05941f782a905ee0adc188837d18421524611460589161b8a2a8c48b0dc618142a880e7024a06c40b585051ca611d405f8a9a8aa31bb4282864d0572038416887ed07ce21043d6887b054e15420d4c00d03220ae421684290882119402784a30352222c30885ab10f603d406f887c9117222c070887d10f5222e0738125035a03d20d4c429085611041ff842d0322003402384651c66013c02884ad040e07f4282864d1116039c1668125111a06a429f82a9056e0df42a4855f159d14fe1f784fe83531194027820703fa06a429f80f3056e0fba446c5df0182029c4b8802491170384168888b0bbe04b40608a0891170f9c0e2877302e1065e0e285df025a2b2c56f8197141121f637682a7054222bc49888d91b1921ee2e2850501ee16ac3088e6108ea394c1548c2e90f3388c46948338f5a1ae2023c441032200343b8850506fa0aa415380470bba03dc6a88e610b8a185a416c6ed01ee03d415380df1cf11e7e15380f68f2302fc34cc8d50d321362006c00d089a0644216842908821e443cf84a68fcf073402f80248fc304fc0d0479f8dda0ae4326848b08ea168c02b80bf0e26234c46b80e712ba253409288a910ca056c03885b7028a000c741479982c600b407082fd00b6094c15280931bf222aa3c8c44103221934226842b08520b3407084ad0ee7168c2de822c8e6b17642b8400d8c9a114c22a844d032210ac21684290882168c469895d1096003416680e1094e08b602b8ed0801b168c46b894d10ca234c4ae886d08ea00a4006848b095a015c05f871300e60b241678233041a0494116815b04a6023a372c2fd1b4a1b92389c02d02c616da37ec17902551b9e02d825304411b9617a82fd05ee090c6f845db929a235a0d0c7a7062d06460c8842d085206842ed40a78ba6029c09e81848dc7177c23a80c31b1a) (q (ReplayFast.packedGroup 6 0x1c5c01786850ca607b435b87ad0466015c0cd88e292df19ec3ca48e3865a0a3c00343198fba204c76140f19baa238c07886411c6a375447180f10806100400880230c82194c342800d02ee3afc07c8dcf0b620abc3dd846d0956167426f84e7029602f435b83d1063225ba471c56d0ad637543428441001a122c0bb802f0cba108c4728931129e238c4a68871189e039c6bf8ddd09be126424981ed1cd61eec3e4871b0fbe167474780f89bbb0ad433d856b088200342458177005e197421188e3129a21c476a845f0096041c06282d307f93756220800d091605dc017865d1bbe108a38bc4411bb918e61e8833481e31104006848b02ee00bc32e842311c6253443888e112be22ac46f895d10c21bbc342865301e2137c24c849308ae11640f686b70f761f24713823300ae313c6bf859d1baa18e438b80f7028a052c77bc0bd00dd18e632986390e49375600b81cd001e3a6c22e8ad102e918e613882af0ca61a14377848b0c8a15e433486c9041a08fc1428b8705720af41fe8dd281e303c4220800d091605dc017865d0846237c4ae88611cae18e42348dd49caf03dc0a280bf00ae11d40384c4f805e19742118c4f11c1375632987171b0126e616082a081e338d4006817701e218e6255846d8b8a3752078c65308820034245846d137218e433a845f0096013c012872501ce03c472b49b988d216642cb86530d0a19142d082fb062a11d44dc4ef184761edc3554ea984063aa275bc01b024538ee3d187d69af31d5409148d78ff61b3a39ac7fb04de1b3a0bbcd790cca1bc424d84a909420034245844101aa1de40bb85230eba243c3fa88d70c961b6c39a85ec91af194c6e787c91c0505de6bc8665093600342458441006211d40bb8ef70c961af46ca88d311ae25744a688df1252108c21086210a121a9436d890e82ef126c23a800d006235e4332848b088205dc11d8d9511a6235c4ae894d11be24a421184210c421424764890e82ef003424d8ed51af203543bc86650de212a4250848b0882194c77886530d0a03543bc86650de21fec137875d1c76145422f8dcf0f761f24569859d02ee3ada77bc0d51deb1de43788e349de716b43eb4ef19dca1c92774c2071dcf082422f4ee5806203841538df91156257c47084210a121d8c76ec2e705a13b560fa81f708bd3b46332802100460642767c7df0e793b263db86db0d4d3b1e3dd87c90b393b060b980390cba03b409185090572376c20f4ebb8ed21e143ef873e9d6f012c02880ae9ccf1a0402c82fd1cce0a92757c2f511c2257c427800700aa0164749c1cd1c6e3a4a436c1cd00be09a44364ea9840a117a569c01d003e01745694ea7915e219e49888669d4b117472bc6ef0cba03841608031084623844af88ab1cad3a6e07380f902460ae45c34e9581ce031407c81230a120a9c15c841f1b8a0a7a6bcc00d0cba126c245844108ea39e401c8d791b2a1af446988d712ba253446f88650846107c000850900e60314061816a9af3126c0068441091639e407380390952128474a8e9b1af20144050845f15be048a74dc65305661f2c5d38729009e19ec22f4d799d2a1a14220848b001a39e401c849b08ea35e40e6805f04d236ec057817302d6101c0a380c30b0e394c0ac8a129af3194c342800d1af2394c3e485af08ba013c014845f040a092435a4d79846a0af423a81ff08be080c0fa81fd040e09241698b8483ff08140ff82491af13a56342849b001a11042458e7901ce00e4377865d095212840bc826f018a048c28482b9083e237c47088e512ba257c49888d3113a253c2d187450c3a1f7471d845f009e01445d38e8311a2017a73cc65d01c200c473c842305ea237c470895d12be234c4278d95000e1a1402a8059039a3a4e1348dba9d0f072c33481e29d0700e40bc826f015d236e32586811daa247c48488db081d39e6377865d01c20b04018885f054937fe0b18dfe8fdb1fb44594663801a122c16683fd0cc604ac33d8e788cc7003424582cd07fa1d8c09586631cf3012c2304e6b8dde15c43b4873d05720af472ec3fd1a49393e377851105821d122f2c6530bc9217642e8006924f257c493491b9236189a6e2cdc51155079e3258d9508f208ec46d81e70d5139060b583fb02f138ce01884b9013138c6103820908c138be101820508c1380e713850301da1672281c4030a0537e617b82bb053937c64748ea10539379e28485709bc3076c1694ddf91be25746eec8d31b2922ce166876081db00e40b980ed0249217e459885f084537562e585709b0b192c2398e2f1afb15ec4794d518cf2198c3224c6d85721d02635c039018931a60bc812298cb1e142b84c618f821e1441f4c5f8f8220fa62bc7c10e510036006849498ab1c341548900989f257c427822c8f2311cc3c88d9498872374620c86b00e530be15c81289847017c6d28257047e37524a3c95d128d30862ef812d0ac930763778dcf0e4e1da415387411cda0a82156c2b5055a1ca260dc2b308cd30660e682651b4a017c6ea4bcd90c20e4c460c95d11812e9e32987cb05661c9c15980f901f603a40ab8108974b0f741e24ba387be38b25d0c3e71c592e763b785dd1abd2e6e1f38846972f0f9c0e2491b929a246a5cace7311892b3e3e081ec932b036454e488b81ce2b3a43dc1cd1b7521b61218dd490c705342ce466f8466) (ReplayFast.packedGroup 6 0x3a9407c835506b21ae24acc68500ae00bc220865d0846238436a80e101be23a443b88b71c1a248c1fe895904ce3704004800b0052048c72c823f1ced370632e802f084623a443b805711c21b540708e0d12460ff406f842b0dda3a9407c81451b8237344c882f51d29370602b823304f201bc17680bd0389256615486ed088208d417d829f0572048c69280090ad63a940a2833306561eb43da8958923f003432e80f10c9a1104245849b1cf23b5477485a3123e3704469495f8dda0aa44af4df98b3a1be47014df19b4a017c6eec26510f526e607089b89bab213445a832a9b8338ac284841e822b04b408a48d784a2094c46b4dbb8dda0aa43dc870e9b6b143432e82c11bed258e3f5877d0eb9257e3da870892bb199437b87f50eb9253631388ae90bf0384018885f0545252e3408e12927b05840454939805e14446ff49318d6e1acc11987ad0665248e15e890a923f00e407380c502520b4c0bc4909847636e2465c06f00e208cc23886b69193232c46448bf919622fa003c909000d2266484889891cf242447346279262189a204c9310811214e4a68852923b25344a5491392be24f246ac95f11a922de4af88b69097257442549119226244232fc9390cbd229e4b188a68cbf248c32f4627923a189a42cc91f0c4d001e42c800690a7214c003484b9096001a6d0c2330486016430e821c9b1b00fc4834c558cd6241e21e800d113915fe4b189070afd1bee3768c5488531bec3424023804610a2099c53b0265360611c8e6695a7018456948e591ca21226b8cebb0ef135be6b8826880fb05ac03e40798baa01e266ec6531b0105de0188176989f19747274c2381c237e25dbc66503212e663428db48d2b1fac34a4add9b82090a3d4c5111b4114063d48500959f1f74769490f8d023b2a486c4b51dc5237e2248d8c915738dc56e48a18cca243a21ec3ff087922761ff8ed688730ffc21c4231839a08c2427c02d1add1f360978b9883b307240ec41e38396078a237c40108dd10ee1ff843a886f0ffc21b45bd839a308a2a9c667095914f61318259041911b6025812483ff1bbc716883f07be1da415e874082ef03841608511022d03ee11b846c81e300340bb802f0916110407880fb0cca1fac3bb890f0a12108446f895d11a607fc6ca8c5e88db016c3408e5e83ff00342b380d509c903ee078800d02ee00bc24584410cba108c46f895d11a603ec06a84df1b2a04020cdc2a701f104063428ace81f71104006848b02ee00bc32e842311be25744698d9501e21e1400681770d0a1f040f6846d0202137a078c00d02ee03c40cd81ff0aa6035427284df09ce16f433d853d009e0acc07d8e6108f2178405e8a9c8f7b1a3432245bd8aa603c40cd86f10b791c760e680631b7516f6159800d01aa124c24c87230e4a1ef43e686791c4e22822a9c0f1033607fc0bb84410aa613943bc8961045b36542de822c8aa703c40cd81ff02ee122c22086db0f2107fe0068ef501aa137c38b419b83fe1edc006819b1c6238bc078848b0882154c4278e3715ba0f341fa889d01ce19ec29e804f0e3a03e438d89d0913b038415d889c909f1edc34081e68aa707fc3db800d033603547188e2f01e21bc40bb848b0882213c71b8add079a0fd445580e70aa5239666c8cd3104633722a9c00d01aa139438e89cd138e154c4e1471d9c6e073400680d509be38bc33286f10e3e354432b853d009e03e423c823b049e1c745db48ab81c2243444ec0991b8a313a427c6650916016c34082fb046e087c427889d12be23844618e5b0a121d8c3ae82b9059a1f7412983cd072107fe006819b01aa137c07886851da207b40ff867b0e36228629e804f01f107fe006819b01aa13947188e2f01e207fc443c6850cca1bc42d08add079a0fd44e589cd1046271a0ffc685001a035426f865303fe1ada293c5270a0507fe342800d01aa137c71781ff049207f429e4855915622bc4af893111c222842118621043d213e070890d0132221c470419b81e21994378800d02ee11043bc88e50336213c2728854915b199415c890d0a461d8a42ac7790de2122c4b080e1121a22b471b8add10aa313e3db82f7054a18940f34add8cca2b72456c02f00b61a0417d8237043e227444f895f129a238445684230c460a9256ec7fb07692156457893110aa08b2486c66505720aec3fd875e909f1edc00684730db612ac2cb858508d21f5c693419b81e205dc768819b09be115c22c890d0022139437886650ef205dc006844101f20a9c4b080e1045a213c42a895f126223844578e5b1bf214243fd875c92c3148c2b8490d8d0a194c35b81ed0f763b4433286f10c8a003c48682af01f1243633286f10b420bec34286530c8a07240e5820d12c209fc486419b81e21bc4332877911ca00340bb802f08823b542558401033523962e585d10eb9066e32987790de21c941538dcf0f921a14332848b0c8a168417d88e501c23b940cd87fb0c461d7c21182b91be1239600780170a461174062857108da18540d6419b854e19940708ee505461fec455875d12be1424470842081e300340bb802f0916110432e842311be257446980f101aa137c0cd88e39b2a1c5e3428adc8337003407880d509ca11042458177005e197421188e51262253c377876f0a161cec718896f06321d0426f88e112be213c46f895d116a))))) (q (q (q (ReplayFast.packedGroup 6 0x111423c8f0d08213dd63ea85b108b93dce3be86070ae93dc624686651c6e1fac7b7c2690dad3db630484f89ed71df47b4c60b0aed3d9e6d280651ecb11ec2374f638b361f527b0c2691ebf017c72c4f5d817602227adc16301113d6610c825104a62e627abc56f0eaa15da6dbc4751b6e168a7aac60902e2032c0df4f538cb63d463fd8f4f8d0a1b32585c6650ff61a1413786d695fb0f2c57e8b0b050a0fca7a6c4791e913d2e32e8059046a087c10c862504a23c7c3a24f4980b21a0403a8e09043d3d1e4a988c907253d162128dd91bed3d0e32e864d0a0a111420888d31c56251c2128df7005600bc01882b91e8305ac0914f3f8fba1cea79ec60900893cee43588dc9e73193420988dd0a0e21ac4a0870d0e0e0c9419380749ddb00bc24684431dda3cde22185a29e6b1bac703894704321d141288f338fba3742798ce3704ce21ea793c6eb09e613e423880bb1e623c9c0394f318c9a1bac19183290aee1da43a08f2f8e12244c4a44f2d8c9a104c73f870e9e5737642134f2989e613e423880bb00e23c9e4308947008a1d02792c8bf12893c8e017848d088616da790c86911793c7e3ee841c9e3b051c06184750886168c46e886b00e201dc02a8059046608ec6d282691cb10216037823301093c6e1288dd0810b01c446584711da63b2c27986b90b8e021278cc47109e93c5e13486d09e2b094420e4f13884e38840454f118c9a168c20784711d953a2e3f8841c9cbf3a2c1c941878a16397a0bfc1870b2205fa787c681086939263408e49123624a2724c6811c9119f6327867c9e1b141c4a085db12521ee46c8870e8817102c77584249e170b0c0af81189e13183427c4f078cd6147c21b47d9888612343ec4f0584de1072781c6851e0319945c04eff913e087277ec03f0a4210e277dc4730892391277cc6850fe21b32772cdd7084d3b8e0ad80b49daf376421248e78aee15bc3b485090e12239c2134ecb8c0e13ca4a1c26f016910562c785950829239e47389428fb7181c2bb47d38fb6161c3e94ec38c0e13e2733c26f19c71fc46e847d988e6338c3dc8cf70b5a11fc2cb87d89cbf1424287803f08712e063f586cc8a67163c2ca85328d4708dc351495984b2396249ec25d0da11cd63328734923f197420f490182d63492348c7131bf9198e02b80bd1279139e02b80bd170107460e781d101f1137e0a2879e830303c4326800d0882122c376818101aa141427384df09ca1a44208818b11ba176c283850d10d624a44a080e7120211e46dd849b093200bc77786210cc638dc455891f0466362c4ac8dcb817a06140b08a2892b339846f188ff1b61247e02b86a900e61ec405e853e8cc7122c22080f10a0a003432680d5093600bc777862100ae10444698e231c0e062c28685090d2208e448a821d0cc618ec46b4901888203c432681810a0a1044283894111a6388c00680d50d22139426f84e70dda122c24d8685005e015c48f890111ae397a48fc6ed05521c3c38687ad0f6a1da43f5883e830303c4326800d0882122c48f866512b200bc02b8dcb08f2365446985db1c56381c711884b1252108c21080e10c42142471384e709ca060471b8ea51cce094436787eb0f62364c1198e590026041c3a789609d4b1ee40f341818472245435482cd0f620602713cd9511aa23c446e886b08f2015c2db80bf0f22056c03984d700e21b6c11d85d9031e35ca6e5c00d12b200bc48f80f10c9a110424586851b96039c2918dfd09ce137c272845908ae12642498e271d4a090c35c8d8b0d6e1efc3e7859d1d7718b42814ea59156148c07386850cca3a9475d86b70caa14f43678dcd13221e9c20380c49d7708fc1208e789d4b148c3c182c90ec2257469281290d96101c74ac01310f539e6332820d0a7a0b3c735c03d03c5389e291868500ae00bc376864d11ae389c733887110de387c49f88531bda108c3108221043a258414882330ed220cc3844e6780ae397e0468093017a056c73081be9c4f015c01786ed055208d417d8855053e086415c88a31a4a21d40ad80929bfb148c02b84750b4616dc05f88d311ba056c711886b018a34940468073059a094411982531b99372e342895900ae0034017891f01e21934220848b01c21dcc42e86d5000e137c24c849311d2237443788a31162396c211840f0a1218846e58dfd04861ae46c586b70f7e1f3c3168e271bff140c2ce4dfd80ae235c046806d0439235e33288d69b970aa44688c231155256648f80f10c9a0034220848b0942126c23a85a311a6237446a85db1c5621ac478892912b21af42418dcb0072148c06280a102d6030c26b8077033e280a6e5c6bd088200c4070842310ba364c02a80590f5a1ee43d88e3704d2396443d87eb0672372a4acc44101e2193424d85a311aa23c4469884d11ba11d448f8665001a122c34289590072148c06280ad02d6030c26b85e31b831fac36749598d0a1bb401880e110ba015402c82691cb221ec12182f51bf9247e078864d001a1104245865d123e00bc21188e111aa168c27384df09ca116422b8d9500ae00bc220865d0846238436a80e101be375c4a788e910ee244c6f689591b820024005800f0052397c35c8dff0485397e07086ed0f5a367c3b58709051e1cf43a087df0a120ff40624dff80ae08cc1228dff0dca393e12982189bff0ff473b81229b83) (ReplayFast.packedGroup 6 0x36f2636c161011101f604a8c6d124638344a488af1cd20af432e82fb00b208d47a582190a12142c288825300f931b604a82fb0c9a31b4282844500b208d47ac85a5082131b604a82fb05521bb402c82351eb2227c7038e73116a3e742918dbd1ee5263e469840e912319740188f9d0a221e664578dd708491a4615d87988d0705ac6b94095812a19746da80e70c9a1a443418505088a061c3b684111e86234c46a8e2b120a10942b1802f0bc2399a341cdb50d22193404a865d01ce1bb43418eed1e6e00e4733817911a61dac0628123128e1f862848c6c8d071a146da86910c9a025432e80e700b21bb43f0802f14de1dac720898f0d0600240058027005201e47b285090a2e147461780f7054e0aac75a87dd11221cec15c894f1292048c6eb885710ce189c489815b084a1c340448405042601ca448c2a70c9a197402c86ed0e82253c4a48dd710ce189c489842511221c3410a840500e530be0a781570b391a0e348898f1b6a025434287e101ce1a0c15c8c2f0a2e1474758814f02ea0c04091801302853ac607c80f502ae0d541ac859d08f61ae2617c98f14de1a1407380791a4a004c0ba817d1eca03d407c815706aa0d642ce8ebb0d69263e34287bf06061fdc74487aa8d071bb46da80950cba193434886850fc23904537876b0d0630bc01a80790a12263c3a04e41817602f47b64c2f8d0a193432e80e701f20ac41558eb50fba1cf44c7c94f131e051422e498f80b2219c313821500dd1a0e3488a6f1b6a025432e86850fc2039c341898e94df0f7c6cf86070fe238b24c7c6850cba039c376876b00f200d407c889185560a9c158829f1d6a38343ee89490e7901e644580c5020e01e41db841c8fc3039c01c826f02f21b4405a80b90246078433080cd018e002c162820d056203e2348c64d012a197402c82bd05fa1a442828445030e1db42088f1b11a51a4637680590d0a0bf404a82bd0cba36d43f08691001222440178253131e14244d88ecb1d86367c303847101763cd47948861028a01cc1198deb01ee15dc56782a70ed23ac439f49b18ed61f7c3a0895311923e041c8498f84a60bf415e8059018a041c0ad898f0da210740f087dd05a60e641758f52912300a4013800b0d0a0bf415e80590dda01f4048850911223b2c7618d9f0c0e11c405d80cd1e6a3ca4430814500e608cc6f580f70c52193c15586d104da0832448c00b00121dac3ef83cf091e1d040ad89530172232412883908fc30bf415e864d0cba1bb479b88d3128e213414f82a71efe1ece3b58ece8d230bf415e80e70d0601f412986910afd1ebe153829e8d230af4376876b0fbe1cf44a489531c1a232414f8391054e0f3c2a446838dda142407c82a7053e38344a487410e8a1dac3ee8d9f0c0e07fa03ec039057a1bb4062807d02b6123c2bfc6070add123e3b587df079e0d967a3873c829323a443b808c812b025407140e58a0a111420840e38cca3d4204ac64d1b6a039c02c86ed05fa19943428f03012a002400580270052039428284450ee2104446985071c56381c46089410e1a038c01786e71096188414784250a123b647c140e3888a104446a890511a6230478181490bba158c284812901c604920a4cf030d0a19940488b990d9a0f3c2f082510fba158c1c88509185d039617e80e70a46041c092815b01c600bc79187e081c7056c16482cf05721a143328e410d0a19945cc86cd04ba1d3c33e820c812b1bb402c864d1e061a1433282fd1b6a039c34887710a0a111420888d311ba141c70388c110d62504383870d0f5a1ecc3d782a706ca1b4412882210432188434182330d7211c404a802f10963bbc07280e3051e123c2bf8f83112202040b0814900e1025601c809486cb11d407981451cc2030c03840959e061a1433282fd17321b3412887f9043208cc35a86b90c5e18c423e802500ba02540d084f906ca0d7c30981b88d2326c401787e10886123434847e184a63c0c342866505fa016436686d11f2200f41078281050613e430480bd02c20f3c53787e114493e4633286cd0a46039c092810702b60ae43a78f831ea715d4463860910ae3e424d8c6850cca148c17e80e7007203b4092810702b60ae416489b11c833cdc46988c11f0526c6781816b079e1a1433282fd17321b3412e81a11c8226cc4d880a49b6b3d4c288865d058200c407080590dda1934204885d115e253c46e8f9d1b6a313c3a08f370fba1da43b583df0c0e211a7a9c03101c20164376864d0812001c4578f9d1ea6216433f86650ff61b327cec0e105760bf4152425784ae02e27cdc0570c9211e4354892d10d201d47ccc14501e93e5e32987c90e4d38260398e0904393e5671188609f2705747c8c0bd01113c6e70389470e821cfc31287dd1e3608827c7c4451b293e360c38df69f1701643408f898472087a7c3ce750e793e1611c868100b2192423c8f3700e61aa405d87b11d85014e01380c70066014a7c1c6cd0da21f7412883989e8b197416080311e893e061cc83c9079e056c730860903813dfe6cf80590c9a1bac32e84750886168c77688d311ba00e4460843510d619fc79a8509018a056c0b580c300e601c41198213028a0d9c1e4838e9e6b251c37587451e6a1f741198ed30d693df60af83cf072d3dee0af83cf0725371e30d8eb31b8e10927bcc7790e493dde324823b0a0a)) (q (ReplayFast.packedGroup 6 0x2c0cd870a91ff038471b805f04d23c9c43d800905ea02e4152815b1f65102e71e82e108160aa47bb440b9c7a141403e8e3705c21bb474e840b0cca3e3c283894111fe2e02788c6651e2d102e22285050c9219740c38f11005e11e42054f119efe3ea274ec4451c6e1bb407080310a1a3d1433288e705763c4402f82691cb221ec6d382f51d393efe3dc82a90c921bb40188fbf11ce0bdc611884d116a24ec38487691f823cd47074fc191ce38dc134823b0dae36f43f54fbf9c6e1bb44dc8e0d1292313c3ee86cc9f73015c43d82511c82022278bce371e2d3e461678e8698db015c05e8c6c9eeb039c2a44f33805e111c246842092b338dc11e89589e4f038471b805f04d2318c43d8e5905760bd419f8345054a22c442d811902b602e400a80f29e430384631879f110a015c2044f118a0a1bb415d879f1102216c489895111fe2e0436687dd1b1d38f6333843b007e00ac00a8013001210dc2848d9900fa38dc07a8e3d0552383c13386d09c7b318c730879f00ae221442b8e391f25383e6118e0f0f3d318e17f8f3091cf38dc13387fe8f3f038471e43c385fe0f7c1e1432985da0fd218fc4431b390b863cf82a9063e01f4799802f1b4a1bb402b864d05c20ca4781866501c60bdc7dc80e71bfa39043668e390fea3e44004801311ce08cc76c8f211b79239e6d2822f12da03d2194c6ed063e1e7c15482e10c9a01f47998057005e19747768e410e160ca43b58c6312be08cc4a088671db10ca632e86ed05520b843268da50c0e3b2c49182bd115e219c28380851db23c447938329082e239a765c2671d15318e1548da50dda1ed43b587091276213449182671cb22644368841d00161e9c3148f750d691c2e0708c6285c3141417080e51e06141c3da877112821c2a3cfcfbf01ce01f46d282431b160c7c7998fc10c9a1e7c29186651bfa3d9c36687f90fea15cc2b787470bf637fa6fec02f088612346fe479f9f8219347df807d1b4a090c6c5831f1e6619747768f670f3e1a2c76586071da611f43f787e90b3a145c2b7479f9f8201f418f8f330c9a19747768e411b4a090c7dd82bd1f7e015c0e686ed0ed61f7c39e894f1292219c7068085028a3f143cf829e9f8b1b947e1c00b08b93f0603e831f1e66015c6d282431f7600bc376864d0a0a039446985071182212c4a08f7f1e0619943b886cd1c721c3438387dd054e0a3c14887ad07220f241e78e6106cd3dfe32e82bd1efd3efe03e8da504863eec7dcc07d063e3ccc0b180e1005e015c7dc864d10a63c8c36a88711102390449c80891f7b199471c4fbb85fe099c4c84fb980fa0c7c799805701c200bc7dbc85d11ba0392799cda500be09a472c887b0466090c17a8f331f523ed601c80b91edb101c3d3841c9e670aa437680e10546213470688b512923db47998c4e9edb3c0c6de87fe863f01f43768d990cce10ec21b8509007e3db412182a901c200ac02b831f18c63c1a18fc07d0dda3664333843b086e142401f8f6d063e090a7b6c0e10056004c6d28dcd045e099c17a8f6c9c23058c7084fb39c1e046271ec1631c79372606f8dc901cd3ec60498faf9cde0e527d6c7691e713d560a281471ea93eae28a851b0b393ea601c805f04ca3e9e0bc80b89f4b00c428684249f4703840168c6393720c8600388b0863f1414326805705521bb4070802d18c6214c204885d10ca22bc4a088dd05461c3c2098321063e11c403780bb09e93e8608383b701893e7e32684450a0a3bba072c64d01c93e6e22380989f1b08343c48f8187d621227bfc64d088a3e342828e7508213db60b182bb1c23384408c4ecf85fe2642537c28d0e1901f602c8a6f00fa199c6cc843b017e002400a802b007e038423a885310ca3e640384c638c9a11243b94a6f98c629bc02c807d0cce10ec015803f01c2192423c850510ba23742094c638dda01f477e80e114de3c1c1608d810cce366421d802d0012005411c868100b23e6c42987b10fe23db2537c05900fa1bb47678c631dfa29bc07082c105f63dfc1524c638dda3e04282876d0cce1a1477c843b0d9a1b443c5803f07720b046314f819f023e1601f8667087529be3768efd01c20b047c08efd0cce1a146cc8a6f086e00b4366876b0a121b543ee89490e7d3e060708f9d1eff22bc204802d1b313b3e02c807d0dda19ac21b843b0a5e00ac0708409115e3e74071409584de02e203ec07d0dda1924767865d1e1e2494469886101293db6340889f1e2a087247fc64911fd3d4e3cf82a29e3b09447a84ecf80fa1a0402c82391d9e08741288f1d1ea31fec20e4f4781ce0aac07948ff8f6223fa7a1c1191e6b14242b94f1d85fa01f434080590472087c767c89f1146381c2ed8869124a02567c78f8480fb3cd432e8ecf00fa025411a80590c9a11d479b8eed11ba3c74435817100e609bc05d80b49e6b01f40714ecf80fa025407186ed05520b84326823500b23cd476742e18c9a1db4282844505c13b3e7678e411db13cd611a805905f621844328e07127e08641288e8b1e371dac4af4ed980e601bc23881470c1213ca767c65d0dda09bc733841d0ed61f744af893b128e1cf4627873b057205e46dac5091a4901f604a807d1b6a248c45785071d77193479b4eb1879a199417d86d10d9a09743fa83f9061e320a6dac07d012a08d417d82a90c9a3cdc46e8f03117e) (q (ReplayFast.packedGroup 6 0x227c03a80730d52087c10e814501761eb417a82fd04a20d8405a83ab0839055e03e81170566194c3e587290e4e1da43bc87850c6a190c3748d9705c2053c002805500b2090c60c86e5057a1f7c1528e6d0e79053e03e81170566194c3e587270dd218ec31a87290ef21da40cd80e701ee306c07c8145029e055c00581ff08ea030c038886110ca381c2ed8f370d6a1b441288da083ff18ec7488f650211066e07080310582144442e89530e81045e08b819b08f23e3c46e886b03fe36ac60fc057028a398405e807083ff07fc7888117033607fc0c387438cba1bbc2228f8f11a638dc715884d084a3e94001802f1f52017c13482bd0e8621ea08bc07d0566045c21c866b07d6038421d843700120054284802d00ae1b5444081150a91045e0cd8d9900ae045c6ca88dd1f0a102e070802d10b9045e0cd8d9900ae11e40c3864b1f0a0384160802d10ba1b5446e88810826156408b419b80fa194c3e582b3081601f40cd84450ca61f2c0ff824305661bbc0c3865d185600bc02b842511c2375c36a894f0e521da43a082bd051e0a5c17f8c1e985736947b04add8e8a299e4a789491bae383477f419b83fe36940e6807d07fe066c337c66b1b51066e03e87cb0566061c56e80570cde00fc0cd843a8cdf1bbc07082c114cd066e31a819a83ff19bc0ff8c2b08721114616c68100b208e46ca88d31c0e087c10e82fd1e3930ae0ff864b0cde1bbc7c2865d1e1e234c7c741ff80fa0acc32987cb03fe102a614c5a5043110e601f852f087107fe0c386ef18d2016c03e87cb0ca60acc79484450cba00bc21288e11bae1b544a78e9d057a0a3c6158c291cfa14c43fe85c3185a3ae40ff4f298cde3e12634c07d0f96194c1598c6908151bf601c82cd0df931a6337803901ce01f415986ef030e365c6cc844518d23a744a789491bae38342128003054a0bf40bc826f01723c6e00580f89dff0a9400184249d3b1a143a087450ed21f747448e3498d300e407382b9057a31a256ec07d0f96194c15982e10c6a1c9a448c36106ce0bd456e466f912219bc74e80e1005a1f6602d86810fb209441298f509d3b22440708d99006216fa6d5c07d12970acc07b45bf80b216fc7c7466f80fa224415986ef030e0b04337894a8d432044350466f805a016c325868101c208e423c8853081224a46d5866e9297192c6cc8d97088a252c4708fa49c7b143401680e1081222143cf80e29c4f19941ff843b002e2eda448c07d0ca60acc3e5840b00fa1f2c07082b30dde061c160889100b6299e01684090cdf00b40708885115e19bc08a82a51cc20bd41b048918582061c3778d991b2e11147d288911bae399c4a7876f0e811f6611c88531dfd19be01680e10f3e04541ee463785ea19ba205c6f10e4d0fae33582e1807610ea0cdc7cb0ca605de159872680fb1bb403e82e11c6e38f4205819b055205dc1f586650a46239c5c082f7079a1ee4324823b065a22e449f85730ed21c221f5ce3d03360b8403e840b02ee0fac3ec87b90552192402b823b08f2299c4918ecb0c6e1dac005895f08ba25040a2886700e9299e23c8057115e21344338e6500e602f479e463785c2066c3dc82a91c7a01f4205817707d61f640738e3704ce3b2c72c87d303a2093c100828704f2390453343eb8f720aa471b805f04d23ea401c823b10f60bdc05c816b080e0f2c3d3832d0dae22d4332884d124505de324817707d619947df43eb80620aa437685111372383c4268ecb12763c6a0bbc03101c21ee41548e370c921bb402f8269047621ec17a82a31162213442d88b512760cb438487691f7e199428882c102ee1dac08c81931ed1066e170807d07d6389c71e840b0336148c78888e701ce18dc009800b00c6049407a8e611d22061231bc2e100fa38f4205819b07d6148c07389590c6e03d400480270052041c1648e790f0215ca713c07d05c238f41f58f110c9215fa31bc2e100fa38dc1f586491c7a102c788857f08f2015c01788e7028a398405e816100e2218471180891f7209441a28e588aff00bc221848d1c4d0fae1f5850900fa102c1708e3d033619747a286490dda3bb431b82bd0afe00bc32e86490f621dac3ef873d129e252442b85071226365474e87088c6f318c765801300f10fae71e807d08160b840cd865d1e8a00bc0738e370c921bb402b8eed1eee0af431b8ec30c0e02ec79481451e5e3f0c1f54f2f80ae1b3471c87dd0e8a253c42b8c6d011226c60ad8d728c6f0af432e86490dda1ec43b589b10e820a9c79743eb80fa2564170840b1c7a066c073865d1e8a19247768f770cd2198431b80270052083415589b11d86181c3c483eb01a615d4179811f1ae526c615e86490cba3bb423c8057005e1bb43d8876b0e82253c4a48dd710ce102448984270e120a4407b89b1028a020c03846378cc219a431b807d12b21bb4170840b1c7a066c073865d1e8a19247768f77057a073401280351efe3b0c0698e611eea3d1c158820c9eff11e402b876b01ea1d040a28e61129e02f443380709eef38dc6318fbb001603d41aa80f89e8b38dc02f82691cb221ec793c33f1e430d1407b48ff8f1208320cdc6ed0062066c4738f1111fe0aec01880e100ae214c003885d10e222c446e82a11b2a3a7615384170cc6119a47fc0e11e421e7c02a84091109066e0188511058223fc79080550036) (ReplayFast.packedGroup 6 0x219c14f808506463b62277c057046a094c746821888731bbc18f88e1085638343d78e5687d70c7418d8efd0cba066c03e80e71afe1bbc08b8e3d1d221f6c21c8e3704ce08c474d847904760fac27785770ade1da42848a1b129e3c7c39d4a1b80ae219c720807289df1edc2fd86091c76051c05e8159162a13bc50d43eb80fa039c18e8d7f1d2238dc13382311d36045c798899100ca0744127828707d53a6e1338e371ece10746d5c7f7112908c60318175061208c40a148959d8e36ac2ce443980fa0c7418d8e3d0fb63bf432e86ef022e10e408b823505f601f418e831b1c7a1f6c77e865d0dde066c02b86530d0a390476c88610856219c7038947109a225445d821904a21b4420e86350fba3a6c15c8e9d0ed21cec284856f115234942ec814707a2056c0d34e9d8fb615dc6e786090f5a051c1e883309d371cf4744cb871c931da43924e3d863a0c6c77e865d0336015c08b8475017e3bb418f861d0c962384342842b1bda01c403988d1028a08cc1338ddb9d9a3962407c02f00ae203c3048147017a2bf428485730ed21cf44a7886711952bf66ed8426901f15dc2b787690a123cac39e431b8636066e18e81170336017c6cc8f111c6e09a46cb887b05ea203c57e8fb5057a1bbc6cc80e10062144415288b11c1a216c4a48f0b189e032c3ef8f0895fb045c0cd8f11063a36646cb880f057a017c71b82691cb208cc43d82f508861e6401c80b9016605ac0b98407050e03740a38587040e056457e47998dde038401885110f320a92407c05f1c6e09a472c823310f60bd43778fa901c20b040188511054a22bc4268e0d1bae22d44a48425189e1d042218ecb1eaa203c401833089bf137c1984e2782e202d21f5c4f909ea17ec243419b80fa0c7408b805905f636640cd877918d2038401889b510ba2c2c1f588dd1bbb192c79b49b580b2038401885bf10a6189444f88d087d708d45858f551e99066e6cc8117046a0bec02c807d063a1bbc6cb819b088611d41f586530d0a26d40738ddd1c4e1e143e08dcf1bd618d40e8893d0491389e15e8d9705f60f343ef8add0a1215cc30280ed056a0fdc1868c8295bb1bbc56e4ddd807201641378179017202d400580bb1d363a9c03949b58dde0384160803107a910e632584790f6e39220cdcd970dde366408b82fb00b201f418e8439057a066c3edc7850fb5066e6cb87df079a066c11a8059129e254c73488671192086476c839304a202ec77145bf81c200c41908f9c88731bbc137841d0fba10e4073803902f2048c06280b90572142400587451cda3a6a21cc0e10062313c42e8952863b045c18e8445087216fc02b802f136a19944738e3705ee377423c823b1b2a234c46e85db1c562304425886b117e24a40398b810f6e0f346c9832d08460a3c0408083071d377608b89b50872239c17b8e370cca16fc02b807d0de20c742228ed11e06168471e83cd003226dc4e086d10d9a09643fa83f5080e0b2409149b58b7e10e418e8445022e26d407d8dd18b4a36524dac665022e0bec03e868501c61b343fa830f136a26dc5db45bf88720c7422281171e2216fc6ca86811b8f234c70388d08c0b00e430245bf863a111421c81171e2216fc342803901ce19946e3816b024604943ad86cc9b8f1a145858f031d62045a2dfc0310a1a0384222805905f608d42df885d10a6371c58588dd113e168c7ac47438b8e184a21cc07d063a111408b86ef030e197421c8057005e10944708dd71bda383446a86d5129e3e3c06f86530e862ebc17b82bd053e1d0415387690ede315a5d7c26719c610743b78f3e8e871a1403e8653022e0bec11a8eb3081e168c23884f50d6e07447134439863a061c2228117087200e45d7805f1f5238dc3a1826910f602e420387a71ba12ebe03e8117063a111421c865d030e1bbc17d83eb1bba2ebc15e8a67170e22bc7348f4a975f01f418e8117088a10e432e83eb1bba0abc13886850ca608d401c817904de399c05c80b50ede007400f8e27175e1c543ca86610c89389e14382489bbb1a1403e8653022e0bec32e81870dde11146ee82bd14ce1d043a287690ede1f743e08e890e413776342807d0072039c0bc826f1cce1b4432986350cc21c9446dc79505d6048a21cc65d0dde038416080311f4a238470686d5054a015402c82f505ee3cc21f5c47911b50c7618e843907d600b433584370a1201f402b80e1081222143cf8e270fb2239a6d5c47d03d936863778fa2863b36647c2831b80ae1bbc08b80e1058200b442984090e16219445782a5063a0c6c0378075017602fc78c415782da048a0a7c057028e3bda08bc07d022e0acc0ab814f1e0e1bc43bc802f1c6a11e46158c698a4615ca615c05701c230aa0a7c15700fa045c15986ef029e192c23c8c6901ce3bf407c802f0cba03dc60d857f0016009c60f886110ca251c7118f0f0bb636546318959057a198c06984171d861f7c3a24c6980ae03840168c2b90962184496cc1f01ed053e0ab8057125a19740a7492d80fa0acc3e586530e4e18d421d8009002a03e2170c05f05fe37720abc15700be01f41598e3704d221ec7908e5883371cf43a287691e69055e03e815708f2192c08b82b300b208e4340819b0de21de439187ad0d5224b443481ff9aea01d20cdc1570d0208e402c807d08f2192c15986ef1b2e3c3c48d8861124a)))) (q (q (ReplayFast.packedGroup 6 0x19ec0d185ef0f2d10c6218804b08c52a9e2828e9f1c8929d62ec81a30ed211042828e9f11bd299628388de9223068c06a8f7e83d7068c33d846501aa07aa467c0610901203e2d3847e86a70aec48542e580a211920f5c0371e95068e2b5856d034607ac00685531a66355c25f8ab31e96199c6788c050da238e4795868483d715ac2b681a30cf607ac1a982e48fc708d403742e5956612fc6ab42d7879a39820f5c1a30ada15ac0c08d32834715ac220818103460b5c17287e300a207ac25e8fe083d732ec69a876910521e143be865d0dd6107c6eb894f0e8207ac39d47e38cf6117c16b42e5834606042b5880f0976233a16bc1a3030215ac22082e505ae1f8a467ccc9034a2baa3f1c553119e1f8c48882c118cd244601f8106919f1e147a586a3007d0b5e172856b05ad203e57381a519750b5e1758f4b00820b5c01f47e3897620a465d42e58ad6382c3bc8f7f08821a8a0d1c1810ad61104172845503463dfc3bc8e0b0d47193407087728347068c2a982f11e96199c0098041007e178c35187e305860b6462c84bb18cd1f8e1ee83a9073e1b44798868508e6203a351c5e30d9a107433f86851c6e094414086db0c96083c02d8d5d07ba201c35141a3906a154c7a58667083a010436682811c6e083c1f380db03450cde0e7820c85cb0bc40c0856b0cf6110417283370f0a20d441c841d1da6094414087e304d209b446784bd09762ad45758d4f1ab6014404f8705041a2d9461a81cf032a37ac3dc83ee919f1974697841f1a6e23843828e15186237ac1a581cf04911f8e017848d0afb367447488771b850cde33d82f105ca1e3c0c0856b08820cdc2468d9d1bae253c2be82bd1ae115f62f1857d05720b04454457d98b20e941d0841c866f19ec17285e3030215ac3b48441066e1f6c1a9c05108bd0cde32e87df066e05ac69282b91dc62b7219bc65d00620b0c2128dd90e7d0b9617881810ad619ec3bc877d0bc63aa42be848d097a0b941fa835308be014407b83371dc629d2172c7fb05ca2c2a2bec77d0bc615ac220857d084200c401786048afb1de447088d505bb110413dc64d0b4507ae2dc837505ba09ec0f583d686a70d340da835314ca2ac43828ab683d7233446781eb12221f8c2be85e883472a9c25e81a315cd2a9e5538fe189762ad2172c6db0f62356c6ae87d3102a0b94664493d8d0a122c246893c92b71a1433287fb12b53f7e235847e9fbb017c13480b29fb7234460d4fd98a12142c7a5452f8a5e31527ebc2cd02453f56799848d005e05227e9c5cb09553f4632e8afc9c0b016c70282189f9f213449d870c9f9b191438f88510d091d8e33287629eff00347bf4fcb8a563d2a7e4c5090a1e143462a4fc7805a1e7a7e0cb6716aa13045a64fbf84a63ee2428c68104a6016c42888fa9f73016c10e4fb58cca19ec3b286cc9f67375c4a78c4e812b006c00a8094973b1b6c5ce435f9b3e0f7c1af4e438582390a7d3c2c507c6374a7d2c7f107be367c4204e158d0238527a5c667120d38d632e8d9d083e122c7a544358cba10d2705c66b0959361e070885c9a43348465949a9848639623ddc1811efe1bc41ff866b0b42194c17e82bb1b0e1eec5db81cb1f4a26a26c3c6851b0d1eee37883ff0cd6168432987bb1b521a1c18787cb02ed1eee0c08f7f05761bc4335863f0f7614ec36647bb8396194c6e787251c6a1eec76e8e0a9f4b1d547d1cedd0e493dfe335852f007e22726e1c0571b853dde22184450c12071248dc6ed12353dce4388e1f084d3dbe0038858887310e43224f699b4a0bfc7b0c243045d3d560468f5190a621c27a6c24313213bc636d8ef09e9700e41378fa69db7094476d826893731bbc4dc4e278176030c7134017802e00645db4f478886108a7a2c4710d653c36324847904763c342094f3f8fba1d1279ec233046a3d8279dc00500dd3bbe2218eee9e6b08cc11a8c189e5f0bd417c8e929d330be402c8e989e571b6c7454f29888a3e92790c0bb01653c7e79d84129e3b251c39f49018dd61f7c3d9894305720b0c28489009e331a240308f649e23056c0af8039016102e62918f72803f05ac05c401d803a007c5db4f0984d23bfe71b8e58929b1bbc17e8681129a3bda77ec7df0ede1cfa74cc681043d085e34080591d32085a77bc6ef057a0a92771c2f505fa3a4e02f8e92972b2e5415247e1824a1f840914ed980be09a405c4ec392921d12758c5ab0c213a7637c85029c1308e47044e9b8dde10d2746c86100e539060a280749c1301647044e3f9c7e01ca71ec05f18c53846004800b01712c5602c884b10c201ba50dc2cd0a4622a24dfc5090249250e3b586eb0e750fae22284430ef20faa407c64b0f5e392a3edc17112851ebe325857b12511a4e2d487d687ef0fdc10083f889df26fc4e08bb688731a4c2ce43eb8c1215da191c0e1005a384218ece371edd066e1608798810b01f418e819b00ae02147838779005e31a40708409110a0c6c79a879e8637239c3ec80e2810b066c03e831d022e1bbc18d8efd07d60bdc15e84390fb60f34042847904761edc50d88af1176137c14f408580fa045c18e819b0dde0c6c77e83eb05ee0af421c87db079a1f7c2778e370cba194c40780850726021c1c84085863a01f40cd831b1dfa045c1f582f7057a10e43778e410fb60f343ef84ef1c6e015c46288c71ce6) (ReplayFast.packedGroup 6 0x11ac417848b0f0a181c2468443010a159c7748ed5085a3cbc2c1c65d057a0b4c3cc8582905f122c450856701091f9628f88a088d7181c2358443088201f43f2860a905b383446183928fcb1e146cc85ed02c21a5c02b80e105762e0c3ddc87111063d0a235c07d0f0a181c30585d908d6194c3e087291b9e0a9c15986e90de20af417b829f115e23d406d446b8c0e182c2ec80db0c0e11cc3258d7c833b11cc32580c11afa135a06dc0c308ea135a03ec0db08d602142508d9900fa181c2fe8443033a11cc23f8ca3107a20ec6758ce919da1c043dc869d184e0d2c5d4419d81b611ac6cc8607010a067403e860b0bfa1a1422185d90186394c37084750d6620ec651477f85720aec15e80390a46041a235c60b0c0e067403e80db0bb211aa382c161028e198c0d38857112d11ae34b846b0cc51a5e017802d0bdb199c21c446b80ae058406088711c4639cc4418e1f1126069c0a285ed0a123f1c290846b005e197478945ed81ee0a9c2b9877f08d61174004831f1e9511ae3be8c688343016c7aa419d81b6045a03ec0db00fa045e245808480fb182c1e581171b3e192441780db0c0e11dc03e8483033a064c1bd8ae4833b181c23b860b0186120c0ce8f2301b211ac514419d9b32110c54780a11691045e30580db0be6181c2fe85d9033a045c04284a10e0a192423b847f088617b4676869703411c16061808509421a1437084810d650686324844308e606843758435131d06861e4877d0fd621020a0c1410341045e1e581610182036438281850b3212ac08b47058886289a0cec60b0796181c333843108d603040b08439005a139c06c8871146a39cc4418705144206743dd834114460dac37680e105411eee1e583c906c60bd437682bb053d06760b083cb06aa0cfc5058a23033a0dac0708e508e0b1c14515477f93721df2370c647088611d43708f368d77147c70546998c5218b43ae46439c1a3e722c1c039020d09f60768df884f71be42ce40db8ada159c2f986070c1617f413d80db04fa154c2c180e70072154c76a8ee905a604a22c1c44101c219740188511084a3894785427d8aa619944b1895d0c82190c37c81811e063ed418e85c1007203b42ce806104fa1596027845e81b709ec2b6856701b619943b281810d99036e30581610c0e03042b6856708821594235800d08aa036c5168a370e5a28ca13dc567088217cc303860b0bfa1fac13d85650cce00347a58e390c9a00ac63688790b451596246802f1b3a23a443b866284f71fac37587e90fba11042a985650b061684073827a8b4318ec3478e0284f7060422086eb0aa6160c01c81291dc609ec3348ee905a5160e32e80310a220b0c76b87448acb056c0af8c6a8a6f323464286ff1915036e06d8283083914d612886ce89bf137c196449184761a1479e4489828e0caa13dc441057a3e0c46285db04f502de31480b688d7199c218817f087314846c644319b32159c2a9442f87ce12421a1c9530e7d093e0e5888e83d7381c4ab41a3839a00940318065021210e20cbc6ef0cba0af417b8a670e8104560b68b968217045433d81a30bce042c0cb80e701ea052c7308153057e07ac218818108ca035423a8537040607f41038051085e14ac292896f08d60d0c3e0824e88d712042cb846b004a073412482fb046a0c544c5424f8ca6093c34486bb04921592127c6530b3a042434385a104921aea0cbc115021619ec0d185e7030207ac220846501aa080c0fa81fd040e0144217853712de12240cb824f0a6a160c2408100849f17347a74197858211d46ca88d3109a120c2c985ef0a6a173c2e181970d320f9c127823b05b22e122c9c2a7137112262c685930a69120e244858509050d0e11d824f06862ec425f8bb48a6f068c33d846503fa080c23a8115021606043bb8c1b0a6e093c11d84858db612145da453781aa1eec071444b889614da242c5dd090a1b6c5e04115821607ac0d1867b0bbe030c08a812d0fca170c3bf47e5825a030c2ef867b0fca160c29a87770c2e1dfa3f2c12d0186177c33d86110eff11943a8c0511411045608a81a302161d440f5405d80c20174569859d08fe1a1a3a8c2bf01ce19ec2f3843101ea1dfc17287508eff039c2c0859102b20acc07c475181ea030c2ef8eb108ea25c454e80250b5e233a08ac0c30346177c085867b0bce0afc0f584310ed2110406c80d508ea0454073852b01ea03e475882b312e22a7401285af0272056208acc2101c200b4481887f02291b662c0858d08fd170637680e10b811a661f786988cbf08342a882b103b1042e0d1899b021517be07580f88687093c23b823b1489042e33d81a30ed229d42f78343021517de15b80f88b830aec6c043438bbe0d0a2b2c06508dd0f0617d82a3115e39a4468434388ca014429f864d0a0a1bb4154870d14ca250215fc0d507fd042e2f78a75122207ac29d87510eaa06040d1867b0ed21104376810b0aca2ba45768ad715de240c25f82bf057617043f28a091e9e1074133896500a2192436c8f0f08c6197a085c6ed0bde1dfc53a891103d614ec3aa867b0346179c0c08769025a3c0c3248ab107de13fc7308d731c5a02ec02880f702b61eb41a182a705621c24416893b0576042c71185f7078209441418089041a016c1314ab18c92038437682a90f721c2449d884d18460a8c17d88e68bdf)) (q (ReplayFast.packedGroup 6 0x562498c2b104e21dac498495587720ef46924639854e05144aa886510ce176c45d8d950d0a1b4431486b30d6e1eb41ac82330c7125560a2806f00e208cc23c86b91b9a08d41ac47e3926a00842f689330cba248405e80570bf617c4073869700fa14242b38517010a122c24984e109d23c4c213815b11c223a42158877011a09444aa87dd0d7e1fdc2ce82310dde2bf415c8123001211740a287e3185d255613b84fd08f22a94550880b153d13f634286b30d6e232c0a2814709f924d601085ed1266197449080bd00ae1a5c0b089350a12159c08b8f12926b248403e83cf12661f7c05e85f1160a15cc278893515922a34552876b07ee11e438b493582c202f40c1859b0d1a1e746e5818508f228ac5198a350dfe07b2499c921017a015c010869700fa1764332852318d211040c088b3079e058471c808910e2388c42b85db1126231c6ca81a71e9e05143ee845d072a002c00786e491671fec4594931828e1ed450c8ac71ec60562490c0210bda1a5c2ec8609122312342218475017e135c47788f31c56176c211861b1e6d240e21988e9111202a607080a8914f1cac04284410dba1132010c05700421a5c07086ef058219c46c3870b0812219443888e9054e221445782a5114e11d4304872b02ba021408c88cf8a221132453c2f500ae1a5c45380bd1f2601cc1288211046620ba453c0570c1202fc44ccd7500e122362e2861490ff04fc0c444378cce125421b482f9c6e26423f6c2c105491dce23b80728dbb197428884248043008430485fb0be2199434b807d0ee61f743fd87f50dba0aec3f6825104a638dc4178f7b05ea21ec00d806300ca3a742ce482f918e215c273848b1c711fb66368e6f1ef91eee270877589d602123b9c0210cca1b743b980850ada040e3b281028ee70084304869709161b7e273887100ae19c236ec0210c12015c34b8567010a122c27386c38ce221c2339c28107f5040e27286cc80430084081844100fa1b6c2ec8477017e07960f284dc820701f401086db0d2e1764081825508ee015c05f84db11e619c607088528c171de44aa45bb80fa17640dbc4431b09040e01086970a3e1234284807d0db6176423b80bf09b623bc71584430841008630580210a3e123422185ba804302fc081860b02c61a14332869700fa19cc1e681b700423afc00786710c9a36a2339c1630d2e398477a80210c9a19c60048f2318a906de0db81b9035a2892081c0d9020500860b180f701ea0a9c00a80df0036008476882bb0dca1bb41508323115e142442b8c55091a10fa081c60b02fe01f41e780c102c61a143328a2512d625a451583f71b5219c451980570d2e15b42b48255145a27fc04581031ea119c637f8703146a0d3c510460b81c21fec34286650d2e182c28f848d0ce1182e07087fb0d0a199434b860b04aa19c602b80bf0a6a3d52305c0e10ff61994220856d0eba1bc4303c64d0ee517ce02d884a8b77147c284814911d222247e3452982c6073417e869111f618944378ded0dcd10fe02b808a87a711c449840ef81de35fa13bc6290c561b3a12ac48b091a199c21b41498a12107c210865d0062148a03ec6070c1617640a4848b07a610c4221807d01b6079636e8d9480fb181c1e98431088601f40a4818109161a1439a8d97087e21e401885111dbe23846eb894f03ca1da472141e59c1a060467e826f17ee09dc43c86850e6a3e9467f86710dbe24cc49a88a70b7609540f285fd0ee910fe342807d07a605240c087351b2e181c21884430916182c2ec8509083e38ac47780da87a70524245807d0fe217cc303860b0bb2030434b83d30ad210fc7d285290bda20bc3e3851f04a2023c4388e730ce6164c3298c568ce717b42fec2a9137114a6284848b088612ac210846911c2040446a8eba887f142434b80c1091611cc21f84431c52108221fc6970182122c3f886670bda20bc28f843f111a016c5c1887110de39cc21585931cad10fe1288267011e016c340886f1bda14a21e9c6970c0e182c0608149091601f41e9843f04a2096c13582670d86016c046887110de387c6f6831f1e9600dc73181490c0e17f47298149030219cc35986550c9e08343c485728ce705240c08672887f181c2f9807d029206043f8843f0d0a1f1c36784ab0c5211a435986738f1a15ca21fc60b0c0e01f40a4848b0bb20f4c060843f0d2e11cc33984e70bd919ce2218e29063d10fe34b87f110e221bc70f831f0cce17b43678e3700b6038436a43d381821fc43be86650ec21fb43b2815d0d9e0ae407086970302122c12887bb011d052603e80850ace15b443f869702923c0c47387ed01c21f620a4c87f0d2e181c30580c100fa02142b3867304a2099c02d83d3091a052418f43d38d2e17b47a5843f105e005404480f910e20a9c37780e105820f4a339c6070c1621fc060807d010a11042ec8ce31e56192c239867309b921fe03e80850ada159c22087f10c0e10c413788791cce21fc44780310c96144421288e111aa168a447c7650ffd21fe32d865d0eca1b5a43cc03902f2031241ec0c308ea01640a38070905f056c0ae882e907700fc2908124905f00fc29080c48f33051c216446b8ca6248203ec46b091601f441787990c1610c40b08607018217b403e87850bb20214216856707963d2c21f801501ea03e40a28593034e2264458479980fa) (q (ReplayFast.packedGroup 6 0x20f20fdc1d5001e124421880ab0ace021424d85690916025435582a70de207ec07088ad053907ee02c803107d621520eac00f086202ac2b38085093615a424580950d560a9c28d807d1d2622ac0ea8615184622bc1f58dd7029107562c385890621025600780ab0ace0214250806700fa07543da80951c6e3a4c134805f1cb207ec184830b055209e47d585ff0b5216ac0a38b0683f7003c0ea8491058e01f204ac00f03aa124403e82c700fa07543da800f0156159c042849b0916146c33280670ff6038421480e90c2a02520eac00f0156159c04284a10936122c28a851b00fa075421481fb0c2a09bc3fd850106020c0c7d541fb801e159c042849b03f610c20eac00f1c7a3a4c19f830481571994007843100fa02ac07086ed03aa0b9c15d8ee3054a22bc495833f07aa182408187638d0a21b437680590b7d17d602f89a887ab038477186ed05760a9470688c302be0f3c7bd838f0fba09441ea888d09350f5618e86d70b821a1219fc0e1001e3b8c37682bb054a383446188af086201f42c385890bfe16ac0af83cf071e094407b83d5062e0cfc71b8f5e87ab0f5474942e783aa003c03e826f0ff638f41e3848b0b8a126c17382f50a0210a430a450182e22e92214c059001e10c42ec85ff0062110c33888f301b50b9e17383c70b8a07540078e3d01561bb4070843100fa18542d583d5115e3d4a1eac05901c200c420443c78ff6003c13780850ada223a173c1d5001e38f402c87fb04de02ac37680e1086200c40b883dd1ba60ae41ea41d581561bb4070866500ce003c03e82a90f6a124416387fb01d20a8c42688b50666051c2ff85f5012903a617a82fb1d2502560b8826f09220aa437682a3109a22d4199832d028a0f241e28d751d7e0adc0e481d503ae03d407580e9012a12842ce85010f790b1e1548ee318463af46de41038db61af416340ab801e019c3bc86650de21d743fd876305a209b4214844101e2225c368406785ce02ac3c18573001e019c0558103078e1e0c17380850916182421881fb055e1aae37887250b76194a1e3c17104de1fec1e341fb8dda0384042848b1dc60aec15288af1bae110c0a441038a46040a055c00f05ce021424580670c1210c403e80ab0ed606dc0fd85090c0907ee042848b0ed606dc377865d03f6253c6eb8443083d07ee0b5876b03f60824103820112021cec1378e7707c21f746e941b78cba14442198dd91c8502ae377800f0862197417380850916019c03e88590a12224c0db803101c20b042198afd11c21f743ef8e0d04de0f8405582a4836f003c21880670c12110c007803900fa10c403386ef05ce021424588590a12224c25085f50bfe06dc31a862d0212008c76081230fbe0b120dbc00f0862216417380850916052471588ef056a128403385ff0c1201f42ec848b090211d40db89d713b233ac26a865310161aaa42cc2b505ce15ca355c57919dd0b9e03386090412081c007845f08610b1e23b86490f621aaa081c16b05923492033c00f086201f403386650f060b9c220856712ba0b1c77183cf10b217c42fd849b09d6040c3ee88970da20944134805911c61ba42df827d00c211ba471c783058e22b43b18391059223140188670912f1a146168e368207199408148599dd20b9a416c2ed01ed0b9e1038201010a126c2e280c301ba20b2033c2070402003c218807d00ce030c06e8859040e019c0078ee70861019e007843100fa17ec24d80850882159c27884eb091e019c15c82e706b203b41628ee3079e1f7c09a8393118a03dc2ed815911c504d601c815b026a3c421acc65d006203840cd8eaf0db9019e1ac803101c20b0428886dd14d6314447080670da90d6601c8d250a72056c0bc8ee3079e0d62247c6ef0cba1dac3828039018a041c43c815b05723b8c24748938cba05c40b582c30fbe00c457e4859810a1714416c6150b4e110c23a8a8e8fc7194c6e747058cba00c428882c10dba37643a042c78ff60b1c3b046398f6a32ac64187a30fa9045e220811689fb110c24d44e9855236f2214c7790ae510163ef8ef71cda313a1acc2bd0fbe0ac64168ef6834f02f402b81a71126225c711886718da01bc128825304663bfa155ce371f75069e1e78161034d08c632e86ef10b1008607780171da216740b28124801f00842f686970bb22444007407989e213a4042400f8bf62484010869700fa176405e80790ed215b42b48085091613842748231079e0584382866310e2388c739893f1126069c0a2845d01ee002400782a70566041c32686ed05721c2414f87b11f8908c62b4856d0ed2248405e80570042039c2f6869700fa176411880f901ee00240058e8f028a041c0628fa102b20ae4166815b07760ff4631865d0dde09dc438886f1c462474215892711261cf427e890f1026069a118c0bd00ae039c34b82a705560ae416686ef0562051c1ac8e3704ce08c40ac8a111426101450a4359846a0bec0a78ea7053d0ac616686ef0bda197417782a70ed20acc158864d0f1e08143308429135a0314004801308ba318c1ac83550d7211e478782390f623992155c1071a4a00240ba83fd08ba0564437814506b20d5421586b908f201c203cc921017a015c2fd802101ce01f449989350fc62c142b984410302116422b84f100f2002401e845d01f218e412d89311cee083469282ab02ea) (ReplayFast.packedGroup 6 0x332c3ee82f5021a02ec02b8e390a26056c0888d248a273ebc04444178b4e1d3c62487a70a5617443658bf107122d1c09f8185021a06c466981810a8d043654585a70e9e31243d3810d082e0e240408bf10d96330a20bc7a70b4e043454587470e9614ac66587dd05ea1da44e889cf168e04fc2ea81891b1a15346618417010612345f883950d82231446086450bb6259c323882b0bb2144c27b454d8302332c655854719a6003c2a68ae08a8f32ac66585470e3904363a78c490a56332c3088b4702d6043457046119892332c0ad838902222fc401c812b00361b2c05845a78f4e060c2e385d519a618440e287a7030617542e38cd30c22169c66c4611968e065457045a78f4e060c2e88cc30b8e334c25d85d5168e14ac0658163010e2fc469282eb1bc114ae2e681830a7514962928a85150e207454545258a4a20a44108ac28a4b2ae440f8abc88db2afc4148ac48417161c2c4831680c3133425d8a8f03022a62025c03f00c2012c23282050cea19ec48385c31d62185c30885a7018611d406e8a131536051c282842c8097012c02885df041604b4295846d0a4914ae025820b1f9204b4028802701ea006c295872f0b8a17242e180b10182281a397c12d0c22169c0618475140514ae09685df0a4b030c3a8446d9f9204b475885c30186281a105c02701ce018407a8eb10b92170c236406180c2014406e820508c90186061805d81ce177c4b9897104160174030802501aa00fa105c5df010a2a4c223888080c3177c0c080d51552215423a8061153a017407384810b5e03d202ec5e701aa00fc2978881010a177c102820b0cf219d433d89070a56149406180dd08ea2aec5548a9d0ede1db442a879900ba02c408f872e8f3316bc3cc8a16910300342ef80c311021124549488181b2129a42cc0c31575215601f852f0bbe03042458f851fb23d2c08580d915761dbc397811f141228bc0b08193010e2a141d08a5a8e5f29b415e872f0fe22afa41ec6671b191f9e32e8fd91f1e3bac21341ff90c207fa192c64d0822141c4a088d5120a237443586eb1fb21db419247bd81963f72192c7bd0e0e1c3405d8325064e01ba3dec76d0dd614142b18f390bb211c427b4781805e123422184751b8621c42ed8e1f081e186c211403380661f9a3b9c48b0ee616dc0c58494806f00dc25647138caa14f233ec6650f0219f42208457091a1c4c6fe415382a603da3b9c449088a125238ec00f0aee14ec2b746fd9dd6052236ec6651b811aae12882670d023ee234cc7690ee218345cd46159c32257a304c6770d3117fe22084490bf7125404245f18882111c2ddc49b01091686065800501761dca2c1c7dd0fd60f341ca430f8cca1a343fa86cc861b0c342cd830e8adb02142b4c4411859159e73083ef0f860d8229bc50f05863bf228dc7f10f8d145601886dc8a03111c32680d50b460214469848b1c56108226ac02d01321b7424580e2895b147c62a401581be00542f68f4b0d2e058c284851f0daa0b0c440811888df18d401084ac887b012c02880b282e3017c0b88265015d10ce3728ef6886311dc69344298d6e1ae43ea865287ab00ac017802d0a4210f21e3c5231b050d96017808c867f0c2438e430387a21ed419841d58efe242a076c7ad0f6a01f612186b880cf194c2ce8ec70d0e1aca010cfb30129003e03e800f0862008403386090be2126c04285670ada13c4275849b010a110432e86ef06b2123c01c80ed01de07543258d9511a63c3c7ee427d80be02ca0eacf191d8e3372055c7dd0fbe3c12033c00f086200840338031012a23844748e0d01c21bbc16082a505ea3a4c02c8d86812b1444018865d0dba045c2194067801e00e421880210cba01f43778067012a1da42b4860510f203143ef82bd079e3b8c0ad836480cf02142b38441001e0084033843110f23b8c76a8582812b0084377800f007210c432e807d0bb2122c04a85ff02d6181407385090ace048c15c844308ea394c0a48ceb1c56375c477894f09aa202c3a240958916003c21885d9030215cc22180db1bca0522010c07d04fa1714007849b03aa18542d585890b0e02ac01080950a46019c218833f0ada0c0c459433f8936030c291803901ce049437e80a11dc60c5c2218a70860b148c302427d812a148c007827d0c090b9e6a8845e84fb0b9c2f885fb04f90b9e04a8523001e02142b6895d01da0f1c05580210072019c218807d060616ac17386148607030c1e78ee3062e0c0c0a380f7056614dc75483fa86070f3c5848a0f05120fea13ec0950a46003c042856d12ba09f403e40ab812a148c007807d0b5202ac042856d12ba0754181827d84fa168430a8061160a11ba181c0950a46003c01c82e78b9203120eac0950a46003c30240ab8b520254291800f00fa126c2e286150c09008604a85230cca003c03e8e9303aa3c5c24d85c5094202ac2d487a30fae18543ea802083f7014406e40ab83aa38dc007805f04d239640e68067086201f424d80ab0b7a1cd41e683f503f61ed4078844309dd07ee4e88bb7055209e461240ab8f6e02aa0eac00f1c6e09a433284310bea3c5c24585bb093502ae24d84a10db611dc4078d26812b003c21880ab0ace15a4042848b0936025435582b3001e10c40558567010a126c2b4848b012a1aac153807d0922075417d81fb07a2051c19588bb10ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c087830d17a5043e06c806905f2094c34283f7050a08d451c8b7512c6166c2c4813f027610a458d808116f613840df40698d0a09144e780d904a6043c141828100d202fc13d87dd0fbe1994366835d001e17143078e4d0f9e1ae21aec35d1022204c542435d95722054543427b85020a0c3428205040209ec1ae852508da1b2c36384f915722aac4bb8975104e12bc5608a9f0f1e1d1c4b444f9840a0804412882912e225cc55d8aa90f1e1d1c25886450d5a2a721aec283040a080400787710f2e259c56086cb1d0a2ab42588aa084f72a3454386cb150212ec2588a8514fe0536742800e80d3043c14082830d0a09144e780d904a60d740c0848b0d96124c24c84950d9200bc27c8711001e26b423e886308da02f413d812f13a6275466d8cd500d22074589814d19c109ee37c8829104227ec5e58d6d13f201a43df86ad04f62c6237cc9f7178e27d46b18069103e2c5c6b3814d829a1efc356859d0df21912431c6850632218c4048375102a204c63789ed1ac227bc3a489698d5a1912431c685025e218c54280bd00d239845864863900e20444e489cb150e336405e80690f7e1ab4587827b8c8a053413d43198632218c66b881119a1218e406880b199d1c4610282010ee21e5c2228ca91a1e204c68344f98fbe266c32e8f9f001d0d763428245139e0364129835d0d9a3b4c33286b70fbe1dd44cd435d8d0a09144e7864d021e0a0414180d904a6016c102820113420c3c3fc835d0f2e1d1c295800f0d2e13e427b844108e211ec23e840f11a6388c4258c6d01be071c281886286bb03640878685048a273c326828105060d743b8800f09f213dc2208471081e234c12986971c4631b4388435d93421fe43428245021e0a0414189cf12d2268c1ae87110a0a38bc2228cf88e23003c27f435d8a5e062409f813706ba0d8c15387ad0e22113478347118c9a141404287111cfe36224d1c283050225a44e8852f02c628cc5a28b23134601b43ba8b5693a327fc00789d093ff141414082831eee38bc67c49d185020a0c0e249a1821e0a041418685048a273c10282010f1e1dac4b489a1030617542e381c493472da44148b6e93431e9c3ce8e6106c525a605e83cf1511043e3428245139e0364129810f140e05844b489a1083a1b4431486650d6a1dac3ce8b290baa060a4d0c3cf017a058406c82530d0a122c4e888fd0cca215c36788c70fba267617e839492d30f3c0b0825300b60814100878f0f2e199434b86cf0da21f7424582fd1f61043e3428245139e0364129805b040a080405f89690916274433286cf0ba21fd450989ff0e9e1d1c2958797001e1a5c6e188711342267c4ce8c05179e19143708853021e14ba4d0c6850bc60fb450c88291042268c4d08c110c8a1ab423a8bfa94332fb4266818117c9284e3b8800f14160a241f685e314b5282e5058beb10462fb2505c827104a301a4ffca5f181e0a245f78829103e302460a8b8b001d274610282010fbe1e3c3b58a5f181e305c14485d117de060c40f879d182925a610282010da21994333878f0ed6123460140d9840a08042de8da5047e09644c88e5900ca27443d3896913fe273c50580d907da284c36886650cce060c3c7848d0b8e3302509c48b0ba212ac0c1852f142300b450140d9941627fc4b4823f1b4a09644c885bd02c2178c06c828b067a1ad435c86290da2162c4838a2e941709646d289ff047e273c4e88e59003637342de820103e2281c50585d50ba217343fc87a98f52283e169812a941736944c887a703061994368848b092a00bc0c086630e3b21c42ed80e50e39281e06883ed0515280e02b81630ce221c421f49ff847e369412c899113a21e9c72c806306211ea610081f10f51275e27d828901a2051c0b0818515e925a611f8da504b226444e887a71cb2018c2de80bd017625a23d4c7a905b20b0c0b18b3093a308fc6d282591cb2018c4c882770d6a27443d18310922f245c00749d19b4a096436786650fbe08fc102820103e2273c3c7876b05a63b824e7c65315b1266e10282010f1e1dac4cd49ad830213ea337c3ff0cdd266e6b58d65182e20a41408cde931f102c297496f967e2d7c4148b6092d7058c692496985160c441f6446d92d20a0c140846d151925a66068a610512304c4148bf292cf081410087970ee22b241418c1692cb17542e9841c92c71a1418987a30f4e09dc35a4365891a0d924abc02d1eb524d6245848d0cce38e2499c68d0b2e163c20e86cf0956199a498c6cf04a638da481c5110cba240a490c5d3095616640c445858b0216142554907814e174c56a887a91c7122c368437d859e1bbc16582b903ee094c1be891505fa000c06f889f114639cc43a829f054e370c245848d1f0a17b42f380f89167164418848978c1e003a449c2bb1669223e5d684cf149d22363d88430910302ec08a485583122d52297c03f0a5d210e020866d08751fb602f887b05ea1bbc07087ec905711046ca479988822464494472f801e1e14397475187de210a3a5c0bf15551cbe1ef8848803f00e400f4047808e003a391c66b1c6e184613484a70da1153611c80591e1e3a322a3c00f0ae1105e00781810add08ae2768084822308ac391410d8b4e1d3c624874b0f4e14ac08682bb1b1904362d387f9021a058456a8b46821b105c01787a70a56169c3a5874f1892) (ReplayFast.packedGroup 6 0x43c603406381b20a24011806900c608e4129812f079e0322031c0690046036414486bf0ba21b2c4c88e590f4e004c04b806500c6060c26185270b4e03442718161030a2cf434f8b428b4f174436d8477095632cc256814d0bba333a293c5d10d96008c35f89910f4e060c72c806300ca036404b801300d20f3c1b8837701a21b6c2558f4b0a5e1d6c0c48b3489870a24034812f079e0dc406886db09562e2443e852e81b31afc2e886cb004601a406c849b04a6264472c87a700c6130c2938311140d149e0b080bd1b960614236869f1439130e145806909860c44503833d02c202f40c28a1d0d3a28d2261c06908da281c779835688db058405e818514610d5e3db823b1791036601180690db603641a3c477176a2a7c05f86bc81b3120c034402380460362086c79d1de5036623680d904fe0a141438069040a07e45f6899917d6265c50586db103a2fbc5f8879d021a0d5c27b85ad0fae08f41a382fd17a50d5e24c857903061d1a086c6590e31008e23680d9050a0a1c034810d047a094c011852506ae126c36d8cd9199e1ec426784c286af043411e805900d21a041198085088236540f588d2868b165c347824d830619943684173868a00e40b980b30b3a006c2934023850e09fc086823d04a609ec034868108da036414282330fba1e741ab81830cca046c36880b50c5618ec347815b049a13dc2d687d10e4a0d142958173004637fa126c6db150e32fc25e8cce8237126c25084770db6046c659410d88da036413f8285050e01a40fc824d1c6e04343ce87d30fae0da42d686d101e213ec23b86db1965043603481f9049a1edc23680d904fe0a141438cd911ca149436d85a70936043417b8c8c8b4f38dc3688cc30cca020c2d38e9288db036413f8285050e01a410282030b8e11b411e8e370f6e15045f88a8b0c2e1b4466186650106060c3d38e928c2f336436d842909c201fc05e8cb7168e01ac0d68b1088db03641ad846c8a831e74349435b84fe0a141438069040a080c0fc824d0852094c5f68a590db613841ad446d80d2036413f8285050e11b41298bed17d2296436d8081164a02f40d68b0300d61dd45f3446d81b209fc14280690a8211dc36d846d1965150603486810f76150430b435b97ce1a6c0358bf106b62c0a30bc0850882036413f8285046601a433385530da2192c23c8d950d1a32cc2ed852b125232d440b86a88a830214717800e868b0aec02c82fd1cbe087a06cc23300d2081410183cd047a1a0402c80d904a60db410f889f0bb60d1421484cb90560212214c00f094e126c250844708ee203c36d846319d10d161e680d906da0f3c1428287068a0d6c0e3434588520d140e344298852325c40f8c9a885320844148c9c84f717542e880b481b30f341e78285050e10a43ce835b04f603640c1427b879a10a41a3827b104a20a413f84cb18122f743a7836b179d132e1e6842906b60d1c13d882500d21b6c11e827f050e0bf4007879d17c2295c580852b00d62f645ed8bd70a8213ac5ea442984f6209440f8829079a08f413f82050402302c60a800f0f2a1fd43a78bd106e60dac5958be3027e0c5a13dc069079a08f4340823300b208747038925121d070e1e78b8f17920dbc4108b21035a2f0206cc5d50b8e070a03dc79d0faa03c2034c0d9040a080c10081f10d0a01a412e807b019a126c5cc841d0da202d4314896503061e9c3ce86b50d66154414287bb079a0be46448c87103a323203dc06904ba1a1406c8205040201ec12289cf04f60a241f685e3021e132c214879710b110a606c806904ba01ec122827b05120fb4265810f0bc61a144e7861712e625c42148aba8c2f01ec13d80c307d9132e08785e301862ae45268a5b102e084455e833d14ed09ee342807b048a273c034825d051602ec06485e3079e043c4e389c504f610a418c8cd119aa1dac33286bb127a1b84322874d0ae110a612e8685040a08043c786650d761b3c368893d0e8e1b842bc427b840a08043b8879719a1043e00786190b02185a03dc06904ba03641e6810f04f608d403d82870d6211b42928429199e336425e84cf0f6a32fc261c0f1194d11b600784af1d0a12a420e44298a4a134c26884bf194a334c65e87b501e109ee08780d905f201a412e83f7050a0a24214827b046a28fc4b1813f027606fa13dc289050a036413d84bd09a608d45de8181111d09ee034825d021e0fdc1448429050a036411a8bc109a212fc13d4429836612bc25480b484f7036411a8bab03022eea087c0d905f20f34034825d0d0a043c14282890d721adc13d862904ee1b443ce84a7030210a422185a9192229c42698c8e821f0814101823500f60a1c0878a8714fe12c426384c315022a142368a7c821f0814101810f196612cc26484c5197e333c653846d894e118c007410f840a080c26984d1099612fc6588ca3195e003c231800c80d3036403483cd021e11b4140827f046a01ea27ccccf09a212fc6528181197912be726800e88db043c03483cd01b2094c2368287050a02fc52c446d821e01a406c825308da08d405f8a3888db036403483cd04a60a24236410f80d20f3406c8253021e0a24141828708db08d45bb410f81b201a417c83cd04a6016c087828104fe08d402181210432058c3ee8ded11860e5213dc6b90f460c4c2c48428821f036403482f9079a)) (q (ReplayFast.packedGroup 6 0x2ec06181211c0e2494764841d08520432090c0590d023a6410f821d07da0db41c28cda81a3192c48789290bb6032679b85a308823662035c05900d2019435e806308ee1b6c71f890e80cb01a40318477017e0194035409798da306a035c02304b238dc03586650d9d01ae03480630db6008c10081f10fbe0b4c15e8c7a80cb1a041298e0880c7008c031806500d6025c27080d1021a05841e78495005e122c03480c90cca02f4090828104ee1b3c31d863d0c7e38dc11c8fcc82430d74546410d87da13fa064c0d1012e0194249806901920acc57d848681931f7c0688065012e1384011806b00c60814100899b0f1e1dac1298ac9017a0322068c02300c6025c03280690f6e034412c8e370d9e19943ef8493090e161c2c485ad05ee0c4465040d188e21a0411b8fbf1c0e24943258e4a812f008c0348205040608040fc841d0a7a0a0413f8097079a08dc090409780d2080c0fc82050402008c20e853d050209fc04b82390241025e032808509d6008c20e828100d60f3c27f406b8506138c20e40658046018c034806505120a0c14380d1083a0f3c0b084c3047238dc4838479012d0196032806b1359020e69188111a5901ae03284990046018c034800f01060f343db806b02c2184c1fb85890b5206145a3406b879a003c0118063092a00bc245806900ae08ec0868121050204bc34082531d462de403581b915f104be71b8e590d9e004c3f38664821b003c011820504020a1413f835b1c6e1b3c33287df0f2a1dbc66f408380ca020c01180630192094c034868107da1254017848b00ae08e475188511cc2056c03482390046043413f835b15e60dec0358bfc821b04841bd8bb900d62bfa064c23d04b2281a04bcb5b16aa204c59e4083801e019424c802300c601a40b086130b1216a40c280bd1b9611b434d8a3480cb13d40118063040607e41028201083a14f40348681088208e46e88fbe80c7097424d841c8047018c04b8251010616042c3858906d2060c064800f0046180c71c8085019a02d407e8e2f0a5d008e041836900ca025c0318023021a01a2064c08306d2019404b8063004601a4064810d8db611dc71c86bd1769032627b8e390199020e032809704a2018c0118069040207c40418e371322396402f82f50f4e004c00d80c9021a04bc71c84f30cb619943338441030617542e6819b141d04be05e85e308ee2652086c0c90046020c71b809704a2396402f806500c601a406c86db08ee24d468840d981a213da064c09704a2008c0418e3713221e9c72c805f00c6171c0c18fbc8107019404b825100c6008c03482530472020c06480b504f6036423b8bb1148a12f444b8bb281b313dc0d9828a810701a411c809704a601940318023079e036404185e3019a13da041cbb3173e11dc14484f680cb01a42418065012e0944031808304a6033409780b504f604342c485af01fa00e47e180b2825f16341a240838106025c1288063004608040f88e371cb2017c3688013003619940c185d50b9a1ea2086c069010601941e7809704a2018c3ee868104a608e406680b504f6056c0c186650da218ec0b9408380d2161c2cb848680cb025c128802300d2019404185870b2e1a343d3879d08fe264450382390f6e0be45c94065812e0944031802300d2034406482531c7238dc72c806506d211fa041c09704a2008c03480830b5a1f5c0868fdf140d020e097809704a2008c145809704a2018c011806907da1edc11d8357177e294c36d80830f7a02d40b38f2f06262e4a097c09704a2018c01180690026043414583ed0f6e08ec5df8a53010602d40b38f2f06222e4a086c471012e094401180690f5a16b43eb8a0712b21b6c340823900b21a9c0f58924812f01a40118063012e04bc0de81c3140e1edc11d810d16fd070e034802300c6025c0978483037b070c36d81bc8387034427b8a070a821edc11d8b7e837b11dc5fd412f80d2080c0fc8205040214f412e8915040607e410282010a7a01a411c812f05020a0c04b81c305ae06f20e1c12f079a0a0404b80230baa0c5c0c187a70f3a0d8c0d681c31052207c5e2431782b637b4461812f040607e410282010a7a1b1c360809700c6008c3fa82fd1f060aec0b2831713162e3c4c68829103e20945c68b931722003c3a387970e321912097c20303f20814100853d04ba016c034868105020a0c01187dd025e1f34520821d010237b4461899c825f080c0fc8205040214f411c8068812f008c0348205040608040fc83cf012e14f41418281025e0972261c161008605fc58e412f847202f45204097879e008c034809716ee08ec097828b019a08e40b08e371b162c944b28184825f178c0878bea812f0f3c03180230fba01a4144809706d21b4433f8e370472016451c821d017a37b405a88c302b6267204bc069012e0a2403180d909ee04bc1a28486825f163424340d98e86003a031c0230d96036414583c900c61afc2e88069098604bc1f687b704762dfc5be879d0a821f4c3eb86db01e216242d685b113ad130e35e849b0db62df2097c161017a287c51c8239120d036603186bf0ba21b2c01187dd00d202ec06c86bd0472015c4c88e5905ea1e9c0098065030604bc24a80d1005e0f3c0b08512825f174436d847709562fec256814d0bba301a06cc28900d22df409786db079e034204bc6db0bc6) (ReplayFast.packedGroup 6 0x6240d58c8e80d70194234848b0bba1a5c08686cb0ba21afc25583ff001a17b40b1852900d61b6c40e84d3099a10fc43788b70242060c5db84ad023a004c129887b1b9a26a417a823309d104860b1859b0f3a06245a7406b8bba0194234810d0ba212ac006802300d604840c1858708fd04862f68163006e04845a684cf01ae28c2090c1890b1211fa035c5dd0d2e01942458469021a174425585ed0a520ffc35f86cb0242060c256801300d621fc43d82530dca2f7a035c1630d962c9c03582530af21abc6e6412182c61afc2e886cb0b361e9c3d281890af22c9c35782531321043603284690916043412882531c6e1b3c32d86690cca199c3ef84ab0ba6172c0908b7302c60ddc69281bd19b504863ef85dd0d2e134c266842311d221dc21f8163024104362ee869700ca0434266812f02d2122c2be800c82d3133441484d31022177434b85e308d2122c54b8cad035e2d440b185ed1fa60482097c10d099a208c40885dd00ca122c097811d01e21de4687412f82c6046a08ec4cd1052134c40e88231022177434b81c3011e21c442b8e1f127e231c0f58396821b1774086893318261f7c403880d0cca304460786cf0b5a05a43bc410d8bba1a5c032891708d2122c08687df023a174c255800d0bda12b428f852910fe062400980410b12059c15d812f1875059e16887830ae90476086880d100e20543ef80650bba008c08d816316862dc45b7878307ea0cf459d8381023a2cd208dc52f0b0a394a086c06508d2043425585d30b96046a09ecadb01ad046e5b98163017e2b1467880c4821b27e403285dd08d2128c2f6816316e621fc0c48c9f0b1204f4097406580ca046c08686db0d0a059c33287f51c721b440b981b903be324c11e874f0406316c1bf8b5e847b27944f38da9198234f440b8d3f0b5a1f54356834f0c8a30cc3ac828d18b5080e649874f18b60dac65e82f10ce606bc05f8aa883bf1b6c34287dd0bba208c40e84d31052133434b81df0386023c43888571c3e24fc463839703d607e63788779115907ae15d852f08461bb4146861b0e11077e0ad81630a5e148c692874f0eb227a44f58cf5155a014417341c389a620a47d7808e8373046c08686db0d0a059c33280651c721b440b987dd0ff206e43c0852e83730bd40b1802d0a5221fc4c081b882e71fe433286db0d0a1f7424684bb097e12dc1ff852f02c605cc17a887f130606e66d481b3857603843768b95073105ce29781630ff205cc517897114ee06240d5c13d0dc905ce29783ff19e23d2c03184ad0eb605cc3b88bb7057626ba0b9c0230bd6340a0b3c10d00ca046c0118167036605cc24684bb097e17b401f8f850ede018c2f58aba82e705cc0c1859b0f3a06e40c281ab103a134c4148aaf035e330a0d5c0231a7e207c40b8cbd1a7a06bc0d582f115ee2a4433d878f129506e60ef81c30371077e2f6803f0bba1dbc0318d3c838705cc0c1879d0f4a1b6c34287dd005e19740e18509084e375c4a789430ca6077c411881d099a35240858cf683bf27944f38c930c8a0e0c3638bfe838700bc3ee8121122105ce3ee85d50b9a20f401781b90242324c1c1836f1a4a2ffc0b98cbc837b0ba41694121907a197409041b9805e2d7c26984cd087e388476f41b382c60b0c0d981b90baa17344b78b2f16ba0ba428882d903be3d2a0dcc1630306166c3ce818916c620745af41b382c61b6c3428023091a12ec25f84b70cce1b440d981830b36062451785eb169506ce0b185d50b9a28bc6788f4a82cf043403287dd02361e9c0c185d50b9a059c0b182c3036612ec16a8b328367008c5af896f165e207417483f5067a2d8a0b3c83d091a008c0b38d25017e06f455441678cba00bc090c823099a349476f82b91bae253c377873c821b019408d8023021a34ec0908167037206cc3d38183024e02fc55581bd81ae07d456d41b982c614445b08d350baa10540c141b38bc606cc5b085d503061e746a28821197e06bc3a541b3992a0e0c1b7837f180232fc62e817385d237820b3c6651c721e04090413f806a0832097c47f0dc9048608d810d1a76177403285ed02c604845b0410d8236123408685dd025e14bc01f876f00c6357a097c065023604342ee816316ce17540c485890b3204fc09e847f192e27b4372410d891a01942f6810d024317540c485990b121202086c48d023617b40b1802316ce12d425e8b4d1462115406b406b8eb2224a032c11b0046107409080650a1201ac24686671e9e1b3431d8e37041e076c421810b0ebe1f7c5ce8c7b058617b2035cd3b1a8e17743ef8807101a19946a28d431e9e1b342d6812f0ef1019608d806500461074090806b02ce123408641679a8e1f7c40386650c1635147a786cd0b5a04be34687d08243008c36d8f4f0cca199c33087df091a3504411881d1052352c6a68cc505e21e3c1fa87ca80cb177403586db1e9e1994333848d00c901ae20e80231ac634ec3ef848d0cca01aa08dc00f095e0534034c5c90b86008c20e8069021b199c035cf4b0d9a01041078e3680d31074011848d00ca19947a786cd0db618ec71b8b610ece083c0b1837c80cb1f7c2858d3880c7199c7a5843b0a12042a011c06900c61b6c011806504ba01ac71b805f1cb2256414283cd0f6e107408d8cd880d701a403286bd04ba018c23b86db00460814101868100d6))) (q (q (ReplayFast.packedGroup 6 0xdc245808501061b3433286670cc21f7c3b784631ad6014425f8ac8810700dc086809b029a171c04185051aa612c468b409b821a1a1401b848b0bba00546af84bf1576026c08785cd0aa6142c6ac410f8bba005408781828137021402889f10cca1b44134809b013e04f472a874d0eb23b8c15d812b0282326209ec2bf1aa21192087c7a702a9043600a80370916021415f85dd0ee21dbc32986f10cca2edc3fc871f1dc604344128817010626ec4e289f3061a0cf2041c60f095e020a086c5dd13da26f4105860e810716a466e4037821a05a409e8015010600ec2538063006d04360b4810d002a020c01d852f0de212940878fc90c1e16a40c887e3021636620c8c03b0db6129c0318d4282d3043404180150ed21dbc37884a5021e183c2d487e30db60344391410f802a020c25380830cd604341ff85dd010a2794220810f032104f60868015010600ec1ff85dd0fbe129c6cc8063094a110409e880b100605a44f2810f176d05a630785a91a8904f61ff8d3d13d212bc5db84771a25043600a808300761dc425380630a0a34c201bc5dd1a7a00dc6a54083888e04343b880830fbe1974375850b0e76376420f40838106043422380d5027905567718c98827b19943b885dd027a00540428d0313b6340436d868502aa1e5c33b86450e8e1d2468286cf189a02b41c58b4a82ab0bac1788c4d194a0dd41b88d050d962fe2086c5dd088e020c09e810d021e2edc4f280f113b504f615f89dc821f1b6c68080f11a750436223865d0a16107c6eb894f057a3bf2041c083021a171430785a901e2245c223810f0db611dc674410f8ca61a143594083888e043c041813d0109020e33d8082827b245c282847519c9043e3b8844701aa141467c410d81aa0212041c797040e118a03dc2f505fa0bdc7a6406b807a3e42034c5230a8d0186007845a809b003c2b740378b8e183c2c38182802b0054030806b009a00dc0348ce9121a34442ee84430aee15bc28f87df1a5214ac2e585210b36058c42a406b809a00dc00a8069121a01842ee84c909822a54679807b00d6020c2bb856f0a4614ac3ef8d0a8107058c4908fc080f701a4030804d006e00544868cf30bba178c25185ed02c63f040d78189194e15dc2b7859b102a14ac685406980460054026803700c201a2035c58f0b2e12aa034c18108ea1774688848d097a115406b8a9e80c3013401b8015098e207426684bb00c233b40c08d1480c300540268037098e20a426684bb00c2328c0c08cae80c31b6c00a804d006e131c4088823103a20a426684bb00d201ac3df87170d0a134c2f1835107d21adc3278061035e01ec3c7808319de2d24295874f12d5020e00a804d006e131c41184cd0976134c36d806100f6193c314868500a2060422f86d119e2018a03dcceb0302344a035c02300d60fd417880831a5633ac03d8d1280d732dc6518cb900f632ba034c6db009a00dc25d84cd1052134c40e84c70bc60054034806b0b620434651813d195d0436011882d07e901ae2d98aa3036a32da034c7cf02aa16ca026c015001e01a430785a9009a1b6c34281ed0d66112428280bf08ea193c67282e515350136026800f00d2183c2d4810f002a01ac03e888d183501ae026800f00d2183c2d485ab0b0e043c00a825300d604340b4881b101206ac05f82530b0e008c52e8ac1158a2aac107852b06d212340ee889c835702fc52e86cb158905a66938ac3096613146a28d09027b1614006410d84a6003c01181b1021a35546088af1041e156c4a581f703e61e5c6b4410d84a6206c404813d164e303c609810d12961e2c3a7413d9036008c10781f703e6076c0868b6f0f2e252a086c8091036058c1b98d2518f614ac63b406b80460054087800f00d2183c2d4804d00d6094c5f6820f03ea035c05f8a8680d706ec0358339068e1ae2035c1bb05fa02fc53c404d801e01a430785a90b12161c00a8023079a01ac086825305f20c4c5ef804d19110436007813d1b4a043209ec7b7086104360f687b50a0a3552035c00f00d2183c2d480150db61a140f687b508ea141468c4069801e171c2e2806880cb32f42588cb0809b083c0f983f4806f005401180bf08ea2a7406b81f5040e01446738443089217b401b82c305b2314a00ac01500d6019448b8469009a1744255800d1a02008c05f8ab901ae01247a58aed02d200dc29d85611abd013600a806b00ca245c234848b08e2008c6b187df0cca0134637810d03b6094410780bf00ae136c4778e231ade0d94297410d9262301a026c38b07022d9c64b85d310fe12ac297401580d6019448b8023021a1f7c0d586cb002a083c0fa80bf01ae2afa00ac6cb0fbe245c0118263002a174c2e58b6d02c6349405f813d157d005636587df122e11a4255800d1a0a134448b86cb0fbe2afc0068d050046035c02680570892394c2d7801501e906ae08686db0d0a019403581690d9e199c0b9c02f122105a62e881830b0e394a090c7df133e30342e881830f4a1e742bc8c0b0ca6193c40f881717d63024178878e8237072c10781cc821b019448b806b0db61a14332810d08d212ac2e885d3091600bc090811a825f30e419e8c448243058c294898516da202c4028b6916d61ab43228749023b0aec599410d8db601ac03289170916128c006852f005a14a408684d1140504360b18b4b10fe) (ReplayFast.packedGroup 6 0x34720efc189036a056c29787f50d1a196c30d86f70b2e16542c3858f002a008c0d581810d9e077c3b382c9059e083c0f583cd05ee0fd40f984450836003c6668cc91022331a0f9c63909dd077e29785090a4611140c585051d8e005c7688d790fc506d60da852f0fea1a3432d805700ca1bdc00a81df0356122c367809310e2215c70f88c703e61d9c284852303f7111472d41f380461bdc15c82cf041e07ac1e68dac83d70c1c3df87aa83bf14bc3fa868d0c42186c02b80650b2e161c23c8487037625740ef8419088a106c049800f0ef2347c4378d1b0f62249c35041df8cb6015c6ca88d31c46024c0e5c48b0d9906ee29787f50d1a196c2848523088a3e3c4698e2b1cb61b320dac7f50d1a196c29a41898b1e06c40c481b50cb606ec3ee868d0a6a06c42c78189036a06ec0b1805700ca077c34687dd0cb61b320ddc65b02c6019437b85970b0e1a343fa8989130e191413b82510396122c0b180570375077e24581ba836b06d4335801503be1f7434681e5892a1b320efc1b50362058c2c78189002a165c2c387f5092a072e0d58479090e2d6a0dec40b11b906ee3618092836b06c40b1858f0312015c03281b50376122c0de8509084e070e20588e8837b06c42c7818902c606d43fa868d0cca1bdc4ae876705d61b3c13182d083771fd434686650dee165c2c381ab0dae11e4243826316b606ec4ae876705d60b420ddc533001e2d4c403880d16b22d5c3d1875516720e0459641b58fea1a3433280650dee008c367820f03de076c3b385090372122c0d58239036906e67b988fa836b165c2c3824b08f2121c58f41b1802a126c18741af80be1a1c1838f60835719943fa8f4e832316c471d4183888a192c3d885050ee2391446985071c5625041d8842282d308dc42841558e123c946de414d8dd61dac3d98103028319742f641038fbe1cfc29b85090a1620f204dc4410ae9020e3ef82bd07210196017802d0a5d00de3bc86f10e490056041809b00ca00dc00a81030cca1de435d8031028201646c385bf11ba187c79b414184d21a14007857701e21b42081c08300ca00dc00a86bb01c20aec7718103054a22bc2838ddc82071af423b86db0c3e189435289290bb6377204dc065002a026c0818925109a038415d813d8dda04be77182a48137005401b808300ca1aec04d876282431a14436409b80ca005424882c680cb00dc00a808300ca0c12041c065002a026c041816b1a4a142415e8120810704bc041409b81061f7c01082b901361424090c0830cba1f7c00a812109160214771844115b90486041865d0fbe1bbc3a289491c1a005457e80031dc63bda04dc01500ca1812041c08300ca00dc00a809b087205ac290866d05a6349204dc015007600dc00782c305aa026c36d8553094e1464031814081370b54161801500760ffc04187df006e003c01186850cce154c2538d990a32018c22984550136093c1fa812103061e943228655041a09b4743412198ea31fc3b588190f963202041c037001e005404186db024200ec2a985ed094e1464161806308e60504174813c82831f7c63d8c6f18ee060c40c879d18f104f62418d20825f1f7c0104083810604860908037001e3ba42bb412781ce048a090c65d00ca00dc00a82b505d624044a78dd7012a047607380a180723d02041c0150076020c25380628107020c04dc037001e00542a985ed0a320b0c16a87df013631d4625882718fd026e0c1879d0f4a1f8c3b58c71188e208463e40838fbe019401b801507d20bb417485530bda3cbc28c82c30106060c3ce87a702221dac61e40839e5e129c333831d061a30fa032c037001e178c032802301060fec174811d040e026c06e82bb14da12fc62d409b806e003c2f180650046020c1fd82e9002a028404d411d857631ba050c15f0142047204dc02301060fec17480650bc600dc00780c3057629b2041c06502be178c1e78037001e00540118b41010602840618a84810704f466740658106178c1e78037001e0054011812707f6333c4e389c50bda026c6228ee3190e048418c8cd119aa205c3d388e500ca04bc09ec085197a12fc0fd8a84825f12a42bc81830eb1019666786ad088601940c08ca48243008c09383fb079e00dc00785e3013631140418685002a04843a9874f0d9a1b3c66a80a309f20d72090c5e3006e003c011812707f60f3c66780151dc6321c04d8c4501061a1401c87df05a6048466a866904da1e9c36880c50ba6060a090c037001e178c1e787df19aa27142b5852b023e02143d38b410d9604841c18c86824f04bc01b85e3079e003c667813d02820bbc18c8cd119aa205c09388e50f3a060c4b04141801e311417982bd0f0504f61e78037001e178c6678083002a0bac1648ee3063233443b58c8719aa205c3d388e5030622cc3e5412f8bc60f3c01b800f002a008c1fc82f105d2026c6378c71102e3b8c0978c72813700dc00a877e8107178c1e78037001e008c36d8ccf07f6081c10482f105d231bc15d85ed08be15da01bc09b0176020c23b86db006e122c04284410bba079204dc0150106026c01b848b0db60344042826900be38dc05986d100761984231410f8cea1b4204dc023002a00dc245808303fa043435e824b01350436042826900be10f204dc4770909020e00a803709160214041810b0a1203542a940838d0a)) (q (ReplayFast.packedGroup 6 0x1ed42978019010203b412cc505034d03b629181071a4a004c203822e806b0af429782b90046090c4e7864d01da141400785230cfa25840838783001200d401e8dcd0e26197a076c243139e193414782bd0a5e0ae404080ed1e5a069c23885230cfa1adc083862d0caa00d46e688ad0f0614f2076c64d051e1eb407686b508e218b4209850712821c343b48771115905be0e6824b0102096406f80a7053e0a9c131816f135209440c48466834f19343b88e8101c906261e7816118da39bc1c7416f854e008c1e682a90ca601fc1fc8147034e09742ec85e10fbe1de418c407f802a01fc00c8bb7002203cc0a5818909321fe42fc852d02de175a03fc653079a015c3ef8def0012040c2f68d750cba01fc0f541038fbe0f3400a81cb0ede040c7ec8953032e232433384951c720e4203fc94f12a6219c46488cb072601fc1c84263854e3c6a12ec057028e02f40b08bcd1195029e06f81cd05ee1b9403d8243002609444e7825d079e31b40b0887110ae176c48e88c7029a0e5c332852f0fba03943668523014e049212ece611d9909660e680570496020415082a5054e0bdc372807b00160944127c8531eea21c4636424b8102038415d8f9d05420a940e682a71dc60bdc372807b00ae00b400d800b04a219c44388c6d0a9108f6372802d0f3e004c7e484ac846f14bc2848523088a1092111c6f1001e1de47bc8961054e308a0f5c081057a1cf43a281eb03b31da4284854682ef000c77b80648267195401481d8813704cc4b0408181361bb404087cb0ca61ba40bb41f39b4a073433740818136010c6d281cd079a1bb437786651da22edc00883ff03e611040788f4f0da21f7412882691f320202105c2230d690206377806505ee1bb432986230c3e020414a82990722231446185db116e0f4c207408180ae102436a8853118e23844328423072a020446541f381361bbc02181cd0dda2edc1ff80111da20bdc1e6801903e611144db84ef12da07f608d80f283e7026c02186ed0ca61bbc3748023001e1de444382af1ef1026e37686ef0c4a005404d83cd05ee08ec3db84791b2224bc45f81f2813707f437786230c4a11e404d820b0a5e3e3c22288d311ba38ac70388c110d6199411b805700ca2454039884b084638dc14c829b091602047c14237802a3b8c24d8edb0da236fc71b420b8dde188c00a81ff11a623747158f29092a17fc6168da300ae102a04dc47903fa1bb43778779046e24a42ed809b0416148a11bc6ef0dda1de400786250c3e1aa43528817103a207c6688bc306720d2c64c8293186d026e007809a84171bbc00a884f0dda1de423c81fd0566044461587ad093636443cc80848413110448c41fd8dda1bbc104800f0ef2258407081fc84131bb415982390dde1ba43118209000603842978f8f088a234c7158e230846122c0428e311c6e199435e86d11c6e07341288c6d1eea004401380291aa214f2104c6bd00ae0194425820391a607fe6ca8f8f0bfd026e04d8d9483fb1bbc3768779001e1af402b80651096234c1d68d948033166c00c409180be02420f9c7b703ce0cc42208147010a0fac24a41df8cca38dc12883890da21b3c43d80f10fea101c4bf41bb85ee22d44268dc91176219c46083cd0fbe0af414f839107260a9c0dd41d78ede040a0ddc15b04a235d407c806f0012002c05d807f015d010e17b801500b208d402188b51c0e251c42688d11d323d640dd86210c4a1f7c15e89230e7a18a431a8e888087077c02182351d32226c0fe40438406077c11a82f709d20f3402c80150046010c0f988d31c0e251c4688f590c4207aa021c01503be08d417b84e9079a016401181ff088203c422681d7136a234c46e80e70086381c4358d7501f208640378009001609441298f2083ff005411a82f709d2003c1018059010a122c24d869704a6381434882190176010c70384fb08e207fa101c1df046a0bdc27483cd0046189437788d1113e381c2ed892503fa005c0f9800f0ef212b44da896083fb11e472541f38396075a0f5c7df057a1dbc39e41df879a08d417b84e91d66227c7398df50086187c48e86470c3603dc0a283310f5a1c9c39486f10ed23ab2021c235079a008c08d82710492010a0ebc6530d0a08d420784710d6e1acc12487ad04e235d419841cb888a17fa0ddc23500b20bdc00a88d1043219fc128825309361b420dac479082506c6200868f0c8906ae378817683131a145db84010806225200cc0190361046e011832880cf003c291856e8033046c2388189003206d4343805700ca14bc37b85970b2a161c2c78015004619943fa81ab0d9e122c0c0806704a23e7c007852309f61d9c05d82b9059e0234107887103d639cc485411b831200640da868700ca14bc37b85970b2a161c2c78015004619943fa81ab0d9e046c0dd84450a4625743b3860b0ed20ae4167864d041e07ac30a890a83770604245842311c2235420786470c9a1914763806713c627842708eb8836b14bc37b86650fea06d42208445001e148c7ab8766836b1fd4346866500ca14bc6ca88d31c56072c211401980ae01940c4852f0dee165c2c380150046196c310868d0fea06d40ad816103be11e424381bb0ece0b2416781f31b2a234c703884b122a037c0e681250012006401a86450c1208340eb86571d4a3dd20f9c4450836003c68f8d1b1022) (q (ReplayFast.packedGroup 6 0x554458800705fa0a5c053407f80ca1a5c15e81d680d700443428015006a0bf432681cd0dca004c4a789490a0e38340aa802f0cce12546c4843a8087015c070824b005a0c8201ac0150d0a0044040807f115e3a847068dd712a6230c01a82bd03ae1ecc0a686970cb6058c3958f82806b00540088665006a12542978f4f1c72058c3ee81b2806b019403f8e0d118622bc45880570d0a0044021817b0106102415c828f00d603b401a417b9162010c45785070022039403340838cca141c342801101ca060400785231e9e3e0c4b0815b0e9e3492021c05701c206c2008c0810022038415d817b01060a9445788b11c1a39a446181eb0086015c0d84043802205ec04180e10576020415288af1cd2383446181eb080a00543428b9904a209a402c804303bd07ae00a86850cce125400c86cd1f0609443ee81630722368c1e6805903bf086411989ce82f7004407080810576360400a8097006205ec042848b093605dc02b816310a6240c43884e707d505ee008801501c2020415d8d81012e00c422081779b2a234c426884b054a015c7714097892a368c0428057005a192c23c844110ba237420740118022020c17b817b02ee025c11982b30c9611e42338057017a01cc43088651c46176c3318117081d077624a8f848377003c0e081c702b63d7204bc1bb012e004417e8e3705ea2644128822f001605dc04182f702f607740c488d31c4631b20ddc01105fa38dc17a899104a208bc005817705ee05ec43a8c6d03130acc7ba41778022020c0bd80650d2e0af40eb811b929e040e28381fe812f0af43ef895103d5020e17b82fd0ca61f2c1218da50d6900460bd8011116205dc04b8189002222f41e6823b0f6e137a008c18900221edc11d8e97079a05ec02b8081010606ec0ee40838476137a008c17b00fe3a844a9801080ff05dc04b40119c1a230c0c4817b10d2194c0218da5003a21d40e683cd00ae039c00882510206001c0fe80bb01061bc45db866500fe0ae414781df0416056c2c1875e80ff062402183cd0106199429780e7002a36940e6817b00fe0e441c7811b0fba056c7bb81c51e9e139427741038056019434b82bd020507f60c483cd02f6015c04680890916056c0ef83910fba1f7c0fbc6651e9d077e15c82bd002e048a00ec057017a051c4654011802a010c6d280110033199c24a86d0802300443ef81de8023010c6d281cd079a00645db8665003a0044368887b01e225b41f581fd138106260bd8057031222bc75085071cd2254c0fb8685139e08cc727824283ef07740fac7df057a07ae0eb85ed03bf19740f541b1805e001a0c4c17b02ee025c0c481b10cfe38dc373889f0bb607720d8c1890cca05ec0bb80970566119c0d888d303bb14bc6ca8f8f0882003c3bc85230ae906c67118c6d0cc60944471418982f605dc04b82b3057a119c3ef83cf02c20e4c46288c70bb6215c331848b0995025e342809682f700540ee816f0312194c23880390d0a3b8c24d808508823f7402187cb139e08cc0bd88d3081e186c75981ab113e1f7c48e81ea82f700540ee816f03121a1401c849b1fba010c4e7823300b23b8c23d8e070432094405980b5001605ec5d341898072062404284411b2a234c7038ee30d7a3b6c0d8827c83bb077c048c189010a11046ca88d31c0e00e400a8ee30d7a3b6c0d8809103ba3a4c76c8e37028e0c1c0bd824d0839077e00a849b0e2e010c048814703bb00e400a81dd093604841348e931eda3b620eec05f007211e40c480850882365446e886b04d202cc05d86bd00ed06c602c82390d02062410f80850412227a0c4c015093505be271822a82ab025c125809b81e6094404d826881e7005424d808508823b8c368841d1732196c33387dd057a2b74284848f0c09026e3268015093602142208ee301361f7c15e814d129e254c28388c90822103c1c8850508e20f3c00780cb09ed026e00a849b1dc6199436687dd007203cc007809a81e7193402c852f01021dc42828fb701ca234c2838e2b1c0e23044a082210e1a1884147823707220f3c3024097849603cc0aa816f00d7025c06f82fd004601ac0ad8189041e07741678122831314bc33286d10d9e122c0c0818901ca3e7c46986211c0e1b9a0c4c00f0a4634943a7857480d7025c297866504a6015c011806b041e1b44367848b03021c74049406b8c9a14bc0fa81f700d6077416785390a12148c28284610ee602120b7c25300860bf404082bd053e06241538466812f094c02182fd00ae273c1198219114621d404b415581e6094c02182fd00ae092c04082a505463bdc15c8155139e08cc429889f0431055629782a700ae3edc02b8523020e002412740f380ae092c040816f05720af4297815501e6090c4e78853109621c446980e50a46090c0e681070012004c6e686e504a20a8c63682a71ee903ce15e866500320ae40e6808105ee0a8c6e482a70552194c3788bb7002e06c40088403024604a407985cf15a1055612582bd0a5e0ae40e68023051e0a5c01a83cd01da194c00e8bb70446072c0ef820b04ba05544e183f5023638c44d3420b8ca60f34011877b07ea26944d989990e36082a12ec3cd0046277c4e68e3107e905563788653079a1da42ad8725023625ea076c0810f6a03b41198dbd117224fc12e8505001e19344b0876902a90976326870e81db) (ReplayFast.packedGroup 6 0x40e68e370e3e11e40f286510906067407884650bce0c7436b8051004a02fc1138a7281af000415e86ef0236192c3a287dd088a09744708425083e06cc001848b129a0c72050c2bd0dde000431a812503ce000c050876901ae046c3a040d78ed218d4092863b0002186c32e803f0bfe035c4a7873f0fba07942398063081e234c711826c83cf3bdc45780d78a0e035a050c2bd0dde000405081a3853e040c45740d783fe0002050c0050c6a1bd4320862d0c76000400382a704d6186c310865d0bfe028400c825101ae06260028003000207fc4698e071c4608846368da281af18344bc81e704760c9c6dc40a1807e3f2c2ff82bd000211cc20788d311aa381c478804b0312120c013819d0bce02841028adf017e035c534419d9b3202145718ceb017e122c2af84d68097177c0258d99010a122c0ce418981ce054c0c488d1034509ae31a8125057a1bbc000811b0e8a000c31d826b04ba21bc3ee81e50bfe000432586cd04db122c2538dc3071a16da135c001000618d40928263888a1094470825d91aa07fa127c02b006212b2111c3c9038107463778eaa800300044a788af000e1f043298deb0d0a040423881d10cce088c127852f0bda1bbc15e8ef70bfe0494001825d0ed21cfc3a087dd0c361f1c36682510916129c24a8dc30af621c212ec0070f82194c6f581d10446093c29782bd000222bc377829f054e0442127c0070f82194c6f58223000222bc07082bb1dee0a743788777054e1c82111c2fd05ee090a0e8c00703a2088a112c5930221074600387c10ca637ac000894f115e1bbc32e82bd03a21d143a087dd0ed2210408882a71c020d2a0e8c5090a1600560078c648003005417e800700021e140078e690f82194c6f5868518be08cc42487dd0fd608dc1e486ef057a07442f68667094e3e743688e0d04a2230c1c841d1802a001c3e086531bd60004007878518be1fac4248dd7012a07441a5811083a3001c00787850f82200412480e703a1005600380010f0a003c6eb8da5002a040462f81211d2609343f587e90622101c04a858900723b64729849a8437003c2bb40159b4a001c0008785001e219c3e086531bd6040462f82330486015c42484710fba1fac3f787e905ee0f2400a80ef003a01d40398145017602fc0df847d08f62b3200ac2bd01c2058c158400190ce39a400387c10ca600041ff86671bd61a14080823308e217fc10d871f03e61bd4379824d00ae005424a80bf00e5005600386851cd237ac119821b049a090c17b82bd0cce0ffc38f86e910ce141c36686d10fba1fbc11280151dee3a84706895311863e0c0b181250e8a059630d840e802b37ac02b82330d0a038400e807500e6051405d80bf0c1a00540b281be849b199c308421b8d0a001c33382fd046e129c78186d1043609440028218807700ec2538fdc84370af4377866705fa3bdc7508953046e00ec2538fd90d9a1b443ee82510e8a188410d423780b6393a050c0e70096179c56f80a08003001c3e086531bd61a141198445046e19742858dd71cd2107c21281b309160004771803504a2086413442378de2001c11b40af82de02ba125c6f10eee082a11bc77708d508ae775841e84471ddc378846a841719943f5875e83fb1104222844903f9082632680e51b1207f624b808483eb18a431586d0822f109c08b84248183056c0b680c1011503ce33480f28253015c01781230252056c0b68509017a3c4a0f5c02f091a197477741cf8caa073c0f4c6b50d6e1eb42388f2c80df01d40378471017613ea0efc52f007e17b40ee849508820c920ebc057017e11d478f8070836719740178424836336240ee41a78176015c04641258a1204920bdcd9f0dc61acc119847102f60164039418b9b3e20fa0c1c441088e36620bdc00f0176030c1f781e882ab0fbc065816b0c1a07120a6c64d031504962858d8c8047015c01140f3807a09ac0f140d981b203b60e88248814f08ec0a38db8814b19742858df71cea039204fc1470c09026e22686eb0eda19347c38d88802b024400a86b2804708d401140918d123d92041c6651c6e239c0038b80810338dc366406b800e099a027c5051e7100a6776857f0cba37f2011c25305f2086200ac47d0b3900462dd8163005a0b0c49c81190a1210da003c011000e020400a84790046038415d85c1012e00c40bb8441010a126c02b81b111620a8448582a71855008e003801108f21ec404080150046024402b804f0882365446988dd1c0e251c435891503ea14bc12c8029028a242460f402988b2115c291845d001200a408382c91cf1013e003801108f202440408015010a122c24a802f0306013428485230fbe0af47e840439f8e1424286804c806b1b4420e865b0cca1f7415e850b15b9001e3428015000e126c042803500860004001802b1dc60044040806b054a3bdc15c877f0a5e2e640738505034e039412882690f5a234c703821904661ad431786310c9e1184027807f814a048a035c0110c9a1a1400a80070936021401a8043005611044578ea10a0e254c6c4840f01ca039c0798471001e1dfc27b814d013e148c09240438882004400a824b006222bc22685070a0a19342084035800e1a140088155115e213445a80350242016402180e10811010e04d8010806b3b8c008849109d1001e342801100ae00d4021806b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc23583a9067e042205bc0011b4a04fc05b80e104ce22ac18b80310042229c3ee88e1083a1b5402b849a816f04fc07781330a3a00046d28267067e02dc24988951d8e1bcc3fb830b0f5502de0008da504ce0cfc0428f670da215ac76380b68267000407781331b4a151c02682b508b206047b38267067e0c6e0008eb50ffa36aa18cc44d04831484026413f8002369409f8316826709041388132862f099c00c413f80021114036876f056204fc188c49b1f5104fe18b823f04820004329806d088a1dbc158865d0a161bbc6d2802f036623844748dd7085621dc4a7873b0e82099c07983110fba0ae424586cf07fa19846e9801d07c204fc0ab43178002194c03684450ede0ac432e850b0dde369460c81b311c2375c215894f0e82099c15c8dcd003a055a189c17900723f5a188cbaf11cd0c3e032831a861301943ec43078a0a1bea0b3c00f02cd0c1628a8e34816300b405840c1818205e20dcc02f037104d60af8134842f08e410b42f38dde1c2a178c02f1e250bbe13287ec85db00b470742e78a2226fa172c02d17050b7e11c8f48835306a40084161800e058216cc0591f11079633381e482af039c0ab42d78d5609ba167c7c30e5d0b2e4a78dd7022d0b1e2e0801083ab075400842bf88de1bc2158c6ef0e090abe0a2894a853702fc713419b8cba066a14cc48b1ee10a5e0078c60852b00b427342938c9236ea147c00f037d03ae075850285170d4c008415183ce0542126ce37049906460c8834885131a1436e428783ce182a142cda50be90a0e2c584e084ff36944d4427d84763cd213dc923002109de485801084d7184c007425d83ce1d72012c1e700490496287812481e70b2c079425783ce1d82125c1e70ec901b66d281e70cca020c245849b11561b3c0328057000e000412886ed0a0a089c43888b911fa069c04680930c1a056c41b81bf038a0bdc154814507920cac197806d0f5a3eb441f42278bb60392107c057088a082e0e184d4802f039c166852f1436055c0728016840b038425c4203861237c20f3c7eb000e1fea0d1c4fb030213da029c45900a500ce0138032833b1f1423e86b2831339cc70f829f022e05fe15c8db482ef003c6f3811882c3003c0ad815f1ae501a63be806882a3003c3be883e8237003c1ee815082071104022803a8163139c7ca814e808b015c042848b001e01943268671081621c44a284e700ce3dac007804512bd019e1ee8e6109fe070405d8de8807700ec2208066814323a443b8e5c8077111429740258c520b7a008c03b002200942978001014214240588fc702062212058c025094e001c00886f10eee082c3f5852f1da610740ed8fa28077004401280070fc90096008800711421424012800700221ddc00080b10efe148c127821b088203c401d80e1000e196c31187eb1b020c72058c00101621a0417e80591f1e16947c440b1802202c408d8031088a142400080850916377c21040b1804a017c2228509000e00443bb80010072092c15c875b023e0b247c788d31c5621340b0808504ae02c406a80cb09e2211c41f83f30f850586245841f0842188c001812e804b00440008065004a238447488d511120284284879f1f1e148a08dc0f1010502860088007114100960088065000e1ddc37880011142082c28480251c6e245444f88830f3e148c16780071142142479987eb088a396c042841d1c5e083a012c00700221bc43bb820b057222842848065022e188c0128523085a0bdc19140259142142433284451e66396c5c0401591a638ac0d94011804a0b5407082bd0dde000400886670c96046c77b80a11d4225344a98015094e154c18e85091e7d005601282bd0dde001c19185090a1e005208dc0e10002001c17a82fd1dc60bdc23c80970906058c1598b2d02fe159a050c011004a0b5407082bd0dde000477b88af0a0e028400385090e6e143c39885530f0a31fc61e81630fde21fc59b40a1864620ac6cb4011804a000401880e1014211042228443114e389400840a18062038415e86ef02ed00960008007004a003c3c285ed028210b42bb857105ee110428480a101af22bc2838d9481433bdc001803b9bbe1092012c2bd0dde0004012865b0cba028401d82a7034500ee15e80250cb6197405085ff0c421bbc000800703fe234c46e85db1c0e213443589291dee0a7c00280d71f1200ec119823b0f863984565403b88f2364c6dc8073028a0c9c05d8db1017e00ea06bc005000207fc4698e070bfe012c0c480d7092a38e471b86bd043d035e2ff8001009606241288018814317fc000800705ea0bf477182f71c6e1f0c159856702c202f402581ff08f212540f288d311ba38e43ee88c110d60e5c1e48d76804b0af43778001000e009406b82f505fa3b8c17b8e3700ae159c0b080bd0142199c2ff804b024a079412e87dd1d850286222850b036600bc4748dd710ee253c04483850e89009615e86ef00020a9c15982f7053e22bc7348dd7004a1114285841f03662b74245823b0fba3b6c20e40258dde0a9c15e82b305ee0a7c7508953115e028433381250e821d143b487dd0cce23d4000864b004a1a0431340d78236199c09280d68237028415e86ef088a142c53380d70e8218a472440d78002028415e86ef02361d043b4864b0e8a1f7406b825d11e200947878202804b17fc01f83ff01ce) (ReplayFast.packedGroup 6 0x3ce409585050a41046632e8f46819f24ec067404f800e01ac05b803d0036015c08c803d0ed61bac00d85ed08ea013a08cc76b063e238448980cf8c9a257a05bcda504863b3a058c7f10769027605f8057005a0272057c0bf12ad02760b182c30232221442b808b126a022201ec03d115501b615382a900d900f6376803d00ca006c0e6800700fa027429780e1057602bc6e188711ce6220c11e82a4815f122c781409d807a006c3c0807d800e09441444049800e01a201ec8ab000e09a4144401d88861124335851f04b9006e024801b04860aaa00dc0b700361ed4376803d00ae01f400e850504b2077a00ec01b016e193401e807d015e1dac4af894110ce24ec4268e2b02821ed415486ed0092369413383170d2e045c28480b1017a007404e81f4816322a444582b900260a7c17a8f30815f0124455407d807a015c05b82a900923684455403d803602c46d1401b8092369400d82e11b4602dc01e81fd0412234c7158139062100f66d2804900360b8405b82a90dda37c417a8c191b46003c01e81a3015e1ac407081510546371404a401b8092006c153806d055202da036c24305fe0d7a00dc05700923694036824305fe3da41ef8d9f1322004c00d807d0f7638b40f383b9077a3684091406d8092369405b86ed019e01b4007860100f2183428280bd14c628540e78159056e04dc50283e31456064c541406d819e02dc3268057009200f40d184710266019403683e7017a01c443285db0ce200ec2074133809200f40d18471019e02dc32680571b42045405e807110c2219471585db081e110409984130ed2155c10d4133816e015c0998141063200bc030811682671bb42828f3908e213ec220813280db02dc32686ed00ae079c71688470f5a1da43be870900da263c4a240cf809205140a3860d07ce00f40e340b1809209945cc849b015600847d4407b88ae1e1c10d4049819e234c0588e2b00f6111402481211b3601b209cc50d0a2a396c781407b800e01246cf815100f6094400780cf11a62134058800704f61a2c1218d9f0caa193c35c8471027216f402982611f1904e646e886b11a6388c003802f00ae31b460f811387de06ea03dc0cf11ba21ac469884d000e00046d286ed00f601246e482431b3e09fc14281510d72002c15e8471053e307c70e40cf8162001c00080cf0092367c0728150819f033c3b481130002193400380490486367c35c84710272103a067c0cf0092090a067c0490002193408980b10cba1bac0038da51b16367c35c847108f611f42078441010a122c15e80cf036e253c7488dd7009a142428b81170b3a00bc0d741138162039400040b18bf6113405880010c9a14140638001016217ec226876d03021934003868b0c522b3c0928d89057a3c7446940b19b4a079c0f24049816e193437682a90092368c0588505018e14bc14582bb01c20bb4458884d10b624ec089854f0e19031e15486ed0eda3f3c13d40b1889a17ea020c0070a5e1df4256851f0082059c12b4049800e0124063877d016204e6220821a8163001c02480c702a21eb405b82a90dda04e4042848b01720a2c457884d1bae24ec0a480b08273031c0c08082818f012405b8da504f63a844a981390882031a09cc6ed024f0af406781038ed2086a067c65d00c21d02063c27b1d42254c426893b115e141c32e82bd05521bb43268411081e11c4063823301961eb437f86b3032e07442848417159d032e13d884d127622d44578dd7001e0bdc15486ed0e120cb4199876907920f2c0a28547038e14240d980ca818f193435b86b90f5a1c243b48547043614240c08acf0e89012605b806d057a029201ec03d0f5a02ec05b804904fa37c406586ed05520bd40a38333116a22ec42688671e760a8a024c03d0f5a02ec05b8da500923b2c09f809d8302122c15486ed00ae00bc04e80b11276213471183fd011a09440628d2500260ae443d82f5053d02c632687090e1e1da42828572813b0aa4376864d0916060404e89410e121c3c3b4850504350276284802f0a0e375c0728149084e05040814049809206047654049810a122c2718049005a015c05b864d05520bcc20581e7008a251434c8306809300b436f403d816e04e4042848b09c61ae4119823f007a20fc424819d074a0f9c1d58049018e02c4093403d89c61ae41198da50d66074c24580b7007a081c0678027018e02c407385f6807b1da427186b9047e3694359864f03a618a424580b70552099c10581510f12083401e8497013a06dc73b81e2807b015c0698da11cee00f40ab420b8c9a0c1c0998945088a07f402b80d3081639dc01f815682733694220805109da1acc35c81d30cf208fc0ce8769027204cc12f88fe833b20fc42483e7073e034c6f841399b4a1ae411f86b30cf2074c31484410ed204cc0a8844d0f120ac41068e771cd504ce326850504ea0c1a05bcda5016e1f040f687bb02de36943298001016e36cc11987c103da082c057819d08f604cc08a814f10ca176c0008115017a051c6d287c103da11c41918159027604e4798432393fa285c2ae855508190c8602b842b003a01cc3068880815f017c1328179007202ba105c6531b4a06743e081ed08f604cc00087f1064211141058df10f760bd462f819b0eed082e02b820a8643000409fcda5062d04ce3e080011b4a003c14b87851092)) (q (ReplayFast.packedGroup 6 0x29340cc818f070e0e340af8131141a28fc51c82c9050224da07fc24b04ae16442c0809d149a03fc50e8199031e04c4506815907bd03fe2e983b70ffd030606088a114aa292c04e8a4d0e5a29443c280eb8a962802060c0110fe50276524809d001e1414060409d813a03fc075808481ff02745218449001d03ae27080fe813b294c00780eb020a0494333812902121b6400784af02420272094c4771489049600780d501d5048608581250eed04160758a53001e292408286531bd5042652481058dfe29440858545140103fe5278a5304522912075ca5309d629141148a4e818328040648a4d0b5203ac52585c30182004407f8a510f1a1c6c524826b0ab205b452180e71bde19ec004815711b60b3207fc55b149103de0f38a548183280406080f714a21dbc0f38a551016293a07bca01019229342d480c101d6292c2e18897025a1c6c52480f70ab205140d68a43143a13ac08280ff148a11e458a801a81d7151452440c1825a032452680c10c1903262aa8a4881831f042398483148902765248a510ab6280203ac68505b5018602d8f6e807b0004329801b007a1da439382b3046a0bec042848b00b20184026850900ea050421c8443083e238446a8ded1d663cda030c727056608d417d86ef010a122c02c81250892018403a803f01ce03040648eb3113e228c48e88f70fc202740b640c98b4636dc4698147128e05b43f040c18c3618846e385a280eb1c9c15380e1058236846cb8c1c807b021424584750ed2000400d86e90e2a00f4092844900c2030407b814500ea218443289470bb6059472140c189161da4000801b007e02c6073844908ea03dc0a2807510c2219443589470bb623e4207809d02da186c3f0407588ea016403a8071046a030c60d40618892197420f88e11c5623546f688ef1e6e027430e8fda807b1c543748085091611d43b48059007a110c32e81b701ce03e402680f7001205240a288e11bae10ac4a780710fc202fc0bc403d8dd20214245847500b210e407082c11b3202fc1ea85f308123d544308033915e01cc10882a48037018400d80330882110c6cc4033819201840608d9900660d644554033807a030405887c9019201846f88da505c216f400d81ed00be3a0c0738085050616bc075814701ba25f401940eb82f204741cd81c0818303240308df105ea099401e8da501e21ffc7d4819b049902c606480611be20c2c101801b007a11d40e680851b32394c25084a9020227642ce8109112e2edc0758ce706b2177428b4061803600f423a81cd00ae02fc090808500c2110c2c28e53020227640678bb680c3032401e8121010a099c6d2833f003602fc02b8475018207341ff866703e61274251864502121f2403080b1039617b434b80e11096368443082a7113102c6042848b09b2135c05888230bc62074686871502a5018602b88f108560182090c0c904ce006c05f8057007a11d46d2844101e2338c3ff80cf01bf199c36840cf8dde1974246802f1dbe23a47158dd710ee23bc4a7808b09ae13640ad88111046008439d817f0e79032601e8000818300f432940b78dda0042050c64900790276224806b8bbe036a030c07300e208cc0a28dda809f17642ef8ba0807b01ac01e804f057a018413b812080db168c79b844104810186035864d003622bc28380c8809f0184035864d01ce00e4027803d003601b40998fa902f2122c04780c510761424221822b1e6d023e32686eb0eda237c282887280d701840358509107a013c047806d00d6142402b801b017e018401e86eb1b4a00bc246831f11c223a40508e0d10ee0ae414f836501820bd41288e950189023e0358061009e00f415e850900ae006c05f883d005e123418f850b11c223a40078e0d10ee09dc0458663136101ae02b801b017e0184027803d00d6196c32e814102661db415e809d129221bc39f87dd1e9e1f1c2458251011a023c00183871dee2994457409d807a01840a0801b11aa237a035c01b00c2013c01e806b019e1fc400d806100d6027415c80b701be127a05bc09d0572013c00d803d00c201ac0678da511d221dc02b80bf01ce35ec017848d02520d940608009002609441e180f91cb23e9c13c409d809e006c01e806100d6033c0368057017e1bac6d2809d0e821da4095829f05420bd40018139091a037c17888e111d2056c21588771b86094405b8991078a08cc0a783e6827314842a3412b915e141c6eb82dd01be14842b940df805e123421340cf801e1bac15e809d0e821d143b487dd031617b434b8277091a3b94457409d929e141c6eb82dd009a0c7c290406b807a006c04e82bd00d637da04ec03d0eda1bac04e873b0fba26ac00d802f0a01027600d806b94ca253a030c04f007a006c16080e100d60184287809d00da04cc4dc8e6d019d0186027803d003604ac03689b9115e3a8428382dd00c204cc4a980de8267369432d80b080c3006c01e804f025601b44dc88af0a0e0b74030412b80d6038401e801b013a142409582550882181a095c06b003602fc508406b807a01ac4578dd7012a093206fc1031c85033e2878df680d7017c0708da5039a10cc177404f807a1dac003806b016e0aa402789b9109a033a027c00700d602dc154803d0ed61bac00d804f1be200e47d4817905ea122c067884d05460a7c00180df057211d47158119000a) (q (ReplayFast.packedGroup 6 0x18843ee86e7094e0b647a740558c9a0042024c011057a142c6fb401f8022193402a804902820af400f82fd016e0044034889f1cd2176c739891d123609dc14f867f0bda01fc059808480d301540248141057a007c17e80b700d219fc03685ed0bb639cc48e8277053e049c03fc011000e11040c08411081e1c0c23881d1159e0efa036c8c5117221c402a804902820af400f82fd016e001c33f807f115e213475085071276254c06280c9013e016403685bb0936055422080b9081e08cc2388219077e09440fa409f80220aa40248141057a007c17e800f016e001c02c82350432032c3b4883f10921f741e487450656142404f40cb803e08d400882a9007201240a080e705fa02dc0e887e106f212240b540c980aa001c0248141057a007c17e800f016e00443d68d9f05521c243b485470a121d143ee88470792124419640c58d2e007c02d8253000e008c6368e61022501fe00f8055000e219402482bd05fa02dc13b829f1b3e0a9c03f823704661ae4238892c80ff012415e801f05fa3bdc001800700aa09dc6cf85ed0cfe23140a0803900fe141c6eb81170a1203140ad80c90916046424d40c9810a3e0c22086291e8a103a03fc0b700920af400f82fd1dee0014003805504ee367c2f6867f118a21940a0800f129e02cc042807f08ae11640aa80b904660864128841d0da21f74334873d0aa21da47c040b9800e367c35c86e302de18a45678f830e8a142409a407f810a00e402482bd003e001c02a82770bda19fc073817b1dd23b5431786310c9e07d4169856500fd02ce4a780b70302049a034c0550092050400f82fd016e001c3738e9b0c4e234c45781d51dee367c002821f044217b411982510d721b8c23881f509fa103a02ac0490282007c17e80110c921a0402a889f05b1015648d8010803f001c00f806880570aa40d4401f80aa17b405c801f0056028622085ba80570044050801b00561ee411d80ca80573c247938e92803f17b405c802b00aa02dc22182691c6e39640648949024e0604754801f0166043406e40c991aa38340ea8da68173050400d80b70172253c09384411bbe050405c894f005e00ac08b85091c6e041c2a3876905d6074416987dd03c2076c36740b9805e006c2838dd7022e1424415804c8057050415e80e700aa0044050801b016e0024015803f01ea03e415380b904ee1ee4457884d1bae24ec08b81d90e1102e61a083551c6e08ba02acfc3028a3f0c02f8055003611e405c80c19b5e307a05cc01b0022028405b800710c221944a385db1b2a01b422080b9024e0c6204ec50f119d021e04e8a4d1402021c07580c101ee29542dc80fd07ce29040e282e3075e0edc51f80c9147103f604e8a01010e03ac06080f714aa041452640f787760e940e240c98f3609cc1eb86d3119903060608a3d058228040758087013a29340f38a55019204141f340c99402027452680c91402021c04e8a4d03ce2954520881501d61df45cd40eb818203ac52080fd147a0b0c1ba80f681fb030416a80eb148203045008087013a079c52a83791472076c76e8a3b09fe0aa400840eb800e0304500808707de0fc400882bb055228f451d812105a103065008087013a293406080eb02da047c0038011147a0af40f3852314aa157c1ba838114a2290451f883907de0c3452987b9003503ae5008087013a28740df81c5028a0f24075800707de04941c582bd01ed03ae04e8a01010e07140df8a4d022a0f740758a3d01fa03fc0848a3f0eae29544038a5302761e8c18a40ff80361edc52985b10fae06443d0822e81fb004c75b40eb87420e6c07540c19402021c04e80c102da22a40e283a107360f74075c0eb147d0306500809d149a292c2a58087000e004406080ff01fa0fbc1f882a905a628ec090c1ef056d03f6500809d149a292c2a580c10572001c2da808714820b8c07e859f0c6617a207eca01010e027407e84fe81ff280404e8a4d1496152c003877d0a8d03f600882f7055228fc0d4830d003503060038a3d057a1df412b4087813a29340d281951482287404380c10241021e04e8a4d032a2874043811f147a03fc15e80c90a45021e04e8a4d140206940ca819f148228745068087026e03f4090c3a301fd021e2e7808682130a3417d834d147503fe51e809d149a28040d2819f148228341d3839d147e0a3451d834d01d70bec41740c181fe292c04e8a4d024229540608a3d0e7203ac12b40c181fe021c0608131013a293415c81091402067c506812506763b8c51f4125802209dc15482f71ba9048604e8a4d0242079c07f8a4b013a2934418883514a629443998a3d05d200441698a010e0207c40cf8a3b07e60d3450640c1813a03045264109813a29340c28137141a067c50040ff813a293407f8a55020b204452740ff800e027452683ab148220a452740c1834a2802043ca4b013a29340608007010e17542e98a55102a29041d183a7147a1ce44224087813a293406085e3000e28740cc8a410932287404e8a470bae0ea451c8087016903063f780c11496295407f8105143a02745268195140104163968a510e7228f4175809d149a174c5238105021212ec52741219402069452041098ba60214226851102fa0b4c0ed8964820b1e4c0c340ff9496027452680ff01d703ac3be40ff84ae092c07f8105143a174c7804105813a) (ReplayFast.packedGroup 6 0x3bc2f680e70d0a142417385470012004c15a845d01f202440a58271063500560a085ed001e039c3778003010a013410d848b0a121da421388e111d2375c2158877129e01bc1fe87e1028a002422e400b8dde0054028803903063f64005876d00360164001850508ea2a9c79c85d90bbe17743f88836801701543e582b300360054028800b0ca600e47ec8183000609bc0bc86850096011c24584a9123e00d4715860511de01aa02ac01b002a0144005847503060122005c0391fb2060c001826f0dde02ec061829b1d060474302848b094e12a400582b90a62247c2f788e11c1a2e1a028c01b002a01443b680bf00b21bbc00188df0a0a11d4224808f0c9a012446e88d50a0e0a9c0eb81eb10d624144a08145007e01cc3838fd904661eb46f983df06cd014600a8475089202fc00d8059000601243e5804b019e05cc3f8804e8097006c00a844908ea01243e580030cce012c3f8810107be3be41418e2c809700fc224847500920acc37780030ede0444031848b0161012602c823505f601cc43088651c0e176c75985a2802b1a14001801502f209bc24d85bb00321b4405a866100a2118200ac04b0092142c222801501c90126025864d0a0a1db43778003007e077424a86671fb236247a78ef911a6141c3ee8049128e2504537873e8097072c00d80590d0a000c02582b30e2e1f2c4e784710466091412380550a1606cc47088d51bda10ac2078073183e224405e83dc80ab039c3428003007e077424a8667089e114400c8f4f1cee0ef4091404b8396194c342801b000608d402587f102020794238850b064223840d9404b80360bec11a81cb0ca6016407386ef0d0a000c3b780490cba142c0d988e11bae23546f6842b129e3acc10c814f0e821cec207825102da0ae43ee84711ba61adc1f280ec80931dbc0738685000600fc0ee84950cce113c22880191e9e096c1dc83b3077a055c46d80bd01a629ea023c085016a0144087845e806b39f4298402385661bc47cb401f91d6000e001801f0022001c01a802f0092008c023801b088a3c0c17e848b0846188403686e6808f012c00f8003006a00bc024866503ce001c023805700aa02dc008805d091601fc30680690a7e378c15482f70476027c71b86cf04a2028c49d8945109a388c45f827701260dcc19640a38552150c149409f808e001c03f860d00d214fc02e848b009614240018035005e24540b4889f02b639cc69282b904ed01a602e848b000600d401780bb00d20bf412982391c0901a602e848b003e000c01a802f009219940f380111c6e1b3c1288069034d01fe03f805d803e000c01a802f0092015405b808300ba0bf410b407f806a000c017801f0022122c3318069844e21c2025c023003e000c023804b03f6017600f8003006a00bc0248665000e011c02b801101063c0c71c8239122a227c4518e07127e21d44928c6d0c1a017405d80890a0a056c1498d7280bb378c27b84711b25008e00f8003006a00bc024800711c237b4011848b01062454781402391d221dc470801f000600d401780490cca079c003804700ae198c306802311f6024c71b8534804722dc6f68e0d0022001c0ad8d7305520bdc13b802306e6006c3dc823b0659012e00f8003006a00bc024866503ce001c023805700aa02dc008811711c223a46f688b71c2621dc33f8f010d9e122c12881a70cc6024c306815b037e14fc0e2814505520bdc01183c900361ee419740498cba142c1658048808f00d402b8003005e007c05b8447091a02fc02382bd0cba142c0348fd1070e0bc2023c66503ce00d402382511261011e0018781006b000c02a801f0022001c77185f100d200d41548491008e141479b8f0d11a6006c1448e070095011e33281e7000e126c040856d1e0500d600f80031dc617c4034800700fe00d43428f031b3e0a2424584a90146027c1f785df0186017437080470d65027e003801f00063b8c2f88069006a3c0c14480ad0146122c6cf807f03ce38b42ec809f11e6036c46c409f8006007c1138010806b01fc01a8059003e000c77185f100d2079c02a80b7000e1a0435e821708ee0b644518e0710d224946c987ad013e047430283ef0eaa210204fc0c300e501fe01a8059003e000c77185f100d20044003849b0d2a3c0c12886bd043201b6113889e80d302dc15e865d0a16299c02440358006007c2f88ee30022006c71b805f04d23a4c784833900d2126c01a406988f203542418ca317ea0de41b88cef014a079a025c25100b20862001c00305fa38dc00d8ee305ee0bd400f803f0a5e3f64008876d057a015405b80070a0a11e40da88d311ba141c4a3886b12821cfc60f870d0e0e1f7415387ad03ca0d84224804b07dd000e00f803f0a5e3f64008876d057a015405b800700d2006c71b8505018e06d446988d50a0e251c4268e23120a250439f8ef70e0e1f7400187ad03ca112413685630096018c2ec875080d3007c297803f1fb20af4034827700fe229404f807f114a14bc0348ef7000a0af400f803f1fb200443b6849500da234c4a38df70e7e18843ee8f150441027e008801f0a0a01543b682bd000e112420888d311aa251c4828df70ac618842ec85df0dce1a0a03fc011003e015446e850508221124036c05503620042034c011003e14bc3b6803f1fb2199c15e88af1d4239a44a98df70e7e)))) (q (q (ReplayFast.packedGroup 6 0xb0422086ef0006038423a80bf0036016c01686710092102443287cb0566307c45780730c6e0a9200bc003002611d4042848b017e006c160800300b600b407086ef0ce210240d088650065004e0018013005a144432e811711d2006c02d8d868027000c00d805b05821254042809d089a199c7a78ef908161f743b7834280131b6c167400580060b0437788ec800700240018005002611dc00b81790072009405d80c3051e007c0b8814501d20b7a012c0050006005c0bc83c702821bbc43c85090012004c23b85ed0c96110c6ee854d11a6017c71583048027004c0048003002e05e4137849b0b7600947d4401780260014004800300ae005c50d80bd0076005200bc0050d2e015c00985ed0012050401380bd002d009e00281410d2e015c00985ed001e0024001816d004e11e400b80bb051e04540e2814501821edc1e4886110ce212c45d833105220cd200bc479002a01cc2208861009a38ac28481168027002411d8028800b000c01a81790072039c7eb8013006a060c00486bd0006001471e8059002e030c00a4017806a000c0028e3d00b2004c0c180090d7a05e400b801e800b004c01a818300121af4001826f08ee00142ef80c3028e01dc43588f9007a135a002c6ef006a047415c80e90026060c00486bd08ee000c3258d9511a623742ed884d10d624a41528ef1000a1684720842e807b13742458f2a806b004c0048035005200ba01ac013001208ec017c0bf00ae112400a40298012000c11982390555004e0048003002605e401c826f093616ec35e8ed9004b02d42208059002f02ec00ac47918863652009c017002a02f4009852f00ae002423c8f8f004a237411c8c40804b000c4554017802614bc00182cd00ae00242228f8f014e234c0b68e2b1c0e349407d85091cb6020a009c00900261974285802f04c5005673080168027015c0048003007e077424a8fd9088211e46ca88d311ba381c43580131d161dbc00a8c1f002e02f42f08071154e0aba00bc00302da0f7400f80790381005600181dd088200246ca88d31c0e03ec71b83168027002400182d70472099a004c0130006002433280170a460a1c00a8878802f00242978013002e1e040b982510bba0a2200bc0e7000600241894013800600240098523082e038a009c0090d0a000c39a80650036235c02d80e30a5e0b3422280130a0a1bb4245801b01ca3e7c0a688d30c421424703884b043a08840128291046607a2009c0130012194c3e581aa8027002434280030e6a019400d88d700b6038c245823505f6002c702889f017a176c00b400b846a39c2004c6850006002c2f6800902f209bc43c8013005211d422180470c9a103c24586fc8053002c0048013000621e42848653005203a415987cb02221c9c0858635007900a600580090026000c07388790a121a1400181790072048c15c826f028217b43778443008e299c07881030fc1004e00180e702f200e409182c504de1a14079849b0b76014c05a8e1103ea115c0b780cd01f20cdc35b40098016002400980158bda193401440138012002c34b81410bda003c377801b0006004c00a87f11b3e2e8a00ac00b00361bbc00785ed02821a5c0048013004e02f4342800301e61dac01a804b002a060422c845700ba1e3c2a88055172207d41d98ed2802b012c005801b0d2e016400a404b806a00243b5800b00361bbc00785ed02821a5c0098027017a193434280030466012c0c0845900a207d4769825b12aa0ecc069856b14f501462208233017a006c02c86b708e213b420788d311ba388c21a886b0426232c044818d031e2822025c00b00361bbc00785ed02821a5c0048013004e02f400180f3010a018431686550c9e012c35c84e31cf614941ec83db0419012e04284930932122c005801b0dde003c2f681410d2e00240098027017a016407380030f7e1f3c025815b02ea0bc42ce85090a05012e07380030096145c61780510b39018604284930932122c005801b0dde003c2f681410d2e00240098027017a0164073868500061adc35a847d0f7e0134284851705e230bc2ce815b00a30c047e18142806b00243b5800b00361bbc00785ed02821a5c0098027017a1a1400180f3006a11040c0845908ae014402e878f0aa2015452881f504b6034a02ec0bd04020f640698525010e1ac427b40558ed61e3c2a88a5109da1ada028c64d0dde006c1198215086a0184469893b0522103c3848471106500d6004800b00361bbc00785ed02821a5c0098027017a193402c8085091600d400a404b800615cc69282c50f1d00d61088215011a21d41184027800605b408d401380b2000c11a82fb0552004c0a7814710c221944338e071c46062445d821907fa0c0c128848b1d15004e154800302da062445c80130f5a1ed43f88ba080270ccc19681450445002600585ed0036002423a831f11c237b42158013056624b2009c5ed046a0bec75980288013002c32980e70d0a000c079807b00120acc3e582ad139e03e401385508013002c01a86530d2e006c02c8685046a0bec00480150882004a01ac0030fe20a5a004c01b00b2002c11a801501e2110417d8653028217b400780e70d0a002408b88e111aa37b4759840f08e2036435b4013803608d40a783d1028e218443288671c0e176c45d8eb30662103c3d68f448013000c0b6845901e2) (ReplayFast.packedGroup 6 0x4c6cc800d1e09002600280010d0a1cd2000c003000a004c00d802d00ae02fc00481630cca0004010808b04a2094c2458e370dad0006002800300020024003877d0576058c0168871110603840bb40018012015c00d8001001e094c48a8dfb0041003e0028013001e1994040400f801e002402b802a801f000c000800902c6006c05f8057005a0214245808b10e2176c77d80108003001400480570036000403e802110e2176c46f4009803602fc02b800f004e002422080148013000c0058005001e006400d8085008a122c37880090ef200743c8400f802600143328f4f000600640078057005a122c361802e8033000c00280e10032239c00f83091e05007e002801911ce007c220801b017e17740118477004e1a0436d84dd0d8a385a011c005002607dc00cc0050006007c2208665003602fc02b848b001a14342c280191faa23a4715825110ee23bc01785d90b8a135c44b847700e9007e00d801f000a19943428025004500be001800b003600b41728066804b006c22480248047002c002808500361bc422484750ca6008c7298ec4803f009c017401b8026002c00280030036007c003877d001e015c0c58031037a20aa018c01300160014001801f0036001c3be800f108e0fbc018802d010a122c33188711106010a00fc0050006006c0038057003e00ac78182c7010500ae001844102c600b4245800d0a1a026401588e910ee23ea00fc0030036015c0b1802d010a122c24a850d005623ec0dc88710c46007a015c0050026000c3328163005a38dc3678fc704a2386a00dc0050016000c00d805701c200b4338830f10ba21c424588e9052a019c00784450131006e001800501c2125418740199f36000a005c0050016001c00d864b006a08ec015800f0efa1aec0198473088600dc34087af003100de002803500561aec019800b000e0a640028003006a00ac35d80330886006c239800b1e5e08ec145801105521bb445787b910be24ac6c940338006001400580351e5e006c11d80070d2a00cc76d40358006002c016816300560014001800b000e1df4070828b0576005e00b88b0805700ac00d40338066227a00dc0050026002c00386651e9e00d425381810b760a2412880010c9a006c17c8059046a30a479b40358026000c002800b0cca3d3c245801b005a058c47d8871006739cc1454031800a1134020402b80621414001800b057600aa018c011001500860578002802f216c0bb400b800a005c15486ed001622ac00180e10d020f02005c003000a004c00b86ed05521994070801b0d0a016417d82a3115e39a429a800a802f00140108017006202142b488e6806300143bc80f104350086001801701c2072c0108029800a000c00980310cca3e3c4698e2b1096026402b805909160c72010c0170006001411d80e103fe234c7038021005e03a47c587228043000c0028097092a15b200bc003000a1994070801b0ca60bec010824f03f2005c14380370a120a9c14e88af1cd2375c4688621022d008600280030036016407081cb004200a4585848b1c6500a610780028043001400d823512b60ffc5db81c90492264c00680e28033004c35487ad107d005e002866b0a3e0a1a009c1e7000b000c00b80310a22197408b88e11c1a0b04002803300221bac070812e800b00a400b8005003238f2002c00300ae005c01885110cba045c4708ded0026009c16b802911d222240708021015200143ee815b02ba2e92014c0330006005c01885110cba045c4708e0d01c20b0401440338006015c00b80310a2219740e18116802f000c009801700660b1c1264033802e09bc2538013006a3cac01980d11c7900d600b80331c7a154c2848d990882129c13780131d1611343b78003004e01646ca801511aa02ec4828e470fb500ce00182c1002e004c6cc844101ae000c07080298dde03a415240178006005c220822d0025009e119823904760aaa00bc085092a000c0098477017e015c01682f30ce20a9c43288988027000c00d801300021bac00b80310a22197408b864311c1005e001801300021bac00d80271b32129c00b82dd11a621347ce40278006006c02c801300021bac1298027010a005c05f895710e2176c16e401780061a1400986670d9a1f7404280170c360004161844d1b1e39d46c440278006006c2458690802f000c33380130d0a000437582c30036005c01384a70aa61b3428487dd0e8a190c4a440278006006c02c801300021bac12980bf12ae21c400fce731f39005e00186850026000416181e5092a1f7404d80848027000c0098017003e009c04a8e6709362384706844300521da42fe8fa480530ac40014027802e004c137851a803f000c00b87c1002609bc73387f10202146c078849b052e1444222844b009e0a0c67d40198006016401882050129005e0018013002e00643b586eb003e0254288865d1bae253c1608740803f1a141378667001a1b4200cc003002e03c4220801304de006414d8027003e144404a810b11c238340cd822501d21f2a00fc4750d0a03c4220801b0cce1b5c02487dd003d009e001801701e21104009876f05621a1413780de8033000c342801304de005c07880ab0042006200fc0030f960acc2f281110ad60afa00bc003002616ec6cc844306b1004e00f80170882004c012c6a30005007e00b80130006)) (q (ReplayFast.packedGroup 2 0xc00080150be20aec00688af1bae02642458010802b004c0078009000600042538011863a0b1c7a7400d80060024000800d01c204f2007c0050cc900360088008800f001c004c003000a002c0008e3d00b2003435d824f0012038442588d31b2a3774050400d8002000c006800901c207f4014400d8002) (q (ReplayFast.packedGroup 1 0xc003800f0002001407080170019002600180010012002c0b0400780060aec004400580020014003877c801f00040018005049d000600780130012) (ReplayFast.packedGroup 0 0x12)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h10 h25 h34 h55 h76 h106 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529996 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3264,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1016 84),(R Z4735 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5484 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2475⟩,⟨⟨Z309,Z3424,Z309,Z309⟩,⟨(R u84 Z1213 84),Z4851,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5652,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u49 Z2688 49)⟩,⟨⟨Z515,Z3716,Z515,Z515⟩,⟨Z1476,Z5090,Z1476,Z1476⟩,⟨(R u109 Z2128 109),(R Z5779 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2959⟩,⟨⟨Z772,Z4224,Z772,Z772⟩,⟨Z1566,Z5329,Z1566,Z1566⟩,⟨(R u109 Z2313 109),Z5886,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3280,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u17 17),Z4770,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z1787 u33 33),Z5526,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u49 Z2495 49)⟩,⟨⟨Z335,Z3522,Z335,Z335⟩,⟨(R u25 (R Z1259 u17 17) 25),Z4873,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨(R u119 Z2019 119),Z5707,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2755⟩,⟨⟨Z558,Z3774,Z558,Z558⟩,⟨Z1510,(R Z5204 u120 120),Z1510,Z1510⟩,⟨Z2224,(R Z5807 u120 120),Z2224,Z2224⟩,Z2994⟩,⟨⟨Z792,(R Z4354 u120 120),Z792,Z792⟩,⟨Z1584,(R Z5369 u120 120),Z1584,Z1584⟩,(R u45 Z2331 45),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3312 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,Z4788,Z1109,Z1109⟩,⟨Z1818,(R Z5601 u106 106),Z1818,Z1818⟩,(R u113 Z2518 113)⟩,⟨⟨Z362,Z3606,Z362,Z362⟩,⟨(R u25 Z1357 25),(R Z4898 u120 120),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2041,Z5729,Z2041,Z2041⟩,(R u119 Z2828 119)⟩,⟨⟨(R u109 Z663 109),Z3847,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1532,Z5263,Z1532,Z1532⟩,⟨Z2244,Z5831,Z2244,Z2244⟩,Z3023⟩,⟨⟨(R Z826 u76 76),Z4516,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1601,(R Z5408 u120 120),Z1601,Z1601⟩,(R u45 Z2396 45),Z3195⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z4812,Z1167,Z1167⟩,⟨(R Z1868 u98 98),(R Z5633 u106 106),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3644,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u20 Z1408 20),(R Z5010 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2058,Z5752,Z2058,Z2058⟩,(R Z2863 u55 55)⟩,⟨⟨Z732,Z3880,Z732,Z732⟩,⟨Z1549,(R Z5288 u120 120),Z1549,Z1549⟩,⟨Z2262,(R Z5864 u120 120),Z2262,Z2262⟩,Z3048⟩,⟨⟨(R u84 Z971 84),Z4584,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1638,Z5451,Z1638,Z1638⟩,Z2454,(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3268,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1020 84),(R Z4746 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 Z1729 34),Z5500,(R u34 Z1729 34),(R u34 Z1729 34)⟩,Z2479⟩,⟨⟨Z321,Z3430,Z321,Z321⟩,⟨(R u84 Z1225 84),Z4856,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z5659 u120 120),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u113 Z2713 113)⟩,⟨⟨Z519,Z3756,Z519,Z519⟩,⟨Z1487,Z5127,Z1487,Z1487⟩,⟨Z2189,(R Z5784 u120 120),Z2189,Z2189⟩,Z2968⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨Z1570,(R Z5348 u120 120),Z1570,Z1570⟩,(R u109 Z2317 109),Z3094⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3284,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1070,Z4775,Z1070,Z1070⟩,⟨Z1796,Z5545,Z1796,Z1796⟩,(R u113 Z2506 113)⟩,⟨⟨Z343,Z3553,Z343,Z343⟩,⟨(R u25 Z1295 25),Z4878,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨(R u119 Z2023 119),Z5714,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2759⟩,⟨⟨(R Z562 u76 76),Z3813,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1520,Z5219,Z1520,Z1520⟩,⟨Z2232,(R Z5813 u120 120),Z2232,Z2232⟩,(R Z2998 u106 106)⟩,⟨⟨Z805,Z4422,Z805,Z805⟩,⟨Z1588,Z5373,Z1588,Z1588⟩,(R u109 Z2358 109),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z3316 u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1123 u70 70),(R Z4792 u106 106),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u34 Z1829 34),Z5606,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u49 Z2527 49)⟩,⟨⟨Z387,Z3612,Z387,Z387⟩,⟨Z1377,Z4902,Z1377,Z1377⟩,⟨Z2045,(R Z5739 u120 120),Z2045,Z2045⟩,(R u119 Z2832 119)⟩,⟨⟨(R Z694 u10 10),Z3852,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1536,Z5268,Z1536,Z1536⟩,⟨Z2248,Z5835,Z2248,Z2248⟩,Z3029⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4538 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5413 u120 120),Z1606,Z1606⟩,(R u109 Z2412 109),Z3201⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u119 Z1171 119),Z4829,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u109 Z1899 109),Z5640,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3651,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u84 Z1425 84),(R Z5031 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2065,(R Z5757 u120 120),Z2065,Z2065⟩,Z2893⟩,⟨⟨Z753,Z3982,Z753,Z753⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨Z2274,(R Z5869 u120 120),Z2274,Z2274⟩,Z3052⟩,⟨⟨(R u20 Z1001 20),Z4638,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1644,Z5456,Z1644,Z1644⟩,Z2458,(R u119 Z3239 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z4758,Z1025,Z1025⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),(R Z5504 u120 120),(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,Z2483⟩,⟨⟨Z325,Z3451,Z325,Z325⟩,⟨(R u25 Z1241 25),Z4860,(R u25 Z1241 25),(R u25 Z1241 25)⟩,⟨(R Z2001 u55 55),(R Z5668 u120 120),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨Z531,Z3762,Z531,Z531⟩,⟨(R Z1496 u89 89),Z5146,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2209,(R Z5792 u120 120),Z2209,Z2209⟩,Z2972⟩,⟨⟨Z782,Z4272,Z782,Z782⟩,⟨Z1575,Z5360,Z1575,Z1575⟩,(R u109 Z2321 109),Z3101⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3294,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R Z4780 u120 120),Z1075,Z1075⟩,⟨Z1800,Z5560,Z1800,Z1800⟩,(R u113 Z2510 113)⟩,⟨⟨Z348,Z3560,Z348,Z348⟩,⟨(R u74 Z1331 74),(R Z4883 u106 106),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2033,Z5720,Z2033,Z2033⟩,Z2780⟩,⟨⟨(R Z588 u10 10),Z3823,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1524,Z5241,Z1524,Z1524⟩,⟨Z2236,(R Z5820 u106 106),Z2236,Z2236⟩,Z3007⟩,⟨⟨Z812,Z4470,Z812,Z812⟩,⟨Z1593,Z5382,Z1593,Z1593⟩,(R u109 Z2365 109),Z3169⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3320,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,Z4796,Z1129,Z1129⟩,⟨Z1851,Z5619,Z1851,Z1851⟩,(R u113 Z2550 113)⟩,⟨⟨Z399,Z3620,Z399,Z399⟩,⟨(R Z1388 u89 89),(R Z4974 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2049,Z5744,Z2049,Z2049⟩,(R (R u119 Z2836 119) u120 120)⟩,⟨⟨(R u74 Z709 74),Z3856,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1541,Z5276,Z1541,Z1541⟩,⟨Z2253,(R Z5844 u106 106),Z2253,Z2253⟩,Z3033⟩,⟨⟨(R u84 Z921 84),Z4548,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1622,Z5441,Z1622,Z1622⟩,(R u109 Z2422 109),Z3205⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),Z3385,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨Z1176,Z4839,Z1176,Z1176⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,(R u20 Z2646 20)⟩,⟨⟨(R u74 Z491 74),Z3690,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1438 84),(R (R Z5052 u76 76) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2074,Z5763,Z2074,Z2074⟩,(R u113 Z2921 113)⟩,⟨⟨Z758,Z4030,Z758,Z758⟩,⟨Z1558,(R Z5308 u120 120),Z1558,Z1558⟩,⟨(R (R Z2291 u76 76) u106 106),Z5876,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3064⟩,⟨⟨(R u84 Z1008 84),Z4698,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1651,Z5462,Z1651,Z1651⟩,Z2466,(R u119 Z3246 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3276,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u17 17),Z4765,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1771,(R Z5514 u106 106),Z1771,Z1771⟩,Z2487⟩,⟨⟨Z331,Z3473,Z331,Z331⟩,⟨(R u25 Z1251 25),Z4868,(R u25 Z1251 25),(R u25 Z1251 25)⟩,⟨(R u119 Z2011 119),Z5699,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2737⟩,⟨⟨Z538,Z3767,Z538,Z538⟩,⟨Z1500,(R Z5189 u120 120),Z1500,Z1500⟩,⟨Z2220,(R Z5800 u106 106),Z2220,Z2220⟩,Z2983⟩,⟨⟨Z787,Z4328,Z787,Z787⟩,⟨Z1579,Z5365,Z1579,Z1579⟩,(R u109 Z2326 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3303,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1086 6),Z4784,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1813,Z5593,Z1813,Z1813⟩,(R u113 Z2514 113)⟩,⟨⟨Z352,Z3601,Z352,Z352⟩,⟨Z1341,(R Z4894 u120 120),Z1341,Z1341⟩,⟨Z2037,Z5724,Z2037,Z2037⟩,(R Z2784 u120 120)⟩,⟨⟨(R u109 Z653 109),Z3830,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1528,Z5249,Z1528,Z1528⟩,⟨Z2240,Z5827,Z2240,Z2240⟩,Z3018⟩,⟨⟨Z819,Z4478,Z819,Z819⟩,⟨Z1597,Z5389,Z1597,Z1597⟩,(R u45 Z2385 45),Z3176⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3325,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u119 Z1159 119),Z4802,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨Z1862,Z5626,Z1862,Z1862⟩,(R Z2574 u98 98)⟩,⟨⟨(R Z403 u70 70),Z3637,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1392,(R (R Z4987 u76 76) u120 120),Z1392,Z1392⟩,⟨Z2053,(R Z5748 u120 120),Z2053,Z2053⟩,Z2852⟩,⟨⟨(R Z721 u70 70),Z3861,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1545,Z5283,Z1545,Z1545⟩,⟨Z2257,Z5854,Z2257,Z2257⟩,Z3038⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨Z1633,(R Z5447 u106 106),Z1633,Z1633⟩,Z2435,Z3209⟩⟩,⟨⟨⟨Z300,Z3392,Z300,Z300⟩,⟨(R u20 Z1193 20),(R Z4845 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u34 (R u6 Z1943 6) 34),(R Z5648 u120 120),(R u34 (R u6 Z1943 6) 34),(R u34 (R u6 Z1943 6) 34)⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u106 106),Z3696,(R (R (R u74 Z509 74) u76 76) u106 106),(R (R (R u74 Z509 74) u76 76) u106 106)⟩,⟨Z1449,Z5073,Z1449,Z1449⟩,⟨(R Z2081 u120 120),(R Z5771 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u113 Z2933 113)⟩,⟨⟨Z767,(R Z4070 u76 76),Z767,Z767⟩,⟨Z1562,Z5318,Z1562,Z1562⟩,⟨(R u45 Z2297 45),Z5881,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3081⟩,⟨⟨(R u84 Z1012 84),(R Z4718 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1656,Z5468,Z1656,Z1656⟩,Z2470,(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3265,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1017 84),(R Z4742 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5485,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2476⟩,⟨⟨Z310,Z3425,Z310,Z310⟩,⟨(R u84 Z1214 84),(R Z4852 u106 106),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5653,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,(R u49 Z2700 49)⟩,⟨⟨Z516,Z3725,Z516,Z516⟩,⟨Z1477,Z5091,Z1477,Z1477⟩,⟨(R Z2133 u106 106),Z5780,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2962⟩,⟨⟨Z773,Z4234,Z773,Z773⟩,⟨Z1567,Z5341,Z1567,Z1567⟩,⟨(R u109 Z2314 109),Z5888,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3281,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z4772,Z1051,Z1051⟩,⟨(R Z1788 u33 33),Z5527,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u49 Z2496 49)⟩,⟨⟨Z336,Z3524,Z336,Z336⟩,⟨(R u25 (R Z1260 u17 17) 25),Z4874,(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨(R u119 Z2020 119),Z5708,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2756⟩,⟨⟨(R Z559 u76 76),Z3789,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1517,Z5205,Z1517,Z1517⟩,⟨Z2225,Z5808,Z2225,Z2225⟩,(R Z2995 u106 106)⟩,⟨⟨Z795,(R Z4356 u120 120),Z795,Z795⟩,⟨Z1585,Z5370,Z1585,Z1585⟩,(R u45 Z2332 45),(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z139,Z3313,Z139,Z139⟩,⟨Z1111,Z4789,Z1111,Z1111⟩,⟨(R u34 Z1819 34),Z5602,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u6 Z368 6),Z3608,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1360,(R Z4899 u120 120),Z1360,Z1360⟩,⟨Z2042,Z5730,Z2042,Z2042⟩,(R u119 Z2829 119)⟩,⟨⟨Z665,Z3848,Z665,Z665⟩,⟨Z1533,(R Z5264 u120 120),Z1533,Z1533⟩,⟨Z2245,(R Z5832 u120 120),Z2245,Z2245⟩,Z3024⟩,⟨⟨Z827,(R Z4528 u106 106),Z827,Z827⟩,⟨Z1602,Z5409,Z1602,Z1602⟩,(R u109 Z2409 109),Z3197⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3373,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u119 Z1168 119),(R Z4819 u106 106),(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1869,(R Z5635 u106 106),Z1869,Z1869⟩,(R u113 Z2603 113)⟩,⟨⟨(R u25 (R u1 Z423 1) 25),Z3645,(R u25 (R u1 Z423 1) 25),(R u25 (R u1 Z423 1) 25)⟩,⟨(R u20 Z1411 20),(R Z5012 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2060,Z5753,Z2060,Z2060⟩,(R Z2864 u55 55)⟩,⟨⟨Z741,Z3881,Z741,Z741⟩,⟨Z1550,Z5290,Z1550,Z1550⟩,⟨Z2263,(R Z5865 u120 120),Z2263,Z2263⟩,Z3049⟩,⟨⟨Z988,Z4588,Z988,Z988⟩,⟨Z1639,Z5452,Z1639,Z1639⟩,Z2455,(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3269,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1021 84),Z4751,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5501,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2480⟩,⟨⟨Z322,Z3432,Z322,Z322⟩,⟨(R Z1232 u120 120),Z4857,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,(R u113 Z2714 113)⟩,⟨⟨Z520,Z3758,Z520,Z520⟩,⟨Z1488,Z5138,Z1488,Z1488⟩,⟨Z2197,(R Z5785 u120 120),Z2197,Z2197⟩,Z2969⟩,⟨⟨Z777,Z4266,Z777,Z777⟩,⟨Z1572,Z5352,Z1572,Z1572⟩,(R u109 Z2318 109),Z3097⟩⟩,⟨⟨⟨Z88,Z3287,Z88,Z88⟩,⟨Z1071,(R Z4777 u106 106),Z1071,Z1071⟩,⟨Z1797,Z5549,Z1797,Z1797⟩,(R u113 Z2507 113)⟩,⟨⟨Z344,Z3555,Z344,Z344⟩,⟨(R u74 Z1326 74),(R Z4879 u120 120),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2025,Z5715,Z2025,Z2025⟩,Z2760⟩,⟨⟨Z564,Z3814,Z564,Z564⟩,⟨Z1521,Z5220,Z1521,Z1521⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,Z2999⟩,⟨⟨Z806,(R Z4442 u106 106),Z806,Z806⟩,⟨Z1589,Z5377,Z1589,Z1589⟩,(R u109 Z2359 109),Z3153⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3317,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1125 u70 70),Z4793,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z1843,Z5607,Z1843,Z1843⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z388,Z3613,Z388,Z388⟩,⟨Z1384,(R Z4932 u76 76),Z1384,Z1384⟩,⟨Z2046,Z5741,Z2046,Z2046⟩,(R u119 Z2833 119)⟩,⟨⟨(R u74 Z698 74),Z3853,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1537,Z5272,Z1537,Z1537⟩,⟨Z2249,Z5836,Z2249,Z2249⟩,Z3030⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4540 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1609,(R Z5414 u120 120),Z1609,Z1609⟩,(R u109 Z2419 109),Z3202⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u119 Z1173 119),Z4832,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R u109 Z1906 109),Z5641,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3654,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u84 Z1429 84),(R (R Z5043 u76 76) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2067,Z5758,Z2067,Z2067⟩,(R u49 Z2895 49)⟩,⟨⟨Z755,Z3984,Z755,Z755⟩,⟨Z1554,Z5305,Z1554,Z1554⟩,⟨Z2276,(R Z5870 u120 120),Z2276,Z2276⟩,Z3053⟩,⟨⟨(R u20 Z1002 20),Z4640,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,Z2459,(R u119 Z3242 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3273,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z4759,Z1027,Z1027⟩,⟨(R u34 (R (R Z1737 u2 2) u33 33) 34),(R Z5505 u120 120),(R u34 (R (R Z1737 u2 2) u33 33) 34),(R u34 (R (R Z1737 u2 2) u33 33) 34)⟩,Z2484⟩,⟨⟨Z326,Z3469,Z326,Z326⟩,⟨(R u25 Z1242 25),Z4863,(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨(R u119 Z2006 119),Z5682,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2725 113)⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,⟨Z1497,Z5147,Z1497,Z1497⟩,⟨Z2212,Z5793,Z2212,Z2212⟩,Z2973⟩,⟨⟨Z783,Z4274,Z783,Z783⟩,⟨Z1576,Z5361,Z1576,Z1576⟩,(R u109 Z2322 109),Z3102⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z4781,Z1076,Z1076⟩,⟨Z1808,Z5561,Z1808,Z1808⟩,(R u113 Z2511 113)⟩,⟨⟨Z349,Z3561,Z349,Z349⟩,⟨(R u74 Z1333 74),Z4889,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2034,(R Z5721 u120 120),Z2034,Z2034⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z589 u10 10),Z3826,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1525,Z5242,Z1525,Z1525⟩,⟨Z2237,Z5823,Z2237,Z2237⟩,Z3009⟩,⟨⟨Z813,Z4472,Z813,Z813⟩,⟨Z1594,Z5385,Z1594,Z1594⟩,(R Z2381 u106 106),Z3170⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3321,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1143,Z4797,Z1143,Z1143⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z400 u70 70),Z3632,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1389 u89 89),(R Z4982 u76 76),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2050,Z5745,Z2050,Z2050⟩,(R (R u119 Z2837 119) u120 120)⟩,⟨⟨(R u74 Z710 74),Z3857,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1542,Z5280,Z1542,Z1542⟩,⟨Z2254,(R (R Z5847 u106 106) u120 120),Z2254,Z2254⟩,Z3034⟩,⟨⟨(R u84 Z922 84),Z4550,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1629,Z5443,Z1629,Z1629⟩,(R u109 Z2423 109),Z3206⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z3386,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨(R u20 Z1187 20),Z4840,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u34 Z1936 34),Z5645,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u20 Z2647 20)⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3691,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R Z1443 u76 76),Z5058,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2077 u120 120),(R Z5764 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u113 Z2924 113)⟩,⟨⟨Z761,Z4032,Z761,Z761⟩,⟨Z1559,(R Z5309 u120 120),Z1559,Z1559⟩,⟨(R (R Z2292 u76 76) u106 106),Z5877,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3077⟩,⟨⟨(R u84 Z1009 84),Z4702,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1653,Z5463,Z1653,Z1653⟩,Z2467,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3277,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1045 u17 17),Z4766,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1773,Z5515,Z1773,Z1773⟩,(R u49 Z2490 49)⟩,⟨⟨Z332,Z3517,Z332,Z332⟩,⟨(R u25 Z1254 25),(R Z4869 u106 106),(R u25 Z1254 25),(R u25 Z1254 25)⟩,⟨(R u119 Z2013 119),Z5700,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2748⟩,⟨⟨Z555,Z3769,Z555,Z555⟩,⟨Z1505,Z5193,Z1505,Z1505⟩,⟨Z2221,Z5802,Z2221,Z2221⟩,Z2985⟩,⟨⟨Z788,Z4334,Z788,Z788⟩,⟨Z1580,(R Z5366 u106 106),Z1580,Z1580⟩,(R u109 Z2327 109),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u6 Z1096 6),Z4785,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1814,(R Z5594 u120 120),Z1814,Z1814⟩,(R u113 Z2515 113)⟩,⟨⟨Z353,Z3602,Z353,Z353⟩,⟨(R u25 Z1353 25),Z4895,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2038,Z5726,Z2038,Z2038⟩,Z2785⟩,⟨⟨(R u109 Z654 109),Z3842,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1529,(R Z5254 u120 120),Z1529,Z1529⟩,⟨Z2241,(R Z5828 u120 120),Z2241,Z2241⟩,Z3020⟩,⟨⟨Z823,Z4494,Z823,Z823⟩,⟨Z1598,Z5392,Z1598,Z1598⟩,(R u45 Z2386 45),Z3189⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3326,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u119 Z1164 119),Z4808,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R Z1865 u98 98),Z5627,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2575⟩,⟨⟨Z404,Z3639,Z404,Z404⟩,⟨(R Z1393 u89 89),(R Z4989 u76 76),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2054,(R Z5749 u120 120),Z2054,Z2054⟩,Z2854⟩,⟨⟨Z724,Z3863,Z724,Z724⟩,⟨Z1546,Z5284,Z1546,Z1546⟩,⟨Z2258,(R Z5858 u120 120),Z2258,Z2258⟩,Z3044⟩,⟨⟨(R u84 Z967 84),Z4570,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1634,Z5448,Z1634,Z1634⟩,Z2440,Z3210⟩⟩,⟨⟨⟨Z303,Z3395,Z303,Z303⟩,⟨(R u20 Z1200 20),Z4846,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1953,(R Z5649 u120 120),Z1953,Z1953⟩,(R u84 Z2674 84)⟩,⟨⟨(R (R (R u74 Z511 74) u76 76) u106 106),Z3707,(R (R (R u74 Z511 74) u76 76) u106 106),(R (R (R u74 Z511 74) u76 76) u106 106)⟩,⟨(R u25 Z1452 25),Z5077,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨(R Z2082 u120 120),Z5774,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z2946⟩,⟨⟨Z768,(R Z4080 u76 76),Z768,Z768⟩,⟨Z1563,Z5319,Z1563,Z1563⟩,⟨(R u45 Z2299 45),Z5883,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3082⟩,⟨⟨(R u84 Z1013 84),(R Z4720 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1657,(R Z5477 u120 120),Z1657,Z1657⟩,Z2472,(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),(R (R Z4744 u76 76) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 Z1723 34),Z5494,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2477⟩,⟨⟨Z316,Z3427,Z316,Z316⟩,⟨(R u84 Z1219 84),Z4854,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1974 u70 70),(R Z5656 u106 106),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z517,Z3726,Z517,Z517⟩,⟨Z1481,Z5101,Z1481,Z1481⟩,⟨(R u34 Z2150 34),Z5782,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2965⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨Z1568,Z5343,Z1568,Z1568⟩,⟨(R u109 Z2315 109),Z5889,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3282,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,Z4773,Z1052,Z1052⟩,⟨(R Z1789 u33 33),Z5540,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2499 49)⟩,⟨⟨Z340,Z3525,Z340,Z340⟩,⟨(R u25 (R Z1261 u17 17) 25),Z4875,(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨Z2021,Z5712,Z2021,Z2021⟩,Z2757⟩,⟨⟨(R Z560 u76 76),Z3810,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1518,Z5211,Z1518,Z1518⟩,⟨Z2230,(R Z5811 u120 120),Z2230,Z2230⟩,(R Z2996 u106 106)⟩,⟨⟨Z796,Z4380,Z796,Z796⟩,⟨Z1586,Z5371,Z1586,Z1586⟩,(R u45 Z2335 45),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3314 u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1117,Z4790,Z1117,Z1117⟩,⟨(R u34 Z1820 34),Z5603,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u113 Z2521 113)⟩,⟨⟨Z378,Z3609,Z378,Z378⟩,⟨Z1373,(R Z4900 u120 120),Z1373,Z1373⟩,⟨Z2043,Z5731,Z2043,Z2043⟩,(R u119 Z2830 119)⟩,⟨⟨Z671,Z3849,Z671,Z671⟩,⟨Z1534,Z5265,Z1534,Z1534⟩,⟨Z2246,(R Z5833 u120 120),Z2246,Z2246⟩,Z3025⟩,⟨⟨(R Z828 u76 76),Z4534,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1603,Z5410,Z1603,Z1603⟩,(R u109 Z2410 109),Z3198⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3375,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1169,Z4820,Z1169,Z1169⟩,⟨(R Z1870 u98 98),Z5638,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R u25 (R u1 Z426 1) 25),Z3647,(R u25 (R u1 Z426 1) 25),(R u25 (R u1 Z426 1) 25)⟩,⟨(R u20 Z1414 20),(R Z5028 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2061,(R Z5754 u106 106),Z2061,Z2061⟩,(R Z2865 u55 55)⟩,⟨⟨Z751,Z3884,Z751,Z751⟩,⟨Z1551,(R Z5299 u120 120),Z1551,Z1551⟩,⟨Z2267,Z5867,Z2267,Z2267⟩,Z3050⟩,⟨⟨(R u20 Z993 20),Z4630,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1640,Z5454,Z1640,Z1640⟩,Z2456,(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1022 84),Z4752,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5502,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,Z2481⟩,⟨⟨Z323,Z3434,Z323,Z323⟩,⟨(R u25 Z1236 25),Z4858,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1984,Z5661,Z1984,Z1984⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z522,Z3760,Z522,Z522⟩,⟨(R Z1494 u89 89),Z5143,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨Z2198,Z5786,Z2198,Z2198⟩,Z2970⟩,⟨⟨Z778,Z4268,Z778,Z778⟩,⟨Z1573,Z5358,Z1573,Z1573⟩,(R u109 Z2319 109),Z3099⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3291,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1072,Z4778,Z1072,Z1072⟩,⟨Z1798,Z5550,Z1798,Z1798⟩,(R u113 Z2508 113)⟩,⟨⟨Z346,Z3557,Z346,Z346⟩,⟨Z1327,Z4880,Z1327,Z1327⟩,⟨Z2030,Z5716,Z2030,Z2030⟩,Z2777⟩,⟨⟨Z572,Z3816,Z572,Z572⟩,⟨Z1522,Z5238,Z1522,Z1522⟩,⟨Z2234,Z5815,Z2234,Z2234⟩,Z3005⟩,⟨⟨Z807,Z4446,Z807,Z807⟩,⟨Z1590,(R Z5378 u120 120),Z1590,Z1590⟩,(R u109 Z2363 109),Z3158⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3318,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1127 u70 70),Z4794,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z1849,Z5612,Z1849,Z1849⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z389,Z3614,Z389,Z389⟩,⟨Z1386,(R Z4941 u76 76),Z1386,Z1386⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,(R (R u119 Z2834 119) u120 120)⟩,⟨⟨Z700,Z3854,Z700,Z700⟩,⟨Z1538,(R Z5273 u120 120),Z1538,Z1538⟩,⟨Z2251,Z5837,Z2251,Z2251⟩,Z3031⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4544,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5437,Z1610,Z1610⟩,(R u109 Z2420 109),Z3203⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u119 Z1174 119),Z4833,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u109 Z1912 109),Z5642,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z443 65),Z3680,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1431 84),(R (R Z5047 u76 76) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2069,Z5759,Z2069,Z2069⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z756,Z3990,Z756,Z756⟩,⟨Z1555,Z5306,Z1555,Z1555⟩,⟨Z2285,(R Z5871 u120 120),Z2285,Z2285⟩,Z3055⟩,⟨⟨(R u20 Z1004 20),(R Z4694 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1646,(R Z5460 u120 120),Z1646,Z1646⟩,Z2460,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z4761 u106 106),Z1032,Z1032⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,Z2485⟩,⟨⟨Z329,Z3470,Z329,Z329⟩,⟨(R u25 Z1245 25),(R Z4864 u120 120),(R u25 Z1245 25),(R u25 Z1245 25)⟩,⟨(R u119 Z2009 119),(R Z5683 u120 120),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2734⟩,⟨⟨Z534,Z3764,Z534,Z534⟩,⟨(R Z1498 u89 89),Z5163,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2218,Z5794,Z2218,Z2218⟩,Z2976⟩,⟨⟨Z784,Z4322,Z784,Z784⟩,⟨Z1577,Z5363,Z1577,Z1577⟩,(R u109 Z2323 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3297,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u6 Z1084 6),Z4782,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1809,(R Z5573 u120 120),Z1809,Z1809⟩,(R u113 Z2512 113)⟩,⟨⟨Z350,Z3598,Z350,Z350⟩,⟨(R u74 Z1334 74),(R Z4890 u120 120),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2035,Z5722,Z2035,Z2035⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z591 u10 10),Z3828,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1526,(R Z5243 u120 120),Z1526,Z1526⟩,⟨Z2238,(R Z5824 u120 120),Z2238,Z2238⟩,Z3015⟩,⟨⟨Z817,Z4474,Z817,Z817⟩,⟨Z1595,(R Z5386 u120 120),Z1595,Z1595⟩,(R u45 Z2383 45),Z3171⟩⟩,⟨⟨⟨Z194,Z3323,Z194,Z194⟩,⟨(R Z1154 u55 55),Z4798,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1853,Z5622,Z1853,Z1853⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z401 u70 70),Z3633,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1390 u89 89),(R Z4985 u76 76),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2051,Z5746,Z2051,Z2051⟩,(R (R u119 Z2838 119) u120 120)⟩,⟨⟨Z713,Z3858,Z713,Z713⟩,⟨Z1543,(R Z5281 u120 120),Z1543,Z1543⟩,⟨Z2255,(R (R Z5848 u106 106) u120 120),Z2255,Z2255⟩,Z3035⟩,⟨⟨(R u84 Z923 84),Z4552,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1630,Z5444,Z1630,Z1630⟩,(R u109 Z2424 109),Z3207⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z3388,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨(R u20 Z1188 20),Z4843,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u34 (R u6 Z1937 6) 34),Z5646,(R u34 (R u6 Z1937 6) 34),(R u34 (R u6 Z1937 6) 34)⟩,(R u84 Z2664 84)⟩,⟨⟨(R (R (R u74 Z507 74) u76 76) u106 106),Z3692,(R (R (R u74 Z507 74) u76 76) u106 106),(R (R (R u74 Z507 74) u76 76) u106 106)⟩,⟨Z1447,Z5062,Z1447,Z1447⟩,⟨(R Z2079 u120 120),Z5765,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨Z762,(R Z4034 u120 120),Z762,Z762⟩,⟨Z1560,Z5315,Z1560,Z1560⟩,⟨(R Z2293 u76 76),Z5878,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3078⟩,⟨⟨(R u84 Z1010 84),Z4706,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1654,Z5464,Z1654,Z1654⟩,Z2468,(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u17 17),Z4768,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1782,Z5516,Z1782,Z1782⟩,(R u49 Z2491 49)⟩,⟨⟨Z333,Z3519,Z333,Z333⟩,⟨(R u25 (R Z1256 u17 17) 25),Z4871,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨(R u119 Z2015 119),(R Z5703 u120 120),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2749⟩,⟨⟨Z556,Z3771,Z556,Z556⟩,⟨Z1506,Z5197,Z1506,Z1506⟩,⟨Z2222,(R Z5803 u120 120),Z2222,Z2222⟩,Z2990⟩,⟨⟨Z789,Z4350,Z789,Z789⟩,⟨Z1582,Z5367,Z1582,Z1582⟩,(R u109 Z2328 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3309,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1104,Z4786,Z1104,Z1104⟩,⟨Z1815,Z5595,Z1815,Z1815⟩,(R u113 Z2516 113)⟩,⟨⟨(R u6 Z355 6),Z3603,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨(R u25 Z1354 25),Z4896,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2039,Z5727,Z2039,Z2039⟩,(R Z2786 u120 120)⟩,⟨⟨(R u109 Z659 109),Z3843,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1530,Z5259,Z1530,Z1530⟩,⟨Z2242,Z5829,Z2242,Z2242⟩,Z3021⟩,⟨⟨(R Z824 u76 76),(R Z4498 u120 120),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1599,(R Z5393 u120 120),Z1599,Z1599⟩,(R u45 Z2393 45),Z3191⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3327,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1165 119),(R Z4809 u120 120),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1866 u98 98),(R Z5628 u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z405 u70 70),Z3641,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u20 Z1399 20),(R Z4990 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2056,Z5750,Z2056,Z2056⟩,(R Z2861 u55 55)⟩,⟨⟨Z729,Z3866,Z729,Z729⟩,⟨Z1547,Z5286,Z1547,Z1547⟩,⟨Z2260,(R Z5859 u120 120),Z2260,Z2260⟩,Z3046⟩,⟨⟨(R u84 Z968 84),Z4572,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1635,Z5449,Z1635,Z1635⟩,Z2452,Z3211⟩⟩,⟨⟨⟨Z304,Z3399,Z304,Z304⟩,⟨(R u20 Z1201 20),Z4849,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1964,Z5650,Z1964,Z1964⟩,(R Z2675 u120 120)⟩,⟨⟨Z512,Z3710,Z512,Z512⟩,⟨(R u25 Z1458 25),Z5078,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R u45 Z2084 45),(R Z5775 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2952⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,⟨Z1564,(R Z5323 u120 120),Z1564,Z1564⟩,⟨(R u45 Z2300 45),Z5884,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3084⟩,⟨⟨(R u84 Z1014 84),(R Z4733 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1658,Z5480,Z1658,Z1658⟩,Z2473,(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3267,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u84 Z1019 84),(R Z4745 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 Z1724 34),(R Z5499 u120 120),(R u34 Z1724 34),(R u34 Z1724 34)⟩,Z2478⟩,⟨⟨Z320,Z3428,Z320,Z320⟩,⟨(R u84 Z1220 84),(R Z4855 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5658,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,(R u113 Z2712 113)⟩,⟨⟨Z518,Z3733,Z518,Z518⟩,⟨Z1482,Z5113,Z1482,Z1482⟩,⟨(R Z2159 u10 10),(R Z5783 u120 120),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2967⟩,⟨⟨Z775,Z4250,Z775,Z775⟩,⟨Z1569,Z5346,Z1569,Z1569⟩,⟨(R u109 Z2316 109),Z5890,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3283,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1063,Z4774,Z1063,Z1063⟩,⟨(R Z1791 u33 33),Z5542,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z341,Z3536,Z341,Z341⟩,⟨Z1288,Z4877,Z1288,Z1288⟩,⟨(R u119 Z2022 119),(R Z5713 u120 120),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2758⟩,⟨⟨(R Z561 u76 76),Z3811,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1519,(R Z5218 u120 120),Z1519,Z1519⟩,⟨Z2231,(R Z5812 u120 120),Z2231,Z2231⟩,(R Z2997 u106 106)⟩,⟨⟨Z801,Z4384,Z801,Z801⟩,⟨Z1587,Z5372,Z1587,Z1587⟩,(R u109 Z2357 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3315 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1120,Z4791,Z1120,Z1120⟩,⟨Z1823,Z5605,Z1823,Z1823⟩,Z2522⟩,⟨⟨Z386,Z3610,Z386,Z386⟩,⟨Z1374,Z4901,Z1374,Z1374⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,(R u119 Z2831 119)⟩,⟨⟨(R u6 Z685 6),Z3850,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨Z2247,(R Z5834 u120 120),Z2247,Z2247⟩,Z3026⟩,⟨⟨(R Z829 u76 76),Z4536,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1604,Z5411,Z1604,Z1604⟩,(R u109 Z2411 109),Z3199⟩⟩,⟨⟨⟨(R u6 Z251 6),Z3376,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R u119 Z1170 119),Z4824,(R u119 Z1170 119),(R u119 Z1170 119)⟩,⟨(R u45 Z1873 45),(R Z5639 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3649,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1422 84),(R Z5030 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2063,Z5756,Z2063,Z2063⟩,Z2866⟩,⟨⟨Z752,Z3887,Z752,Z752⟩,⟨Z1552,(R Z5303 u120 120),Z1552,Z1552⟩,⟨Z2273,Z5868,Z2273,Z2273⟩,Z3051⟩,⟨⟨(R u20 Z1000 20),Z4632,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1642,Z5455,Z1642,Z1642⟩,Z2457,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3271,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z4756,Z1023,Z1023⟩,⟨(R u34 (R (R Z1735 u2 2) u33 33) 34),(R Z5503 u120 120),(R u34 (R (R Z1735 u2 2) u33 33) 34),(R u34 (R (R Z1735 u2 2) u33 33) 34)⟩,Z2482⟩,⟨⟨Z324,Z3439,Z324,Z324⟩,⟨(R u25 Z1238 25),Z4859,(R u25 Z1238 25),(R u25 Z1238 25)⟩,⟨Z1995,Z5667,Z1995,Z1995⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z528,Z3761,Z528,Z528⟩,⟨(R Z1495 u89 89),(R Z5144 u120 120),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2199,Z5787,Z2199,Z2199⟩,Z2971⟩,⟨⟨Z781,Z4270,Z781,Z781⟩,⟨Z1574,(R Z5359 u120 120),Z1574,Z1574⟩,(R u109 Z2320 109),Z3100⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3293,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1074,Z4779,Z1074,Z1074⟩,⟨Z1799,(R Z5552 u106 106),Z1799,Z1799⟩,(R u113 Z2509 113)⟩,⟨⟨Z347,Z3559,Z347,Z347⟩,⟨(R u74 Z1330 74),Z4881,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2032,Z5717,Z2032,Z2032⟩,Z2779⟩,⟨⟨(R Z587 u10 10),Z3817,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1523,Z5239,Z1523,Z1523⟩,⟨Z2235,(R Z5817 u106 106),Z2235,Z2235⟩,Z3006⟩,⟨⟨Z811,Z4450,Z811,Z811⟩,⟨Z1591,Z5379,Z1591,Z1591⟩,(R u109 Z2364 109),Z3159⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3319,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1128 u70 70),(R Z4795 u120 120),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1850,(R Z5618 u106 106),Z1850,Z1850⟩,(R u113 Z2549 113)⟩,⟨⟨Z397,Z3618,Z397,Z397⟩,⟨Z1387,(R Z4973 u76 76),Z1387,Z1387⟩,⟨Z2048,(R Z5743 u120 120),Z2048,Z2048⟩,(R (R u119 Z2835 119) u120 120)⟩,⟨⟨(R u74 Z703 74),Z3855,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,Z5275,Z1539,Z1539⟩,⟨Z2252,(R (R Z5839 u106 106) u120 120),Z2252,Z2252⟩,Z3032⟩,⟨⟨(R u84 Z920 84),Z4546,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1616,Z5438,Z1616,Z1616⟩,(R u109 Z2421 109),Z3204⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3384,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨(R u119 Z1175 119),Z4838,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1920,(R Z5643 u120 120),Z1920,Z1920⟩,(R u20 Z2641 20)⟩,⟨⟨(R u65 Z447 65),Z3689,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1435 84),(R Z5050 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2071,Z5760,Z2071,Z2071⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z757,Z4008,Z757,Z757⟩,⟨Z1556,(R Z5307 u120 120),Z1556,Z1556⟩,⟨(R (R Z2290 u76 76) u106 106),Z5874,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3058⟩,⟨⟨(R u84 Z1007 84),(R Z4696 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1648,Z5461,Z1648,Z1648⟩,Z2461,(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3275,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z4763,Z1038,Z1038⟩,⟨Z1770,Z5507,Z1770,Z1770⟩,Z2486⟩,⟨⟨Z330,Z3472,Z330,Z330⟩,⟨(R u25 Z1247 25),Z4867,(R u25 Z1247 25),(R u25 Z1247 25)⟩,⟨Z2010,(R Z5698 u120 120),Z2010,Z2010⟩,Z2736⟩,⟨⟨Z536,Z3765,Z536,Z536⟩,⟨(R Z1499 u89 89),Z5186,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2219,(R Z5799 u106 106),Z2219,Z2219⟩,Z2979⟩,⟨⟨Z785,Z4326,Z785,Z785⟩,⟨Z1578,Z5364,Z1578,Z1578⟩,(R u109 Z2325 109),Z3104⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3302,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,Z4783,Z1085,Z1085⟩,⟨Z1812,Z5578,Z1812,Z1812⟩,(R u113 Z2513 113)⟩,⟨⟨Z351,Z3599,Z351,Z351⟩,⟨(R Z1336 u89 89),Z4892,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z2036,Z5723,Z2036,Z2036⟩,(R Z2783 u120 120)⟩,⟨⟨(R u109 Z648 109),Z3829,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1527,Z5244,Z1527,Z1527⟩,⟨Z2239,Z5826,Z2239,Z2239⟩,Z3016⟩,⟨⟨Z818,Z4476,Z818,Z818⟩,⟨Z1596,Z5388,Z1596,Z1596⟩,(R u45 Z2384 45),Z3173⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3324,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1158,Z4801,Z1158,Z1158⟩,⟨Z1861,Z5623,Z1861,Z1861⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z402 u70 70),Z3635,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1391 u89 89),(R Z4986 u76 76),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2052,(R Z5747 u120 120),Z2052,Z2052⟩,(R u119 Z2839 119)⟩,⟨⟨(R u74 Z716 74),Z3860,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1544,Z5282,Z1544,Z1544⟩,⟨Z2256,(R Z5853 u120 120),Z2256,Z2256⟩,Z3037⟩,⟨⟨(R u84 Z924 84),Z4554,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1631,Z5445,Z1631,Z1631⟩,Z2433,Z3208⟩⟩,⟨⟨⟨(R u6 (R Z273 u2 2) 6),Z3390,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨(R u20 Z1189 20),Z4844,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u6 Z1940 6),(R Z5647 u120 120),(R u6 Z1940 6),(R u6 Z1940 6)⟩,(R u84 Z2669 84)⟩,⟨⟨(R (R (R u74 Z508 74) u76 76) u106 106),Z3694,(R (R (R u74 Z508 74) u76 76) u106 106),(R (R (R u74 Z508 74) u76 76) u106 106)⟩,⟨(R u25 Z1448 25),Z5072,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨(R Z2080 u120 120),Z5766,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u113 Z2930 113)⟩,⟨⟨Z764,(R Z4036 u120 120),Z764,Z764⟩,⟨Z1561,Z5316,Z1561,Z1561⟩,⟨(R (R Z2294 u76 76) u106 106),Z5880,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3079⟩,⟨⟨(R u84 Z1011 84),Z4708,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1655,Z5467,Z1655,Z1655⟩,Z2469,(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3279,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1048 u17 17),Z4769,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1786 u33 33),Z5522,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u49 Z2492 49)⟩,⟨⟨Z334,Z3521,Z334,Z334⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z4872 u120 120),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2016,(R Z5704 u120 120),Z2016,Z2016⟩,Z2750⟩,⟨⟨Z557,Z3773,Z557,Z557⟩,⟨Z1509,Z5199,Z1509,Z1509⟩,⟨Z2223,Z5806,Z2223,Z2223⟩,(R Z2993 u106 106)⟩,⟨⟨Z790,Z4352,Z790,Z790⟩,⟨Z1583,Z5368,Z1583,Z1583⟩,(R u45 Z2330 45),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3311 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1106,Z4787,Z1106,Z1106⟩,⟨Z1817,Z5597,Z1817,Z1817⟩,(R u113 Z2517 113)⟩,⟨⟨(R u6 Z357 6),Z3604,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u25 Z1355 25),Z4897,(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨Z2040,(R Z5728 u120 120),Z2040,Z2040⟩,(R u119 Z2827 119)⟩,⟨⟨(R u109 Z660 109),Z3845,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1531,Z5260,Z1531,Z1531⟩,⟨Z2243,Z5830,Z2243,Z2243⟩,Z3022⟩,⟨⟨(R Z825 u76 76),Z4514,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1600,Z5395,Z1600,Z1600⟩,(R u45 Z2394 45),Z3193⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1166,Z4810,Z1166,Z1166⟩,⟨(R Z1867 u98 98),(R Z5632 u106 106),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2600 u55 55)⟩,⟨⟨Z406,Z3642,Z406,Z406⟩,⟨(R u20 Z1402 20),(R Z5007 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2057,Z5751,Z2057,Z2057⟩,(R Z2862 u55 55)⟩,⟨⟨Z730,Z3868,Z730,Z730⟩,⟨Z1548,Z5287,Z1548,Z1548⟩,⟨Z2261,(R Z5863 u120 120),Z2261,Z2261⟩,Z3047⟩,⟨⟨(R u84 Z970 84),Z4580,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1636,(R Z5450 u120 120),Z1636,Z1636⟩,Z2453,Z3218⟩⟩,⟨⟨⟨Z308,Z3422,Z308,Z308⟩,⟨(R u84 Z1209 84),Z4850,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1971 u98 98),Z5651,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2681⟩,⟨⟨Z513,Z3713,Z513,Z513⟩,⟨Z1475,Z5087,Z1475,Z1475⟩,⟨(R u109 Z2121 109),Z5776,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2958⟩,⟨⟨Z771,Z4216,Z771,Z771⟩,⟨Z1565,Z5325,Z1565,Z1565⟩,⟨(R u45 Z2312 45),Z5885,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3085⟩,⟨⟨(R u84 Z1015 84),(R Z4734 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5483,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2474,Z3260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529996 ok529996)
