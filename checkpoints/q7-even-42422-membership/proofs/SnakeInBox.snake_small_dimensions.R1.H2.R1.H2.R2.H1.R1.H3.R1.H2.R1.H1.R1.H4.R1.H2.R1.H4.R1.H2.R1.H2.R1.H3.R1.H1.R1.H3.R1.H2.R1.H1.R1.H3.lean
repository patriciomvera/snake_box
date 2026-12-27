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
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226445088cb11f23bac15b8d770e923af47648ee3004a00ac35e86bf1c4635e2780c3f70e5e360c255868312ea3c0c6b980e11e0a0af47804f05930a24ec3aa87570f5e1fc4448861f0a253c0e35484ed05163a8c38986bd0db53c0677d83f712ea22ac0188d83095603847258eff12d622644658eeb1aee3af408d4eff8e5e1a0c0038d951c8a1af46bc81f70506091477ec24d0dc13bee397800506160c5415d8d7911fa3be672288a912e5392e3f88e4b06ff0dfc0b7824d012d3bde40487649deb35e40fb82469de70af408d4ef1859220343b44e018d061b5c3fd8d7b0db609343f88007000a0b4c3978d951afa25bc1fb88a11cda0e0c47c8e009ddf1ccc3dd87a49ddb054c20c800500023bac09b8d730a96014c2324eeb800a00040a98ee9830204c22cec59d0ead3b9e391822e9dcb0af43aa4ee38e5e1a0c00380050cce25bc45088f9056e0aec15e874d06161b7c126837c9dc3014c6b94edb8d5200140008edd1ae6060476d813112763b7e4d288c89dbb106402984ed08cd3b6e07185129db317b43244ed78ff23b5612886de9da714643894ed182a618a42d54ecf803e044a766c5450d0e108a765c72d0f661dfa764c6831156261475e8d9a9d8f39147534ec5800a00040a9818102e204cc6fac0971bea2322761c7650f5e3b0639887849c231cb47084ebf8062001408d82bd0e620ada75ec16f02ee025c12a8d7a9d4709341298d7903ee01dc7514e498db61b7434086830fe21fe46c48d7b0e66392275dc0051ba903660fb86f50dca091a06bc0d7003a036275cc95b11653ade1298eb09d6b00140008153030604ca759c30d1ca13ac635f800304723abe36d8ead91ce26944ba4eab8942127c3894ea985a604ea753c2851af13a960128079022605e42644ea38d9a091a750c46f0c4a142a74fcb2f0f222c9274ec6cd1af13a6e73080aa9d331894284453f8a7e044a23ac41708ea10ca74bcd871d2b1b0c33f4e939ba225aa748c9a5125525064c089409c8b001c3418e449d1f37a42854e8d8212041c2f24e8b9bbe233a3dfc7bf1b093a260568e8792763a164d288b69d0726944a84e81907a35f273fc68f1b0d39c620b84750aca119202bc41700ae39c273ec4170d2610e22bac5751b010536082814c9cf71ae428f84969cf322ec73bc997125d39d61eb8e7382fe04ca738c47308c539be15f87509cdb1a0c7344e6b8e42360a734c6db0dae09343f883869ccf00940894e65857a0442731c3111ca1393e20b872b0e5e393a730c8bb1cbf265c4664e5d9152234a727ce4f1b11396e3d68d8a9ca3001472843db85ba0fe41ed44e389c6360272cc68b0d2e08ba720c4171c81395e1ef834e9cab26944c24e53882e04242a14e518e5e3862727c6930cfd393615e82b69c971fc43fa838107ee3632724c2c90ed936563418d949c4b1a8c71245258a4a360a723c4170dba12ac21c433f8e5a1c4c412883d1b1a1ec43fb877f10ca195419f87509c8b1afc3334e43899e02aa720c5530aa236046c28475086d38fe39686831c7b22644b586669c771a6c354844b1b0138e60028731057538de15d8e35919638ce4d388f49c63105c2a585510aa636146c0847508bd38be45288d09c57362c35188491c5538b6018811a9c571eb433b87129c5322ac713c9a511cd379e1888de6917f229445f4e2590921c4a711c2830495097612e8d788d8f1b1c6bc4e218dce19fa70fc0e10129387618682b49c1f19641868e0e9c370b6409d4e19857e0ae270bc2a101f138564748e13934e22e2708c7b30f09383e0818dd49c1b11bc268844a8d8f008400e86c69c17010405680a909a2061c704cd8100ae35d2027c04f1ae9381e31287b50b5138161248d789c07269c4744e01857a0c2c15c4dff8cb20c4415c4dfd8cae09c4187823c9bf70c2c6e44df987fa35da3e1c7c31b1537de0bf80aa809f013c6b948a79152229a6fac9a5115537ce0b78de49be3112c6f7c5091bd337a44954ded855203e26f5c8931bd3269449d43b783260edc0f74de7849e08ea6f2c01f0026044a6f1c7891bc326646efc981126137761238d789bb70f6c6be4dd98eca362202ac0551ae91b1e36382469baf35d46be8d77032607ba322c6451aed375616982ba9ba723a46e8c9a71259373e07080ac9b9b01c411d4dcb87c61fdc1a74dc9849635e26e3c469099e152c21e8d810832014c2304dc5806a368c25a8dc39252026445ac8a9116937061698d7c9b7f191c20181f09b7b095404c47278e4e361a6ddc7f10dbd36e6399868d0cfd36de12f8da31b0d36d63638d869b670024006813a816301dc6d382850a6e02c209cc30b057504d609a800b02711e0e3c1865f0f0d36c620b8433086e17cc3478820901f361c4078d7a9b5f1a4c20b803d086d36b634e84d1008a112a6d5c417007a10e26d4c46908e612046c08d85082a1a74022854d0899369e029841909da1a942314da58d361a746c084ed0832014c2314da3806a104c25a8685084d36866c084751b09367e32a865d0dbd367632c86610dbd366e3a882bd007a04626ccc72d0f6615443c14d9788261a1c2a284b10845365639786669b2707dc18d807b04913646234847308f635fc6c285450851112e20a844a8163014c26e80d48137013c077819101a5025e04b8003013502be05780090161363e34284af0dad) (ReplayFast.packedGroup 6 0x15443da833d1b123c946bd82c90e6200d43c28d7f132236bc716889508d205dc7224f258f6a15446c18d870c4a00143fc87310f0a26444c98895113226dc47a886d056e0cc471c4f1d859238b2741cd851b1a362c3da8d1f1966358435c83010fb139164a88ed11aed25ae74188c8867b1ed43968e110d061fd44c88993112a22644ba8985136e25ac37086d70ea221b4722824d0d7a0cf46bc8d7b03ee0c5414182448b27361c6c28d83073e36343128593006a35fc79287331b5e1a4c23b8f21099217b42f9876d059235ec3fc8f1d1ac53c86250849f1e413c966c68d831b0e36143128d890f6e1fd47938f250ade3b6465e87971ad93c9e2f984c90bbe2062792cd851b1a36243db8cb71ace0b74791c6b70fb53c8671282790e513c763998cbd0f2e1d92770c67f0f2e286a2c9c6a9073e36346c18d871b0a189420c80310956152c01a8d7f0b2635ec3fc8f1d04aa36246d7869308d2391c4bb8899127a3a6428984cf01c23b842334e478dc2195c72345938a961aa401a8d7f0832164c39982c90d261db42f984c90942127c78fc67f1df700842334593873e361c6c48efb0a9636243978d8d1b0e1fd46c287b70d0600d46bf8d830c4a00c42558f1f0e72164c6bb817707ea3c842f988189e431cbc00283830702093415e8f051e330adc775c89511e5164e354854b1dba35cc2c98eeb0b0e234c78c874e9e3f1aa420c87a30f5a0c043ed868b08ee10da693cd851b0635fc2388d8d0c4a17b42f98d27093208943944f1d8ff21a0c71182bf0f6e1cbc78dc8fd0ea23c66454898e8b27054c76d439f9b0a164c38b839e831f063c6bb4f179322269448f4f0d932e23da53ec7311e190e7e6c585510956361c53e8d7d073e3c2e7858d7a9e23000c35f825104753c2e16c800500023ad61868f151c7235e447a8899119604ec0bf81871ae6014c2768077050a036a1cfcd8b1afa360c1cf8d89189f2034164873105b2154401a8d7f0d261dbc3d787851322264c4cd88951132229445588f511a20dfc75a84031aed0e7e39882d90aa200140008e111326266c44c88a511ea25ac4688e391c8a3ad409d8d791aee061c1cf83a3071e100c6b98285189d3b164cc8acb8dc225ee450897a94fb12ac6c18d871e1635ec2a882d71e2236241a2cf151af200d46bf8daf08f235ec6c382551b0612ac35286cd05063aac38984c909da114439185f50be635cc6f680e11d8a2ac453e8b251aee09b41a5834507fa0b2c5654f1580061afc12883111c723c4e784823a9e2338447118f0f9c66264a785c0351afe0fdc2a8873105ae3c2c6c482c9101a1a4c3b787af0f0a3c364c88993112a226445588f506fd3c2e16b87310aa200140008e111df6264c4cd8899114a25ac4688e45027635e40bf828307b139ce11d8e01914223b22c9cd850d52164c1678eef1b12380438b8e729e1323dc4cb88ea9ce735ec1678e731b813c163418975130a36743a84e738956361c34182550ff61b844bc889d131225d444a88f311ce232478287fb0d060014000872f057e39443a88757061616242d08e7307b938062c986a90e2e3802783c7390d861fba77ccf011ae5380616782d31afa0fdc7778d890e5e361c7008975112a25a47228d79062a0a0c1ea4e01859e3bbc6c4872f1b0e38041418f051af23be44784e0187ee361c16784ab1d560f5426483150bea35e435f8e009e0b000c13782831af21afc12982388b2736142c98f038e2e361a780c0530d5210642b784eb08cd3bfe39d85691ca53bde18a8d7886ff001415d82b706160af41bf838101ca3b9e0bb8d769dc71a3c39987bb1ded3b26188823a83ab100c0ea81831aed36564c088f88b271b4c01a8d7f0d52164c6c48daf0e661a4c3dd8eef08ee11e43b2876b05fa17cc16584c91d56081477345938b26225445b88f312d236547118d7a9c97000c00080e1030e3b2405580a91af2133c13786cd0e25388e002872f057e0ada6cac6a91b06392c6be8007000600046ca8e230d7a35cc0708187015602a4267826f0e25392e3698031000e00143978d951df60adc72286bd057a35e40fb82831d56092c26480250bea04622c9c6a9115623744ba89850b26392c6be4ec980060004070818704e202a2725c683000a00043978e4b1af61fec15f8eb30ea21d5c47a85890b423b8a725c72f0d061b4c0028d830956388c6b980e1030e392c15b82bb057a0c2c1898d7903ee1b340ea837f0fe217cc26484a31dfa09221bfc37f070107561ef84031aee054c31381d49c471cbc018800509da3b742a58e2312d625bc44c88a1119623e475a82b71aee0af4763c1770235388e39780071b2a3b1c7114e4b800e000c00088f511f2226445088b912de02ac0548d95099e09bc711c6bd0e25164e4c289750d06360c2558f031ae603843978ec90b2635ec3fd82bf0b3b16743a845938e5e001400083f70b26161c2cf8e23026e1d3446882b7114a23ea2c9cefb0e5e26144ba88ab0d0600140008f01057a392c77f874f0b2625aa780c72f000a000415b875511ea164e2d385931dc7226446581369d9325d434184ab1d9235ec12a87fb0dc13b263978d8309561a0c4ba8f031ae6038449d86a9000e00141fb8f011c461d3415b88f9114225bc6ca8e450d7a35e42868283099e1c4a711cefb0e5e25d445580351afe001477f896b12de)) (q (ReplayFast.packedGroup 6 0xcc419c886c9d8707d450d830105dd296e6c28d8d1b161ed43468d830c4a10640188ed913da15ec0848737149e1b9c52d8e2194ae31d6352867e94b71d8408b4a4f8e6e00147238ec3057a264c44c873111ea0ada4f6cd851b1a362c3da8c751ac127864f086f10e661a343b249e18e661aa4507868d1b0a360c6c686250832293c2b787971db227843788a5a93c335ec6c686c11b7207dc50d8a5d1af20b4c42a83111afa28b451183b513da049c4f04a4f8d52363420c8e21149e182c23380211e431b046dc4a4f8d5236146c184190c4a293a710ced91b0a360c7108d8c9e0f00d46bf4e21883218943548a4f8d8236e452789e10b162942507c68d1b0a360c6c68625023a20541648a0f1b1615443da82d71c423c1c6b08d6f1ada1d9c65d8e47104e215433986770af635f467f861107721c4a783cd85141e362c2a88d8d05ae388416488150d1a360c312811d18ea391c2bd85c70ba613146c582d71b0a0b246d78e2d08ee05dc3ec8d7706023a560a98b4c9c8f1cdc3b64e21859217b432981771c5931d665983010d6e1f62507c2c9102a1a34399876c8fab36146c1839f1b1a189408e8d890f6e283c6c585510fa21f545d285c70b9217b42bd8d60974b36246c68d7b0fee1f446c287b71b0618945d28c750baa182440e8d6c98eb36246c68d7b0fee1f446c287b71b06189476c857b1ada176c40e4ba59b1236346bd87f71b0a1edc6c186251ac2359c32485d510391f565078d8b05ae0e7c50787d11b0a362c2a88d8d1b121edc19e8d830c4a00c40028001023a38444cd88a511a204dc09d815302fe35dc0bb87d5171615ec30481eb1ade0fd44138d7c9717042408947d59b0a360c6c68625196a35a46b088270bda19243058d7d0d4a1b0438983f50dea1bc41e283828fa31f4411587d4941f36141cf8d8d1b121edc19e8d830c4a106400384ab0d5231d41678c8b1afe13042c98eff0d1e15bc76c89e51af61fdc50787a51ada1ce440e4a0f9b1236346bd87f71b0a18943c68a5b0dce19fc72382bf141d279676c84ab1b0a360c0038d8d0c4a36243db8c8b1afe1a3c26084bb05a635f440385e5171605d418b878d1c422e9437b86e70cfe279404789fc974b36146c6862514b7296c7904593895636146c180071b1a18946c487b7191635fc26082cf0d521eb43d587390b2635ec40e87f7057e391c6448c870c92183c0978ba49c8f0c1416682210fb5164e16786a90f5a1cec39c87ab095636146c180071b1a18946c487b7191635fc26084190062164c7808f3b1c8e1f6c35d84e908bd391e6c18d7301c2088c11480f914de04b4590459385a635f42558d851b06001c6c686251b121edc6458d7f098212ec76c85e502ea0c5c71086f10b2538863f886f50d6e391c1c24c8b88e2151476689211132254c2d4812d0b5931d63548d85073e36346c487b7067a360c31284191d2a35ec3fb8c750ade3b6401a8d7f0d1e322c65d8cbd14361e347104c8b8f3a1e5c52b8e211ad931d66c4839f1b1a3a546bd87f70d520cf46c28d830c4a106401a8d7f0d1e130464587ad0f561ce440e82bf197a31d4324860b060a3c8c22f4c8b9b1236346bd87f70d5236143db8d830c4a3c1c3d18739103a0afc6b68c8b0c920bf41668f010436087c6b980f901c22cba74ac6a91b0a0e7c6c68d890f6e0cf46c18625083200d46bf8eff0d1e3cbc2b78b779db23cdc65d8b7714361e3474a4f379db200d46bf868f1b0a360c6c686250f3a1e5c5c58a571d293cbe01a8d7f09821a3c77f86a91b0a36346c487b700623cbc7838f390f593cbe01a8d7f09823bfc35487a30e561ce479b4f0786021e3c79748078632201c7834f398e722ddc7808f391e771064305865308ce05dc7674f399b0635cc0708d851b1a189456e86b71bda08a43ed4b77806a35fc26084bb1b0a360c6c686251db217940ba8b77011e1bd45f94f3797163c04616cd831ae603846c28d8d0c4a10640188005095630b4305865308be119c0bb8469003e144c08c8f1992760af478c4c2d9b0635cc0708419165237b4026806908c92e2e01a8d7f098212ec6c28d831b1a189476c85e502ea2e2c04786f518593cbe35484190f461f6c35d846500423c86360867e9ccb399415b433d9b0a360c1cf8d8d0c4a361c19e82cf1e5e0b5c6c586a90e661eb43d2856f0f7a3b6479a8d7b0ff20b4c6be82551e4213242f98c2f05461ca279ac2d71b160b3c39987a50f7a0b241698d7d006a35fc3498f210eda3cce2f984c89e63034c6b94f2f873e1e1e6c68d871b121fd46c287b71b0618947938e450f0e35b2796c4710a8a3b34795c74f1e5324944c0898a9c8f0b043ed47878d6e1ca411187da8b27358c0968b6c867b0e7c6c68d831b0a18940028001067a35f42c98d8b0aa21ed441387871322264c4cd8895113222944db88f511a221ac09d838f1c71164e19e8d7d073e36346c38031000a12ac2c980351afe1a4c77082bd059235ec3fc8255061a391c1598efb9dd625d2770c7330d5236146c18d8d0c4a10643b6876b0be613242e984a1093e3b6433f8efb0e661d7c7704f258832085c104849908c9164e1cf85929e4711dc3ed45939b1a361c6c487f51b0636143128f270b2639162f686490ba613222c9cd851b1a36243db8d6d197a0c04791433d873e36346c18d871b0a189425585931b16) (q (ReplayFast.packedGroup 6 0xc541cf4a4f9d6e361a18ac2bd058e0c541c182a3149d0c5632f865d000a000c1858315057235e4711c8f904a639ca527c38307aa0a0c13448b39e521d520eacd891b0e360419c8d8503aa35ec450c7fb10d7197c32a800500020afc7118f4111e623d444a8899130a232c3ab85a10b1204da1bfc8a1117907566c28d81067221ac34d84ab03aa17b475f888510d6293c6be8d8706fe360a18dc31d063617921bfc40302ee197c32e8655000a12ac1bf82bd056e23cc47a8895113224ec4ba88b90db61a6c6c080851c96144c6b984691b4d0dfe32f865d1cda25d44be8895114a23cc459837e949f22141fb8177149e361a76dc65f0cba0014001838707020934185831505763c4c6bc4ebf8832360c6c28d770c96054c2b7860b08be11a476d41d58672360c6c28ebf1afa07542558d831b0e35f446f85870fe2234c7768d7703e2037434d865f0cba195420c8007000a000436b897712f2226444e893d12462624289850f1e8611a42678d7f08be118c2a5801f026e169c6cd48d38cba195446948df82de05dc6bb815303063bb407288cd03a2227446f45878b0e07562018d771dda232444a88dd01ca07522c3c65f0caa001400088911cd21ebc15e82b711e623d444a88991276261446587551dda35dc0f880dd0a26167c2c381369ddb00140008153030604c275fcd870672361475f87f11dda197c32e86551e793bb63f88d871b0612ac0bb8d7701ca1a6c32e86550dae25d44bb88951132232449e8eed08d2144a79ec4ab1e793d0632f8655000a3c6c15b4e559caa23ca79ec031000a1b5c4ba889511e63bce77982b69d7f361c19c8ebf1e4317d42648eb78d3619542558eab04de0a0c75b8d789d7f0fdc527c65f0cba195400284ab073e0af415b88f3112a25d436d824d07060c541298d7890d7361c32e8655000a00047908d7d149e35ec3fd8ebf12ea21ac44a858f0b4a232409b4ebf8ff612ac79e4a4f9b06189c6bb8d870cba195425581770806293c4788ebf1cd3197c32e865507020c2c7348975112a23cc75d48f1857a23c2790cd830c4e35dc6c3865d0caa12ac1fe8a4f1e4235ec3fd886b1e7b095436f4f218956361c6c186271aee0ff4527865d0caa05dc47882bd073e3afe3f886d710d7197c32a8005000225d44bc8895113a23244c4886a873f0e041cf8ef6949f187c32e8655000a00043d7858f0b4a224409b87f111a7234c36b88a912fd21ae435874e91e3197c32a800500020adc47988f5112a22644c288cb0eaa21ae2cd8585026d0e7e32e865500060e1c1c08e69049a0c2c4bf823b067b22a44784339800a00046c18d8509560cf44128a4f1b1a18941cf886b1e42362c2a887b505ae1e0c4c9899b1132229447a88d1026e054c6bb83311afa0ce40bb8f4086730b5c75f43319326226447a8991112a26dc41280050e6238e415b8f3d1af60cc419c88669e7b20541fa8a7c9e430e7c435833d149e337c6c28d831b1a189420c811d0d521f563ea82d3189f21246be47d58e6636346278e211af63c846be83e30d8236e40fa8a1b0faa28b2790c733189e38846bd8f211b7207dc50d8d7907920c445114f218d1a1b9c3b24e218d1a20541648766989f1ebc7858f2090d70cf45278cdf1b0a360c6c68625104a00140008d87189e362c2a887b505ae1e0c4c8899b112a22944db88d110c621ac09d81370ff20f7c0bf81531a4f35ec7108d76989f0e7c19e8a4f10d321246be82d31b1a360c6c38cdf1b0a18944128f3d1af61fe41f18869136e22544798f45189e1a4c3448d2709993d1600282bd061a0aca79ecd8d1b06337c6c2862505923cf4627c7330d52106462787af0ed5313e78586fb0cfd0e7e19e8a4f19be36146c18d8d0c4a04746c487b7189e1e1c1cf8d8b0fa215446b086130af6176c4264f4388e23b321cfcd7d05a61aa43db86250832296c78586c1073d3c2e52b87931435313e6c28a4f1b1a36243db833d19be360c3128419023a1e1c6278d8b0fa2154452b8d610c2615ec2e485d90a7a1a9436084c50d1e19fa66fc60d1db1313e424833c94b71e2c3cd8cba949f0cf44128d831b0a12ac66f8a5b0d1a20245278d7d1e16362c2a882d7189e3d066bd8731061a1e247878eba9e173b8c7834a4f904a00140008d85023a20e441f8d8b0aa20b5c3988f410f1235ec4c9899b1132229447a88d11c720adc09b83390662054c6bb83fd19fa293c2bd4a5b99be0cf46c28a5b0956360c6c38d8b0aa220f46be8c4f1e153d061fb880d0e6229f43c44f3f9afa35ec18681f7064a284279ec6931e0d3cee3dd87331de13ce62f987649e6f1eec39982c9101a1d9a66fca5b1b160b5c6c48a5b1b161cb419e88251b0a15443d9877f133622944688993113223d4002800119be04ea791c4031c4305dc0f54cdf8062001408e86a5107620f46be81871ae63b742bd81091c9a045a613c6c11b0d296e41b833c8fab0bfc174439f8cfe1a3c783433d8062360c6c2811d073e363419e87d50d1a283c6bd89e11b1615443da82d714b6388430586090d823c8c65a8d69104e35f435287130dea1bc41e28c271ace0cec66f4f2388321a942338f1f003e1d6c08b4f1f88323c7a710cd851b1a362c3da868d0c4a1b047918c759b0a36346c587b50832388420c8ec318e93c8e002872b0f0a26444c98895113226dc47a8e39056e) (ReplayFast.packedGroup 6 0x11c6c084190d52158c26e84668e2f010c7744281850235ca360c17f0346064c6b98d7700de037c055468f890236ba2c9c6571b99161e01e8e7c8ac316ec29385b887ef209c16a8780876b10742ad87370a850d1614f841086730ed46be43319b8e35ca18ac6310ac216da069c037009601aa003cd811b06361425580d3000e228418a8d7b0e2e363431283451b16154416b87b5067220943c189911326225444c895111ea3b4471c8d77061a0cc46be433986721a6c00383451b160b5c6c285511b060c546bd87171b1a189408e80351afe36bc23b847907ee1cdc39a85930b0e35f42eb8827061a0c9c672860919c10fde34686f107ed164e3608d7b1b061cdc39a85870bae13a4389828b05061bd46f68d731af20cac0708311049e2a922c3cd851b0636343128ed90af627b21fbc7650eda0c143ec43459b0a360c19c80070e2e3634312869b083204744f08cdf0fa90c566c28d83000e228401882c90e2e36345078825062a362c2a882d70f6a1e0c4c8889512a23b447638d76862b0b2440a8733113a3c1a003cd831b0a04746c480071b1615443d987171b1a1f4431283151af62e943fb85ed0be635b218acd851b060ce46c480070e2e363431287d11b161b043d985510d36197c20c811d05ae00d46bf868f062a337c6b08a570c2615ec29e867e862b00d46bf84c10d1e36146c18d8d0c4a1f443608d891b161ecc18a83451afa209c6b786091ad10d162748713051617542e88d851b06363431287d11b12362c3d98c2d0e7a182463a43159b0a360c6c686251db231d46b0853d0af50a1605681d5917222644748238800f362419c869b0cbe195420c80071b06361425587171b1a18943db81d51af61fdc7968d7f0d1e130436082bf10d61d444c2889511e6398c6bc81f70cfe1ce440e82850b26337c3c58d6c850b36146c18d8d0c4a15bc3c68ed91ad907560ea82d31afa21242558d851b06001c6c487171b1a18943db81d5191635fc77f83390d3610642c9856f13c907566c28d890e2e36343db8d830c4a0ce434d8419006a35fc34781d519be296c3608f0b0cfd07566c28d830672362438b8d8d0c4a00d46bf868f0f6e1a6c20c8f2f0ade15a45bb4177915223f2069cd811b06361408e81d51142034c0bb8d8b0aa20b5c1428d8d19be189474186130af617242ec84c8850b05dc6c582d71b0a15440698d87000a000441e8d7d050a3ad46bd42859b0a360c19c81771b16034c41e8d7d05ae161c40682c90aa2209434d8031023a237c01a85ed1afe0c5434988d10ede22943d7899b0f0505de0698869106e034e6c28d831142361c19c865d0caa00c40028001095605dc6bd82851b1a18943fc86d712ea25dc44a8899119224f44a98e990a26133c06e83451b16154416b87b502763b440bf80a31aee35cc0298ea501a50d166c18d87050a36346c288a10956189419c865d0caa05dc6bd87f90dae25dc44c893d0a2603744dc89530d361ccc1a282cf0f5a1e942a5856f0f5e0b4c76c8ed110da35f46bb83df1e4207c21a2cd871b1a197425586551af61fe436b8975112a23cc32f8005006a35fc3498e4d1dc10a160bb8d7b1b0e0ce434d8005000236141fb8d8b0aa20b5c1a28d7d061a3c5471c8d7911ea1b3444c88cb0276061c6b984ed050a1c4a1a2c3f71b160b5c6c2855102ee35ec1a28d8687ef361c19c869b1dde0b3c3dd87330cbe001425580351afe1a4c3b58765057a1fc415b8efb1ce905de19c869b02ee0b3c16b8d8b1dde3cd20bbc2c91b0a360c450811d11a6362c2a883f71b1a189471681770bea194c2648e830ba617642bd48f18b5224844d3895287ef0ce46c28d8307ee35f42c38f1c91bf106426485d30bb2127c2bd8119003e119a1fbc80d0592361c1fb8eb71db617d426448d385923cec01a8d7f0d263b82450c46908e236bc6bf489d8d261db23c3c3f71af907566c38d81067236146c481d50f0e22746bd88a111a6362c16c8e8091a720e46e0489d8f0e20946c48d831b0a12ac44e8d8b0aa21ecc16b878313362294468831510de21f453e489d906e1e1a2c3c17711be189c6bb43fd85760e7e775891e83ab36246c38d81067236140ea8d8b073e35ec16b88a0873f362c16b87871b1236146c587b31b0e0ce46c184ab073e35f42c385ed0bea17cc1fe45879afa0ce46c58d850f66154434d8419023a161c26485d30bb2127c2bd888908ce32d402c82f28b0f0ce46c58d850aa21a6c6c1811d062a233444e88bb0992392c2e985d91ae615ec76e43fd8b0e189c4788d77080639a21cfcd87067212ac75b84c90bda17d41fb8d8b1b0a154418a88d30fe20e7c44882c10e3a1f5a18ac005000204dc09d815302fe3c8c6bb41d58f0e36246c081d5062a35ec73985ed1b0e0b3c19c84ab1b821fec6c28e751ca20ff44438b389ceb197432a86d69ca30afc32f8655000a00044ba8979112a227446488f3131239443ab8751061616842c48e74967336146bb864b02a63c043078d7303022ce2739cd870672360c77685cb0bbe20846e084ab1ce53bb66e08d870672360c25584c90be639ce6c48d7b057e1fec32f865d0caa39cc1fe88910f5e1b5c3a889791d7f265c4c44e739b0a35dc0a9862716d9293e45488c0862b360419c81d505a635f46c383151d6e3cca18ac339059e0b4c6be83f71b0e12ac52784c90bea)))) (q (q (ReplayFast.packedGroup 6 0x13cc04e80fa81ef027427981b501ed03e604e84f301f137b604e84f31bd903a66bb80e91ae503ce6c180f31aed14862908d828a7314e46c140b5816a35ca29bc5371b0502de05b8d7281d7360c0758d7287af0f5c6be43dd87ba35f20bec32f036a05f2194c32f071208c4194432d871208c4196432384620e2419783228e7b1dc439f873c864f0e24197832688b7116c6c044e789ce35ca277c4ef1ae5114e2298d80819f033c6b944e989d23602278c09d087613cc27840cd819a35ca060c0c11ae502f605e8d72818f031c6b940c3818635ca22ec45d1b0111462288d8089b7360426d8d8288ab11546c044ed9b0213b46b944dd9b02360c26e8d7289d736042758d7281ab03546b943d987b235f206bc0d71ae509161228d788d8f1b1c6c347a78f4e362a232c4651b011e7e3cf8d8a8f431e846c5479d8f3a362a3c7c78f1b151e4e3c98d8a8f371e6c6c542df9b160b7c6ba42ed8ee204741c482ec879f0f3c6be4141828235d20a3c1471ae90bae3b8838905d50bbe3b8811d05dd0bce08e83890ee20bca1d9c3b31af90f261e48d7c85bb362c16e8d7c85b735f416d8d74878f0f1c6be42e39b160b8c6be43cd879a35f21e2c3c51af904fe09f8d7487730ee46be4da79b02369c6b941979afa35dc0cb8d7289cb36042728d72851735f41458d7289c335cc2708d8280a301446b94049809235ca029cd7300a63602230c4611b010bc61c48771023a0bc2174c11d07120ba2132c231065e09921fdcd7707f635f2200cd7b080235da13dc27b1ae503b66bb80ed1ae50fce6bd83f31af909e613c8d7c84e735f41398d788e4b1c946c140f19b0603c46b942759af209d46b94891912236323b3c7671b111db63b68d888edf1dbc6c447698ed23622716cf031b190e0e1c18d7a87030e046bd46f98df2361a379c6f31b0d1bde37b8d868deb1bd46c34e17813a13cc70b423f847e35e212dcd7b04b635e212ec25d1b0d09666bc82591b0d095e6bc82571af5098e6bd82631b0d09866c382611af5099e369832f0462099a6dbcd7b1b6e35e23aec75d1b110b3639f832f05990dde1bb8d7a86f30de46bd436b86d635ea1b0c3611af50b266c482c91af50dd61ba8d7a85830b046bd42c7858e35ea1b4c3691af50d7e1af8d7a833735f40cd8d76831f063c6be43ff9aee0ffc6bd43f99aee0fe46be41d783ae35da6e6cee71af5191e6c68d770c8e360a321cd771b06190c6c240ef9aee35cc0778d82813735dc6ba8d730136360a2dcc5b91b0936fe6bd8d8d1b0636fc6bb4149829235d20a5c14b1ae91f5e2c1873f0ee21f5a24bc58309e610ec24b44938876107c27984928d331cfc369841f0d3112562c1843b083e1252247c58309e6107c21d848e8933160c20f84f30931117e22f8d809b5f35fc6d78d888b6f16dc6c24db1865e35fc39f8db08b7f16fc6c245bb8b76361221ac4351afd10ce2198d7e886f10dc6bf46a18d42362a351c6a31b151aa63548d808d4b1a946c047339b121ccc6c54c4f989e362a2b3cd751b16159c6c245759aea15d46c542e59aea35f41728d8a8f7f36243df8d8a8ac736042b18d848dcb1b946c346e98dd2361a373c6e71b0d146628c8d828a2f145c6c1451b8a36360a28ac5151b0514be2978d828a5b14b46c145318a62360a260cd7f0982361a25ecd7f097a360a25dcd7f0976361a25bcd83096e35fa25fcd7f1b0612fc6c346ed8dda361a25ccd830972361a295c52b1b05132636984f30991133620f86d309e61332261c6d3083e13cc261442d885a35fa294c5291b05149e2938d8284db1b4c197826c84d71b4c118832f04d5016e08e809d0876016a248c583087613cc20f84909b2735ec6c98d7884bf361c6bd825f1af1371e6bd8ef71af91b3e3678d78850335f41408d78850735f41418d789b6b36d46bc40b19b0235e46b980b11b05090e1218d7880ef35cc03b8d7883ef07dc6bc47199cfe35fa01cc0391afd10be2178d7e807b00f46bf46939b121a4c6bf4417882e35fa366cd870e32360a123c019002a1b3412344678036004c35284669b83133c26d8d810d3a154c22740d181a235ca424ce550ead091e13b82468ac7158c6c547a58c22160442487a482a305446ba4ce5882610a4670c44b19173a4448f48a9915224d22dec5bd1b0904ce0c0813298eb12bc2844c2d8dda1ca25d2ceef1b152dde00c801504fe091a1c3c3871af52ce635f8ed694fb0b8416d822e94b726944494a2f8f4a362a3d1c7a31b151ea63d48d8a941f1a7422549ed892a136c24c42378d7e08da4f2c4671b01278639886668e43209c3908d8c86130c24117414f829e35d21c2c3851af5210e6c588431af9237e02180108863106430b861308bd0fb62188d7e82d305a42a085e487d7094c7538ea281f703ec11280f6849301ec0b18248822b045400b811a841b0fac10683ec91a7153c4698d808f57009400a81128ce319c433b87a28f4f1e9c33987aa91a710642a5855108ce1aa63548d8a91a31a1425a82530db5232620a84cf089201142708d7289b3105c25b84d9095109060fb82410cfd092e0b081630495229610f822504cd22660828116912b28c4517867e90db16d4436414d829a35d2436c51d0c9121ae0bf814d1aea04a40938cac90d30c2c188883d9af207dc12447d5803600b408947ad91e6269447f47658082) (q (ReplayFast.packedGroup 6 0x213c27986508c97213c3b88389109906b60da811d071206b20d9c583036a13cc325409d823a0e2404e81b2835706d408e809d035506c60da811d071202740d8463f9b1a18fc6bb463d9b0a18f46bb463b9b0a18ec6c646399b0a18e46c141e783ce35da43cc8791b1921be4378d8c87970f2c6be419d9aea06746b9419f9afa067c6ba41a19afa06846b9418b9aee062c6ba418d9aee06346b948359b1a20d46be48319b1620c46c6483390663632420c8411b1521164228d7c80fb01f46bc407b80f635e203cc0791ae501d603a8d72876f35f46bb83b71ae90c866bc83211af90c7e6be831f1af10c5e6be83171af50c666be83191af50c766bd831d1af1032e0658d7287a30f446be40c5818a35ca064c0c91ae515b66c5856d1ae905160a28d748ab336142ac8d8a8f331e646c547918f22362a2c0c43b0ee204742c045b18b6236122d7c5af1b0915ae6ba856b1b01156e6c2855b1ae9050e0a18d748aef160c21d87710aed15ee3b88583023a15ea2bcc11d0b0610ec2bc457f8b0610ec08e87710afd15a66c085691b150f561ea8d7c8fb7160c39f884f0fb51f4e42787710e7e1f4a3ecc84f0ee2160c3ec487590ea3632440c8811b1922264448d8c8f2b1e546c547978f2e362a3e8c5830e7e1dc442787d08f1b1e346c5478b8f16362a2dac5b51b0916ce2d98d848e6b1cd46c447378e6e36223b0c7611b111d6e3ad8d888f9336143e48d8a8f8b362c3e28d8c858b0b146c442c39af60b0c6c447cd9b121f346c647c19b161f046c447cf9b121f3c6c242cb8596362201fc03f1afd0a361c4809d04620a320bcc1791aed05ce0b98d7682eb05d46bd436386c635ea0bdc17b1af522164428d8c900335ec4008d8c903b213c39f832f103920166bd88051b111ffe6c687ff1b11200e6c488031b0d204e6c388131b111d663ac8d8886cf0d9c6bd480d9af636344068d88902f362440b8d7a86f70dec6bd48159af6361c40a8d8886cb0d946bd410d821a35d2085c10b1ae904160828d7486fb0df46bd476b8ed636220d7c1b5013a0e240d741a9836a047404e8389035109fe13f8d7885c335f41708d7485cf362c1738d7485130a246b94287850e35f23e3cd850f8e362a3decd890f7a362a025c04b1ae911de6bf84771b01147628e8d828a6b14d46c144899b0a12246bf448d9b0a12346c1447d9b0211f46c2448b9b0a122c6c144879b0a121c6bf45338a66360a242cd83090a35fa6d4cd831b5235fa6dccd871b1236e46c5473b8e76362a39cc7391b151c5638a8d868dc71b8c6c346f18de2361a394c84f09e61b4c394451f8a3e360a291c5231b051c7e38f8d828ebf1d7c6c447638ec63622375c6eb1b0d1a263448d888d2b1a546c4468d9b121a346c346ef8dde361a348c6911b0d1a5e34b8d7e8d171a2c6bf4dab9b5635fa21cc4391afd1c8e3918d8c8e371c6c6c3427784ee35e2728cea71ae539367408d8c89af135c6c1445788ae360222cc4591b011aae3558d808acb36046ba85651b0911e66bf84791b0111fe6c2847f1b0136466c08d911b0536866d08d7e88e735fc6c184731b01016602c8d80809b01346c0446388c6360223dcd811b0a11ec6c1441988323602195c231065e0caa192c231065e0e24192407f8462027403f4da59b4a35ca13ecd7904fa35f2241cd7f0906360a240cd851b0612046bf42698da608c41344819909e1b4c39f88189037213c197873f0da6206a362c6c51b0d1b0e3618d868da31b446bc4d9b9b3635fa208c84f065e06d420843bb877635f21b7c36f1af50dc61b88d7a86b30d646bd440f909e06d41c4840e9117222c6c6488d911a36321b6c36d1af50d5e1ab8d7a87870f0c6be4409909e0e24197840883b307646bb43bd877a35f21f8cd7b07e235f243ec87d1b1921de43b8d8c86bb0d746bd4407836a0e2419784068817213c0da8389065e102a206c84f07120cbc0da840c86e70dcc6bd41e583ca35da1facd7b1aee0fd46be435b86b635ea43dc87b1b190efe1df8d7c90e321c46c644059b1a10146bb488f911e3632443c8871b19220e4418d8c87830f046be41eb83d635da0f7c1ef1aed07b60f68d7683e307c46bb41e983d235da41bcd8d106e362a408cd8d102235ea38ec71d1b1921ce4398d8c8c8b36343228d8490ff21fc6c644039b1a35dc2018d7a8f7736346c587bb1b1120266c68d87101236223e5cd8d1b0a1f2c6c4480b9b1a202c6c448399afa363441c8d8a8f8736343e18d849bf336346fc8d7c8f0f36343c38d7a901f203c6c647279b1a1c9c6c14e4b9cd63632320cd8d1b0a19046c143d387a635f206dc0db1ae5157e6c5855f1b0915be6c0856f1b1520ee41d8d8c908f211c6c545719b0215c46ba41a79afa069c6ba41959aee06546ba41a59aea06946b945739aea15cc6c5484b909635f241fcd7d107e363231bcd770c6e360a31acd850c6a35da0cccd77033235ca2aecd810aba361226fc4df1b0518ce6c686331b0918c66c286311b05131e20f84f30da6131a2bec11d0ee2160c21d857c9047213c39f832f0da6208a40fc84f0da60cbc40f48218da60cbc39f88208997107c36984ca898b107c27984c483c307846bb41e383c635da05fc0bf1ae502e605c8d72817702ec6b941dd83ba35da07ac09d036a03d207ec1b509e6027407e40ff89e606d407f40fb836a) (ReplayFast.packedGroup 6 0x2a9c27f850518022ffc066849f09e1016e0658bfd00c6027c0e28c07003a27dc10480e7171e07bc0f58129180a16cc22c8c0900b602f405d80ed180213dc5ff85f50d72050471684c90ba635ca073c20901962ff404f81c5180e039c60084ff154e075c6f241418e521bc442e8c0a81cf018c066805b08a9032e04f81c5180e141c27d8aa7180201846f680bc813f051c04f814117da0bd40a18c051af211740e28c0702ae17ec46c891d12ce362a04fc1471af211740e28c07013e03bc0668aa71802017406585fd1186231c4d7891d126e259c31685c109a5027e6bc80e717fa123423d814708ba01044fa805b0412081c5f68be3025a04846f281d7154e029404f8c01089214544968bff134e021c148c8970021039e6bc81c508d216dc6e0805f08d2051c6bc845d038a301c0098c031bca35f42f3815f03ae2a9c6c4862d12be25844d1898311ae231406580e70f2e2fb417a815a81cf185404e8aa701ce2f8c1e68d8481cf029428c8c008197032c073829117c5362630a85ff0bfa30346008791019a02746c44dc188d235e40e285be9b0336040084d8b8c5a179c601414788ba07140098b8f03de018407781470252049c6028bed0412016c22c85311af918064d789ad1055051e0e2845d03de35e40a385370b6d051e22e81c5180e2e3c3008d79028e2fb417a8c030bce18b46c1c95f1346235c0ab4d819ba2225a6bcc1c5180e181e2cd8c0288bb071460381cb154e14c422e4535907606bc726445d838a301c0e58aa7002614dc6be41c58026071422e85350a5e35f222ec607038a03ec22e4607838a35e4602804f017204a45c741c588ba2a9c0e281bb16e22e3c2f8860f1b02038c0d980cd0c0e300427e8bfc9b03117455381bb171e35e460280df00a60334600843d0a662ff26bcc45d002618246bc85af1bca2ff46be8d811b062a9c0dd8b8f02be06ac0668c0109fa14b26c4c3cf1b0b0b5c5f64d8380c2267c2974d81802635e42d78d7d08ba013c0a18b8f03762a9c07d852e9afb2ff460189f717fe10842194d798c1211740a98143171e06dc5b885f103661934725445d802635e422e8053009e35f460286091b0215e42bf8b8b1806076c5bb8b8e9b0335f46028d7908ba014c553801313ee190c31e85af17fa11ac27e8d750866300438c8d7f893e13226becd7908ba013c0948b8f03b637926bcc1e31bc935d62d784369ae71764365858109521a8c3cf8eaa88bb2a9c0708aa70c86117460080a3171e076c5b8808b17fe149c5fe8c2d8b3e300a22ec64308ba004c4fb85170a3a2ff4236843296ef049c2d08bed0f2e302253ec0e1154d117653e80531c122cec0a98de503c6076c5538b8f0252028c602845d180129f66038a7d180a164459d4a7d980e11645fe85a3167527b64298c0c933f0aa407f46078b5e16d46018b3b1812181c4f68c0b0e86267c30686fb0c9e17b45ff8561095e1a3437c49ed981217bc32785d50c1a183c4cf8b8f0e9220740db8beb06f22dc24d9c95b124d267e6048c05181a1dcc351894f8e661e8a303cc09180a300c4428879181630343a187730e661e8c3348dd88aaf2e3c30581b716e217c40d9888918120bec5c78879181a181c4428c0b0fba1c2c716882b07b226cc4d68965135e253c4cf855717fa1ab43dc87450ff60d845f545578c0e16bc6018c050a7604a43b9855693530b940a648d589622ffc26285ed0bea07aa452c4b10e31226601e8436909f38242b2814e8f4b05bc08a46d393522352123c2471af1119e2338d80887737046c1411d887604743d28d7c8d832ddc6bc4249849235e2125c24b1af119c63388d8a89b3360c6b984d91afd0ed66c48d85076a35d218acd831b0a0c546ba468f913235d22c3cd851b12360c3478d7e8ac336242c38d7e8863360c2b08d84868b10c46c0432f9aea1b046be41b5909e06d41978344846308c419786d31149034e0698d74919335f453e8d7489e7213c2798c2c8ecb360c6c28d730eca362a390c7211b0509061208d788b0723246c143eb87d635ca20fc583083e27b2436c84f10d936367248d8a9af73c7c6c04771909e160c3b88e82974b36245d28d8c9aef35dc6c68f231af5361e7698d8281b3361c06c8d789d4f360476e8d729d4b362c77c8d80913b35fc44e8d889c8b160c36984f3109e391239fc4f30da61cfc4278f26900f35f46c38d7b100e362a66fc84f0b0613cc66f4ea38b06213c2798ed89d3f3ce46c44e479c8e3622740cd811afe3bfc6c54e7f9e16362a73ec771023a3b0a73dcd7b1b1a3bc46c44e219af636247108d869ceb13cc2c18d81083e3c9218dcd79063635ea739cd8b1b1235fc6c68ee31b0d39c66bd8d891b163cdc6c6438987120cbc79f4e6d9d7a35da003c58309e6001a450c8a11b11394e7298d7e9c8339046bf44759b0a35fc23a8d809cd735d46c28d7f1ce236021edcd8b1afa0f6c6bb4e3b9c76362a734c43b0b0639ea715ce2b1af9396674f8d8a9cab39646bf433f867e35f2712cd7d1c4a362a718ce311afd393e7278d7e909b39b46bd40579aea360c6c080571afd194e2c181b5109e13cc32941db83b635da0efc1df1aed064e6bb8d7d032635d20d1cd751afa068c6b9413d827a35d20c8cd771aea06446b9464f909e13cc0da864e8c93160c42784f30c91193642781b50b061932328c1b50b06))) (q (ReplayFast.packedGroup 6 0x12b45538c0717fa1c6403481e303be1ae46f68b8f0a8218242d7849708ae0624093803d0a7e2fb42bd879d091d062627a8bfd09f22a9c03486b909ee301c2d7849703c62dc40ef8b8f02bb0574302818911b6247449c84d48a832cec04f8c0109ee301c27c8157154d140e59d809f00b627dc05d8c050a822ffc25987190a060f4455385050116301c5b881db08722e3c00b85568a072ffc6028b3b013e016c4fb8bfd086a140c2808017154e301c0ef8b8f0aaf04a40a54541967627dc212849f180e17b426487191132109460380bb180a027c601858b0c8a16d460487070de230344288c0a8a0f2cec2588bff0a0e109424f8c070bda1312283c4b117fe2a9c070809f00b627cc4fb8c0109fa13fc5fe8c070d7217b426284cd0ba6128425186f11e6203546058191092216bc2da8141180a300c604847f0aa61d0c3828db889233a8c2a043d19676027c05d806902ae0f42247cc270cfd0f4659d809f00b602ec602848f03ae0f42247cb3b013e07ac6f680c082af2cec02d8c0503be0f4205dc61101762a9c0ab848f17fe141404584b3180e2dc42f886491c59123e247849118061144308842d02ae27cc4fb87030dfa19fc59d853d0b4215dc3c68c088923124405d8aa701c2123c0ab89f717fa141c2378503180e13945ff85ed09921c6421b449182ae02ec55386110aae2ff42838503180e12445ff4557891e00e40ab8e6908a1124675188891812169c59d448f82ae11c45fe845108b7123c116849082af02ec0ab845b180e18f455385af17fa140c5ff849f154e16bc5fe850317fe27dc26284c9007a1bb46ba445b81762a9c28286ac817702ec0abc09f167502ee05d845b0aae158c0ab8bfd0dfa1c1c60685e9180e1404356cbff084a2cea2f4c9f313ee078c32285b118121ec4428811518161d8c3ae867e8aaf055c5fe8c2d1675055e22880bb82ae301c59d80bb17fe14045fe80690d72124c4fb84b30e3200f421c415793ee055c5fe846f08d619142d88c03181236bc01e87431afa10dc605873f0e31055e59d80690b5e055c24b420f804a052a0a0c49300b627dc0a38c070bda16bc32285b51812083c0a0849f09861c6a107c9f70e521a9437889e518161c1c4288c0c828f016c4fb8425180213fc553803302831a944f24033967614c406184691802155c60385fd05521ae430385b31812300c17d81410bce18bc4ae895f135e268c49b88d71342051c6d0815b095627d410780330f721d0c3a38c0b084e1bc449386e10b83256c4be4147855201a423480dd09a2051c073818d032e02fc05a81430321155e59d8531018601a40f181df0b5e18245c785570932055e35d81568aaf2cec2178c0302262e2c082857b16ed1506444815782ae3022061cc0100b62ff427d8c070552030c6d38bfd13ee11bc2358645007a10dc279c6b109e5126e602843d08c1109630f80bb154e072c0f885f503de18640af849f00b627cc4fb850717fa1c0c212842f085a300c2cd8da109e2065c06780c70dfa1c1c5f1802f0cfe30341d0854117ea1fb42f244258bea1312066c7350bc902ee28d84cf0c3e109405d80cd17fa11760348dec884b016c3088619180a0f465c78129066304140a542f58a522ff20e2c9971246109a0dbc3d1014a2f8a0a3c14717fe127443c8c070bfa13dc2694147828e21d43228c091676055e2d08c02828f20ec41b8e4b1c5a21cc59d8c071812169427f8aa709f62ff403485fd01ce06440a384c9098e17246d085810b71051e24d85d909aa16042a98c0482872f8c60386b913e630341d08bf5028e1ca40a185df09420cb46ee4143980e132426385f3085a10bc60188910b3616cc3e18e411809039e60384cf0956027c02d81eb02de17d404b88ab115e26944cb88e71246039c60681430992051e3788c0b10a638b20a1cc0d171e01e406d826f02860a2c72883a3046d050e6068bfd0d7212ac60389f509761bc424c80351816109c21288530e961f2c44840e797fa133c02d80e700f21c2406d40e7899e027c02d89f313ee2354264842d0de21b946018c0b0b36368471687090e02217406d867f181200943c585b3180a154c0a540cd813e02ec25580dd180203040f5816f012e22b4065c9a7127a143205dcc07013e13ec600849f017603040f585f509921bc4605870713da38b205dcc07055213ec600849f0b4611a402d89f709e21a94383870b08ca152c2b2856301f22f8c60684ab042e08a405d8b8f07520bbc6ed40bb80de010c06e817f015622ec45b8997134a23344558095000a02e616b813a813f0394553899f00d22ff404f8c07037e13ec5c78c010176030204fc0e5154e267c0348bfd00b602e460084f517fe17b40618331180a027c304864e813f016c0728aa7133e01a45fe80b9180213d45ff85ed013e030c1988c05180601944fb8879111222146068c0918160bec35687dd0bd21d0c3dc89a1134626ac3fe84cd0d2635d2061cc0113ee134435284628173039455380b90177039407d8aa68173182c06080c3171e2f8c0db8b710be2193c2ab88790752303204fc15303660414304860f0295016e0e28c07013e032c5fe806300b6072c0df8aa7171e03dc05c405b9af2027c02d804f14fa35e402d809f009e032c5fe80631bd9016e0658bfd013e0714603805b17da04b40938c05171e185422c8de503ae) (q (ReplayFast.packedGroup 6 0x1b4e39987bb0f511ab64c080430c5b227c00846079062181a311c4a7106e1794303c7391cb517f600882bb1b2a227a2f5c4a7007a133c41b8e5b0cda1cac39c8439095617ac2f280e10bda37b456e45eb82ca05840a880e10232040c78c850a8a773c3415b44eb894e13ac03a85e4873f17f46d086070bd6136c22a84510c4214ec234839f0e6514ee22884550c0e17f46d0847d08fe17ac2a384db0526114c234853a8c430404081814e8a7718ac399872b0b721ebc3c587c90a760af415f85559b9a045229dc6230d0e0bd429d8555129a268c4d886210c5a0adc47e8915131e1d4442f88530fee326c63b82c7054e08bc385820a8c5b0404091814e8c43188c5a88b4110b6214c5a38b4f0ea20a9c1b689850812269441788f30fbe0ad2303c45308a21c1c72d4605806a109a1cfc39f096202dc650439f995e1a1c2098605057a181c25585f3197a1d0401a82b7073e109a303c4b1194118166578c73022a1d342fb8cbc8bfb136c31285eb05262d342c58cae8bd7114c228860b0e0e1e9c72d86bb0b6a21b439987db0bd317c42a445d1930224922d1ce8d02250dde1bd8377022915fe0cb81e68aaf15146d54549860a04522a3c4db0526114c228867d1cb61ea441b8547143616d450a858b13b9151e0f980190056189431587bf0f92140e08b8113059a373217ac72f0d0e104c3aa8985131626944c088f3124a0adc00284288527136c17a8451142e114c20c82930c4a32cc3058ea30c92327c2f78cb7195a140c2a0c7f50a5b1514283c7191b55140e3998e5b0e1a06246dc84af0d250a4e14982f508a21c1c3d38cb90b6a1f24659885b10a6325465b82a708120db427ec37302290bd622882f509a720dc3d342f5906e1eec3e1845105ea0a4c65c888b192a0e643858c3885ef07e416642f588a211cc2a28cac8527114c22884e9189e1e9c72d8cb90d761ccc17a82f70f8a134c65986210c4e20b46fc89ad192a26bc48b820d057e31c416681f917e20a4c1f782f91695134e62788890f4d0bde31287db19660c1c3248c950bde215465b42f58d7636840dd85b5196618ac42d8853192a32dc1fd87290de212c464f420f935e26b20ddc7c310721e9a0dbcdf91bb5056e3db883882af10542a780470891050e349876a82830c0435d87da80bf1ebc2df405b884a030c0198c0300be050c603805b0c260504604859910ba159c6058b3b0a6e1f84553864b0396375a0a0c05b0286301c02f8c030b66166c59d405b8286301c02f8469180610940618141180200cc60285850a76122c0ab8c091676016c17a8bff093a056c0db85e70bfa04142a4814b029e251c4a5861b079e26bc4d1864b126e257c2f184d3035e18b20dbc7d3060205620adc79302b304140a741579806050c6038c050b0a1ebc2dc414380be00cc299405f96762ff460184250066016c2cf81430ace017c6058159181216fc3d8852d02ad0566601805b02862ff42cf8425006616c460386b702b2055c2988aa703961b340f887f91b990566212874d0fa60c145f5405f80b6050c5fe8c030b3e15942b3869d0a9600cc18a8425018620943f887e10c9606dc02f872d0efe26444d289b710c9017e6018bfd0b3e016c0a184250ace00cc18a80c30fc2192c0db8c090b62301c2f38141180217f42b2869d0a96017c412876102ae2fac25582f702b2045446c873102de24743bf8967133218b44c081cb02b506de02d814317fa300c2cf8567084a030c0a08c0100661ebc3d885bf0c86055c2978aa703762e3c0db81a282af2ff46018bff041e055a24dc4690b7d056e45880968187030c212414397fa050460089f70935030e60680c3180e215c6048853181606345fe8b3b00be168c0a08c010c0600cc60185e709fa1d843af8beb02ae0bdc2988aa7039618b40a1815a89fb00cc366818d1806140c27e803d1af913f660680c3180e214c6058b3b006614c42f984fc8a0730340618c0710a6302c59d818d17fa00cc2108bff0a6217cc37884fd954e208c0e584f59b9a07c226ac5d10afd12b64d289690ccd06360618c07006614a43668bff1676181c019818c8923197c3a744258066392a1e8c105005d030e019852d0a66030a107c4210d25063625a848083131c3c386867e82af2ffc60189f717fa10841f6414792e6199a0a1c8d9123a259a0a0c0330a3e1464061cbfd17fe300c6be8421007902f62a585b68177011c22740b7893e131205ac0bd016e00ba04fc5f31121017639b80cc8067017428380c3180e00cc05d80b4806705040618c071676027c0a180330169050e283805c828301742588bfe81872cec0a18147154e055c59d8143180a16440a38aa700ba027c21280c300d21ae40a0415797fe150428083d117f9051e28284ff17fe109460041438176300459d809f09ee13fc5ff8033154d039e0828112816b2cec04f815680bb2cec04f8503180206245ff805d180e13ec27f8bfd154e01a415480330c0e37b40a380e7180a16e405a8191031a065c05f812d0aa6050c3c98bec80bb2cec04f849102ae1244602850318022cec04f805b154e017407084fd17fa300c29d858b0b6a302417d84ad16e2076c5c78f310252083a256c5eb0a8e056c3698948892306245ff850318022cec04f80330c122a9c27e8bfd092216ba0c4c50318022cec04f89f313ee13e427b84f50966) (ReplayFast.packedGroup 6 0x4542f881b31b9a12c405b82bf18f90506234807f059e22dc3db854505ea0afc15e81410c4a04546ae8dcd0c161942479c2bd0229237e07080cb8196248245bc8b71b4211ec03f845508a211a446f88f309d924de0fb8077005d23ce39782cf0d0e133c2588035067601bc07088c7123e248c08289a5132e052c47988af02fe024c2f5816f0016399248ec7390cfd246e0c3804302060c4c0398271057602cc70988f491bf11a403f8da10d0e11ec229845105ca040c75388db882600d419d860511a9236630f85b891af065c0f748b79b421a1c209847d08fe11ec03f845308aa114423480310676247c4d28893116e0b9408184ed11ab01bc46f48b78676248c4cb88af123e269445b84b10076005c01884cf1d4e01bc07088c7012a0b7c173824d045e052c123817f04e202ba446c3131b6a2232463c043030e17aa462c1a302a1230e48e891a847b01cc138823c911b0c2c189830d04be3812426c4c1087120c64cb892289d717d421c42938fd60cb203fc29308aa1144275807e8ffb18640638165035d1e4e285818d831a248203fc45308a201fc6278e5a8bd317a4324474b8ac2227424f85f309922052311c18d12ed139619d84b1109a24820c6c9a7127901fe627873308a2136c22a846900fe06346d0423f927e265c491833a831b1a1c2768413067600d43c940c987ea065c0f5407f88a21e9c35d866d08a61ff426d818d083220bc03f823f0fba08a424c84390d7620bc24f8549022e05ec3a58e8d0c32139203fc4db08a21e9c35d882f0e7619f4229818d08aa1064064802f09d201fc0b2862302f6044a064c18d0f0e032441844e5820a05ec6e68e8d0c4e054c2728ea4909b269c49e85088193114422987fd01921d2c08281070202127c255818d0f0e136c399872b099e11a430c8e8d02f62234716870b07aa0c2c6e386bf109a143406e81f0909b24ec49e89a5134e23cc4bb82b9057a2132446c619035613b2064c18d08a21e9c39d84530ffa032243ac06901f1213e30581b290631c2c6ed40c989c613a438580c8905f019c24c803c81931e1c1ea831710fe22242f2817b0bf101fe3c380c9094e0f5c6e3831700fd032606380c91bb51ff639c88431cb51f7616482c10fb51ee640a876c8f2701bc48f89a51126056431088de8ec70044302ca5b123d17ae19d806f01c2248470980aa84fb389c48f418d8526114c2288469031a17ac169827d08f6368462786048ebb1ebc3df872f057e1fdc3438f1b057118163d38e5b0f5e1efc39582bf0fee1a1c3a8898b1302249419dc4130962181213ec2930bd60b4c228827d189e1e9a13ec27d052617ac1698103031a114c22884cf08d21ebc19d875d1cb608fc6ed83d70cda1cac39c8733060a0c2c15f87f7057223d447e89a7122a24f44c787530a8a04542398dab02c61894255832b0a160384140475d852617ac1698c4e8e1f12ac2b0433b852617ac169818d08a61144183833a8da707dc3468db50cfd151e25584b10ac109f614985eb05a60634229845104fa0f0c3d38307047d09f630c82930bd60b4c0c6845308a209f42a381db189e1e9c2a4823e8a8f17ac14982d3031a186413e819708a6114426d86250a8e181c23c8c4f0f4e396c11f873304460c1415f80f901c22b42303c333093201a40f8454784560cee627823e866705e40eb80e1096202dc583427d8c520f9c0a98b5504e7194428e423f8f4e396c35d87db0e6506361498451031a06ec1698105109d063622884530da60a4c11f85470f5e1aec3e285eb05a620e4303870f031a222c1eb418d84de040c15f872f099e05fc06783bf00861d74341868708e611e43b188bb132e23dc4c482b91bfe1d4c13983330676063412e827d045d1d8e07080ae8ebb09bc15f872f0eaa26144d288b700de02ca387c83911160f52303c1030f5e0afc397830b057223f448a898f0eaa1a0c71645eb88a211540ac454788a20a4c22a854689a7059c193423f88a2114c369829308aa11a42a2847308f211dc11f84d30a8f151c3d344d38da6151415f872f0f5e056416988391cb619b46d584ab09821a0c3fd82550ea22b2c4c5439f8cda396a11fc6d30a8a00f4740860708320e7c269823f1cb6151e41c84eb85a6056211fc7c50a8a00f474082bf0e5e1064336867d0f1636ac255849f047e00bc275854702a218640b285e48a8f0b4c2f585e502ca05ac2a38df907ad17ae2eb86190a8e37e41eb8ddb0656090a11fc4cf1d1a041430c8ea505a608fc6fc85478c4e054c272c181166d08fe083810107ae376c185832b047e0ae413e827311ea08bc4d38203127a043c0f5862701c6142a1cfc4d30c161b4c2a2860710ea223472d866d0cfa36ac3ae849f005e17940b2816b02a20b4c1eb429389da151c3b184550832139401e802f08a2114c387839f052621d472d873b0c16187c23c84db08d217aa3b1c45108a60e7c303870f09ca0a4c43a8e5b0cda106400b84390e97182c3a5475d8c1636ac3a5c49f0bda3a32149c39f0e1e1f0c149874b169a16145a4474b8b16164465744e5873e1c3c3e186bb0f5e114422986d30c0e151c26d845508d2151424c806700d20bd415f888909c91d1e2f680b689cb222c3a384e509ea189c0718adc89cb186420c84e5018e00bc746810502f61d040f8474783de05343a0c6271d291c3e228839f09a5))))) (q (q (q (ReplayFast.packedGroup 6 0x224c44f89a7134a260445c88ab11f202b404a82bb04de09341198b4f861609125a4cc2702b204141da814b16921c6c464803b0596045a5a4c2cf0d1a1cc45a4867f03ea00641758b4b85fa045a5a4c67d0e6a285c0898115002a0af43ad888d056a16e447a861f134e24f42854a1782be17940d7817892bf0b6c35d87d91c590df615e837c8197285c03f80cb1b421ecc23b847909d211442298ea708aa10640708b37140e257c2a88b23168f03e4109822305dd257e01e810512be2cee0c9814a92bf038431380f71652257c0d94b3781c21ecc0ac82d70aa232d456d87d714fb088c07c495f8982257a50bc0cb007a11442298ea700de038403f8da10e32115420c84cf05aa285c0828333029605fc52d88b711ea23e44d38981117222c40558001007a10e408984ab02de024a52dc03d149b37340894a1785aa040c02181870aa202ac730813a924b151434384b1006a0384037833b1242248c49289a7132e260449e88af1316142c04980950eaa1d3c312862702de093415e834b0fe228562018386940f1aec18087d693ef0814146822305e1032e343845108a63a9c267846909620384065833a93eb1aec3eb8229093109160fb824493e70814146822305d527b618087d280ff01fc26d49b184723ab436c49a1932e248c6d141ed9b9a07b2386cc271b7101fe03f84ec82833a7c264407f828201fc2298451099e01bc070870d05ca0b8c16e804302062684399841908d2313c3d186bb0f7e18944d8847913da1a4c2598e9913a224f412986bf134e25dc6c649ed984e36e40f9871b045d26c620984b1006a00446f5850a8e1b050438686931b420384037873308a6114420c84cf08d223044d884b31d3224ec4d288e713a2094c35f89dd862608ea4e8c1f71d3a19fa4d8cda108a2114c0a088c10c4a13a4349873308321b4c6138db904e207d400c89af141a275c14d828c8e1b03840a0873300fe114c2288419099e11a4258870d0d761eec3df8e750932189411280690a1624fc4cb89231b461b4c6138db904e20a344e4470d8e661e8c25880e1099e1c3438889b10196368a4d8c4b10e661a343698db904e2281c74f80b6935f3a8c21c49ad880e0d6a4d5c49f0871268639987bb10721e8a4b3c60b1d45250e4ad894292c31c1c37e870b0e520a9c33f8a2d141a0e6452e48d586262522460c7330f7620dc3d141418282136a45ec10311a922de39782bf1c39210e3db874e8a77010c0c3813084c701cc13880b2828313b413181030e5e210c03f82cf1182038425981411b9a39b415f853b115d05064608469099e01fc45b814108f2098c42188bd12ce010c25980e100de040c1678961093e001c26485f3135637b44d049ab8e5e0adc15d82bd057e0c2c1fa838092c3050423c8ded12c1268e1858dc705761afc711496192ce230407089608b1316243a849a191ea23e44d38981119624f444f81370a1600442c289d092cf259c276498987ea37340f3498380e2379a4b4c1f3045d259e13188b702061cbc421814108f201fc1678451099e11a403780e1118212cc4b38969093e001c264897302f223cc15b497380de03844b3810311ea23e44d38981127a227c28588d50b3629324b4c4b301c237b4582496780861644094850b1d0e02aa460c0e100de098c45b814108ee20bc081872f108601fc16784190e3223040b78dcd057e0adc47c8981116210e42558007012523060a088b708ee20bc229841909d2138c4668112917b133c03f82cf04c6230445e84ec929b23ac78682ba917b040c02181870262233c4c088bd128f01bc4a348c180fe098c421814108ee22dc16784cf118213b247bc21304460ba2466c719109a00ac74687391d2d2306081872f08d2010c48d818700de03840fb80ab117623044cb8915119a23dc4a2813b056e0aec2c8894d0a160094259888c908701fc45b826301ca054c16784cf0206210c4ae84ec92c312cc533484384c6060427648079086201a4afc71908712576021806f1d361c5a49cc4cf0a16038c2764263828222dc03f82e504c600f422a8451083213b4082833284c711542288263123b06441984263820a2472130c26104c608ba48ec07f116e050416f82e5127211dc167845308aa11440a5894d02fe18640c5891d028222dc23b882f02252476397891d056a0c346e6491d91ea269c45c87190832133c740817901c202bc13884e3184e07dc48e85e4927311dc22a8451127204140a58191105e1a3c08981d71b9a05e418687fb059a038412a81f9156e2a943f38820929b0af415f882f1297373408849498d7e08f24a3c0e101552126341872f061a1fec42482b4927313b420c8105007a0cce313814b0c321ff40d7802f0b9e059c0fb81b30626288a17ac5ed0365050635c88b700fe0b3c22a845108d2126403384e902820bd40d985f11272044c080894685eb0bd4081894712710bd6082814b03b6044a0a0c45108a611a420c845500fe22dc0a084991cea019c0348ea7059e08a410f85450d0e252408282e50296252c1998607057e0b3417a858f0b4a2d12303c40309e90cce24c80670452087c199860702220b34201494b8c4e038c3fe89d7005d252608182e91292189c0a980e314dd25266fc81ef11b6065a0e0c1ef0c4e054c59b8b55038229ba4a3c72f057a0adc47c8981124a365a49cc60b0a8a) (ReplayFast.packedGroup 6 0x124a711c0470206105415e8cad11ea269c49684490a961ea470ec2fd05d1386e10b82190925384e351802b005a1c32702c8270f0137fe3fc86dc9bf7200c40985e49bd71ebc3e588270f05379e031806901a1375e35f807106263c4c15d4897861624b44d38897002201b403889e183ee3a744f048ad83ee01dc72888ac9b93089c249495f804e00a403a895e97db01c4188824f0572026459bc8f911632604458474b89c213bc273807f099e11a45f68561007a1d2c2fa89bb81ce24c6398869d02060b5c023844b125a269c47a8ef28e9700f43498417099e24c408289bb05921d2c59b81189377013c0828937099e372406380c1033a0644017817d02e203944dd4dc986221cc434e8dc89ba3041408b8149059e24926e4c105082a0cc408b81490a960af416784471afa0ad2498c7310d3a040c16b80470aa6112c4968931134e260447a8999056e1e1415e87af022e1dac39a8e8c97db01fc34e84e1082a133c2348035096222a40278bed1b460fac48f8923134a265c49588af0896111c004854b012a0cc4072819097db138403f8469099e22a4082804f09de139c6e88bed1b9201a40608493139205225f6c68d059220545f6876f00ce1aec2494dc99ba2309c23484cf00fe22a402784e10962375c0fb80771ca23724068819d0322134c0b880e50b9a02dc0be8a7a9baf01fc6eb80b70bea039c0338ddd8d72124a6ebc24f05aa12c435c8493044a085c10f822904ca0bac5f74dd189c201fc23484cf1152013c34e84ef09ce10540d183310a96111c495892d134a269c48f88e90676195c35c849300ce01a45f6896d130601da454c0350d3a105408180471152112c185892b125a26944d3891f112e368c0088c2700da01c40fb89e19ca237224b8c1f50d4e082a4b6c04f03460a2c06849278d0a1afc18889e112e225b44ad8997124e23ac78884269b83085c17548a98e621a7408182d7008e22a415d4d95830e386a6c5c1810269362641c88fc9b0b1cc42a982d70f111ee634687b8914f229c0084977934e25da50bca170ccd35f66e888f48b831a146d184b504aa249c2e086de9af310542a689e11d26111a6b9c6851b4612d449385c10dad359e0c8840f034534d620a80471b02055a24ac2290456125265cc4170871150e746841d0216179220ec41d0a8532de32c8dff195f0ae40fb8db500ee0a046fd4cad861a0b4c1594ca1926a05dc1594c958a9616e263bc009047531c649589a5123e368a47ec2e50f4d042e027819d0216052a454c8fd1152112a62fc6110b71050624f8140838b1a14257841518ea37c449f8001038930e635a86a10cfd30b61678784981b171c2644c0b83460522604c7cb0b7101fe03f84da980b269c44b88bd882600d445e48df895e237a601c929180322d404a427580ee36d413a82591bb920d641a87ee932326944c8495d8302054c4ae4bff8c4e054c2d54bfd8e6237643b687af057a1e1478782b685871f3c161876e97eb0b242aa4bf183ee0a046da80771bb9242e4d2890a97db1a3440a82c90eda0b2408b811b020e05ec02e4b8f862e05b259dc3f507b12cde0ba805c819b1a4c00b810d109a042c06686c30bc928666fc81ee942f265c4b649df9e1a243a4b9c0fb160d253607d8b28927307dc6e448ad84be377244fc24d07091c463ac880b0c4a34ea22ec9a71159115639882d508a70c4c4a6894888a309c462f42f387a61c441eb40cb8bea132203fc2f3142e032c271845108a63a9c03f84cf08d2115416780e100de117401e8561099217d407380070206154403780e109661cc408d82bd14320adc74e897313be227a22ec4b3099e368c01a89211246269c4cb893d115e3a6422e80951cda093412a82c9101a2852492c2bd171e0b2222ec6271271115650b845108a63a9c03f845501c205642a882d708ba2b6a3b8ce4d036d0bce06584b308d2133c22884531d4e285c03f872d0f66249423b847909c613a422a8b37059e281c19982f30aa20bb43b88d351c9a37e426485ed013d0bce22884531d4e13a450b807f0f66032c25984cf08aa11a4396892508f211dc59b8a07066604141798b3a8667038431380fb16520bd458442f3820a01fc50b84cf08a211542298ea708d2032c39687b3124a11e423b8b37140e0384259803d09c610641798333005e052c3d581d702f2132458447718f6618943fa87711ace2fae2f7864897c700f40894b8f86220ad25bbc167035d2dc60c9814c96a30b244068e7b168f19b43b74a7d858a046a50cc6bf057a0b2415b825106223c4a50bc0cb1b4212bc22884531d4e133c23488df91be368a4f9c0e313ab060405549c9843208ac175484d8d1a2132179c0e103ee07d413889f305d629f44e442ed85da085417940cd8056042c08680cd0cfd09ce40a8766819710640658c2708a6138c27484511d4e01fc22a84cf04e6368423c85610956038450b82d70aa2001c44f8a19168e275250bc561098200f43468159142e04140a58113022e064c0cf8b4982fa0b2250bc1050296044c08b82c505d607d433f87350e6e285a4afc05d0cfd09ce0658c2708a6138c27484511d4e01fc22a84cf082612c401a80e1113e04145a4815902961ae424c8e75045201a4175895f032638b431387b504e62ca25a4cea7083211a423f847d1691227e03787310206010c16b88bd112e)) (q (ReplayFast.packedGroup 6 0x1ccc08e807f01c2236424f84f10c16184447388c10d76189424b806913ad236600c86931971205e087807f023a11a42b084ab0a2a133c022869d089624ac4d2893b01c2143233ac10f0d26105c08e807f08d2120433a87330d461c343df88e7003226ac278467581c2133c6d6892b134a24ec2b0811b89561432087c07f023a011420a84cf08d2046c08786a31182152c224892b134a247c6d18e2c8c0b01cc35f8ec88a430af408b441f820a236208dc07f023a043c33a8c050c0a116c28e85150a42205c35d841f00ce0b2408d8dcd096a18a406f8b06917b1b2433f48178c0a043c33a8733059201fc22d84d709be1da43b58805102e1ad474688f48c0b043c33a8c05023a11a462f851d0f7e248c6d18605117909e613c822e98bf043c33a8c05023a133c23488de980b01fc4368e7a92631fe435f85c08ceb01fc436867491eb107c033811691db23d447c89a7130224b4476844b0cba08ea33ac6751262147a511c6a3059e26bc2b387a8943f01cc35f831104a208ec78482b2935f1a8c16782d312c3313c517493180fe04fc497c6b90e5119d633a851e9247159c2dc4675821e1ccc35187bf11ce01fc08e804508d2386c278841b0ce9239e30886170f4519d634687bf0e661dac15e8dd91026309c35184cf0cfe1b4c18886750206388c4738c4f0cbe28bc22582cf194119d600c80210ace039c19885b90cea193c0ed48e7857a1a8c20a81031c460ae462788f50f46269c2a5892d0891043e03f810f10db116c28f480b8d761f62087c80b10da043c20d807f023a19d4278851e90db11a403f84cf023a21b428f87cf0d7616cc234807f099e0474022869d089624bc4cb88bb1c36124c031815906620bac197480b88d201fc267811d008a1a74638844a821f043c28f46f781be0242087c10f08d201fc267811d008a1a74225892b134a22ac436810511b21bdc234807f099e0474022869d089624b44d388f5094e202a46cc117022a00c40b780e100de12c4049486d808a1a742258c051259202e33e8731057a1ae4249806300ce00bc08081050e970b5c15b410f9c4201fc08e810f0def13c433ac60b18bd043e346846900fe133c25386f70cea1abc249806300ce00bc3b58105021e24c237bc49f0bc2177c3468c270cfe1b4c188832b0962287a21cc2550ff21b8209fc2251b9104763a584e100fe047437b886d087204fa3ffc025029104fe09f874b11b21a4c73886f709c21d2c46c811d10da189409f8693082e1a8c39984ef1bb2205c3248707145e1ae44b082e4827f13843a5811d0dee21b403f813f08731aec3dd8497044a1ca209fc74b0d461ccc46c84170d26274418886f704aa1afc08e84ef09ce01fc26784691d26152c2b68439106e28bc1728145027e239c4d288ff06221dac6ec82bd0fe2202c3ff83530bca0c940b7807502d9239e20a892b11ce31dc224443989c21d2c46c811d0dee21b431286a30e66105c34989d1062213bc6ec8923003210e44d78e9f1446334e3f3881e924721b431286a30e66105c34989d1062219fc0c486c9145e207c1728e9f0bde0c942598cd290db1a8c39987bf0ace379a37bc11d009e1d2c351873311b2105c34989d109c213bc03f8e130e1a0064013884d12461bdc73a86bb0f761f0443684970c4a0894034896d1d2a052c3cb81489d2b06446b383e5145939d63a58e748def1d2c35188d90e66105c34989d1023a1c344918019109a009c709804f09c213bc03f83111d2a1bdc35d87bb0f2e21b424b862500d2288c4b68149033a0c8a37bc74b0d46236439984170d26274408e870d1246138427784170032213434984391bb2202437b824f0c4a19244fe4e958622009c3518733118218943248a231d2a1aec24b806912da042c1914e958d461ea43d182e510820c92491c0190d26105c39987bf1d02159c21c87a9102a200c37b82e50622093c474c32513e1047646c8693082e1d2c270807f099e11a408e892302ae24ac4d2893b11d21aec3dd84971d32019c255843891d31ccc4744923823a2364349874b0e661efc474c2c90ed504763a586a30e66236420b869313a2248c35f807f099e11a408e8157125a269c4748982823b1a8c39984170d26274418880470206105426787bf0ed60af4749854b0ab2112449689a711ea32b415982cf02393a4e35187331bcf1c1c3d1492391b21a4c20b874b0d4613bc03f870d12462054740854f1bce15e41648e469d031a4c39987bf1bb1248e3a586a311b2105c38680190e661a4c4e884ef00fe0c44491854f1bce15e42ed85dd065610e412786f513e1379e00c8693082e1d2c35184e109de230431289af14a1248e35184170e1a006434987330f7e3764378843891b31d2c351873309c213bc273807f099e11a422d87bf1246159c3d188411bce1a1446c84e49bcf1a346ec88130a85248e3a584e100fe133c23480470962379c740868507d6368c48f8923134a265c49589791d07112c732c65d0db5379e27084b100fe011c3a586a3082a133c2348de704aa368c48f8923134a265c49589790896112432e854b1bfe23026f3c07f09c2386c3a5845b0f7e1a8c39984ef09ce133c234868d1cca1a34613845b0f7e1a8c3998c4f05161e8c35c855909263764401881312be17940d08de69d03116c73dc7bf1ceb1ccc7104e659c461daa724c2290456) (q (ReplayFast.packedGroup 6 0x44a7b9c2530d7e01c43418271030e08e44778e27117e25d405480e11ee3392c3fa86d890271a34409876c9edf025471482389edb3a144554e0b84e2382a7b5c16f116a024a7b4c18101be02a27b3c7f51b3e3d9625584329ec711b46d14f619da638427afc0710d7e3d76129823a9eb71a0c20a8f599df23d5e4ba88d09e4f1a7416b80471e4d3d561d883df07ca05fc6e6864303d5289e0c183e5075d1e861f187a11b72289c15384089ba719542c98dd308993d4e3df876a9a3311bc2688d189ea31a0c12a80350a8a11b425a875708513d3e3e186410b793d3626886a31d3a20dc7a5ce510e253d263e18f478c8a16fa25cc4b909513d167288f4380ee3bd27a0c7c30c8a16f279fc18701513cf62db87970b7d370e01a84b11b860cea79dc643032e03bc0f44b7d84de38925b9c6a3189e309c1458712853f0f845b98b7d053e101a79cc4b51e653cde12785931e6b3c7c3664f3380e21afc04c8e2904753cbe4ce8913075d303e3d9846f09a2303c68b8229045a1f5a607c0e108de134457d8e17181d3cb601e8f298e3210da793c44d1bc23842792c19102913c8e321805e9e4322d449443498d0e00d421589290ba222d44c587550e9e0d241a5809899c30114268846b19c23c7e235833a9e3b1ec47164f199d3a0a0c49c4f138ea2258c4c94f0b9212263a784c04f126d3c1e02284d108d617aa14bc03502e20394258846b067624a445a8093012e01b4038824d04aa36d47288ef4849300f444c843301ce1a0433586970e3212ac2fa87fb1dee05f4124824b052e09b20a3c33d028d3c0e38c84bf08693c062278e790155362e0a98d8a9dff26cc4be4ed38a9a3b4a0d8c5671b1106a60d885d703513be635f84ac9def1afc76a8a1712f13b5635f8ed48eaf17444c5883112f21fec6ce87569de7064479844238846322c2264ef185b2060c09d4eef8bc60272776c6a90ac6117a76bc46b09a23b5a774ce090aca1182773c4af08e231da771c66b0e253b864c289631d0a26e4054886704de3b7641287129db7378422649338b7e16dc3d7854b0ea224cc227498d8516035a499c93313193b6632085be9047208c2e6881a9daf12bc68287fb1a3217cc26185df10413b4e2a585511c121182766c5d50bb615e2764c2771de93b1e14e87129d871a742234ebd8322053275bc8c71cd1265603780df1329275603780df13a907ee0fc81fb022d22a60b788f290db01fc43688a892b7037c0d78185151d22a623484cf12b622a446f851e9c331fec2e048a980fe256c02288a9021e1a1c23484cf1c3239a428f425984b209747414eb5803a24e2741c6a3045e239c1738055041539a62b3806f006a12c419d85eb01c2247c494817f1d0a22d4198814d015a0254172826f049a09c43634e1992b6043c34384690206236c28f495b9152043c343807f08d2133c27384e109620cec48f8929124220c474888b5127a25e44ad83eb098e38640278567066203040c880e50a16025c0e48a669c330fac23480471d05256e234810f0d0e138419d8921127a247c7758929096222a401a807f099e256c027856706620644072850c92b7309c3978415008e040c453806d00e2394477a893904be0c2c70c48a9821e1a1c03f8469099e1a744548045089624b4490833b0a3d22a603f869d021e1a1c23484cf09c222a470d8e490676256c734891e9b2b1cbc15f8d949d2f179439d85429d2b36d403b8e93850224e23a5c1030e9539d615f83e102e239ae77588ff069939a6748854b088d3906022854f0267054c0994e3d8e5e0afc3fd87569c4720dc3e187a29c1b01a407e4d958fee1d424d3c6a30e7221043d149a58cce23e24cbc6bf1c7926560c280aa930f01142a98d94930324cc4be496f85aa22da4adc04f020a0cc40a782eb0345245612a8dc4846309441188b3d0b363092489c9151225242648a890891cb2454472401192b60042471c95b11c524ce4ad89328ccf2604333462d930218b244dc997113525564cb895492cb265c4ca4291934e0a424b1c9a7130d24864d389209203269c4804893934a224a451c96512c5199e4b786668023228c008489b91360042449c893002137f67048de69bd71aa46f3c46500fe24aa19fc33f1c49233674a81a2805b00b446647118be61c426ebc2531bad257e03c895e9af31a746bc495d81be25723aec75d0f85033601680cc9b9337ac3df4817808e205a6c2c69d1b0932b60818cac9b2f1a8c386453f807a14fa05dc415017535d601e8e409943105c6ba41698fda05a2468c6bf11a131de2098ecc8853104c21444278826109a215c4130855108e209842298bf11c46cb4c0d80e637f2227c415089d113620a844c980b01147064449882a1122223c415088d13ae20b84ea909b105c42648c18d4623024f2ce6900fd136603c84d88867105c21943ed882e0fb223ac03d08e910de20b8436886b105c21a49ab9c1239aa232c41908c924ae20c89e488c310642304899882e2262360ce9d0d8109260fb8248849707dc125476580861d92101c1f30405082e0fa820a8953106c25444638832118a22fc41908bd09d60fb827491eb1a9475348e784fe09dc117467584a237fa08ec0630295043e08e810f0cea158428ac07f0a2a236624f8c0d09e1205e08182d70aa604da302c2510c0919d60878675102e147c35184170e1a) (ReplayFast.packedGroup 6 0x3e923a9c5451f0e38b42e887f70f6e262c3a94fcb9f96110c39382971f9a3cb43438f891fa31b34734c04508d613447344f899e5a1a1c2218727052e1a747c44fcf802a039a7e6c4430e4e0a5c7e680351f0e248449e8fcf0d993dc634e82d51ee13f3e25880e109a23a847164fcd9f9604142218727052e00f4781846f01c2134457d80fb1b9a044471687b71a2e1c543ee4fcb888636d412f8e371f0b110c3938297030e3cb43438f849c6f371c1418244852f36d403b8e511dea24e4126825f061638dc7ab804f0d0e036c0c882970d9938de15f872f02060ae47758e3311fe264c71b869d0aa60b5c78e87849c6f38b46e58e248e4f110c3978da70d4a118c22f854b1c1238dc12f82bf0206010403787271dda3cb43a58413006a3bfa393c4430e5e369c352846308be152c7048e3704be004c3938f289c6f040c020801d1b6a1b1c41e8283061638da705c1871c153f2671a813a9d53061c7544fc7820237540824f3b82de05c479d4fc58ab2157c2f24fc3809e01dc1408fc18346036a7dfc0470a9e11327dec10300863e963a58eff802223ea393c545006a1a1c209806f057e1cbc08180431dfe18b44c587550f6e1c9a7d1c72f1da61ecc3a582d71c66264c3c24f878d0e3e1a7b9c46f02ad3dc6343846d1ec2151478b84289eaf041420b803d1e1138de0c382d31c1738dc09d4df59b8e09121bec2bb056e0c2c1be44439bea110c39780711eae0afc188824f0d4a369c22f846301c2152c7048103057223e47758e331c020dfc47f8985136e264c30282351c1638b4613826f0fee0cfe19f83529eaf01c46fa84431eae1a0c3528da708c6004c0208e091ee6040c7d28eed1ee23e8a7d2c4431eae094c6fa84b30d4a118c70481031b4e010400f801308be152c07082d7022605bc6e68097030222ac76f813a9ecb03e45604f5780e237d422186a51b4e118c0708013003e01047048f2d020600d42588fb7115e3dd40494eff8d0e11c446d445382060b4c2294df58d9a1a0c35f8fa51bea1fec77f8983007a389c4ba8f651da920d618c88349beb3e94366825300e2110c3528da708be118c2a58013003e010470481031eae0b5c7b88433022612ac0b78dcd01be37d46c54f718d06104c25a80350a8a229c494842a9eaf110c35284631c12040c3668da700823dcc009825300e23d5c7b884371f6f104c01a889a9f4b1b3435f8fa51306389c7db4fa588863ba408186cd1dda0b5c12986a51b4e117c23180430a96004c00f81131b9a060409d8e5f1ee13ade7048c218d4a118a221c72f082a3adc34184430d3a3be44ba8fa518413eee14580da9dc719a47714fa58d7e1a0c1298fa498433adc35f84150e5e1a0c221869d04a63be44ba88d1007a10cc2558c209f73187c2874f5b8f0e3d6a7dbc2510ff61afc34189750db13dc635f868312f23dc27dac54b029d210e341884291e723cc15c4fb38ace053a7b3c55f0c39110e2218eb71ece1a0c7d9803d1f473e8c12980710d7e3e94712897504de389c11c4fb38d063c7c7d8c8311ef325e4468444388863adc7b38f5711313d6e3e188909eaf19ac12980710d7e1a0c7128f791c95308636f87f51c95110e75b86bf00e2094c7ab823904de12d47b3872f1eb6389472584430d961fd4392803b1ae609a421f8c13184217cc2654f579c4e3d5a221c035096a1a0c20a8e4b0fea1b7c6b9897d12fe110c75c88a70132040c7c94faf820a3eb6160811090871fd44214fab82763ea62a585ba9f4f1fd46c74f6786263adc35f8683082a1cbc0388253047623ac7138a1712ea23447b38fa589661b6a7b3c03d1ece392a7d1c66b086d3e6e0b780969d6f3e8c34e86cd1f363adc796824f00e21a1c01a84b11e3e33844948297116a065c04a828b01ba035a7d1cf9b1e5a3e8603886871f053e7e3d88d949f3b3cb43438f1e9f371b3475b8f2d049e0c4415f86871e3e24a471689091b953e660c280a89e0700f47814d1189a234427cbc8f91bbe113248dc2d312353d562ac841c9d6f3adc7964f35832235da75bcf351eaa1a1c75b869d020a1cbc3668ce11e3e013c71681a3123e1ec41988149132230b62a58c2c9f2b05d40bd85e49f2705bc0734f559d6e3e4c36649138f62209c3c2899d12263d541d64f9385aa1a1c34e872f1e3e247c4c88e2d1c0b1ec47024f91857a0ad27c7c6410b6d3cbe79787809d6f3adc7964f8d926a293c0564e8988de309c7168b731c4a189402284d101c209bc744850a9f170a9407f4eb780e21a1c75b8f829f0f151423684289f07309c5b98e25008a09bc3668f1f09a2038448f8e8501593ade34380351e6a04141898e2d1d6e004c7c3854508da1edc214891f1c4e3e0c11e865d1f1333843664f83806a11b4214892112a638b436686250b52152c7c1814a9f0f04142b3814b02fe3e0c7c2cf070d993e0e7c18e2c9d6f1cbc03886871c5a00d479a81051d6e1edc2a2846d085224a42e888b513161d5415e86cd006a12c4088816f1b9a03940494eb79f0a0114366846b09a23ada7c2ce2d0ace0414027814b1f070644366846b09623c7c072862b12423e0649e85129e6b3cb4023810300e2105401a8687114e24a479a4f7f82060b4c18982ba9efb106402989369dff09543fd8683006a12d42a286df1dfe10aa7bdce2712ea3b527bcc7f51eef09bc4d84f7582de)))) (q (q (ReplayFast.packedGroup 6 0xb4c7eb80771ca23bd449c8db706160ff2069c33f082a0a5c34184430e5e00f429888990cd21a5c06987fb09b204147ab8117008a0b3418285bf0b76152c2b3869d0b1a24b422784d10492190a2c6c2bf1d3a1cbc719896312de1d4414187b11c9a1c4a26cc7fb057e1a0c397804709b23f441868cad1dd623fc4c287510f5e16347d48e348b1b3f4474e8e5104aa1c4c6e5883689b33a74397869d0aa61d2c47c8eeb1c66377c4c2899301761d446c287b1104a392c38984d11ca1034e01e85310866226434b868b08863a7414b84d9020a3d5c07381171b9a05d40bd836105820dd471b883d048a007403e827f11ce132406983150a5e06bc2db814905d6159a26cc03d0a6210cc25588990cda19a419f84431d3a0a5c39780470b1a3f4426c8597097a12dc667854b1ca6346472d87130f4608143e482e89a33211c4208d059f2a3a345f14ccf8e5e110c2988899007a10cc19f8047052e12ac2c684d90b2e01bc74e8e4b0fea3f441698103082a1a0c75488cf119625ec3168e331d760adc18582bd15f62d66012811695f73bf441e45979fa20b4c255866d0cd213442cb854b1c4613cc15488f701c22b622cbc2d3008e040c341872f1d52233c4658ddf12f638cc22782b70cba1b5c3fa87450e9a1f0c6a244d98cda19a401e8e9d00ee39441e488670e2624e42a58847106e13cc72984d9097a0c6a2c6c0470cd23a74341872f0d3a154c16b83c90b1a113c26885971c6e392c12687f50f623b143c245978e4e1c84717899b1b0916362a980471d3a24d46ef8e5d13323aa46c282831db914c601e833f08860a5c2c682bf0b2e3d5c2988fd1061a2bec7258fe3131e242412a8dca95f71fec23784d11a32333c431c7e71b6114c602287fb057e3a74341872f0d3a3b4c3d98751130a3a444c88eeb1d92113c3bf896f1c96209414188230fa21c4c6348669014a10d42988b2e8b2f0afc023854f0b2e3f441868cad11f23bac12a8ddf11fe372c7ee45978d3a3e8a2c6c33f0b2e15343518f85007a110c74e829715f634147258fe30fea1edc4c289631d0a26e47f287130e3e2094431858d0c5216447b087dd16b12bee2218f851eae01bc19f85970a9a3f443518045020a00f420b8e9d052e1a0c0fb872f005e219c0258afb0fea1edc7ed898b12823f847708fde9fc311bc26884b31d31165e2cb86a31f0a110c74e82971fc2341472587f50f6e3f8c4c289631d0a26e47f287130e4a209443186291fbd3f9e17389709fcb110c7e8833f1eae011413782771f323f7e7ef80f301a53f8e72587b7052e1fd4082803d0d061cbc7e64d05888601f47c28f57067e0a5c23784d109663414264817b0f553f862218f851eae01bc2cb8fd10d460cfc0228105007a105c74e82970d0607dc397802f0096219c57d87f50f6e3f6c4c28e911d923f7c770c0df030a18a41f28ee09fbf00f42218dcd1ec23ebc163871f1d053e6603780df1f313d86082894a9d93011423784d108912bee7258f4d08de038407c8afa90cf3a7412b8ec88b2f0cfc34e84431f0a3d5c0228105007a0a5c39788670b2d303e18082ea8b2f1ecc34e80451d3a0a0c71b824d181e392c3fa84370cd21c4c412877f1332264c4c88ddf12c626dc22688430b2e218a433c2d51ec226644c989911bbe258c4db8c05089a219c7254fdb820a00f47e6c5210ea1219e3d986830fea209c4218d9b0b2e37341f288669f0b110c19f80470a9e1cbc01e83c91f0a3f4475488cf1bbe3f7408182d3119638cc15d830b1dbe061c20a829700de3f3431680251fb53f767258f4d08de11227e6c6831f993f6e037897b06fe011c74e8683107a24e4126826f015203840438e4b1fa71fd43704f85867e1a747c243c982063a7403b8e511faa24e477a82d306160d7c1b182bb11f638bc09d817f01b6007c088433f88863a7414b872f0d4a369c22f84630a9600740208e091fa60f247768cb1057e1fec71a874b05063c647758e331dea0c2c47f8985136e264c126833e9963104c0818fd51d52233c037881b806a18b21e4c6a508c63824020801d08be152c6d38e9d0a8a3f5c1418f191fa23f54389832105ae1fec72683c9103632c27ebc5450e5e3aa446788cb0ba2258c77388431c953f4e35284631c12010400f801d0026117c2a58da708863a7414b8fd31dda11d444c869702263f5c15f8e3505063bd47ecc2a304d93f5e16b8fd51b9a061c17680df03522a1c07d85309fa71a942318e0900820074009845f0a96369c2218e9d052e3f4c15f87fb1c6a0a0c78c8fd10e260c843d982d71c9a0f246d887d1198138d66568e351d513f4e3528463003a110c7e98fd59b8e3c627e9cda700de1a942318e090206010400f801d08be152c2218e9d052e1a0c39782d3030e3aa446788cb1dbe0dfc71982bb061624e413780a901c2392c7e6c7f51f993f4674e82831c493aa60818ea89f9b1edc46e89851b3605bc6e681530302037c31481d09f970f541ec82cf02fe04ea0adc7fb057e040c341872f12ea25e47e58eeb1d7e32b40ad87509f971fec15f86830e5e25d44bc8eeb1d7e0adc3a882cf0f5e10dc3368a2e9f13001c75c80949f0b3b4c16b8fa31ec20af44cd8e2f1b1615527c1c30308111d4e2358dac8e4f040c4c342979f960afc3938443052e1cbc0378f2d0d0e00d43a98f891f063e147e84fa58206) (q (ReplayFast.packedGroup 6 0x1dc1fe8fc3009e3b742a58e9d1ca2230477a893901aa036c770835901ba064428983e50a7233b276ec81718f2034c6d7846d196209247b1891f1d220ff40278077106225e449488b5006a12d43428e5107d6035406e80950db6002432e844c87fb3efc023854f0cbe3f4416983fc9963034c6d78c790492205c76981398d3a1cc42368f63123e3a747488eeb089a3efc00580451f8601dc72882d5027224e263cc0d3059236bc63c84610d520dec081846308be004c00f854b0086104c01a806f0522232c099894a98f3034c6d78249082600d46d3806f18f2368c4948eb718f7040c02188a698f309246d3806f01a636bc01a84b51da61a1475b841302060b5c02188a7052224a4465842b0b3e04da1ebce91056324ec286424981a61a3440a82c907ae034c6d7824908da00d43468815102e097c16484130e623b4c34e8c7b008a01bc226892d1bbe0a444cc876f0f5e1e1416a82ad0562371c63c4c7b9b6a3d12605c789113f26644c98ddf1c663b72124c8171b6a07dc069841904921ab63548db88493034c6d78035102a0b242098ed3196201bc3568e090492118a356c73102060b5c356889e849319cc124481781a636bc40b8c0b18f611842368efc9e471a8c17289609dfb3ec46d14c7b81a636bc6058685102e104c3988eb70d3a3be448f8f629817034c164868d102a302c1eb44619c1215d42304c0b9da61cc4605807301a60b246d78413006a3bf4236869d008a11344968ddf0522266476282ad18f63c4e26886cc9dfb205c75b4c0b81a6205434682c918160f5a519ca351466365a770c6290c4a026c00a8f60918b013c17288c49817205c027810501a60b246d787311da636946d3846d18163b144cc89931bbe38cc226800b05760c4c0d1828b01b6005408b4edd85763b5e005844c9d8b1e143da8e2c9ca700540884db18cee0922605c04f020a0b3c16a8c0a9963034c40a868d05920a5c339876c902f034c6d788171962040c0218d189a7f05fc0f34d1980e63edc7bc4cb181a636bc40b81031b4e011c4814afb81a6244e16481149207104c03880350ec63d8a40dc6a30832118c0108d96902f034c34682c9102a0f5c069881502060b246d784130e623b4c16b881700e6010c40d889f8086040c46788f909b204cc15d8dcd06160e0240bc2d71da61cc40698daf1b4e36942368fbf1bbe38b44cc87b50f09165e41c8ba489b3010c0818ea902660fd2221c30b113d0f5e399876c86f71aa414b433f87e20c041eb429780a6118a124c8150d1a03ae164876c81a71cbc2218297067e034c12480eb057e0dec26c8ed70b2e159c7e88e4b061a0f8c3fd868304aa0d3c4818ebf0b761ebc3a84597867e03ac0698297088609241bd84d91dae1fec15f868300de095425a8035102e25bc72585970f6200546ca80e7131605bc4588098902f00d425a806f11f23bac4588f05012a037c7914597852e03ac069833f088609241bd81051d3a0a0c77a852183f63f6226cc7fb057e3a7403b8e511f86013c12a8939061a036c0c884d307c21fac1a7871311fe1a8c775896e86f71a0c1bd8ed70a421a8c26c4521857e1cbc3a58eeb1c9626147cf437b808e040c3fd82bf1d3a1a0c39780771ca2095449c830b057223ec7758e2f11fe26141a787510f5e1364351855305ae205c3d8813b037a3d1a075c29708860dec489833f01a60924290856701d63f440828597003a005403d814b0226373418a81ae8b2f034c14b8443067e0924290837b0ace041443385970226004c01b803b02b20b7c74187c70b75244e2218297067e034c124852106f6159c21180ea8b2f0a5c2218e9d06f61a0c19f80d3049214842b380eb0846392c3fa8035096a01bc0228fd102de373406f8185012622ac75c8e8512fa02a457d826f06c63bd2211c46b09a2237a075ce9d00ee3944027842310ce3bd406a815908d6096c38f80eb05be0b9c117437b9226152c2218249052e0cfc06985210d3a210c341872f19c20dec16a8f8f008a1a7434187f50f62209c3c0899913260dfc2e889631b46165c3a8437b896a041474e8fd51c6e392c00e801500fa1fd43d8815902261c7c16d817b06f61f4c2658d3e92270cfc2218249052e034c290869d108604143418ce11962392c16a869d0d061cbc3fa87b112261e1415e8f1292270b54341869d19c200d425a806f008a105439787f50f621e144cc89931bbe22c43168963089e1d441578115122605bc05280929a2337347b08faf199f0b1c1174cb19d3a3f5471b801502260dd408b48439d3a01dc7288ef5127216361af853186c60452290c4150e5e040c02385211fa20b4c298858d05a6011c081841500de00d47db8011114e22ec47d8929056e368c2cbc2bd087a26542aa458d820632c4754806d1036233a298c6a31d3a1a0c39780771ca23bd449c8713049a0c2c41b84b505761fd456588f88a43011c20a855305ae0ff4658806d004a005401a85211f490ff60818e9d00ee39441e4893900260c2c06d82bb02fe3f22124c0d3067e0a5c12482bf1ea1092619f80d308da151422182970e5e09241fe84231ec617444c588431a22392a211c6a31d3a1a0c03b8e511dea1c4c1268db7106e12d441887f512f21b821fec46d0a8a1a0c34e8ed307fa011425a842287fb3f0c01a8f70849311b474e872f0206011c2a78f271fa2) (ReplayFast.packedGroup 6 0x41474e82830d9a0924290824482db01ec0cf831f049605b21bdc0d30272067437b82911dd21a7439882491b5e104c1bd86f70d991c863d7876a8def04e40ce8ee90d3a03c403780d31b5e00d412484b101c233843a986570d0a24b4613845d1c06024c04a898302de093414184618f563bd214fc44f1bc21dfa0fdcde3089d067639880f100de1bda078c0d3027209246d7846100ee369c4818e9d1ca2369449c8ef5061622a40ce829f020a013c0fd80d501e209b4366429f85aa1cc46d38103057638cc4c987211b090676069824908c2240c6d781391b4e369445482d500ee3a747288ef5049a24e4185846b1816013c06d80d50322067426982a101fe05c42e6822902fa0a7a605c7310206011c2a98f97057522a603b8e9d1ca23bd4126893906161cc47e1810305ae011c2a982bb11f23bac7198ddf11fe264c2268d850f0a11ac7258f3b10b221441a847a191520d422fec19701ad118606981391b5e00d4124841300e20c446d384610f7e14c408180470f42229c5b985fd1252249e3428f1e8f4301c401a84130206011c13e8fb70cc223ac4c145fd849e00d45b98f3b1e7111866d38249049e0c4403880d3027236bc01a84130e6236943d0846b096211842fe89271c5a0b546d2831107c6209c512854b0b76247408587cf08160c8c6634a258e62302a493c04f00e20a2c0d180db01ae005406e8dd1166e02522fec73102060b5c02385fc8f433694398824901a636bc20986cd1c960dee34284b50ff23bda148c7cb1db109f608180471dfe3dfa09cc0d31b5e00d4124841306f611b409c829100de011413e8fd1061a1e8425a82551b46247c49488311d22242c44988b5121225e404a84231c961fe41f18d9f069e112c15680a3014a0eaa3d0c1390522034c6d7837b08da1e8213ec2910272034c6d7837b08da0924493860504fa368a493c0d30f433c4c51942918272034c6d7837b08da092448182911b461afc3b3c91f1c4e260a148c0d31b5e09241bd813912060a44188846d1c5a2dcc1f187670a9624743d0871b0b9a173c206832b198d2476027891c8f4309245b98e2d07c618a438d86cd081a194c6764767849204e45b98e2d07c6309c0698daf06f6240c148804f020a093c351846d0ece0b1449381910292052c3cf87a11d8e1024512492781a636bc1bd846d02720924481824f05221d9c1628b731c5a0f8c0b88629124e102c14f85f119d91d9e6138b731c5a034c346804f020a1ccc1248813124e06440a4814b05be1e5c3d087670de627e2493cb731c5a092438d892692071a8c39980771fa23a7472889391dea1c4c151884109a6036c01186d313a21a541364291808e153c081846d006a104c0388311049e240c4538dd312520a4257dc60d0c99249e1f18629081a33b467586090c9904e60698daf06f611b4769869d02720114226892d1d22248449d8f630d9a12c407084d10a190a4619d86cc82730dec34e8ed30e62034c6d7846d006a09242098291124e3f0c09c830d15f5249e0698daf0826092401a837b08da0a4434e8731062211844938c1105aa249447c8e010ba23cda608c0d306f636bc2098249006a11b4148869d08c2249c16282cb184e1a34127804f03460a2c71680db01ae1ed40138029196230443ad87d90d3e19fa658c2a104c9249e069824906221a7476987311b5e11b44938afb85aa227c7624927984e034c346804f020a3b4c6d7846d03460a2c71680db0f6a009c01489270e2619fc38a884b0e6e206c2bb8d20924f1a34339869f0ed6206e3ec830102910a4634e873102060b5c0238fbf125a38cc14882bb00da01c4185830d1e31118620984b5124d0dee57d846106f6010c354845f0a96034c6d7841300de040c01a862d119e3aa440d8d191fa131e63988fbc95f7369c75b806f0e621bde0698daf006a0924209810305ae010c7d2862d112623e445582bb066e0cd404c84b500de1cc40698daf006a0924209810305ae010c7db862d1f4a22bc47c82bb066e0cd404880e10d990c560c98148852f01bc0b886f684f3389414382788493034c12482c91b5e104c01a8297062a3bb439987bf008a388425a843d0a63159c2dd443d80de040c2984315852e034c6d7803504920b242098731062a1a1425a8afb020a3ba408b80450d3a04545fa8423002a205c45588af13223a1477c88311b463f5416a8995087a392c413878895f701bc08180430a63224c455881702290c5614b806f0a621a7418a453181a60b2440a868d0eda19cc2318013003e045a1b2c3651de90ff603b8dc71d250a5e14b807701a60b2474e8e51127214c477a429781a636bc14b84b50d0a00d412482c900e2094c35f83fd0e661efc3b487f10dbe25f475c87a501310ff614b80d31b5e1a1420987311b4a3d6214bc0d304920b2434688150ede1db43d787bf0f9619cc33e872b1b4a0a5c18a800d00da01c412f8bf1111a0b5441382bb1e1e1e0218ac0d304920b2434688150eda1cac3b787cb0f7e1ebc6d7803508260ff4082811517ea045c0b7817502f6005418a862b08d612c40728093097311747c043158cee0c5425c805c87fb040c02382d70aa6229c4ce87848493034c6d78c79049212d401a8f63125222d41fe8afb102f01bc0b78dcd01be024a1fecc790492034c6d78f63124224f448f8e91096a32c423688170592))) (q (ReplayFast.packedGroup 6 0x73c03f810f0b6a16cc35d87071441073e0e585b5039e037427a81cf01ba072c03f810f08061c1c59341cf839621b4244807f021e133c2da85b308d2073c39f8a2907ea2b3c592448f8fa61a8c20b814d05ce1e3c72a822f0e5207cc2474b25822a00f45f180e7057a040402382d30e5e0adc6be8448959f0dac0f08373159e2c6c3a68b24945313d448c817f1a4d246648c885b11461c1c5ed4919977a228e07c80c0839f1ebc3e184030d3a1cb42238ddf13321e143bf85c316a620ac0e78af090570b3c0bf81270299170e2ff8395041a245c48c820f114620ac2e1862e839f2ef40eb803d05ae039a0e5c5b3145218ac0e581cf11162d4a514c86d091216cc5148a6d1f162d4c0e18c29166928a643684890b6606fc0e68a291f162ef4614c0fb018128a60e6862b14512e1e6e68a2b945613fc0e58b5e945718ac53681cd1453222c5784a218d46309c31587f71ad617dc40e87390fce396c510886d09261c4c03486eb03de0f341f18a2b145219fa510c6a3184e105c38c89d10cfe0c445104b278d7616cc39f872908d20c1c5938b870e7e18ac6e6886d0d760c1c3e984091f423f425c3c719170e30563788daa970f309c5c386f906de0bdc3fb82bf190d2e1e613862b09561bd45c38b89008a134407083d708912e267a28dcc970f30ac4298c28964f30545c38853164e2e242828d390dea02246154b87964a2e1c2828d370dea02246144c158de21bac6d5886d096234b427f8b048e7f18ac2da85b30d761ebc11187d30e361fd4151829d054e0aa40f88e591ad6208c80283670d9212cc39f824504a630526b5cd6b10b633f272cc7f510821c1c8028e5909fe352a802c5f7103126ee01e89baa00707dc01784a30991400603b8e5101a93ffe3d7876f0ed620343da87329ffb054c7fdc98317e93fe6081813a9fef11a42368dae9feb152c2a68fd88aeb15d46f54ff385ca05227c6cec909a201147c648118d3a07ea2fcc8110bf13fc60b783529fdf3bac4c2875483ab19fc4e881d5184d1ea635187a89fdb17842784fc980fe3f227f5c5711fb13fa62a585510a9e37aa7f2c0431d513f8e1388fe083ab1afc138807303aa098a7f0c07304713f7e6ef89991b093f76627884b0af53eee012801f1f75287e15f8a1e9d830b5c7604fdb8d7e38fa7ecc6a51bcd3f5e34e8dad088e133c7cb44ad882a1a742564f7f8d523a9a710c103114d284612f8ef490073f2435480350826309c5b986cd1c5a35ec63d84b101c2158c4a286250a250e264368fc90e66106435486d30d1a0c4c16988030712365c0fa8fd71421200e6138d7a87131ccc20c86a90da61a341c48db90d860c9440a80ea871311a44368fc905a61ccc20c86a90da619e4015801907121e4440188eb10623c343668f7f0675200e18980710e2609bc11a81170226093c1b0438983ea1a346ec876b1c42200c70e83889faf1e5c70e876a9eff19647bf4fc98d5215d4704892a9b9f01bc6e74fc1911a05b250bc72f142d0dee1bd867e9f7b36d46e3825f10793ec632d88929f5302b47d1c89b11753e7e12f82449f2f013c1458fc0846f09bc11b8e509f231a8c7114f8f8c2a15ea7c2c2a104d91d2e398874a8bfb037407285fc920700944814f818042008c6cb4f7988d6112a7b8c7f11edf23fc1a94f5981fe03523abc683096a09543ab842a9c17013c0c88e0a9ea320943c44f45849a093c7a24f4f83d602fc0f84ce588d633927a5c24d049e2fc27a3c30b061e278279dc30f00e23b62028c28900a225c279cc46d1f7d3cde2a58e229e433c842154f278bb6192a789c72d104e381429782cf05b2152c75e4f118ace3d3a787c19101b500a601380291b2d3bfe7288e9d1de9269639883130d7e26947694ef79dd60ae2774c6550db53b864138edd8f6a1e0a76cc6bf04753b4e39882d505753b16185831313c301dc4f04e938966025a59bcb370575277e4ef82ba985b052c6168148946700e45198b9f053603fa705c0771ca2036a6f1c69307d9374e2f881b29ba325dc36d4d2180e2094c4d84cb184a632c2676c8ab012933ae0b78098998f05bc0f54cb180e23dba608c0771fa92e7e009801501b52e060388acb912622ac0484a8185ca159c5b84a3380260054798498d902a3a02481c54b02950df639882d706f922a645286f7895612c421a452f8f621cb43bf42919b5e11b423587bf052114860cb898c883f1a144ba89791c4e20c478884268817102c111840c86f71b3c2f242918c8616fa0b6c1030086382a09cce9d1e9503c616b8c0a8147034c6d78413006a04e4078806f01463bb43df80450a62040c31688cf02da06747d48ea8833b3f4468c86cc82db034c6d78413006a03c4037813901461efc2988c7b12523bb423584d11b4628ca051c0f101a604e46d782490e62067477480a3061a0b540b6829107c60dec34284b504aa1fe456588f9120a1e8415a437b8272034c6d780f1033a3ba412480a3061a0b54366816d8e621d4c496845d1c663e4420f40a382720674774869d01e2011406981050e6201bc6d780350492104c37b829106f63a74141816d0d9a1a1425a82550ff21484185852f0b7e16dc3d7854b159624144cc87850efe1b844ba897d1d22224c75c844f055a0a5c04a80a3014a0d3c0c9885b173d14be3fc86390c86334c0b880df02fa2e042978a808a43) (q (ReplayFast.packedGroup 6 0x38404786bb0396125c0348b2101ca023c35d81cb092e01a459080671aae294c0f08b8503e207a40408083011206440cb8c25022604540238101057a0da400882d3061a23ec15941e1811e1aec24b806904522d9423481e11a8e043c3ed891d1b9a055c4968e3307922f640f7882b116e37e21e4c19704630b4c45b41e1811e1aec24b80691642018c22d84cf09f21484699842d0bea078406a80d700f207642648cf909ea0f8c71641e18a4208a45288a550dfe394438487050cfe07840ec8cf909ea0f8c1188e2c83c307bc798861d111601e403a87db00b9072e0e584791fb2014c07081e08397023c35d8499014b01347ec408f8d7616cc2da808f0396368423f807f1a8e23d47ec8467003a007c02c8e09014a318414e86ff07921f24117811703f20b1c08188690eb90f2608b830505ae0bbc65940a5814a07866f68b20839716cc2da808f03c22c840e5835780d2267a0f0c0e5039716cc2da808f1aae1aec3d784690396133c26883c9060e222c0f08b210a4213e40e78d330f7e0a9c39484090de23b146b18cdd0e9a0d5c64241e196ca01a40ee81e109262f644158cb3123a2f8c6f280251f76036c247c28905d10f260e585b308d20f2426884cf164d0f2604785b30b6a33e40e584d1099e1aec1e4849300d207c429083e31b990f2604785b30b6a072c26884cf0d761ebc23483c90f7e1a4c0e788d7032e0a2c06e80ed173e32e4255872909722cd21e4c1cb09a216d42d9808f16ca1aec3d78469091e073c3e9819706020f22247c08f0b6616d467c81cb09a2133c35d848f0e520a8c1f58c24891f1a8c5288a55184e1c645b9867f0f161e3c6b283951965072e04785b50b661aec2348d47021e21b424481ca879332cc4158bd88397351c5288a5516ca1c0c37e870b0e0e31846b283c903960c1c15387d30e521c6433f878f196620ac1d28bd903ba065c0708b208793294c3e1887f1c5a1a746b18447125a3a4471f893b0daa14220e5c70b18c21c1c6b28cf907321bf442a8d6303962c8415488a30e5207ac1ec86f306ce37b47a28c248397037407088d6811f16d42d986bb08d2072c04783c91456123c112806300d212240f88b870e7e33c458885c30a0a1ca442f8d2d0de2352a39fc4d109fe13dc46b8af107c63d1c3e58e2d164a4002247ca2b0792023c0e585b50b66123c39f84d109fe03b446b81f115e22e1c1f187228e7f123c35d83c90926105c515808f039616cc2348a4119e2170c42f8a430e7e352c37d87010d261d6433f448f8d760f242498a2b011e072c2d98469091e33c448c85c38b861f2a48cccf10e52217c38c8c151a95170e3d787c310e621fc716869d0e5a35346a584470ff6377c2e189990f09123e35d83c9092628ac04781cb0b6a16cc23484f709fe13443d78b270e52123c48c845d166a073c39787be9233197c4968993089a01040238191029a052c1678fbb0e5e3722247c4d1164e1ebc5bd892d11962b3c3df87c91232123c0818ec505a6011c09d82bb089a05fc775865503d626146ca8dcc96f7134427b8b270e5213fc3d78e3308ba2cd40e787bf0f92123c0818ec51ba92cd6613819703d605bc5c48096964f10543d787cb0f8638b4396869d0d062b3c4cb89e11c160c2c0784acf8d3a24b44c9844d0f0a011c1678ebc9457072c2d9862b145601a439180fe8793072c2d9847f07922b3c47a8b27166a13fc16b8ded15b52cd616b8ca6964f38240ac4b258d0e1fec20f8ed4959f0f242d983011fb201641778e089487353442d8cf0879316cc7bf87bf1f9236842348a28811f072c2d986bb08d2023c6d0847f07923f243df8f7f14531a1c510c10311b50f2644583070fa63f643528467003e0164153822f0e521a546138d7b0eb6045a047c88b054e1aec183808f0fa6072c2d98469079213446d68ddf1332288416a8dc8944318ac51082cf05ae2dc2510c62b07ea0c1c3e987af194e1e0c1d9885319b2352c39487610de6320419a8c1c87931aec047862b039616cc3d78469039e14840cb806903c23eec2498be2839f1a7441381cf032205341678ec51449073e34e804705b211346f08782811f0c1c0e585b30d761efc3e1862b0e7e073c26884ff12321024567808f092601a408a83571d8a2baa047c6bb0b66072c3df87c30e7e073c268891909fe18ac1838489091e1cbc0238409159e105401e8ec507920454038836906ae09f45bd808f17ed24663948b72891f18ac24741cf8f8618ac2d98469039e112402380451239073e3df892d124224640e786bb0b661efc3e1873f0e52309c0e58a4114861a8c24487190cfe03e43c58b26839f1aec3df87c30e7e1ca44968921039618ac183846916e6102448c81ce891f0644247491988d214be343833a839f2dcc6e68b2483971aec3d78469099e043c03f886d0912072c0e7852f060e24643e1873f08122a046278047164e1ca415f8103089224b407c8e3312c632dc6ca4919860e1f4c445452f839e072c03f810f099e16cc234852f0f861a742238ddf13321f0c34e872d0f5e1dfc3c282cf12320e547608b70923338b443f87fb19f914be0e7886d00fe043c26785b30d7611a439f87f712321a742238ddf133214bc41287291ad61c6460a4919821e1cfc0e5886d091216d42d98a29123205fc51081ea9453072c2da81f11443043c39f86bb0e52) (ReplayFast.packedGroup 6 0x158425585128267054c07286270d7620bc09985c90af61eec328867909321b5434984eb166504ce099815301ca189c35d81b303a2126433cc06914dd04ce35d882f052a0f2424b857900d2042409941d18ac212ac0a980e50c4e1aec1e48457000e19e436a809303a201c40bf81830502036a36ac16f02e2244a33cc56109561a4c072806d00f2257c04984c902e236c227bc0c5011e022427b80808bf301e403a895f0bca132436144f7852a041435d882f1e12189c1e4811309ee374c099806901fe1264150869309d6045c164824f062205f40b18bf889ef04142e385d702fa0d0e16481168267044c072862709ee374c25889d7160e00bc2fa8342818b0394047862701121aec417829501020f243d7846901f6031422d84b1026604142b88113022e374c16489d7160e00bc2fa816102f90316044808f010602043d78469026603ec2fc85710c1203122fcc6bb105e03ec0828295079213de34980e50c4e044c08b84eb1ba60b244eb817d02c200ba099cbff0206010c4a88edf0265031626880c487d3171c2e984c284c31ba46dc41ed8e5e040c39f4155880607b2063c22f04c20b1c10140898d76023c4178081011227d43e887d7140e031c182815507d212842bd860905ae0afc6398c6f0b362d02250c109022d0fa604780890d761f5c41783050d1d0b4613684b304aa2aaa0aac6bb060a20bc34781550c1206cc2bd8dcd1715055616b87411b9a35dc5c58f8e81131aec047882f010602043d7878d0f2e1e543c8808909ee12843e281550c4e0b4436a867903ea07cc1f4840309ea01a4763822e87d307cc01582cd022d0b4631383e90bf21a04397810305a20afc188871905721fec78d45f98cd620bc20184f51b9a35dc397810300d2185424c8719085a044c01284a90bf2200441a873f85a6375a1f4c627105e0fa433586270e3210b434b84b30eb21cfc6bb82bf059a31b45d1812716851cfe30a873f0f160afc1668c7d0b362d0a3c5c8010ebb0c743f7473f8e7e17e23acc07d09511cfe3fd82bf059a31fc08a8179104117e66e681130bf23a3236ac08f01021e543c682950cfe3a7427b808f02aa189c25080810f2a022414a878d0cfe1b5420184f500d2373420184f502061cbc6f680c905a6375c71646d582060afc39786bd0bd23a72301c2550db117a618882b90b8723e4700898287d31264034860705a31a1c2a2872f057e1d544c585d118bd0a5620c845b082d055604780810f2e022427b80830f22128443f888b02aa1cbc3e28e2d0e46170c168829505a61d0465f8dcd192e0e641c88c3b02da3d3a168c5e91aa10a563f9829482ab0b440aa8b4c852b0a5441483e916dd0a564da88c3052a2d541f4c15309ea373403480f901910a5610683e902a60a3c14a8b3f14de383414545e996da32f46b88d0102a60b4c301820d105a083c48b45c3857e1fec65e8c8905a60bdc7e88251185d128604087950f1a1aec047882f0fb6088c1148305092e126420c856f022e00ac2818cb90cfe1284394802c8a071ca438c40c7843a088c2a484eb02f617dc06344f78102023c35d8609111217a43ed44598be2044a1e4c45900c6125a1b4c54511e231da067c54511e2317a063c42d0e3212cc3fd825504da3062044c0810f221e5c35d808f105e3f242b98105092e116c114806300d2105c3ed81490112044c6e981da811305fc04480451d92134449a8a4f128d031631380e3162502260c881a30c4e022406280e515ba2b141d28b2c811300bc50d8a5d072a222c51640838102023c35d87af08d2043c03f886d092e105c10f822900c6019c3eb87970f22020c0448369020a052406380cf0322068c0178627143629741d28a0c86d3184426781570af23a44084895117fe140a044c4170c22133c0228ec909e224d474885d9094e127c52789510af204140a4802f02fe19bc0fb855704c616a4313819281071aec041808e8103023c35d80810112020e087807f092e08a404140a59ba6044a044c08f0d76022403484971bda23d2044c08f0d76022424c845b01490d0e03c84c4839717b4264408983960224040808f1fb223d470480e114da054c1a181db1b9a2a5441580a7030e2b6c56183c505060c4457543438112119c1a0cecf1fb1072e0448b1101c223d2044c1cb1482023c35d84970452089420b8089010107863948d968397072c04786bb092e018c11484170102134427c81e1010622243ec8ea30c1e3cc4722802883c308a41128a3b0111072e04786bb092e08a411284170102274c044c8890e521f643ed8d9681071f6c4444081811e1aec0408089092e01a40e5834109fe020a0e5c08f0d76022424b806901021894313810f010614140f0849f068621cc44581cb03de33dc30c84f111ae033c1cc8c5c8687166c303887f11162d9c5a987fb06861bd459e4089811201fc047808106832d7c2cd8d4281130204052808883c32d6c2cd8d3083972da42cd8d5a8113023c27b84ff01061aec04786250c4e02242cd8b5b10fe222c0e58b6716a60da43eb8bf506820d0c5a28b3d059607821b4c3050f9a1d345a240898d76023c31286271a622d8c43f888b1ab233dc0e580890fae281c2a4886b03ae2f5a044cbf501120d0c61181e19f0a1bd20e5cded1efd02261658bf50682320a041ca6d0b362c6a040c08f0d76072c24b80691642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc38b854b1fca159429880450d3a3c0238bc115057a16ec39f853101ce004c01e87531fb114c63e1853089cb01cc7d4445787a20e6a069c3d101a60e6e26780a286cb188c28741c789e21a944d540d38c8a0f840e3880f0d0621bc1e886410c7612cc069839707120d940de839b16b90e5e0698d7f071d0d9632084b30c8a03941c483651e0e03ec22b8a8e86cb369c2358af901822f1a124c9e11d3a39441b241c78c8a0f4431986410c76187c0e382490146139c716868309920e3c23584e4871f00f42194235872e0e3c11a424987c209221c5c4150d3a38fa124c18501c603ec1c581af0bc213c4124438b952213c424f8a8f070712cc71641c78c8a0f8432086a506f6115c07181850792010c4ea80fb11762a6c7868e5f0e822a140e3838306c22a241c5872f02060ada1c1c3e107be0e0c185872f05a60ad20e3c18507c20dd41af8a751512071c1c581030e2d1d063a68a928e7f1d2c3e146f98d021c6423584b10f263c7a373c5631efd1b562588da08d8b19a433687a28b57013c0ac44d582163a5a1e8c5b50b5e11a431986410c8a18ec26a88790b5623d41e886d510da1b9c47a86c5009e053c0a587fd0d8a105c01e802f022e07d416082ea8dd312ac28446d591ea1b543748105009e23d470d8e4905d6053a374c4690dcd1b5647a84690daa1b9e08185c28dab11a447a86c509121a7420a804f029e0b3c3738e2d01ca1cb425986d51bad1b9e03b8e5110ce3d6236ac3eb0d061cb4002800d012a22ac77c88428d8b040408285c38d3a011c2a9844d1d163bc21e8c8f50d46388c4d386710cf619f439d85c31c5a1ae409c81ed009e042c2f2807909520f44361c067092610ba2e1c4e710da34122d5c8790b6a16bc23486330c82191430f80e3030a16ac3518e230ce21e9c33685c309a202bc278886d093e36aa057c71304de144474380ae8b8701fc7ec84671f92007c02c8b4b05d116ae32281850c82038c2da85af08d215a422b847f01ee2a5454e8773153115a626880451b5a24d452789948a8719dc365854289ef1a74023855305b23b6c3c444d58b6a16bc32283e109ee21f4437883309aa3d1c29a85690306042c19345698b6a19141f084f710fa21bc26a8f470a6a20cc26985688a6b333466487431995135627b886f10fa19141f085b50c6619040c2856908ae14d426885e109e213522b4cbc117761d0c5e144f78c8a0f84320856901c6061427b845708fe38b43fd80f71536221c54544f78c8219142b480e307c213442d5886d027e13dc7068aee8b57221424486410c8a15a407183e1111e38b439187fb01fa2bd22b4c6450b6a16bc7a3857d0ad115fe3d0834e89ef392427b45699cea15a22bec255184e3d122b4c72f057e25bc15a82cf0f4d13de09f840689ab33bc679874319e9115e352837b03520f262b28dfc86f7369c2d788f4866b37e42bf42d18a7a15dc399421f83ea25a20e0ce2713b905560fb802f00f601f402e837a8267094c2598f32818b0c2c77b408f8d261db433e805d094600ba041c6931d4632e2040c08f052a1aec04083c90f5e11a44178089018a04cc082811302f237340b980830d26158408b83050eb61d8416581550976087c0e0856d0ad61a7439882d10326052461682cf13322ff46ef8ed685a31cc434e82d5061a09ae44f878484c3064c50c421f8d760f242b886150c1215cc24b81491016085c03482eb1431070614a85e50d860984369867f049e1bd40e0821e84c31e542bb8456843f27ec4ed859b13f90706751888882ab132412a90030bbe128c188826b065627c40174083818a1aec047882f011204cc082811302e637340bc829501020f24041849908b612c41308225043e08a403484570ae215ac40581c102aa09b412a833505a213fc6094155901205520e0c4c50bbe128c01781f704ca0c44127832b13e1055634681550d8a1be4132875882ab1a342f2805d0d861b4c13286f88267031435d808f105e020423481330932089410b821f045201a4130880b1c5a0b5c2588da3123e3bac1c484cd094215ec30a8609038205546fc826d04aa0bc45f744cd857a1d2a263c5d30bb215ea1c4c4cd0b96131a19ac25504da222460b42618102023c22d84570d761264112808901061eec3c6872908b60a54234868d07121b4c03888028267031404486bb011e0a5404180810d2615842558133044a087c23c8bf51d9a09843dd878d0f2a274403882650622093c3948d9711d23a22130c4d50af904ce04485610d26031435d808f105e0a5404180810f5e11a424b845702660cd43dd878d0f821e5c2b486251d4609844e8856109561afc1298d8d12ea25e471389551ffa16aa130c561097600b43698261113a04640b98dfa84c30b2c164824f04c20b4c613827884c3286c1308bf2866b1584349857b05ae17242ec873709921b4c0818731066a391c5fe82c9124a19742e1433590121b9c31286491cfa19fa099c0890ac2023c0038081018a1aec41783c9010611a42e385d30c2a18242b784c9026603740708f31004a01dc08187310ac212ac5fa811703d20af40b78bec826704cc0e8c6251c5904ce16b856109562fd408187310a2624ec49e8eeb08ba1d2c15d8335066e025a062c0890106020404786bb0f5e11a431380e5018a13dc0a98bff12ae25644a088b111ca04cc30486790932) (ReplayFast.packedGroup 6 0x115c0c684ab09661e8241ac9d50c8520ce26784d10902028a415c0bb126a397405cc103017110ee21d80a308d20e5c23d480f806a01bc209802b0e7e040c39882d7015e38847d2862d115e22ec49a82bd119e23e415d880f0962190c21d8181014604ec2a9847a901f0c2c037873f101e037c7b4809504de08cc126863a901f01bc32180e110171e9404948018c16193a3f9c469072e36823e6c16701391d2635284db08bd1d0625988a88c773a74122451d896602521cbc69d0aa61132091c0af117500ae0158123047f14cc05141238056190c39f84cf0a3a145c4ea88bb00de0e3c057c1031f6d00ae39f802b024611a4069861f09660384289893f127a20c44bb8da31b4213440578df0824700ac351873f0c3e048c11f84b300de0384287893b127e3a144ea80ab0c7a061c6278103072e102e3df894e872f3edc1cb41c5895e034c30f846b038a31d432e893d12ee1b5c7d387f10ff21efc39982c90ed1048e015873f0ac613442a580d30c3e12cc070850f127624f47488977089202ec23580af8caa197436b87f10fea3a02015c0af005616bc2b18f2d09a211ac31d402b81c2048c0578187184e1a8c39f80d30e920f8c205802b0faa006401e87410d0e36e23a4c1870e7e373473d802b007a1a1c3a0c0131e0e37aa205c1e303ca076c545412381f6048a07bc06901ed00ae0c3811502260af400f8101004a00ac70982d3111a1cbc15b816d11f2152c1bf8deb09a20ed21a0c0d30b6a16c4051860b0c9e172c2f884f10681048e05781a901a60f940718187184e1a8c54589c1137a2a4c2058db90e822a644df806f0e7e16d42d88f2d047e2a5453180350156048c7d147418e861d2454d836d150902be613873f0c3e040c05780e300de1d0445d8e851f6e24ec01e87191e5a32e4255818c8e83060407189f30152133c5be40af82061cfc30f80af0e82158c26887cc8e8302bc081873f0c3e1d0411f87cd80de03847db84b1127e143a3a0c0af0206313c35184690b6a1e8c39986458d0e236a057c63502061c6c6278c270d46187c01e87191e5a191465c84690912368425d80e101f2134427880af162204a453446458e32309c39f85af0ac632841f6841509a200c403780e109763ea42788b7c8c8301cc449463b8ac6152c0d889351cba3f92319c18703ee0c4c48d82630cc222e4701823c876b01bc05542a1821a0ed211fc4cf09a21a9422f418d88d206346d041b18a96111c224869d008e159a0c6c4d10a15034e32086450c3e06c411f84cf01a60dec2358e2d07a206346d140d3847e06c432086450c3e034c716854b0e7e038c26784af054211ac7478448854312bc2a5873f01c6133c38b87410ac6143c49d8edf1d0a27cc16b8db281a738b4322864101a608fc26781b10c3e0a8407186330e7e12bc31d89d50e2d18ee2358e8f0ea518ce2678e85127638b4257850e85431cfc071886d099e39343e187a71b12040c16781811c5a12bc287893b1dbe3eaa11fc6410c8a0a8407180a308d206c430f8e2d0d0a12bc11f85128543034c05185b50b5e11a40d88e4d0c820dec14584a51c5a200440180470d0a154c226892d12420cea0d8c0d31c9a18cc32086450c76187c01e87f308d216bc2da8da109120a840d880470f9a0a2c7718cb9095620044018553089a3a4449d80e50a25200e3388e2490031a6c34e86710e251f3607184d1030203dc54881ab020e057c08941b19c9a06c425280e309a203dc58c8b110ee62c52150cda108d2133c15081b1094a038c6d68e9112761442252c04f0f990a860878da1091211a401e8e4d054238b427384cf094a24ec267846909661422252cda1008e11a401e8e4d1d22283c36284c919710a8620a80e309e206042f084a5093e129c0d58cb90e321b142a98dad0d3a2a544968fdb01fa0a841418ef48fe7190431d845788ae36ba3e6c1a306611e8638c8cb88f270394258803500e205c4049474182fe06043a0437d82060df23a0ce090aca0cc2261c17116a1074e25d84a881a7034c3e58b5101a6074c32086450c76187c2618daf0b5e1d047a388c10d3a36bc234803d05aa302c073810b02f91d0607283e109a21cfc3a044c383a6034c6d08dae83a7130c26780d30f261e84322837b030a1904071871701a61f2c30f80a316a216bc1f08fd908ce007c089811702de13340e988e311f51e8606984c30f26133c3e5864109a211ac05185af1c92386c5a88f470b571a7416a82eb181616aa3c9c4cf118216bc051474d8ac62302261c641098611ac23480d30e9a19123c5ce33121a0eba3a6c7cb1b4e1c5c0c2873f00de040c16989f31176397c7d544c381a61f2c32086450c3e130c34688090ede376415e82c90e561ccc16a830d056a23e44a083d089871904322861f07a2187c3228641000612bc34280d3127624fc7488831084e00043a68e3b09851d36507837a89871ccc3738f370891000e257868501c60614285893b127e3a1441884270002000c05543d181ca12c428540d387a2190431d80d308af0e5c79640d387a2115c05184e71b4e034c320863b08d638b425784c3111e33a2298c2cf05a60b54027856702b1115e322864108ae034c1e8861f0a611d060c28171132a074c1bf88e08a631cfc29889948e7f011402187178d4a0f22298c06f030a038c45d8e851e1a397c73b88dd03a6)) (q (ReplayFast.packedGroup 6 0xbdc7e2863d0bde17c40b88b74863300ac18b857d0542034a0b4c02b062e15f406982a101a60c5c3fb802b043a16bc05184e1099e157c3518173189e040c2e181ff0c9e05a218bc02b043a16bc05184e709c2133c2ac855f01a60c6c2e183db0c9e0a2c62786c3062e0c647e243db805616bc05184e1099e0dec2e183f8863700ac60889e10a120c6a10ec6a300560dec069821d02061cbc1ed849305a63b1415d88f912f614242d186430c6a09040e9cc27115a309c39786a3082a01c413e80350efe139c03c81d28f1701dc508477f8e5e105403881ed04fa37340188035005a044a2d1c1031d8a1cbc16982bb1c6624340c183e5144e0eac412826f0b46200427045a382721c4c0f68c268a13040c0158ec50e5e0b4c15d8e33121a23e41bd80d30b8e17342e7863d0c7217c42f681ad03060f941d5826f022a1424196835f1d3a3d0a284c0e513c22a245d785a300d23e2a249c3db0056034c1458c4f1822141c267860b09c2124c18586c30c9e14242e146c3832e2cea2e1c07100560dec30f863d0bda0e3c023846b015e24fc1e844938926141c30583db00563044627821d0e5e040c1bd80d30c9e17c42f685090b4623e447945a380e2040c02384150c5a00d41c745098bda16d443686c51b55141e627802b0516028c2da880289270f6c0158c1100e2313c145821d0e5e040c1bd8047082a18f431a819707ea0f646ed8319059e0aec4d188f916e618b42738dcd0062168a1edc21d0e5e040c35181730056034c15f87f70afa0a8462781ff05723bac47f835302e218f431a816883ff0c2c18889e082d3065c145857d057e1cbc15c8eeb11fe0d4c1a7816f07be0f643d287d5059a07cc0ff8201022604240838fbb09ce17940b488bc85430afc7628cad0f5a372a120c3eb0a0d08763df86a30e661e8c627860d0f5205cc06982e911ee085c10e85cf0c7a18e40d6818307ca103c07280ff151508760b987bf0d461ccc3d18c4f0f520ba430689a70f1614cc0fa802b06f6034c70d864f082e3a046cb881f17e905ce0b9821d0f9216ec01582a1043a09041ed87c902e6028c267863d0c860dec1fc82c508eb1ccc3b581430d02071434643db832e0a2c62783da87f31cbc08180a3099e3b1416982bb11f2377c24981b08483159c23a421d805605cc05184cf054218f4321837b01a609043d884f7043a152c48e421d8146133c3d884f70e621a7410e89991bbe124c223421d83221ec410e822b0452088c789877f051623241fc88251bb513de34e855301763784760424180560dec15081730c7a190c120849388d6115a120c02b06f609040b980a3099e06c4748893b054218f4321861f08ae133c258850884831f3c2dd8173854218d431e8643045608a4015837b01a611a42d785b5092605cc12084f70d260b143b544f781a600ac1bd82a108d216bc321863d0c6a16d40b98241021e1cc4114822b0926088c27b8197051614845cf81e314f913de33986770cda257c41384f702161ca40e9805c84831cc43d88835123905ce114822b09261a8c4078ec508ea040c169817303ee3a7472880771dea393c12682bb11f23bac4bd88ff04821ea439987a11422141e25986831fa5090674e80771ca23bd412689e11d8a1a8c17e82410e761ccc3cd813909ce1e8418d4241849a105c12081430d021c642598fd282e7203c4d386a3045208ac249841500e205cc3d482fd0a0e050c39781ed04fa1c640188cb88a0f10b4361876b03da12ec016811682e701c41698103082a19b4395873b04fa375c0188cb909761794016817317c511d60c882df02990a86015837b01a60a843e484750b5e14cc40783e51d8a269c23a86a3045608a424985070bda193c2e985d709de183426487a302721e9c399832d05fe1bc429a4507901e0f9428385f10c9e183c277860d14661b1465c45078b8612cc28345c3844608a407f80e515da0c0c08a44758452088c05184e10c16039407f8868854308a4111802b06f6034c23a80e501fe21ac111822908ea03fc072873100560dec34e822b01a611a42d784930542011c081883501e2154c2e186210fe61ec4185828b006224b44f08ac30ac229f422e823309563e6a150c2a105b60bfc76283e5104e2b8c57b87eb0c1a192a11fc4e1047d188634e8415008e040c0788897072d0a86027814d0c4205fc0d18ec507ca0a82435c0a30c1621a632785ed071e11ac2588af890871a346ec48358d3a011c2a982d7072e37843c2480f989e0b743d3439b88d20e6a3d0c2bf1b951e2e3df85ba85430b54413878b1da5063674e8e3683170a847c08e130bca062c0a5402b80561c5c39f861f031a0d0423ac4750b6a1be223ac4750b5e1be629180a288eb14cc2dd4379989e23f21a0c4d108d612c4070850b127624fc7488831038f112c32a8f1e831b00ac08287170e7e034c30f803d10661164073834101c2115c0c684690c6a37340f181e5038e2bbc1f18a810a2237a450741c781c2034c30f81c7021e177c24f87f7103a32e458584b30df10d06240838f0a2e028a0c6c0df0056041401e811701ce116438b883301a60d0432780fb0bae183c3058a69161e05f45488b15037a0b241bc836b0e862bd2015c80f005611d46d080a30bda115c26d402b901e00ac39f869d0aa620cc05d89351d22293c49d8835007a187c4ea80e10c7a) (q (ReplayFast.packedGroup 6 0x13160a986270987039433c43579fd2054c6e9860901ca29b208ec037020a02d40898dd30c1e182408e40b586ae0394047c1050c4e27644eb80b50bf2023c01780631c12058635c8496816b189c0518aff08de02d2047c627011e21b422d8b13037a12c403c84c5160d023e0828627011e18e459486bb092e19e40b084c3163918e63138b1d0b4229ba261c5a10b1602245944161802a1a4c089811709d605845a4408f803a041405a8575014618f42b08105003a130c2ba80b5014618f43138b13037a01d403c801513b210b431c84eb085a005400e8105099205f416488150eda023c33985711bcd18f631387b3165202045038fb48c7329fc08c817105820b243d987d7165113162fc8105098a17d408945f9807a20bc22d84c39c1215d405a80a30c4e089c11684770d6a1abc35d8de70ae215ac07280ff09622ca45898b070f6a1ecc0de84c30bf23cc40a28638898717d42618a7e816b189c03f80b5044e08b432780e501fe2bfa05ac63d00fe38242ba84190c4e039405a803d0c8611c457f40b5820a189c05a88a10fae1ace1828116816b039451b8aff01f602d2327c4710d1600f403f84368c8703ec276463d80fe041470485750832189c31e8643005e00dc01e80e508e2267c57f46438c4e38242ba807f0c7a041420c80150c86193c071894c8c9f02d40728b288c87005403f81051c1215d420c86270f66228432180b501ca2bfa321c07f01c603ec57f463d94ae28dc3d988a0837b38242ba862701c6133c75b8ff51fb2020407d8b290f6a18e40a28a6f152e06140de80a715e60ee4562463995ba0b543ba8e4d165918d63528dfc81e700d402284d108d612c46e788bb106239dc2138655089501ae079848d00d518c674e826d0489170e02489368b7705e408a45b58f2216da2d8cc8b036116be01a87568b571ca441b45a384de0a0c35f8fe08ab31afc3fc86751b1e1c3a2a1c6b9014514d635986c48a3b11a445084db01451426081854f008e04dc46788cb1bbe38cc15d865f0e5e3fdc7df450788d211bc26ac4e101450c9619280ee89530a54169816d0e56393c61c8498864b003400280dd0a390c8e19185e30649124e051847588d23bf2232c4db08b311cc05144319d3a239c38943f99b9a100c406838087b70c2c14581ff0d850e5e2a882d91dc10dee023839686e711a42368f02869b11bc343845b0676028c48f84cf1d22112218dc46908da11bc78143199d921b3218bc5631bd50bde33980391d4d0a96031806901a9092603b81970502034211fc4691e59088602080450086159423241c58ace26a20c5c0450159042e29986f881a714c445b40399fbe05ca015c02b047e00ac1bd80390d3a1054069810b008e154c0b9892d126a377c7198e5d13321d2c05c8d851d82040c39882d7057a05fc41288270f5e1ec415d828b061607fc4f083d900e2388408a803506e61a4c3b741738aa6011c34e8397073602ea085c02b009e0dec01c869d01a61cc40b9810b0f5e16c448e84a50662209c16a83e51d8a05fc7974173814616bc234802b009e00e40b9837b01a62474252810506623b142d581a51c36193c0b4c03d08b1042e015837b0c3e133c085863d123a16bc22b846b096237bc0d8410b8c16133c01c802b06f6034c30f864f0be217b408585bb071e11ac1e88de90361042e267846910da26ea01cc0d30216182c01584e1038a193c2f685f10b9e17340c5803902d2159c0b9837b044216d41248378844313840728567009e04140a588c501823b14196838f08d62b9210ec5671239042e0b485670056247408586310c720882085c1690ace00ac05185b5134e042c283818b0072013c0b9837b01a609242f8821d0c9d092607283e51d8a0cb41248171020a045408982c9007a14d409f840e84930f945bc8a79054a103a110c1690ace00ac05185b5134e0924069418b82d2159c01580d30bde062c05185b5134e0714110824989aa150c3278079086212a2110c1690ace00ac027821d8c1e0cc20e2c1690ace00ac48e418b8bde05a42b3802b01a61384305864f123900e60b485670056034c4f081c5043a138430584e7007217bc3f3881f0c9e20740c5421d9d3a01dc7288ef5009e028c70580d50a660a8c0fcc06901fd00e60e28e9d005601dc7288ef502d205cc06981f904ea3a7403b8e511dea097427085670d461c1c38a80d91d06102c3fb82bf05ee31fc258848900723ca20fcc4e105461ca4110826c838b00ac4f08e9d00ee394477a816906f6034c1af878b049207e4341821d099e13840e28f56843b394474e878b00ee219c05186b90e5214ca0fcc7330f7e1da20b4c02b06f608742d785b10146133c270816908ea0b24015837b043a16bc05184e10b62133c0b48475057a157c069857d03f20c4418b83e702e2193c1a685ef120a3a044588792862f07e4015857d06f608742d780a309c216c4267816908ea0af439983170206288c159431780e2011c14888ec83f300ac1bd821d0b5e028c27085b1099e05a423a82bd0abe034c4f081f9062e193c65688f90522377c0d843178b9a173c19341f980560dec10e85af014613842d884cf02d211d474e80771ca23bd40fc89e10e66139c18f832105463f1413685ef108505a6015821d0b5e028c273817301a60c5c3fb81691d3a278472880771dea0c6418f8321057e) (ReplayFast.packedGroup 6 0x65609e80bb12e2016402a801d0d4e084410982090c3213c42ef85e10bb21b2c24f809d0c32092c0ca881f104206f2125c7f90ff606f62cb855305ae16042598c9e832b0654133825106220cac5fd419584da3bd209ec0bb0432084c0de80bb12e2016409e819500a908262e385cb09e106560c384b311b20b4c5d3413d817625c402c84d100aa0864109813d032a06f63948770832b061c1388b9a827b02ec4b8805909a2015435382150422086410b821310de10c40c3872910f62e6c5dc8393175102ee35382150422086410b82cf041202ec17382e10e620b8c74e81bd09a2011434e824b027a0654218882503f6152c22a4195842e084c1b184f10baa175c308814b004a06521b1c2170426177c2f0807d032b3bd449c832706c60d6407c81e6827b092c0de804509a202ec1718e9d05ce1cc410482cf03ea05fc0ca8145027a1154278841b00fa3bd401784b3049a00c4070806f012a3db405544558d3a1a9c10a82110432085c1098431104a1ca443c887303f63fd42dc424b837a134405d82e305c21a9c10a82110432085c10980e301fa0614125802b08aa2c4c2188a910c722bbc0e68a6888ab02ec0de80e30426085c07e82e1030a092c1718e9d05ce0e142b4802b152e140446c8a8e870b1ff430c8b771271092e1738219042e125c237854d151a051457e41bd81760b84104821704263f647f58717028a06f412580e301fa06143138a91152e01fc17a8a8d15260e3c2108a8e849702ec38b838500fe092c23884af042e084c07080f907122be2125c38500fe138c05d82091fb205142b587171fd6106417182e105ce085410c82170426038407c87070e52092c3eb87b308a9092e74e86a70422084c34989d1086e1cd400a86c1049624e4136835888ab2a6459883a9158d092e0f781e70c7e092c2f24385817608247ec814505c61a9c10a82110432085c10984310e5221e443d8802837b02ec1048fd9028a1c5c17186a7042a084410c82170426133c218872910f221ec0de880285c70b9c39882e1059e0864138845511aa0c4c005810111d623bc78688bf056a0af46e784cf09a23adc38b882f022d02ee021838509a202ec0c382e304c7098c45c8e0311a90b8e05d8187070a134410b82131d3a16ac49c84b301c203e403d82e3151e236454845ab81760e142e982cf0432084c18582ed0b561a9c10a82110432085c109843109e21844394860b11821cbc0b6854f0f8616e2171c6a7042a084410c8217013a186430d843081770e142688043059e084410982e302061a742a98731017607ec49689351bbe20947198e5d057604ec185817f03020f64407863107e90e160218209059e08441098fd90a96200417181030e620e1443784cf10fa2214318830b078e0ecc15d88f911f622c4717813b0302085c10984b301c203e473681e6910b39340218fd51b8e1e1c03680e107b205fc43fce9b017121f610c82130e5121be35382150422086410b8213086221ae3948e4c90d31924015438590020b8c398810304123f642e982cf10d2233c4658e01116238cc302874b05760af41858211042e084c25980e101f2094c1348097155605bc1c284c890d3040c2a58043027605fc0c0880f1c0222c430283f5042e084c25980e101f2094c04b816f03cd203e3988217042623e44cc82bb06160c441fa83d9104a39343c187b50056200e07c81ee900320041048fd90a96106416786a71fca0bb4467879d1c0225ec46a8e9d13a23bd449c8681049a0c2c259816d0cc21b6a400c18704123f642a580430d4e08541088219042e01b47f282ed119e1e7c700837f11aa10c40708e428ba70824353821904261b2c40085d3062e138c389872905da39322e9c6cb0bb217842e986a70432084c26888030e261ca47268837030e02742c0855317a1200e26885d90bc2174c02182cf093e12cc401854b0b021e7c1718187013a3f945e78b99119e0e846ef816d0cbe113a401c49f0bc2174c10b821301c203e4582855305c6061c04e8a8e900317642e982090d4e086410b8fe91002134424b846f0af2344c24f84b31a11200636585d90ba63f64271857b0f3e1c4a3f9c5ed071d1f5649d8e851b9d1eb611680f88aeb38242ba47a980b21aac23141419bc61a4c3df81408f2711a46d1479188d226844bc46038d061fec301478b880622423bfc7331bb10e162f983848eeb013c78747698f3e3dfa17ac2f500551d5e02980b10d5201dc74e8e511b4e13b438980d50d720aa42d5470f84a601c477c8cec8d6b00ac2dc46798a4a14dc051464f80d2028a321cb470ed118f60d9802a8c730f0c153840f10f5131670480b500c6126411386af0d76379c3048dd30ca206cc2f684c48bf3018c07180fd0149131607284b101fe29ec58181710a8a2d42261c0b5020a05a208ec45b092e00f435a8cb8814b018c05280810d76152c24b8634814b02d403180a508b6125c268803d0d6a32e42f681b30c16182408e40a5816a018c0528357036617b42b086b909310d5e7048fea814b38242ba81050f662c7c2a28feb007a029208ecb1516221654534406380c601a4313811d02a613141ab84c2898b018c08e8fe90102054c03480370226009426285f90c16183c3048f3101c629b22fcc1130212054c32881b30bda17bc0728a6d14ce29ac5388a730af612c425987431ce5)))) (q (q (ReplayFast.packedGroup 6 0x10c31944018d4a10640768d0f147e17142e587290d1a0b540708ca5161a0bb420084548b97272416a8ca48b8b1ccc6cb867f0d621ca2178c30105e116ae2ea85df09e1157e2688c208ab31c6422a44a381da10241b8445581f201940348434880311c438b438d81c203e45964385845a08a43da87d91add0d760fa81f704e20a3450642e383ea0a340fb42a9991a0d7464b42a385d21f242de429d8e661efc511429b8caa1d4213dc2d302061cbc4ef83b084ef0b4c50d423981da21d46924225876a39e450741c1904e15346a6413d8d4a3f64231854b010103b609e827b01da3a7403b82a31de903b638d813d07d61c9425980ed0d7e070407282251c4e25d46ff86dd08020a8c259803310be21546188c1b1c8a00aa112c0710d7e3cec11d823908020e34151803284371a14468897910623c7c19d84691b4d070638d813d07d61c9407681c1054e0a8c154803307322ae20e0c0710e361afc09e83eb0e4a12cc11c8e2712ea0a6c6c6413d8e361c9425980e1027a1afc1388253048e3f8c0008eb111de389c34188bf12ea15647cc8bf4827b1c94070871b096609dc15382a9053a04f455f839915d904f60768e9d04ee1c94070871b027a0a6c35182a90436089c11282230862219c03e81cb0712132428a81c11b5e17cc0c283850fea2a6a14ec0ed04ee1c94070871b027a0aa4153886700fa12cc57b8b0d07ca072c27a429b81da088c109882705d60b541548ae0848f1afc1388cb08383100427a419b87ca13d20cac6830fea1cbc3db85570e9d03b639280ed033617bc2f8819505461c6c25982a703820fac0198c1907c61fd448941c18e360a8c14d819501da12cc15482a7033617bc2f8826f01c204f458583870fea0b220cdc0ed0b9a171c3258195053609bc38382a30e361c9425986fb0552066c12983eb1dea038400e8b071602189426883168337304c55584ff182d03b60ca829b04de0a8c38d80ed1d3a3bd403b819b03821c9406f862b096625ca0e0c2a901da0a6c13782a31d3a1c1c0ca819b0e4a1c6c77a807701c204f420084b3003a088c1098aed160e2c041c9862509a22b5c1758316833700ac30686490e4903b60ca829b04de1c1c151871b04e2094c0cd80ed08aa1c942598c13155613fc4348c1683371c6c12982a307ca157c0cd862b0e49066e1538c06832b0a6c13782a30e36066c1f287250c560ca40ca84c90d96128c77a82a704a6301a0cac71b0e4a0e240cd80e503820f9411385c70be6192c0ca87f90fea1a4c74087331d3e1f743b641c183821c6a0cdc71b0552066c0e0c5cd0bbe1324392419b83820a6c137870705461c6c15387250e021bec1718389082e0a741238ef5004a066c801429d882e09bc13880d70146064422a80d5085a192c013867f03da1cca0e0c01d03820a6c137870705461c6c11382250e4a1bec1c48ef504e2035c051819108aa014c325849703da3a020e0c4ab0e361fc42f9881f10ce1afc12980710dba07044ba429b8e4a1c6c151870705360a742d582e30712105c2e2825504a60fac20080e11d3a091c77a801d004a400c2f982a915922af442f8ac48b8b2f9c5f482a909fe2a7a2d5c725096616ac1298be48b573a7477a807701c212cc1548abe8b2f3bbc325458186ce079a14dc2a30e36089c112822304360f942c088e705360a6413d825301be2a9a2c0c3e5054e1c942b4c62b065231322afcafb0055115630d861701ad0d8e06f8dcc865300ac32985c70ca10c3e751802a85c7337c015426788f63bb210ac61b0c95083e5f5802a841b01bc0c380af11760ed20eac967005506ee20c86ac831713440c541ab80863cfa09ec13d0e45066e2fa81f0827b0f8c09e82a905460a9c12a8aa6832b0aa41538af4827b04f43d68728827b06ac0ca813d104e066c3f0881f0b8e192a0cdc3e303362bda0cac6c91d3a207c138830f0b9e0ca455d413d835604f42ba818f032a207a0d5c3e30ff22bd40cdc729045610220cac30d09a2173c104832715d1063e35185d50bbe21042788712827b1fe407e818705a60c3409e8a8715be2b543f384d2827b0ba4115872881fb084c10b80bb12e2015409e80e3030203f40c781a905a62a1a0c7c213042e04f407e80bb12e201540c080e300b21344020801d0d4e085410882190496313c0c78e9d10de24e47ea820906421ca45d287fb059a0afc4108ad2831f02ec4b8804100aa0164268813d0302092c6278213043201cc4f988bb1172397c70181030c0a390439487870376376c1ea855f02ce06aa09ec0bb12e201642688055008204f40bf824b03aa02ec4b8801d031e06547ea813d0336016435382150422086410b821304f2313c2788eab04d212cc07080f904a62aaa0eac18f032a0fd409e819b02fe02ec4b8805909a201540208219042619dc36584f103aa324c39486fb041a32ac48b820f049620b42e288288497154c34e882a83ab0b5c71589af0a9602040514195827a02ec4b8805909a201540de81951d3a09c41698c36837b186427885e10139065605d897100b2134402a86a70432084c0ea418f827a05fc05d897100b2134402a804100461a9c0fa8219042606540c781bd03ab1c4c30d8729013a20dc2ee855305b2160465341bd8cd619dc74e825103a9063e0ca813d01761a9c10c821310de063c3948e4d1bf21c4c1ea86c90655) (q (ReplayFast.packedGroup 6 0x81c02284d10c6606f40c3870b0dfa03b410686fd0e06043c2e2841708d627a2106c10305a6061c397891b01c20ed445d8f0d116e0aec12f8b4e840f03b420c821509e608e435485750086081c267849f0c66086439486f50dca365c274870b0cfe1cbc10687390e76246c26082451dea05ac2f24219840e1c1c11c8575043208ac35b82d305d209ec2b187a684f708e42ba8043040e133c319821503aa1aa420c80ed0c4a32ec3db86fd0b89081e2a182390aea1aa420c80ed042a13cc10382d313a21cac0fb872904f6118c22f801d0a963f0213dc0ed0e5208e42ba86a90832085427982071d3a040c16989d10e5607dc2e2827b0c4a1edc1788deb027a15bc3ce830f19750bc623484ab003a223415d88f901c22504289427b88d208e435480ed040e3a742ba8419020607dc2e286451b41081e13d80ed047215d435482f10cee1cac3898453051a081c3d484a9062d0bc607682390d52085427982f108be35ec35c8729184d0bc607682390d52085427984190ac615bc312830f06ba19fc22a8c2684f703b411c85750086061c354821509e6209437d82d305e209c418983b104f6243c3998e5f1af6152c75442f18e121aa4279841913a21e641c2845e847303b410a84f3083208e435289d105e21c2438387e90c96184c1a2838592561ae400e872901b10bc64138215070a0e340c382d907560bc41768cbf175a32ac31584ff10c22b840ee8c9a85e308544138385071a0b6417882ed19850bc611c86a51d3a0e14389827f042a209c1c683ab05e20b640c3826f01da13cc20c89d10e5612ac35b813d0e52007437a80a3107a11a46d0830b0762243c4188f0d12ca1e0432a8ebb084d0bc616c88270c4a1ed465f82f11add0e3635287171bfa15c475b830f0d7215621c2c0ed042a08e474e882703aa13a438584010e2e18941c2838c8803209c0c382d902ca0bb45d64165813a1f340b28938847309c441382150d4a08e470487171bfa15c431287b5061e10046338d6f0e1604f2200c7090e0e04f4631423984e2061c16c82390e12165c1768b9484730b641388827042a0eac11c870b05da30f21d5c187104e00ac18785f30aa218245ed42398d4a09c441380ed04721c4c62d8c67184e13ec39486b918a908e616c8827042a03b414689f70432081c65f8729027a1bc4661885d1989085610a84010daa03b422882e304de08542598401184e1a9403f86b90b9615d40c384a904fe08e42a58fe908ce007400f804d09321c6472782d30206223415d88fb1c6638bc486853b0756054c1f180c71b9a3eb211cc4190b9603b42008215096611441718d970f6e15d4312807f08d202043188d4f09f208e459444a985c6309c1468217040e234c18984a88c6317cc0c380ed17aa13e443a8a988be7183c32485cf013917766aa8be109f2077c59845cb81da1004228870904de01fc10a88270f6a172c0c38043072e0b642a88999133602041bf8e2f1aaa36cc27c80a88b9701fc704813d1aaa13e443a8b308ab31ed431286a500fe0e146b78499010204f47188e0888a303b410a84b30802309c352807f08321c4c2e586250ab2174c1ae84510c96184c30d8635030e15445ec44518f6a1fac3f4867f0dde1a3438c82450fa2151422845d38c1a19242e6864a8ab3172c07684010d4a08542598c2700fe1c4c20c8575108e061c2e986490b9e02742ac8271173a279c2968d968bb3151438c455983ee365c07084b10ab21c642ab8a928ba7061c31280ed184e1c4c2e98bd309f22a5c25885588ba703b41ae8847184e02743e68165127209c44468c448b97100436a82148b2f186c2cb440188020fb425882148803085425988a4842b03b4200821508ab150c39442158802028c2e9846908aa209c2008c270e2a1a9420c82d50b9608542ec87b50792061c1768ca514262e9c33f861b0e6a192a10ac2d5104e10043528081027a152c7048d7b030e0bb439a8ca5042a2e9a2e5c6a50f62172c2ecc2d5104e10646a08a3d194619fc17687e91bfa15c432545d388d2115420087150d1a1c643d882d50b96328c1768e090e2e18947fa83688b9704f43e98013003e1aca22ac4550e321a04510857488ab03b420086a5184e115441287130832172c33f89d103ea0a322e5c57505a6100439985cb062e3f6409e87b70f3a328a2e5c72b0cfa15d408182d308021a946138455104a1c4c1378187003a223415d88f91c66250448683ab10b6038428944558aea061c0768401184e1a9420c84550e2628fc13785c50b9619fc169827b194a22343ce801d1255172e07684010d4a11542ba8187179e1c5434885cb0c1e185469e892b0d8a189402c804d0f9208ba2e5c187179e28fc04e87cd02ca223466b44558aea061c61386a50e12211c22a866f0dde1a342e5879f125600743638271111a09ea2e5c2d3030e30d45d382710f9a091222ac8470aea309c352841905a611546bd867f0f3e284a22ac575030e1e6c3cc8c35174e24ac13887cd1d69100620086a50e0e115441387b11a821adc3e887d307920c0416c8ca488ab1c2c383840100fe133c076857508aa03f4394822b0d6e0b4c1748ca30f4e1edc2b144558aea115438c820d8086038410644558086061c08180e100de08341da8559086a22ec4e580311135100603f84cf083203b435287070dfa100441385750b8a) (ReplayFast.packedGroup 6 0x22e076808b011a1edc312846f007e03a40f28d4f0d72125c10b82290e0e35bc3858c63074a0ea41cc8cbb17ba33fc1748d66823b3b1467140e98c4a028c3db8d250d6e1c1c38587db1a52314c18083a519390236312846f01160474076808d01d21ca46cb8a45021e28da08ec295147103a6237869d0a9a111c6ef899905aa3b82046c08b08de1894344808d0f7a1aec413854d014628dc51c8d291a3e185c1688188811b11bc312808d0f6a353c0878d24811b1a2423786250e661a8435c80a3146e28e437e867e811700fc076811d0116028c22d869301d2125c35d86af011a1ed439981610c9217bc6ec41618c1a18243d140e9807e03b408e808b0146116c194804901d2019c041860d0332182479881c1004a1ccc0a588d30d4602043d1408b865211bc01f80ed0c16043c32485cd0b9217bc0e78733040e1ca442181610115081e39986890f7a37620e7c8270c9615342bb8d2282c31ebc3e0854d0aee073a045c46f03aa043c394868d0116087c3ec8d9700361bdc518408b8c1619242f885c903aa0ca42378229045a012407487d90e52043c30580290e1603440c88fe90af22bf45bf808b1a110476237811d03ca058405141e58d7609ea0b0c1d5029e15142588d06829f07541f687190d161ca208ec7b708de02340ea860b0c9217bc08e8d2b0a82347208ec45b023a08b40338503197102360518161065203a458a8b61029e34bc259808d0116307c5c186f30be207946a9864919e621543068d54829f0c3c6a286090b16352201fc20709a200fc0a7820d044a00ac3db846f0526345c24b806901c22c52149c7db0452125c0514225841a053c01f820709a2089431287b708de353c68a827b8fb608a424b4225844a11a4076820d0e52053c10384d105261a1c78388c704f639a2149c0e105260894076820d0e52053c01f820709a2122407c8b1916261c243158ac104e21c6401e8cb90de2036458b80250fee296a149c22508d203b41068729184e053c01f8207008a134441288270d461c4c13780e11b9e03cc45d8e85091239dc75f893b01f21cbc22585110caa215c42d88531b2a1d445778b17057a13f2112c03f0145083601f8542829f00fc10384d101da0834149872906ba08b435c82f10e121bfc171814f146a089468d414f81da081c01f820d05261ca411682f105c61bfc268835d08d6105c07080f9029d0bc626880e11ec90a4e346820d007e081c02284d1184e0d741c288250e1228245058d970cfe1a7416a873105e21fa40fd8c430c96154c2eb861b05260d121c2c20709a200fc106835d01da1c4c17183850b8a105c525846b146a0a5401587bf148e215c5244385807e081c02284d1104e1a7416a8731195607ec102854b0a9a0bac01587cf0b710d7635187050e02209c62d420d807e0834076864f01f10836138826f01da083439480e10d1a3a740fb803f040e011426889cf1b2e209c34e8b190e02274416a873105e21fa40fd8ae90c96154c2eb861b068b0c9c508801d120508361388e9d03ee00fc10384d101da08b434f80e101f2273c0a7c5c505aa272456c403f840e00fc38a820d0966053c13881f7045a1bf4383870301da038446c80f9161a2734112c8270b890836103803f0e2a08b42d5820901da1fd440c80e10966236407c8b0a829f081c01f87150d6e1c2c38385ab0412053c3fa881918d231ac3db8857005631920a7c207007e1c5435c870b0e0e03b4259814f104e236462c414f8e161bf43818733044a11bc2358140807f081c38586fd0e0e1c0c0768729041a053c01f810f0e6600a40ee8271044a11bc2b3840a844b280c50285c483bb1a3436980d90036105c37b846b146100fe0a780ed0e52083410383310e161bf42d5803f02fe07741128939064e2842112c01d004a01f427885730295077601f817f029e03b4394820d040e0cc438586fd0e0e1c0c2d5827100e607740158567029a0bc4112832d14023114625885310ae312462386eb0f1e19fa198c5d71fd90776268862508de03842888e87031500fe103804509a200fc312846f01c20ed47438510807f053c0768729041a081c38586fd0b5600ac2b382f1007e0b3c0a6861909e2129c0ee893909a628420eec619040e13c42f081af093e1c2c38385ab04e20cb46228c4b1882216c2828c3f03ba2aea01fc6fd0e16159c17885ab008a134401f85d70c320cc4138832d172d0cc607083b511763c3445b8331003a2842178c30b06260c347cf403f8e1600fc11cc0551fcd08960fb8271065a27fa01fc4f104321f2424f822504723cb4244822f007e32e211cc6871e0d08963408f070e3108662b386b4829f03b4394820d040e1c1c02284d1104e1a7411c87b10e5a0a7c2a5854d005609ec178861909e2127c0a78d411ade14042828224829f081c268804501da1ca4106882704721cb434e87b1053e1c1c2a5827b05e21864278849f0fa60c0410c886d020a1c6465c8013029d086610384d1008a209c11c872d0d3a1ec410c829e817b00ac05e42f18f622f843e98301029909ee022872d0d3a209c3d8829f0a9a00ac2a5817f029a0b3c70289991bbe283c23489ed0b7908e6087869d008a134416a873103f608662a5854d042b00ac2db420d840e1c2c3838703008a13440c381bd041a209c34e855305b22e844f781fb04e21cac39686d2841b))) (q (ReplayFast.packedGroup 6 0x1ce40e94207977e2f1442b8bc083f71afc1288fe283f311b434287f50a8a1edc63b891f0ba23a444c58491089507d6169816c83a7210451741cf80561efc49141c18a8a11620ccc7511e16372a0c8c4810869062639687b11c0a022c0b3c69d0e2d022e4138783072e152c2a68634810711a42de4067808a010c2ba403f8a9e2f6a014c7bf0e661daa00cc08300ce1ccc0458019007e03b435181670d1a00a420b898d1b2e274418683230afa07cc13289f0805300a43df87330dce011c20a8035031201c4710827d1252196478f4189984e394477a86f31085059e03380830d461ccc0458019007e1b9c08182d31d8a059c15d8dd711f21744493841702d71a4c4e8416787d612cc32c8661023a1b6c0fb8e9d12f2393c418892680cf022c01f8067048225d4775810305a6057639780c19d8a0aea033c03f0032019c041815d01161b9c06081d282bb00ac423819909de3d9a074cc2711590306045803f0afa0a82045c019007e020c033821c8107019c01f808b010606440a6854b05aa03a2041c0c10105022e041882700720b3c045854b01d1047603884b307d63abc11d40e981061a74413803f01d2133c0518ec508d22892074c0830d3a209c3988789132638cc01f81fb00163b14769408b807e019c48e40838106019c00c803f01160f240c885650d560bac0a6408b807e03b4045892f1b4d022e17682d9007e014c20c8083104e006401580ed184e1a9447a84ed1b4e157409e847d08fe022c10f840901d2192c3f4867f0d2208bc144897081d332fc66187b110ba2054662408381da08ac39480828183209c01c4083904e020c01c80e905fa020c06080190056012472485be81d3020c0338827007e00e405f40cf820a0522060c69d00ce006401f87cf06023c4c4cc8ddf02e602fe082808d809e3c92041c03f00a6020c276813c8107020c045c019005600fc47a87170aba0b641768827011632fc64d88611985022e32587e10fd2210c3d88cbb1932217c6604083904e019c00c803f07fe0c0c17f88f50e2e3d1c2ae82d90106192c3f087eb0c861ec464740839e8e13b4352813906463242033c019005600fc076862b010608ac3948067081a0c1c17f808d0dce022c3d8868d102a0b0a046c08300ce0bfc18380ed081a0c0c11587290c560f9400c802b007e023405f80c11d8a14c415440c18452039407f8b2b15a21d1459440bf8d1a1ccc139408d8106019c17f830701da103411587290c560064015808b0f6202342358e4905aa3272046c8150e320b0a045c2d51975019e076862b07ca00640158066810703b400c802b07ca18ac20780678106028c0728066810718ac00c802b07ca00fc383870b1a0615a41d48bbf01820394579406783f22bca024c03d0d1d00860518e5100ee0a9200cc0ed0116133c22a803f0116133c05182950c4a03b400c80810d76152c47a845b03ca153424b854f1b2e384c7c087c100ce052c42688cd034a192200cc03f0c4a012400c80210ba6020c0278ff51ac2184c04640838aa235843098f270af5008600c80490e1200fc04584cf01461ae423486250042116c24c80530aea0a947f480cf0051008600c80490e121c0401f808b099e028c35c8c27052a189438c8ec50042013c2ba849700d20a9406b807703220ca408e4021807e022c26780a3052a189416980210cfe1e643cd8f7f0a9e32d2010c021004e39fc06d80d50652077a00cc0490e1200fc04584cf01461ae414a86250f6e1ed46cb8029108e00641528499092e020c3b482770ae9012604584cf01461ae414a80490f6e1ed46cb80291f021ccc35181f50f4628bc05f845b093215d411482e8817f1ed43db8733007e022c26780a301da02fc7988069043e0bf40a140bf803207d43db86250c2a051404182e914ba0bfc42c8a2c809300fc04584cf01461ae461382950c4a03a435181390e260a2405f845b092e1c64114804900d23b1408e832902ba28bc33f82e9004e3bca0aec329007e022c267815d03320c3c6d5415d8e723cc40128075065a339c5da83a7191e1e74174814a823b295c671867f0fda0cb40b3816b1e6102fe613808b099e03a43518713007e04e405186b9052a189447a85751d4a04740ae8a57017e2ca427c8d3b0dda19fc1698188817f295c14a8069017e12645ee8719074e19fc0c4c79d1975057601f88f50a963a9404584cf01461894324830f0b9a173c2f7815d0d1a1dfa0aec469019e1c642ab8ec5065a336a08ec62514c235bc6cb830f0a5a357a074c08b099e189401f88271ade0ca407486090c920c3c2e485f11a8215dc2bd8b8d0bba12740ae40e991ea15346b4408d8c961fac08e408b81d2073c0c4803f0116014c276813d011903a6074803f0116014c07685750e663a940e08fe90c9217bc1038729108602046d341cf81d2022c01f87af0f6a1ccc75281c10c9217bc6ec88430d26086c3ab41c1807e022c276808b0d5203a420c862501da028c52286b90e521c320c4c0e9007e022c02984190c4a03b441384ed1b4e04f47528189148a1ae40f041898e6619242f782070e52210a074c03f0116014c31287b701d2209c276813d1d4a353c324830f0bde354c2a08d4481d31edc01f808b00a603a42ba8fe9031201fc0408d550ed20b4c6544189807e369a074c7b7011600fc3e884ed011b18946a785d31aa9) (q (ReplayFast.packedGroup 6 0x1a4c20b801b0e621cac3308659040201c4189823b1c4e25d42b08225095636ea041c01b0e62198432c84b5010608b42ba8f63106225e436d422d806a1cbc332865f0032098c48f89291d223ce41168efd016201bc63d422d8e5e1472041c4b500361cbc39887bf04ee25e44188083045a159a13bc6610cb21b6a041c02b010508b639880190eca1cbc3df84b5006a006c33282c90c8610f43f884e11b3a1e44051421788d2268200dc72f0e62085c00d802b0f7e248c081822c80371cbc1648217096a094c12687310cca1cac32f801904ee002c08185751ec63fdc48f8e911d0a112c26780a3092a3a7435183eb1b26006c77a8713002a14a433c884712b63d8200dce9d03ee09bc7cc8f61003600dc01d8c3911cd09de01a83eb00de019c4498267923e098e6d18f630a39020e0418da2845b1cc439787bf005600d433283eb00de019c449891f0936368a112c2c91139085e395873104a6105c39782078d260802011c5e30045026e03b809a84031a8c4e840d18ff217041a8846902e2028c14884da81430c3447f8eeb1f8e2414458890b07c6209c16a8e39056a0eb41d782bd0141022e3da808a814305fc13787a5022e0244009801501ba0284068405b8032093c02d88ff1c4e080202dc24f061a1e8402d821d049e3cec7568b39095612d42b0406b904e0b543da878080b70f8c127830d0f42164c4758f0d1c1e016c32c89650d02195408a816f06a21fc43b6876f0e661ebc1fb405b849e0f8c076806b0596099402d42019e761b320fec035096a10aa075c41b0d9619fa01fc73301d5008e01f80230032138405186cd042e074e2948560807f008c00c803e80d703b47c1403f8d462104270813900e21a8c364884109c21b3438983eb0d061fd435f8f768047008c01f806a824700ac2b385b680d70064035851f0a320e3a035c0190e3e1b3442086c90d46105c39c80ed0e2609bc171867f0d021a4c3fa809d0d2e2104351803d014612140358430813b1afc690406b820a0b7c08b830503a5008e01f8023043a15d439c86a3108201ac234846d0056159c79e8e5a80d7210436486a30d0a12d401a806f00ce15d420a87390032368c48f88311d22389c742897908961134267854b0e26396c13782df11aa3e644498101014619e42998439063a13d46e687ef09460db4729883c804700d40378067007e15d420a87390bbe1734076869b0cba1b24420806b013a05fc0c2821d096a132c0918e5b05be0b9c0fe8da3123e389c44988d5020207dc0a580130046012c33f8535045e080434a8e191ec107f621f84411a5a1c2c62b409d80d6006436685751082197432a806f00ce177c2e684b50996048c4d3809d087e11b405987bf11721fd44bb86d6813b12d432e806f1b46247c74280b3099e11140518d390a66027469941238aea2104364865d0e72159c2368f63106225e44688d730fe21fe43ae406b8aea2104364865d0d3600641378d870e2621b43668523024611b42b3806a824712d46878d0b013b214c6b9406b934e0064420869b0d9209bc36684b51b0e11b422087bf1a721fd41d08d370fce334201fc5d50032089404e818700d61a6c01f822d104a1b24091826f04e2361c38984db0d9a12d410381fc824708942ea809d00d600fc116818700de019c00c81230cba177c2e686cd096a132c1318bc71ae614cc4298bc884c711a4051422d830e08b2091c4cf024500fe00c803f08c901ae00c806b08ca01ac3548419044a061c2ea809d0e72177c2e6801901da098c41286c909b61c4c366826705c612d426580a30e3e14cc33f8bc910a6215c42d8bcd17962edc3af83070fb5098e11281870baa0274116c0190bbe173442086cd096a132c5e7422b98f624a2091c123016501ae01f8035082a08940c385d5013a01bc033806b0456133c116854b089e31ec49a422d844a175404e8187007e01ac00c86cd03fb1a8c42087391cb6061c115886d03ee1b242ef85cd096a132c4f58bc7179e19fc236853508161fd434c8bcd03fa208c116422b90821b2435187390bbe173400c86cd0e2612d4265827f179e081c4d38e5b06020ba2103cecd00562f244298857179a2f2c3f3879717620e745d3406b90821b243518067003203b4035828d04221b3412985df0b9a09a425a84cb172100fe112818700de019c39c80ed082e00fc13886a30d92210403582e30cfe1a0438c86930d7e094c3fa89b080d7006438984cf04c61b3201fc22b063a1b3c20b8225030e175404e87390d4621044e886970d161a4c13b824500d609fc01f827b040e0b4c5d642079082061c01f802b17be081c3cb886117c109ee00c84810056210435187390546396a01fc5db0baa15e401f42778e721b3c115831d10820ddc3f7427380563cf2035c8410d460c7436780670e720064122883d04de007400a822d03a6396c2a58ecd1fca1f2446788e700d60dfc7cc422d830e0c74367824504fe081c1c8885910b62ed45d983010fb600aa103c841045a061c1748301134e081c766802a845b0bfc174422b882e08940c385d5013a1ce407686a313a21c6434b869304aa1fe413688231725089600c84e10146176c2ea8019044a120423985790e721a8c3648841134e1c4c72d8301091d089610b821d80321b3210bc0a308d2368c41889790d4621044688138841b17dc66941d38d46) (ReplayFast.packedGroup 6 0xc4414942a98d4620dc51742a388d211b423884dd01450a4e7138f6e851b113c1cd844c81c705fc0c980e301550156353805484ff11a46d68da884971fdc7164239808a134434e8ce4843b01bc07084b11e42024a10bc69d008a1132105cd91048d07ee1fa819305e506ce2a581b283f311a42378da6836715346fe419b849a1b1a02ac055050e082a0ccc4eb02f9065612a81711b89064634e854d1c223c5c7c3414783f61afc0a341898d9a1afc30141659fa203de00c8e4a81db006414140cb88b602ce027808d016a0294307860902a1029605a84c30365027607b80e30149026e2a28348810f00f421b838f0226032c38c406b99c2108c34e8e6880b70954749402389aa061c02182d9130e04ec2a58748803701bc02180991f6e22ba00cc05b0032087434187f50036008c33586bd1d3a01c41898253047623ac7138ebf12ea1b7c01e84ab032a064200dc05b043a006c00c8413006a12d4035810305a607b40458047054211a405184e100de004447d82b7116e0af421e406b843a016c25a80350fea006c00c80ed042e01bc03584691b46247c4948e27132222d446a82a90aea026c043816f122a205a04dc5450519021e246848b0ace039c009803b02b20b7c741406b843a016c25a82170036006405184cf09b601140fc82150a96159c41382d51021008e02d821d0fea1a0c00d801900d6008c232803d0146041426784e1008a026c4c2809d02461edc0438d9b03320dfc4ca8dcc813b041402d87f50d06006c3d88fcc8137006423280a309c20114267821d00b62644742899501360b540c4409b820a00f402d81230f6e066452640858a9604da011c05b043a07b4081806b0032022c0518415008e133c27084df09ae01bc0c38085119e232c1bf862d1c6602cc759826f004502167f2854b0a9e0852011c0470146133c0c3824b004600f402d81ed0fea00640b28433097a146c746881902260d8c54d406b80b608743fa801b003211a4239848100d602740f6854f013602147f2830b04de232c49c8963004a066a04ec21d00b6006424087b7033201ac01e8485090603b4082809d010e380446a82391a220f9406f80f50c5214cc5798b29060e103a11cc27f0471066602d87f50d06006c18682bf04aa066211bc2c1199d021e4c5819a810b011403784150206153c7f288cf1bbe0dfc4bd862d1f7e06ac04380851b3d027602d801905aa36a46f0818881370b4c2a7816c80d7016c10e87f50d0601ac137809d1ca101ae00c801b1d8a12040358fc709c2026c41288270d461c4a04dc01909c208741f5805b09021edc23984690fea1a0c0cd89851316258c748897b13721b64432865d0d7e0f947df809a833700f402d87b70fea1a0c00d8fcc80d700642708ec5043a0fac02d87b70fea23e477581771c0223fc4db899d046e0a4c0358713021619e4412886507be066a035c01b0d3601ac35142939d8a016c2be87a085231c64149405b80321b3402d810300360b4c6eb80190116105402382a3014636bc26784e1006a0a8403781871136092c45d89d505210a8e02d80190206006c1698dd70116011c20a846903a60a8601a8da3123e3bac44982bb00de3b12045c4db01621194051806f0086104c01a8685096a11a44538929084d020e2398dae80b7016c10e830d0542022c041824d05920a8c34284b50aaa00d403780df012a22ac4578e85106226541cd84268547016c18682c9009109de2348da30901091e26d8eb6810709dc041805b06263a74185824504de20f400a808b043a0c34150801901da1a8c1238203123e3a147cc427780b60c4c74e830b048a09bc41e801501160c3415088bf1f32080a02bc6a509b6015a101c2c91ec1022e10e82a10032019c39f804505aa022c35284db00ae2664050c5d104c5020e16a8827133609da02dc21d0406016c48383e304aa1fe42bf405b840608743fc82551366016c1f182a100de006c15180a10e660ab404142a384aa15fa101c019040623e40bb85d11c02267436682a111aa00640768e9d05460aa641382d504ef022c38b869d04ed004620a804500210a8e351824785920ab4154420385420b24101821d0546091c35e8e9d047a09c447588ef106222fc7cc82ad007a3d82123c2a30d460a84101821d059201bc00c80ed048e15d420a82a9006a1d8c15642a98e66105c3498daf0286120c242867f0f82087a123c2a30d461ccc1508203043a0b24002855501be0aa448f82ad082e1a4c2b082010956091a156c5751b463d8c234802b0f7e159c2de42a9830a037c1f280191d0a242c7cc899504de133c38980a30cf214a44128561075e12d41568acc85470a84101821d05920b542aa882700320f940c283af121e24444188e7706fe265426780a308d2368c6d442a18546087410bc2a1014611a46d1891f1c4e013c00c8ec507d608dc10b80770cf2035210bc07104a61afc150823b0146085c47542a38ac23d5c15080a300b610bc0828342854300642704293897e36aa146c6870f6e3cac7c3427d9b9a1eaa13dc73300561efc7a98923057a32b213bc01b05aa1e043c4806b045b1ebc2a586b48407002c769806683771a4401d820281a336d40fb81ba8037087439787310cc2006400d83e3061a09543fc822d096a36744bf890901a108b600d805b0e5e1cc43958083882e081a00dc72f0106))))) (q (q (q (ReplayFast.packedGroup 6 0x28400c874c828f006401187bb16a1028601180191182152c050801900461eec17881470a62159c5a88345060a11a40878155051a24b44908e3304f6368c34941558206006434d865f106e375c09c4147828e0c4c7fb801900460bc40aa816b020a05b4089816f040f1afc3dd87331dfa094c038869302863d747388dd9057a0ab20b6cefd007905ae08182d31f7e197c6eb4155828e0c4c00c80230f761ccc178892d02d60b4c0aa416b920224847fb87bb0e6604146d18693007a050c7388dd902260af412887f11fe105564968e3312423fdc08182b3057a368c0a141478046051c0aa80471fee152c17880a31b5e133c6388448828f028403b8ff70a96006401182f1009e0b0c7ab82cf028a3d8c48f8e911dd605ac0518f31028e14da0b5c4cf088e112432f800b0181028601182f100ce0284496893512423974065854b1d52159c0b58daf1fee368a0b5c02300ce028449a8e5d0196152c754856705e224b470188d502ab043c0b281478e660a5422d82068197008c00c88c08143006401187330f760aa416788c10a96019c146865f0142159c5a8830d02d90286460854b011b3b247254023811a0bb408182d50e620bc401186a50142104c34281471da6032c0bb89a5133a055427688f50272152c7a84155811a0b54398801902da152c2a8831c828f040c178801906160c4c762830d096a022c1c4818705922e9c0d483f881970284011808d05da040c16a873105e23b4c47c85d1019600642a5877b0aa21ddc47a87cb1986323c0c3883b0f9a2eaa065c16d0f263692050c023011a040c17880190d2636bc2b084651aea12ac0408b51061a3b4c47c825512f6028432a8e648143023408180190d2635d46d7802308ca02045a8830d1da605dc4ce88f91c021cc416a816d021e1a941788789104a055409c4023811a1cc417880190d3a008c6d7846901e220d418687af16a1008e023841502060284234846d08d610ec74580228143011c20a810305aa1cc4150408d85aa0bc400c808d00561f2c38b816716a216fc2dc830d08d2152c05080cb11f217446d140cb9da6002c638844c8143059c38b81050e62105c2c3803d00920af415a88f91c02377c6d6844d1e1209540048ed8811b0b5439882f101421a6c32e869d0832032c0468147057a0b2415a88f90ba23804131898302d5051e16a80a10d3a032c28e865d0e620bc400c804904c6247c49488311c4e3bac45a89791da60ad400681471eba099c1268255101a373450a4267806a12d46cf8dc5012a05bc1a580dd1b7e038417941478a3a0bc400c826681971474178801906160c34164828907f1028616a873105e2006406580a106163b14186806f07f2061406f81470a3a0a2602482678006392a0a3cff70a9a085c02289351bbe293c4cc80a907421e22065c10505aa1cc400c82bd058a0b2418682b511f2377c0a38ff70a9a111c10b84cf0146392c38e80cb1b82125a0a3c731057a0b54164830d056a05dc4ce88f91c02023417884190d4a06cc3c287890f5e20940a3869313a2055635f8982828f1a944a082f108261a140a386bf0ccd02860aa86a5036602820aac08d05aa1cc47fb854d113e02843c286690e410286178808d05aa1cc41ae87850f5e050c34284130f1220940508363127a051c77c8266828f14747048419020a0bc400c81f71d3a274425a8e4b0d120e241c8810f093220bc09c871300d200bc070824315cd0286178808d05aa1cc41ae87850f5e050c34284130f1220947fb80a1125a113422382170016133c4d2813881430d8c0a1408d85aa1cc417886730366051c002800b011a1ebc3ad80a106ba1e12050c75b0f5e19cc0d982f10032195434e8e090a3a012405089990f06392c257813d084e247c74283848143028417841478ce61cdc33e867b0cda041416a873105e23b4c47c81770ba226740a3869d1c123fac1318dd7007a055401784eb0f55051e4588ddf0ba219cc0d9867d0cf619dc08282d50e620bc43c4882504c6375c6d7803d0ac23d5c087827f095636a47638e0901c217e40178e6d0f55023633981b30cee0b5439882f1000a002c006800f011a0ad447c81770ba238046ef88b1133a0e341bb878905960b14164882504c60bc46d78469021e113476387130a8611e411788e7051230340a3438d8cfa19ec08282f10032197434e8e0904c600f42b0846516a200bc25582551306387c03b408d800a19cc39b867b0cda006415e83770caa197434e8e4b009238247f5851d05aa0bc42578427123e2484713893d00060e341c48037072220bc04682271392038407c8ad68723369c0518b571a1a038426785a50a15000e31384c51b4e028c2678002871b04142dd8203130605521bbc0490ce606cc16a873105e219ec007835d0f12002c00287370cda006434283770a3a0d8c45c8e4b071a12bc77c891f084d0e3600c8e4b1c123fac28e82f10d0a04141c28eb70a8620bc26285bb02a90e1626784ed1b9e0ea42f5437785e2002c33981b31fee113449683639242098a1aec9990ba2098c02443458082011c18b434387be07aa196c4cd0c850c760158c08860b00ac2df43038caa109a179c05309da4002046c105098a20bc4e4808c85e3006471642e788d2133c08782e38d0635e2168c4dd08b108ee185823b1b8d0b0e39987bb05510ab67138f708527) (q (ReplayFast.packedGroup 6 0x1f8c4348d6c81d3002c002806f0f620314496845d12c636543408687007a32e42558f930125031634e844b0ea608fa044cdb504be37d2033c0e10355005e00b82f1050a01bc07480c50336019c6d0812280cf1b347168625018a1aa420c80e90206005c03780e1011236d40fb819b03ca1c6401e84690cfe028c21a86f703aa001c287893b00ce3a1444980ab14b21e343c78a53025e28720f2c01701d201bc0cd803d0d9a38b431280c50206038417880670112079425580070a1624ec49f893d11263afc22e865b012a3654126818c83cb1c6421a807f1fa103160748e2d0d9a005c070808909a20314237854f06321894748893b12a23a842d484ab0a59031600b80e900de1b34268819b007a1c6407082f102d632e425581030e5e1b346da86f50a1a0634141893b057e031412240e99c5a005c03786cd01c20bc4033857505ca028426882830e2a03a4224854b06f2020c0f281590f92012c12c86c683cb1b3431281e506820fb437a86c702b103a649a8e91149e24ec07185110c4a071200bc28905e21cbc0748f7f0ade1b9c354857500ee1b347de848d11f2174462f803d1efa3ca400b807f072103a6074828985e201dc15f8fbc81d303a41da81050512124600c8218876b0bc403b80891f7a2fc4397848d1dd6261471686f50dde36543438daa81d301dc04486cd08de03a41788fbd0e5e123447c8ddf02ae0a162678fd081d33d5c39786870a8a1d544c585d10509022604483b501d10e4625d8390891b040c6568cae876b0bc4246808905360ed474a8bf10e5e040c15f830b05723bac47f8e2d0de61edc3fb802b069e21644308d7081130224246c2f10919123e0b78be2891b1ebc1bc8e2d0f6e159a044c7af0d9a1cbc08180e100de0bc47e88e2d099e1edc0cd8089062e0afc2464089899e01bc03388f906fe02ac247808900fe37ac0098f28891f23e46ef80670a96158c0b58448862f3f4415b82b9059e0c2c1c68f190c22158c03e84f0838f11ac23886a90ac60b820cdc6cd01c2040c033841309621a1c057803518f6236c4578fa9038e11c404a826f03360c5a246c25f0319122e3e282e888ff0afc39787b31fde0ec210bc2d5042e0f863d78304842f1a7405e878481df0ec4775898511fe23e46ef802b061a0afc3978751069e0d4c3d783df07c205bc35a81f10a96085c077447d9c120c52233c47b04bb159410a41bb84ba0b2c0dd44638346013c7f9419d80ce067222fc0671a3102ce08280b2803700d400d4141821e05021bdc37b1fad038e07181a28633153c18c429f8d3a0a7a22cc7311f4900b60228f00802f005c01644558bde1c4210ec0350439114e0218e3488a301bc7b4444d808627ca220c2531e6510f635f867488772124011425180320942218c0711eb9092e3fd824a862b041418a442f8b460a2a1edcec507b507b60f6802281a7034c01142f785ee1cca215c73110690d060228340883f05bc489441d81c217f220dc24f1e7503c634e80f0881f133c7a6440d80862752205c2d7135d10263418e3c86cf00ac0f4410982121072118c2310045083610683668803213c01543ff9fee14721fcc4cf0abd0a9615280a287ef0a6c20543e58e8e145a1f1cdd300550ed612a8f4a876325bc01143af916e008a1d6c73708390eae14d8e5a874b0a6c5d2439f853628ba1cdc64d00550b8614d87a281070a6c04141b38aa206ca02ac2e100a907560ea8516872f0a6c36243918da21d621c6c29b0f4d0dde14d867086e71b341b1c31b01c2134471686250a2224ec7488e27180a19744c1435d806a104c03780671c421b340e3c929126a11ac26881c6863f1c642608daa863b1894194815316d509ee1fa827a85e7104c01a8892858712f421942ad82063602154c2c902850a8618f8e94853720dc00c8c4e852b1cec7aa42898ace231201bc0370b850a1601a8f8684f737341c042678056325409d4251805605fc0c18d7684331f0c10c421f90662752044c83300ce1cbc015817f038a060408181fb0b6e16e415f846909021ebc3e180890fee04bc15b88f91dd6377c4c2829b089507ee01583f51a4d05ee01587f10fea20e47ad416d80e60a120b5c4690142048e01581231e7a055644c803d08663cb405181550106158c46c851882ab2264334866d12c200ac2da41478cda19a441c87c3145d048e03780a3099e00ac03384130d0e00d40578c7b1176263c4ea80eb1e92017e015805f1b2903ae1fa8dcd09ea07ac06e8df6814311a4091857508de028415f872f05ca019c23480a306e6133c34187fb04aa16744c2898f1c4e3a1448485a3065e313c1ee8ddb0616395a050c0a108d2048a050c57508d211b423780a10ae63c0c065c2e5189e032c7e882831b8e06341ea81fb1c96148c29283710c52037c3fa8b2a8197392c129803d086e19b434b868b1e461f743ed8f61044608a47d7862901be03d4134817b0c9a2aca050c57508da0b94234803d086e313c041c669073d008e0a38155004602842ba80190f761ccc17880cb0a96020c0338fe51c6a233c15e85d104c6050a041c023014215d400c87330f760bc404182a911ee0c340aa8da70eae09540fc871d02d61aa43dd873301d505ae35f8685095e107c36d40eb8d2615840a184791d3e0b1410f80eb0991020e01180a102aa0bc4041851d09b63bf40b241558046) (ReplayFast.packedGroup 6 0x36a06cc019156a1edc3da87331e45030e299802b1552028c28b84db08da0e3a019c0c30df2036471680c3156e00ac01981551569036606180a30a4600ac0618aa9014611bc0f284e30395030e55b802b0a6606ec0f081db0d4a07940ee80d90c120fa41ab8ab1085a35d446080c30e66058206cc02b061e06cc06c41e589662aaa0f0c533156e00ac0ee810e83b700ac299845b156e2ab42688aaf03b615842f680230a420a2c31e860f01ad06ce04081b30f7506ee2998ab70056271c4e18aaf03b6365c71687b50375077655781db8e8606ee55a80810b1629920dbc0c3156e17bc14d802b00320ca443485d50c1e042c40e83f50d6e1f6c2c0833e8217036c01540c385362ae401589c71386215406186b7054e0c1c3ed81e10215055642887b5024900ce194802b003205543e887f705360fd455c88550065055655488a10055036e5328109156617bc0aa8ab10c12036c011816b156a22043b08aaf0736167c0c98aa9020a1a3c35d8013062a206c172416b8b422aba092c29b1571036e53281091566055455886090bde036c4348125156a169c2998aa8824b29940848ab30bde036c0aa8ab10c1221a40a989c50ec22abc08a859f02de076c5548a830a4e049408f8561155600d425a8b81002d05562c58aae81b7054c0848ab31102191c55a80db0b2a2ac2084c59b155d036e40480db095e0e2455540db8a9636bc04080d9955e2ad42d08a64811b023449d8e4b007a028c267874101c211bc286408d8a9e3a4404640898112028c01a869d1d0a133c20680d11d22153c764815706360a6c34d80310086006421b866b0866133c7428e2700de145c6c380eb04aa10ba068cf4904e600640aa4089806a3a147488043051a0344044854b0a9e154c234816b043e00647a040659d22367c032803501a21a0c370408980860222068c0431b5e11a4003808988963efc41940078ac236bc23980071b410196021806f02063ec436f866311250176178868d002e01743d7876d0592093c18880a3099e36bc01a807100ca08542a5808902ce0f242358447125a248470185931e3d01963b682c9049e0c4439880a3099e36bc01a8071036611c403280891c12041406880d90b2623ac4778965128630b40f2819281b30cec6e1891f02e226440c98c2c81a3195432e8767067502263b682bd1b5e104c08182d718f236945fe405d8146133c6d780350a8e1ebc17880170e561d6c02e81b308e20194068811502de022445588af132220c41818ec081a3133c3d782f1002e382404cc10508e200d42a3811502de022445588af116a26444188945084e07940c98655185902262a380710132024c12780e517e90196238869d088e24b474889211c0624ec78f81e50cae3fea02ec75b0e56028c2678daf006a151c3d7807100ba11ac34e84f7020a045c10a8115002606c40b7892d1bbe11744cc8093185a03840d1405d8e56028c2678daf006a104c2a380710792040c16b8da701c20884320862d1f5222ac01bc8f9012a08cc15d40178112005c366803708d236bc2358da6806f0bc4044828100ee005c36680d11b5e369c01a80370c421ccc35181dc806f005c068805d05e236bc0448e951b6a0ff413a80770d9a151c0dd804f020a25b401b8a311e121c5403288c901fe0c5201bc07712da041405183e50bea03640b880ff13c600da06cc1a3017e0ecc0f540d185e202241408077002e36d40878e2501b600d406c856080bb0bc40448e9506420a8436680170a8e07dc6d780a31b4e00d405b84e709de38b451885e500ba21a46cb81091a161884312855a81131b3400b854703ee03840448daf014603442358209016e28c41428d9681a30bc400b80891b5e00d420982831b6a1b34070806f0a8e03440db828907fe1c5c39f8103112631e445582bd10150a2605184cf0a1906de037893d08ba06da044c2f10506022436680e1002e151c6da8469021e38b471282850d4a1c4c412884b0512264415281b30f6a02041998783059e0b5c23e42a580de1c5c6d0873f02060bca144c46901c201bc455893b0a26189438b8da1082600d404a8093068e31e2142c4d1008a0f5c50740db802e043c23482f1050636d403b8e951f86188435280530e260f2c06d425f81aa0a9406d80ff032d0976397802284b31a0c00b423f9c120b3c18a41e59142075631383d0836f0254049824d02de1182000c06f115e22ec00040ad80de24ec49e8e8508ba000605680010129066e19d8f1f08d209720a8c6870e5a1ecc62f8545116503a62e88ddf01d20c12080c04509a2113a076c193036d03a62348dad0135005e00b8e2c81c71544708409b88d214bc6d04017802e1b3400c87b10136037407080e50502092420e8053009e133c27b409b802e1ec400c80ed01120afc04d874b1dd605dc4c2899d1b2a195434086871aea3b0204dc01901da022415f80170f621cb4366809b1d2a013c7e181a30616133c0718eeb05720ad400581011eae0b3c2588e9101d200341a481510a8a1592074c69d1ef1038e4c28d950d0e3d5a04dc01901da022415f80170f621cb43668db500de026c34e84d101d20114062806f125a24d46ef8e33149e266415c810501c60c2c75a8c2c81371fdc00b87b10e5a1b346da81f708321a9438b863506ae1f44312856b025e19fc38c84b1013504be3d8873d0b9a))) (q (ReplayFast.packedGroup 6 0x38240198057007a373c7b0809d07f103be011803312520d5c06a80191b4e36447168ee7007a02947b040db804600cc2ba8e091fea0b5400c88f902ee38044ce8e110cba10c471640d580461a0c17840d180460b542a68e1080670bc4248816700660c4c01186830d7e0344475843081a3008c7868a17001e3b4a019c01900660862036c02300830afc21d403380661c5c068804100da034e23484d480db008c12c801700da1fec12a80ee80db3bfc2c689e080831c5c068804100da00cc12e846b1ca23a7477a80d31326085c436813f0eea035401080fe81a7248471980d31b6d03460368167002e09740688999042e11a4638806d00321d4c72540d1808a005c2e88ddf051a1d4c2a58277042901060b382d5020a00cc0118259002e097400980411c12044c08b82bd01a20ebc3fd88f91dd6377c4c2828d045a1d42068c36106ea3a7441e406d85aa0414019801703ee008c20b803d1eae0124089802f00823824419806d075e37341b08375107a265435e838b117101b612e88f902ee377c4ce80d08067097400c801d004a01dc0368fcf02de00cc002803500920af415b88f902ee377c4ce82190e2e034613f821680db0b3c16a8fb2806701dc00a806d002e3f3c01980d11156247c05384ab096609dc21940d180920af412e8eeb1d0a0ebc15b8dcd0016061406f80ab10661c5a019c07700da005c25a8033014f36f440b4033802e008c12c825d003222ac45789911062368c0cd84691e22085c233401b80662acc53280a701b603440908ab90bfe006c6fc8aa703de0be41e383cd154a042454f401b8066299405380db01a2048455c810b156a0c040618ab310a6216c55b8aa70d6e0eec1d98a8303d22a94094811f02de2ac43cb87d30fb21d7c2d98aaf155222641ed8421003504861e783bd03dd042e06880db00662acc085886110ae2a9c1de8ab8821700cc5598a6505f6034406d80a71bf22a9c0f783cf078e0f3455c8aa5153e17fc084c7df051e0fbc300891681a3030c55182d714ca030c5518127150604b455880db014e00cc55989c713860a6c55c80d11bf20fd419c81d910ae214c5528a77156a2adc19b87950f1a2a843b088230dc61bac33f40d181b6299405380c31546049c5418197024204ac01989c503e205bc0378acb14ca00cc559810914ca029c019803500622acc14d8ab9154e216c06d80c31546049c5418197025a2ac43e18563028e0344448883319722ab428a86f081b7030c06d8aa702162a8c16c83950249042e06182ed01b62a9c0618a65014e00cc14d8ab907322a7c1028e1d154213d415f802281b700640618a65014e100c202802305a60afc5518aa102c20ba2061ca65014e00cc55980c301b6064c0a2801900462a8c16a829b0ace2ae42d28395073a2ad45538aa51106100c1918ab70ff6005a06dca65014e00cc54181e903de05bc1ef80db0032100c0b583a705aa049206dc03314ca029c0f781e9156609841fa80db1546042c0af8155154a0edc55c8853156e058c3f3832a82bf005c3fc8ab70bee207c10687e51079042e00e87fe81b70ee41d980da8187299405380330186064c5b881ef07720ecc1fa80db81b62a92061ca6500662acc5588591014e006401180c302be042c2018405057e0bac550816184220b32085ca6500662acc558859101860b3c00c85fb014e2a9c17c810b0bce360c317410b94ca029c019810b09e9057e532803315662ac42c880190f861ad2085c023061a0afc552843b0646005a061c01915460b543e1838c814f00cc55981cd037e2a9c54180a701860582053c033156606fc54180a7028a2a8c08582d50212159a053c033156629940e681bf03922a9c5418a77014e057c0d681618776042a053c615014d0556155831106d62a82085caa300662acc53281cd03922a9c53b83bf06722a941558aa106d6036e188863a8187030c55880331566042c55c815515461df406d838c82ab030c0538155084a00cc55982cf02c229940e48a7702d60d6c7628aa482d7008c1d782bf061a39aa085c0331566042c14d80c3156200cc559887110ee2adc55a877915460bfc01182eb14ca1d1410981c91542101c1b58a7682ab00cc0aa8ab282c300cc55981af02be29dc0e48a64818700cc559801901861c1c55c885310ae216c55b8ab5154e0c1c15383bb067210445518aa506da0aac55040c380662acc00c80c315720f0c0854155839a2992061c019156200cc0aa8ab2814f2ac40198ab301860064053861b0c322ae40aac85b154e0eec1df8aa30efa38aa053c0331566030c31580191506070c55384df150600cc556861d07822a7c05380d6818720ec5588ab901861dcc55a80331566222c085ca65039a2a9a061cab100662acc06180db81b61f0a061c0c3071a042c0aa8a830c322ab40b081a915622a0c30c8aad1efe11140198ab3156a163c0b08345071a0b3c4e28e2d1c963e44341840f0e56265c08188cb04cd05862ba81a509a2392a0aac0331566070c0dc83a30752060c2128a77154a2a7c16f82991359042e1bb838d0bae171c0198ab302162a0c0e181b9084a29dc0be8786821718641e68e248187030c4608ab9156200cc5598773156a1f2c06dc59114c9030e011883e8067030c0198881156a00ac0b58a648187030c019802b01b62ad40db87d10215036e019802b0f6e) (q (ReplayFast.packedGroup 6 0xee3468815007d00b60828001005a1c5c01d81a3009e0a2c252814905b61b3402e809101663cb40248489013102ce01a84b108d603343438427099e16c2048c05d005a00ec08280010346013c0a482cf02ce1cc40ff82bf056a05dc4ce8f1d1859017601d86cd000212942a5868d012207fc16488150c861db4040867300b90246016803b0d9a000408281a3009e052416d84a50a960244796804909120b2c06740918002068c0278149059e0a2c0b387170e6211ac066889f021e0f84616403b805a1c5c015801700021cfc01d86cd01c21344062892d126a38cc22e8901149e0cbc048806b1e5a012424482c101330b1c067406b8e2e1a1c035409180e2093c1888e6301de0a5c663809080f300040c981fa80eb05bc1a1403b805a1cfc38b80170d9a13442a380c5125a380c22e803b0592012408a8035102d00ee0708717020a093c1888593012e01ac247402d984e1b34016804f03f23fd401d87b300ea105c38c803d00f202cc04c81ff005d02ce366802d03f200ec71687b30c4a1f4419480b51a49026634e804f0002068c0828731017e30b4167889e80eb12c40e88368807700b4366803b102a026403a8060813300ec40a82c9002e1b3401680d50d1a013c7fa81f900020a2c0d18099019a133c2778ec3018e3a4448e893b03a900ee00b86cd005a03542a3804f1fea07e439881ff01a236bc01d80b30d3a38b416787b504d503560278ff503f20004145873101ba039420e896d017e247426784ed09de005416785771d8612844968e33124900b6366801700e21cc400080e101aa1ecc06d869d0a9a0c6c02284d11b5a3e3414f802d125a377c137882502fe38cc22e8901133238441678ddb07ba0c2c077878707ea03ec194808e81df0f7c000824f057e398c14b834f0fee37e206dc0170d9a035406d871901de226401e809d005d03be7048fd90ad61a941ab80170d9a035406d8719082e309c71687b30c4a1fdc3e8812f0cfe295c1078a5e81b71ecc07080710e62000401a8c5f0a8a12c423881510d0e034449489210ba20af410e8239116a254c4c5816f1c1202543a78ff5049a1fc47038787070d035636680e1020a1cc400b80011142151c06a803d1b5e0274101868f0226093c0b7809711563a447758dad047e249206ac6cd0a8e228407082850133005c36688a10a8e034440a8e2d1c1222842a380d105921cc400087b50c8604f4267809881a300d4038824f0622025445588af1c4e20c42c9833a819f000402a871b0e2a08ba066c0a301ae01a46ee407980020a2c02784ed1fb21a947cb87130ad6009c422873d0cfd01d601d80010516068c38a8075092e043c03480d680eb1c5438d86250f6a07e402780010346028c27384ef0e06033440d814f1a4900ee000828b0346309c27683570d4a3e5c3898b9f00ea01e4422803a80c301846d740c79c8e15da056c2c90e66204a03dc075171d01861128b510ce606ca01dc03b109a179201dc10d0ad60eb2019c0c7007608ba007c0011311002e01e82c2800300640008e4a80070afc2c4840880030064716803301aa000c005800101c21344237806f008a041400c84b3001e09bc07e87230e3a237c286803d12763a447428ec9132a02ac2a58dcd080634440bf81e700c2052a007c03301aa000c005800101c21344237806f008a097401180f31b9e3e3401e88bb1d0a3afc49d850b0c4e16142c78ee51ec10006268846f008a008c186800f017601ec74e80ad04aa09bc00040ad80461fec25986a305360c340c7871304120cc446c8821064e3352000c7fb09660afc0708dcf000202b47428ebf0a163c142cc840881770d8c00b400b8066008c00c800b057e02ec2a285af1c5902ee00580f701aa008c00c8f571c5a01ee25987fb1ef6106a017c1051499002e00c8e2d01ee002c76280d50d7e0472007c25d05aa1a742a6889f01a1002e00180330a0e008c00c80171eae01dc72889e11dfe0d6472584b5006a116c1c48ce918a20e641c98d0f03220a6a001c00b0626005c0018057096607dc762830d1c120d5c20c8105007a00bc03d80db04f9000e0058313002e3b14186830b006615d401187b301aa097400c8545006a12d40fe89290ba222d44c588170eaa1d3c15e87f11c960e0423880030805002e0198e090aea3fd401187b305aa035412e8019001e005c05d854508fe07f448f89210ba226447758e8512a6262c3c18ed30e9e209400587f11c9611c41c285a9000604f430f878a8177008c01985750f66003c00b81f7020a38241ab841900323d5c02b803d096600bc03d80db0176033c30382bf0ff609541d88eeb1e09033e00b81050aea382408480ef019e075c0894109844608a407c40bb804600cc2ba87b3020a07dc20c8e09005e01f400b84b301c2072c05d81df03c6052408882fd01df0bac10280fc8177005c16a8ae715ae2c2412180bb181d036e070803301f6256c17a808e801f097401985751c123fd416a801901b60ebc71c82b5057a003c19e80f701de00f47b080a5129238b2052c357014a369a077c0230066151406a87b305aa00642388429123e24844c889531c2216a432e861f0c4e08f479a400f84ba15d416a80db056a0af4769800f001638e41d78023006603547048ff5133a24a4708865d01de09c411e88ef117e04242a2842908e2035410580228213) (ReplayFast.packedGroup 6 0x10aa022c001005e00b423486cd01c21a9403f8e2d0f6200dc6d084791c6218943e880451bda0c745918b291b9a182429f857a808b005c000824f0f620afc188874b11f23bac70089850b26365201bca29000100be01684690d9a03842a382850002043c2a382d708d2038400b80730d4a1cc40178e31000e020401b88150592190a01bc0010206093c1888b37012900be00081030a8e038400b80730086104c01a80af01a218b445788150592205c47c809508860aea016cf2d00021b3425880a3099e038400b82d7000200d420980730086040c39880af0c5a1394457803680270a1c07e400f800222d44bf88ab0ff60954032400d80020b5c39889a28003004c000800d005e12cc02281a3009e04140e28149059e00b406e80e506ce003c124816f03fe3c54220402d800201140d1800d009e04140a482cf038a1cc4009802f096600b438b804b1eae00f402486bf01ce05bc04b88ab1dd612b43418924809700340008045034607140b38731094a152c009802f09661c5c20a80350d0a11ac493870f123e01dc748837a808b004c01784b3005a003438b800101c21cfc2688423007a039c0b7809711563a44742832f038a059c13f80bd020100be016800d0026000401781a30516138426a8fc301ae11a4240807101ba00fa017c02d001a004c000806f005e2a042b381cf01be028410a803f090100be006873f00de00b438b801302ce012c06f802f090200f4024838f008a028c07383750a36030a025c00d02ce1cfc037802d0e2e00ac0098001032601e40228035096a00bc06e836704c207bc0b780a70ff20f7c45588b105e624141a882af06a901160b387310e7e1c5c01580130b0e20cc24086830ff60afc499402f806a12d401f809508d222ac10a8e910a960a32016c01304aa0112006c001005e068c02781051fe600b401781f900260fac000828b0346003460886bf00e2012c072803f014a015c1738063092e035c11380fe80af004c0518daf099e0b8a025c02f0002003460880710e62041401681f900260fac14581a3096602fc48e8dcd001e012c16780c901ba0c94304803f134605a436188691c990036016802f03f2004c1f584b3001a189c07281710972025a006c02f03fe1cc4082802d002602fc167800d1eae00f478a8f750265003601780bf059e07fc01681f900260fac2598001006a1a146d1891f125220c477588b512f20aec21c800d064a33ac19a404b915622d4713899112fe012a017c013005a12cc000806f01c200bc14d82e50aea015c04e80fb011e028c104840080af13442378001032605342a58ec91f1a3a44137893b1d3203b2017c02d01c2004c02b804500aa00bc04e80fb011e028c3f98400805f004c0168057008a015401e802e80af00b407080130966095402a8057013a03ec04781710146182c17a83e314f5015e01e8105002600040c9806b00ae044c3028e291cd901ae39880130f661a0c3fd82bf0ea23c144c58e91132225ec6cf8c051c1230b202bc03d082e04140098561022605e4736900311563824748854d1d910156070806f08e200fa025c731002600040c983f500961afc11d83d907a6209472682cf0f6a3ba43c0404b80020fd40c98dc71faa0f641e9801d104a39341678ff51db901160098001049a094c0c6402d800200b40d1828b09c219e406b403f806a12d46018da2805b00fc0228055007a015c01688eb1d7e392c00986830e5e04143db87f51f9900b6009803f008a012c06f800100aa015c050806b04a61afc172829b00de00b411d83dd07aa069c3c383f307e2032c3db87f5090612143ed80f501b20dc45974057807a1a8c00082e5020a1ccc16485610756089408c84b70ae615b44028f9480ab011402580df007e15d40378013006a12d42368f6300d624a41298c00808b00fc009800104aa011402a80df02e2015c05087fb057e01ac149860480d7059429185251c96147c3148afe80af1a8c00082e50e660e946d785611e4618a41f3852b0a4e1f0455981b515e50156022803f0aea00041728013032601540a680a10ff60afc2a58057125a160c7e886051c4e25d40c4405780261a0c397800105ca0a6c7018963005a1d443db80ec808b00fc2ba800105ca01bc009846d1ec6065448f81931d22389c0a686050a96160c0b2403f820a004c0008731007e105434e854d008a0a344968ddf1242380c4b189991ec600b402b805d0f661a0c7658e111fb62094167818d1b8e0f543c3836f0fea366a02ec1d31b5d012e6e6804a80af00fc022854d0d3a0a344968e03005a004c4908f631bbe26644b1845d0e62095402b80df02e2025c255856104961ecc3418e6e80af004c000819300aa1ecc3418d951c220b3c3b840558002064c01e810500aa36bc2b08483090a14ac293811703de0b1416583fb045d00fe03780131c12091c02b8ff508d200d425a8da3125222d472587b5007e205c02580df0c52024c1b4841e809700040c983f5001e14e40f5403f848e11a400980571b46392c4188979096a1a1421c402d8026000421782530505004e3668001005a1c6c35182e500aa00fc5408567071a020c1fb87c90f8e07142528159033e01ac009804b1bca0664019403f8d9a0004016871b0aea00fc05d805d013a064c43a800e80bb00b42ba86cd007e3cb40e88340807f0414000802d08c5)))) (q (q (ReplayFast.packedGroup 6 0x3f443518d870a3e0e3a010c007057e004c00e803d0ff61a0c12a84650966008435f8ed51d5a260a010c001000a1fec34186a31fa201fc0ad86e0803b15142d740138002001c39782bf0206005c1278311057223e47758e0111fe26142c98e2d0fee36543668353069e1edc0b7817107be00ac0f881eb00be01a46f68196800f001435187330026001c3df839f05ba00746d786930ac2161c0a1810f0912121c74f82cb09921b2c13c401d800a001c009801d014611d47e8401d800a1efc0878304800f0004002801304aa1ccc08183ff000e005420b86930ac2080425586bf0622260c4758e271e1a39dc4ba8fbf0caa197c6cf8b3905720d2c1034015800a00040068047082a1a8c7b18035123e3a44449815700de01c42678138800f0004002801304aa1ccc20c801508ca1a4c00384b304021afc03883110882260c0b7817111de389c75c8975012a10f406e80e106690056000800504aa040c131891f1c4e005402a81ff1ebe1d5a00ac0010116136c2494013800200143518103002e1a341888013068a0a7400783f70052152c15e82b311f238046ef89830cba0a32009c0050002005c188807102060ffc009837316e6133c0878d35006a36ba009c005002e093c38d8c271f021ccc35184191b2e07cc13289f113f201fc3668e25027a0f141cf400f800a1aa42b183f6801b0a6c002c001000a011c2a9869d051a24b471982d7001a003c011872d02060302007c001001a001402385530d3a0a3449a8e5d0e4d0036000800f05ae001402385530d3a0a3449a8e5d125a105400a800d18223f6c01382c9007a36bc7fc810f02fe3eec08b400d800201bc00280470aa61a74146892d1c060054022842f001e24d472e8103007202e4006882502fe060459d400f801e000400280470aa61a74146892d1c66040c16b8056801f00040378005008e154c34e828d126a39744968e031c66105400a810305ae1cc439382bb18f61d2c302830b00620af45ac8f18800b0004007800509da369c0298013002a0bb408181ed00a2022c03b802113c23bfc09e88670d72096c1af83590611003e00a800f096600141f58013009e008a002c001001e0384009818705b20bb400280fb03522a1a002c001002600540f68005005a008c015800f01c201bc0c380190c0e00747ec854b1fca012446784cf027a03a200ec01d009a219c07c402d801e03840378013005a0004396855105b23f940fa88cf1cba0dfc4ce81ab07423662007c0f7002500160008015005a1fec0178013030e010c16c806f04aa0384259800f00b60254002803500ca36846f9821507f2152c0244065800200542a8813b119e39744bd899d1b3e038a017c00100260b6400a84db014611ec01681c100d900b601180138002004c14584ed002a00bc029813d005a304435f82d711ea152c6d38469008a12cc10d80711b42131c03286830f66018c36d8957133225d45ff8d991c4e065c1fa882504760f62032c01509660b242b086930552190c2648fff08a900be009802d182223d42a58da708d213b400a84651c9611ec3da8001008a01c46d1803f124203744a98ed10a4100b600a802f005a0954259804e805f000416b8013051613b400a802d00a604f447a8da708d2107403288f90ba2368c6d084c7005d0196000810300af1cc40ff82ba805f151c00a85d11282098c28985610c3e189c31284c91c9a37e404f402d8026369c234801508ca02c44988e4a8027000400a804300de004c03f802d01c211a4022803f005e1a0c23b84790d4a38c46d084b302060b5c027800d00ae1afc03188cf11f2362c05c84d91b9a05fc1be8e1703cd018e4bd86da80af0a0c74e82450e26095c435402f800200542598045000e025408188ab116a224c7d8897f0cc61b6a016c001002611a400a806f08ca104c01a822b1b45004e00080130146133c26d802f005a0e3c22b85f5007a005425980e1008a01bc08182d71cce015c50f82150a9601240bf818103f5015e7ea804f8002005434187fb057e1b8477d874a8027000400a80450146136c02a8551005e038400984cf00de010c08182d712ba01240bf804f0d7e287c0b683f5001a373413783d303ce0424177404f80020b5c08180150146136c01e84370d2e1ecc39684b3099e0114141804b1c9a37e43b8872307b20bbc4d1886306021fec1368c3280971a0c3fa862506ca1b82024c001008621fa022c24d04a609540c6402f8146136c6d7802d800200d4209801509660384037804308b202bc15e88af1015005617880151c59009e0008035082601c402382ad02e50056000802d005e01143d8872d0d9a00540b985530d3a377c4cc82d70f090056613828b002e01c420c80530d4a01fc47a813d0e26107438d825f004a0054013804901363684494803509623dac08940498002212c61386251fba172429e88691aba176433f4045800200bc0878469005a0a2c366841d009201142a98173010224b471980f1065a07fc40a40458a8e309c0878469002e1a946d0871301a22094022404980021b34017810f08d200b43da842b0002309c145868d00a61a9447a87130e36212c7ee825f0b92257a022c001102a0b243dc86430b660bda017c02d005e000426a8da702e624b44908f9c805f00046d7802d006a13546d3846b0c4100b6000802d08d200bc0228e2d0f62) (q (ReplayFast.packedGroup 6 0x1c400786bf07d60a2c0238103125a24d470189771cba3d7c11d824107b61e1c0a98006802f36bc0408008802b0034005828b007a138426a8ee30a5232e2009c00b00020044007810305460052008c003001600340028001001e369c7bf807f0a96004416884b30102304414583eb00121afc0388ee3083a1a0c36d897d1f1236aa008c0030016003c6d384691b4620c44bc88d11821003e001800b000a004c00d8807001e00f438c831f197212ec5b984ef1d1a0042007c0010016001400b80710026007c373834502060bcc343891f1e3e003a00fc003000a39ea009c0050016003c00f846f002600f438c8b731c5a133c31280311d2232e449d86e8802700042a78047069a004a00fc005001613b45b9401b8016000c0838175034201ea009c005000600ea007c005001613845b9400b80020014006800b008601bc070800f030e1a8c0098027015609bc13884cf1d3a1c4a009c0050002004c00780190f860b4c0c380431176397c08182668027003c037800b0026006c13888d51c2a009a00dc005001a000400f801b08d2002c00984b30d46003c169818701c201bc0218e9d0e26040c137802711763a1472f893b1fca04c42c88512803f000400d800b002612cc007818701c2145403f89e5037a01a4547401b800a0004009800f030e006400580e100de010c05184cf015622ec4188e5f1cee00c40118ee71fca00f421b854b1fd20e5c04180590915004e178800f8002000c002800b01c201bc021801300561a8c00784b3008a006c234803f1b42134401788bb117239dc4bb844b0362367c0bd83f680370004002800f0026002c0518123099e1ccc0a087bf038e237a007c0050026002c070806f184e006c0518e2508d209bc007803d0e32368465c84d1031612ac74282b0801f0004002801b0146004c081806f0016010c179835d123e026c007401b8002004c015800b01c201bc02184cf005e22ec74280af127600f47968719197211a408d4013800a000c00080251fa2004c71686bf00160114259810308be00a43418063119e006c0708469003e134423c878700de010c36d897512fa389c4a18eb9085e08ec2898097000e187c0e48ded09e900a6001800b101a018200fc001001a000c0028fd11c5a1afc005804302da09bc7718e710a1a1a0c6e8893c802700140128fd1003611a400580e10c4a004c25980450d7e144c3118d8c80270014000800300161894012801b08d20384613871b1c4a150c1378287105e00a400987190f6e00b426884791bda08dc01983f1006a22ec74289551276144c25585570b5216b47f48153003e252a01ac0010006002c070806f008611440548dcd1a7d00b6000800b01c2010c3ea851080530004081800b01c201bc02184b11f6e24fc2894025803611a400580e100de133c03f8209006224d47488a4f127600bc30f860b0a1621a41c1401b8016038405184cf004a00a4259804500aa00f46d78683009610dc0008003008a010c00580e10d7e12cc03786970e4609a436d801b12ea25f407d8e8512863ee40754029800a1a8c6138029005a3cb2017c0010006002c021844d01d500b60058471006d00a600180050146002c39988a11b5e151c34680ad016e2252012c0030016005c7ea8045004a01f402a8086802700140018733102a0892005c0f70015004614a85e480170014000802f0052392c000800b099e028c2348035005a153c01781030f6e0044720896b1da1004600080030f6e120c2a783f51b9a0044009800d1ad233ec299885b1ac1004600180011b9a14fc2bc86370c2a07aa005c001000600b4037810300860044005846902ae24d4527853301d5002e0018001020600b40088dcd005e00d401e808d086e002c34580138a921f6a008c0011c823984206400b800a0004001802f001600d401682910d060044397803d00de040c3db87f5086e02243368397130a102c766875112ba268c40c82bd04f50046001800d0002153c20a806f0206010c00888a70c5a23bc49a88cf00260a3426c80450cba08ec2178fca806b0174017c00500060004016841500de040c0218035015e067445388bb099e24d420680eb005611b40ab402d80020014081846509b60672014c4810246161a004c00500061ccc1544007801a00041ea83d9059e05fc0984003800a0004001800700321f0c1a2802b005e3d1c0168255020608c401182d3057e23ec77587fb1c5e23fc1338353069e05fc0c18074800700040028007005e3d1c0168255020608c401182d3057e1cbc01488f911f63bac3fd86831c0238bc47f8985069e000c3a885a10a1204dc09a8757001208d2017c001020600140008007003200e43e18187008600ba01cc001005a001c1188023057e1cbc77587fb0d06114c4c2800280633dcc000402f84620b4c010c02111f500b617880068053000400382d30081009e0338000804338bc133401d800a00041cf82e1059e0212009c3190001001e00080050206001c15f872f0026095434187fb00420074014802709661b844ba89791dd63afc15c875103fe1ebc18b4029800a000400382bf0e5e004c010801d1fa21fec3418255020612d443686e1024625d40ff8ef68043000408186bf0bd1007600280010042001c15f8013003a1fec34182551fa2133c01384b308de1b844c08156804f00140068e9d0506) (ReplayFast.packedGroup 3 0x4c00a84b318221afc1f5801100121a0c0bd86df12fa3ae44ba8e271ebe0f6c07280971286005c23480070392144a003c001000600140058017001e304435f807107d6004c00a84b300220024341817b0dbe25d4713823b1dbe0a2c1a28103000e0fcc4978786802f00441824009800a1efc004401380020014001800b182201c400886e7068a003c08182f3123e368c49380d28023000c00280010016003400781030022011c2a780130d46304414583eb0a0e1afc00a84b3002e1a0c397801b02ae133c0518e2500c6020433b88cf11f2102c00e82bb02a60f6a00dc00b001a000c00080110a9e004c00a80171822))) (q (ReplayFast.packedGroup 2 0x440038001001613b4009c13903da38b2007c001000e002c007810302b9004600286a2801f008c00340098032001e001800b001a001400886e7082a003c60883eb0d7e004c00a84b3001205ec341872f0dbe25d44be8e271df2250c7af83db01ca001c3e1862b0a2610fc2874007801a0014001800b001e) (q (ReplayFast.packedGroup 1 0x41698006800b002c00280090f8500360058001000a0d12005c0110012003400380010016005428382d3001e23e46ef8157099e004a00ac009001a) (ReplayFast.packedGroup 0 0xc0008009001a002c00281030042003a001c0010016001c00182508013)))))))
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
  exact refute (finish_target 6 217 (init4 good) p529996 ok529996)
