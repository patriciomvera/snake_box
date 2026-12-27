import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s529931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956299961) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 7379517379178834346028) (lf 68723839311931) (lf 68723839311931)) (node (lf 136903762043081) (lf 1622086) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 13624270987) (lf 17114816703) (lf 13624270987) (lf 13624270987)) (node (lf 15503515783) (lf 7895981161854204739600) (lf 15503515783) (lf 15503515783)) (node (lf 96111964126363120197550110) (lf 819754093865517108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 141302345474265)) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 1433743) (lf 1008885487811330064) (lf 1433743) (lf 1433743)) (node (lf 98531217821735768226848834) (lf 9298059835337991585850) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68727060930637)) (node (node (lf 118208171532423) (lf 3326269) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307680279) (lf 7084369466302363254814) (lf 34638307680279) (lf 34638307680279)) (node (lf 7584096333) (lf 9298276015816687157320) (lf 7584096333) (lf 7584096333)) (lf 2007157))) (node (node (node (lf 80273610948740) (lf 16980598971) (lf 80273610948740) (lf 80273610948740)) (node (lf 105014032031887) (lf 864785690951942188) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899919687708) (lf 7600959372857044434988) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 2056415)) (node (node (lf 81000834017453136196747268) (lf 70926889590897) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1908901) (lf 810727103401459728) (lf 1908901) (lf 1908901)) (node (lf 140200551833759) (lf 963869282075836468) (lf 140200551833759) (lf 140200551833759)) (lf 942183)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (lf 130307497500845)) (node (node (lf 14564139157) (lf 3211601) (lf 14564139157) (lf 14564139157)) (node (lf 135801968418967) (lf 9298023791147809767454) (lf 135801968418967) (lf 135801968418967)) (node (lf 133055269986450) (lf 9372062994310682837068) (lf 133055269986450) (lf 133055269986450)) (lf 139104664461493))) (node (node (node (lf 1543626759) (lf 139105067245757) (lf 1543626759) (lf 1543626759)) (node (lf 10625756967207516225552) (lf 7084252365015470014480) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 139101174472877) (lf 810743596075876398) (lf 139101174472877) (lf 139101174472877)) (lf 14832738461)) (node (node (lf 1171471) (lf 141304359002361) (lf 1171471) (lf 1171471)) (node (lf 12483674250) (lf 7600896307069098344464) (lf 12483674250) (lf 12483674250)) (node (lf 106115691421857) (lf 8265006136212335362102) (lf 106115691421857) (lf 106115691421857)) (lf 1908965)) (node (node (lf 10182836931262867980292) (lf 3293463) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1089971177462849682) (lf 8264961085922410414108) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7315496973) (lf 8265105220901695832128) (lf 7315496973) (lf 7315496973)) (lf 17114456239)) (node (node (lf 12550643867) (lf 3539297) (lf 12550643867) (lf 12550643867)) (node (lf 16711622839) (lf 9150512888952648220702) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 9372026966613175435342) (lf 119311441649815) (lf 119311441649815)) (lf 113039213253971785714155574))) (node (node (node (lf 9731907719) (lf 9335178535360133824700) (lf 9731907719) (lf 9731907719)) (node (lf 8265006124671624773776) (lf 7379409277394614468624) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356211759) (lf 7896134300734210031662) (lf 35738356211759) (lf 35738356211759)) (lf 14967038111)) (node (node (lf 96217938927759) (lf 141303956250817) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 7600977371862391160848) (lf 130304007577741) (lf 130304007577741)) (node (lf 9445602264933595545760) (lf 8855401025763917086774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1892551)) (node (node (lf 10256777031044682629126) (lf 3440941) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 8855446047466539712540) (lf 99517816152213) (lf 99517816152213)) (node (lf 13893165199) (lf 9150503904843137646664) (lf 13893165199) (lf 13893165199)) (lf 141303419347121)) (node (node (lf 85837127663781805736230924) (lf 3309941) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 9372062969021915398174) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603593) (lf 9372026976508780085344) (lf 48934106603593) (lf 48934106603593)) (lf 9150697582724241866934)))) (node (node (node (node (lf 548869) (lf 136905641107641) (lf 548869) (lf 548869)) (node (lf 17044242358287) (lf 3309953) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 7527109346167288709164) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272265) (lf 2015350) (lf 15101272265) (lf 15101272265))) (node (node (lf 15944059559947) (lf 9445881521099733975230) (lf 15944059559947) (lf 15944059559947)) (node (lf 466993) (lf 6715398548333900709904) (lf 466993) (lf 466993)) (node (lf 96114251527134608588390430) (lf 9297978767246163886132) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1153045214564942040)) (node (node (lf 88520417992845) (lf 3375365) (lf 88520417992845) (lf 88520417992845)) (node (lf 7583834161) (lf 8855401004873196158992) (lf 7583834161) (lf 7583834161)) (node (lf 98531217821735768159698950) (lf 1008908577555513402) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110016382146554406048989228)) (node (node (lf 10134659209) (lf 3350935) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407757334) (lf 8264961087021922041886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510157841) (lf 8855365009061525962828) (lf 6510157841) (lf 6510157841)) (lf 68727597867061))) (node (node (node (lf 1409392645) (lf 1144052860663513274) (lf 1409392645) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 1008906378532118582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187765) (lf 9150503889449974857772) (lf 106115557187765) (lf 106115557187765)) (lf 1728667)) (node (node (lf 86321394720901) (lf 70926889525313) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515657) (lf 9297969740255699828752) (lf 1515657) (lf 1515657)) (node (lf 9371810785588751483038) (lf 9150548929844295155764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 876611)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 9371657643955939688476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13490512009) (lf 8855355995265201438784) (lf 13490512009) (lf 13490512009)) (lf 1080994217999302828)) (node (node (lf 972865490509791368) (lf 3391829) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135801968320663) (lf 9150485867354883948574) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1117005965339295822) (lf 65426915254343) (lf 65426915254343)) (lf 1117027414004498612))) (node (node (node (lf 10134560903) (lf 141304224719037) (lf 10134560903) (lf 10134560903)) (node (lf 10805829777) (lf 702640712344371216) (lf 10805829777) (lf 10805829777)) (node (lf 139100905906333) (lf 8264961095818015064110) (lf 139100905906333) (lf 139100905906333)) (lf 6510338135)) (node (node (lf 81604190059559036492267526) (lf 141304358969585) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11068532865973856010252) (lf 7600923328666862616592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 106115691323553) (lf 7896125297933001785398) (lf 106115691323553) (lf 106115691323553)) (lf 2007269)) (node (node (lf 83418980840616371454885892) (lf 3375389) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864371) (lf 7527136358968959959068) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (lf 139654084542638)) (node (node (lf 12550627475) (lf 3195245) (lf 12550627475) (lf 12550627475)) (node (lf 1581241) (lf 8265105202209998159902) (lf 1581241) (lf 1581241)) (node (lf 135804653068487) (lf 1117015860944044116) (lf 135804653068487) (lf 135804653068487)) (lf 136905775538359))) (node (node (node (lf 13490004101) (lf 14093889002893577470014) (lf 13490004101) (lf 13490004101)) (node (lf 3557072901) (lf 7895918111459421437968) (lf 3557072901) (lf 3557072901)) (node (lf 69823350956079) (lf 9298086850338686091310) (lf 69823350956079) (lf 69823350956079)) (lf 9371954918370892693662)) (node (node (lf 96217938911367) (lf 9482770506747171700928) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884109) (lf 8855355968876922372112) (lf 130304812884109) (lf 130304812884109)) (node (lf 581699) (lf 8855446061760190873654) (lf 581699) (lf 581699)) (lf 8121032777)) (node (node (lf 84023517546408279781031942) (lf 3195187) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702859493557) (lf 6420241643651337650206) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510207053) (lf 9150512912042392404040) (lf 6510207053) (lf 6510207053)) (lf 7852679219)) (node (node (lf 103914386186389) (lf 3228023) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325107) (lf 6862972516317008347180) (lf 12819325107) (lf 12819325107)) (node (lf 53332287332425) (lf 9298276037806919712880) (lf 53332287332425) (lf 53332287332425)) (lf 70926621139061)))) (node (node (node (node (lf 548875) (lf 9445854497302812360888) (lf 548875) (lf 548875)) (node (lf 86441664369572614550798350) (lf 918813493921603600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311925) (lf 7600923344060025405484) (lf 68723839311925) (lf 68723839311925)) (lf 1007699)) (node (node (lf 42333143965709) (lf 70927023841377) (lf 42333143965709) (lf 42333143965709)) (node (lf 1368229) (lf 8264925050528321617936) (lf 1368229) (lf 1368229)) (node (lf 106115691307167) (lf 8265006135112823734324) (lf 106115691307167) (lf 106115691307167)) (lf 1153045214564909216)) (node (node (lf 97317584773261) (lf 3457285) (lf 97317584773261) (lf 97317584773261)) (node (lf 16174686383) (lf 9150593946049359642640) (lf 16174686383) (lf 16174686383)) (node (lf 127008023060679) (lf 8855446063959214129210) (lf 127008023060679) (lf 127008023060679)) (lf 139104396091621)) (node (node (lf 12416458903) (lf 3162439) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 9371765731446508404766) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396644405983100600336) (lf 9298122895628379537484) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 112434676557187077582389300))) (node (node (node (lf 1122437) (lf 70926889492541) (lf 1122437) (lf 1122437)) (node (lf 8191210140077751713934) (lf 1008923970718318659) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9298086849239174463532) (lf 103916399665325) (lf 103916399665325)) (lf 9224371956932425629850)) (node (node (lf 112711552868493) (lf 70926620958785) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550791341) (lf 819734302656217104) (lf 12550791341) (lf 12550791341)) (node (lf 35738356260897) (lf 9298167918430513791028) (lf 35738356260897) (lf 35738356260897)) (lf 1892581)) (node (node (lf 12013723795) (lf 3227925) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 7527055294175667142684) (lf 100617462112403) (lf 100617462112403)) (node (lf 14564270217) (lf 7896134310629814681664) (lf 14564270217) (lf 14564270217)) (lf 16175128783)) (node (node (lf 972878685320413320) (lf 3211609) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076626847213796245654) (lf 8855355976573503766558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827109511255))) (node (node (node (lf 13355835527) (lf 139104664527069) (lf 13355835527) (lf 13355835527)) (node (lf 123705863954577) (lf 9150287701274697891856) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401632412) (lf 8855301942174068244526) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8523604047)) (node (node (lf 81605370723245044590043142) (lf 141304358904001) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12684992677) (lf 9298023783451228373008) (lf 12684992677) (lf 12684992677)) (node (lf 141300197728441) (lf 8265069186607118663734) (lf 141300197728441) (lf 141300197728441)) (lf 7986815079)) (node (node (lf 12147990677) (lf 3522847) (lf 12147990677) (lf 12147990677)) (node (lf 64325524299797) (lf 9150449837458353291292) (lf 64325524299797) (lf 64325524299797)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (lf 8657969261)) (node (node (lf 33537319477275) (lf 3342701) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399027) (lf 9371909846634584522782) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002144061571270) (lf 9150593984532266614870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775308983))) (node (node (node (lf 1138699) (lf 17249067259) (lf 1138699) (lf 1138699)) (node (lf 12148056197) (lf 9297870661063897497616) (lf 12148056197) (lf 12148056197)) (node (lf 69823216705591) (lf 9150593962542034059310) (lf 69823216705591) (lf 69823216705591)) (lf 8657838169)) (node (node (lf 6420178585566483398790) (lf 9482761497348356702400) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819243183) (lf 927820693713305616) (lf 12819243183) (lf 12819243183)) (node (lf 15369609349) (lf 9298239977124063477814) (lf 15369609349) (lf 15369609349)) (lf 16712016101)) (node (node (lf 12282224791) (lf 3326259) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460757) (lf 9297933719155262193694) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583948873) (lf 9150548940839411433544) (lf 7583948873) (lf 7583948873)) (lf 16443662547)) (node (node (lf 103914654638221) (lf 3342711) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845889723) (lf 8264925065921484406828) (lf 16845889723) (lf 16845889723)) (node (lf 12691792317210438565960) (lf 1146892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 66528306077785)))) (node (node (node (node (lf 1204357) (lf 9445854496202495295672) (lf 1204357) (lf 1204357)) (node (lf 105014166282391) (lf 819741998096760862) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570810909) (lf 8855301941074556616748) (lf 68723570810909) (lf 68723570810909)) (lf 2056413)) (node (node (lf 80999653353768227677749252) (lf 70927023808577) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1908903) (lf 9371729694952907980816) (lf 1908903) (lf 1908903)) (node (lf 140200551866551) (lf 7896134304032744914996) (lf 140200551866551) (lf 140200551866551)) (lf 942181)) (node (node (lf 792721505079378060) (lf 3195149) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12953460881) (lf 9298239956233342550032) (lf 12953460881) (lf 12953460881)) (node (lf 963883583378350214) (lf 9372026955618059157562) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104396091565)) (node (node (lf 10805747849) (lf 3293511) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 864777995511398430) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716473472743178256) (lf 9150666036628746534988) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 112434676557187076642734132))) (node (node (node (lf 11074183301) (lf 141304224768245) (lf 11074183301) (lf 11074183301)) (node (lf 10625612834976808796176) (lf 6346382602065745772560) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139100906021021) (lf 8855446056262632734764) (lf 139100906021021) (lf 139100906021021)) (lf 15101305037)) (node (node (lf 7527046280383705464964) (lf 116061638510497148659564608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102266259734666) (lf 9150404794865009737744) (lf 102266259734666) (lf 102266259734666)) (node (lf 70922862567457) (lf 7896044233139708969014) (lf 70922862567457) (lf 70922862567457)) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 3162391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 9297969746852769595420) (lf 102816619585683) (lf 102816619585683)) (node (lf 13758980235) (lf 9298086860234290741312) (lf 13758980235) (lf 13758980235)) (lf 16174932143)) (node (node (lf 85231410240267290920763402) (lf 3342681) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 927828390294700062) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881991) (lf 9298167932724164952142) (lf 122610110881991) (lf 122610110881991)) (lf 113039213253971786519593046))) (node (node (node (lf 7305658333200028598407) (lf 9445872513900345131228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 6641539514444890226704) (lf 12953329809) (lf 12953329809)) (node (lf 35738356244535) (lf 9150485876150976970798) (lf 35738356244535) (lf 35738356244535)) (lf 17114603743)) (node (node (lf 113809185431691) (lf 141304224751809) (lf 113809185431691) (lf 113809185431691)) (node (lf 15906349229) (lf 8265042144118633463824) (lf 15906349229) (lf 15906349229)) (node (lf 141300197695649) (lf 1008906378532257846) (lf 141300197695649) (lf 141300197695649)) (lf 1908967)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025331) (lf 7896134290838605381660) (lf 134702591025331) (lf 134702591025331)) (node (lf 113813078204559) (lf 7600977402648716738632) (lf 113813078204559) (lf 113813078204559)) (lf 17248952557)) (node (node (lf 33537319477261) (lf 3178869) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 9371954882630858309662) (lf 12819341499) (lf 12819341499)) (node (lf 9076798002144061472918) (lf 9298276023513268551766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310192311))) (node (node (node (lf 1155211) (lf 141304358953151) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 6862963493724590800912) (lf 12282355879) (lf 12282355879)) (node (lf 34638307647519) (lf 9372026949020989390894) (lf 34638307647519) (lf 34638307647519)) (lf 106390194929471084095537184)) (node (node (lf 7600842271574581174406) (lf 3219847) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819226791) (lf 9150512881256066826256) (lf 12819226791) (lf 12819226791)) (node (lf 15302459524) (lf 864793388674187322) (lf 15302459524) (lf 15302459524)) (lf 16712016073)) (node (node (lf 14429905047) (lf 3195197) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583948817) (lf 9298167929425630068808) (lf 7583948817) (lf 7583948817)) (lf 16577880243)) (node (node (lf 8117288054694580748428) (lf 3416479) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 12691900407449987481672) (lf 1310752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 136905775554777))))) (node (node (node (node (node (lf 90117) (lf 136905775456473) (lf 90117) (lf 90117)) (node (lf 18144022421519) (lf 3178881) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 7896026213243641315372) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 1769560) (lf 14564384969) (lf 14564384969))) (node (node (lf 1269899) (lf 17114783967) (lf 1269899) (lf 1269899)) (node (lf 1035927981531652230) (lf 8855211853688846254096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96114251527134608856891438) (lf 7896026217641687826484) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 123709890961569)) (node (node (lf 2214731791) (lf 3293443) (lf 2214731791) (lf 2214731791)) (node (lf 11745419407) (lf 1080943082922999824) (lf 11745419407) (lf 11745419407)) (node (lf 98530627489893313900199942) (lf 9298077849736501100602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 3211583) (lf 118209782210711) (lf 118209782210711)) (node (lf 65425170161715) (lf 7527091324072197799966) (lf 65425170161715) (lf 65425170161715)) (node (lf 6510190609) (lf 9372062992111659581512) (lf 6510190609) (lf 6510190609)) (lf 66528306159701))) (node (node (node (lf 1089541) (lf 17114816755) (lf 1089541) (lf 1089541)) (node (lf 105014031999119) (lf 100061195821110) (lf 105014031999119) (lf 105014031999119)) (node (lf 95509714830349899919622172) (lf 7600977387255553949740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1826971)) (node (node (lf 81000834017453136398098436) (lf 70926889590881) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1515697) (lf 7896017190651223769104) (lf 1515697) (lf 1515697)) (node (lf 7084410014100092207262) (lf 1080962874132299828) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 843843)) (node (node (lf 3422724115) (lf 3162383) (lf 3422724115) (lf 3422724115)) (node (lf 32439284441139) (lf 7084261378811794538524) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973286983) (lf 9371846814931498893376) (lf 5973286983) (lf 5973286983)) (lf 139104127393965)) (node (node (lf 14563942537) (lf 3244369) (lf 14563942537) (lf 14563942537)) (node (lf 105015642742935) (lf 7896107270340352737310) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610133) (lf 9372081008709192351820) (lf 64327403610133) (lf 64327403610133)) (lf 1135043461982863588))) (node (node (node (lf 4764852231) (lf 139105067180221) (lf 4764852231) (lf 4764852231)) (node (lf 10625756967207516209168) (lf 7379400270195359711248) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 103915996946589) (lf 7527091332868290822190) (lf 103915996946589) (lf 103915996946589)) (lf 16980353181)) (node (node (lf 25840603766799) (lf 141304359002353) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 8264979093723850162192) (lf 1417261) (lf 1417261)) (node (lf 141300197744829) (lf 9371810780636921724982) (lf 141300197744829) (lf 141300197744829)) (lf 16443613413)) (node (node (lf 10182981046450943836164) (lf 3326231) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1089973376486105234) (lf 7084387479601361141788) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15906480331) (lf 8855401031261475225664) (lf 15906480331) (lf 15906480331)) (lf 139654084739278)) (node (node (lf 10671579283) (lf 3260771) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 9298086841542593069086) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 9298276019115222040654) (lf 135804250415255) (lf 135804250415255)) (lf 113039213249465437307715638))) (node (node (node (lf 13490004103) (lf 9445872510601273245884) (lf 13490004103) (lf 13490004103)) (node (lf 417827) (lf 7526983229984559317008) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 8265069182209072152622) (lf 35738356211743) (lf 35738356211743)) (lf 17114587343)) (node (node (lf 113810124972175) (lf 141303956119745) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 918813494458548240) (lf 103915460010125) (lf 103915460010125)) (node (lf 9445602264933595480224) (lf 9150548930943806783542) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892519)) (node (node (lf 10256777044239291965458) (lf 3457325) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 134702322573477) (lf 9150593952646429409308) (lf 134702322573477) (lf 134702322573477)) (node (lf 14966972559) (lf 7896134315027861192776) (lf 14966972559) (lf 14966972559)) (lf 1153054011597586608)) (node (node (lf 88521223397517) (lf 3342709) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393267) (lf 9372080983420424912926) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882133) (lf 9298276029010826690656) (lf 66526426882133) (lf 66526426882133)) (lf 9372063017957162926262)))) (node (node (node (node (lf 90119) (lf 141303956185305) (lf 90119) (lf 90119)) (node (lf 34636696870927) (lf 3342721) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 837764094328520748) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711950553) (lf 2097280) (lf 16711950553) (lf 16711950553))) (node (node (lf 42333143932939) (lf 2105473) (lf 42333143932939) (lf 42333143932939)) (node (lf 401417) (lf 6862972500923845558288) (lf 401417) (lf 401417)) (node (lf 96114251522628260181950494) (lf 837768492375031860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1013431976714764448)) (node (node (lf 97316511015053) (lf 3391749) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 9150548910053085855760) (lf 11879702701) (lf 11879702701)) (node (lf 118211393167559) (lf 1116994970223018042) (lf 118211393167559) (lf 118211393167559)) (lf 110016824881924623630434348)) (node (node (lf 12416376981) (lf 3375425) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091763) (lf 8855256897381701435422) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583899665) (lf 9150512914241415659596) (lf 7583899665) (lf 7583899665)) (lf 66528305913909))) (node (node (node (lf 9592469058911473827845) (lf 2072701) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 8191210140627843104918) (lf 1116992771199623222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 9298077842039919706156) (lf 106115557187757) (lf 106115557187757)) (lf 2056395)) (node (node (lf 112709673787525) (lf 70926889394241) (lf 112709673787525) (lf 112709673787525)) (node (lf 1908921) (lf 6863008529720864587792) (lf 1908921) (lf 1908921)) (node (lf 9371810785588483047582) (lf 9298122882434240004148) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 876579)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 6420241642551826022428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 128107668906183) (lf 9150503900445091135552) (lf 128107668906183) (lf 128107668906183)) (lf 1135039063399170220)) (node (node (lf 972878685320429716) (lf 3359063) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7010591510958326464662) (lf 9298059819944828796958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (lf 1135041812513980596))) (node (node (node (lf 13355786375) (lf 141304224653533) (lf 13355786375) (lf 13355786375)) (node (lf 12953329823) (lf 7895909104260166680592) (lf 12953329823) (lf 12953329823)) (node (lf 7084401006900703232156) (lf 8855256906177794457646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6376054863)) (node (node (lf 81605370651179753903570950) (lf 141304358969569) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685025453) (lf 8265006115321614434320) (lf 12685025453) (lf 12685025453)) (node (lf 141300197744817) (lf 9150503894947532996662) (lf 141300197744817) (lf 141300197744817)) (lf 16443547813)) (node (node (lf 10182981059645553156100) (lf 3440925) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538661834773) (lf 7600923335263932383260) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906480269) (lf 9298167925027583557696) (lf 15906480269) (lf 15906480269)) (lf 1144046262184165550)) (node (node (lf 12550627467) (lf 3244397) (lf 12550627467) (lf 12550627467)) (node (lf 16711688377) (lf 8855401012569777553438) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 1117024657037197396) (lf 122609976533143) (lf 122609976533143)) (lf 140204444672215))) (node (node (node (lf 1187977) (lf 115457138711704186634616894) (lf 1187977) (lf 1187977)) (node (lf 12148121765) (lf 8264852992934283558928) (lf 12148121765) (lf 12148121765)) (node (lf 69823350956063) (lf 9371873826633658515502) (lf 69823350956063) (lf 69823350956063)) (lf 1843297)) (node (node (lf 113810124955783) (lf 9482770506747171569856) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707709976289488437388) (lf 9150503874056812068880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15369609417) (lf 9150593966940080570422) (lf 15369609417) (lf 15369609417)) (lf 16175145191)) (node (node (lf 10671546515) (lf 3227955) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025301) (lf 6715389548831227346974) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583948877) (lf 9298086864632337252424) (lf 7583948877) (lf 7583948877)) (lf 7986896947)) (node (node (lf 88521223348365) (lf 3252619) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 7084333445201925619756) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 9372063014101892137072) (lf 66526963769429) (lf 66526963769429)) (lf 66528440393817)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445854497302812229816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 79170474893328) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221912093) (lf 864785692092792876) (lf 35738221912093) (lf 35738221912093)) (lf 1827037)) (node (node (lf 24740957888517) (lf 70927023841345) (lf 24740957888517) (lf 24740957888517)) (node (lf 1450151) (lf 8855220860888101011472) (lf 1450151) (lf 1450151)) (node (lf 140200686117023) (lf 9298023803242437673012) (lf 140200686117023) (lf 140200686117023)) (lf 1153045214430691488)) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953460909) (lf 9298167898639304491024) (lf 12953460909) (lf 12953460909)) (node (lf 118210990497927) (lf 9150593969139103825978) (lf 118210990497927) (lf 118210990497927)) (lf 132507057823949)) (node (node (lf 14563942551) (lf 3211591) (lf 14563942551) (lf 14563942551)) (node (lf 135802505339063) (lf 8264979101420431556638) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716463577138528272) (lf 8855446073854818779212) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 112434676557187077582258228))) (node (node (node (lf 10000375941) (lf 68727329366109) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 1117010363385823267) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1116987273641623596) (lf 139100906021045) (lf 139100906021045)) (lf 6510321749)) (node (node (lf 112711552966797) (lf 70926084087873) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745468555) (lf 7896026197850478526480) (lf 11745468555) (lf 11745468555)) (node (lf 70922862583869) (lf 9298276004821570879540) (lf 70922862583869) (lf 70922862583869)) (lf 1990885)) (node (node (lf 14161207443) (lf 3277077) (lf 14161207443) (lf 14161207443)) (node (lf 133602945179827) (lf 9371729701549977747484) (lf 133602945179827) (lf 133602945179827)) (node (lf 1044953874296258696) (lf 8265069192104676802624) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175128751)) (node (node (lf 1269787) (lf 3227993) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 9150503881753393463326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 9371909873022863589454) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 69827109511223))) (node (node (node (lf 11208417415) (lf 139104664527037) (lf 11208417415) (lf 11208417415)) (node (lf 10805813393) (lf 9297861653864642740240) (lf 10805813393) (lf 10805813393)) (node (lf 9298010295745849426076) (lf 9298023799943902789678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6375989279)) (node (node (lf 81605370723245044522893318) (lf 141304358772929) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611185293) (lf 9371810759746200797200) (lf 11611185293) (lf 11611185293)) (node (lf 106115557105825) (lf 9150512902146787754038) (lf 106115557105825) (lf 106115557105825)) (lf 7986798663)) (node (node (lf 12147925125) (lf 3178785) (lf 12147925125) (lf 12147925125)) (node (lf 93089501971846011145191444) (lf 9298023790048298139676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5302181903) (lf 9372026958916594040896) (lf 5302181903) (lf 5302181903)) (lf 7584194609)) (node (node (lf 15944730714125) (lf 3285391) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487963) (lf 8855446048566051340318) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191327264458147414166) (lf 9298167937122211463254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310421719))) (node (node (node (lf 1006739467) (lf 141304358985919) (lf 1006739467) (lf 1006739467)) (node (lf 15369412773) (lf 9371657637358869921808) (lf 15369412773) (lf 15369412773)) (node (lf 34638576082975) (lf 9298167915131978907694) (lf 34638576082975) (lf 34638576082975)) (lf 6510288929)) (node (node (lf 7600770206283894702214) (lf 3162371) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702671) (lf 7896134284241535614992) (lf 11879702671) (lf 11879702671)) (node (lf 15302492360) (lf 9372026953419035902006) (lf 15302492360) (lf 15302492360)) (lf 15638241481)) (node (node (lf 14429708439) (lf 3473717) (lf 14429708439) (lf 14429708439)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 5302198289) (lf 9371909869724328706120) (lf 5302198289) (lf 5302198289)) (lf 16443662515)) (node (node (lf 121508719763613) (lf 3375481) (lf 121508719763613) (lf 121508719763613)) (node (lf 12550824091) (lf 8855220876281263800364) (lf 12550824091) (lf 12550824091)) (node (lf 12691900407449987498068) (lf 1163278) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 113643749955258445145505848)))) (node (node (node (node (lf 1138823) (lf 8523849851) (lf 1138823) (lf 1138823)) (node (lf 105014166282383) (lf 783720896249823267) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 9150449846254446313516) (lf 68723570745373) (lf 68723570745373)) (lf 1810587)) (node (node (lf 81000833945388945089052676) (lf 70927023743073) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 6715425569931664982032) (lf 1450149) (lf 1450149)) (node (lf 105015911243935) (lf 8265069185507607035956) (lf 105015911243935) (lf 105015911243935)) (lf 827459)) (node (node (lf 792721505079378056) (lf 3244301) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16174817457) (lf 9372026932528314974224) (lf 16174817457) (lf 16174817457)) (node (lf 1035941177416278150) (lf 7527172407557188288576) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507057627309)) (node (node (lf 12416458901) (lf 3342663) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322675) (lf 8265006123018195828766) (lf 135802505322675) (lf 135802505322675)) (node (lf 5839167571) (lf 9298239989218691383372) (lf 5839167571) (lf 5839167571)) (lf 139104933028083))) (node (node (node (lf 1220741) (lf 141304224768237) (lf 1220741) (lf 1220741)) (node (lf 10625756950164884652048) (lf 6420169578360718196752) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557138605) (lf 9150593961442522431532) (lf 106115557138605) (lf 106115557138605)) (lf 16980386013)) (node (node (lf 7527046286980976582794) (lf 116061638510497148122693696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12483674284) (lf 9297978747454954586128) (lf 12483674284) (lf 12483674284)) (node (lf 96718788228421268288241696) (lf 8264979114614571089974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852630117)) (node (node (lf 1220629) (lf 3211543) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 7084369465202851627036) (lf 133603213631667) (lf 133603213631667)) (node (lf 13893197963) (lf 9371873836529263165504) (lf 13893197963) (lf 13893197963)) (lf 17114652879)) (node (node (lf 10671595675) (lf 3318163) (lf 10671595675) (lf 10671595675)) (node (lf 12416639157) (lf 7896134291938117009438) (lf 12416639157) (lf 12416639157)) (node (lf 135804653084887) (lf 9371954909019137376334) (lf 135804653084887) (lf 135804653084887)) (lf 113039213253971786519593014))) (node (node (node (lf 1122313) (lf 9445872513900345131196) (lf 1122313) (lf 1122313)) (node (lf 15100813457) (lf 6715326490739862650896) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244527) (lf 8855355985369596788782) (lf 35738356244527) (lf 35738356244527)) (lf 15101321375)) (node (node (lf 87420906365063) (lf 141304224686305) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218125) (lf 8855337954478412857360) (lf 15906218125) (lf 15906218125)) (node (lf 141300197630113) (lf 1116992771199762486) (lf 141300197630113) (lf 141300197630113)) (lf 16577798375)) (node (node (lf 47830836371463) (lf 3293473) (lf 47830836371463) (lf 47830836371463)) (node (lf 103915996995749) (lf 8855364982673246896156) (lf 103915996995749) (lf 103915996995749)) (node (lf 13893197967) (lf 7896125307828606435400) (lf 13893197967) (lf 13893197967)) (lf 16175177905)) (node (node (lf 33537050976269) (lf 3195253) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 9150666011339979096094) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 9372062999808240975958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957968363734))) (node (node (node (lf 13624254603) (lf 17249067231) (lf 13624254603) (lf 13624254603)) (node (lf 11745419399) (lf 7084324422609508073488) (lf 11745419399) (lf 11745419399)) (node (lf 69823216672815) (lf 9298276001523035996206) (lf 69823216672815) (lf 69823216672815)) (lf 141302345490649)) (node (node (lf 7600842271574514024582) (lf 3227907) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433767) (lf 9298086833846011674640) (lf 1433767) (lf 1433767)) (node (lf 15302492292) (lf 8265006138411358617658) (lf 15302492292) (lf 15302492292)) (lf 9150666052579048063176)) (node (node (lf 100615985488019) (lf 3244349) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 810734799982854174) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510190665) (lf 9371954905720602493000) (lf 6510190665) (lf 6510190665)) (lf 16846315699)) (node (node (lf 8117414157133615939724) (lf 3539325) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026805) (lf 7527082324569524437036) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709622509769) (lf 1458226) (lf 123709622509769) (lf 123709622509769)) (lf 136905775554745))))) (node (node (node (node (node (lf 155653) (lf 136905775325369) (lf 155653) (lf 155653)) (node (lf 34636831121431) (lf 3211649) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504349) (lf 8264961094718503436332) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711885015) (lf 1933420) (lf 16711885015) (lf 16711885015))) (node (node (lf 1663115) (lf 17114783935) (lf 1663115) (lf 1663115)) (node (lf 401447) (lf 9150359758868735950864) (lf 401447) (lf 401447)) (node (lf 96114251527134608856891422) (lf 8264961099116549947444) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 141302345474209)) (node (node (lf 2214731789) (lf 3318163) (lf 2214731789) (lf 2214731789)) (node (lf 12819226767) (lf 1116971880478834704) (lf 12819226767) (lf 12819226767)) (node (lf 98531217785703672605851654) (lf 8265069188806141919290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110016824881924623630630988)) (node (node (lf 7896026205551422750854) (lf 3244351) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258007) (lf 7600878300367170224158) (lf 65424633258007) (lf 65424633258007)) (node (lf 7583932433) (lf 7896134317226884448332) (lf 7583932433) (lf 7583932433)) (lf 68727329415253))) (node (node (node (lf 872488965) (lf 17114816699) (lf 872488965) (lf 872488965)) (node (lf 122608365592719) (lf 963870381587324982) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714816837451367415836) (lf 8265060173910305767468) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1728715)) (node (node (lf 112709673787531) (lf 70926889590849) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450121) (lf 8264952072126085890064) (lf 1450121) (lf 1450121)) (node (lf 9371810785588751548590) (lf 1116991671688134708) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 843811)) (node (node (lf 3422740499) (lf 3211535) (lf 3422740499) (lf 3422740499)) (node (lf 92484965266054652776169490) (lf 7600770212876601507868) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564270279) (lf 7600977398250670227520) (lf 14564270279) (lf 14564270279)) (lf 1135039063399366860)) (node (node (lf 14564139169) (lf 3260753) (lf 14564139169) (lf 14564139169)) (node (lf 135802505322663) (lf 8265042151815214858270) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230546) (lf 963883575726997582) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9298276040563618513076))) (node (node (node (lf 4764917767) (lf 141304224719085) (lf 4764917767) (lf 4764917767)) (node (lf 10805829789) (lf 7526974222785304559632) (lf 10805829789) (lf 10805829789)) (node (lf 139100905971885) (lf 7600878309163263246382) (lf 139100905971885) (lf 139100905971885)) (lf 1135030266232406172)) (node (node (lf 43432789811215) (lf 141304359002337) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477723149) (lf 7379562399781945344016) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691389089) (lf 7896107283534492270646) (lf 106115691389089) (lf 106115691389089)) (lf 1941733)) (node (node (lf 10182981059645553156114) (lf 3162395) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1089973376620322962) (lf 837755298235498524) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13758980237) (lf 9298122889031309770816) (lf 13758980237) (lf 13758980237)) (lf 139654084739246)) (node (node (lf 10671579275) (lf 3359079) (lf 10671579275) (lf 10671579275)) (node (lf 1515701) (lf 1116979577060229150) (lf 1515701) (lf 1515701)) (node (lf 135804116164807) (lf 9372062995410194464846) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672243))) (node (node (node (lf 9731907717) (lf 2089087) (lf 9731907717) (lf 9731907717)) (node (lf 3557138469) (lf 7600770206279531741200) (lf 3557138469) (lf 3557138469)) (node (lf 69823350956087) (lf 8855364992568851546158) (lf 69823350956087) (lf 69823350956087)) (lf 14966972575)) (node (node (lf 113811198713999) (lf 141303419248833) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304812884133) (lf 7896125277042280857616) (lf 130304812884133) (lf 130304812884133)) (node (lf 9445602264933327044768) (lf 9298122883533751631926) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16577781959)) (node (node (lf 10256777044238822162438) (lf 3359023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702322573461) (lf 9150666010240467468316) (lf 134702322573461) (lf 134702322573461)) (node (lf 999912930287337614) (lf 8265069196502723313736) (lf 999912930287337614) (lf 999912930287337614)) (lf 1990771)) (node (node (lf 103914654638235) (lf 3162487) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 6641611587432091074604) (lf 12685107355) (lf 12685107355)) (node (lf 66526963769431) (lf 9372063005305799114848) (lf 66526963769431) (lf 66526963769431)) (lf 9372058511608756486326)))) (node (node (node (node (lf 155655) (lf 141303956054201) (lf 155655) (lf 155655)) (node (lf 34636696838159) (lf 810727102260609040) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738221977645) (lf 7379562415175108132908) (lf 35738221977645) (lf 35738221977645)) (lf 16711885001)) (node (node (lf 15944059559941) (lf 70927023841401) (lf 15944059559941) (lf 15944059559941)) (node (lf 860217) (lf 7084333429808762830864) (lf 860217) (lf 860217)) (node (lf 106115691405471) (lf 9297996781644673400884) (lf 106115691405471) (lf 106115691405471)) (lf 9445746397716005191840)) (node (node (lf 97317584773263) (lf 3424517) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460911) (lf 9298122862643030704144) (lf 12953460911) (lf 12953460911)) (node (lf 127007486189767) (lf 9150548933142830039098) (lf 127007486189767) (lf 127007486189767)) (lf 110016824868412175078228012)) (node (node (lf 14563860629) (lf 3522881) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957911) (lf 9150404802561591132190) (lf 101717107957911) (lf 101717107957911)) (node (lf 7584096273) (lf 1117004865827668044) (lf 7584096273) (lf 7584096273)) (lf 68727329169461))) (node (node (node (lf 9463472261) (lf 70926889558125) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 105558753960000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187741) (lf 9371864818334892130348) (lf 106115557187741) (lf 106115557187741)) (lf 1663131)) (node (node (lf 95118293082253) (lf 70926621089889) (lf 95118293082253) (lf 95118293082253)) (node (lf 1908873) (lf 7527091316375616405520) (lf 1908873) (lf 1908873)) (node (lf 9371806279240076607646) (lf 8855446060660679245876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 942115)) (node (node (lf 14161191059) (lf 3178773) (lf 14161191059) (lf 14161191059)) (node (lf 92487031319406406267060242) (lf 7084324429206577840156) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119310502125705) (lf 9298077853035035983936) (lf 119310502125705) (lf 119310502125705)) (lf 1135037413527748780)) (node (node (lf 972878684649324680) (lf 3539287) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651925158) (lf 9371846796239801221150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 8855401038958056620110) (lf 65426915254295) (lf 65426915254295)) (lf 1135043461982748852))) (node (node (node (lf 10134610055) (lf 141304224653501) (lf 10134610055) (lf 10134610055)) (node (lf 15100813471) (lf 8264843985735028801552) (lf 15100813471) (lf 15100813471)) (node (lf 9298023808194401697964) (lf 7527136368864564609070) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8523604055)) (node (node (lf 81605370723237347941498886) (lf 141304358969537) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686285) (lf 8855301925681393827856) (lf 11879686285) (lf 11879686285)) (node (lf 141300197744801) (lf 9371864823832450269238) (lf 141300197744801) (lf 141300197744801)) (lf 1876133)) (node (node (lf 10537312403) (lf 3473693) (lf 10537312403) (lf 10537312403)) (node (lf 64325524299827) (lf 8265006121918684200988) (lf 64325524299827) (lf 64325524299827)) (node (lf 130306960629901) (lf 9371954901322555981888) (lf 130306960629901) (lf 130306960629901)) (lf 139653413453998)) (node (node (lf 6862900449933387776138) (lf 3260781) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2039993) (lf 9150548917749667250206) (lf 2039993) (lf 2039993)) (node (lf 135804653068439) (lf 1135043453861691476) (lf 135804653068439) (lf 135804653068439)) (lf 140204444672183))) (node (node (node (lf 13490069641) (lf 14093889002893308837950) (lf 13490069641) (lf 13490069641)) (node (lf 11611185285) (lf 8855148803294062952464) (lf 11611185285) (lf 11611185285)) (node (lf 34638576148527) (lf 8265105211006091182126) (lf 34638576148527) (lf 34638576148527)) (lf 6510338137)) (node (node (lf 113811198697607) (lf 9482770506746634698944) (lf 113811198697607) (lf 113811198697607)) (node (lf 1433647) (lf 9298077826646756917264) (lf 1433647) (lf 1433647)) (node (lf 13758963845) (lf 9298167919530025418806) (lf 13758963845) (lf 13758963845)) (lf 15638257865)) (node (node (lf 12282159251) (lf 3277107) (lf 12282159251) (lf 12282159251)) (node (lf 103915996881045) (lf 7084324430306089467934) (lf 103915996881045) (lf 103915996881045)) (node (lf 5302231057) (lf 1117002666804412488) (lf 5302231057) (lf 5302231057)) (lf 16577896691)) (node (node (lf 103914654638229) (lf 3277175) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001528610995) (lf 7527055302971760164908) (lf 138001528610995) (lf 138001528610995)) (node (lf 66526426865737) (lf 9372081028500401651824) (lf 66526426865737) (lf 66526426865737)) (lf 70926621139033)))) (node (node (node (node (lf 1106053) (lf 9187586568371679461560) (lf 1106053) (lf 1106053)) (node (lf 105014166282395) (lf 963849490866397200) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 7896071249239915102252) (lf 68723839311917) (lf 68723839311917)) (lf 1810643)) (node (node (lf 42333143932933) (lf 70927023808625) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515687) (lf 9150368766067990708240) (lf 1515687) (lf 1515687)) (node (lf 105015911309487) (lf 7600959377255090946100) (lf 105015911309487) (lf 105015911309487)) (lf 843877)) (node (node (lf 720655664502898824) (lf 3383707) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11879686289) (lf 9371954874934276915216) (lf 11879686289) (lf 11879686289)) (node (lf 118211393151111) (lf 9298167921729048674362) (lf 118211393151111) (lf 118211393151111)) (lf 132507057823917)) (node (node (lf 14563860617) (lf 3227975) (lf 14563860617) (lf 14563860617)) (node (lf 135802102669463) (lf 8855274911780210950174) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396716473472877428752) (lf 9150593979034708475980) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 112434528969722038816768052))) (node (node (node (lf 11074117765) (lf 68727329366077) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749213) (lf 1117015860944044099) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 9150548925446248644652) (lf 103916399599773) (lf 103916399599773)) (lf 6510321693)) (node (node (lf 6346382602072256233604) (lf 116061638510497148659695712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550774923) (lf 8264961079325340647440) (lf 12550774923) (lf 12550774923)) (node (lf 70922862583841) (lf 9372062981116543303732) (lf 70922862583841) (lf 70922862583841)) (lf 1990887)) (node (node (lf 12013756563) (lf 3293461) (lf 12013756563) (lf 12013756563)) (node (lf 102816485367955) (lf 6715425576528734748700) (lf 102816485367955) (lf 102816485367955)) (node (lf 5302231115) (lf 8855365002464456196160) (lf 5302231115) (lf 5302231115)) (lf 17114734799)) (node (node (lf 2080612379) (lf 3277145) (lf 2080612379) (lf 2080612379)) (node (lf 9076653868811560468630) (lf 9298077834343338311710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 8855446074954330406990) (lf 119311441748167) (lf 119311441748167)) (lf 66528440148023))) (node (node (node (lf 13355901063) (lf 139104664395965) (lf 13355901063) (lf 13355901063)) (node (lf 15100813469) (lf 6346391609265000529936) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808193998979228) (lf 9371810776238875213870) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101321431)) (node (node (lf 87420906365067) (lf 141304224751857) (lf 87420906365067) (lf 87420906365067)) (node (lf 15906218149) (lf 7600959357463881646096) (lf 15906218149) (lf 15906218149)) (node (lf 141300197728433) (lf 9371873831031705026614) (lf 141300197728433) (lf 141300197728433)) (lf 7986798631)) (node (node (lf 810733704834072708) (lf 3211553) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447603) (lf 9371810766343270563868) (lf 103916265447603) (lf 103916265447603)) (node (lf 12322848423038629232654) (lf 9298276011418640646208) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13577380161132188991536)) (node (node (lf 18143888187405) (lf 3375473) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 9150593953745941037086) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571222) (lf 9371954913417183887446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310421687))) (node (node (node (lf 9597722763) (lf 17249067255) (lf 9597722763) (lf 9597722763)) (node (lf 1026919682631049348) (lf 6420241635954756255760) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 69823216705583) (lf 9371954891426951331886) (lf 69823216705583) (lf 69823216705583)) (lf 70925010280481)) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450159) (lf 8265069165716397735952) (lf 1450159) (lf 1450159)) (node (lf 13691846788) (lf 9298276005921082507318) (lf 13691846788) (lf 13691846788)) (lf 16712081641)) (node (node (lf 12282159239) (lf 3522871) (lf 12282159239) (lf 12282159239)) (node (lf 6936804533563976614036) (lf 7600842271570151194654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7584096335) (lf 8855446071655795523656) (lf 7584096335) (lf 7584096335)) (lf 16846348531)) (node (node (lf 103914386137229) (lf 3187075) (lf 103914386137229) (lf 103914386137229)) (node (lf 16845856947) (lf 9297942734051098345516) (lf 16845856947) (lf 16845856947)) (node (lf 12691900403601495457864) (lf 1212436) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 141303956300021)))) (node (node (node (node (lf 1204359) (lf 17114833147) (lf 1204359) (lf 1204359)) (node (lf 87421577519247) (lf 783720897659125804) (lf 87421577519247) (lf 87421577519247)) (node (lf 95507501207548606221221916) (lf 9298023798844391161900) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1827027)) (node (node (lf 81000834017446539126980612) (lf 70927023743041) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 7084360451406527102992) (lf 1515685) (lf 1515685)) (node (lf 140200551866527) (lf 8855364995867386429492) (lf 140200551866527) (lf 140200551866527)) (lf 827427)) (node (node (lf 792721505079361672) (lf 3260685) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16174686353) (lf 9298275985030361579536) (lf 16174686353) (lf 16174686353)) (node (lf 1035945575462789254) (lf 7600959383852160712768) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104127590605)) (node (node (lf 14563942549) (lf 3539279) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 8855301933377975222302) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 9372026965513663807564) (lf 16309215443) (lf 16309215443)) (lf 136905641320629))) (node (node (node (lf 1351813) (lf 141304224768189) (lf 1351813) (lf 1351813)) (node (lf 10625756967207516225564) (lf 6641530507245635469328) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 9298239971626505338924) (lf 139101174472885) (lf 139101174472885)) (lf 15101304989)) (node (node (lf 7527046286980775231620) (lf 116061638510494949099438144) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11678351498) (lf 9371765723749927010320) (lf 11678351498) (lf 11678351498)) (node (lf 96718788228421268288176160) (lf 8855274924974350483510) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906709733)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 837769598330101906) (lf 819740899725983772) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 113263389532298) (lf 1116998268757901376) (lf 113263389532298) (lf 113263389532298)) (lf 17114652847)) (node (node (lf 10537361555) (lf 3375457) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 8265069173412979130398) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881943) (lf 9150666037728258162766) (lf 122610110881943) (lf 122610110881943)) (lf 113039213253971786519461942))) (node (node (node (lf 1140924421) (lf 9445872513900345000124) (lf 1140924421) (lf 1140924421)) (node (lf 15101075617) (lf 6862900443329807499280) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244511) (lf 9150503890549486485550) (lf 35738356244511) (lf 35738356244511)) (lf 14967038159)) (node (node (lf 96216999387271) (lf 141304224555201) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915728511117) (lf 9150485859658302554128) (lf 103915728511117) (lf 103915728511117)) (node (lf 7121298999747529801888) (lf 1135007169977679926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638257863)) (node (node (lf 47832447049751) (lf 3326241) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995733) (lf 1116978477548601372) (lf 103915996995733) (lf 103915996995733)) (node (lf 14966972615) (lf 8265060189303468556360) (lf 14966972615) (lf 14966972615)) (lf 17248952553)) (node (node (lf 85837127537679366701088780) (lf 3228021) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001528627387) (lf 9298239963929923944478) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753)) (lf 9372063017957968363702))) (node (node (node (lf 10403045515) (lf 17249067199) (lf 10403045515) (lf 10403045515)) (node (lf 12282290311) (lf 7527046280379342618640) (lf 12282290311) (lf 12282290311)) (node (lf 69823216672799) (lf 9372080992216517935150) (lf 69823216672799) (lf 69823216672799)) (lf 123710025179297)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 12819226767) (lf 9371873810140984098832) (lf 12819226767) (lf 12819226767)) (node (lf 1630279) (lf 7600959380553625829434) (lf 1630279) (lf 1630279)) (lf 1941613)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 8264952079822667284510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583932489) (lf 9298239987019668127816) (lf 7583932489) (lf 7583932489)) (lf 16309182643)) (node (node (lf 8117414155484147122316) (lf 3359103) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904298930391) (lf 1540156) (lf 136904298930391) (lf 136904298930391)) (lf 141303956300009))))) (node (node (node (node (node (lf 286725) (lf 141303956283609) (lf 286725) (lf 286725)) (node (lf 34636831121423) (lf 3244417) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 8855256905078282829868) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930377) (lf 1998964) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1155085) (lf 17114587327) (lf 1155085) (lf 1155085)) (node (lf 319497) (lf 9371720687753653223440) (lf 319497) (lf 319497)) (node (lf 96114251527134608856825886) (lf 9150404814656219037748) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 141302345441441)) (node (node (lf 79724190736521) (lf 3350935) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477613) (lf 8265105194513416765456) (lf 4362477613) (lf 4362477613)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 110016824881924623630630956)) (node (node (lf 10805764245) (lf 3277119) (lf 10805764245) (lf 10805764245)) (node (lf 65425170161687) (lf 7896026205547059920926) (lf 65425170161687) (lf 65425170161687)) (node (lf 7584096329) (lf 8265069198701746569292) (lf 7584096329) (lf 7584096329)) (lf 68727597867093))) (node (node (node (lf 1409359877) (lf 16846315707) (lf 1409359877) (lf 1409359877)) (node (lf 7010483411371519295630) (lf 1008906378532012067) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 8855355984270085161004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056403)) (node (node (lf 112710479093899) (lf 70926889525345) (lf 112710479093899) (lf 112710479093899)) (node (lf 1908913) (lf 9150395787665754980368) (lf 1908913) (lf 1908913)) (node (lf 9371810785588751548574) (lf 1144013269855010868) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 942187)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 8264852999531353325596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15638012103) (lf 8265060184905422045248) (lf 15638012103) (lf 15638012103)) (lf 1135039063399366828)) (node (node (lf 828750302433935496) (lf 3342673) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322647) (lf 8855337962174994251806) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (lf 1135043461982863540))) (node (node (node (lf 9597689991) (lf 141304224719069) (lf 9597689991) (lf 9597689991)) (node (lf 88521357631633) (lf 7600761199080276983824) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905971869) (lf 7896026214343152943150) (lf 139100905971869) (lf 139100905971869)) (lf 1826911)) (node (node (lf 43433863667727) (lf 141304359002305) (lf 43433863667727) (lf 43433863667727)) (node (lf 11068316686594672459788) (lf 7527136352371890192400) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 141300197744825) (lf 8265042165009354391606) (lf 141300197744825) (lf 141300197744825)) (lf 15906676901)) (node (node (lf 10182981059645083369476) (lf 3195163) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 15906611405) (lf 8855446067257749012544) (lf 15906611405) (lf 15906611405)) (lf 131956832059566)) (node (node (lf 12550660251) (lf 3178861) (lf 12550660251) (lf 12550660251)) (node (lf 16711622837) (lf 1134993975838146590) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 9372081009808703979598) (lf 118211661586583) (lf 118211661586583)) (lf 136905775538391))) (node (node (node (lf 1122437) (lf 70927023792191) (lf 1122437) (lf 1122437)) (node (lf 3020201989) (lf 711647911599128592) (lf 3020201989) (lf 3020201989)) (node (lf 35738356146207) (lf 9150512897748741242926) (lf 35738356146207) (lf 35738356146207)) (lf 17114587295)) (node (node (lf 113810124955787) (lf 9482770506747171700960) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 8265060158517142978576) (lf 130303739076749) (lf 130303739076749)) (node (lf 9445602263833815416992) (lf 9371909859828724056118) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15503777959)) (node (node (lf 10256777044239291965446) (lf 3162419) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916265447573) (lf 9372062967922403770396) (lf 103916265447573) (lf 103916265447573)) (node (lf 5302231113) (lf 8855365006862502707272) (lf 5302231113) (lf 5302231113)) (lf 7986913395)) (node (node (lf 86322065875085) (lf 3211639) (lf 86322065875085) (lf 86322065875085)) (node (lf 16845873339) (lf 6715398563727063498796) (lf 16845873339) (lf 16845873339)) (node (lf 66526426882121) (lf 9372081019704308629600) (lf 66526426882121) (lf 66526426882121)) (lf 2039929)))) (node (node (node (node (lf 155659) (lf 9445854497302812360920) (lf 155659) (lf 155659)) (node (lf 86441664234464075638292494) (lf 918813493921341456) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35738221977629) (lf 7527136367765052981292) (lf 35738221977629) (lf 35738221977629)) (lf 1117015867454570696)) (node (node (lf 24740152582149) (lf 70927023841393) (lf 24740152582149) (lf 24740152582149)) (node (lf 89464347826477860477239304) (lf 7527055287578597376016) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691372719) (lf 864790090139303988) (lf 106115691372719) (lf 106115691372719)) (lf 1153045214564941984)) (node (node (lf 88520417976457) (lf 3449251) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702673) (lf 8855446040869469945872) (lf 11879702673) (lf 11879702673)) (node (lf 113812943986823) (lf 9371909862027747311674) (lf 113812943986823) (lf 113812943986823)) (lf 110016824881924623227781164)) (node (node (lf 10805764233) (lf 3547567) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669491) (lf 9297978755151535980574) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396716473472877428808) (lf 9150548943038434689100) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 112434676557187077582389332))) (node (node (node (lf 10000343173) (lf 70926889558077) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 963883575726948387) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472891) (lf 7896134299634698403884) (lf 139101174472891) (lf 139101174472891)) (lf 2056347)) (node (node (lf 112710479126669) (lf 70926621089857) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118009300832780424) (lf 7600878292670588829712) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282)) (node (node (lf 10403111059) (lf 3195157) (lf 10403111059) (lf 10403111059)) (node (lf 102816619602099) (lf 7084333436405832597532) (lf 102816619602099) (lf 102816619602099)) (node (lf 15638143177) (lf 9371864829330008408128) (lf 15638143177) (lf 15638143177)) (lf 17114734823)) (node (node (lf 972878685320429704) (lf 3178841) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651925142) (lf 918821191039942686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 9150548944137946316878) (lf 65426780905495) (lf 65426780905495)) (lf 2023543))) (node (node (node (lf 11208351879) (lf 141304224522429) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910161) (lf 8855139796094808195088) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697948) (lf 8265006131814288850990) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6376054815)) (node (node (lf 81605370723245044590043146) (lf 141304358904033) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 15906250925) (lf 9150449830861283524624) (lf 15906250925) (lf 15906250925)) (node (lf 106115557171361) (lf 7896134305132256542774) (lf 106115557171361) (lf 106115557171361)) (lf 1892455)) (node (node (lf 12147925139) (lf 3359007) (lf 12147925139) (lf 12147925139)) (node (lf 64324987412501) (lf 8855301932278463594524) (lf 64324987412501) (lf 64324987412501)) (node (lf 1062970472097464460) (lf 9150666030031676768320) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1974385)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9298122870339612098590) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 8855446079352376918102) (lf 135804116066455) (lf 135804116066455)) (lf 136905775440055))) (node (node (node (lf 1646729) (lf 141304358985975) (lf 1646729) (lf 1646729)) (node (lf 15369347237) (lf 9150296708473952649232) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148511) (lf 8855446057362144362542) (lf 34638576148511) (lf 34638576148511)) (lf 6510321753)) (node (node (lf 113811198828687) (lf 9482770504547611443392) (lf 113811198828687) (lf 113811198828687)) (node (lf 1360121175547961382) (lf 9371864802941729341456) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 15369576581) (lf 9371954895824997842998) (lf 15369576581) (lf 15369576581)) (lf 16175145189)) (node (node (lf 14429642899) (lf 3309875) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510207049) (lf 8265105225299742343240) (lf 6510207049) (lf 6510207049)) (lf 16846332147)) (node (node (lf 121506840682645) (lf 3309943) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325083) (lf 7600842279266732589100) (lf 12819325083) (lf 12819325083)) (node (lf 103972048137830297584173128) (lf 9372081032898448162936) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 70926621122649)))) (node (node (node (node (lf 1138821) (lf 9445854497302006923448) (lf 1138821) (lf 1138821)) (node (lf 88521357582479) (lf 927827290380066844) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 8265006130714777223212) (lf 68723839311901) (lf 68723839311901)) (lf 1810635)) (node (node (lf 42334217805837) (lf 70927023808609) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368201) (lf 9297942718657935556624) (lf 1368201) (lf 1368201)) (node (lf 105015911309471) (lf 9298059832039456702516) (lf 105015911309471) (lf 105015911309471)) (lf 876645)) (node (node (lf 792713258540826760) (lf 3178765) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16174686381) (lf 9150666003643397701648) (lf 16174686381) (lf 16174686381)) (node (lf 1035945575865450695) (lf 9371954898024021098554) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 139104396091597)) (node (node (lf 14564139159) (lf 3260743) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841255) (lf 7600923336363444011038) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396716473472877395984) (lf 9371954907919625748556) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 112434676543674628493180980))) (node (node (node (lf 1155205) (lf 114852675792889672658288700) (lf 1155205) (lf 1155205)) (node (lf 53328528793629) (lf 5829873768000938803216) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 9298122878036193493036) (lf 139100906021037) (lf 139100906021037)) (lf 8389369885)) (node (node (lf 7526974222789667537028) (lf 116061638510497148659695680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550791307) (lf 8855256889685120040976) (lf 12550791307) (lf 12550791307)) (node (lf 35738222010401) (lf 9372080995515052818484) (lf 35738222010401) (lf 35738222010401)) (lf 16242229476)) (node (node (lf 14161436819) (lf 3326229) (lf 14161436819) (lf 14161436819)) (node (lf 133603213615283) (lf 810733700471226396) (lf 133603213615283) (lf 133603213615283)) (node (lf 13893214411) (lf 9150512907644345892928) (lf 13893214411) (lf 13893214411)) (lf 17114734767)) (node (node (lf 3959660571) (lf 3293529) (lf 3959660571) (lf 3959660571)) (node (lf 8120639543) (lf 9371864810638310735902) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 9150593980134220103758) (lf 119311441748119) (lf 119311441748119)) (lf 69826975031351))) (node (node (node (lf 13356032135) (lf 139104127525053) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 6420178585559972954128) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 8265042160611307880494) (lf 1564735) (lf 1564735)) (lf 15101321423)) (node (node (lf 96216999387275) (lf 141304224751841) (lf 96216999387275) (lf 96216999387275)) (node (lf 12684992653) (lf 7896107262643771342864) (lf 12684992653) (lf 12684992653)) (node (lf 141300197728417) (lf 963870381587464246) (lf 141300197728417) (lf 141300197728417)) (lf 13208400238713586106406)) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9371864809538799108124) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893198023) (lf 9372081002112122585152) (lf 13893198023) (lf 13893198023)) (lf 16175177961)) (node (node (lf 33537319477269) (lf 3482023) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559987) (lf 9298167906335885885470) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076770979996205891734) (lf 9298239994716249522262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805995245751))) (node (node (node (lf 10403029131) (lf 141304358953183) (lf 10403029131) (lf 10403029131)) (node (lf 3691372583) (lf 6715389541134645952528) (lf 3691372583) (lf 3691372583)) (node (lf 69823216705567) (lf 9298239972726016966702) (lf 69823216705567) (lf 69823216705567)) (lf 8657838113)) (node (node (lf 7600842271574581174410) (lf 3195139) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702671) (lf 8855364976076177129488) (lf 11879702671) (lf 11879702671)) (node (lf 125358017413252) (lf 9372062982216054931510) (lf 125358017413252) (lf 125358017413252)) (lf 16175145161)) (node (node (lf 14429642887) (lf 3178813) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 9297942726354516951070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510206993) (lf 9150593976835685220424) (lf 6510206993) (lf 6510206993)) (lf 16577880275)) (node (node (lf 6936696433977169445004) (lf 3219847) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 9371729710346070769708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449987498056) (lf 1228822) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 136905775554793)))) (node (node (node (node (lf 1204363) (lf 16980599027) (lf 1204363) (lf 1204363)) (node (lf 105014032031895) (lf 864785690750451747) (lf 105014032031895) (lf 105014032031895)) (node (lf 95509714830349899919687724) (lf 9371810775139363586092) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1827019)) (node (node (lf 81000834017453136398098442) (lf 70927023611969) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351817) (lf 7527082309176361648144) (lf 1351817) (lf 1351817)) (node (lf 105015642808479) (lf 9298086853637220974644) (lf 105015642808479) (lf 105015642808479)) (lf 876647)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 9372062961325334003728) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1035945575865442438) (lf 8265042170506912530496) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104127590573)) (node (node (lf 14563844233) (lf 3178833) (lf 14563844233) (lf 14563844233)) (node (lf 135801968418983) (lf 9150449838557864919070) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 9298276018015710412876) (lf 14430134419) (lf 14430134419)) (lf 139104664576181))) (node (node (node (lf 1105927) (lf 139105067245805) (lf 1105927) (lf 1105927)) (node (lf 87046201075363972919820304) (lf 6715317483540607893520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557073053) (lf 6715425586424339398702) (lf 106115557073053) (lf 106115557073053)) (lf 16980353229)) (node (node (lf 7527046286980976582788) (lf 116061638501487749844697152) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12483657866) (lf 7527109330774125920272) (lf 12483657866) (lf 12483657866)) (node (lf 96718788228421268019740704) (lf 7896071254737473241142) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16443580645)) (node (node (lf 46732801122309) (lf 3277079) (lf 46732801122309) (lf 46732801122309)) (node (lf 1089973376620331187) (lf 7896026204447548293148) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1679437) (lf 1144019866924777536) (lf 1679437) (lf 1679437)) (lf 15503843503)) (node (node (lf 10537361547) (lf 3408225) (lf 10537361547) (lf 10537361547)) (node (lf 1515703) (lf 8855364983772758523934) (lf 1515703) (lf 1515703)) (node (lf 135804250415303) (lf 9298239990318203011150) (lf 135804250415303) (lf 135804250415303)) (lf 113038991888536552793096246))) (node (node (node (lf 4899020805) (lf 9445872513899808129212) (lf 4899020805) (lf 4899020805)) (node (lf 123708011454609) (lf 7084261372214724771856) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956091) (lf 9371864819434403758126) (lf 69823350956091) (lf 69823350956091)) (lf 17114587351)) (node (node (lf 113809185431687) (lf 141303956250849) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304812916909) (lf 9371846788543219826704) (lf 130304812916909) (lf 130304812916909)) (node (lf 9445602264933595545776) (lf 8265105215404137693238) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023655)) (node (node (lf 10256632915856606773254) (lf 3408169) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134702859460787) (lf 9298122869240100470812) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609439662223) (lf 8855355999663247949896) (lf 122609439662223) (lf 122609439662223)) (lf 17248952497)) (node (node (lf 85837127663781805736280076) (lf 3277173) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107379) (lf 9372026940224896368670) (lf 12685107379) (lf 12685107379)) (node (lf 53332287348821) (lf 9298240000213807661152) (lf 53332287348821) (lf 53332287348821)) (lf 9372063017957968232630))) (node (node (node (lf 1171595) (lf 17114816759) (lf 1171595) (lf 1171595)) (node (lf 15503646887) (lf 7600833256674315042832) (lf 15503646887) (lf 15503646887)) (node (lf 69823216607263) (lf 7600878312461798129716) (lf 69823216607263) (lf 69823216607263)) (lf 141302345490593)) (node (node (lf 18143082831885) (lf 3260675) (lf 18143082831885) (lf 18143082831885)) (node (lf 1564847) (lf 963849490866536464) (lf 1564847) (lf 1564847)) (node (lf 47834058006599) (lf 8265042167208377647162) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930667)) (node (node (lf 100615985488007) (lf 3309885) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 9297969747952281223198) (lf 1499191) (lf 1499191)) (node (lf 5167980561) (lf 9372026963314640552008) (lf 5167980561) (lf 5167980561)) (lf 9224480056519836713138)) (node (node (lf 8117414157133615890572) (lf 3383707) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026781) (lf 7084369473998944649260) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272279) (lf 1556542) (lf 15101272279) (lf 15101272279)) (lf 141303956299993))))))
set_option maxRecDepth 524288 in
private def p529931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8415e83cf07be0b0c0dc8dfd128a251c47a88f912ee24ec0af84611d920d1c20e4f0985da06cc10480251be20014001887711f2251c0dc8f07879e3be603c82c090ef017400280030002249449d80cb02c2154476b8e090b5e3bbc1eac6e11c010f4e0d98209004a37c4002800303a223e44a381b9079e0f541e98dff1bfa0b5c03c82ff0571074602e800500060004492893b019603240af855105da0e141c081b79c123b5c6ff41b3841206cc0ab80c1004e37d40128df100ba016c0118005000600040db81d11bf201e477c80c9124e24a447e8901127a261c0af816106fe169c7838dfb025606740108e03033616b42d58e091c021de43728057068a0d043f287e107be0fa41b088651bfa37fc24384b30826105c705887711821ff41188b77055e0c2c5b84f0784120014000805d00063be4064892711fa24f40b085a702be0dfc49188f5133e017c1c283811c1237fc17f86df1dae22142a887450fca1d3c7808f058a7e164a781c6cf0dca14147004f0180461acc27d4ef9841206dc0e88df91dfa37ec77c8e0905da00946f8807900ba001c002800300021b7c16082bd05ae37f478088850e9a15440658925124e23e447e8969127a057c0b0837f1d7b169c3f287650eda3af41954f019bf608240d9805d000a000c0008dff07ee0e04412815f0e9a24f42a888fd124e032a77ecef91c12009c6fa819d1c06066c17680251be2008c03c80271bea04ac010814b1c0a1de402e805f00b60024002800300021b7c16082bd1cda0f7c1f482c305a60b3435c86c10d9237f46ff82af1c0e09f402b8835068238041a385ab02c224e449e893f11ea23f44808977138e249c4c28997083e032c28384610aa21a7c77f4ef9800e00140008efd1df237ea77ec2ed0182009c6fa805d000a000c000819d1c0616b40b0893d11fa249c0658551000a00042d68161128224144f7893f1202265c49e88fd130a24e447a89c7004a37c40118079004e37d40958021029638140ab805f00b60b0415e83df07d20b0c6fe8dff070e1a6477e8eff05030a0437080589dff1d1c3a6874f10ca1c1c20b84849dfb0024000869f0d4e141c3e18e0110ca1b843a64efb800e00143b5832c9df30e143b5815f1def0cb477ac93b1de727dc4b44ef19dd6057a739c6c51ce53bbe2d385ad0b5e380c70085250a2d3bb6095835d07ae0cf2775c905128107460e780c1004a37c402d8023046607446fe82d700f202d408d830f05793ba66fd8ee782560d740aa4ee59c123b5e36f8ed69dc71b7c11486650e993b8629384f89dbf1de41a24edd84d60dda76dc4cd1c153b661a381549daf22143a64ed580e63b4e16d8df09da3040404e4e1d82423872767c3d1064d3b3609085ab02c93af61a68e068d333af435c86990d2a1efc3f387eb1c0e3b2e1b287a89d7b1a6434a87730ef23af275cc69d0d320f4475c4ec9803a0dfc1c38ec786821de47044ec5870e05a2761c34d06553b0618a81169d7f27dc4924ebd9c0e382475dc7eb0f7d3ae60928e769d6f148c75ac5530a093ace00d82bc9d63380402a8df69d5f0e040b24e9f9d3e37da756c6710fda17ba755c01b002a152c05e4ea98a4a13e20a5c01b05b60af20a2c14b000a0512753c3cf05813a962668df89d471ffc7044ea18eb21c9a74fc04d1be53a761a781469d37264474cc9f5122d3a5e0ed81d91bea06746fc4e939d26264274ac31d022d3a4e4fa899e9a6f3a4c69b8db7115e34ca69bc8ad116634da749cdbd1b6a22c469a4e91867a37ea747c7c31d1b27b4745c9d3132d3a262558dfe9d0f1d643a44e858f46381a741c0531bed1a1e3438df89d030c3c7404e7f9cfe162c2c68d649d03018406e81169cff2bd42c38ad49cfb14fc27d4e7b91da181c4744e79833a37d273bc381065939d64fb89929ce7152c27d4e719bf60f7c6fe4e6f82020332736c6df1cad39ae2a58df086c70d641b182ae9cd3148427c4e678052004a046c4b3105e107a044c089011a004a732c5210aa2169c27f8e0100a21462731c9071241398603f82fd07d20b0272fc04509d224e44c881610a0608042a880fa9cbb0f6415c4e5b8256008272cc2c50141395e3bc86b69cab1db436186b69ca7002c00781689ca3076409280291c9f0d2c0a0416787d20d120b1c163001a059a726c037007637c40ea8df48f7b1ef435087c09c9713d427c863f0d8a2182724c82b0b461e3c3c986bb06a2391e702884d1bf93916364803b09f1390e369855300861412720c5a31c7f13ec71ec03b1be938ee02885610dc2146a71cc6cf0da638042b080510a3538de364803b09f238bc3e185af0b5a38d670085251c0538ce34a869f0e1938c634c86a70e1938be1bf83851bf61dcc716c36502560d02715c1430f160502714c4e90a01389e1cc8131030938963b3811f0262049c6fd8df504c60d3c1c183289c471e3c3c885a3068e37d401d81549c431b3c3698e010ac20144292851a9c3f1d9c3f585ad0f79386e3bc8345073e386a70ec5ab02c1386e3bc834506860e3c1ad82ae9c330b0c1628e179be200dc05e4e15868e0d341a88dfb1bea04ac1a0838f055e00bc02380209c270af4708c07f1be5383e1a683511bf637d4095803300411abe13187690d5d38361f28083057d1416274850481470b140ed809f813e000c05140d1840e033e067800b01a1) (q (ReplayFast.packedGroup 6 0xc7408d4e738dbe3b5c3a287e50aa21d3c3598f0509f50a2e33985f883bb009c6fa80251be2008c00280011e0e080c6fc81eb03ba21944428e09051637ec75c819d1c0e380c70f85ad12cb27c40b28949920e250a145c1dd110a38244328f07040637e402f800500023b643b585511e2e3bbc0b2893f12822404482899713de3bfa0eecf07040637e410080ad00ba017c0018001051637ec79083cf03ba382436f8ed71e4a1d142a88dfd0e9e0334491892511ea23e44cf89691e0a0cdc78084c59e1e381a0eec05f1e4e3bec2a889690e9a23e44c98ebc83671f9470440ad836602b41068203018e077219bc007000a0cda0eec0271bea00946f88df903d637fc10082ed02ae017c02d802303ba0dfc0ae82ef1bf63ae4776819d1c0e37f4701828710fa221444088871c1638243f6882f0d320824262885d0db21cec4078dc28d33381c6fe8e0b105e382470187ed0d821b14407885b1b8636046ec850b0bb113160f58eb91c0e37f4705882f1c12067470187ed04121adc42e877d0baa37640cd8812850f07ac095819d1c063ae47038eed095a12ac14383ed098a13242668e0910261fac34c86b50dc61b641a08361055d1a667038dfd1c1620bc3a687450d3239cc42d46999b02376437b850b0a650bbe1bf83851c121b7c4428745095a12ac1e784c10992133417786c10d8a1d8a177cdfd0e9e1b7c0128df100ba017c0118007000a1adc3b2876d1c0e0d34195896711ea267c78284f71ce61bdc3b141dd804e37d46fc8dff05da07746fd819d1c060a2c432887d110a382c70485ad1e310a2e01180271bea00946f881eb025606747018eb91c0e017c0028001050e38243b387eb0b5a059449c893f128223d44808905135e27644cb89ef0bee3af43de86990e8a388c0aa889106ba382c6fe8759106a3812143c77907361b7c79586b70fba12ac36084cd103107766fc8dff05da001c00280011db23c841e78f271c121b7c79287451bfa1d3c79581dd0d661ae436286c91c0a381c41a8769069a0cb44b3896911ea23e44ec893b0f2205943f385a70fb5077601180251be2009c6fa82091bfa0f3c1908df903d60bb402e805f05160a1c00380050d6e1d943b6877500f20af41968e0705de0b6c1698967069a2594702886106ee23d448a86bb106a267c4ec89490f2e2ce42cb863303b93cae1c984c509553ca6088831701693c9e02e805f004600140008efb12ce25a447a88f9133e24ec4c981651d7a16b42d787451c0638043a785251e0a13d2792c3d91e413b8e2d38ee30b563b0c3188f238aae3802790c0251e3f3be46f84f1d8a4a147278dc6c10d9a0aba76cc0271bea219443e88851c16382478c85ad1db13c660138df500be0024002800102ca24fc4a08901120a265c4f785030f7a38043f487ed1c0e380c2928e449e2f1b3c3708ebd1c02265c2d7890113da1f0a78ac55d0c613c4e4fa89d89cbb01e416b8e5c9e1b25bc77581649dc7157470085ab1db306747014ec3825a168219bc7691d850a0605984fa83a320c46fe40ad85020bb40ab80c1004e37d40128df100ba07440fa81eb03ce37f46fc83371bfe089c2588079057a0b340568a5f0792137219bc157004a37c4783837f066e251e7048385128d0cde6fc80c100ba000c00088851dae3b8c2a884ab019612bc4948239120225620e8cf0d05020bb40138df5004a37c402e8023000a000c00081b91bfe01e477c82bd05860b6c16b8dfd03a237ec0958eb900423b644bb897911ea23e4491893912aa032c0af81610aa20dfc1c384611d92169c704823906ae0cdc36f8e6d1bf21d343f086c1033a21d440c4ed99bfa381470388351db210920e8c007000a07441c088f912d20c941968efb069a1d94788ce091c0e1b7c787c6c90d6d06e60128df103723c1a786c2ed1e113c1e02e8005000600040af893d127e250447e8901120a249c4cb89ef0196154477f428185da00946f88f0705013c2e415882d089e130c70546af8d761aba77fc0271bea017c76b8e091d7a3bbc3a6886510fa1ef470587e90fda381c7018e450a4a390c7004efd9bf63b96095835d07ae0d0a75ec00900021b3c3708e010b5e141a75cc12b06ca0552140c023004a37c40138df5000a000475e815f127223d44e3805d000624f447e8927019615444c2893b11f225a417681570182016c03c82bd05860b6c16b8e051bfa3b946ff8eb91bf604ac77e80211bf212c4242886505021d3275cc007000a3bec1968eb91c121a9c36f8efe9dcb25146fd8efb1dc93af617680251be23c1c75e4f09804a39f67838df08e1739f43854ebd86fe0bb40ab80c1004e37d40128df100ba016c75e8dff07020e1c2308dfb1c1204ac03c8efd1df21de415e83df07e60d04166822706ae137408d8a5e9d7b0bb40128df1037306e44a3cdfb128b0fa477c416782561de40b348778aa2032a0dcc37f070a06e470443d38b8a172431842098a9213ea0dcc8850dbe21dc47c8969004a37c402e8007000a000c0008ef90e9a0f642a88dfd0196249c47e893d1d7a05820d9c0271bea017401180050006000410481b307a637ec09589450192249449388f911fa251c49e81b902be05841e7837f068a1acc3bc8e091d5316bc2d68e011d52380a4a2c0271bea0f4c6fd812b036608240128df100460014001800105da3c246ff80791df2) (ReplayFast.packedGroup 6 0x265c480893f02ca0e1c6ff8305128903a66fc80531be6397c0268df7009e38040128df100ea009c6fa805d00b6008c36f87ff1bfe081474980e90e9a154406f80eb0ac6156c05b80b914ae29cc0f3847b08d206e452d8a5f09f63d441e083131e3503a60bb8e07009e01d406e80e905ee02dc0fa81511bfa296427d86b30d821b3470a4e9380a637cc72f804d1bee37e43ff8dff040a1b7c0278e01004e37d402e805f0a7e3d542a880ed01be03ac7498a6114ae29cc701847b0c1a068452d8f510ef20eaa7aac0531be60c047aa47ff8dbe014c6f98e5f009a37dc0278e01004a37c403a80271bea016c01183050ffe1d342a880df0ac6156c05b80b903ce06e47a886b70e8a1bd436286cd062e0abc40087628fff014c6f983050dbe37e40268df7004a37c403a80271bea017402f80230a7e15142a48f550aa2037c07585631d26380c7ab8f510ffe382c34786770c1a2b627abc01d0ef21db40dc81e71e6a0f6c05a815503423b72749c05d00be002400085ab0ce6140c74985909eab1b7c3a64e5f804a37c40298df300ea009c6fa80231cbe3d4e09380209e970dfc1964e5f8046009c6fa80251be2014c6f980751cb637ec7008df71e92382472f8f4b10fe220c6fc810903d602dc2a2854900423d160968f3f825218c272fce011bee008c0138df5004a37c40298df300ea396c6fd8f491c121b7c02d8f45021207ac05b853f0a9615147028f3f02523d342a8856303721adc35c86c10d921b347038e5f03360bdc18182ae9e9b00946f880531be601d418080f49e9721940298df3004a37c400280011e92382444288751bfe382c10283811e8612d40af8485127a27ac4c24f459bf237dc70080531be6009c6fa80251be2016c0118f4b1e7e04ac0948dfb1e92382436f8f450aa2158c2ad81b90d6e1b047a684f50c1a3d4602f8009000a00043ed87dd0b4e0dfc2818f4f9e8e05927a6c53309e93d2e6fb80531be6009c6fa80251be2008c29f854b0a8a381479f812b025237ec7a48e090dbe3d142a8856303721adc35c86c91c0e0c0472fc6df004a37c40298df300ea017402f800500021d143a78593133e268447a88f91322397c4e485050b4e16ac34f87db1c061c143ff882d1c153d2602f8009000a000436985af070a05942838f479d1624fa7a2c0271bea04ac6fd80531be600946f8805f0012001c00280010dbe3d046ff82050702057c49d893f11f224044b489971e860cb435087650ed2141c70385a70b561f6c3fcc7f91c053d0e1e783011df13d061828ed69e7f00946f8802301593cf64cf8f3b93ea248a056c0790041014e0138df5015a37dc0c380529e730bb40644f378bea2644739c9f5135d015643e8dfe80a739cc6fc80531c12009c6fa80ad1bee049c0128df100ba017c0118007000a000c0008079004201547008e431326265447c88fd12d2249c06680cb05da081c77c82bd1bfe0f3c1f483d91bf637f43b5832b066e0d1c7038155016605da799ce411e031b1470245c18a4a170428e44ab8b5219cc3f585f680a7009c6fa80ad1bee061c029414b9bfa0d746fd405380a637fc6fc8207004e37d40568df700ba000c0008e730196248c47a8953029621d4255414b80be000473980ad1bee014c6ff8df9040e008c0138df5024e00946f8807900420154700805d0006032c49388fd132a1414350869f0d2a3ccc49288f912d2248c47a89d9138e267c36f80c100b6052c17a81750fca1f8c780876d0fce37ec7038f25057e0f3c19b8dfd03ea046c05a414b80f2052c3a282bd1c0a1d3c16182d71e0a1c1c6fe8177106a381a739c0ad1bee008c0138df5024e00946f88079004201542a98e008957382c25a82410cea06360c68e0280a7009c6fa80ad1bee061c02941778d9213ea029c0ad1bee008c0138df5024e00946f8807900420e9c02d82ff110a39cc10084ab02ee014a2e7c5cf1c013cd603b81e703993cce00480010b4e173c2818e0083731acc3ba877703713cc62a2807b0a793cbe37b85329ce702b46fb805d00be002400180011ce6169c2e78e010aa63cba739c885015a37dc1d3805d00be008c00180011dae1544065892311ea267c7394f2f8196140c783c927128f27ac4ca41b9841218c2029c6df0fca1f8c359874506363c1c0298282815b009c6fa805d0006000405681b91bfe0834064894712520dfc1c08387120237ec704898702561de476f8341079e0d746fe8f2f10ca121c25988751c153cbe0dc8dff041a0014000805d000602b4064892711fa24f40b085a7128e0e1c70483811bf61de41bf86df0fc93cb62538f2b84020582793cf1b09f53c9616d82d71c0a37f435d8f21906a0d343c84f198ef237ea78bc6bb1e131c2438282c310561152783c6f50796238427382af05c60db413a41b985fe06e276fc12b1dbd3c063bc8f030fc93bfe1e783371cba37f276cc39b0fc93af63b287690989251e056805d000a000c00080c905df057c143c92703bb27ac49e41b9804a37c40ee81b9110a251a0dcc1dd06fe009c6fa80251be2017c02d80231d7a0bbc6fd8ed9079e06e4100815d050d3b66252824b09590bbe0ee83851c123b5c2a882ef04023c240dc4ebd83ba0dfc05680c100ba017c02d8023000a000c0008df904060324491892711ea23f44cf893d132a05842d38e731c121edc75e8a990e8a))) (q (ReplayFast.packedGroup 6 0xf841f186309f3b0e6c76f83eb07da18c202dc5211c7637cc3728005000600046fc82030206059402d893d0aa223f449380c91f370bb43a64f999c06381c07c89d91dc637ec3bc85211c7637cc37280050002055c2d3851d0fca012c1cd838f1bfe08340af8f85035d3b8e2a58e050a92151400280011f0623e449d81650ed2148471d8df30d761b9401180050002169c2f385e10a2e1e540af878f0aba0d1c1a68203041a37f46fc8dff03ea3c2c1ee83db03723b8a7cbc0751f2b014472d47fd8d76002400380050e0a1c244158835058637f426b845508a20d1c1ae83cf1bf60c94357896d13a6270a07cce07000a00043fe80f91f2723d47c7c93902c903e607c8f68821301d408480510ac203ca07cc53f0a96381407c8df912763e1447c8f831bf61de409581eb0dca008c7c587e70fba0e3c1cf8f8e9f23083402d4f8f80461adc05686c10d9a145402587431f1b1d7c1574f8b825627644e386bb02aa0d1c1ae8dfd106a1e4435387050e9e3e2605685150e851ff670386e5000a00042d38f391be61ff447a89390f0637ec3bc8f218fca0e6c6ff8edd841a057a3c1c9670f051ff637285a70a7e152c7028e0701f237e401187fd1c0e14fc2a58e0501f237e42d38f8513b207ac2a485451bf61da47c38dfb133e1b942d38f391be6381c07c8df903d6008c002800102be08041068dff099a3e24130819b0cfe3c843f387db0eea06e47a280771e6a055405a83db1db93c863b489d90d763e2c7908dfc9f170bfc72e4f898dca03f42cc85910e9e15443a14f878d760014000866b0bca177c3c7815f0f2a20ac41a8201068e37f426b8261016211527c2c6e50a963814011853f127623e47c18dfb0ffb1de43f287db073e1f9c3fe812b13b2271c0f586bb02aa06640cd834706c20d746fe82af106a04443c88e31058601e405a4f8392d21e0e00380050ed20ca4196834d079e01e478e82be81f3008c0038005000219cc7bf85a702ca24e449d88f511f2267c4d789690be217dc3c58783065237ec03c8e5b01f23e060288df29eff1b9400280011e7237cc10180f902be267c7bec9f512713ce602885610a3d03e600280030002080c081815f0b22166449e85510e9e23f407c89271e713dee0848df29ef318e43444ecb8cea17da71bcf771c0e38bc3648e370f821d943b587e71d9637ea7bbc7670fd61ee27bac6bb13b23dce3c8834707d20cf27b8c00500023aec4f7890512823dbe0b4820d1edb0bfc6ff4e99800a000410181d902c2027c74c89389ed71e8c3d587e706ca1efc3b58dfa9d771d9c75d4f69800a3d9e00081649ecb073c0f6809f058a37f27b1c2c300fe0af27b0c84d05b21c9a73bc007000a39da3a5c71b057903e636f874a81ef03dc00d80f89ebf273c7aec9bb123d3d6e00280011eb308140b04f5787a20cda7aac84d09ae23b27a9c5370e993d46002800102c13d3618082c3058a37c403a82bc9e83148c3388590844b0bb43a3419d800a000c000816100bb0a1c069405b800a000c000816100a70a1c06540278ce21d442c74025804600940138df11bea014c6f9807500b6014402e8525044a0672292c52509e93c7616b8dfc936f24144db4ef79c0a3b5e36284fa9c2b06bc1c983cd0fb908960ab80531be6016c02880251be201d40138df500461584370851f1c2a37fc18280fb044a3b5c2ea8f310e9a18547a04e1580b61b840298df300a2158428f85a70046009c6fa80251be201d472d8dfb00ba05dc7038769000e001400083811e863bdc0b2405d80a637cc02d8051004a37c40138df500463c7470a805d004a37c42a485450046009c6fa80531be63d0402d4f49928226ec4f74f4180ea01442b086e10a3e197c0ab8f410baa167c0104f418cbe21fc2e28f3f004101760128df10046009c6fa80531be6016c0288f1d1c06017470a4f1d80a637cc02d85251c75017602e8e090046009c6fa80251be2014c6f9807500b6014472d8dfb070a001400085ad02ca24ec47c89691e863bea02ec0251be2014c6f9805b00a201d40138df500463b6c02e819c9db71b942df8f1c80bf23b4705405d80b61b940128df10a9214fc01180271bea014c6f9807500a2396c6fd805d00be001400085610a3e169c2e48f411bfe0e040b2893911ea254c4cf89af1db604247a64edb9c0637e43458673040a09042cc85f7095e12d43a787e71cbf23bc7054e159bee049c05641e780ea04240f580b6833b3d4c6fb40e993ea264202dce01004a37c40298df300ea009c6fa805d00be016c0118e5f009a37dc0f38e0901d2221443a888310ca37fc7058e151bf204240f580b7033a152c2a48e030ce238143448ad90ea23cbc5874e15804a37c402e805f0046081425a8e1502ee381c27d86c51c0a20b433b82410ea222ec4ad89bb14113a4e120893913ea254a70ac53f0a96381433b8751048216644ac82f793a62692074ce0100a637cc72f804d1bee079c70486df004a37c40138df500ba017c0048005000203a4084819d1c0616ac17b8dff1c2a1d342a88503132e240449f816502c211f423c8a989c2b014c3ffc3011be50bde0128df100a637cc08480750046009c6fa81eb016e14fc02e805f00120004182821b01ee1544281899111ea267c2c8866b0ce23b6c13041e780a637cc0128df100be002400280010da616bc7a485071bf6) (q (ReplayFast.packedGroup 6 0x23d447c891712d23f027eec3850b5a00140008ebb07b23f5e4f78905128205a410082ff0951016e2d680050002016c6fd8eed1dca0dfc3b98e071f9f05947a48eba80b707d426185ad070a016c703837110923ef61ec844e80b73aec7c189f713cd002670186e500b600241bf8f991c0e3f3c7de8fc78d8a3f5c6ff83811f8d3f5e3728fd18eb23f427decdfd06fe37c4372853f1c0a0b1441a8fd71bfe0e046fd812b0ef20d043ee83470fce3f6c47a89231bfe1b940118fbc9fb71aec4e389d91c621e427ebc53f1c0a1aec6f882c5106a3f544e588fd13ba271c47a896712720bfc7eb8fd98d5e37ea7ebc8350d7600140008769069a0cdc3c88797079e178c79584ac9fab1c3c7e9c74f1fa30bfc3a24fcf9f9200227e6c77510513f2e7e28df29f930dfc7d38dfb070237fc17f84c306fe0f642524fc79cae37ea004c53f1c06016c6f880091f4a38127e2c0510dca17242af851e9f8723f449e815e9d871ddc2e28ec29f83001c002832d06520f3c1a38fa3089e04147dfc1ed1bf13e967ce8e070d8a1b9400180010eb21d143a18e5705da15442b08dfb1be604040668923124a249c47a88f911fa267c4b4893d1f4a1ff46fc4fa59f4a3ed46fe4fa58eb21b140118f550cd639a673485909f1b135c7d282051bf1155e4e9896c80131bf437280091c0e39143b686c90fea3e6429385290f461ea43ed83bb0c7e0dcc285854f1ea61d0c13c8f8c801337c43728023001223d449189670aae37f47da8dfb0d5e37fc7decfb31f7737cc028807f1cb53ece00180011f653ed600380050ed20d3419445579be21b942ab8dff000600047d08df31f67040410685e68aaf155c7d8cdfb1f370e6c77645578dfa008c00380050ed20f64194834705fe3d4c160854f003e19040aa40098d761bf46f886e502ae14fc48b8953138e27640048dff1f3637ec3bc8fb11bfa0b1441a870f0e9e1adc3a287430d9a0bd42ae85570ac20bac2a78df30c3618fc106823116e13ec63bc812b06ba3ebe1ef83429f371aec00280010ed23e6c6fe8835069a3d5c3c8879712d2178c7d94f9b8ed21aec37e8df1000e001429f8fa11be604041068f9b06520cb41a383cf1f4a3e8c415863f0a9e14dc29c87431f5e0afa7d1cfa3089d3e9625784d71bf219cc1204fa18ac20c043a64f9b800600044b488f9124a179e06580c9060b15447cd400993b21aec6f886e50a7e0c146f981010d5e37ec3b480090bce37f441a834d13873e843c845e78ed2001c00280010986179c2f08fb102ca1e3437fc941065224144b745e787b227644e389170d76179c1a38fa48bcf1da4003800500020ca43ca89690bce3eca357c39b02cd00264ec89c70d761bf46f886e50a7e1da40048dfd058a20d41a68f210e1e1e442a7874f0fce18e431f88e680131da46f8853f060a37cc080899f0dca002400380051f6a3ec43c6832912da24044e186af0dfe164c17f8fb78aa21d327d8c3d9138e3ec27dac4c30ed237c429f86bb060a37cc0808fb7068e3ed27dcc74f0e853ede4ec899f0f2a1e5c3f3882b11d223ac3a7866b0b310c163728561060a1d327dac3d90986271c48b8df10dca14fc0808fa59f4a3ec27d9c8f9127605927d8c6bb05fe0aec3a28faf85863eb63a7870e9f4b20ac7858fa3889a073c161809e9f3b1db43fa86c3108a1e8a7c8c3cf00f23e421e9c7790dca0e6c76f87e507d60fb41e94f9185b60afa7c5c07905793c8617f8f529dff0dc442487a680b71b9400280011c0614fc2a585450a92381402d837f1f32381c79085211c7637cc7c588f51272259c77f8dfb0ef21f942d385c90b8a3e747d14eff87023bfc6ff4f8b8a4238ec6f986e506fe3e6470386bb138e27647c58dfb02561de41a087dd0fca0d1c1ae87e70b4e17242e28dfd1f3a20d46ff87910d4e3e942c585711f213e2e7d685c90b8a3e2a7d6c6e506fe008c3f28fab8d6613e27d2c6bb06fe1c1441a8dfd03ea3e947d4cdfb1f4f04ac3bc835d06813e9635d8705106a37f438482c310560024003800507021da43578dff1386130c4808f1708a225b41a383cf06553e663b687f50fb93c862a58e050a9215140118005000214fc7038f990b4e17242e28f2111ea24e47c58dfb1f2e3e746f98fa39bfe3e7e10681609f170e046ff82ff1df20fbc1f886309e433e641bf86e5004626bc4ec8fa31bf207ac7908dfb0ef21f743f38f8a9e4317241bf86e500460e046ff8f9f0ed21f743f38f209e6b08541ed8f349f4717242d386e50ce617dc3f387dd1f3f1acc3ba81b909f23d1403b851300413e661bf86e50fca1f8c3b287790fce37ec1c08dff1f3223d44b38eff85fe3bfc77c4f9993b23c827c2c01d1e8a157428f4f2180f23c9417f82bc80b715242a286e50046016c722876d0d921fd43d187db107217242898f45015903e600280010ffa05946f985a700a2147202dce0301f2148470386e5000a000471d8df300b623d449c87831bf605943bc80050002169c7904ee3841a37fa3fec00500020f86101815e80b7380c07c800500023e6402d816503d6381c07c89d91dc637ec3bc812b138e148471d8df30a96381435d85490a8a000c000853f127a3e1447e85c90b8a249c7ce8dff07c237f441a8f9f068e3e8c35387fd0b1615c410680ca9f47388c7d0c5ed0f2d3e7e095802302a90f86095835d0686) (ReplayFast.packedGroup 6 0x55400e801f0bee26bc4d988f511fa24e44d18161004e1664100855101fa0314079c0f31be50ff602d837f0012382c70287511c0619c401181571dd20ff46ff8387070238246fd86e50ef23e5c76f87e50fba37cc2e48ff5041a3de45e981c704610ff60048ee900b60ff470483851bf60fa417f8ef887fb382c7028e07105a380c3f7837f0ea219c429f86e51f0237f41fe8dfb0ef23b6476f87dd0b920fb47fa8f7910b6377a1fec82d0d761da41a6879113b2276c4ee88f511f223f44b38a0513960cdc45f83fd1fa93e067748f9b1fe637ea774ce0b1c0a381c4168e030fde1d443388f811dd2378c7fa8dde9fe71b947058e051c0e20b470187ef0ce215247f985c91ef23fe43ba87c710b2378a7fcce0b1c0a381c416837f0ea2380c33887dd1fea377c42c88211a221adc19186f1195a3fde1b388189feb1bd43b182a310313fce3728e0b1c0a381c416837f0ea2380c33887e50fc61dd442c87c10d12103632b85170a4e10323e0cddf0dea10361e6881880b700247058e0300b637fc2068e090b5a1fb44338fef0f813fc60958dfa881b3eec2064f6b9fba271a787c6e50d6d1e0e0958154881b1b9402d8dff0012382c70287511c0619c4703882d1e1e10346fe85491ed6218c6fd87830ef21a2432b86930b92145c3ed819b1f07149c40c4f0f9c163814703882d0ea2380c3388f810f063ba631c86890c3e153a3c1ce031c16381c3f78de31bbe33b41e08f0e881b1fbc70287510ce2008c0fa8ee9105a001400087831f0623d447c8a03127622d445f846b02bd016e004805b0a7e380c70586711c0a1d4470485ad081a381c3f68dd69ce7380c7058e090fda35bc66f8dcf1ba21bdc1e088169baf00140008e450a4205942fb870b9ce624e2206c7ed0ece3aec35d882d13ca23d44e389d914061c3c3c888bf058610346fe83d905fe0aea02dc0090dca1c2c02d8ee11c1638143a88e030ce2381c3f7882d1f02375c2e48f7919da1f446f14f818c7e153c31588589baf380c7058e070fde33946ec8dd707263c3e37a881880b738140048e0b1c063c3c6fe8f811c0e1db402d839b1c593e067b58dfb0a8a15241e94f0f9f36016a426c37103ea15142a486c90f5605544208f448e171b940048e0b1c0a1d447018671004614fc2d38ed91bf6016c6f8884d1bfa20c47b582c51c0e391436485210e16272447c89a1004e16642a881011f02147a385c70f0d2e1c2a426c6e5109a3b863b68f0e909b00241ec86e50b4e3b646fd8e070ed2382c702882d1c061fbc35d8671004614fc7708775109a37e40f684c11fe218fc42c4ff18ed2001c0028451089e0b0c1a38fdb1fdb0ca47eec8f512cd213637285a71e7237cc7bf87fd0bc2250c426878e9dc31b943ed87e5078220643608ee09db31de476c405b801237ec02d8e031c1638146fd8dfd1ed6381c7ddc6c90dca1db435b4f6b90621aec7da834d0fde1da470ac9710f22213648389e280b700247058e050ea2380c33881570a7e07d402d8e0706e21db40fa86e51c8a14a470a84c107b20b5c225405b8d760f643c187ef105a1da447a89c713b2280c3878791117e0b0c1a384af0895002670180091c1216b402d8ff11bfe0e1c2a58df10d8a21346fd8fed0046001400089ef120a25040b4820d1f75213636283870b5a0014000884d1bfa0f447ee8efb1c0e25a442288f91276279c0b48f6b041a1ad46f985610eb21d0a426c3870b5a14fc4268a9d09ae381c6fc8ebb1e923d6a7f8ce0300123f4402d4215842a37e27f6cebb1fda381a7f7c005000225927f6c84506ca1dcc3d54feb8dc21d643a2496b93d625aa7e8c6e11fa12136426853f0ed62a0475d87bf1c0e1f9c36183710f593f960fa8df095031dac003800513ca279c47a88f9122e25a47e083291df637c41a383cf03ea113a02dce090b5a14fc02d8dff070e2a046fe8c551bf63f947f38e069fd324a44e989869fcf1dcc3708f0e9fcb16b47e7c00500023f3a62ac387000a000403fc3d11df625a447c893b02d208041068df300a2158403f830101f52a067048dff070e16b45408dfb02560d747b48941120a27bc75d8e070ee63eba540ce091bfe008c5408e0706e2212454e84d51be12a7642483710ed60e1c2d686c90f5a1f9c3df89e513ce27bc47a88f9120a245c4b489411f823d6c26b8df889ab07d416b807908aa0af405a84d709aa0c04035811a95030e1c2d6800500023aec4f389ef11f224144b489411df63d6c0b48df9041a11cc23b845d09ae37cc1808c5480b7055c29f805b1bfa2a046fd8a9d06fe0fa437082ff1cc21d3425284ad0582157426681c504513dd641a8f74953b16b454e8e051be20b1429f86e11fca381c3b98f0e9fcb3aec35d883513da3f547f1c90113992a760118f971be63dc454e8e069fc3271c3824f7182560d943b98e9987d20d0a54ec5ad1ee22512540c53f00b637f42d683851fba381c7ef8a4b9be239142948dfd1c0a0b1429f86e105fe3d4c3a687450a9e1584285875f0c8218fc6f98e9502023a645408a4b161a37e41758419082e13341b98a9c9fbf0e142d682ff1df20f3c77d896911f224ec7b44fdd9d763ed47ebcef313cd016e2d680050002130c02d8dfb1dda0f5c772837f0ee6381c7eb8eba80b7016c6f884c30b5a1dac1c28fdd1c0e0dc442486c90f5a1f9c3df89e513ce)))) (q (q (ReplayFast.packedGroup 6 0x3c52203c6a10d2a001400089c7139623d447e893913ba101a4a1c66b0d3e1a5400280010fce179447788eb02ca1d3c41589430e0a22e648389d0880f101c3c7440b8d421a54003800500020ca44b3896911ea23e44ec893b0f2a101e2ef816487fb279c47c896913ca23d45018865000e00147ca8dfb0ed63bec19483fd1bfa0fec20388b887fb214c2608a8080130ff4004840b1c06382c4328005000232cc70485ad0fda38bc7d4c9650f7932ce7dd83fc98ab001c002834706ca37ec1e8832487fb00242058faf1c06382c33881571c0e1fbc62a8f8b07fa382424885ad1ba2197c2ea862711110ff66ff87ef0ce2219437283fd1bfa20bc25988b9140623d44b38f5719650ff66ff83fd06fe0e047d443fd8dca1fbc3388d1507f93e2e7018e0b1c0e1fbc7d7867110ca14fc7028ee90ea21aec41688b5140a23e44e4870f058601e415e8549057e1cdc41288591bbd3156701840b1c16381c3f780091f5e19c4432815718aa3e2c70484910b5a374432f85d50b3a1b841fe4faf8cb23de27c5c885001134563e287d519d531567018e0b1c0e1fbc338853f1c0a3ba43a886bb105a22d450288f913921c3c1618a9d85fe3e2a205cd1500122194701853f081638242d6887d1bfe3ebc3b98dfb18aa2a746fe4faf8a7e38242d6887d1bfe21947d78dfd18aa3f9c6fd4faf86e22a746fd812b1f5d2a764248e2f0b5a008c3b58a9d0f8637c44f28a8103ea01e416b88f5016a254c07e8f8c9f2b1dcc1b2812b1c5a3e0e24c83429d3304ac1b28e988f4718fc3d14f0f8fea1db41b888490f493456004840b1c123454734c38700a93456703840b1c121d9c00488651c0616b43f58fef0f7132ce6fd86c51cad102e43a8008880b3e5c6fd43fd8d8a1ada02dcf951be5002670181570012382c02d83fd0f8237f46e98e090b5a1fb47178e69080a195c32a8cb319c6376c4338dff0dc21d0c3a6871b0e2e125461a8dd908163432659c6e10a2e1be468a44059c06382c70487ed0d8619c429f8c890cba375c35a8cb3000e00143b287730f7e37ec4f289e711ea23e448b8a0312d23bec1948f9107f6101c20184051be222fc6dc8579013d39a67018e0b0d8619c47bc8c890baa1dc46ebc6e10d6d32267018e0b1c121fb43618dd119be32241e0879b102e1b7435b4dd38dca39523e0ce030f82382c3388e091c5e380c70587ed0b5a375a68ac3cd102d32ae3b887aa9913382c6ea8cdf1ba6223c1e08dcf0dea205a3e0c37110a61b0c3b687aa87fb380c0048e0b0ce2055c70387ef07fa38242d684910f8230ec30986150c7217546e84c3b9c0e382c6fe882f0922380c3f7867118763224310865510ba378a644ce071c1637f441784911c061fbc3388f790baa378c313885c9877381c7058dfd105e380c3f786711ba23764344862110b91f061fe8e090f82204e1bf8387070a203e6ff8eed1bf51f061fe8e031c1216b47e78e068923203c155881287fb380c0048e0b1c0e1fbc02d86710dca30ec1bf854703d23b0c36285c91ef20f746fe882f1fea1f746f1877510b90f767018e0b1c0e1fbc362854b1be20dfc7d38dfb070237fc1ee8ff507f907a67018e0b0ce2381c2a3837f0dca1f943f187790eea37ec0f48dfd10ba20bc1a68491196232ac344865b02ba2dfa248c3c706ee0a8440c41e986fe1b943f287791bf61ddc3ba86b30fc607a41e688190df2157428b41e9870237fc29f8e031c1619c42a58df10a8e150c011800300023de431881e907b612443e087171e721d0c3a28df30aa20bb408080cd124623d44cf8e688f83382c3e08de71a2a322444e83230e4e352c21d8cb089230e046ff8e031c1619c44158c890e4e3c3c44788a91baa35343a2815d09222f62787cde11a22224c1918d47087632b2644c71b0dea3fdc2294c3b8dca380c0048e0b1c0e1fbc02d8671191217247bc86c518763fe2659c7170e85322670380091c163fec6fe882f0dca016c70186710a961b142a38cb30fca1f8c3bc87751bf621741a68ced19121a2432b83c71f06145a659cdf11c0e382c6fe882f0dca380c3f786711e1e1f6c3bc87751bf621741a68de319661a241dd83771f8a0a6c14f8df3022e040458e4ffb8dca380c0048e0b1c0e1fbc02d86710a961b1420685c91ef23f347fccceb1feb1f1c35b4fcd8d8a30ee3eb86b6881b3f346ff8df10d8a3b0c3728e031c16381c3f7867118763c3c3f2877501263f142068df31ff608343a78b890cca1d0a61dcdf10a8e3b0c37287db0eca1de43ba8c3b1bf53c3e3e48f0e9f9b37c47618e031c16381c3f78ff50b920f7404987d107f90f761ee88431f993fd66f88ec30dca3fe43f287e30eea024c7e2840d1fea3fee6f88df30202380c7058671156a33a437a8e9505522062049c5470a86380c70586711ef218c467781e91682024c60287230e3633b44478ce89ff3381c7cd8dfb0ed237c42a386c51d861b947018e0b0fde3c3c3ba87c918770ff47e28c3b1feb1d3c2ae8742987737c46f981011c06382c3388023000e001429f8c3b0cae1a4c28b851f03da148400e859902aa3fb64cf83471fd930ee6f88df302022c446ee8e95009601b428e43fd8a8e150c7018e0b0ce23de43188de503d22d8c0498c3b0e461c6c6f1888f1bb9016e02d83fd1c5e3eec7044f819c5e3b847044ef98ea219c401180050002) (q (ReplayFast.packedGroup 6 0x97c05a42c78d421a540028001069a3ed47c7896712d223d447c89d912761e5c2f1816483c30f4c2668dfb058e23a202ece05106a1b3c34f869500460014000853f0e0a271c47a893912ce3ed46fd86af1bfe01742a785370a72395c72d84eb00a2145c6f985a701f308340b4405d8ef204ac34f86950e0a272c47e89dd138e23d449c86cf0d4207ac07c405b9c0e38146fe883500121b3c34f86950006000470181570a7e017402d863f10c21884315862f1042153c0f581e10e9e1d0c3a285510ac20bb46f982d71bfe08c41068b93164e034c204892b11721c3216bc3d3099a37ec47782c7869a1f9c7c741e183d620d4367869f0d2a1c144e388f51272259c7fd8fb501fa37ec7ea8edf1cae136c26c839f03323c6a02dce05106a1b3c676805b0e9e239c47687d1099a3ce46ff8df3041a092c5eb405b9c0a20d434f8695004614fc38289c7139e23d44828967123e3ed46fd812b0ef207840e7864103d637c42a782c5013e040429c805a83c31a7c34a8705139623f44ee89c711ea24e436786a101f3388c3f387db0b4e3da202ece071c0a37f441a80090d9e000c000853f1bf203e431f88610c56153c0f0874f0e861d142a8856105da37cc3fe820300b90a16480892883c320d434f869500463e543828103138e37cc47a8f9712ce3ed46fd40f99bf21b3c34f869502ae33b41df81af00de01ac07c8d79162624e42c588f51fc1023e7018e010012101c367853f196618e47bf81ed0cfe023c41e88db1f363b0c12d80230a9e18c403b8fce811f380420389431bfe135c33f81ed0c721ebc70286cf011e1d3c7cd854f1d860784133c3e707ca18c20f0c2d708a1023e26b81ed04660fe4350869f0d2a04ec00380050a7e0f7c1a3835d1bf60ca44b3896911ea23e44cf89c7124a1c14384883304ce1b3c7008025011e00ac142890d11be243c4a5896103c20c1c5a7408f811e3ecc2cc8df30a4238ea142c267004a00ac484890d122a243c4e2894b12c2078454087f10dae0a141634a8184ce2d44183c307058d0f7e350869f08aa113c78b89c7139e0b5c1ef88f5120a37c46fd8967123e3f024a1c67f0c72250c41e88db0d9e3b0c5408f9b8a6e1d0a540c54f1e8a3cd431849439f3637ec26181ed1c0a1b3c3508007000a2a043a788e90fce3ef41a3832912ce23d44ec87430a6e153c79289429f0f15146f84f7f9bf21a2c2e486570a2e14847bf4cb39c0a00240118e030a7e32cc6ff8ff71f8a3ffc26b84411bf23e1c49c88f512a63e3407e8105020637c46f9807501693ffe29f8e051bfe3fdc7e2863f10561b3c350869f0d2a3c847c38df91faa03f47fd874f11de1f9c7ff834706ba3e3c6fd4fff8fce008c7ff87838f0637ea7ffc53f1c0a001c0028fff11ea259c19683cf089602c43a185370a9d3ffe6ff80050002271c4ec870d1c460b0c00f82bd02be3ff6180820d1be53fee367869f0d2a00140008705139223e44d085990b2a14842a885171ff3169c0b24f218d421a7c34a893911ea271c4ec87050e9e23bc3f387911c460d1c0958f211bf53fde0e781ed03ea37e46f882051f0e04147fac93d047623f44ab4fc580463f1426b8df91f0e24e447a89531f1a03f408281031be237cc03a8fcf85ae02d27e2c6a10d2a001c002800111da23ac54e874f0fce0d1c1ae8dfb0652259c4b488f511f2267c4ec893b0f2a3e1c6fc8fd501fa16642f081649f0f00140008f09840a057a659ce0500121a8434f8695000e0014701853f09863e6c6fd8cb3105618fc41e8fc51f0e1f9c477874f0e0a271c47a896706520cb41a383cf0896381434f853f0d2a1c144e388f512723f3c6fc8fd501623c227eac00500020984100815e9f9f001c35080050d3e1a5438289c711ea259c19689391f2a1ff40828f439be63d0c6f84f879f3637ec36786a10d3e1a547c783471f0d3f1631f882b1c0a1b3c29f81ed03ea37e46f8854f020a14dc7dc8f958d9e1a7c34a8705138e272447a88f91272268407c85210b313e1e29f8ec31e2a1d3c7c38f3e9f1f1a8434a8007000a38541944f139e26259a79fc53f1faa272c47e89dd0e86388c29b855d1e7d3e1e16183d908953c86350869f0d2a001c0028939127623d447c89c712d21c3419682c3079e112a78ac00500021c144e389c9139623d447c88fd127226844ee878f1c4600740b285a70bc2147c2a8858e996738140048cb30c8207d4784c54f1cef1b3c7904cb3898623b43a78a819f3637ec350869f0d2a001c002853f1f7a0d1c194896711ea271c38482c312870f6422844079c0a1a8434f86951c0200140008a811bfe250c6fe88351966271c20388f50bca3e3a659c8350ce637e400180010a7e1c14386858d0aea0b146f88f4d03d637cc10680cb1246249c47a88fd13b224f47c38f68928719cc6fc866b1c0a1b3c350869f0d2a380400180010a7e07b426b894308162a74415863f107a101c382874f0b1a1d0c3a285370aba15841768f451be6388c10680c91e76276254ec6a10d3e1a54476844f0e9e0f3c78483df138e37ec47a89671ced102e1a3835d081637ea540c6731bf2381434f86950a7e13344a18a811bfa20d4203870d05860b1454e8df0950314fc70286731bf213344a186cf0d3e1a540f68f9b1bf6102c1a38fbd105618fc41e8ec3080e1c14386874f0586112c3a183db0a6e) (ReplayFast.packedGroup 6 0x17147e680930eea1ada03fc87500121b3c7e3853f0a963e946f84025920e25c2003ce0100121a7c34a80231c06055c29f8e05004a03e400388651f7638242d68e2f00fe382c7d786710ea21fb473987bd0cbe17544f286150c4a1dc447a854f138e21340e8870480ff3eec7048e2f1c0616b40038005000221f46ff812b1bfa3f9c03f8dfa8257380c7dd8e09000e38bc42483710b5a21947b486c912821eb448287e713de1ef2003ce031c0a002434f8695000a000429f80071bfa04ac705875110621c144e388f512723eec70485ad1c5e05920b3c5a70fce17da095c0071bfa002436780050002380c0958e090b5a38bc0b38dff1fce37ec1e88efb12d223e449d8169041a3e846f941678256382470185ad000e292c7ef8f711bf504ae00486cf1dc1001e00486cf1f020dc470180f91c0a055c29f8fbb1c1216b40038e0b0ce21d443f6812b03da19040fa86930a9e39cc30f86250ba904ae07c8ef880b727dc4d8400780123eec70183710d42008c424812b1bfe016c0b380070f05059e42483711c0a0024367802302ae14fc0b386391c8a2a7429484d709a206ba0b3c54f0c3e189429b85d502aa007428f40079bfe38242d682691dea001a095c84906e2130c73b8fbd0c8207d42a740f98a42391202ec6c90f5500ae2618dfe804b381470080091c0614fc70380251f1601746fe802b10ea39a4704402b906a219434f8695000a000443a8e090b5a387c01589ef10fa1c344828dff1e9a250407c8df280bb21947038e0300ba38242d687eb10263fbc3de405d90ea3e2a02dc1ed1fee19cc6fc40259c0e381470080090d421a54701853f00b638242d687eb004a37f441a805d06fe0e1c1c28dff1bf60cdc09589cb11fa27747b9405d8d2a20d4367869f00560cdc382870d1bfe1d3c16182c51e9a37c46f98079057a083416b8742805700140008f93138d00967038e031c121fac70280090d9e1a8434f86950a7e204c0128e0b1dd219c43a8882d03ea3c52012ce071c0638243f58e05001214fc0158dff004a18e4320863f00b900966ff80091c12380c3f585ad1c0a1b3c0ab853f02ce19ac7fb80250c3e189429b8f9b0baa1d3c47288df11b6147c1ef8ce300ae0d741da40259bfe3fdc70485ad1c0a1a84011853f0a9e021c134893b11f225a47738dfb004a20ac003c023000e0014194834709a909a67ad8f511bf208041068109821237ca0b3c0091c12380c3f585ad1c0a1b3c0ab853f1ed224f447e892702ce37c42a78fb30c3e18946f985d51e71059e49c88f513b2254c3508695004607d402e882b1e42388c2208f8d003e03f405a405d9f8a19cc2058df909ae2a72015ce05001214fc73b802b0c72190402e402b898600247048e071c061fac70286cf0d421a5429f854f010e07d402e866b060e059c41e88db004a37ec1ae8ee507ae1df422582c31e7d009636886d50fd61b3c350869f0d2a04ec0128f8f1e2a09a41a4875300560a3c48589f912bd059e26181671bf60d741eb844e860f20ac0b38dfb06ba0f5c78541678986382470185ad0d42001c00280011f7a023e1a38f0d065101762618e091c0616b47038f691e4220ac7de88ed11d60d9c3ae881480b7381c7028e0100121a8434f86951c0614fc02d8e0b1dd219c43a887ef105a1c144e489cb11f223f42a28549140a277445f879100ba37f4259834d1bfe0f4c6fd405d804a14fc7018e071c0a382c41680090d421a543f78ee9010e04ec34f87510e0a272c47e89dd0f2209a40158911122625cc33889c911f2281445f83b90d9e0fe40fa83531fe63c5202dce071c0a380400486cf0046380c0ab805b06fe01746fe883502ce18e4047861f0c5618b429b85390d1621841838dff070237ec3bc8e5b0fba1f94028851311be37cc118820d17562f0c2b88bdc860f20d429f8337099a0c1c7ec408f8c7238141bf80090d9e008c29f854f011e37fc1c08dfb02561de43ee87e511be3e22047c8350d9e380c1e98dfb066e0c1c266808e866f1b3c34f86951fa61c12183c34d0d421a540028001138e272c47a88fd1272259c4ee83370f2e1e441e785e31e59023e0ab808e82cf381c7028dfd106a0dfc00486cf0046055c0b386170c3e18ac31685370a72218473b8dff070237ec3bc8e5b0fca01442898df3046208345d58bd70ade2f0a0b3ce071c0a37f441a837f00121b3c350869f0d2a14fc0b38dff070237ec095877906820d143ee87e5068e1f9c2e485c50f22277447e89cb0e1a0b141fa83f31be2152431841679c0a002429f84090c7e059c18344099c0e38146fe883500121b3c350869f0d2a14fc2a783d31bf60d3418388610eea20843ee87e70f22277447e89cb0e1a0b0c03c82be860f381c6fe8dfb069a20d4350869f0d2a0c1c26688ed11d61d3c3f387050f22272c203c9eb13b90c1e7038dfd1bf60d3470181571bf219cc65883c5035e0a7c1bb41e1920e24aa047c68b0b92195c3f1851f1002012c0d7405d9f92016e7038e051c02002436780231c0614fc203808f1bfa20d402d86391efe01743a78f9b0a9e0b1c6fd87791f2e37cc0f083d311ae37fc3ed820d0b4e1d0c3a282d78aa20676176819c83c3008c41a82c71bf63e5c6f9812b03d618e400280010a7e07846ff820d05ae23d449c815e85af20d4350869f0d2a271c4ec870d1c460b0c3f388e900f2))) (q (ReplayFast.packedGroup 6 0x37f41b88df48887110c6fe43679bea0d9c6fe436d9bfa0db46fa443b887637f2218c4311bf905460a88df486630cc46fd414f829e37d219ac3351bf5066e6fa819b1bf109161228df884ab09546fc4215842a37fa267cdf9099e37f20d2ce03034a37e20f5cdf91bea07ac6f841879bee37d40c38df8964337e47bd8df0848f091c6fc425384a637e20f8cdfd1be207c46fc4a9d9bfa3efc6fa4a959bf239e470148158bba1e043d78814950338246fe8e1b1bf514ce2ee84fd0a65145e28b8e00949737d47228e06938b0fe43c08e4a8c1f183c70146db8db6382236fc6df1c1113362668e008dbb1b74700476d9c0e1db470443a1874238224b9cf191c11221670488851bfd25867048e6d1bf5170e6fb8e090b86380a2e7cdf70b9e38221d3cdf71bfe0e9c70447f99c0e1fe470445bf9c0216fc70143559bfa0d546fd438d9bee0e346fd439b9c1237fc1cd8dfa87af37f46fd83d71bfd052e0a58df492bf3fc46fa4339867237ea4a5cdff1bee389c6fd47258e4a3812395c72b1c091ca63948e048a9315246f845478a8e38122a1c5431c0915366f8854d1c0902ce0598df08e431c84702471d8e3a38122a7c0870dfa153a055c0ab1be1250e7358e0485d71bf404383f905d501660ab80c109fa01624a0ce0d1bf90b6670282d91bf90fa66fd83e91bfd24f66ff8dfb1cc237ca1eccdfd07b237fa147c28f1bfd24de78e8df0923f3b4c70249159d2e380a364c6c91c0d244e6f98e211c05244600b8906921f048478446e1802a1b7428d451f802a1b8428f490d82420b5a1c5c39707160aba078c0f11be50e3e1c7839f055d242e091834f120a23bc0a449099e261e5a483c2f50579241613181230ed20d3c19445bf8b7e3822480c907126d23f61a3834f06810e866fb83a11bf506160c28df691cf239c70548f984c620d43ed48f5920e266a477cfdd125923b607e80ce87db37ec1f68dfe917304840a181651efa24b21a0c3411bf521f60208121109b080c0b042ff85da0bfc77180ce90670e3c6fd47138e261d8a3fec121008a16bc7ac47f19f3238223f2c01705f60af222ac4551bf91f8e0b882608fc30dfc26147df840a08f23eec3a307220aba3edc76902460d3c3cb87c19e260caa3c1c7dd1c111de62ba85691abd1d4e1c18cf68dcb1f6c70446d78fc2382236ac6d30a090d0e1a18dfa8da3147c700449b893637fa362c38d073a0aba229c4531bf91abe02080128cff198c32f85168a9700dc36284f68a8b00dc76b42e99bfa0ba46f843018dda1bdc3a241ff86023d8a08cc119054a04520e0c08303820afa0fbc1ff0c3607da25dc019003e02d2144c4bb051212f2273c32f075513661bf83811fe2130a268c5ab09a23802026c04d00ea008219ec399067913563ef86b50fc513462d385ad0a3e13363728e0889870e041c38ec71bf5123e29b86630c6112360c3818b09b9103630c86130dbe22221ffc3ff081a2ccc2338b28881b11a42358b2087ff2d54597847f16450fee1fd8b45081e322a1fdc3ff07f62cda205c1bf03820b02204c39b067d0ff60bc83e1877e06b2140c03705010f7e09a81c106850f766fd8f8306810f4e1e98d991162364a1e9c8af116636521dcc35d1bd6227c6ee435d916222646f04353840203dc6f9835315f2031c54a435381860314633434996f6322c24e8ca6866f0f3c15f40bd817a37c2183c08305810bf620f82db92ce27d44bb42d780820f82163c2c308390a3e17e8df284d322444478d7482ef080411182191be637e403980ff019500ee01d817683a316dc3b885a0825712346ff40939cca37ca03fc31909cd002609a81370c61001e7008e030a7e0024367800700fe03e436181d11bfa024c7058671025638242d68e2f0fda07d46fd826910ca1ef44f289e711ea23e44d789691d963bec6fc83d107fa37fa134c0090d9e01fc361812b1c1207d46fd8e2f1c0616b40e88dfd0126382c3388157058e1dc43b7828f04d237fc311886707a20fdc68b86551a1d0b1e3618dd6851f1dc4134855d05fe1d32134ce031c1619c47bc85d5191107d63b986b68257374c03f40938d86380c3678005000221147ce8e090b5a38bc750809310fa37fc16d8df102561f9c3d68f0d18a9024e0498ed283a301fc0e887c083d326bc2fb41d18d861d647b0407f8012380c0ab8e0700fe38242d687eb03a2382c248867103d237f461d882f0c7218fc6f141e99c060024703807f03a2382c33884911c121fac2d686cf02ae1b140f48faf1ba2197c2ea81ed8b3a1ada0f4c6c51c06382c33884911c0e38243f581e90aba1d0c38d871703da37fc4338de50caa376a0f6c55d0e9a07b46fd835d1dda0f5c247844c83db188430e83210efe375a0f4ce031c1619c47bc8dd71ba216742ea41d19c12380c3f586cf0a9637c409583871bfe21f47e8412b9c0638242d680050002024c4328fa881271d64002800300023fac3a182ed0aa215846f98101019a249c47e893d1edd01fe70380090d9e380c03f8e0b0ce21fbc0498dfd105e1b142a38e571bf60b1c35b877510ba04ac0f48faf0f8a378a095ce031c1619c42e487c71ef2378a049c09306fe3e9c6fd83811bfe221403f80931d86002436781e90b920f72049ce031c0e01fc70587ef0ce2002436786c501263ebc68a86b68127002403f854b1be21b14367840d0b92) (q (ReplayFast.packedGroup 6 0xe8c6fb43a99c120ea46fb4303860637ca401ce03100638223fbce070fee38220cccdf5033237e20d1cdf90346380a0c7cdf9031e37da016c02d1be1067e6fa819f1c0506566fb81951c0506266fa81891bed01260248df6805f00bc6fa45278a4e3802298c5311c0514ae700852b1c0514be2978e028efb38147038e551c111dde3bb8e088eeb1dd4704477b8ef637ea3b9c77d1bf51d8e70387731bf51d5e3ab8e048e2f1c5c70246fd91161bf43b147a18f42381a388c7111c091afe35f8e068d971b2c70346c39c0e1b0c702471f8e3e381238ac7151c091af635e8e048d8f1b1c70240b7816e37c26e9cdf51fca37f2057c0af1be1343e7078df0815302a46f840339bea00cc6f8407980f237c201bc0371be101d66f980751be11d7e3af8e0a8eb71d6c702405580aa382a288c5111c01144e2898e008dcf1b9c70045298a523802296ce030a5a380202bc0571c01012e0258e008a37146c7004cb39c7237ca17cc2f91bfd32c67648dfa864337d47178e068273055c190813b0271216644586fd0f02216242dc88b07f21e0437e885a887f10fc6fe4441888237f2215c42b1bf91396445823308ae1392470c8e11c15238e4718e0a887b10f46fe4429885237f2249c4931bfd137e445845707f2137a125c24b1bf1131e6ff84c71c15234e4698e0a919b2334705442f885e37f226ec23308ae0fe426e44e1911608cc22b83f909c1138e445845707f208cc271425d84ba37e2260cdfd1bf213046ff425f84be37e2216c42d1bf923464688e0a918f231c70548e591ca382a46ec8dd1c15236646c8e0a84c309846fc48f191e2382a43ace0b10ea3822427ce0b109e37f2425ce051096382a3aec75d1c1523264648e0a8d0f382c3438e0291ab235470544d79c1637e426b8dfc8feb382c70487f51c0d21167058e05108a381a403ce0b1c06201c70348479c16211c703480b9c16202c70148799bfe382c43c8e08994f382c7518e028eb3382c3ac8e049913382c7528dfe8057382c0158dfc98cf391c70544a3894637fa07dc0fb1be516ee70485bb1c05172670085c91c1121ee43d8e0a9107220c70445cb9c02172c6fb45bd9c0616f46fb45cd9bee17347044887910e37fa33ece030cfa37e22dcce010b72380a33dce0b0cf6380a2ebc1570f5e177427e85d690c7222c3c083f90dfa218a42fc88b0dfa0fe442f48618dfa0fe43c0886084af095c6fc40e181c237ca06dc0db1be5037606e8df2849f093c6fc4249849237e212cc2591bf1096e12d8df88227030404382330225046e11980c10235047604382330239046611980870182046208ac0c1010e08cc08a41178182021c08b4c558182021c74a4c3b810e3a02087cdf9021e37c2058c0b11be1035606a8df2814b02946f840d981b237ca5bdce0b1cf6380a253c4a71bfd12b62568dfe83f7021c1fc823303f507f609d808707f207f23bfc7af06421e043bf43f788ae0fe419083f68ab7156c6f945638ac637ca286c50d1c0103be0778df28abb15747004565818213f42b240eb81d637ca071c0e31be5037e06f8df281cf039c6f940e581ca37ca076c0ed1be5145628a8e008a17142c700450f8a1e38022b0ce010ac237ca2afce010abe37ca07ac0f51be50d161a28dfa867f0cfc6fd44a9895237fa5aace0b1d0e381207bc0f71be5135626a8e08831b37dc0c68df48a3b147470047d98fb238223ebc7d71c111f263e48e088f9b1f3470447d58faa38221cace09072a37da3e7c7cf1c110ebe3d781570642115c1d744a1894237fa419c8331c1105fe0bf8df6875b1ebc22b832107590ec63d7815706420ec21dac15708ae1ebc19083b4865f0cbc6fd4499893237fa19dc33b1bf50e4e70483931bfd0e466ff83911bed0e666ff8df7073237ea24bc4971bfd0e5e6ff83971bf50e7e704839f1bf50e9670483a51bfd127e24f8dfe892b12546ff416d82da37da474c8e91c152d467248e0a969f380471d8df2820f37cc0838df0843737fc6fc821b1be5156670085591be5013e0278df2808f011c6f940519be6014470045198a3238021d9c4570f5e055c1d941af82ae177411981ae8757055c22b832107550dd619083f902760dd21bdc13b0f020c841bd41a78466055c09d81a6836308cc2ee813b036106ae0ab82330bba04ec0d541ad82ae04ec2ee81ac86f30c841fc878102760de226dce0b09b637e2265ce0b099637fa3b0ce0b0ec23812264cdf9099237fa269cdfd09a637e2086cdf9021a37ca178c2f11bfd04466fc81111be1042e6f8810b1be50bce1798df2966f38147558df091d723ac70547a58f4a381a3d5c7ab1c0d1eb63d68e068f4f1e9c7034b339c163a84702445188a237f2227c44f1bf911362268dfc8e4f1c9c702472d8e5a381238cc7191c091c8e3918e048e371c6c7024b298182021c76042d185a237f216ac2d51c090b3e1678e0485bb37f416e8df085970b2c6fe42e59bfa0b9470242df9c0a0b7c6fe42cd859a37c2170ce0505c237c2171cdfd05c637c2169c2d31be10b9e6f882e71c090ba61748e048f3f1e7c703435b9bf60d6c6fe43619bf60d846fa43659bf637d41b28e0686bf37f4703835f1bf50d8e70383631bf50cce1998dfa86af37d41ab8dfa86ef0c843c083f906ed10ce2198dfc888b11146fe4447888e37f21bec3f902761e041be43719c0e) (ReplayFast.packedGroup 6 0x304460a856b1832233c46f8c1f0f62306a3f1cc15181a1cd43978c110dc313fc28b46c59836305460f87b10dbe19fe3b686e48bbb306c60a8c1311b6233c60e8c1f0f0e1ec43b686e50d623a1228fc5210a7e3c04279438f9c120e3c6fd44e78dc2380226cc51f1c01115e6fc87e31bed0e2e6ff838b1bf510266fd86c51bed0f7e1ef8dfa867b37fc6fb833d1bf50fe626c8df482af055c22b84e687bb0f746ff42339c1237fc2048dfa80ff222c1fc823300fd0a061408df083a3381c70181d11bed00ee703803b1be9103644584570819151633f8e0087c338142a28df082ef37dc0bb8dfe8277055c09d85dd07c10d261a48dfe8a9737c42a58e04891b37dc1fc8457091a37d23eecdff0fba37da389c88b0e2501366fb8df3009a37c225dc4bb1be107fe0ff8df287fb177409d83fc9c6f38dc6fa4dfd9f4637f20facdfb03ea381a72bcdfb1cae3822739cdf51f0a3802705cf451be91ebe44585dd0f5e39ca3f8ce070fe2382a409cdfd102637d2750cdfd1bea37fc7d88e089d3337d46fd8e091f4e37f274bce011c0a3fac705474b8e96381274ace0b1bfa3d847024e879bf637d46ff8e991c0d10166f98df51be210147004e819c023ce46f941099be238040848df89cf738247e58e009cf337ec7ba8dfe80bb01747034e77911617747d74009801237ea736c5dd11163de23d1c7a31c0d39ae6fc8dfd1bfe37c479a8df4995732ac7034d159a2a3822734ce091bfe3b646fd4e659bea38047618e089cc337d46fe8e0b1dfe381a72ecdf11f223812133c2671bf9396e7048e071c163e747024e559bfa381c7048df51e1e382a725cfd51bf139266fa8f651bf1001e6fa85dd000d03e66fa80f91c0d391e76a8e048a4b380c2928e008b8337dc70185c11c0139167818e0889fb13f42ee8f2e9c773cc46f84209841237c271ccdf51bf63b7c7044e2f9c1637f47028f551bf106e670481b91be138b66fa8e5b1bf5389e6fc8f291be1079e6fc8df51be2079c6f940ad815a37c2712ce031c123b6c7004e219e9a37ca4a2cdff1bf625146f847819bfa37c472e8dfe8d33055c3c083f90f5e222c2ee86989c3737fc7858dfc9c1f381c6fd8eb91be938366fe8df51dfa37fa407cdfd101e37d2444cf251be11a4e2ee823311161a4a126c24d1bf109461288df8843337e46ff82191bed088e6fb8dff044637ca0bdc17b1bed085e6fc8df7042e37ca347c88b04661a3a344c5dd11161a22346c88b0466177434646918466177444586908d17222c3d78457111108ae119815708ae08aa118c5dd04661a2a060c15708ae030411842298466055c0608228845f08cc0ab8457018208ba342ce0b0d0a37e2341ce030d0637e2340ce030d02382a467c8cf1c1523164628e0a893b12746ff421d9bee08746f9421f9bfe087c6fb42219bfe08846f942139bf2084c6fb48739c1621cc6ff486f9c1221bc705487190e2382a43fc87f1c1122064408dfe80ef01dc6f84081810237ca03ec07d1be501ee03d8df087c737f41f18dfa87eb0fd46fd43f387e637ea1f2c3e51bf90fae6ff83eb1bf50fc61f88dfe87df0fbc6ff43db9bfe0f6c6fe43e787ce37f206bc0d71be5060e0c18df68fa71f4c70447cb8f9638222edc4fd0f5e055c2ed45fd8bfa380a2ffc5ff1c0517ee2fd8e028b8f37dc2e38e008b6f380c2db8df6830306046fb417382e637da2e8c5dd09fa1ebc2e845d58f5e17740ab85d48ba7055c2ee84fd0ba516d670085b51c0517662ee84fd02ae1ebc2ec45c59c02171470444a5894a37fa40cc5dd0f02222c40c481191161ebc3c08810902f222c3d785dd102d232e4658e0a91af235c70548df91be382a3e8c7d11c1112462ee87810f5e222c24847c78f8e3822302c6051c051f163e28e088c0f181c70146018c02380a6ebcdfb1bea38b4703476f8ede381a3b8c7711c0d1e763ce8e06901b382c4068e02900b380c4028e08900338244008e0a86d737d41b58e0686d337f41b48e0686b3381c1ac8dfa8ff738243fd8e069013381c4048e0286df381c1b78dfc86e7381c1b98df4807300e46fa4035806a37c20f7cdf503de37e20f1cdf903c637c20f2cdfd03ca37e221ac4351bf907ce6fe81f31bf1029e0538df09183230470548db91b6382a461c8c31c1520f66fe883d1c1520ee705883b1c092176445878107f22172420cdfd1082381a41cce0b1072381a41fce07107e3812428ce0510a2381a3cdc79b1c0d10e621c8dfc909337f470588491c0d215670388551bf9215e6fe88571c0911262248dfc90a737f470288531c0d210e6fe88431c0910de21b8dfc817f02fc6f840bb817637c205ac0b51be102e605c8df0826f04dc6fd4135826a37ea094c1291be904b60968df482df05bc6fb416b82d637da0bec17d1bed1ea67128df6826704cc6fb412f825e37da093cdf7024e37d2098cdf7026237ea225c44b1bf908b63d48e0682ab05546fa42278466030422b822c83f308cc0ab80c108ae089a043c13b010e08cc0fc41f78276021c1fc823303ed05c60b88df682f305e46fb46098c12380a305c60b1c0506466fb81911bf1062e6fa818b1bed065e6fb81971c0505d60ba8df6832737e46fb81931c0518363068e028c07180c70141a19bea0684701415382a637d20a6c14d1be906a60ab813b046617740d4439d9bee0e746fd43a39bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x31547644edf8a6e3b6c2f08c1b143e3054044806b015e02940558b2d0042037c28785650cca198c5b68c1f046e1ec40c984d504fa016276dc66b0bc2287c3074ea38e6a23aa06fc0df01b200822f0c0890bc218fc7518c171bf61834606858718320c7437a88d50dfa1c5a6fdca1f1bf53ae654a813d18253a8e12d860b0d26235a2f0cdf70bc210626fcc6730c1a30342c3856f1832304418e8df09bef022403580fd0a7e073c12980af013e047448c831d13ee30644aa82430ce6161c3068c0c8bc3022403585e10c16183460b8c0d0b0e306418e8df704a604740574df78bc2182c60b860d181a161c60c86f501120c742b78c11079a287c60a806b165a37c40c98a9504922db40ae8bff1bee315405280ab004209f4157827309f137de59080df01b2076c010845104e20cbc157837b04fe1fe42d7851c9be301ac11b811b1be1178650f8c151bee30342f08c129bef287c60a808900d61be46fc8533182e13b42758df70c72096c0108693014a14e446f854f0e4d287e044806b1bea30440628c170ade15d46068c190dee180c29986710ce613b46fb824904a6304c5b685eb18360f3446a88c9183e10647518021014a287c62a86130c2a035c5f5847f1d1205e42ea87d09d4705bc0d6814e8833307420c8b2c943f37d46088089018a305c2ba8c1900d6029462a8089018a305c6fa8c110ade30343018673164215d460c867100d61bdc60985eb18362324299853901ae153c74b40c58bfe18e432a823104b5022653d80891bea30442bb85730af2305c6068c190bfe18e432a806f0dee14cc1188e6d09d637dc12680c511b6237c60980f3183a306c29c807d0f0e3a142ce8ec6811329ec0448c170b12303460a858d183237e4609860d0aee30442758a1f0a92250c60d8c19182e305439887350e721adc60f86c5112e1ec43c588eb0eea2fe443084330575287e60d8537182e1cd460f8eb9112e153c0adc63f11d5022660a8a7b0c72022450f81011db6056c60c858b181a304c75185609db73b6c53d4a1f811229ec50f8edb982215cc2bc8c0d183201bc37b85331bee380e1ea86d0943f022431c8c1514f6195c29b823104aa12ec0ad8c190b16303450f850f1c063b2e01980ac9c0700dc53d8639011214dc32b815b1832162c6068c150462095425d8a1f0a1a02d403b84eb18261adc2d18a218ee23b1a50fc5ab0aca177601b804c82b7195c70140898c72305453d8a21143e18243058c0d182615cc2c58c111832195c29b85dd0d1e093412a8193152a2db4596815b02b2057409e8bff17f202247658ed9802a006c05a4ecb8a6e3b2a76bc6b51d093b2e01b80b509f201d435885650a3902260ed854f01121c5c47f845113a60f3c197896d06493b0671e84f89c2f16043048c168b0b303c70b8c190b02161460b8a7b1d4a096a70bcdf5182a3b0432b8e169d831bdc6fa8c150122385e6fc8c16883310645fc4091981e3054701863d18262cb42f18c1b079a237c348881904b61b2453d84fb012200da701c68911be17726fac65d1bea29ec70b8ec11c06303c2c285830122150460c8c17165a18f434487589c073b2c2858ec11c2e19746fa8e030a6e13ac6098ed71d9218e4736854f1666235c4228c1b0fd6168c36f86b7030e16742e94ed79d96142c70b8ed580de13f2765cecb1bea29ec76081011c2e30342c485230afe305c2ac8c0f0c72153c769cf0109f13b2e70b8df514f619747658c0d0b12162c2bf8c171832303c73688df182617b460d4ecb8062385c6fa8a7b0a1613b427e8c0f0b0a3062760c0371bea29ec32e8ec1181e02e42bf80750a7630342b2850a9d833b2c7608c0c9d9719746fa8e0314f616242c58c171832093412a8b6d016a01d4061873917d53b0629b8e170cba37d4701850b0aca01d405a806f09fa09547644e179c2e17fc60b4e179bea29ec2c486031819380e53d8e030c0617fc6068589182d380e53d8103020a01d43398c17046218e431e80ba9beb19746fa806b1d8219cc60b82310c7618e431e8e03063a046c08e80d91c2d3b066fa806b0c0617fc6068c170af6161c6078c19063a046c08e80e3015e2db411b8b2c9beb19747658c0d1bea3b4c760825b0492094c54a8605182e2db45968c1b182615ec09e8c0f17f214dc2b287350e722c8460f8beb03b611fc44b84a9086623aa760ced3063a3b2c6068b4f0e72096c60b857b181e01ac7604ed384b63b226facecb181a096c6fa8c169d9701b4285825b0c0613f47644ea380de182429985e31d453b2660c8c170b0e16346068a7b00da304c7648ecb0c0618340c98e35182a306c2d788ad10ea397a765c5330bbe142c60a4ec98df214bc2f58c1a8e271bbc3894ec78ede18c2761ce9f009e0eca760c117014a0af275cc7170eb2224460e4eab824e00cc0264ea59832303c701856b0afa18ec6088c0d0cae08c43044ea38df2306a704c6fd0e2e228c60e4e0791ee004a702c0131cea23da0c0c6610ba60602701cc19181e3074380872a9bff17ec27c4df79bee306c6ff8c151c03178c6094dff8a2630342f68c12818b093412d8b6d018a29ea6fbcdf700a23ac4025801b002a0f340d7825b04aa29ec08080b49bef305c6fb8dfb982a37e62ef8c128833106422a4df7982e144c6068df58bd2304a6f9c55307a937c60718b6c911708c434986570caa) (q (ReplayFast.packedGroup 6 0x4040aa81251fda1642328c96b0651192629d855f00fa18c22d8ce350a1a142c2d886d70df214341e68819098916c633885b10eda1fbc67586f9046d16c6286850b0b6213540d986f90c0e08dc3b645b18cae16c4359876d0f8a1924304464f83e202a2325c2e90e59192673687ef1c82336a2d8c6570a1a143c28586d70df2181c3488e6d0b6201bc1e6824d035a20640c286c9003213ea2d8c6f9079a206401d44bf8d861c92146c28d0a16143425f867119be195c73686890c76339466b85b10c8f20b479945b18eda06cc36480ba897f143428584bf0ff21db436b44bf851a142c28685b1097e18d630686d68b63183426a44bf8eee1dd433187c519c63c8c39a8ce1115e22b44508cbf19be339431d885d0c6211044a0428d8a160a34184c87509a90a3643a88010fea329c286850b0366339c359877512e61ddc14683090cae238c46b88df197e16c422f846b0a6e18e465c8b87038e18c2184cce719be19cc18484bf11c232fc2348739188d12fe672805f09ae0d3441a8c830e4e12f613583768613236446a8cbf19c2117c235858119722e1c6648665038e14dc31f8630851b1434285855d110a135473481b319ce1be43b68e350c6a20041468cdf0cda19cc4368c8913fa32fc4ff898b05120d34641837706f209ac601841302a22cfa146c76d110a339c26a88e311ae237c65f8ce519c2206c184886913fa27fc4c589d50b6218e411884bd097e20d414687548b63338467286b30b62332231ac6711032337c1e58689197e18ec4498ce48bb3045c4a145b18e021c922d2cca710f213522cdc06f079a06ba2c2cc891d1113fe3f7887889a313a42d580450a051066364822c876f18742ec43318d9213ca11bc3cd103108461ea851a834f1ac43a140bb8e761ada054c0bb002e02fa049c96b120902460228508811302a46068089181e08dc60885851c2e30643048c170b0629ec037809118aa183401b81a6812302a46068237182202242c28c1301222a546078609182e160c53d8253165a04f45fc8e17183209240498735042102a60488089181e15ec2bf80a8846f02440448c0f0ad215b4054cc1704b629ea048c089181e02a460b8ea50122184c32b8c110ace15b46068a7b00de182437b831d111614cc08d8e7a8153022460786730ad2160c2c0857b182229ec60c8c0d00d60c74306811d1be22cb405481a79836069c60a808909f61ac435987350f621b92048c089181e3a940488c0d0afe29ec035831d023a074e01b84f48123022475281a70c121bdc04841a78112303c6fa8c110ad215ac2b3856d182e30646068a7b0bfe1954037825b063a08c408e811b0c7a00dc03a80bc812702246078647012630546fa8c110ad215ac2b68651182e306453d8c1f0bfe233c348825a81270224324864f0c96193460b8b6d1822307c12687351d49022650f8c1503a602240b583310c9e2db2044c08903a608dc60b825b137a2cb42688c130c1230343058c1b0c72287c60a806b034e26a40a7809317f21064608878b0cae14dc705868f10710cc650f8c1509a208dc60b8c130b36182c60d8609181a1ba4044825b0c72074c0b68bff076e1ed426a85b10cb226ac34789ff13e61fca11bc4d103a6007450f8c150112192411b8df70c1a2cb46068df90b0e15bc1248193152a3ae460c8c1116da05745fc853717fe0cc427f87e304221594398851c84232db40da8635164203940ed8beb16da307c23f821109522544219898f183a27044488678846f074c50f808900d6306c2d28677129e26f4596823716da038c0b58c110aea306460981a7029e2fe420c878b11861b120d3c1a7027a0f145fc49bd8c8202bc0de80870299253e0e9808900d6045408d80af063a2cb460c82370aea2db460881c30cca08a40b545a5983613440e9801d143e3054044824903262a545b6815d17fe169429b894f041a26fc71a89bc8f631ec460f49bf8b5e159427f839a937b0f5428e494f9836169404481d3003e039415e45a589a2064c50f8c15011209245b6815d17fe094c59681b50c6a2a540d2864903a6007c00e8c110ade15d46068c19063a1bdc6098e09027a19e45fc89bd066227fc4a785a501f608442f0c2790755169660881d3003a287c2a98e0289ff1874311813889a313446fd8c1689a3074c00e8a1f182a0224035863904b608c432b865909a2307c093816d03622ffc1e687b709a9074e50f8c150bc2306c7008a1f182a022407e853f03a6305c12d8609181a26fc76180a5015600842d289a91d6213fc7c38c110cae1592761c1d5013e27e6121891913ee25524dfc1d3182e18246068a1f182a02240c689a91c7a16924d4c089182e096c03581150236080c052830f16da196c11481c70571169604980df1821074e044806b1d9230442ba8c19063a074c05780a501562cb401085a5152a08dc08d80db16d9169604481d3015602bc5968ec918223b6c609813d17f20f142d286338aa638d22d2c06b1642069c02641d381123b24608857518320c742f08c1b1db61bdc7048c130c66287c60a864900d6315408e81a50492094c0c98a950cf22db4596815d03a626f44df8bff13fe27e44a789a9042213b42d28539004230ec76188750dbe3d4a2d2ca1f182a304c2cd85a50f0e1d6460e8edf8c7e153a764cedb0cd6022476f8ec909da037a764c06b022a) (ReplayFast.packedGroup 6 0x23e24d4c94f02d601bc0988263025e04cc00f811f02560564286850b12ea1b5c3b287750eda0d3c4d48e350362168c1e483c513560cac4b789bb126a051c0a28029039e075c4d6c937017a115431f848e935711bc22c8b7893531db41a7866310f219dc71a897500de06c434887ef078a32ba4a7c12b0a1e142c0c28021129e222c326897580de18341e681b0929f143c285818501ce080409581590a1a064c10c8249049a0644125894f03661d943b68973069e168c091826300e215444ba89a9065611c422c8d3e935325a44b789f71376249449a80d3131700040a3497588f6118403c810115a5253e0ac894f0eda1f1443a87410ce21fbc63884611a91253e286850b11c71b5c249c6f910ea02ec40c86c882570564287850b02563a642498381024e06140c388cf9c7a0084445c66501ce0714113486f8076017429b863f0a9e214a249c88509251fce4e489f71341124e28584d50c1a142c26a850d09261fca435c65704611fce095802b1eda0f64252463590a61eaa095c50b0a1a04ac4b981b30dae1be46eb895f06820f1c31a868d903221d231ac12b0a1614344b98634825704ac71a4277923e0af2095c50b02b209dc1c0812b0c9b221426a412b82561434285849302b209dc308c381110916ce2d0863089971b0c35b44b78a7e00ea24dc4d509270f34184427782560564286850f0a16049c0c28187031606343328675097209dc184849d09261a4467d8323192205440a98b4d03b202b2184c4d503661be440c876c84ef12e433283d109c209dc113856084ef19d430d81c70d1a33ea095c1590a1604ac2d2827187020632095c50b0a1a09c42ab815906121fcc3f3880102560e0443c81b30d661ddc13b43fb819e034c07e8103020201c472381eb01690e2616982ae86931acc1588b3284ef04941a6876904c6143c290806f035e322413b83cf065625a44b889f7131226c44f185f90f2a1e4c33586bb10561d6402f4277869a1da42a884a7094a0804332824504360854176804104ee053c0a9837704d60084038853b01a618c449389eb13ba1e543c986bb1056151c396427787f6323a095c7f310021be4184850b0a1a09c41a681590a1e049c0c2806f030e222c43c822303661acc09583cf069209dc17882f9055e00e413a82b3004109de2528f1f099603fc0898aa08257088c100818700de049c400834d0a1e21bc095849b069209dc25b8c8e869305440a98377015a0a6c0ec80ff0226292213bc50b188232841a482770c9a0e244ba898f135a28042d9861110d521be1a6886f19f2322c0a8837704d62d142098c0a9117142c2878127030e06143f983090a1a155c1e885b1096233e4437c8e30ce634223f9c3090a1614342ab81590a1e135443c838107a2049c0c28187096216c43398d0911a633e22d8c1c707ed0c26285850d04e2056428785290a4e0c243f986d709aa1acc43c8e41070218e42d847f38c2e186c30982711c7a0d343b487e70fe616c41c0887903661acc0dc8e410a7e151c35d8835058a1e444ef89d3139a1c3c3a7886d9eda1d123f9c639119613ec362c6b3036516c609381870ce6061430b861b0c2609c471e802101ce040c43a81b30d6606e4720811503b21904526430984e2155c18486c5100238f473286b30f8a390429b85b100421fcc0c28665038a18c23f9c3810fe618c40e281cb035e21a664484a68fe719940d78c89094e0adc74445b19c16049c33283810b6206bc64445b1894e3a2415882f905e20abc0a7827482b3143428585b102b209c2336c6570a6e18e470546499c220082146c909065109c63b687f50dad056671a82710b62142c286864902b20a342ef85e510ea19b23f1c34f120a00a43d8c96f0eab051c380c9bb126919b60d986b30eca25cc1a78123120a25bc4b889bb131224d44f1814716a21e5401486bb0a92247c396464984e2185c30d861302b219ac03785b1051a14342858649152a177c33681b30d6638f427d81b90c7e151c66e883509ae017c740810118aa2ac2336c5b110e919263398ca7061109c614685b102b219b4359876512e609c4285850d0a1e38d42ef8673030e38f43bb89730eca1acc2ab8a2309f614dc003864919020d3454e8e7302a919260928263068e053c194802112da01c432489d300821ba647f801284e30d3c09189051c6a25bc4b885df0bca26ec4c48cdb190224d44f1880106f6051c3ca8271005219e635d894309f505662d8850d0a16056433c81b30dae183446585a319b119e633c815900de143c2858973069e048c4828e3512de168c4dd8cd9190224d432b823104b609341e2837b028e09540d6826b005212ec0c2467982b219b43598973069e048c4828e3512de168c4dd8935028e008c01482088cdb16c4286850b0d8905662d8850d0a1638f40ac814f0cf219b427d86b30d8b21d40d946799c7a155c43a81b30d6613ec29b8e728aaf21bc2ab466d8c7e18e46768cd90f1a32120acce3d1c6a01bc2d8828d0a1a143c28585210042056470845578eea06ca0acc0711c7a399433686570cca198c1848a29144e06145c481b3100206bc020820d02b21acc3b28973191213ec2538007079e004c196855711fd19b629d8e3d0aa221d40d986b30eca1dd44b984fb0a7e19b40dc8631020218e455a811718aa0c3c3a2466d84c6071403b81bf030a))) (q (ReplayFast.packedGroup 6 0x1e2c2ef844f15d6235c573428d82020494131896912da27dc4e9893b134223fc2c883090cd6392a05fc0370bca04ac4948393074a05b40928a010a4e14a471a837f0a1a143c29080bf0a7e14dc275828d014a044405882af04ea053c010428d83d600dc35d8041024a1da41318551051a0ca44b4897113ee262449d89a113c605940af8027040232241308657097620d43cb87e38bc61e4225dc93703d600dc25d8e6b129d0a361a3834d02aa1f8c25d40bf83d600dc35d876904c602fc0888f1b055e39042ac834d106a0a323f1c559121502fe01b80b7003e02fc27d81551e3612f416e45e582da049471a812b06fe0f842f285a30fc517961f0810100e63c040b681250ed2098c5008e3502560dfc71e85e5039e2a741a6832912da274c48e89ad09f5179671a85271c7a0f84080807302da0104095892907260e94092876904c62804294837f0aa2148477b853f000e284c4b4896d12e228344fb89d31312315412d82591276268447f891d13c605942c88013013619c42ef85e50d3628b443c8e2f082e1e3a509c76904c60ca41968347069a0f3c26082e5089528364b4896d13ee274c49d89a111fe05942c880130bbe284a04ac12504c60ca451e8a9f141a25b404a89d311fe0c221f0c94307c1289e2a0810115ca315408b830f110a1d124d6c53f000e026a4a7c1b90d6d24a62a8812b06fe38d40b68a011252158246bc81911ad24a6092876904c61484020820d02be24fc49d89d313ee26944948969120a0ca41968e3d068e0d341e78a9d129e1d560398754929f01e449b894f135a112a511c29305460eaa50fcf011352382c3ba86b6940305b42948e3513fa04aa4ffc5411e0127f61df81ae939b0104039805305ad26ae14380ce931b15442c881030ac1253e05e80b50a7e03f42c8490b85ba0aba484cc671665238e01488e291fb03f408081f109750b9616f82e5055d238e0ed890a8ff700dc05647558202032a357c6bb0ed2098c1e8883512120c9a0b6c12b07420e9c2948e3506fe143c0b681710d5e1d5471e81870c92081c05681030ce6150408a8a6b14c6195c3e0c63904611abe095816d074238d41bf850f0d5e061c3aac5a3024624141a7896f137624d40a38023005202b2357c12b02e205b41d383950a5238d428781b10ce638f435789430a8e04143248207022a21ac53546af9c6a04ac1ca8529036238f477b430b80f23c7c15f830b05a60e3a33cc0331c5918461df83aa8abf3afc4b4455986da0b8c13a438980f20af416683888987080c54a44939eda3c7a173c10315290b8617082e7055d11b60158e5e861301cc35741599ce20d0a095ce3502561434285846d0dae25cc18480190eda130c26a81590a1e168c2498611054601a40c883c5006e041408e8aa08927168c00c84c309aa01a424987ef10f20e040c281b10492085c01b803d0ab1124e01e837b194911b6286850b08da1db43fd87f9092606ca277c223030911b6286846d061213bc35b446d82560c2400c84c30fce008c287850b0a4225cc0918e35006e00f42d189f308da061410b83cd04921566080837b154111b609583091c6a1f14034846c89870d3c4b988fc891f1da41a787948693329c2d2848f0dad0c261a4812b0a1a142c71a852906121db436b87fb03590c2671a834902b2143428583090fce1fbc36b84d510f2123e1c08972861304ac1848347069e0d444b98e71067d0c262938e350256143428583090eca06cc36b848f11c62002247c5291c6a0d240d6812a861338d4095852906920564286850b0612123c1c084c312e61b5c1e381ac891f38d409583490a52142c44284d508db123c236449b931e2632247c50b0a1a126a184ce3502560d240ac850d0a161544184850b0a1a06cc36b812b069238d4293852911c611b640081ac8613168c09085210d6625cc3bb83810272070c0e484fb0a7e11b44a1802913e6221426a84a707960c24644446d8d761e544ed89f7134226c401385f910f219cc434434982560564286850b129e047c098848f09aa06cc35987650eea1db471a87550002000c014846d12ea06cc3b685a3069e1d9426a87e704c608641e683091912129c74483cf065625c44c489e30f2a2d4435d834888db1f9c098834f1c6a168c0978133003e047c2a8897508da15642af89ab137e18c2236c2630cf211b43ca846f0f8126ae2ac855f16422734318446d84c619e43ca89d913ea259c491832b08da034a3aac50b0a1a123c0d9876d0256148426a87e70eca253c098834f1c6a168c131801f023e1d543ca87930d7620ac4f989fd13aa26aa4fec1b309aa08641e683091912129c1a48e8893e719cc0a385f900b7016c49749d5879e0f444e0c2d9057d1d563aa89e09353151c27d48e38b4620641e380bb0e6a3c043a88ca2891f143428589a90326064424788e29357051c477832a891f26a40c88193129e05ac0988263025e04cc00f811f0256056435987650eea1db41a785a3091e26fc4d5837b04d627040148147125a27d44b38337065527062a480bc9357168c1a782631356097412c888513820cac4b789bb126a051c01489cd8a9202da4e0c46f07a22df44d6c67109ad26ae2d1834f04c626b40a3892d13ea259c19589ab110926fe32084fa891f123c27d49ad8052168c4d689bd11f20f4444249bd9286247c05e48f98d76) (q (ReplayFast.packedGroup 6 0xd2c3a782c31215084e03780950322143436181f50706142c74083e1020238d40df8f230aba04541098a3e988300644d48bcc947f1b0c1228249049a28fc55a81db0d6e19c44298a210eb2151c25f4c3592d225b44fb89d3134224742c9809d0e9e0b0c3934c1f8f5a246c1a389eb126205021dac0730202080410c81d50136245c48c89f513ee248c4d080cf0b261644176874f0cee01543a24115820204540ea8227037628fa1d7c3af052a0ed25e6c12f02663b1c35b4bc590a61e920dfc1910a1a1b0c0fa8f230aba142c74080950a1e154471a8529007614fc4a18101037e0e142d68007182e28945e68a14837f00ec4a181010a8e38f43618127030e19cc08a823116022c1c35b80210bc61dbc3b88bc50c621e740df8154983b288435b4c1b90a61c9a60bc0730ed6098c0928041070a0c2447b88f311fe27dc4fa89d3124a245c4b680cd013a0cb417682c3119f0f3c15d4403879e124a0c8c50b0a1a3a0404a850f0aa238d42948527119e100c0c883e1182e04ec1cc4c17805201cc08085a30fd614844f98041024216b42fa89af136227d44fb8939124624bc43e8161019a051c10082ed06a20f5c26084a293e704044a581310432304408a81b112ea0f1455341918b461fac780852102460d3c1f08101005227cc0c8837f0f6224120c8c7eb03220e142d68b8799c62de61e688148323168c3f58219030a04cc0c886b7102a1dfc4408827094e09645824403919e025471a87eb1e02149c2948f230aba142c2868e810a1e38f460b895f1c5a1adc3bd8773183604045bc839917f60cec19985ad170e2c2c6868ca9165230d42018a9d02a92de67808e3d1c5a306c08087eb0f6e16b45bc8b0b18aa2ca43948547010618c25bcc49116f1306e71e820900ee18c260bc8cf012a38d43f585270a521574285850d1d02143c1f0810111c62fec5e285ad16162f3608b829305460ec25e2ce3d030e2e1e0808673022a2c445e6823091c704043f587b7070a16b46718ab3102a0a8c08b47b782021fac09381850432062c3398115102a2c2c5888ab90f6e1a4402a8b1e919f025471a87eb1e02149c2948f230aba142c2868e810a1e15441f088cf0b46238c35b877b0ee62e1c5fd833b066604ec2d18101071a06c460b8bc51a162c1422e82591a79305e08082130c62329458283511652091c127885708a92f362a38ef6970f04045e6820d070e04842d689cd170e09245594bcd8fd6168c471810102620614528ca510322092440a8b0494a3040408a897503aa089c0dd8a5091c71d9c1c1834f11c6241416c896912e227dc4c489e713c6123c3c9869510561eec4338b32919f0f8404a8e350fd614a42ae850b0a1a3a042878e3d182e257c7168c1917f6233c0c3820d0b5a306c5e648cf8202081c08a88cf14dd306660c820d070e16b45c38c1b838a030260cc1851116061a60bc50b0a1a3a041f080730202025471a87eb0a4e14a42ae850f0aa20e0c60a8c1317f6061c0808207022a05c45374c1587060494020820d0b5a032c14381689827049c0c28c13030e186c1134c138fd6061c0c586730462205467549459eda2512608c34706a20f5c7484c0f80aa12a2606cf6d0575302e3b985a097ff0fb43bd834497f71be41e0881497f30bb45f5c07905792dee26d88f08943075404d449f8942127c3a24b7980aa2db67b68e96968b00ac6338b7a965b0f044084ae39092135c4784aa18eda1ada524c7410dc928f61a387aa945b1db42624a279cda13ea509c9370579283649b82be9403211474249dd8d9213ea4d6c6571cd9025604a876d0a1a13124a7c6c9125700dc27d49298eda1fd443a86e49217214c39544bb806612ea184c263024a0c2246bc76904c60d3476744c985b21cac4158c6702db1fbc3c7412b840e03fc06740959c6a04ac286852902da280404a839b0992242c494813b0a1e235a494c1cf0aa2010410680730202032c49189f5122e17942a08e490052026a485c13b03d519460208edc899304ac04a839b140205b429385291c6a1434287850b0a421324328813b11af38f44af86488ca325cc2a88041041a01cc08080cb124e24ac49189eb131227d44ee89a713a2245c2f286bb0a82009c2c885930cd61d3c2ae8f2310ea1b943f38651106a0b140518e3112be388a328c87509ae017c427883d001239c454082f50e8917967808e568993025429385290256143c01b807900420ce418544bb92be02b204ac0950ac102fe14780f0812b05b4092876904c628042948e3502560dfc2f2813b017e04042a08095153a39241a6828d8ca2246a04ac5e50a4215440958e350a5205b45008929008204ec05f8541020201cc092826306fe025429b80070a9e18e431f8885051a25a450689f718aa045c4d084c9004e017a146c76904c60ca41968347069a0f3c260844e812b17942908551025638d4294816d140224a409d80bf0a820e4c092850d012a3154594811705361324187828d069a0b141bb8bfa851b15043b4826306fe0a341a3832912d227dc4d0802710f21d12146c44b09321d1204ac5e5025638d4294816d125204ec05f854102020e4c3b4837f051a0d341628095097a29f2146c5210aa204ac71a852902da280449485e5027602fc08085411422142c2868a27072604943b482630a4e0dfc260828d065a0f3c1948ae3068e) (ReplayFast.packedGroup 6 0x25428785510a421dac08a837f0a521b2449a898d0a820404039892304323db435b8a27051a294422988470c7618fc3cd4a51804e164c02a874f0e89289e35b8f6d179a28841f78083142b102c0e6498d8a1e1574791828b0a1a24e24b3ca2100ee008249ace810d923c8c2ae85510d6e24e408080731246259c5e689351441259e03981010a821b241bf876b051a263431c863f08a6009c2c9874f12ce1eb457183bb06ea0a441d6496787820eb41498279022e1d14466845688a700a40918263133e26844fa89f712ce24641968329013a028c1e783470586114a4c6c1010a821dbc4c686850ea21a2c4338d9d18aa2bba4c6c645108e1e6e3f6879a851b00a40918263039e07cc04d834b05191e6e3cd88470ce2365249ac08300420efc01e83ad052609e43f282c105d60f9234cc0730135045614583091c6a0644791855d0a16143474080950a1e154429085290d9224e42a0810100e604544918219030a00645e689bf09f618fc49a891913ee26840138698926b00a404e80a305860f642608450924700a42a081d51246026c4d085df93ee246208ac0290202150436481230ed6098c1c186b7022a263400c8bcd137e13ec31c863f0bbe1f9c3d68347065225a44b789f71376268449a85910bd6051a2efc101142a177c66d8ab1167a1e74594825903b611522efc5df19c62cfc3ce813d190528566758b4119b21e7409e8c84931b06141268249156a2acc2ef8ab0822b040408c8115040e296a49cc2090d922f343fd4209806e1b24104469984323db45c3428b861238d40c8850b0a1a3a0404a85210ece1aec3f585a305161a6402085ad024217d44d789b113ea27dc49c89db02ca058443e87950f1e0dfc1c3820106a220b41eb84c10e07015425346998a16025471a83090322168c3f58f230a1a3a044c68bfb0a521a6408085411b1a2c142a78c55165218fc6e58c330e0637324f9cea311e12636290850b0a1e025471a830903221aec14581310b461fac2ae850d1d0206140378699020227cc2938a508d33148428780951c6a0c240c886bb051604c43fd44bb9ce23a42145c5a30fd61d9c1318123069e123c4ec89db13ea27dc4b389b1065624141e7837f070a0e0c1458219092e17e43388c88892f128c3a084a686130644791850f0612125c25d8e3d0076383c320854e892f0c2471a81911e46142c2868e81012a154434c84970a8204042948e3d0076153c3208639131a001c2d683bf07620a4c08b8a15182d023e0928263011e05524c6c101024e05540c383710ce604640ec8a4c892f0c24791855d0a1a143c24b49238ce6263234cc3091c6a0644791850b0a1a3a0404a850f0d32150408089230b5a0c846648ab30a9e01b462a8b290c7e3384601870319c9248e0808127030e19cc08c8e3d0076153c3dbc6410c7229340aa87af83b20dc234ccf230aba125e01986c904123b2c0948c1c861338d40c88f230aba142c2868e81012a14843f5852906121504080849706fe2fec47181870b5a1ebc6c78b0b0a9e18e462a81170c7e2dea24bc50f0a421544285850d1d02064471a80950ece1fac71e84971c5a257c18480730202149c294855d1832203c3db8bff1cf201042d689f51246033406582ed0402080c5c3867109221a645138dd0970f01542c2449783220c242a085210aa2142c2868e811c6a02543f585270a523c8c2ae850f092e0dfc5fd88e3170e16b41d787af1b1e0154644854f0c72056a5c3c50b0a1a3a042ae8e35012a1fac18481910a82154428785290a4e125c5fd818711c70404339811916221f04575449780e604044718383182a304a184c50f0976148428581911c6a02543f585270aba143c3fd8079024e16b41c28b8717f60ebc3d78f6d092601543c082bd092e0d341848ca8970f0e142d687eb170d1ebe3f587510ce220b43d78dd9194318ec3444c8f926e1152645c751109132061c38650988f030409a81c7068930d63b58385186931060e38226986b01e4091826306520cb41a583cf141911b6403805508d92d8e0eb8238947f0dc44248e6113531acc3d6490b8ec6375a37fc12504c605541a386ff02bd23fe17a838881a3040c068479f8c820552184c3af07760ec425e8279087610c425442ef85de032a172c3170df9084e08181bf8406032a0c8c50b0a1a3a0404a81910d8607d40df81231c6a0f84014821300820e142d68165127e14a44e988ff061204ec51242138a52142c287850d0aba3c8c0c881bf1c6a0f84740821312160dfc04a86c303ea1544290879f07220e8c29382e510a20ed42a3803d097e1d6c3ee42e5836200a4039810102461dac13186c3135228fc39384bf05ca14fc1a58c35065128fe080875918aa28fa4d4c84510a61fb43388689102e28fc0ed825316c51e7e285850f0a1a15747918191037e38d41f08e810202084c48586c303ea025435b89a513520efc1d68293022e1e7c4288547097e1cd43ac87ed10ce205c58f479f94421e7c51f8759097e13b40418020947f1fb43388689102e2c423cfc84510a61e7c338868906962a924d4c6c31881269614c82ab0759242e3618c4103090ed636189a8842714340c886c303ea14842a8850b1d0206fc71a83e1076a05c410943b5840200a40398101024608641da867303aa14fc11d895712b227ac4e98931134a24740a085970132)))) (q (q (ReplayFast.packedGroup 6 0x27ac4c489d313ca27444be8e13105638c4752837f1cd60d1c11687e7100e385e43387ba9c271eac7428347100e20c425984269c03150405181050325375e1da88510a8238841f380950da6156c2a88521008a16bc2828991132e27d44e9891712ee267c49f89ed1bae009c42380a31d9a3874082837f070e08041478b86908f1d8c1b2805d0076211c2a74dd78d921d8c701802903b60284038893d0ffe0b0435b83870dc62cf4742822d10560d640ab83351d4921461f3803710a204c4026485180ea0f9c3b186c901760ed404a86d30aa2148402285af0a0a26444cb89f513a625dc4e3893f13da2144236c9fd1d9a0e1c022807513fa0a3c1ef846d060214ca4fec0370ec6375c33c8e0f00c627f40f548518b5e011401b86c91c421d8c36984fb0a7e380c090893d070e05a459e8e85045a20ac1a38e310f8611ac23b841e876b0f9c3b183b50c6b0d7c31a43b587ce02542b1855b03221bb439f83b502623a7c70088510a6601a432448518262384c0e8883f10a218c2700c07d1c2d0ed62908551012a1b4c1f383b50ec61b0c0c8893d0dc61bb402285af070e14144cb89d3127e27b47668b3d0a6208b464183629beb13a402281211c0a141259ec7e7100e219c3de49ff8f861efc43288670fce1d643438cd69013180c439446d80c601b407843df82423caa1dac6c307ce1d8c1b2846d1c7a0644700805d076a383c11686ed108a0f7c0fd819b102d11b64a1803a87cf025436985630ab613a42a8852104c61dac40489ff024600a46fa85411cc211b41c18e110ffe0af416082cb086e10c41e783e7065a25a44fb8b3d132616a42804b3d8d9214bc3d587ad0d6a201c34589198dfa1d12236cec50a821dac13186d309d2088c147846d0b5214044c8899313ea27dc4cf8969004e015401584a91d120f3c7a5446d844607fc364846d01fa041405f84c1002e2cf42a784fa88db1504236899f134227d44fb899112321414005809c88db164c2c8874f0ea219ac2364ec584c61b4c27480451d8a141477bc3cf132627dc47b801300e23b1a6facef90a42154404a880913fe3bdc364802902461dac13186d30696076c730853f09f637d41c183d1144e0cb26fac28f012a1b4c2a88521002e01a405f8c83058204741e78df503253bde01481230ed6098c36984e9070a0114282899313ee23dc4b48013065201c41a58ef69df7085c0784ef99c223bde3ff81149cc300a409182630696076c70887ff057a0b0416183cf065625a44b689f713a6264c48e8e609dd325b4773c9d3123927fe04a85211c7a15447648e9f13fd3b3e082809e9d931b4c0928ec89d8f1ffc16048098ed6098c04a86d30ac6156c27485510a4201d436480371d8e048c77483831e860cb44b489f7132614042d4852f0a6213ec40480e51dcd202636984e904c6048c7a1876b07060cb44b489f7132614042d48ecf00ea2024776c7ff14252026364803704123a7c77280750ffe24e478f80f10dc616c41c4882110123a12774c6c9006e14842a880951d8e3b3c03a828f017e13ec773c0b105793b9635a8967979a259a771c6e305053b1e29080950aa23aac01b86c90da604941c280451d523b1a770c6730be13b760228ecc9db71ffc15e40bf9d3e088c05f4ecf82461b4c764c385008a16bc763cf4f0a093b163b582630da604941c2804511ea0cb2761c20d1d893afe101816292e321e44b84d0d8246343275cc91f0e51399e0398e669d4f1dac2d783850f853a961a08345068e0f3c2124ea38ec63a1273ccb21016d39d61f986309ce70dfc1a383409c9f201c72748739d3e21ca735c9951262141400680450282075c0c94e618a0a002c0504e4f8ec628063618a009c9704c40ac46358d8618d24e4c9f7139138be1cd83eb0689385e1f982c09c271d8c3618e098c1a3a12701c76306ca38063648df89bf700cc0aa4df98c1a08b26fbc933028d37d613184e90ed616a419585011cea25a26f8c303055d079e01981e69bb3247c5714dcd842e13941114d8f84d60dd22d0c1330b4134fe708828f1d4d34f613183d107020c92686c1d71c9d25c61d384d491eb25c447a850494a3048c5284d09842e3422685ccf90a65342607e80f099f31bcc36dc6db0d6d339e37c8ce580de14ca66fc34b03b600a40a04cdd885223aa66dc845100e239a66cc6770325335e42288e699930f340d64cbf87d23a42264c795069a132265cc131073232be1f48344995300dc0104ca58402129a651c30f022d320e70882f318330b3c15e48738446252a1f6c77b07da20ec4398828982f168c2fa4c1593ea2792609c2ab035916ce3b180090b660fac1a145b38ec600242d94c03868e1eb25fdc93701692dee16c82ba939b080c4e64b419c22275259fc6730bed1ec613187b106512cf634181f304c12b8e1478e129563086c05f4a5184c60d2c0eb8329144f23bc0a049ff824e19224c6c09903b60b6249ac7ed0ce23772491c2bd0f370c5408e450f9912397a286c96b1309142e31d8e8488a7211425f430982322b9a145c9ff09f5045616c82bc812b14341458191061204540908e35012a16b4285850d1d02010414582630ed60e140b28529127627dc4b48329068e0d2c09d86c90b5a06b41e68ce30fda0a3642487ac822b0a2c286811503231d8c262411585160c2471a81911e461574285850d1d02) (q (ReplayFast.packedGroup 6 0x3c6643a87449e2f1da41a689fc9e230b0c15e4f059c223b9614782c09dab04941c283289d931da41a688350f2d3b0e43a8ca70dc93a760918e9c9d4b257c4b981cf03d63a944cb84b10735180636f8885154218047344e07873638e24fec82f0f2127de36f877510fe1b9247ac125008a23d419549f58ffe39c416049eb87ea0d124f4c2070195273e02185af1d8526664cc89ce93b7257c0a58dfa93a70bb413b49bb870e1f0a31ac7290e4a0b0c4158424876b0e0c46b42e785ce1d8c78885510a4202541da80430da614144cd81e1066a01cc08080cd05da18d436482e70ec602ec1808ce48c970264325809a8c6b15442908095076a010c36986350a09265e2118427079e0d1c1a1463581d2267c4c985df076a0cd417387630a42154408086c91c0602ec31a85410b26164405187510cd6212440389968c6b0cd41738e0300521b241da80730c6a076c0c8809901361cc4325c2c30a7e1ca219ac0950c96339c04a864b05ce1b243b18037045a1adc376873f0a663c7c0318335015926261068e1c814f00dc01d890b12be37e4053802113fa05d24c0c989130125764c4895c802726ec009495b9376256a4ccc9bb13311ba64e986e891f727ac47d49b393d626ca498c9eb1261275e4f589e8931f27dc703497993ee276a4b1c9f712f124be4fb892e91e727d44794951931e2542481c9d712c5004e481801291f723ec00948f391e6004a13bc07904ed3ade7588ea69d531334753c51d012a1b42733c6b31dc913263b484c893fb27f470149cd81fe27323d8c1230f6138de2d68e36837300dc0dc44ab8a4612aa6aacd5511e12cf659e87f887bf0f7c111434986fe0d2217fc2ff0ffd392672481ea8fb7098c3ed4e1b906a386a444c7691111335e0228cd68c6b1d8c31a4e2f8da63a9a69ec1251a79156601c855898230d3c60848fd820623f24dec03713790cf6098833c812313a404848af9c7a3aa20abc3bb02ad0d76457835c8ef315bc3bc4e1d808a3872195c2630655142627485088a0f13a42834e0f80863ada281c4e90a050c9613183248653098c194432784c60c9a196c26306592a864b98aa09c07380c5254e09826a38ba494c6df12511016019840489fb13f404a4cb1870232c26fcce3d1c1d375e71e85248b833ac42e04c8b87aa3a02550c6df07363b12506ce71132301e450648f785f60bd4157464b85ce1d8c364852f0a62192c403822d06b207d4371873f0711192e04a83b507c20b9c01b86c909f614dc2b286210ec60824325885f1c11192e3b1835f1bf1123633b84b904850b9e04a83b5008613a42a885210d92192c173848d12d200ec73388f713ee264c28185050b521b3c550496999b60252246c6c9108e0b9c3258095076a15442908e431322264c4fa89f7133e25a44a7853f0a6e009c2b286570cc61234785884919ce265e47388eb0e9e135c0818592891b02541da894f0a6e159433186570a42390c4c889f5133e0b9c2a8864b0a7e009c6458ce711ce397c42489970ce6322426d8ec90919265e721899713a624fc4c889f5133e010c2c881031912136c66b848c99173b5404a42e78c9602541da804309d2154429082e70a82040466d803b1cce23dc47989f713ea264c4d089171c86164c0518c8b0b65336e29b85650c26153a173c6c9006e13ec29b85650cba198c173876d0dbe1fe437242e78d9200dc27d85370aca198c33286570a7e010c2a88e431322264c4cb89f513ee274c4cf8969127e0b9c4038cd7031a064c785810310923c143a788e699af04941c289958b5e0592173c7510b1e164c33b80fd05ce048c78581f104c2064c26083850ca1192e32583e688a71d64229464b99b602541da804309d2154429086d30ed614144c989f711ee25a43258e67007614fc29b80730aa2010c3698505132e274c4f6899513d6249c4c889f5133e1dac08080cd019616442c98f410aca19ac339874f108a198c02f8cd719121f9c1c1847f0f75192e36489430076375c429864a99b70ed404a852107ce0f84080804309d215447218991132627d44fb899f11ee399c01d853f0a6e16442c9874f0aca19ac3318cdb1e2b19dc54a4e6784c6048c7334f0f8eb2335a785c123069638063b582631c020ca26fdcdd31bf53c0e17882ae9aab35446a588ad1aa93bfe36f837f1d9a170c36b4efd8dbe22144364ecd8dbe0dfc1c08ec5910a1e0a735c6f70df939867b687809c971be440b4e1390ca22741dc440387a2100a700c32b0706100a6ebc26302460d2c7338e5d0655279603c82be876b0ed442a49218ff21db4116491d9c4221be418870e90ab1b2442348518dbe1ada423c6df1541210633885f68b671b243b687f91d091406442828f0e8911b61dd83aa87cf1b7c3be43b587ce1d8c1da835f1c960f9c3b186c901760ed41af80950da6158c2ad85510a4201142d78505132e274c49f89ed08da21bc2808ecd06fe0e1c1eb833e8a031b241af87630a0221543d5446d8b5e011403a820908da1406364835f0ec608b43d58601108216cc1c38b3c876b0ed41f380950da6156c27485510a42388442885411bae3a7c48e85a90a0226444fa8917133e009c423802903b6028c05080fd020a01c410b87ff01e124761f38dd7076a214436480950aa21484701880903b600a409885411c421d8c3698e01122e246c490891d13ea) (ReplayFast.packedGroup 6 0xb1476086c10d9a068435982af076623dc6238fab16d53f7e25583d50a36006c02b804b1f0a395c36086cd1e3623dc3a3831705793f661ea851b1d62005428b86b30ee61754309861f0a9e13da7eac6c307aa07d27e9c4cd09953f461cc834497031fac3b38343068a0d1c1bf879517023aea7e7cf3b122d22de3a787590fd220bc43384b3116e1ef27e6c5191d7512ae2558fcb8296257c76086b302b13f2617682c09f8f052c4af897302b13f1654a8faf840a058a6acc7430e8e2194176848a901f0e644074997840a12d424244ab9496265c7d9883512be12ac6ac83a11c7a3e5c71c83f5138a3d525b8c4b1044e081c5d08faf16e13d5629185531ad539ce71e84f49ab312ac4cb80c51f6620d44b985230a8235647e086df0d6e1fbc43186c11eaa36026acc8350b56358c6ac8d6b1ce618fc4304fc18aa61b7c7dfc8751e89265e2558fbb018a257c71e8ec109ea1ae4780853f106a2a540ec82c512e612c44cb897d1dce3f8c04f870f01fe1d3c597c6df1ec92c8e1028b23165e07e40704fbd841a03227ddc39b07d238e27dac2ed036d3ec636f8885051e1d32255c4ab14953ebe18984dc98430b3c48844ab8956061c7d780c509563ec47d982c503320404291855315aa2ca46104fb39c7a3b4a7d8cfaf008a146436985230a0e24f4745838713da3aea7d7c4ab15293eae18b874696ab1fa44328b549f530fa47d3cf6d05812e064bc89e689571b4c062895f09562e0428c8e3d1f2e01cc02180ff1f4e081c7d24fa79c7a3eac65c4f999cc6278a7cbce9f0c913d767ae897e97030634255c0450b5e12ac5c0480b8a7e13d2255c6d30a46202c2554b81818a3e647cb80ff04063e9c1c384b103f22e0452d8319034213727d3c95f1d821acc6574f97927a0e1c7cc85af018a0764369895f1d821ac435986cd1e020d040ff83471c221ffc7cb82bd1e960baa7ccc5af008a1b4c0628f9900e603fc1018fa58aa63e8e2848f0701953e862ef80989f3b21942424f9b93de3bac0b14f9986fe16bc02280c503b21b4c49e84b1040a058c49f8f7d1d16254c28385090ade08f27cbc7670fd220bc25c87bf084e26044f84f9584fe015c28d4f918d961afc47b4f8f874206ca7c6c8350f1d202e4d780e90a0d14662d48518845f170c4b841f9845e188c0fc435786ae0d8415746fb90161bea7c5c6bd0eae1bea7c4c98113a13e164b9895f06ae20cc1a04f83904218ec42e4f81899a16fc28b4f7f90ba2e827bdc6df0eb221d43a14f7990ca1d327bac7591ee701543a14f71927e3dbe7458508940f3a3428348b7916e275c50346278c42189c2ed4f69870e058a431c8630c32216a7b2c7ff0e8d3d8e7238bf89ec30a3c7a6c05516a930c61038240940b16a40c640c58066031401f867900ea010c28d86b109f114662d385ad1d6214622b9c20d177503166188a0507aa146c02b804b0a2e03144b9854b149600cc27a84f913b63a9441a8f1b1eb621fc43a87cb138a1fbc3388e771bc5031652587eb07aa146c75880570096145c2a5803309ea13e44ed86b30d8220d475288151e363d6c2a285d50c4e27146c08dc30ae615bc58e80c51bc53a964af8357077e0d02502ca0518623d3429185530a96292c019895f09ea13e44ed8ea50a921ac435988351ad6218c40e88210e860d1446a83a10fd635a27aac95f10320f041ab83409e9b16ac29185531ac639cc752c54b149600cc4ed89c5106a35aa739c6210c4e174a618ca050a96292c0198ec109ea276c3608549152a068473985531862063479781030d661ac41018ea51e9a329c761875f154216ec26e84b1045e2e5a7a6c83510c61bf418e8afa9d4b080c0d38bbf110608bc4424e7383423b0436686c10d62146c025805711ee0e22618ca05152a063436985530b5e14244cd81e112922514109800f139d281603a8679009e011c202895f0bba292c2a586bb006630c47528ec109ea276c35886b30a7e20d47108a050da616bc7aa899313ce141c2b8870f1396101c73987e91e96068478d4f4b8ebe0bcc3a34e738ece1efc7398790940b276c36686c10d661ac403a8679009e011c7a68f2f123a27245028a950cee12e40d088bb1e362194179874c9d4b10144af85dd149616ac75286d31e96148c2834ea593b6152c7108a4b106a101429186df12be17742d580750cf2013c02386bb006613d427c853f1e5e1c3c4e389cb13a203a420389810a0e3a943508e2302aa1fbc1e288751e363d6e3a683110e853cbe3a7875110ea069a618c40512be17745258c310b563cbc36985091e973a2c4f68945070e3aea797c95f080a30c42a5803312e61b7c2918f4b1e5d152e4a1854a9e97292c41a8f4a986301d433c8047080a257c2ee8a4b00663b041f084f50d721ac435986c10d9a14fc2a489db106a38846188f4d0da616bc28489931eab27247a9c70f0ffe3d463a787469e9b329c43a87830e9a0bcc1c74c31906a1d444318dbf18620c5c3894f4b9ad6271440e8f458ffe1d327a1c769069a3cfe201832a9cbb397419545018dbe1402250c10509413ce67088f359ce227024fac07113e93cc63698e289e5f052c0ac4f2d841a064a4f4c07301fe27a20dfc07301fe06fa795c38b1d220d141ab86b5055e0be41608f2980360a0a792c0ff044e081c5314f2180360b0278ec6df055e23dc1d48e830505))) (q (ReplayFast.packedGroup 6 0x42561c0890f21273bd44825087874225cc0989086a12325b448241598ec60562847c8070c1d423616c872ca11718f411850898f1a1c12843ce710689421683080f49eb304847ac508386fe0e0c83e50818a7e150401b84f6a0ff080407d40f39c2203ca0bec0750bba05f4079415986be056283ec13106be0d0283dcfdd120941e601b84f89f273e4c48b50778a8618c27e8c3d71fa141d67738098a0bf00a482f809aa0e71b2427c5071802a005c07d505387360f5c829506f8a9213d2836c14120d70d1c116506987ae0d7c833c7630685419635886c120c71bf43a35061802a13e282fc1431262246a82ecee720b7027c29f84f2a0b3335c49e5057802a005c079505580524134250505392e60d12828c3d712e60cfa827c3d70732128a826cf01209714fc27b50498fd21d9c3dc50478b52064a822c76b1c5e3f5c76a504386be1d8c3d550418d863a1251eca3d028140fe2748121008a1ba281ec3d706be0cfa81dc01709f13f460988fd0a07301d459080f289c3138415184e2a06f0ef426e5035851e03da7fbc12500823fda819c7590e8540c675882109f970e147e54a158ce6061a10fc083043e0fbc50a502f8a123a343dc48bd8c961d3c45e4e8f9d1e14227e5c76b024a01142d78fcb065940b610d80f6a0573ba404f47898ed61e22814c071079e0f447d350078ed60104803501f8166292a781c1b705f23c0a772c43705793b1670883d91dc91eee1968fd70f7533f64cf85928f131f0c28cc9ed13ce3a2c77985188ceb1b7c1d38ec489df3a7c1d384ee8a330cb40068506818b0104092900f109a1302059c0b31f66031428c8ec10d6219d40c6834d024a1e2480e83d1070234f44b78fdd1dd625dc328901d0ffe38843a6808d10e91e263b486d30b5e3b544b68ef31d16279c0488e2f10ca1d342a987fe8ceb14640c68e3d0a3213d476086c101663ecc06286750f1233f2511c4b504711e2680e83810a7e1acc35885531e5e1e242d38ec31ef21c4c18e829305460a9451182f5071204045574f79905a1d0c6df887f1eab18fc42c47898702011409286bb0ed2403c49f893b1d163f8c779850906521a7c382882d0f121e346538da899fb1ac470887ff120e1d343a3871310e919d602286b10ed21b4c2d790290cea2b562a985088ceb16bc022899b1d1625244f6900f1c5e3db47bc45199c7a02cc7d980c50cea2b547fd8519203a0f4441a85230aa63d5467e90019042271228cc835069a1aec3b485190fd61e444ec80e912c92b561a680450b562b5480e83d11a7a409c4b68fdd1c423a2c4bb808d20552b5636990008ceb38f433a81271ff62b5403c89371ba61fec483901701692b5633a8ffb15aa02ca4b2c0430a46154c28149078596241a33ac0b3018a1da409280450b5640a44b2901d0702403c49d8ef3065a0f3c4c880b3008a16ac06287692052259480e900f127e3a2c8158125070224ec779832d079e3df41068fb30cea007c80f502b9f82148c28146758d7619d280fc073050a011480f496581661b4c4b25029824a38443ff902305820e0467ac3cf1e1a0cb2059c3d50a363ac401f801d0036005428b85a7169e3ecc062876919ea3e046eb8ec1070a1b340479029069a409c7b68747057a0c5c17580b2a0530e148118dd3153a08341d780ff204307e408c8a5a99eb0f5428d8eb1007e006c00a85170b4e2d3c7d980c520420d3441a90271eda3e9c80e874d07e21fac1c28055093227142488cf4a04f34f477a900ea04303141ea851b1d62049401f801b0a2e169c5a7876920460e048079021127624dc77982bf204b0f3c196502387b23e9a810cb4f00e603141ea851b1d62049401f801b0a2e169c3b48381041a403c49f893b050a3bcc19683cf203f0b0417684aa8ceb20b433a501d9eda06da807c125201d19d63f7895313b2388c0e78a9d040603fc33a823aa0370bb43c04eaf824a3aba27fc835069a049435d8769138e272c7e68fdd080e34f427f87909f9b20d41a686bb0ed2271c4e58fdd080e0ca43c8837f0fce13e4359878292cb1464062812500820e144b28fcca03304944e7500784c6049480350178092046c0c34ad58a4604042a98ad50232061a80ac3d918192d561a68769024a0cac7ee8ef312ee279c80a86d30b5e0e147178b550f7d40567bd808d036d404e00a8ed29fef08347fb5011824e3ac4765500f841a0e040b44fe9823e049c1c0832c890f3fa4243500d9d3e3844805c28f044603ea804c0450b56141a803ced5200b004c4b7500391e6245a800c7690a321fac76a83851de6279c3df4fff8a4613427fdc1271c7a3e5a7fbc1691fe73bd41964ff187b20aea0dcc1b90d6d073610a81cc9fdf16bc0484fed8d621d327f5c0550e913f9e0158fe482db1aec0b64fe5994e23aa7f0c5a702d105b6416816c9de33bc44b74fdf8cd617c27ecc1cf013d3f2e4b68e8b0a0d385e3f48e169f57266c0f080cc9f370c6408e40c5818a292a542c983090116e602886488957040406440c59f6612ac06283d5169e145c28d85a70036012c02b8eb11f5208347ef83870b721fac7d58f9b0f7a21943a68f5b150a3f6435b4a8590ca0b1436086cd034e040462a88f705d62a141e08a769f57257c0a58e711d220efc1d945b989560f5428d8eb100363ea47ef8387169e083402b804b0a2e3ecc06285b91f96) (q (ReplayFast.packedGroup 6 0xae248ec75112393d4e74f900a9e973b0c43a85a7208a1e0a797c5a71dab1b7c7614a2782420d2c5134e7f8d9242025aac6c920f12d3633085d4811708f4364808b20f12d2e1a583d108392656022838713292cd618a82ea81bb048c1a583d10655022e06e808b047a38443ff82bd166a03d400a9072966b0c54175826f04da13e2591c64103f9294e3b58ed486eb03f4082902c81bb022c80f80dd06ea076c0eb828c86eb037474f8b23047a022c80f8e1119061ffc45e82bd147a426c07a82d514a607dc08e83e7026205ec154834b07060dd459a4a3d8ffe09da06ec23d0d86037470887ff21090376045854b03fe407c0ed8b4f008a0484591823d0d8603f43ff80dd07ce0e1c2d784f920e2080451e8169096624fc2298ee70a7e027a246c1d70919294e08e80650c9128f6123824f04a22d1c5a5856f169922de3388cd881bb407c0908c831c22022c2a581db005208f436181050962081445b8a5304720d2c17680dd12ae1d8c415893114792c8e2a5823d0d863844641828f14a6086c8534a5389f200548524a4182620d0245bc12103b6428206ecc8303b607dc08280dd14a62904270884481bb047406e82a90062192426e8b23026108f645b808b047a407c1a88e7f00ea00dc5908b551c42293c7a9808d1e5e168c27c86b10d821b347a581a503460abc47b804f01e93cbe80f823d1cfe2c84146808b116e20d435d8b55149e38841a88f53011a2d3c02281210ffe03dc1008f2f138e272c7be84071c3a05843cc8687215b169c81ac7e70c1d3cbe11e8e7f164200dc80f808b06a222dc41a86bb051a04845aa8a4f00ea38847a98425039e02dc29f808d0ffe03dc1008b4f008a3cbc38787970e9e27643a48f7d10ea3bb40b04f53811622dc73f80371c421aec41a897d1fc613d427c853f0d623d4a797c6bb0d4e1d9c71887071e5e4202815c42508b6109a5aacb2116a939fe45b86bb011620d411e901f06a200a40ed8541058a293c21288bd12f625f409089311dce3f8c0a480a30e1e168c07e87510af21a1c73f4f499202278a5aac21b206922de815823d0116407c7808b4f149e07fc3ff88bd024201145aa821d19661d9c7768387116e1d2427c886520e21f0c1008f48a157148c0c941c1838207f2513ca271a7942a61e1837ca057152c0459099203e076c11e821b06a24034147893d1e0a048407b90710ed20f3c07e904d20560caa853c4f9051e41c284cc2c315c53d664988144847b022c7ac84b1047a407c0eb8351213220d4710842712ee25f47ee8ee71682425c0918f42a13308f474f854b213204c47088c830ffe1924852c0f500620472851c0991eba107284cc08b203e3d6411e8e9f21321b7c5048f45213620942d84f59847a4032528c6730be508f65288b4f203e022c0eb8351214620d4710893d09620814213897712fe3df44ad87fd1eb2387411e89730dbe169c33b8ec29fd71d3c3a88feaa147407c090808b03ae152c49e90a1805212c41028141125e2554082823894a32d3c80f808b06a21da47638a512039427e21282db06553d9e1e2837894a316bc0908ed5070a25bc5288eeb1ecd42762d38ec2a08b0dfc0b4503f824201144794f59808a3d627a4cf4902d13bb62d790469c2f1d9c70b8387032530fe03a8eec967b3f74195408b8116416a59cc867108f1fb43de421d9e022582045c21d011601d401b81f116422fea146ce9f042e40e2045c08b0d92211c0458ec5203e08745a788bd149e048c7df8ef313ce25bc77583830d923b742d78e2f1c221ffc5048b3d10ce0af4218828c81173b1480f821d169e022c45ece9f042e426a21acf011179022e3b48a4f02460d3c195896f1dd625b47f1802904c640fc70887ff14120af421882c305b210d421b86bb187e1b7c7a2874710ea1d3c416870f01162ce261fc381008a16bc1d7904502d211fc61f421d843a416a837c03720dd425e09885dca0b739c450449f583aa00a42d18142843b27d4364821d20f141561e484e4843b27d4762901f20aa087282bc0fd20b541563648a4f02462d0448b8fdd108e3efe3b58383065927d680f8ec5169e3b1c1a787690246293c195896d1dce08744fa86df168241e43598f2f0fb63efa7c5c5c31d853b3e2d181468fb70d3c3b4812306563f7450189d90d7612d433b882d0fb61e4445d85a30fce21942e186e49d8f011484a4b4183aa07fc2a08ece949f0f3c504ce111d8d27d610e8b4f1d8a407c1c1890512da25bc7738eeb0ffa38443ff8e9f01ea0af407e82c3126e0754286c541013d0876780821d10a6410c10e83e71e023b1428688bd8eb23a52286c3830ed6407c0918f010a9612d443384f9002e415c4ea8201090a0b7e286832c843b152c082901f03aa3c045a78ec5212e2d044b089f5117a319c3ac89090e4a0b7c2a38a09043a021c7698031023a291c527857114852826780854b20ae13e24fcc6d91f1522f62a58105203e07540148f01096a19dc3f4886713f2080411f895912b63b9c50488bc93f3152c082901f03aa415c4fc9054a0af00c482b9071061e04725a0d01f1d8a2d3c84b854b020a07540918769069e42647bd84b50cee4274100823f12a63f745a0832aa13b3a7c84dce110ffe03ea84cc54b020a07547808383120a25b427984f91dce14fc00b809f05863b6a84bcf01008a425427c80171e69) (ReplayFast.packedGroup 6 0xdc00e811f003e0e4c0e9852109f61b243d48139026a06f471a80950d621b4471690c10be22c8481c8245016d17c65b1820d13ba3df44d785f50be21fac2e480c1175e15a45dc46d7927e3a2c4b241bd806e06f427d86c119ca074a0dec7a9006e13ec36486b30d621ae41f081d30a420e4c00f811f037a24fc74582851fc61b5c3ed8835187d1f6e00f81d30a420f8401b84fb0f5206f449f8e8b023e0e4c35c86b10d661b241428fe30dae1f6c0228f7d12a6288c1618e21017202f40f880fd039e0814476823b122615d470cc5690e09244e022850312264272511c7070e1a1d442b585050a061b4c84e47db8ffe1f6a476c0b9017a03f459081cf14451b5e022820d0aa6437428285030d3e169c761882d0ea21c1c16180b917f223b20dec139037a2832185c1f11cf106f60e985310f5204e401b84fb0d821b3435986b10a420e4c08f81bd079e293c2a990dd1e3e0c2c47b833f100a0f0c36b87830bf621d43a087371a6d06f60e9852107c200dc27d86b90f5201143648835003a007c68781391c5a1ac40de8e2103ce10944bb897d01d23f8c3ff87db215e1c1c2b5874f0ea214143a286d310e91f6e02286b30d621a7c2838505057a169c2d78551059a419476141e7839e075c73c41bd803a007c01b84fb0d92343c0e981390f521acc35886b907c214841c9811f21ba0834022801f03ce264c4b181bd194e3d2a0f3c553106a007c28285030d3e1a842d38ec30ea206f44bd897d080e3f8c3c887070fce0b0c36b8339057d06f62598835011a10840e78e1882731ea401b84fb0d921acc35886b907c2074c2908393003e047c00e83810ed2167c4b78fdd1de63bac4bb89d9130604e402281bd0fb6437c68788350f221f9c76381e7041a437480785a71d861b94781c4b31f39079e0f38e210962107a763c83521be3b1c7818b211c4202dc0e784249e070e0432847db9e063b1c0f887da9e07374c3ed41bd8272047c1c9803709f61b243d483810b3e25bc7758edd037904e608f8393006e13ec36487a90702167c4b78eeb03a638d409c81bc8b3f1da478141bd803a1ea45b18393023e27747d781e68273007401b84fb0d62074c04a86d10b3e38d436483930f520e041f0801f069e430409c86af037a1f6e49b80bc8f5300dc27d86c90d621ae40e983930262049c3b4834f0fb6170404a90bd21821ea43f587dd9fba27643ca47db806e13ec364812702620d3c3b483e103a614841c9811f21be0cac4b6896f1fba3a2c380897721c2073c87187db03e220d421084250966388472187dc8fb71da41a790df06563f744bb896d1d161f6c72190e51c4212c45a547db8d661ac43ed50e59c8630fa871c1cf006e13ec364834f21820512870c11f026200dc27d86c90ed2049c1a7839321be0cac7ee897712da1b041f081d3003e02f405b806d05863a2c86f834f0a4214cc49b808d106a1f7420f8e4309622c823edc7dd0ea21f6a86fc3cf07a2264286ec9cf1e8e390a86dc6df0dad42a613590a8922701141c389130b5e05a47a38e28a1b318b42b250d78386199406050d58d9e40241ea50d3812a42f2868c76b070616a436980430aa6390c747899308ee3bcc7df45258b96431a06ec76b0706037429250cf80da046c15385329f1724143b4834f08de0caa781c8d70a4b14941964b638b4e16b42d58ea893bb0834020816092572f4c5d8857b174d1f7635986b11f1514961e78990898f12c45b14393806e13d449584c71e061b7c44286b303660e9401b801f0fba0e4c0378f1a898f131c2928045006e16bc36981d30a42141c4c989dd1de6007c08f90231e863ea27dbc0e901223db47db4f039e06180c0e94f038b3e149426385d70ba6197480e4e01910a221c2ea49358ea21bf449a4525806e380429247dd85e21f743a24e01803a431c2cf83d507c2131c01b84f509f6025429485270d9a38042ea88871eda3fb2700c6b3110a3c0c7ad81a70dfa3802866c6bb1d923c4c7a150cb98ce00ac22650c9870a1dac3df433589ea13ec04a806f0d8214ca0d5c3351cfd06a60d482a9035539761228249016d38061c9887910021e0a3eec317063a02e2263c0370fba27721c8c391098e3a22673c34b1cb91f760b78ce703a6148400f801d006e432471a852f0a6213ec3668e0112da3a2c721828f017e042c3ee90ca9c03047c0988127069e3802865c5311dc63c9e0cb8f26a193049c098816f19ce074c00f801d006e43043f590c70b5243244c98979091e1aec1f050c98a424312863c3d51d4d43163698e431c5215447a950c38f2e3b24415882d005601544754f3f86963cfa673c03719ce13d2860c5a313b919361d3864c99cf0e9c00e8ea90c9a339c30650bf8a923e1c3184e81899a3a021e9c3d31a513f4e3b68fd2a17b13342e78eb10da139be0398e6e96f739c45bd50bb93aa3fda7d0cfa1132542e63b18cb8a16f098c091898ea16b247c4f250b385d2193a704c9731c1142c61a88140a15f1ae436488350e19419e1f49066a14f01cc014804103aa03fc85381bea14b010485281be839b07940e650a79f9e026a852c92703ba21f2657c37f070a32ba4e0c3d91381428604e8f5f0e1142162d19072a1030f141be5067868e0d4483345b58b6a18c2822c1f117f701e45fd469d8d361a74479502d819a23ec4934ecf82423b3a805c2ed07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0bc817309b20a241408415170e0a0c40a87af04c219bc01b803d02020abc3db875f04491ede5468a5708c62a223d7c8cd11c21d22337c6c90f5d1056364866f082a1ebc1304415919a1052337c3cd00de1be433747af937e1e160108083010a3072337c03d11ed175e1a5832a8b9f00a40ed81010135166e01e82748ae70f3c59e411f8d921eac51085390041029e08f80a7030d0ede1a38a5306c9053630f86250ba9029e03780a6826b0edc2eb40a7826a1b2405386f90c1a017c29985110ae6053401d85d50c2a18943b8854f099515ce09a803b0c1a017c28880a70df2136414485210c26187c330865f0a9e15cc07e810101e512561a18279076612522b9c5730ce240ca02ec76300b915ce01d853f0fce17dc4da82f71f72166208fc60d0b363fec05381350c1a0a2402f87e70a42047c2b987631d4a01bc0d7411f8232047c2e586550371047e37c8e3d0ce6041408c81270b9e00ec26c8231079a05cc0dc851121a6392c08f45cf8f6e00ea209c7af1499047e08c81050ce608c45358021040e14e42a78f74814f04d437c860d1c7a017c26c82890fce148408f806f0a6614440538413202215ce59f8125008226bc7be884c88271b2480880ad025a05342ea8661213506e62a98412823f01bc37c860d00be136471e80ad12be049c096811f03d604d414485330a221b240a685d506421dac33090390082059449d8f7d1de626bc1968403144505363e386b6826b183409a83cd00de1be440a805f0a66206446f87cb0f8e144414481a70d6d04d61e6806f0c1a1be440a805f0a66173c0d787cb0fa21f1c2e48511103238f426c8289029a092409a8f7b1e8a40740808541188e03041c0861b02523954556414d829a04d61e6806f0c1a1be440a805f0a660a2426c85c90a2238f471d80ad025204d40dc441591c21d0a0a6c3cd00de183437c881500be14cc2e781af0f961f443e388190512105426d85590ae609840a681510cde1f841788e888ab30c741878748882b0f34037860d0df2205402f85330b9e06bc3e587d10f8e144440c8e3d09b2156420a8259022e1e144af8e2d0682035c14183568f0b0e041478e88882b15cc20a8261029a05443f084a71d120adc0104415991223641fc8381082915661e6806f0c1a1be440a805f0a66173c0d787d10f8e144440c84d9051215642b9866f04c2322446c878512be0d0420ac361082a1ada3c2c76907a23fdc079466f829a05441a0834d190a31fc2bb8a9a8ae7135c54e82608ab30f3403781170df220543e887c70a66144426c85591e361ada2acc3030505155e35d8f8c826b13ac09a453d810a14f226cc51300c614ca24dcf010e49105e08085b8882b13ac7808541106a0b141758c2a882719cc0818af48513183437c828886db01cc01490b680bf183437c805f0513339404a405f80be183437c806f0a660f341ea8281102e206451642819196237c3a141ad9c4e1bf202fc60d0df2339430684d90cde19c433986f9012a104c1e6805f102a1b241b68d31035a232446a8db31b62155c57985831b0a0a2420b8411082a2d6464c8c2f05020c5c38d826b05d50a2640d8837208627ec3b5849b0512119422f90c719163fdc7584557903609241298bbb16b211ac20b88370512126c4fd41ad8df2183403783cd102a02543398dad0b0216346c28af309da094c6458c6d035a0c840208df9199e1dac04783b1003a1b9c753436d84b223847d5405f8826025430684d90ce219cc8698e8100be092c2b98c8880bf3aa402b803f003a006c00a83cd0c1a01bc86981ad099a3a0426c86710fea1be420980950ce634c42ac836d1b5a1634579824904a62eec0aa820d10f239a402f8769011e18fc1bf85571d12129c61d8f4b08650db66d283cd119223546d98db10f1a1e1464c815116b2105c1b6814b055e023c18b831108ca402c63045599b0a13ec2c08f1b0ebe36b2209c4d90aea15dc04a860d0ce219cc37c806f079a373c0c38ce1218e0f5402b841316121d7c46a8759055e2c3457f85590fea0c8476c8ab307621d8a2acc8350f1a0db45514413803a183426c8673030e1be471e806f079a15a42ba867104b209241298413179608347b94413863a23543ac8c551e360abc2ac9025106a350c6c88b5f082602c461b502586e60552670c187079a01447408ea7102a1ac435a86e706423b640868253055e37e41b983b10f5623546704ed986422c2455988d5076201761b2805c9b9f183403783cd035a31b675890c689b3183437c87e70a4201bc1e685f70a6626bc04a8fdd191636ac86384d900ae3ac40d681af1b9e0404583824918d9373e00e81eb02aa373c58381111e360abc1ab83730ab204947a14dcf81fa15e476c8dcf062e409284ec2e7051941961c088d698db30ec5e480c718d9409613582ae9f5736b42c68af29d8f3db47634d439a861d6446a88351a893e763e286b69e9721841f041fd83fa38f2763c3e9094939e678086b69cab02b40108bb98a72153a5d7c6cf0d6d288e1b881251496148436489dd0bee2cfc3388e5509ae21243b59025089d27763f387ad045a21243f6876c9227169c2d490c691df173c75448ed91de05123edc1350ff51ea64b2855300863eaa2f8c9b713c10e4e29382ae837b1b4c7474139806e008409ac037003a007c0e987a9027238b40de8e350352) (q (ReplayFast.packedGroup 6 0x3ecc5518ec10d661ac435c8e3d09ea14fc03d901f0a6e015433d8565051e1d143a78eab0fa2271c61f88351c421c3a3e8c07b00aa1f442ff8ec28fa332cc2d78fb689e3002435b84f100411eb64e980ce8cf3080c0c6466f994e08ba26cc1d9147d10fe71a8b54885b1d8c743407b80f610b442485b30d92410c3b58807147e048c1c187ad068e0ca44b78eeb12da3b9c1428e850cde19ec3438681087e10543fe8e9f1196112636480371cce3e1c27d443f961224342e0855313d2110a216c07b0d0e1a04335842d0c1212c4364880714962d5427981d703ee10fc045855b0a9e21141f38b330cde1eb40fa8d8f07060f0c1dd8b3a887f0414258855316122312216c07b0d0e38d420a84d914962d54081820703ae07dc08c8a3687c714dc279423f8c12022a076c8490a2102ce7798983090901ee07687f300f6182434380b31e02152c08281d5047e293c1a881ff083a41744be423f886a02ce07687f300f61a1c33580b301cb039461f412990e220f43bd83e31051039652781d706a220d4710841f12ee25fc7ee895b14b21f7c84b40b381da18243f9823d0ab602cc03d86870d0219ac08281d50a9e15040ff8b411dce256411f812911a603940fb842c81cb2d5c522847f01ca2cc2216c43f085a30b423b8c0882532d040ff854103aa04145a4808903ee112451140ed8c121fcc11e80b300f619ec34386811f662a8c71e8ec10d6203b433c874511be239446d8a85024e04a4102822b0fa12a1603a8021009a03ac10287d08cf301d411e855b169e219443a88710ece32cc7058021009a00fc1c385af1d1d03b603a82ed01da19e40108769149e09c47f481271de608145424b0d88561c9a46cc8e511ba2362521c105168e3e6c52149759f121c1a3f9c687040e040c059807b0cf61a043358b090fe623144ba80cf019601e4176800f04ee0af478f883505860b341e782fd07ea0fcc430822716e229c4154811a85fb0d3417e8f4292eb01ec343810312e9231610381d913d208fc14289588fe72c241038103118a1fcc4f44b09808601040684ab38082403a462c2070206110c3f9cf3b12a6090215cc207020609044a989571e7624c44f480cb0886003c00181d7216102ce30480b280f7182403d80b38aa2022c2a983d50bfe145a03dc2b900f602ca221c103040e20dc06740b38c12074a03dc2b9006e02cc15c86870962110c462883d11b618247c3807b034e13e2336c7f30b2901ee33d807b187e0ffe2b280d187aa170203dc67b0d0e1a041028121187e159402083d500f620dc84a80d10012249c01081dd0a2a057c1c3834881670ae434384b1088620f430480b307fe19b46fd8a79886626421ffc03309e90ae634384b10886319c46286090cf61a045598aa30a82041425884af15fe2c245868a7901c6039406c83ff0872112415c4a798a82291457784390892117c0ff8a78961b0414103811914c63c940dd8a4496130414045811915c12bfe082854f0c5a14dc043808b0232291a551c0b31c7a2a8c27a4ab38d0e12c42218c670c121a040ea80b315fe2a8e29b854e8b6b28243ff8ee488871a1c25884af0c1219ec340866b088616d411e855b15460414559854103fe153c511809f15ff393427a4a238a82245c7318fdd134e16543a78a2320b6293c1c18fbf120a04947fd4ab3896210d2551c66b0d0e19ec30484430b6a12c461f4a23994e21d44744a138ed2281e1a78a228b6b12c42578103040e16d441b80d1124e3cec4b58953126e284c503845094b31da486f8a2382460caa509c4b1095e39c4509834f068e374c22a4a13879e39c43b4832706560e043c6c123031916d61038103023216d411381bb0c5a159480f81d5148d16d653285650a6e298c2a0875911b1110e343866b07aa105426c8103040e170402085b5037e04644938f3b14e225ac0ee89530f1a29642218a0714b212c42578451146e0f3c0ea814b0ed20e041934443840e12c42218431146e29740ea845905ae04940a5478d8f1a299a2dac4150d0e081c08184b1095e19ac41b80d11e76254c2da8347191e281e0e7823a8b6b18243438415096220dc068892703ba25ac1ea80370b82182c2da887514a60e1c48689da8b6b3cec4cf8687020612bc33588e90e9e202c2ca407b803601ec03b85b5218d27ee2df8e8092eb3cec4a9866b1861238635886b30dc923662a1849a919b257c1ab834291972d0421a48c9840e040c2a980431c86266c0f080cf13d220de17680791425206e2a08a448fb71b4c02285af070e281c3e147d1973e2e643c38ba08ab3156408d47cb9e022cca3dbc2c3106a107a3d7c4b103ae2d2a337c6b11dad14461af87630f4d13661ea841503f2170220acb4f0bf6322a144c59d0ba21db202fc06f014e017c664860c8503029c02f860d00da33220b7c2011ed2086a079c975014d017e05389750c1a1be402f84d9051201bc1e6817302f205bc299851121a6392c079825b04b20a048068415061e2e1a20ac117006e1eba140c6f90a66434c72588150502105433781170f5f1f6c05280208cdf0c3c18e82250cde0e0c0c8466f989231142ba8c4a882b13b401b8c55022e2ca4112830f0e9223043958541189a310c2318b72850304347cb803d1be241c2079c6f90c1a017c0b984d9051203cc1e6860d0df201bc29990d31c96205402f85cb0a22) (ReplayFast.packedGroup 6 0x83400488670bae00a403984b303b618d448d89850912121417683cf05760b0c33cc101013118d601a8387041a04845848fc28baf048401a8b090bae08341c38fc3006a0e1c106800910ce261431a84b3106e122c86f8a0c8c6b122424282ed1cf917fe09085ff0c03148486e8e348bff0e1c00488670cd6152c5aa87e9105a17fc3a888b48bff04845018f7d0ca1175e01a80090c1217fc83783e116aa00dc83c84f50fd23e1c46586010cfa095412d85d70036431c2d785651b5d175e3a8853f16aa20b43f4876711a600dc2eb80b505861c3c4e584070f220d4409e82dd0e262d92300c2030d1e196c32b8bc08baf152c5aa88d30ece1fa4416878f13b23f742ddcc3512890fb636985af0a0d0f8e038902287bf0dfc1c08e98862312d42708f7e861b03fc10181d51fea21f2172c30d09c900d6304803485c308945fc81778dee0b9201ac009006a1d4436f8b090cd605dc46582e10a8201cc0808595133e268c4d08f3b139206fc0658683041a22140e88263024a0c441c8c7f90cfd0c462a087510d762a8c41680290e0a1aa447d42e182ee232c00480350ea21b7c5aa803720f213d41708f811ef20b1c38988831eb50b8683c86b3001200d45aa882d20de234c0bb86df0cae1a3c54a812105c222140e888e103661da41a787e706fe385419442e182ee41e432b800920de1a3c01a8b550ea208343058009105a27dc4708859049a1cd45ee4177806a00242dd85bf02ee0b1e2a987510dbe41bc5aa803720f220b427a86c11f0e15947bc86fd1eb60c5c188887f17f2216463441778b7e154c2d380090ea219ac2a081010b2a267c4d080e91392024434a869f0e0a20ac41685b2806b00d454a8177041a2c24004866b020612d430485ff0482232c4a98f3b021508be036855882ef00d4584866b02ee040c1108073045e3cec4cf8e3d1e023ecc27d853f0fe508be1018103042603242a88fb484433db413b4177952a00d636f8b09024200d433e8177110a07441318221045e181c71a83e109aa1b94274802900e60dfc3b686e9212108be780822f20c238920e6c3db039908be33e81d10a96040403980290442232c7808263161213a481682ed036e0f8c2b242219e0207441318b090bf616fc6ff83e109e613a42a9802300e604042a1902d0aca3ed20e8c8850dbe2a842fe8e6882ef1b7c584877d041a048410e83812126057a085c0cb019e01cc7b14035961200243358103040600d425a824112a63df4487887d06fe0e042d3897321b6181c3fc88cb057100d65848885006a15442a9807b9c6a3e0201ac203020600d40df87ac806b080c081866b124e3cec0ee895310fa243411d85a706fe075426a86070a95002603d81d10eb23bf40e8867900f601543438009020600d4091810b07aa034474b8f7504060e14176855113560b5a085c12304c62c24081875909d2042c0ea80291e0201cc801864a82171dac091875900aa042c4c98ef319ce2d142a5403580122c2434381d10cf201ec33d803501a20e644a2855302061d6402a81d500523c04039864b122e3cec737817705da3a247a688d90ac9042e72185210a9500d602a8b6d0aa616bc8528944801307443ac867900f6015433d86870d0210541478f610da6256c3a285510ab61ad401a83ed0012042c09080450b5e02444c9899b12c625240b283df06fe3a242568341095e00ac46e83cf068e075c1638b32821717fc43940359ec21544147805502461dac01a810b044620a41bf8e89095a00ac1e785d682171b4c2d78cd7020f3d1c04840359ec2154402a8759051e256c369896d1d1608847f7807500aa1d6414787450db21b8c4ad8223072202fc083810b05c20abc4848b33006a09d41bc884484433f744bb896d1dce04140ea8ec5141207fc1a583cf013e14fc31a41d18cf201ec02a867b0d0e1a042ff822f082a0a3c304808b0ab608843008e9f044621cc3b587df02660744097818506fe20a44b68ee716822d52414c12306520cb41a583cf005612a20e8c055144218c441c83f1105104ce09981d08fbf048c1a78ec51412075c7108835079e427a300ccb3011615442d780911336252482c4221845e1824045855b00f60a3c2ff80550cf61a0465386df1d8627dc28087770c62239411083ef095108be304883d045d0d26493896b0c0108be2ff8349119625fc79d8fdd16121a1c081867900f608bc10190a7019e2d5417687de845f17fc1a488cb12fe3cec5848687020619e403d868101a213a411781d5005201cc08c8e6f15fe05dc5078a4505da23cc0fb81230056413a117c07b0cf225fc1a480550cf600dc11788df20f213d40d38f8707fd08be7ee822f0c033db44a28f0b0f010d264bf8fdd01d217fc33c807b0a42181c71a8e4312521b7c3008971069224124bfc687020619ac4cf87f30d0e19e408189170d3219ac4cf85ff1196165403d874f20f201547b6895b8d621d12469c6bb16a9232e2a8855307aa145a3f9c5210fe638d234cc1d500521a6241ec53f0a82074a3fec5a71c52140c36980450b851fce2a985908fbf084c0df800f128a3d0c3c046798c1219e23e8c34714a519e671e807b00aa1a1c340866b1496407c27a8ec11f66154429f86b10d662a8c3e8841501a2040c58486791eda1d143a788df0b2a267c7be8f3b0426003c0af8945070a3bfa3e8c6811496))) (q (ReplayFast.packedGroup 6 0x16bc1c283ed045b3a343df40e58c1206945aa8035147a08b436f8303006a068c590807500121d44469882d006e08f434f80e50326086c44281d101e2049402782dd1c423f3438342dd806e07c405a82dd0905039611e8035011608b401b80090ea21b7c0d18b210cfa1a0c03a80e5077607c418580b505c60b7417e85b70bfa16822dbc9730f060e7c24142fd92e61b7c2ad887f017613c40278f1a847b00d417e80e5047a425a2d0c9730dca06cc401838e85fb00d41168009105a064c44281d1024a30fc54a8e2110c6100c1a58f4306f20bf47ee8cb717fa22644ec8888845b00d40458551164201d420a80090da60f844698b55045a02fc61f85af0122264c4e4883d12390c0e01a82f30606068c241cf1b20f10eee416869f0d2a293c710897508d908f601a8415008a039411689730dbe0024335823d0aa2168461f8483096620bc1dd886512ee26040748a0b0a12169c1f086e50ea21f9c45f45a18cae00243048559a0de1a3a241c035001230fc1dd84b3105e120a1ddc035149e00241dd846c890700243358981141622ec3a883e088db02341a88a94877700d471083e0847b00d4304823c845b00d420a80090da6219c3b3822d008a16bc3ed83871d1e0a2e2908551011508b601a909701cb03941458035149e08b43b48381024a0cb44b78eeb082a0114163cf0915290a2e01a822d149e1da41c08125065a3f744bb8009069e0f8461f8e2101190396116818d006a002433583e105160a3425a80e48517195c304800920de1212116c22d031a002401a8415149e08b414587f90eda1b7c1388045024a11b410283bb058e1a844c2832d132e25bc4328eeb1fc21b92236c22d15290eee0928035082a01140048a4f045a0a2c3fc876d0dbe09c410282c7130a265c43286e50b4e17ec0b4808b127e15447b742c7824a00d420a80451f850a2e0c68125058d08b60918035149e1054004828b1d3e013c16387f90eda2d5436485fb045a11b486d42c790ce3efc7eb8e2e8517048c01a8a4f082a002414582c710ce3efc01289f11c5e42745aa42c7806a2c8403a86df0eda1fe41638217051a170c52480f0858f1fe43b6803500ea2d5436485fb05ce08b486d80f507761782145c123006a293c20a8009096a0b1c02282050702243c145893b0eda1fe477983250d9241aa163c009096a048c01a8a4f00ea156410082c70706219c7df8ef31306120c5aa82ed05ce03ea163c2c70011156600484b5024600d4527828b058f1b7c2e1876d0ff21b9432c82090d1d0a2e1c18867016702cc7df41e3869e29620d6c1310b6e302a0d3cfc901a501de0918f3e806b00d40688553051600242ff80770326040408c81d5148e18f404386230d1d01de2ff8609006a03442a9800907c241bc5aa8751105a01dc081868f0c42196442c8dbf15f60c742ac82ad0df901de3048b5520de0f8401b85ff1c7600d40688553001219f40d390790d661b0403b85b70b41069e01a80d10c1217fc33e800907c241e45aa882d0ea2154c36082c70fd2069c40e8dbf1b861bf41518810834f1ac40d38f5b0df901de416875110b218c46df807703c606b22ffc0350012195c1ff8617090b1a3c0c9428b806a06320e6c39917fd00d600481cd006a375c71a901f0c72195c2424035839a00d458486d30b5e154c048899b01d207844cf828b0bfe2a52145ce3d0cd606fc08086830c0e1fcc29f828a8c0f3ecc5518a4a8bff080c2d786d31612154c08180911f46266c0078949139e25142ddc125070a05a2242c68f15290c361a389fd029507365848035090a16ec2ff802900e61d9435986b5001219ac27984f90a7e18e400a8019002e181c13188b5218e146c2d386551e460c342a78635144207341a582d9128107361c2802900e6294c803896d004a1a8c77389f113fe173c0e64635870a1fa41a78905200e009435189f12191181e31c85bb090a1ad401a80090ec61dec30390c70a3619542fe8f230a9e1fa47d48f3510ce1a2c417885d1bdd181e09080350d02266c4a489cf1f5117fe00485fb0c0e38d42d788b504c628cc3f487628b7700d42ff863512da16ea31ac035090a1acc5848e8b20f2182e29083ed1c69175e0e380c0890b182c2eb84850c6a246c3d686790d5a408a45ac02900e604842748e050d0119e6014807303b619e2356c7ad0c6a246c24285d7006a2c2400d801f002e021465788b5218e13a435648b5805201cc2fd8101013a20e62a0904c8d5b00a40398121001219ac36985af0d020c344c98e8b0cfa263c4f685530aca1ab43df8a2f0fd217ec83947ad8c6a249c24285d7005201cc01a8b0905861eb42748681132642dc080855307d20bfc15d47ad890a175c1ea82c3202a1adc1628f008c6b1214090803512d6251c7b686810c6a0b0c15d83cf07d21dac343c38506591a06369867f8b5e154c04846358bae0f5435b86b91e0200a403981211612002433f88fb0d5618d233fc02900121aa431ac073020215043a890a0890b00d41c3820d0bae00a403981211612121431a896b03ba273c0b485a70202431c00d867b057e0b0416182d905da15040648fcf013919ee1e78fbf1ce118d6106802900e600d458480090cd6246c49389570c6a19f408080cb019215442a982ed07aa1d34345882505760b0c16c8541013918d610684b501fe0902242c035070e) (q (ReplayFast.packedGroup 6 0x35e0c38a9502de17f4177809507aa0f744af8187152a05bc2fe87eb05de02541ea85ad014e0e1c24a8cd319c60d04289859d0e9a175433086551c7a2e346758021041a15dc06b8ab8892b061c54a816f0bfa0bbc04a83d503360ecc13c874c82df0bbc04a8187152a16b4053849500aa193c186818706422a542d681250ed614041968ff712de0144775816f2135193e0c38321152a16b40a7837102a60d941e8876b1fee16e224ac18706420bbc04a83d5152a16b40cd864f092914061e783d10bfd12564af836512161d8c24a85008c9f1dac327814f02a2054c047c08f00823d12327c187024a0254280864f065a25bc775816302ca080401f80412135193e1e785ff07a23db22ffca9d09ae21242274501812a0f543a643eb824a05940208a4e861b1d8c20c42ef952a14840cc81870da60fb4299899b1c6e1bb4360894910ca335c0fa85ad1d760dfc1c38c891d8d07b60cd8a95030e17fc17787eb0b5a18240f686d307da03a474589af13da17dc75d8f770cd619c41c388650eb23c0471e850f09f21be440a41ed8c12061c54a85ff05de16b43f583d50a0226bc60a8f3b03da0c343278551012a0fac1768e970bfb219402a83871c3d0fae0208e6f0a950c364d78c1507aa16b43f5867109220c341f580950aba35dc6b886890c2a17521f5c67907bb3db43a6430d935e305433c8491136225e42d687670fd6219444088871c3e1ee41bf838510261a544af830d07ba17f474886b30ee639041f5854720ed07b61ea85ad0fd615846458f010c9e19e4147874d03da380233cc5ad070e2ce2327cf7520660e1c43287bc8a030f542d687eb0bee19c43ac8f011c7a13e404a87430e8e3dd443283870f7a27bc7758ffd02c50fb602283ec85df061c1778045152a16ac2ff85230c9e087433c89af1406140449f8e8b09a215447bd87ef10811406092816502c20dfc1c08201110a0a3c2808e89170e1d3c25784c10fde19c441788be8cf3049402285ab01d23df426881650aa20e047d8464f85de2a540c385ab0bfe25944c98ef30c9e03f4080821d128604947a190b287f700cc106891f17f20fea327c2ef030e2a542d58965133607842a980450c9e0834085464f85de2a5429185ff0336066480e8efd018713f406142ef85de18262908fb285df17fc0cd8a9505de407404a85611dfa030e3ac87390eae1fbc33888191aee316412d824d15ba030c5d442ef85de18242ff876904390bbe0c3901f169e154410680410a9608740808073024a0e0417746098dbe17fc0cd8a95030e02547bd87ef0c121d343a186f70ce2206410e864f135e17dc2d38b6309aa015c1d5464f870204947be86510ffd18260c3821d024a0e04304801b00a218d64ea8ff30ca1182636f90c70fa639e22ffc3e703362a540c385ff12161d8c0c886e307663a1a2ffc6c30c120f542ff86b7075e0ec413c877104fa431c2ea8e010aba1d32304c04501f2335c7a383ec8bff0c842d686c307aa1adc3b8876f0bfe157404a85d501f233122ffc3d50ed616b480f85ff0c6a175432f90331c96182231ac3d51d4e322c00d90ba8c13219c3f68cf719c6197c34545ff8b5a3dd43f68e4b19c6175432a867119d517f6417878f1e2e1d9c55045fb80c601b407a45e1824615622dbce11156115664ea8fbe89c303f408089370c9d123635987250e52207c42e844087df010c066430787de0c1a242c43d085e0d0a20ac34706a20d3c82843bb920a06320ddc1231f15065602285af205d039611f8e8d1c5d00d63ff8e1101e9002601a84150376065411f899b1292335c0ca8009152a00d420a81bb01ca08fe2d780450da60fb4145809081cb04844cd8949132a24f2004c1bb006a10540ca85af008a1b4c0728009020a08fc2a886570a121a3c4cd863912ba0eec246905a8777182473942dd805204844c7410d842e3a7c36c873f081204340784195832a08fa16dc76b10ce293c3dd41958326195c004868f0c7a18e401a80e50c1206543ff8e11057a1e6c16e423f806a08fa0ddc1bb0dbe039401a80090776195c16d863b09090eee70887ff057a3a7c0458747117a03d418b82e380da047216dc2db006a38443ff82bd03761b7c17180e500120eec16a8c830b6e140425984df09c220bc2d944e187ce13842ac8c928b6f320c70887ff057a0b543ab81951e3915661be818c89c30d440c643bb906213843a283170dfa0a8417542db806a28241e78e110ffe0af40dd80e50012416c21883bb0b6a0b6c3b483031ff6271c1a78123167913862ad87350ea215046cd83118c72153a16dc76d0ff21e9a0ddc0e5006a002442a81bb024a1da416d83110702293c196896d1fc60c0c77c43bb9c220452188c2db006a3b1216dc85503761da409280e5006a00241a6882f03fe293c1958fdd12ee245421241d1869a293c69e82db011906ee42a80e5006a00240e88559105e12cc52781bb152a0d440ed842112fa3f8c1dd41bb896620bc10281d909c216dc31e81fb0c5e06ec18845b7905e2d4c7c18b428ab300d482d43bb843a0c0e3a881ff06050c2e36985af01223a3486443038a821aec416870e85fb1b4c13184e9008a04947e58ef707d90b8e0d282a90546039401a8009023a182404586570d1e18f431c82dd820a13d42798e4d10363c02072c0e5006a0024304808b0cae156211ec6d3008a) (ReplayFast.packedGroup 6 0x205458844d9820a136403e8a3f03b207ec52645158a02149c80f44d98c821364526451380661404093867315ea12ac02645018a26140206fc10515b2046406f45018a02025475888ef16f2292a289c6c11c7a025427c4501824e3ac4280850f9c7a0082280c673012a049c00b85010a1e040c5888119014a13d2287c04d01be04145884501802e02540938eb111de19cc3f687eb01f2140402680df020a2b62280c09502062b6408c80a51aba39fc22944ab9d6223bc33981030aa240c448983d5218e017c255806d02360c3c18e874689572c443f68179156a1ecc58a805502e6081c5354495a19e06e220bc207040a01321eec6d90d7a1ada1dbc2bb05d63c7a19ac0470c910c360258e24856f1ffc17d82f512e63e144af88f7061a0d5c01c82b70682008402c83a083371b7c3ac8f1883331bdc3a3414f802e00cc01c82eb0579009e54a81990336023c36f8027029e257c4b98e39025a381c1a1839f02960cd40b782a705ea07b41c482bb0fde12cc40c810116520c4c56741ed8dbe21d43af8744829f009c50483dd030e009c54a814f16c6006c7d38041024a0e041068651058224fc49d82ed050a3bcc2cf80730955053e0c3804107ba1da4013808f0dbe07b41db8381041a2acc7fb893f21be0a140398101019603242a882ed044a407c15d814f0e990fe637e8874876f061c047802700820f743b48125110a0edc1bf8165127e24ec1428ef306520d342608f6d095208040db8e610aa21d521dbcf6d076d0fae527815287bb023c42a43b7894a092c2564335804e2822186c9731c720e7c4664253869a12f46464027804e094c122c2e71495009e1298551048a009c1e7808f03da066454a81870d7620d477e8fbb0e9e13f40928769069a0cac4b68fdd05ee276476487910bda17ac41e858e85df134404a4253804e023c80e4245804e0f620bbd01f0dee1d0a056c84f11d5009e1e7808f152a061c01383df015a04940a981770ed20cb44b78eeb0ca2322c02885610b4e07be0b18201213505de0c38a95079e023c01383df015a054c36f876d06e205dc6458b4f0b4e07ae02f841882ef0494328893b1de63af41964153824a16ac0228165127e24ec7458ef3065a1a843b480f9201102b67388027879e023c36f819b152a061c01385a70b562d8c6458015003a00fc02b820d015a25cc4b0817702a60cbc86d81b30de21a320a9c187041a054c80f81ed09d605540f58253048a15040808a6282a7054c0f641778dbe0642056c6df024a0e041d5815f12760774779898511ae1db44948f030365009e1e7808f0dbe07b40cc8a95030e009c0f78177015909561628bf8815b25cc2a883cf04aa0bbc4b280ac85df083402089931336258c0f0894902c2058c007837f07f2032c069890b068e04045fc84610f6d02b636f83f307ea257c106855d1e46030471e8e65032227143188835179e2eac28a8335178e02b471686390bd20b1415a8b6e84ab342c04a41ef830e009c10683cf011e1b7c0f6819b03322a5480f80a702ee25cc1f98e5719f2064436688f707621d1c43a888309661bf43f780c106362e7a0bbc3811d7a3fda0b7cf1b1cad009e04786df03da1ffc70882bd004e407c7a28747029f05dc43a4027952a061c2a885610a460114281899b12923abc2b08551030e011454a85230a0603a44cf8993139207b471087ff011e066c0cc895f004e053c07587fa804f1b7c2a08027032221d472b86bb106a3eb44ad414f8ffe384415e8b21059a03c40278f1b12c104b64af876306ca0d0a047c18702de0e143b58125152a023c80f85510b5a07b452587eb06160f545a7855d0082059449d8ef312f2035c529832d069a0f3c0a7801d025a175428e414f953a07b452586bb152a053c71184d704a905be54a808f203e061c0f6895f14961d9c0b789e701ae07bc29181539e46054a12ac82b089d054e71e8153152907be0c38a9503da023c525876702de279c06b89ed1d1638f44af901f07da3c8c0a9c33502a605520b7c16f152a023c80f818714961fac2fe81ed14961aec71e895f0336066454a8335107a13e429b81530d621b343608155068e052c41a879113be3f8c47b87450e9e1c3c16182c517d505be4af8a95011e407c0c385ad03da1fb43388679029e27844db85f70a4603e42ae882d092238f419a84f91cda1acc6f188631c19054e320854f03d5053e54a86710aa207b40a985f7029e0bdc4da415383da2a5429180f91e461aec4168e3d1c4607ac0f7854f0669053e41e8026811f061c54a85ad03da1484053808f0fda19c42fb89af13623df47ee897901ae054c4af830d0d7620b43b38e23153a09544318de2811f14840c38a950b5a07b404789ed13de279c7458ee71dd63bcc1f680d7029e054e092876b070a0f720a7c95f1c7a05540f58541082e392206bc9791de60d1c1db8a530d761fac3b3814b106a1e42047c187152a066c0cc82ef07aa02540b785fd01ae053c0a88153011e0d8429383b191ee1d32047c767152a0f540c385ad070a023a06bc187152a05bc2fe87670fd607b435d82ef012a0f542d680a70a42035c1c290c90d3e0fac4d789c70bee17d41d883af19a6321c2b4857521110ec63358187070a2a543f581ed0d76066c64484950a1e23ac1d8874f10563864669449585f21d321f5c1251efa3f741eec3eb0659)))) (q (q (ReplayFast.packedGroup 6 0xffe34083a3872e024477180570036005414882930cca159429b82bd05d639721cbc0911dc6015c741801b05320a4c1cb82c107fa0e8c7d49023170e0fc43a886fd1062217c77e838519e10e8e0488ee300ae0e5c1fe801b05820af4741801d0dc60a54148820d074614ec2b286210c46198c1fb83ff0ba620d40c845d3971e2ddc23d8be28a77006c160801d0c5618b41fb83ff032220d45c78cb106fa009a1ffc86103ea1d8c3d0834087fb184c30b85648747083449b84310a82336c3f08b82873b15040d5439781223b8c02b85531d061b8c14a829105320a5c149868107621d1c10686fd11a22dd45cb846117090246048839707fa0ffc1d1839d07520a6414b8027032605e409185330a4616a48688ba287ff02440b843fd872e154c04883a3052e0a4c081811b040e0ff40b88a6487fb02441cb810305260a5c08d83a3040e0ff41ce83a9052a127c1ff88c90962126626e8a5e87ff00245358a570af6298c29b8cdb07fe3c7c24c8836893f222c3328c4105810ff61d48299052e14cc29185a914c2060c56b4397812209f40bc90c681230e5c10683fd0aa60a5c14980911e3e0b042a08101022e020c24f8a6319b62992048c091072e0ff429d837f0dc60a6414983cf1ce20ebc2e9888310ea159483145d3824a083402086e3052a0a4414c829705260ec43a285650cba1bf449487691de20cb224fc6e3052a0a4414c8297093d02461cb83fd0a761b8c14a829105320a5c14983b70122071c24fc0c10cca199c1d840918ba6083414c82930122127c3a886fd09662e72048c20d0aa60dfc1cf86d30b5e02444cd894902c5174e2a982950526137c26e849f073e1b4c2d78091133625244e78121004d127e371829505220a6414b83af10ea0ec42b284998c42188c1fb439787fa154c020837f072e0e9409286d30b5e3d3c04843fd808209f41bf82910526431c2d385d3072e0e94092876b0d0215441fe849919ea0eda24cc0550082408c3c083d9005601c408084a90402014e02985ba87fb174c1cb812504fa431c1bf86e305220a6414b82930ea21bf424f87450932124c1db82bb0a82040408b8a6d0cfa0ff2340c6e3052a0a4414c829705260ec43a386fd00a90ff610082030982098400483fd004d19f616181010b4e01040e78f93013d187e34480088ba7187c2e9827d05220a4c15e82c11ce20ce417587fa8c3f174c13e90c70b4e0dfc371829505220a6414b8ab3075e24fc3eb87d91fc61adc1d882bd0e8a0b0435c809505861d3c1e7883d1fee1a9c38445d3841a09f486385a700821b8c14a829105320a5c03885d315660ebc49f87d9050a01e41d8810110ed174e1cf8071041a09f486385a700820dfc371829505220a6414b829300f2150408081910c3e05a4002864f013a245c60a8f3b0ba5193e16182c51ce20aea30fc20d00821b8c14a829105320a5c149893f12920a144f885d3819603242a882251f2a0ec437e85fd1c6914ee2e9853b1e4638d47ca453b8c4a18b430f86e305320a4c2a9853b0e8e1d3437e805510ea083406085db0b5e2eea29dc5530c4a18b430f804104fa0dfc29b853b0c9e19f42d385db0fb20e941cf820d01822acc5db8b73127e11d47458ff70d42142233ec53b0a6e18b430f827d052e0a4c09c8101022e2b942d783a5041a0304531464f8a8204e22e9c6250c3e09f43718299052e2d8c32785530a66148c2e98d630a6e20f46ad464f8c4a187c8638f230baa1f643a64649855a304a2fbc34703f517b61a38dfc8bc73ac4477459d8cc61994254451d820603f40808037208914560908c808a27076c7fd44eb820a075404f44d99c220b0449e83cf0ed6049434344ab900e144224ac6411ca9104e3ec8e8087f31f04004436780a2133470887ff169e15843a3874d01ea1bdc18e83f886a715040148353070607fc482896d1d163b9c11f8b41013a22f4005855121561b521a9c54103fe416c05181db06a220d4773897d149e109211ac6c306be2f12118c09f1eba109a0fdc9a90f4d06e669c8d450dc234820c4c7511e0105f654c84611579047e037810302360202079c5331c7a1bcc27d408180de020407986f90b4e14cc6364081809a01bc04085330aa638f437984fb0c7208c432b8655023d02060268095010205441188639007505467588524823f2be457885e315e5020675888ef0fd6431c0b98a6f040e3db41a9404d824e38f4026808102323e5a040c04d1ff6433c808404d9c7a049c03e8103020a013203ec1270ce6020471e807d0042018c7588e9f0a6606e415382ab0de61bdc37c82e716221fbc3f5887511ce397c08f84fb1f0e2c042b285e30cba2c1a08fc4fb03720b9c3f587ef12d2319c26e8efc810319cc80f8ad90a46140203ec67300fa020458886f9031214ca040c67301022c1c2f18b0081031f9c03e801b0ce602043f587ed00760b9c24a84d902f902063f3807d003619cc040876d05ce106424a817d02a2104a040c7e700fa19cc3f78b010f161e1c0378aa51626062c0b981790a66054453582a10dda293411a8acb118e10f43c1837712e501f600d851511de147401d8127003614544778501203e14743398af5095601f40408513002e13ac1b389bf09d6005c00d81270a9e07ec1b888530f56047c35a85cb1d4d147633987eb16f22c421b3ca4d02aa07641b383710fd6) (q (ReplayFast.packedGroup 6 0xc52197c9ad00110c563ad82f50e8a1b7c43382cf054e0a8c14982cd16f620443f483ad0ea50b86410863f10ba0b9c27c42cd8d86306a15bcf010e510ad6780872685432e5c5de88b3177d0a7e33386650e910a7634585e284db0a4c15182a504d909be3a884df05560ef437e8ce8848f091c506426d854e23fa123c95f1f0a009c03c8fa900661b7c3fd81911cae105c36686c103fa091c78f82bd07ea0b34136816f0122013a136c835008e0184031810303f22714538424789621ffc47b82f5020607e4030849883fb1b7c72b86c112be1fec7c28e8300920adc1c441c98696048c75e832a82ff154c1f7417d80823ef20bac089020e02442a081fd05d60a7c14e826d022e05d4547846708c211a422d8a63155a2bbc55f81c7054221ec15a80c102fe00820bac08903fa0bac14f811704de0a742588107039205d4170846508c205f41ff808f10e905d60488247076605d2123c0910dbe395c43a83ab0e9a336c75841c9811207f4175829f022e09b414e81070122091c160802103920c54170833907ee0eac1d682910bc50b8604481fd05d60a7c08b8a8908ce0b8218ac46508c22a641ff840110e90b8604481fd05d60a7c08b826b058a12c4257810715122a6c2348411157a2aec43a88c309b50a8619c83ab02f5091e04481fd05d60a7c08b826d096212bc00f808501060ad41cb8e550622119c230845b0c2619045558a5d0182115a0fec2c50a8212c4257810703fa29d453e846708c211a415e8a5514ee2a1c00d801f002e0214041887b1caa0c44060864108ad07f6044818380d6045a044c09103060c6418a81fd04aa022425882470222154c2a08bef19b62fb212ac2a7054a0a8c150424783fa060c18a81070546024425881110a820b145f682470bc609245b4846308d611745f38bf717d20eb419d832f10e22f94207841116562fd4320886111821062123ca1b143a2fb40398041041a03245b48925048e177c16e8b2b013a001c48a41fd83060c5418c81070ebe0a9c15282a3012212541c482bd03da0b1408c801b010a020c044846708c207f41ea90c70e8a089432f8871012a09541d980c116d509562e386310d0a05e46038c010b0e30120fec11900e6010c3698eed1f45060e083875f05460244170831f04aa0b0c258840b08ce1184234845b059a15040f6849509b62b8455f8aef155a298c15a88250b620ecc1978339038e05fc0c18a9f0042431c20783fd03fa291226dc49500e6150426d80430da6336c7d180cb155e16a42d789250012115c2ef8fd889b70f543a2822510f614dc2a783110c36190413080c102e63ada24ac5510aa60f54112440b820e1d7c170825509620c7c166854103da2a3c1ff808e88030084716812707060ebc54443ff83b628ec2058b22872f006c00f8017056a3954545863f08022a5a170c1070122136c18982a7054a0a8c1c48911057a150416281d90036007c53e8495147109565468acd063e0b342a08ac704aa14dc4b48311158a161c5654255844a37cc56441078966041c170831d062e0c6c53d825515190b863a884b3020e0b845668a930626095454142e1854e0a94151809106320c5404482a1858a0e220dcc1b91aa20c6458c41b9863a0c6c568410790621d4408381b905c20ffc37e86ef0dd60a8435b8827076d0b86410881d052a1bf415083b6852b18ac31087490e8a15941ea41b989661d4414a86df0372218c42f863f05c21bf41cb84e389c609621cbcd2918a215040d5822483730e5c14a86df10621d441ff86fd0e6a1bbc0dc87d30d6d0ffe2598c771aa2137c27183bd049e33c423c8bdc872f0a5436f8751072e0a5c48c83a38dbe12cc41882a10556137c6a88c530dde11fc1db8ba10b62395a1cbc2950966218c42f863b0c7e0e7437e86f70dea0aac1cb8e7f09be349c44b8d2a873b1b7c3a242958ea2219c14a829710c6217c31f83970dfa1d241ce8d9c872f0a5c43182e1855a045c1044297896620c43a88d57052e37b214ac8310ea21a2c30986670cc6197c42f829503721bf214acbdd1b7e031c63b41b9896620c415682ab0db2045c26f81b905c2314a083c377020e219c14a881d10be184c345429589661d4456982971635041e36f837710c6041c2f1829110be0a540c84377896620c43a88b1915a20a5e37e82ab09bd0a561e885530c360ff41fb8ac085231b7c310862b10fe15943a64107896620c4048820d020e0e041e8829114b62aec55588210b610a463a883ab05560ef437e8acc820f1b7c25988310ea2041c41984df15a22b344318e570d7e1bf2083c973041a1b7c1488a5b14ae041c23d887f14e50a4662386650cce1d32083c6df10621d445368a711cae1bf442d86be81230a4c14b829501223b8c00d8e83072e040c101811b020e07e452d8a57070e0e0423d8461058229cc52f8e7109be21d2083c293052e0e5c08d80911dc63a0c101810300ae154c01f801b0dc60a541488299020e221434082c11f52408c77e83fd07e21bf43f8883506ee0d344308aa8820f041c7d4439781223b8c00d83a3072e408a083c5af0da6041c2dd4397872e024477180571d060ffc29dc6650aca18b406043ff81223b8c02b85531d061b8c14c82930a750e8e1cb80911dc6015c2a98e830dc60a6414983a307fe14ee3a687470cce1bf406088750c5216bc1c385db199d) (ReplayFast.packedGroup 6 0xa8c14d8db50ce20a4c068820d00f62efa14dc2a30aa60a6c33882a50bc63ac43f681b91bb90a9614982a3053619c42a983d501b208345e98667018218bc30d862d038e07140e1868b1a220a942a790df1cae25cc278834510660e7c36686c100960aba152cd110efa27543f78973068a1f346ee429b8aa60a4c068829b00f7199c060862f0d1601ea14dc29b0aa60f54151829301a2083406c8bd30ade15dc5d38a6d0a5614b408b80b1054a2f7438e86b7054e0e1c5c583af067642d2153c9730faa0e045c542a5905622ac4518727173a2f6c36383cb0372015c157429b8aa60f5414980d1041a18cc2a28f810d161864315862f104a20742a780c1132220c45ee429385460a9414d8dc110ce0a4a14dc55305350a9606c87510e861b7c1ea86d910ce154c6dd88ad114e22cc6e28dc71a760f2c40884df10a50a8e00483ef0712095632a825505370f543a142558aa60954149c6df0e85095643385a91b6506e61ea90c70a3604462d3805e81b309b4166875101b204441798e11057a241c18b8313096620c43a484571aa1044608082cd0a82036417a808905960aec73881b90dbe1d1418d831d04aa04445478469158d044606c82f502020b3404482cb057639c40dc86df0e8a0c7414d82a7054a0a8c1d88907010a04442a78969004e292c31f8207093e20b4538425581b20bd408082cd01120b2c15d8e7103721b7c3a2831d0636044456984b5004d06e6166875101b20a8c1498867075a0e0c55e831d19e5044608080d9054e0a94151829b037204442a8855307aa0ec20dcc2f501b20a9c151804300822c241ea85e3102e1fb43a28867063a2c7a088c02900e6040416685410ea2036417a808905960aec7388123022227a406580cd09a6119c23f8ad3063a354a088c2f505960aec7388263120e006c1668751124e3cec4b588fb133e19ec27485950ce2389207bcd951136368206cc2550612103408882ed01b20ffc112831d01ee0b3420780d9022209b40dc8255081a1504112831d06360c2431d863d00121864309868b05da0a940808089158e2b8457684550aa620b445283710bc63324575430984aa1864309868b081a06e4136811105da036420782cd0a82089418e830903fe0af4080801b15ce2b8433885531c490c266118a7d0aee309212ac1b904da0444176840f059a0af47088255063e03fc33b854106110c7e207811105da0af470881b904da036416687510a820c7c18e84951b110c7e08882ed081e0aec06c81b904aa0b3415e8e1104da04040448e7109a6150400d82a305262b1c5738ae108c219c42a98aad075a389212ac0090cb21a220dcc26d02220bb420782cd0372153c29c82bc83730b341368255020a1d4418f84b50c26103431f868b037220b4516431f82220bb420784da84ab0444176840f063e095426dc82505750c7e136811105da036420782cd063a089415e8085081a153a12ac26d059a0c7c31f8bb904a90c7e2dd826d02220bb420782cd05460a6c26d831f0e5e244415d82bd003e384472a81010c261904044868b08aa39c4013837b1459136e136840f059a0c6c269875109b516ee00d811105da103c15e4255859a18fc42f890682230b3420780d902220bd42dd82930ea20e242e9825503fe134c28e8911057a006c00f8e55081a18fc3a3831d152e2a344558a908ba72fbc5f98bf1063a15dc53a45bb8ea209b415e8e110202150462d831d151d126640e8f5482230a9c15282a3053623dc25a8111063319dc1ff8c4e82230b3418d831881b309b420787410e6a044418f80d9059a174c2dd84d3058a12622e9c1ff093116ee10380ff093e295a088c0d90cc61d0439a840f059a04442dd81ff05760af4412801b010a1a2c33187510a82159462d8e25071219c463745bb859a12663a88bf28223044418cc7510cee0ffc63740d984da0b3420784990632198c3a0873505760af4412801b01b2021434585bb0cc61d442a085651a5238941c486711a8d16ee3318741081e0aec412868b057a020c042849901b2006c39a82cd08c2119c3a88565218e178c3ec80c11715136e41882c51879126639a840f059a1d4426d83890931136e1368541184e2ba408081fe89330b343a8840f0e821cd4331853704da153c30c868b057a006c708810112d2336c56d8b0f160617a4712440f84da103c165445b8ea22b3469a85771a8d115e2ad85410ea23b7c694440f881e0c4c18b82cd08ae207442f863f0a821d446944457859a20c42078313062e1d446a84417802e13ea07bc24d01ed104600485610ab6148c2a083110ea214cc6af440f89660b2a205c4b5096607c2200c81d10ba0b9a1ffc0090d26184c34843ef9cda00221c4ce7700110c5670983151a9e226c6a44315912e22546a342e18cce1a2a166c2a70546320c167875b05ea308415d82bd010a0b844128315059a0e2426983ef0e8e1b7c1ea868b1022154c32c8d3687df198c2b280951da50e2618a82cf05ea0aec136875b1906046418f842f05690c5618a82cf05ea0aec1708825057a020c1fb8c8304da01cc610875b0a8e3c0410e87270d16217433386590cc6197c7ea85530da60e2470181db038200a427c8a17164a2d642908df5072f081c8234389854e0a8c33888170fda36da18ac2cf0eb60ada170c2cf05ea0aec610875b0e92256c394872705c2))) (q (ReplayFast.packedGroup 6 0x223c4508cef0f923792149cced1bce1f2444a8de28503016419780630ea21b7c03d83fd0a6e159431086630cca0f9c134804302ae1d14176885d052633bc3e48de506ba1fbc6a68281085e42d2149c89d112a11dc14987c91a9210bc6894293997610bc660426997b2227444a888f17362f545eb871d10ba10bc35b8b930f9211c45c44157841a2f6444a888f17aa2f5c38e86b71cae1f241c08b8880f71b7c3a8806300b20cbc2a8855d012a178c106804100f6055c2c5810b124e077410e8381024a057a0abc20d1af62e9413485d7018235e467f81c50e3a275472b407b8ea2178c2a883e7012a15743a0807b0fde02be10e8f010702345405d407b8ea2178c02083e7041a389400d807b0b16042c4928963003609dc1608eb3022a0f3c16184b3118a11b203dc20d02ae2e92031c0590a6e154433b86711612018c3a086630aca0254068820d00f61d44453858d0b0e042c4928963015e1a2c1f38e2500360b047598115079e0b0c23640af841a18bc40e80c1175501ee33880590a6e018c331856501a2083404a874101b201ec057868b0c3218bc40e854f01822f74416843e815f0344106830d1c4a006c0ab8ba70b120af45368117016101ee33880590a6e018c331856501a21d0403d868b1c4a006c05781578bae0b02057c20d0e820a9c05d87211d6501ee3a08825104602ec39082ba80c719c433b80590a6e154403182ed0e8a1b3c36f83d510ce159433281570ce22c2433b87510b1a161c282899b03c201ec08540638ce22c2402c80630ea2161c05782930aa202544a186d51e0e39ba149c5871166163444d867715be348c1278bad00f7083403d40af80c6161c456889b0ce219dc02c85511e5a02bc17387f91b0502be2c388b30b1a229c456889b0ea219c458482cb019e0f3c4938285128e101c4c382a10911018e0318c7910ce0e72031c67100b214dc06c873f015e219c14986650aca03441868e250b7e175c86b80c10036015c30d82a30c220e0465e806321bd0a8e4b98e570b4209cc1a14293815e225c448889f10ce19c433b80d9032608345ce8bdd17b6201426f842f087a11045ca8471171609e43e483ab0686007c15f428186fe1544737892712d60eea057c0590ce219dc29b80af0aca19940abcf2d17bd02be02c86710cee0cbc29b855d012a03446bf820d0b122f7c58d85d70182093c68c861b038a354c25983b908b233cc13c83c10766018c4c8405985260a8c02c875102ae1b7c43f82250e8e02bc14082b51a0a0b7c3e682cd19a211bc5de42df8efa34dc6db88a11b7218fc42e871d087a1adc72b8c9b0faa0c8c66842cd8dbe1df468287c50f9a1adc66887210e3a11646dc8d33105e0f2c172824f15ea040447e90df06890ad63a888650cee19c445688a70b1a22cc2c38b091e5a0b2c0678927050a251c203898709120f9c150c2a107020872150c5e304f614143b483230d2a1e42140c2a3052601640ab86df044a1d443a380af1106219414082a1040e01ec150815705460a4c02c87510dbe08943a380af10fe1df415a8d331a6e118c3e68cd0856b0b346dc882f08560ad2166c63f10ba10ba150c3cf05460a4c02c81570dbe08943a380af10ca0a84165c58d1166121c06742a1854601643a881570dbe0a4c1128747015e219444182810efa0a8443f8bbd0b620ac415a842f0e3a3e7469b42b58ea20ad2150c7511cae25cc1d0871d148222dc6dc88a9105e10a46994281879e08342eb877d177a0a944538e570e3a2f0a057c88310fe1b7c3a8886501b2154c2ba85790ae2178c1068281079e175c5358ba50efa01b408b854d016202bc0528b6f164e0a8479a82a5870204943b482df09150a8642e841b17ad0a062f1820d11060a045358ac30182186c31681c500c642d2140c5e311060a6c0dc8e2504fa1fbc1f3427d841a1b7c06c8d131aee2f5403680c103f2093c08b81c31a92437c2598e570d7a2a020abc0590ea20a4c15180d902ae09f414085530aea15e40688eb120621fb40dc8b1100da1762140c2cb0d1618bc40e8281044e0a84453858d11662bec1278d38854336e4454824b1a650a06152875105020a82152c0d11d6219c43f681b91b6d0a06165868b103a208c3a8886500861b4c15285a70a123a2c4f690490d860b3445688a70b1a161c6e18afb050235aa166cd050d6e11cc39e8c6285971d44333865f18da0a84152c20700f6411c6d542a180862ef42c6858702163c1c36a427d841a0e1c15282cb0cce197c1508b8517760ef42d783b304fa431a165c20d0d1618bc40e80c11786229c5de42a5841a1d4406c85530aea15e42b883d50e8e0a94345862f018229ac5d2806d022e42d2152c20d0cce197c53590c7053730ec85a415780b21d4414982a301b2209434586670cbe0a6c1068387054a154c2ba85791196431c5e48b8914d601b402b85ad075e046c0ab8e711faa2a541a88b7c854b03645de82a1170a229c1de84df085e2f0a14dcc6d0aa622dc5de83971b5501ee338819280b30a4c151829b1b6a19dc338807b00b2064c10685af177e36b433386270d150166151829b1b6a19c433b8059032509ee4b983a102620d1202cc29305361b7c1128c65110601ec1518db5041a2efc060861b0c5a071c0e281c31a0e0164010803700c7153c4ea821c80b309ec02c806100c62bdc2c48d6680f7) (q (ReplayFast.packedGroup 6 0x1adc2f1838100461db40328e25218e06e43f787d7199501963b285e3024a0e04016802307aa0194432874d05da08343a7801b13aa0cb44b68ef305ee260c24084b50966227c270859880cb178c10680d9005a008c1ea80650e9a0bb403180b712c21adc1c082a5199a27543eb801b0da102de06c802d00460f5403280630bc608345db87570e2a1c443638da3105e02dc32d86611b2e1b44470867100ae012c40282ae816f08345db8941018101962f183d50e6e220c03286b30e2a1c4436180b70fb23acc36840b7841a02dc1c08c47176a20bc5bd40b7841a2e0c2eb82ba80cb220c2f183d512c20e0435b85e3041a1f543e98b830da2175c790402380ca00b41ea87350046219c3f48da10dea124440885c107820e1c6664023805a1ce439a83d500ca02542a880d90bc6008c04886fd05561bbc37a8e5707020eac66584d50fde16fa011c5e31e020104106896104c6049413b810100e6042c0ef84f7124e284401188fa80cb00b406c83d50e6a1ce4032807b90ce018a032c3d5005a0364031807b0dfa1b0c13b810100ca2bba03dc6ef03ea26941c18ccc80c71db41f386b70dde1bf202cc3c1076500b602c80b701ee018c016807b1abe162457480d909ea043c0e940f780c600b402c807b0ef202dc33886770b0615ec56d8d6701ee064c106853b125503de03d80b700c600b402c86710cee03441068249125501ee05b8063005a19c433b805900f603dc105810704aa218c12685410ad22a540f88b5b1b4e04f453c8c9c849b0164031802d016e03dc33886770499095607b807b016e018c01686710cee01640c4824d9b12154c2bb80d115d208341248bb0841719c4451882d031218346cc41898a82253a083cdbf0ad2366a07bc07b016e018c016867700b20b9c04a882d07fa02e442c8d9b0b06150458c80f71bda1d04083883718ed03de44f82591aa101ee05b8063005a19c433b805901b2126c03d81891b12154c24a857707aa034462d8ae90e8608345d8824f0cce0f4c2eb80f683130b9c04a8f0107fa02e4394885d05d204040328ae880f7016424d807b05ce025478083fd0e5202e442e82d881731884315856480f7018c01685690b0602dc02c80d915ee01b408b807a816f01643a8849b00b2018c0168581113622b445388b30b0e15d405b80b90ea2210c1058d2b1a5e3494331873b0d1606247ce420b8ea20164031802d0b02226c45688a71166161c2ba80b70172110415b40f7853606e205cc0d90172137c1e580f71b3e35842008d8a817334b468d8d2f0802349205bc75100c600b42ba85871166160433b8059016e082c68d80b91a49082e06c83c909bd02de42b81f30c89018e02c800900c61a2431d80a907fe096c05b410f8062045a05bc0b700b20ffc270800900c61a2431d8619021e082c12e8acc841722944498b1716361a2c3e68ab708c60934536410f9b362c642b6857f1b7e35f405cc3fd012902de00480630d1218ec31e8059096602e424d83ff106235446cd825f0a8201e401b80b68173002403186890c760164054c7510935018e00486590cae0952030cd330ad6349a016c0d900b2018c10580a900f224dc0168037017202f408d81f0805b0364154802d017202f4030810f00da102c27282111a65082e080820b022e018403682111b0e36d42be8d648423154c10840a980c6016406c84b30152099408b82a900da137c6998d1f0ace349a132c05904ca1d4403d426580b2018c05484b301b2138c6a340a98416040405487511b6a15b46c9420b961e2bd42b58ae681533ae448f90b50d861cac05488210c8621720d5c08d06a2009a031c1ab00c61d4402c807a8357018c3a8805901b204040d58ae703bf3c0403241ab8202018c3a880d900b215f4780849b0e52019456c82e7012a0ff40d58441091a217405d86b70e7e0a520d5cacb09660b62031c05901b2364c031854102023c045878065822e019403684f680c70164031807b9e023ae2031c0791b2606ac01b882d1bbe218c49b8991087202f202cc0590a6e0cbc031807b03be1d04331856504163c7c41282a10539082e03d806300b20cbc06c810103062c3a0efc07b00c6016419785510a7e378443386df0e8a0bb40ef810100e616544cf8f3b05fe05fc2f141df80f6016419780630a6e219c1348ce90dbe09bc1588c390542178c1d085650c42188c33283f717a6081c105846b03e2351c5b08429085e32b46ef8265111a18dc6ee81df0f92253435b8903059220b436442a1841a2f4c33285d684df036485a8991096609bc6a3426988fa11c45e98d110cca175c2b285e280f7018c02c807b054209a2151c101022e2c52150c74110ce0cbc15086650cba15745ec8dd5040e083482342a18e82219c3a8832f0a6e159404a8d7b0b16250c197874110ce2c5406c818285270ab415487ed102e3792134c07b10ce1d4406c8059065e018c13b82690202060c58a42698cc61a2c4118f010175055e4338c750cc61a2c411881d017631cc36186bd115222846278c710796204203dc75100c6016419785370dbe01ec2b286630cca19740ab8269050325cc7c7426980b20cbc03187510dbe01ec1fe85370aca1884331866507ce09a432e862305020dfc23e846f08c606cc68b8d4d0d660fdc2178b0c85031d4436f8e7900b214dc03d85650cc6018c19782810526) (ReplayFast.packedGroup 6 0x834125825911fa2982031c0d90046016403d802d01821bf415686f70aa6030c5aa81910202045c052806281831b0c03d80590046010c2a9802d0186041c432873707ce07d435b86d307061dac4118e8f0d1616bc32c80c118c5041e01680230aa6016403d80c301b21d3403180590046010c2a988670da607d41c1876b19aa3a3c13c83af0b52065c1d640c38dbe1ccc397886718d501ee06182ed01b200b403d86fd030609da061c2ed01b200b403d86fd04ee040436180590046010c2a983e710ce1b4c57e872f03ea1adc1c1876b10463a3c34585af0cb22bd4060c677208d01ee02c80230aa600b406c82ad0db21bbc03d8101022e018c0fa80a587062694557407b805a1bdc5aa4059805a016437b80a516aa008c01680590eae1bdc0528e7f055a1cd439880d90202336c08b807b15dd02960528023005a01643ab82ad0e721cd405c83fd0e9e03644168859018220dc14b886707450306080854119b6045c57640a5804600b402c87570dea1ce439a80b907fa0294416885918f631f43f78897001231ca052c023005a01643ab86f70e721cd406c8e7f014a219c62f8cdb16a90166016873101b21bf4060877d0182036401686fd00b2008c09e87390172041c100820701860b0408a83f70439030e00d801f010a15942e6818503260efc0c78523018504f631190d8820f036401686fd00461ce402185530e9e041c338852304ee04040858f3d0b2d041e06c802d0dfa016406340f784c6152c7d98073005224140919004818f008c02185530326063425a8677057103060118553008600b406c86fd00b2219c06087670da61fa481785a90e6a031c07b86650aca18b4113819281ef002466c8bd8818f010c3b386d310ce1fa41cb902e81831b0c1738739066240ec3a54059805a008c39880430aa6016443386d30b5e0e1c74787650ece132a02cc0230086154c016873901b2029402c821c814b1cc40314059824a0e04106876904ee0404085892712d6235c19682d9119d008e01680d900461c4c02c84cd014a14dc06086fd0e36157439c86b70eea1ddc2a382bb057a072c31840c1805a0294011873500b2178c26680d90e260a6415586f51cae0e041d580c10b7e1352060c059014a008c19784cd005a03643388ceb0fde018a052c0590bc6133401680a501821bdc0bb86491f01030602c85e3099a00b406c80230e26395c1c086b70eca1bf4060851b0a2e006c2d390ba8183036401686fd00b2178c26680230e26395c09283810d6e1d94031874f1c6a19c43f780c11d5206e42e487d707de33aa060c5210a7e006c4ea832d128625b408082f70b31029606c802d00b2008c39b84cd0e261adc3e980a50a2d016601680d900461c4c1ea86b700b21cdc39a88230d16197c2a280a58da21bdc00d86fd0e9501661ea8867005a0364011871301ee041c1068387018201643f481f5075e33bc5c88cd50cee15dc4588abd049e330a02cc023005a219c07b810701820e1c1ea874d05f6036438986b700b233dc6f28dc5075e0ecc2bb81f506760ccc15482ab163e32d437e8117014a0a6c6878f3480b30f5407b874d05f600b40118867020e030402c80d90dea1bf430680c680b30e1c43386710fda33bc02c8de4820f0f540688eb70b9640c41f7813c81ef00b406c80230e260f5435b88670a6e0cbc2ae873901ee3ac406886710fda0a4c6f282a30922152401b896681ef219c1068387021e2e441d781f50fd22f8437a8b2c81830834433800907de03042d6865517a1008e07b8e3501b200b4011806507aa082c2f1810716c6006c10e8ebd0702049431a425592de3bac32841078416036401680f70046019408383e70fde178c10686710e6e0254290805f04aa2f546db8dd10ada172458885d704f9095606083ff041a03641268bc107ce15b4537806d022e097c12b8b9f043a12cc22f84650ed20ba47fb8b3716c5030632d86890c360302126cdc517c215b41288b1e8417036401680f7020e1cdc17680950046019443387ed041608340208679070e16b44f689ef00be0a147758dc51ca615b4064420b812a3ac40dc8dc50ada2c7c036811707c104f63f6867107aa02546f2805f03723bbc758410781b200b4011806501ee0f5404a874d020e19c409e81c504161a2c32f866718da08342d68bc88417209441186b70e2a0aea0e2c6590d121864345413d820e036401680f707aa008c03280950e9a178c441820d027a1a2430d80c104ee0f9c08081df1e023904533413d841a19c406c874d027a2ef42b6827703be29aa09ec883021f03042eb81c50581041e71a80f789e60364016802300ca3c02063c51b0a2e407c818801b007e169c10680c680cb150437e80370a4e1bbc27b4023805a036401180650dfa1bdc37784e709ed019601183d500ca146c28b901f2062006c01f85a7041a031c1f3821d07021da485d40c78242219c1c381691276252477989f10bc21ef43f48fd480cb00b401183d50a420194780810703ea1adc3f4877b01ee219c6d08d8b0e6e1a2c62e8667018e2eca083cf010a42019443383d50706043c10581070fda04f42e0420b8706219c01183d503723ac409ec6b7041a0ebc3b78ccd05c22e0a087c3d50fd203dc083c38310ce368466586b7075e208c75b85cb0d1503de248860c80cb3c0403240b780960e3a032c3d512c2))))) (q (q (q (ReplayFast.packedGroup 6 0x158c239868b104a33ea052c0d900ca139425a8059001219dc0348cc102e20e844338d4d00463a7c0318d490fd21b0c3b180bb213501a625a8059001219dc06c806509ca351c011806306fe01a4098821d014a00244338d4d1a8e352445087b50fd235546a0883f0b7a1a2a052ce9f0012181430681850116347c071858b159501a600482710706293c1f38cfb069e32441bc837b086210cc363872680cb01640cb40638cee12d402c800901b21d4403440598046036433880630aa2022c02c87511cd6019425a83ff00d341546a3406581b2008c03185510116016473580a500d203f401180590a8201943a880630aa2022c29086710b32267c4d080e9182a272486a8679060628b2034c02300d2018c2a8808b0ffe384407a874700a21b6429940a580d2008c0318551011601d459087ff01ea0144299807b8dda0662034c02300c61544016406580c615440118065117a036402c82ad0dfa008c0318551011601b415484b507fe139422d406581b2008c031855100b20194045807b07fe01a449a85330bc501ee01180630aa222f2034c02300c6154404586f7055601643a8867101b212d41ff84e51a8d0196032808a80b3008c031855101160164032c05f0df2169c6728c8a80b3008c338807b00ca01640e2806880b3019402c807b0e6e1cbc01180630aa2022c37b8f01043a02942f185331c2217ea052c02307021adc3e987d51d0216ac671407b80ca018c2a8807b0dbe008c7a2407b80c61544338802310ce37941ff807b0caa1a241f786150c7a36842e885d516ce093429a81b50ca615541078951133901ee64585a91bb5016601180630aa2022c02c87430dbe0f5436c88670fda14cc6f5806d0af22c7a02cc05900ca018c2a8867100462cbc034c0690cbe322c2d48dd080d319c4011868b104a293c68940658fde1fb41f3406380d202a4032802300c601442b081b900f501a605480a50046018c02880d90bc61db473d806916c61a2431d80c3015e410402f8b4e815f01443a886fd0ac206e46de40a9814a018c01187e70fda1db473d80690d1218ec1b3904080d3008c03185610046018c26680a50ce20364045852100d203043be4065814a008c03180510ce203644338561169e06e473d852100ca225444680a900d2031a054c76d0d1218ec6df80c30dfa4102032cdb707de0f9c6c5875100ca36f2052c02300c6014433887ef014a219c2b081b91cf636dc34483ef0c76370c3238da8814b1fbc011806300a219c405285e31cf62d8c054809500be36dc6e28689082618ec6698dc31b520e0441785a31d3102a60118b4e814b1fbc03180230922158403dc6711b6e07146e240638a4601ec3f7806310ce1b4c3b385a90f723a34714406380c601ec3f786710a4602a40528db719ca008c06c82ab0dee37743a88cf9149e344c0778de50e8234540578c7108f211845ea8dcd1a9103be6ee80d9111e0c546f184df085d02a636f87ef0ce2008c0458d77015203cc40c86f10d6e1f143e48d7b0e8a331c077847d174903ce1e083cb198e347c23284611af61d0462b40a98fde35dc37a87350e7220646bd8c57078211ec663407b8ce2148c03180d900f602a4063c3e701831d4437e8d7505ce36d2054c5230ce21b4c2d487ed1c5203a40f4407b80c6148c33880230d7e01ec3fb86f910ce16a40458d7b1ade198c14480ba80f7148c338807b0fda36dc1738d7680f71afc3b686da80d31db467c406380460364034807b01161b2405485330df21bb403187ed0eda030428586888183196432a86e48153008c06c8069005a01ee29180d9065e195c17386890c32185431d80c10eda030c03d9041079a02a2061c76d0d7e1fdc74240c190ce1a2c2d485d11ae502a6291832f05ce01ec40b83e680f71d4437e8e7f1abd01a603480a500f6022a052c6f9018101ee19784f509e6074c0188f010d821bf420840698fde148c031832f0cae1a2431d80691b02191c6b640698fde01ec156806909f63c043a886fd105a37a203dc7ef09fa03cc2d180a91b95018e045802d0a661bdc3768dbd0ea21d0c02cc3890cb2328424d402d80de022a011c0d9005a008c2a9805900c601ec37e80a500121fbc29182371ad214cc0368af902020f82052c07b00c601640118553014a19c43f785231b6e3594060c819055214ca052c0d9005a01ec37e83e10202030405280d9005a01ec37e806300b2008c2a98f010a62045c57e8af50e5e1cdc33b86b7152a030c57d87170e322b8453f82bb057a025c00b8a47137e070421c40c3914622ac4178af915921f1426788108183029429080d9005a016401180430aa61d3c43288670dbe1d3417680c1020239bc79d8531133e045c2cb88970c1a2be2060c0d9005a01ec37e83e0814b0364016807b0dfa018c02c8023203e02942a580430aa613a40808073005208741318123216e03dc816892508f2032a052c0630046154c43386d30fd21d9c0ca80c680f7008c03d8523001200b437a86f705560a64156806300b2154c06c80c1014a045c24140c1804601ec2918009005a1bdc03180590aa604042c4854b105a36e4431851c814b2bd457c88970af6228c57e8ae115f6126438b407b80b200b437b901f0dea0aac03180230aa603646b487e90fde00246b28677114622c46b58d1d09be10bc220843d192a0d3c4b9827b090a) (q (ReplayFast.packedGroup 6 0x26c16181cf0895063e07f869882e721240fd4159941a39c404b80890376008c0e3905b026201cc0148541020205643b387eb0d76063c0b989b513623b9c4bc84a10f2a2d4426b85ec831f1ad436783d50b522e020b9c13120b6025c0dd8089005205643f581010a8201cc73880230252071c0e08a5109ae05cc48d809d01360b0c3278107039e2504176801b010a11443d4884f1d6e14942e3863082e706ec01184d70382025c098905b0112056435d87eb0ece04042a08e7102e60dfc09481c7128e275c20381991d761ef43ca8b511d623adc292869f10ca0d1c2e3844d1bfa113c1618e6303e607944e886310e123c8c7dc4173826205cc1a384ba82e7025c0e186bb0fd61d9c0dd80230112071c82d81310f2a27644f080e90e0226dc0cc8e711d620f5475b834512261acc52884d703d202540b9818f028a17cc0e7866b04c241e40fecca316520aea0f4c0890376008c0e381c30fd627844db905b13b203a40cc8eb1122640c429085f48377025c82d808902620e641eb906918223f4474887670b461fac35d87950d6a0d6c1aa89d913c2070407489b712ca06ec52884c104320714827903105e2063c1c941c58982086424b41c18b4e070204bc43503d2071482d80890262008c1cc83d720d23a442d18491040a07f42238445186636341f0809716b9081633885a30046250c0808dc9160a0ffc1c4825104be129a0fec5a31e02126c396831705d2077c0808b0483d71b3c36985c083cf19dc0f341e98012416c044843500463f4435a85c1032619dc1f081e78206154c0ea811915ea293409e83fd010d07462508192839b319c3ac88e6839714842918b4e838f168c42486c9208507163f387eb0ec608d20e1c76320f907062d48eb683773a0c17c8282835727a40c3408981123fea0ccc0430aa6148c7218e450a06169c0d5828101bf008c44240898112040c0c340898112063406f8023035606640dac76306ca07ac5254199831a022406f80230356259474589ed133607842a98199031a022406f8023035625944cd81e10086154c01389e903f906ae2d385a90dbe21d414041998da63aec7bb847d08f6033a0c1c0430aa6148c10e8e430da616a43b387eb13363a2c81781e113da042c23e8eba81bf02240c681310732203c0e6890b030e023e71e85230ce6020480f83fd10d6037c2a58835138a35e2040d0cf010102260c6808f203e02240c3804d07fe01547fd822f02f7040c0404089830e05ec758808f0a4a407c0c68131009a38f41fc908b1ff613ec0aa811f01023c040a5830f011105ee0c38103020a425a0b8c2c3058a1f2c041883b0c61023e2f1818d1d62149404a808f0a020fe4739416d858a14320b3c0431f49055e3bd89ea823b1b7475b40e18d8e0b540704117847e04564cd89491329044e20e8423068e20ac3d2410785860afa07bc5a302d903d61c085ab1fed03ce3ff87470e921b3c36f8865070616a43c440ef80e603fc0ec864a802713a4021801281d703fc0898ace81cf14842a8901e81cb2754020900f00362d8c71240e38246337a070c03904e9036e36482d106de166a06cc1d9004d03560c58818818f098c85b8123124a004c069896f0375030e162886e8183048432840bb8f06059c0d940afa1be02a61c08ff6814b00cc6e98bfa811b1d8c1ac838d148101a6004860e80cb0e0c1c387632105018602180410bc501664b98a408047019402c8023187d0166057805900c22a54052802300d20c0c05489c7070241ea034c065004601a479c4065814a01640308a950242008c03284b3011a00a40ed8a27018220bc1a880bb028103064b98a9503b600a409087f90b661b24415841920da0d1c05dc93112f63844213842105860cda046c05900ca02343fc85b316aa0f84104885f0c0627da046c023149e0184590807500b22a541a880bb039e00dc0f380b50a7e250c16186bb011a3e2448e40bb80b2018454a8351105e008c52784b3084201640118061105e2c8406c81a509be12cc004897d1fc60f8435d886306ee24742c18d4a815f019442a40ab949e0cb2054c02320b6008c18189d1130207fc0308a4f035501a60118ef9014a008c0ff81d080cb018402c819300d20194369886700c2016401180e5047e266c745894913da385c4858121132901a603286d300d2219c030805900460294072823f07663a2c13f89ed1c2e0642052c06100b2064a034c06100b20692032c0590046018e71a8b4e80c3018c1e4806080c70364272806181b201840118063011639ac02c8009096a19dc1f0810505c62b2a031c67700b2002425a80610046158c39a87391a9a0c6423d847508fe330467d8b9b038e038c1158acb02f604142ee406181b2415403182050cee12d402c8009004603645cd80610ac603ac07180e704562b2c0e18105195101861028b9b1a8e022c0308d330af22b2c036811d0156036c07080d500420a7c0e1822a80c7018c33b84b500b2002401180d900ca13946a380691982293c67d80a5062a35344128f010152022c6998579159601b408e8a3c8153158c05d868b0fa9029606c806509ca12d402c80090cee01a46608063014a1f3c3e48e78814b1f9c02c8023014a01a406886d30f1a0b6a052c0d900ca139425a8059001219dc0348cc11a8e018c01183a110ce35340b88b9b014a1834045874102ae) (ReplayFast.packedGroup 6 0x2ccc3ac84531e1e3be451e87ff14120b0c086853f10ea21c42d8823f1d3e03c407e8513013d02ce0118089100e00247738e8b108a1b0c59987591e1e0b6448f88f110ca21d41e884af0166034407980ef032503ce01480eb149502ce1c18125041a02ca044c023108a1b0c0448b3308a63f5429f80f31fa604c4099c095149504c601187591666043416c83d107060f5448f80f31dce1d1c15981311f7e3bcc4c18d59041a3ac4093850e82631d640028125022703bc0c3410d87aa15847b240f39dce0b0c16c891f03b6027c07e80350052391c050403580a2158401a40c382423bac380898b02c9025e080817c81133a2c01187590a46022404b83ed0015025e36985a91d1638a41058551149e03ca046c023108a1b0c00581231f7e1db43fa87a5068e0cac005876b0eca044a044c0231cb501660ea8098805b1b7c43a87828017030c84b802d018604c47cb803100b2002c641876309960f7437183628017030c0988f97007a00c40168e11011a002c74f8097011206c43ff8217057a2cd40784059805a1d8c09883410d92023400580c3011238447cb8031007a06c445e810d0d6d00b606181ff001602242d1809706a2076c0a28089012e076c00585a31202278c498897b026624b460a8351018604c47cb893d190600c401e802d0fd61d9c3ca869500b23aec7bb8a4f08ca107202cc00b0b4e16a40e0811d0dce1ad420482af078a2902016c09701120e8402c802d06f904ce044809706a2002c41a86bb084a1e641e787eb04f5044e01187f5140100b61d083c500b1002e08980c3012e04cc04483510016293c0c481ff03b606640d68e9f00e222f401687ff124600d20ccc089012e06240ed80c303fe04cc0058a4f02260d440cc8193096210744be8ee709d62d0428f41998112044c0c480c3012e07fc0ed81330016293c1a88199035b064c25881052145066604481130312030c04b81ff03b606b42b1855b0266002c527802306a2002474f813100e2008450483f507e600c43188193096207dc20e8a4312fa13b477386451682212a0c4c0c3212d04ce06180890052425a005c0c31012022404b819303ae21cc2e18cb30b4e044c1a880d10266264c0ab800d0016425c0a081ff020a05e683a89328267022404b80c30326075c08983510bbe24bc0a09097001e07fc0828098822742e406180970046293c40381791c4204cc0c181890962044a0c4c0c31179044e044809703ae1d8c06190970d9213ac7ae8112830714fc0c441798046393a099c2e70046201c09987630d920cc43d1853702f1055e284828b0a0d030e0ab80c3217105d629185a91d5903ae2908e428187030c0ba81570732025c04483e9128a3db419e82bb05aa0b3c854837d094a128c15483c700aa08643f484b901d505d60ab89731971030e0c1875102ae025c04481750d7625140ed81010a8205b47af80c28307055c1cc8097011201540ba83e91eda3b1c19e90a9057505d685c8157812e0224011815700e600a40ed817506a204040cc89171236398c7738f3b080e27444be8183058a20d435d8541205638c43cb817f0b4603420c1c0970046055c03980890052076c08081991236101c48b8c1501d2060c290817506a21d6410e87671c863ac406883d5012a168c3f589130e861e5443286951eed06660b687591e02192a0c1c08902ae00a404b81db020205d403980230332010c2a981d10da61d9c0f487591e02060c3258ee712b2092a0f4c35103b600a441a86bb0a8205b40f4891b0b4608d20ccc089012e05d41a8815703b600a403985e301a21d9c2d181990d7615040f4419982ea02240ab8029012e076c080835100e6008c3ac8f010332192a0f4c2c5106a02847cc879683333d6448d41758ec61b2410781750d92022404b815703b600a4039802303321d6410e8845097e1b4c393853f1c1e0b0c74d80a0833305d4044809702ae076c0148073058a04047d0819882eb1b243b18089012e055c0ed80230012201c7428419105621141a382c5004604042a0823102ea1adc25787330e7a397a0e1c8f70121055e0ab808d0ec604c401b86c904da1fec35b80491d061b640f4415783a2025c04481310ece055c3f585a307c2155c4ec80e90332070a0abc3e101a2154c58481d103d61d9c044809706a220d435d8157046a255c125c0970112064c10382378206131a11ac009128e101c28490ad0f21089e36c875d0d821bea0cbc87b0cd1055e098803700f209b401085311d06055c2a48f2682af034404b81d10a42390c4c980890a6214bc0ab803700f204c40108e8306a21d9c41a86bb12f21e443f381ad04da00240118861032e08d471d853709f61acc3668f1b08120d041e189f2832f03442a98089012e0d4409e83f3193e2794135819706f9055e136813107ea089c0ab42358012008c430863110f623ac0c9819709b9089e4f282d3081105e600481310c1e05e42de834502ae39d2107c3d50d6d082e36980430a0d07a6157836305a609d20e8c023012e02244b983a100b21b7c43a87f10f0620041be827310a1070e75887fa812f025c843415985da033204bc1590112025c0e1891720b6074450641e58886064a0e8c073005215040e841c3a0b605640688553161207ac0748f3b0a1239c428e8a0d0b4e01cc73780cb05da0804160801b129627a482341bb813a))) (q (ReplayFast.packedGroup 6 0x6ca10bc0df0f05083e7ab80048417037c372406581be01920e0c5ad0381082606f88e083fb037c26a41fb843a3d9c1f341f79c6a041a0f9c8f312021a6c4f1848e83df13342f240f781ee3d2476741e98dd237da02dc5f500b6051a0f3c76902461e4c7a4814883a3076c4768a1281bf037c43a41c78b8613ba0d8c121000a06b61c082551209069e0308f9e833302243b489d5140d065e0048ca711cd02f66e98033017906262a9821282d7130c0c64157869e0e6c20a4155801220ac41688791fcd051641a834d0ed2002481a8790825714840458fbb020f407c2a88061024a041c1bf8a9505ae0a1c0df41079d8238f427a8fb3203e22140328cdb0b7d022e290808b020e047e1d385c3110a019483c4107874e170c2d281930012178c0f3818c81e7002c073c99306da0632045c5230bc5019635886c480bb001401188490956008c42480050016039c03285ad01da1f9c02e81c7011617d429080f31336252476e8b4e81e70014005823f169d022e0448023135e26d40748ee700be022a073c005004621243fa851081b7008c42485b2814f00a403988fa8063141c0738508800b215413180050246029c01884e9008603744c9893b01d6036c4e7833116aa14fc014807311e6064c48b818e81bb048c779836d01b9036e01880a70da6383a018c0a707aa00c42e0820d1612008c4038009000a048c1c1876b0d9210fc71a860f00e613e40af85a7002a005c49f8ff70a360a141e78551034d00c61ea80f31d6231b42e5803100f21b2401b820902721adc7c38e668063029c0398005005203cc1ea80890246008c36486b70a8204040838fbf12da3b9c250809d0136173c26b82c3039e212406d845508a20da43ce80312062149c29488f701221d1c3af82ae8063036c42486c918da172c2e38f2305ce099c27c84f30c7200c448887e511e21d741574107814e03cc08080890a821b24039800500520e0c3b58023079e0f4408f855105ce13e400b8031020e0b040fe809d05da1d0448b8f3b019e04ac23b845d09ae2b4a08fc84902021504364807300523ac409181b9023e063c0ea8c1e823f3ac40dc88490a821b2426b811f013a245c7ee8c030651047e63685cb1d620f54161810708a2007c00b81f30f0903ce053800507061dac1318023075e16b4020820d15663fdc49d90df07a23bcc039884914a60b743648347144a28646558b4c814f001409183830112008c5278fbf12da25bc7458ee71dd6022c17380a71c6a014448981ef004602240028123149e3efc4b68e8b1dce022c0538c8b07aa0b9c36480f30b96082471d8bcd0bb9029e0118089000a048c5278fbf12da3a2c773808b05ce25bc38086d3047e03cc14680a70b52055c0008d0d187d03ce5a088bc814f029c2de8089000a048c5278fbf12da3a2c01188071d3e3b9c04582e70d923f744bb8037041238ec1468e6701e5029e04480050246293c7df896d1d16008c4038e9f1dce022c17386c91fba25dc0c98b4100ea029c079ce85109238843d740a7841200dc0048021089205ac0cb408b969e022c11f8551014e3cc42d385a90012423a053cb4f0a462d54026cb410325001602683d5000a04941c1876b0112008c3648a4b007622bc173853f014e28fc1e88fbf1fee25b47108fe30ffe03cc34a869f1ea21c22079c005024a008c36488af149601340538a3f07a23efc01289f10ed60e0c7fb82e707aa1f0c4328f44809b00143b580230da6292c2908fcb047a0f443f38a3e800b063402686cf0da603cc00284c481e70f441b88154809b0e0c3b5802301e601341e790df149e0f4403985ff040e03fc0aa80f90b52082c021899b1d1607844f680c908ea1f0a079c3830ed60d1c1b883d1064e25b474580f301f216a41058ffa81e70dc41e88005011b0f54262404d811a0f540e0804c811b16a4026c00507061dac04687bf0fce1062002c3830ed61ad40e0804d000a1f9c08f80f30f7d047e3ce8188809b1ad435981271f7e00944f8811f0da63ac42928a4b1c7a00ec3c28639009a061a08fc6b503820e0c3b587c310ca292c7fd82e71eb6047c0c340058d6a07041c1876b000a00340078199064e25b40128e8b1dce27c40d681450f860dcc1b588651496148417385070e9a05dc29488f6835b049c04480230da63ac48088e3d007628fc010853f058a3b447084199868e05140c4c6d302ab3ac42928127149638f40aa8187211601320a2c6b503820e0c3b5802301e61f0c4328a4b03f60b9c0c3874311b60132079c76b011b292c01d8521030e1464758852507f2013201fc03f008a3892044c08913da25b401188450d862ccc3ac80f307aa3f540a281890bc603440468383038206643f387bd10ca04cc3a14199804621143618b3301e63f540a281890bc60e0c044896d0ed617dc1934189804621143618b3301e63f540a2808912da04941c08fbf064a1db43fa83470f4905161e882d881e702244f6896d127e008c42286c31cb61b4c07985af070e04c43f3880721923b743b183650f5504c674281fb0fa21d8a079c00b00461d6442286c3166602244f6896d0ed61b4c1c180f30f861efc43287e711d207ec1a3843b07a20c9a079c00b0b52002440388f103f60f0c21d8d8f031902ce2d789ba8113008c42286c30112201c75180230112201c0048ee71d16211436180b31c22) (q (ReplayFast.packedGroup 6 0x38d40548101041a02cc2d388cb019624942ef81138eb2031e0148e9503b6192a059c20d070e008c0b4893f050a032c0648759092902a6031808b80fe002c1c3812100521d9c2d786d3053e022c11f8f391326266c745835103b624bc4b1894913da05240b480b30f0e11dc0ff842481170404106816680ff0874054808b07c200a403f80730202044c03080df018e062c0cdc12304c600a403984e90026029c816896f124e0bb4509890501960f3c15a418b9e0202a47128e3520c1031e030816b018e13a414e40a981160f84014807f00e6044c03080a90b46062c0b58e6f124e0774203819b03ce031a0cdc00b0bca2624266418b8336062a0f7c12304c607cc49641e78d36123a0cdc08b0b460f84014802303360ae40ed882f03cd066e011897307d208cc1cd81fb056e0d12089c113004603ba0cbcf13091d03962df84cd12e608c41058023194d035626885ab1e6d022e072822100fe0394077821d011603540fb81970ce2039410780d5099a0874045812500fe01cc08082630152066c7808e3d0a421adc80f84f720960cbc003859503de267a107c74f1df907be0308f3b11e6032c51a87c70f9228c40ae8a28833701fc0458073043a38f40cb867101aa049408080e504c60184054819b0a7e001c2c8899f1346268447984070bbe1a6c04e8f1703a30b0c80a419b9e0213dc04a901c81ab022c0cb807f020202a42a980d50a4616ac145867101d2267c4d78f410bde04ae29f8f3281ab01fc045821d0aa638f4780810101ca04ac27d8efd0a7e04943b4874f0e36164c80a8f6d133e0d342b982ba8117065c03f810101ca01842f1808b0aa63bf43a787570336140c2d3864d01aa06320cdc0e9133e165c338818c832f03940c5cf6d033503d61a3834d0561039610e876900fe0184011816b01ea178c09283810226062c737892712d60774072832c83170e04092827d0abe0fea089c5511ef503d6011821d0ed201fc06f811304ee42d448f90df0dbe1d6481980b9027a0fdc4848c670d8e1af40cb80f5024e062c765804911ed044e03f855302d6018473789250bbe249c4b58f010046087414687591d2a083c089416b80460bb40cd40f19c7a16e203fc0f100fe3a042e484cd1c7a16e47698287012a0b2a078c07f13f638442d1816b069e03c41a785e307020664061c0c312dd05ae0f7807f80fe08d470889c1069a24f203fc23500fe2b8c77e871b0e2a38fa077c551203901fe077800b00fe168c11a80f19c2227040e88dd880ff03bc74f8e1101be170c11a83a713820a3c111866f032607f40788e89100a01fa077c0ef046a24f2077ce1101be1da4077837f070227046ec90991e0a0a3c164816b079e25bc7ee870112ee394420e821b095e3a22077c7690242384406f832912de3f7477589771dba002411a89c121323c140b583cf083a1094257882b105e3f92054c0a901de3be2061ce8113f6169c2d180c28597150c29e42c9824a34f469f832a858f030c4b741d19e0a0f3c0e840ef815203bc11ac023046907364c9892f12c607340a442358ffe066a077c0ef0152037c49e90991e0a2b8c1478769024a0d341e7832b1fba25dc77e819b0e321fbc4178009083e22644588de6839b1e1c212416b839e076c11a40ef81521ffc0b58023033502a63f380df0152002c2f180ef216a1b7c0b580230eb240cc05c813d07fa0fdc0e68c6704ae135c47440ef80e6040405485e30aa613a400580610fce05ac011875903360bb47378927124a3c044b585df06da3a54107823d01de0dfc0fe8a950b4e1ea20b5c7e71eda19340cd87ef0b8502a63f3821d0ed204940548101051a3db480e819b0fde05ac042834d05730b6480a416b8aa201cc131806112da25bc14280cb057205ac04a90131d5105ae0398263002600a40b542b992da3a2c4b7807300c2169c2df8503002600a40954085a03a0ca4195837f079e07f47d3865d0b7e02142b2428d82021b7c06f80230eb240cc0cd855105fe249c780896b04b23a52054c2770442437c17d80a90b4e0a3215bc01f13810ad6100837f095905e601481db02f23b3a159c92d01c50ac616c83d921950a9e153891a855b24044f18794854f24c407141e78fde079a152c2cf05e20aea151c36112be0fa41ab838b05f20d1416086b51e510a864cd894904e10a7e36983870b5e01143df89ed13de3a2c775823f006204844e7425584b20e040928254853b008c2f18ca71c4a16fc02b828d8c2207f2116c259070204944b78eeb0519013e2d5895f1c5a013c15783571f0a0fb43f087670da61fac116429b9eda3d3214cc6bb2185031e0638004852f3ccc26440bb81be02ea14ac3ed21890a4e2d18e9c83cf0d3c0f3428d858e0632145c5ab12c90a260218fa2850f006450f40b38da602ca141c28f09b10a062fe80de832b1b4c0ca427f80e6173a13ec59f000909ee274903e84e7010481342719f8a0632137c0411099084e020821284d71abc0024269800a0d920bbc6d902ed078e0f1800484cf04041ba42658da63f2a10fd095000904be097821e84bf15447e041bf808206fa12ec3851d99096e35d8ec884b34194002419781be065a113c52f044d095e43580088423154410842519c2216d2127c0df0721093640983de84970ed4002423d91ae001211ac079137908ce4b982328463037c73441b381be) (ReplayFast.packedGroup 6 0x1fc7b6803900520034780852105ce021c04482bb00ae245c0748fdd1c863f541ea87470e3600ba044c07f1eda00e478083cf07d2048c1a5876b065625b4773805704fe0af429f8416810f0034173852100fe3db4708893d1e0a403417e83d500a21d3424e80fa80ff0034044406b8ed20012033c6bb0019016e002876280af0f84014807302020b0c4c6403d823205ea017c76b02460d2c19583cf082e0b0200ac0731236249c00a402580e6267c4d08f3b0bbe00560668001013900360068221001a008c3ac8f0112863ae2006c015004a00bc4b7870101c6003477c402f804a003470880151426066469f4025801a00bc7fd400d805e00342d38c6d004a0034017807f09d2010c2a980570b5203ca012c05b0202009400a803d0aa60154040403d80b600342d3802f004a3ac475b86b1007a0dfc03382d9138225041ec8c6700564234228801f0a8e0614043821880cf01fc006803d0f6a00bc2d38eb70d620054012805b01ea01cc0808f67054e031c3b081db005201cc080827f013214fc16181df0e5a2354553403d805e00342d38eb70dce1ac408e807f004a00540398101120a25b44b78e8b1dce1c0406387610052169c149806d00d213e44068067007a0aba02dc00d0b4e01cc017801504c601fc1c1805b0052048c482896f002631b202dc5a7140a31b2006c073020200bc012801500fe016c34a86cf0da607ac04d8eb71d6205443ac87eb0706171c03589e7124a1ef443290331d2e154479182ed019a033c006800108ee3efc4b68fdd1dce276414b8f010a7e151c0638e95013a049c71e8171004101ae00a807f004a026c1c1806a80b700bc02d808b00e20342045c025005e016c03981011326177c0c68f0102250206021819a80e3010c56a405b804a005403f805b07063aec4f3806b9de608f421a405b80fe1fac012876700b61ee44328b6d00d601fc3b387eb00b61ee443287bf06fe01cc080802f004a005402185530f52066c14482ed024e407c10080390172023c5c3406b80fe1d9c3f5805b0f7221943df837f00e604040178025002a01ac02185530f52066c14482ed010208042c2406b804a01aa02dc02513da3a2c773896500b601ae04a829a80b7009478080730202044c760402f804a005403f8385024a00bc02d85ad011603d404d8a531fae01aa02dc02f004a005403f805b01ea024c038409b8d9e1d64070409380fe00bc00a802500b603d4529896d1d1601b44b78701050a01042d388cb1cde06fc176803901c62a52038ca5312de3bac0208125070a0592036c5211c8638d202dc02f002a049403f808b0b4e16bc02d8e351195016e017820d00fe0054092808b008204041c2810b1e0222bc0498926805f005403f8025005e25b4745823f00b501ae2d68eba80b71d64086402f9c2204942ac8282804b005403f80230fd2009407e8101020a0a3c2db826700a23a7c2a8830a804b01fc3f48023002a00bc01c834d00b6294c7ee802513b227c478b86950d361ae486488af0b4e16bc0148c8b00e6401a02dc015004600bc01c805b1e0a0f3c0358fdd14263fea035c023213220bc1a689770a26109202dc023005e00e44178015069a01fc3f482630ece01cc03586d30aa6016c274804300da039c28280570052029c0ed891b0a3e026a036c5531c1e264c0748979133e1e4c0958f4080d720bc03f801507aa03446368151092219c42e38e790fd21dfc30c881f0c3e378a02dc123001a1fa402b899301d225e44cf8f170d7238f427d853f1e82063202bc6d30c12141201cc2d91fe100be0118f6c802b015c7b6801500ae016c01c83e9054a00bc059807f00e21fa449e810100162dec15d882f00da20e40358b1d0e462baa036c06d163a1c7c45785310a5204d4585405b816601fc03887e900b6015c00587671eda27e436c83010e8e21942a88195012902ce0388057002a02cc37c8fb2816701fc01c82a9102101c602b801500e21af405986f91d81038602a886c816701547b6830113f101c600a80570072067c00a805700720aa449e8101001601fc3f585ad102a01547b68e97026a148c585806d1ae1016e3ac875700fe1fa402b83e9054a24f4080801500723db41548b7b05762044417871b0e32077c58e403987d20a944af82a31d2203841c5402f87d2257c01780391e55015e011875900ae016c03f800b070e0054038810d054208fa038c95f001616bc07840578016016c00a807f00e2169c2d790c70036015c02581a101661b1c35e82af11ee3062059c015001622bc03f4071802a008c3ac805b020201cc0058041041a01c449381dd00fe0e1c138405b8016016c106804100e6040403f85ad070e008c00a875900e2249c0ee80a99d7e009a038c0c9092a032a02dc07f0ece002c3f5829f002a257c0784015801601fc0148121002a1fac2d685a300e2022c79c83510396016a045c10100e601040594071801601fc00a85ad0fd624f415c806380e604042d1812100520d440ed8ecf00b6417c480857b137217ca00ac029001601fc031893d07d204040398f0100e2076c00a80990586303200ac041122e03a479d860b09f2005400b821102b20b02038c2b900c7002c0388041008a018a038c02300160484014807f0ece022c03880731e6a0d440ed8a4f03fe1d64086829f039a08fa045cf010046002c090807f0116)))) (q (q (ReplayFast.packedGroup 6 0x421401e800d00163ac40a883d50a36244c791806100b21fac35d8067891e17c4528406180161dac006801300b21fac35d808900d20dfc1e781c480b3005449c403d80161dac00a801300ee25b474584931eda01e409783f1007a03ac7588151218e171c85f8138807b002c0068015006e048c84290cd16a9005600a818d0026016400a803d074e170c0e381fd00ca006430684f8807b00f4082800b0ed601640098ec50016048c02c800d0696076c527816d1dd20caa02cc015031a0054584806101a213a400582630246029c48d8193005201cc07f805880c300341628082807b064c00ac01500263b1400a81cb001a07fc009828f0a8200f4339810503b2027c73189a700c2164201ec187002600547628013002a088c147803d01be0e9c25683cf1d1212bc36f81ff00160d2c0ed841d12ee3f740e4403d802a004c01e8ec480c316642a88fea807b005474f891300161dac09181cb00260d2c527832b201a38444b685611d160a5200ac0150202018401e811900fa407c12b86391ce501860c38015820201cc009800b04c6048c014806701be0e9c2f186df00c2154c00a819b0b4e1db40d940678052002c091810100e600342a0806b0106027448b891b1dce3054498895900ce021c33981d513ea050411d82430d920d1c10084af13ba004c1ec90230952128c00d886506fe244c3de40878026130410c83d9204612a4251801b10ca01541bf8913108d020e00981d080d7002c0068541054e09fa033c0131ed9009630e86250ac9005627480611c0a2592009c08700ce0054041801300d6009405290cf030d0096035800b0026020c0338043004a037c00a81270ff6012404d81770a65026e00a8067024e002c0028013010600343fd8049106a01ac86f83fd027a02e429983f710c20aac12989e480d7005413680790106019c0068033024e407c0358937014a02f41fe90171ca901ae033901f001a002c00a90df0066020c0098005106a148c09e80b907ee2714680404d869a1f8c12d40258da616a40268e8d0061005604380730106010c009800b00d6148c2a98101002a0e0c36985a9013606f423b8288802b002c0098083010e005401180b30eb2319c0b580250a7e126a059c6df01be004c0418067010e04042a985230086150401282ed0e8a1d3c2c9899f1e7606aa012c0130106019c04381010aa6148c0218e6f1e76267c50a8590802b154c2918043000a0f4404d800d004a0b141768014804b001441a85410dbe037c1e882910e9a0ff409e8cdb10c20fdc6814015906a15041a681011cde00540128f3b080e16447ed85eb04b5026e03583830da616a428c804c810f3fec033c08300ce004c005806b000a008c2d1800d010e026c7088a4f14123b6c0348a1311f210ac21b87e70fd625b406f82f711d223ac12f85230a821d3c335858e813700a400285a3069e048c2748263008601cc0f44087801a00142d1812300f2437c8668c3f03c624dc5fc896d12de0a1438080870136000c1494087839e021a04dc037016a03f40bf40998b4e0dfc0d9408380ce004c00580050bc60e0c3f580830113168c0cb89048107404400681271d6205447fd8e3d0a8200840418089030d024e13c80908113040400981191e4a0fe403e4069869e168c3ee8a1280cf002c0338004809b00141c185a91d75004e0688069031a002c002804d070624144b68fdd13b2019c0f58013001a25dc7458089011e3a7c76d87ff1c4204e43d780b11df5023e07580710b4e0512034c18d001600140268383120a25b40098285187e154c0f2401380160014131818d009a0e0c482896f0246022401480130ffe002c1318123000a0e0c482896f0052004c74f896d1dce00341a98b411a1101360058005031a048c044800d0012008c13180df0bc6170c653820903fa0dfc1ca83a9120a25b44b78ee7044e01a4298808f00520134009c0730025023e0028023006e09b415782d3057e09d47b3843319b9022e1a6826a8113063403c8e110052002c002834f024601ac0c9820701fe07540a0892d125e3f744aa83290656116411c408794260d3c2d188ec80ff16b43f589931d16035c4f68ebb21920dfc4af8cbe80af062454a40399e7603a47198057005201fc35d870f010e00e480f40878e9e3cec07480730a42021c04a83d502021d44070822502f9021e0208eb480ff010452585211d6a01be01d8a4b000e38d202bc04100e600bc090812500ae1c3435d876306ca292c701841900de0f340d7802680af01cc020802f024a048471986970e1e015c80f8521182a03a40208eb50e9e0f5471a875103220a043a1405782423cec01cc551037e009a017c69d0e1a1aa435588f2801b01fc110802f001a03e403f800d044200bc525807f00723c141e7828f1c220034110802f085a0b9c0db900d04ca04343a5803a8073003403f8221005e292c03f8f6d04420404006802f096e10b429082e71e9a06dc01c83d50e8e1d343a78865110e015c60a8e3503821fb402f88e30f7a0e140c340578a4204044cf85990ce238d201cc55300861b54074899f0b223d0478a402f801a0f9c03f8f6d0072076c780802f00ae384449e9099169e293c091834b0ed60cac4b68e8b1dce08fc82b80be80af01fc7b68039001a3c0404482bb00ae245c48d80e91262038c00587631faa16bc5d78070805f) (q (ReplayFast.packedGroup 6 0x41e411b80618d9a06940d181c31e35016e005805b041a09b435b82370d7e1b2c0d281a31f22024415740438ca2002a01cc00b00520034009820d070e010400081210202150401c89170086027402c893f12760a1477980c9120a0bb432740598182002a01cc00b00823df479d81690072032a021c023000a201c0c1891701da00a402140158e9e1d4407040138016004c0208001002a016430589931de625141c2890480b3003400a801300161aec4a284931eda01e41a783d9057a30d441a8f67058625b40e9883d006e3f8c05890010e1e325c2c58aa88073169c46540158016004c0208001128a30d44b68b551d16182a009c00100e6040400a800d0a82004c017891701d201b2017c00b0a82040403980411eda004c48b8e631e76274400b9023202a0f6400d82c3042200e485380cb105a13041008c0e802f002c73189d1122e20d41628038802b002c08080730082000400a800d0a82004c48b80e90c150056005810100e600342a08013002a245c36783d501d219fa00ac00b001a150408080730026245c7ee86c90322294c1a584f9002e408a009c029013a028c0e84001801616b400a80610fd600041c3801300ea072c60b802f135d004e03087eb0ece01642d18015001a004c82d402f8ffe00ba030c00b0002016c00a812103961b2435b83d5022a4352017c00b01d23df411f816300a2158483f4001802a3b1400a893d001600542d68121070a0d2c529896d12de3a2c7758701047e05940b180e30002080468681088033007c1a24015801616b40908041002a0e1c10681b10ca224fc49d8f7d12923a2c1428979135e27c44b280190ece1fac2d18ebb0bea17cc34a85890ade1e54065835100e6283200cc05b0119005600580410b5a048400a852100be00643b387eb0b4601642fa89af13623df460a897910fa05940b0837f040201841eb84c10946129c4328f770d2a1e3c0108737105620b4102849a8033002c2d6801500be0064017876306be1062017c00b0b5a00540208121070a059449f8e8b12ca14a409d800b008204842d6838502ca24ec7798a53068e00641f186c9002a017c017813f13ba28ac85b402f8016006402081210b5a0e140b2893b1de6294c1a386c91efa26bc00a852113ba17d200cc00b001a00542d6805f008200644a2800b0b5a04841c2876b1e1a01da00cc00b0082048401480730a820b14364827f122e398c7ee89d1026220ac0174015801601042d6812100321d9c3f585a300b2003435d806107ae0054031837f02ca24ec7be8979135e1e543c78a51068e07c470d406380160f5c2d180410242018c1a3879513b227847be89b710fa05842f984c1040219c43814063867e00963599078802b002c1f186bb024200a42a08101002a417c1a381cf1c3600947cc878e80c3002c031894480b3002c2d185ad070a01261a782c71209006600580410b5a048400c8165127e3a2c4b286c907aa07d4005800d008204842d6801902ca24fc49d8ef31dce39fc3b58a53065a0d1c1a583cf07c6124c012c0290202063c26081ba803300645aa402180aa21a200cc00b001a0e143b1837f1cfe0104039903d004a008400c90848087076c72c4025801600a409081db058a028448d89310282038c833402180161b2401485ad0242076c1628143117224cc1bf83851dce1d8c1f480a1068a14fc00c84f6802b002c09082ad028d004e00580290242076c2ab8f490285002e00980150042002c1d385c303fa183408f400b804206340128013002a01d47a9800b0ed602fc590800d00861f7c1734043804a004c00a807500161dac05f8b21001a1f7c5aa4021804a005403a8e9f0086049c01980208087005400980251d3e01d405f8b210ce6072c7a9855101fa0a3c111800b0092016406f83a70dbe12b41e78043133e268c7ee89b314261db405d4059804a00540098e9f00ea072c7a9856112260a52024c015004a004c03a80bf16423a7c33981cb1ea6154407e80e9133e010e2c8853f027100960128058807b019483c4025807a1b7c00983a7002a00340058403004a064c2e1866f097207f412788310fce1da435d834d0f22278c4c0841f1eda01e47884025807a010c0938025002a004c77e901d0ff6012427e4025801a00f40218061106a002c1a685e30a46049c00a8013074e037c80f83fd017200944308c9700f23db43fd82bd097a0f1c1e1864d03023a22030c6df00260e9c3b68a4b0366044433a404380160054201800d0086168c47c404390aa00f601e80430319016600a80131cc1010e01e8127002a004c02c80430da616a4018899312f23db43fd804900c2292c29982e700f5018600a807900263db415e800b0fd6222202cc015202200f601e80590326040c068801307c600541a4901b02fd016601e81eb01a2002c3b58015001a01dc4b68fdd1d16276407588d3011e2d5201ec01500b203f40818037007a411202cc015002600f41f180590b52406c3d4405980c2148401e8015001a002c758815107aa02544898e3b00d601643f586bb0b46019a035c91300161dac00680130432130402c87eb0d76168c044848f00d20dfc4f083cf136e129c756805480c3004c01e83e3002a00dc005876b210a018402186d30b52148c2a987a90a0e0a24176899301d2080477989af1dc205d402a8b8706fe20a2030c015006e) (ReplayFast.packedGroup 6 0x4005801300f23db415e82c3203a154477e874f00723eec092800d00761aec41a834d0ed23d0c4b68fdd1d163f8c4ec870f13860bbc41e403b8002091480e40398026251400580010062004c0908f4312da3f8c745800d219a168c01f88350d761b7c03c8f6d01de005415e82c30e1e1c1c41e869f0a42141471a4035800217142e486308067000400586df04ba00bc77a8324805f0004005821704160dfc7fc40138002004c7dd800b00020494018834d0ed2003416286bb106a3bf4017874f0a821c3c4e389cb1fba101c1958791149e1f9c042402f8002002c0178031001a20d435d82c51dfa40743a785510a82148c387899909a100be0098031001a38f416285410016000441a86bb0dbe407400a809509fe1c3a009c013003300044b9839b07d200647d440138002003401881570052004c01782b30016098c0148fdd04f640a4509402f800240744fd8095005d00c600088548027002c2d18ecf1e92096a008c00107d208ca003c0df0003002c0008007008a16bc3698031133625240088013006630fc80c8a0c8067004473080138016000400380450b5e1b4c0188013070e266c4a48faf004d004e00580110002001c02285af0da600c44c98ef300661d9c4a28125070a004a019c00b00020c84216800b0022000400380450b5e1b4c01889931de604943b5801388060cb2008c00b0002001c02285af0da600c44c98ef30066204c009801100ba1d9c82d8125015500ce0058001000e01142d786d300623a2c4f6899b1292264c7798013070e092c0da8ebb04e1005e13484188027004449e800b0002001c02285af0da600c44c98ef3024a0e1401c40118016000400380450b5e1b4c018899b129200441c3820d02c500460058001002201cc00380450b5e1b4c018899b03c200341f4812d00fe015a008c00b0002001c02285af0da600c44cd894919ad001e0088b4f1c6a002c0088001002e001c2028005149e0e1c3b58125065a25bc4db8c8b0b4e2d3c29087eb0025005e005801700221584028800700460f5401a8a091e8a426c1f2887b0456092200bc001002e257c008800700460034000810d0ffe16e43af814e802f00342a0801103fe001c00280670e9e0432008c001002e00cc4ed8017000e00cc000876b0076029413685a7218e012c08d80108067002c00b8007041a003400081010a8200cc029895f0296004408c81f914c638f471a879f0c0d014e0058101000e08341c383af20420042019c00b001a15040808007041a00042d68027023207e43398a6914c629ac0a68310802f002c00383870002005c019895f0022002c08181f9096208341368ecb0096046c52f903714b500ce00580170066001c1068041070e04947788f42807702bc0054017801a00cc00081010a82005c06c816c8067002c003820d070e003400080051216009c25880330342024c1d940338016040c2d68ebf0ce63a4a003c0071d8a001c2b08b4f07aa0034035800d0066001c14785611fd638842a08067127900ce0038561001a2d3c1ea806b001600041908007051e15840068feb00a206e46458b4f0a42099c49e803b12da38d40a680328077002c09280398ed602aa019c001096e003417b8599007619ac33986710a9e0154644815a800f001c4a2800b00b21d9c003804100020e140378039203e014c01382030066180c86340338016374c019801d0dfd014e00580010072407c290838500b216b43f580111d7e1c2c59f4039801601bc1f18001000e374c1c280590ece00cc2a8806500a6169c01c40538002014c54a40658016154403783e3000216b4032406f8016049402c8001000e00cc1ea800d1e863f747b68079002a0af44ec82c31112019c3f58e3510150166000800707aa003402c901f00d73db4136874d0e8e39ac02a406580a6009a02cc0010265014e00582030206014a003c00b00820f54006800100e6016c02c80950202150471a8eef0a52017c03287eb00d6001c04e8917002e3df440980a880d704045758b291851019600583d51dde00342a0805b000201bc0da809d04c6049448b8e6311e61a744e886a91eda3fac3844059801a0004080854100b2019476086b300d6383454a806d802e07640b6406b80160194000901f0aa2016473986070c8238f43b3810100e60e1401c85a70986014a01cc00b0082431c00e80391529019e005800d0d7620d41a6870f1ed6294a032c00b001a016400085410202016c0398e3d09f21acc0328e0d002e02740038e7280cb002c000901f0aa204941c289cd004d018e35d882d0ce219b4387405380160104029405b85860b1480a40598002292a01cc2030dfd004e59f80268023000401340038426009a000c00b0242000c00881170001004600580030022000600980011c69004e00580030242004c08b8b4e8027002c0018b4f002308fc4c98ef30505000e00580010242004c300800b002601040908059001600e4006807304da000446980110006004c1c380230082048402d876700c624ec497897901ba28341138351106a1e4483c806103ae38aa02dc00b001a0f540908005141a010c7be895300b500e6005801300020484300803880b316bc2a986d31ee2273a01cc00b0072003400983870002016441b8063127e0a1428e817c80c7002c28a801280b3002c1068023044e01647be895304da))) (q (ReplayFast.packedGroup 6 0x4400380030ac23d12009c0310016000c00285a3002616ac82d800d0062002c1c0804880270004001800f00162d3c2948e810b4e017c0098973027600b2009c00d001600c4001800107020d3c06189048023000436f400f804600360028ec50007002c00280070006004c41b820d001e0044081800d019e1544052822f203d00360058005001e0034009c00500063982008c00f004d000e0058001000e010403981010006083436f801100660c140654011800a002c001800f001b09341068041124e07740af81250021000e0058005000201cc020800d0dbe004c2a0805b002a148471a85530006249c4928947139214143fe8e3302aa093a00ac00b000a0004006800f020e3a82009c00700021b7c006810100e6003c009901f0e8606dc290874f05da38f47808e3509f6154c0bf853f1e7633f2009c007000a0034007810100e615440018f3b133e38f47d98f0109f6148429f85910b261d3c78a8b44801b000480e800d00e6154404a805513360784001c00b001e000a006c001000a001c005800f203e154436f8101001a0f6400a8f6d0a82016c1838a4b00c600ac254859d0452009a008c001000a3f1a007c005001e005c506400f8016000400885530026083401184e9001e04840208073005204040658927124a251c05390b70d4a25cc7978070802f002c00b8013024206b200bc0050002003c06d8013800a398400380110aa6004c08080810031004e0028001001e1db42d987f90832111480a4011801e00ec0028001001e389400d9022801f002c00885ab001e1b5c4c4400f800a000400580110b56003c090839b07ae1b5c0094011800a003c506800b000204840078973099a004400b893f050a002c000800700e6083402081010066032c17685511fda214200bc00b0002012a008c0010016001426680110b46003c4b9812120a60e6c70483d70462055c00e801f026e085c2d385c90fce004c49d8f7d125e26bc76785f3005204e485f86710251004e0058005000e0104137816109823292008c00f000a00041af801100461fd40b9400f8016000402081b1001a00c41a785a30ed2003c00b85ab0dbe00843f38013004a14842a98055132603a44bc89af1fbe0a62010c0050016001c00b85ab00621da42d1800d0d7606c4034848f01120f3c4ec837f1efa38740628ca4802f00140058001001e00c42d1800d0d7606c402084cd07c6005c290809500421f9c02f848f011205744ec89e1036e3cec4db82ed01a617e42bb80c8804300040058007001a00c4007804103621aec2668017012a38ec293852900263d6c3a186fd03520014003802b00421a14056402180020014003802b0eea00843eb803507b6085425340218002002c09d81fc802f000400587690b46048401280130fce01a42478089079e27644f0837f1efa26dc01e85a70be629440b0867104020082009c00b0002048410b802f06fe424a007c0050002002c00380310ed2168c1a7800d03620484020807300523b3c00787b101ee24b43f3837f00563df47ee81fd1426169c1e78ca502c1003e00585a3069e07bc7674005801e00040058017000a004c01f822c800b0014007c0010026008c00b8ca712e600b41cf8833001e003436f8a091c221ffc42881ed057a0ce4366816f05d6011c3fd40058002002c0908013002e00fc004800f149e00347108259000a0e041a6821f12de3f7441a8eeb12ee057c212841f0402073c0ed84af1642098200bc001001600dc00780430a4600e44b9801712be38f400980231c221ffc428833503da1b34360804e80870004006800f06cd00e60058001006e004c0078a4f001a0e040a98366806f001c000800b001e072c01b89730242003436f8f4506ce06442a880450b46134406a899b0fce25240174037801a004c00285a30071003e0058001001a1b7c0098041041a003c028803700a6009c12381910206150403640378002002c009820d0082003400780510aa6008c1138ca70dbe048401b89730322395c76a802d106a1aec2d3837f02d224fc7be8e8b1dce3f8c4a980710a061a7c290883d04fe1c14136858b098e018201bc00b0086004a007c0010016001c0268973006e004c10680410dbe009c2588673020609044a98f7d1e76015c00785e6809b002c006801304b200141a687691fba20d435d827313b2013201bc00b0002004c09081b112e6015c49f8e8b006e154c02a40578016000436f80130097194404c81a6806f00040058013036225cc090820d0082003436f802310a2064435c86cd0d8220d41a885a300ae09b401b805d02c224ec49789791d9e1e643f3802d04160e3c2e4804b0a520164108819c80bb002c00089730b4e2d8c05b81b280b30004005801303621b7c0c88351001a20d44b988510d9a083408783b7200242045bf405780160d440068073058a04040bc40178002004c01187f5002d01567ff800a80a7002c12a8012808709641c0896f1dd6010a028c0010016004c072812504b20e04778403b80020a7407240398016004c1c0808a8067025c00540138002002c0098039001a3eec77e901d00f209b47b6812508061d3c2a882bd05860b4c01d80330d7620d41a687691e8625b47f187070e1e1a7c29f883d1bae148447a40338016000401f81250dbe1db43fc82170342067c1d28033055e0d1c35f89208077) (q (ReplayFast.packedGroup 1 0x1c0078001001200145048e1104a23b6c21588ea8003002c000800f194d0026004800b800a00040098fc7000a003400580030026004412683ea8023) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529931 : (runProg 6 (evenMask 217) (s529931,get4 s529931 0) p529931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z992 := (m.upC 19 0 [18, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h55 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have good : Claims4 f s529931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3085,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z3886,Z724,Z724⟩,⟨Z1504,Z5342,Z1504,Z1504⟩,⟨Z2276,Z5883,Z2276,Z2276⟩⟩,⟨⟨(R u65 Z233 65),(R u119 Z3252 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z972 84),Z4793,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1574,(R Z5514 u106 106),Z1574,Z1574⟩,Z2473⟩,⟨⟨(R u40 Z357 40),Z3324,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u119 (R u85 Z1171 85) 119),(R Z4884 u106 106),(R u119 (R u85 Z1171 85) 119),(R u119 (R u85 Z1171 85) 119)⟩,⟨Z1786,Z5670,Z1786,Z1786⟩,Z2748⟩,⟨⟨Z556,Z3604,Z556,Z556⟩,⟨Z1353,Z5236,Z1353,Z1353⟩,⟨(R u40 Z2044 40),Z5786,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2946⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 Z3141 109),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z764,Z4271,Z764,Z764⟩,⟨Z1523,Z5374,Z1523,Z1523⟩,(R u109 Z2320 109)⟩,⟨⟨Z272,Z3275,Z272,Z272⟩,⟨(R u84 Z1015 84),(R Z4819 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1598,(R Z5566 u106 106),Z1598,Z1598⟩,(R u49 Z2496 49)⟩,⟨⟨(R u1 Z408 1),Z3380,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z5058,Z1235,Z1235⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,Z2779⟩,⟨⟨(R u76 Z607 76),Z3690,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1383,Z5266,Z1383,Z1383⟩,⟨(R (R Z2133 u97 97) u106 106),Z5815,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3191,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z802 u12 12),Z4757,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1541,(R Z5424 u106 106),Z1541,Z1541⟩,(R u109 Z2364 109)⟩,⟨⟨Z300,Z3291,Z300,Z300⟩,⟨(R (R u85 (R Z1075 u81 81) 85) u117 117),Z4841,(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R u85 (R Z1075 u81 81) 85) u117 117)⟩,⟨Z1635,Z5603,Z1635,Z1635⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R Z480 u12 12),Z3428,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1285 u81 81),Z5122,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u40 Z1940 40),Z5738,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u119 Z2833 119)⟩,⟨⟨(R u109 Z654 109),Z3764,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1429 84),Z5289,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2224,Z5834,Z2224,Z2224⟩,Z3024⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3209,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z827,Z4774,Z827,Z827⟩,⟨Z1558,Z5482,Z1558,Z1558⟩,(R u109 Z2421 109)⟩,⟨⟨Z334,Z3308,Z334,Z334⟩,⟨Z1118,Z4868,Z1118,Z1118⟩,⟨Z1655,Z5639,Z1655,Z1655⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R Z534 u12 12),Z3530,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨(R u119 Z2022 119),Z5758,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2881⟩,⟨⟨Z697,Z3848,Z697,Z697⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨Z2244,Z5865,Z2244,Z2244⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3094,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z735,Z3891,Z735,Z735⟩,⟨Z1508,Z5354,Z1508,Z1508⟩,⟨(R u76 Z2286 76),Z5889,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z249,Z3260,Z249,Z249⟩,⟨(R u20 Z1000 20),Z4800,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1578,Z5519,Z1578,Z1578⟩,(R Z2482 u104 104)⟩,⟨⟨Z381,Z3329,Z381,Z381⟩,⟨(R u20 Z1200 20),Z4890,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1791,(R Z5688 u106 106),Z1791,Z1791⟩,Z2757⟩,⟨⟨(R u76 Z593 76),Z3613,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1366,Z5242,Z1366,Z1366⟩,⟨(R u40 Z2048 40),Z5792,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2959⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3153 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z772,Z4451,Z772,Z772⟩,⟨Z1527,Z5387,Z1527,Z1527⟩,(R u109 Z2324 109)⟩,⟨⟨Z284,Z3279,Z284,Z284⟩,⟨(R u84 Z1019 84),Z4824,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1603,Z5574,Z1603,Z1603⟩,(R u49 Z2500 49)⟩,⟨⟨(R u65 Z437 65),Z3386,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1259,Z5072,Z1259,Z1259⟩,⟨(R u98 Z1848 98),Z5721,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2783 u117 117)⟩,⟨⟨(R u76 Z613 76),Z3708,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1387,Z5274,Z1387,Z1387⟩,⟨Z2197,(R Z5820 u106 106),Z2197,Z2197⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3197,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z808 76),(R Z4761 u106 106),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1546,Z5438,Z1546,Z1546⟩,(R u45 Z2383 45)⟩,⟨⟨Z321,Z3295,Z321,Z321⟩,⟨(R Z1101 u21 21),Z4851,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z1640,Z5619,Z1640,Z1640⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z484,Z3451,Z484,Z484⟩,⟨Z1292,Z5139,Z1292,Z1292⟩,⟨(R u98 Z1968 98),Z5744,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u119 (R Z2837 u117 117) 119)⟩,⟨⟨(R u109 Z663 109),Z3811,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5298,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2232,(R Z5844 u106 106),Z2232,Z2232⟩,Z3029⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3233 u55 55),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u20 Z897 20),Z4778,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1562,Z5486,Z1562,Z1562⟩,Z2433⟩,⟨⟨Z343,Z3312,Z343,Z343⟩,⟨Z1122,Z4872,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u20 Z2648 20)⟩,⟨⟨Z538,Z3555,Z538,Z538⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨(R u40 Z2032 40),Z5765,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u49 Z2902 49)⟩,⟨⟨Z703,Z3853,Z703,Z703⟩,⟨(R u85 Z1484 85),Z5315,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2253,Z5869,Z2253,Z2253⟩,Z3053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3100,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z748,Z4015,Z748,Z748⟩,⟨Z1513,Z5365,Z1513,Z1513⟩,(R u45 Z2307 45)⟩,⟨⟨Z262,Z3267,Z262,Z262⟩,⟨(R u84 Z1007 84),Z4808,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1587,Z5537,Z1587,Z1587⟩,(R Z2486 u104 104)⟩,⟨⟨Z393,Z3334,Z393,Z393⟩,⟨(R u84 Z1215 84),Z4895,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1799,Z5698,Z1799,Z1799⟩,Z2771⟩,⟨⟨(R u76 Z597 76),Z3642,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1373,Z5246,Z1373,Z1373⟩,⟨(R u40 Z2052 40),Z5805,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2968⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3173,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z776,Z4675,Z776,Z776⟩,⟨Z1531,Z5395,Z1531,Z1531⟩,(R u109 Z2328 109)⟩,⟨⟨Z289,Z3283,Z289,Z289⟩,⟨(R u85 Z1051 85),(R Z4831 u106 106),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1609,Z5579,Z1609,Z1609⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z446 65),Z3415,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1264,Z5093,Z1264,Z1264⟩,⟨(R u98 Z1859 98),Z5726,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u119 Z2819 119)⟩,⟨⟨(R u76 Z617 76),Z3726,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1391,Z5281,Z1391,Z1391⟩,⟨Z2212,Z5826,Z2212,Z2212⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3201,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z812,Z4765,Z812,Z812⟩,⟨Z1550,Z5460,Z1550,Z1550⟩,(R u45 Z2396 45)⟩,⟨⟨Z325,Z3299,Z325,Z325⟩,⟨(R u85 Z1107 85),Z4857,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1645,Z5627,Z1645,Z1645⟩,(R u49 Z2577 49)⟩,⟨⟨(R u76 Z497 76),Z3467,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1307,Z5145,Z1307,Z1307⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,(R u40 Z2854 40)⟩,⟨⟨Z674,Z3817,Z674,Z674⟩,⟨Z1448,Z5302,Z1448,Z1448⟩,⟨Z2236,Z5854,Z2236,Z2236⟩,Z3035⟩⟩,⟨⟨⟨Z194,(R u119 Z3239 119),Z194,Z194⟩,⟨(R u84 Z923 84),Z4782,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1566,Z5500,Z1566,Z1566⟩,(R u40 Z2452 40)⟩,⟨⟨Z347,Z3316,Z347,Z347⟩,⟨(R u85 Z1157 85),(R Z4876 u106 106),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u98 Z1757 98),Z5648,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u76 Z544 76),Z3561,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1333,Z5206,Z1333,Z1333⟩,⟨(R u40 Z2036 40),Z5776,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z711,Z3857,Z711,Z711⟩,⟨(R u85 Z1488 85),Z5322,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2264 u12 12),Z5873,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z756,Z4203,Z756,Z756⟩,⟨Z1519,Z5369,Z1519,Z1519⟩,(R u109 Z2316 109)⟩,⟨⟨Z268,Z3271,Z268,Z268⟩,⟨(R u84 Z1011 84),Z4812,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1592,Z5560,Z1592,Z1592⟩,(R u49 Z2492 49)⟩,⟨⟨(R Z403 u104 104),Z3373,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u84 Z1225 84),Z4899,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1813 u97 97),Z5704,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2775⟩,⟨⟨(R u76 Z602 76),Z3649,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1379,(R Z5261 u106 106),Z1379,Z1379⟩,⟨(R u40 Z2056 40),Z5811,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3185,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z798 u12 12),Z4752,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1536,Z5408,Z1536,Z1536⟩,(R u109 Z2357 109)⟩,⟨⟨Z296,Z3287,Z296,Z296⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4835,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1622,Z5592,Z1622,Z1622⟩,Z2522⟩,⟨⟨Z455,Z3422,Z455,Z455⟩,⟨Z1273,Z5113,Z1273,Z1273⟩,⟨(R u109 Z1906 109),Z5730,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u119 Z2823 119)⟩,⟨⟨Z639,Z3732,Z639,Z639⟩,⟨(R u20 Z1405 20),(R Z5285 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2220,Z5830,Z2220,Z2220⟩,Z3020⟩⟩,⟨⟨⟨Z139,Z3205,Z139,Z139⟩,⟨(R u76 Z820 76),Z4770,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1554,Z5470,Z1554,Z1554⟩,(R u109 Z2411 109)⟩,⟨⟨Z330,Z3303,Z330,Z330⟩,⟨(R u85 Z1111 85),Z4863,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1651,(R Z5633 u106 106),Z1651,Z1651⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨Z525,Z3472,Z525,Z525⟩,⟨Z1318,Z5166,Z1318,Z1318⟩,⟨Z2016,Z5753,Z2016,Z2016⟩,(R u119 Z2868 119)⟩,⟨⟨Z685,Z3842,Z685,Z685⟩,⟨(R u85 Z1475 85),Z5306,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2240,Z5860,Z2240,Z2240⟩,Z3044⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3244,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z967 84),Z4787,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1570,Z5505,Z1570,Z1570⟩,Z2458⟩,⟨⟨Z351,Z3320,Z351,Z351⟩,⟨(R u85 Z1166 85),Z4880,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5656 u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 Z548 76),Z3599,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1337,Z5224,Z1337,Z1337⟩,⟨(R u40 Z2040 40),Z5781,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z719,Z3875,Z719,Z719⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨(R Z2268 u12 12),Z5877,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3086,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z729,Z3887,Z729,Z729⟩,⟨Z1505,Z5346,Z1505,Z1505⟩,⟨(R u76 Z2277 76),Z5885,(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u119 Z3254 119),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R Z988 u81 81),Z4795,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1575,Z5515,Z1575,Z1575⟩,Z2474⟩,⟨⟨(R u40 Z362 40),Z3325,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u119 Z1174 119),(R Z4885 u106 106),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,Z2749⟩,⟨⟨Z557,Z3608,Z557,Z557⟩,⟨Z1354,Z5238,Z1354,Z1354⟩,⟨(R u40 Z2045 40),Z5787,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2949⟩⟩,⟨⟨⟨Z35,(R u109 Z3143 109),Z35,Z35⟩,⟨Z767,(R Z4443 u106 106),Z767,Z767⟩,⟨Z1524,Z5382,Z1524,Z1524⟩,(R u109 Z2321 109)⟩,⟨⟨Z273,Z3276,Z273,Z273⟩,⟨(R u84 Z1016 84),Z4820,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1600,(R Z5568 u106 106),Z1600,Z1600⟩,(R u49 Z2497 49)⟩,⟨⟨(R u1 Z414 1),Z3382,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1236,Z5062,Z1236,Z1236⟩,⟨(R u40 Z1823 40),Z5716,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2780⟩,⟨⟨(R u76 Z609 76),Z3691,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1384,Z5271,Z1384,Z1384⟩,⟨Z2152,Z5816,Z2152,Z2152⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3193,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z803 u12 12),Z4758,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1543,Z5434,Z1543,Z1543⟩,(R u109 Z2365 109)⟩,⟨⟨Z308,Z3292,Z308,Z308⟩,⟨Z1076,Z4844,Z1076,Z1076⟩,⟨Z1636,Z5607,Z1636,Z1636⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z481 u12 12),Z3430,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1286 u81 81),Z5127,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1956 98),Z5739,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u119 (R Z2834 u117 117) 119)⟩,⟨⟨(R u109 Z657 109),Z3771,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1431 84),Z5290,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2225,Z5835,Z2225,Z2225⟩,Z3025⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3210,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4775,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1559,Z5483,Z1559,Z1559⟩,(R u109 Z2422 109)⟩,⟨⟨Z335,Z3309,Z335,Z335⟩,⟨Z1119,(R Z4869 u106 106),Z1119,Z1119⟩,⟨Z1656,Z5640,Z1656,Z1656⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R Z535 u12 12),Z3531,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1323,Z5184,Z1323,Z1323⟩,⟨(R u119 Z2023 119),Z5762,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2892 u104 104)⟩,⟨⟨Z699,Z3849,Z699,Z699⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨Z2245,Z5866,Z2245,Z2245⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3095,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z738,Z3892,Z738,Z738⟩,⟨Z1509,(R Z5356 u106 106),Z1509,Z1509⟩,⟨(R u76 Z2287 76),Z5890,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z256,Z3264,Z256,Z256⟩,⟨(R u20 Z1001 20),Z4801,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1579,(R Z5525 u106 106),Z1579,Z1579⟩,(R Z2483 u104 104)⟩,⟨⟨Z382,Z3330,Z382,Z382⟩,⟨(R u84 Z1209 84),Z4891,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1796,(R Z5690 u106 106),Z1796,Z1796⟩,Z2758⟩,⟨⟨(R u76 Z594 76),Z3614,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1368,Z5243,Z1368,Z1368⟩,⟨(R u40 Z2049 40),Z5793,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2962⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3158,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z773,Z4459,Z773,Z773⟩,⟨Z1528,Z5388,Z1528,Z1528⟩,(R u109 Z2325 109)⟩,⟨⟨Z286,Z3280,Z286,Z286⟩,⟨(R u84 Z1020 84),Z4826,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1604,Z5575,Z1604,Z1604⟩,(R u49 Z2501 49)⟩,⟨⟨(R u65 Z440 65),Z3390,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1260,Z5073,Z1260,Z1260⟩,⟨Z1852,Z5722,Z1852,Z1852⟩,(R Z2784 u117 117)⟩,⟨⟨(R u76 Z614 76),Z3716,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨Z2198,Z5823,Z2198,Z2198⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3198,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z809 76),Z4762,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1547,Z5439,Z1547,Z1547⟩,(R u45 Z2393 45)⟩,⟨⟨Z322,Z3296,Z322,Z322⟩,⟨(R u85 Z1104 85),Z4854,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1641,Z5622,Z1641,Z1641⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z485 u12 12),Z3454,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1294,Z5140,Z1294,Z1294⟩,⟨(R u98 Z1969 98),Z5745,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u119 Z2838 119)⟩,⟨⟨(R u109 Z664 109),Z3813,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1438 84),Z5299,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2233,(R Z5847 u106 106),Z2233,Z2233⟩,Z3031⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3234,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z920 84),Z4779,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1563,Z5487,Z1563,Z1563⟩,Z2435⟩,⟨⟨Z344,Z3313,Z344,Z344⟩,⟨Z1128,Z4873,Z1128,Z1128⟩,⟨(R u98 Z1750 98),Z5644,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u76 Z539 76),Z3557,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1330,Z5195,Z1330,Z1330⟩,⟨(R u40 Z2033 40),Z5766,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u49 Z2908 49)⟩,⟨⟨Z708,Z3854,Z708,Z708⟩,⟨Z1485,Z5316,Z1485,Z1485⟩,⟨Z2254,Z5870,Z2254,Z2254⟩,Z3055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3101,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z751,(R Z4023 u106 106),Z751,Z751⟩,⟨Z1514,(R Z5366 u106 106),Z1514,Z1514⟩,(R u109 Z2313 109)⟩,⟨⟨Z264,Z3268,Z264,Z264⟩,⟨(R u84 Z1008 84),Z4809,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1589,Z5540,Z1589,Z1589⟩,(R Z2487 u104 104)⟩,⟨⟨Z400,Z3335,Z400,Z400⟩,⟨(R u84 Z1219 84),Z4896,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1800,Z5699,Z1800,Z1800⟩,Z2772⟩,⟨⟨(R u76 Z598 76),Z3644,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨(R u40 Z2053 40),Z5807,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3175,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z777,Z4681,Z777,Z777⟩,⟨Z1533,(R Z5400 u106 106),Z1533,Z1533⟩,(R u45 Z2330 45)⟩,⟨⟨Z293,Z3284,Z293,Z293⟩,⟨(R u85 Z1052 85),Z4832,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1610,Z5584,Z1610,Z1610⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z447 65),Z3417,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1265,Z5101,Z1265,Z1265⟩,⟨(R Z1869 u104 104),Z5727,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u119 Z2820 119)⟩,⟨⟨Z618,Z3727,Z618,Z618⟩,⟨Z1392,Z5282,Z1392,Z1392⟩,⟨Z2215,Z5827,Z2215,Z2215⟩,Z3006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z814 76),Z4766,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1551,Z5462,Z1551,Z1551⟩,(R u45 Z2397 45)⟩,⟨⟨Z326,Z3300,Z326,Z326⟩,⟨(R u85 Z1108 85),Z4858,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1646,Z5629,Z1646,Z1646⟩,(R u49 Z2589 49)⟩,⟨⟨(R u76 Z499 76),Z3469,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1309,Z5146,Z1309,Z1309⟩,⟨(R u40 Z1984 40),Z5749,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u40 Z2856 40)⟩,⟨⟨Z676,Z3823,Z676,Z676⟩,⟨Z1453,Z5303,Z1453,Z1453⟩,⟨Z2237,Z5855,Z2237,Z2237⟩,Z3037⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3241,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z924 84),Z4783,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1567,Z5501,Z1567,Z1567⟩,(R u40 Z2453 40)⟩,⟨⟨Z348,Z3317,Z348,Z348⟩,⟨(R u85 Z1158 85),Z4877,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5649,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u76 Z545 76),Z3568,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1334,Z5213,Z1334,Z1334⟩,⟨(R u40 Z2037 40),Z5778,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z713,Z3858,Z713,Z713⟩,⟨(R u85 Z1490 85),Z5323,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2265 u12 12),Z5874,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3108 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,Z4253,Z758,Z758⟩,⟨Z1520,Z5370,Z1520,Z1520⟩,(R u109 Z2317 109)⟩,⟨⟨Z269,Z3272,Z269,Z269⟩,⟨(R u84 Z1012 84),Z4813,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1593,Z5561,Z1593,Z1593⟩,(R u49 Z2493 49)⟩,⟨⟨(R Z404 u104 104),Z3375,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u84 Z1226 84),Z4900,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1814 u97 97),Z5708,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2776⟩,⟨⟨(R u76 Z603 76),Z3651,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z5812,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2973⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3186,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z799 u12 12),Z4753,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1537,Z5409,Z1537,Z1537⟩,(R u109 Z2358 109)⟩,⟨⟨Z297,Z3288,Z297,Z297⟩,⟨(R (R u85 (R Z1071 u81 81) 85) u117 117),Z4836,(R (R u85 (R Z1071 u81 81) 85) u117 117),(R (R u85 (R Z1071 u81 81) 85) u117 117)⟩,⟨Z1629,Z5593,Z1629,Z1629⟩,(R u49 Z2527 49)⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨Z1274,Z5116,Z1274,Z1274⟩,⟨(R u109 Z1912 109),Z5731,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u119 Z2830 119)⟩,⟨⟨(R u109 Z648 109),Z3756,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 Z1422 84),Z5286,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2221,Z5831,Z2221,Z2221⟩,Z3021⟩⟩,⟨⟨⟨Z141,Z3206,Z141,Z141⟩,⟨(R u76 Z821 76),Z4771,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1555,Z5477,Z1555,Z1555⟩,(R u109 Z2412 109)⟩,⟨⟨Z331,Z3304,Z331,Z331⟩,⟨(R u85 Z1112 85),Z4864,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1652,(R Z5635 u106 106),Z1652,Z1652⟩,(R u113 Z2603 113)⟩,⟨⟨Z530,Z3473,Z530,Z530⟩,⟨Z1319,Z5168,Z1319,Z1319⟩,⟨(R u119 Z2019 119),Z5755,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z2870 119)⟩,⟨⟨Z688,Z3843,Z688,Z688⟩,⟨Z1476,Z5307,Z1476,Z1476⟩,⟨Z2241,Z5861,Z2241,Z2241⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u119 Z3245 119),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z968 84),Z4788,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1571,Z5506,Z1571,Z1571⟩,Z2467⟩,⟨⟨Z352,Z3321,Z352,Z352⟩,⟨(R u119 (R u85 Z1168 85) 119),Z4881,(R u119 (R u85 Z1168 85) 119),(R u119 (R u85 Z1168 85) 119)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5658,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,Z2675⟩,⟨⟨Z550,Z3601,Z550,Z550⟩,⟨Z1338,(R Z5228 u106 106),Z1338,Z1338⟩,⟨(R u40 Z2041 40),Z5782,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u113 Z2937 113)⟩,⟨⟨Z721,Z3879,Z721,Z721⟩,⟨Z1501,Z5331,Z1501,Z1501⟩,⟨Z2273,Z5879,Z2273,Z2273⟩,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z730,Z3888,Z730,Z730⟩,⟨Z1506,Z5347,Z1506,Z1506⟩,⟨(R u76 Z2278 76),Z5886,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u119 Z3255 119),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u20 Z992 20),Z4796,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1576,Z5516,Z1576,Z1576⟩,Z2477⟩,⟨⟨(R u40 Z368 40),Z3326,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u119 Z1175 119),(R Z4886 u106 106),(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1788,Z5682,Z1788,Z1788⟩,Z2755⟩,⟨⟨Z564,Z3609,Z564,Z564⟩,⟨Z1357,Z5239,Z1357,Z1357⟩,⟨(R u40 Z2046 40),Z5790,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2952⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3147 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z770,Z4447,Z770,Z770⟩,⟨Z1525,Z5385,Z1525,Z1525⟩,(R u109 Z2322 109)⟩,⟨⟨Z277,Z3277,Z277,Z277⟩,⟨(R u84 Z1017 84),Z4821,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1601,(R Z5569 u106 106),Z1601,Z1601⟩,(R u49 Z2498 49)⟩,⟨⟨(R u1 Z420 1),Z3384,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1256,Z5065,Z1256,Z1256⟩,⟨(R u98 Z1846 98),Z5717,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z2781 u117 117)⟩,⟨⟨(R u76 Z610 76),Z3692,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1385,Z5272,Z1385,Z1385⟩,⟨(R Z2157 u34 34),(R Z5817 u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3195,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z804 76),Z4759,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1544,Z5435,Z1544,Z1544⟩,(R Z2381 u106 106)⟩,⟨⟨Z309,Z3293,Z309,Z309⟩,⟨Z1096,Z4849,Z1096,Z1096⟩,⟨Z1638,Z5611,Z1638,Z1638⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R Z482 u12 12),Z3441,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1287 u81 81),(R Z5131 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u98 Z1957 98),Z5741,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u119 (R Z2835 u117 117) 119)⟩,⟨⟨(R u109 Z659 109),Z3784,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5295 u106 106),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2229,Z5836,Z2229,Z2229⟩,Z3026⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3211,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u20 Z894 20),Z4776,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1560,Z5484,Z1560,Z1560⟩,(R u109 Z2423 109)⟩,⟨⟨Z336,Z3310,Z336,Z336⟩,⟨Z1120,Z4870,Z1120,Z1120⟩,⟨Z1657,Z5641,Z1657,Z1657⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z536 u12 12),Z3536,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1324,Z5187,Z1324,Z1324⟩,⟨(R Z2025 u104 104),Z5763,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2893⟩,⟨⟨Z700,Z3850,Z700,Z700⟩,⟨(R u85 Z1481 85),Z5313,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2248,Z5867,Z2248,Z2248⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3097,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z741,Z3995,Z741,Z741⟩,⟨Z1511,Z5363,Z1511,Z1511⟩,(R u76 Z2288 76)⟩,⟨⟨Z258,Z3265,Z258,Z258⟩,⟨(R u20 Z1004 20),Z4802,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1582,Z5530,Z1582,Z1582⟩,Z2484⟩,⟨⟨Z387,Z3332,Z387,Z387⟩,⟨(R u84 Z1213 84),Z4892,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,Z2759⟩,⟨⟨(R u76 Z595 76),Z3619,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1370,Z5244,Z1370,Z1370⟩,⟨(R u40 Z2050 40),(R Z5799 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3169,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,(R Z4527 u106 106),Z774,Z774⟩,⟨Z1529,Z5389,Z1529,Z1529⟩,(R u109 Z2326 109)⟩,⟨⟨Z287,Z3281,Z287,Z287⟩,⟨(R u84 Z1021 84),Z4829,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1605,Z5577,Z1605,Z1605⟩,(R u49 Z2503 49)⟩,⟨⟨(R u65 Z441 65),Z3412,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1261,Z5077,Z1261,Z1261⟩,⟨Z1853,Z5723,Z1853,Z1853⟩,(R Z2785 u117 117)⟩,⟨⟨(R u76 Z615 76),Z3724,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1389,Z5276,Z1389,Z1389⟩,⟨Z2199,Z5824,Z2199,Z2199⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3199,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u76 Z810 76),Z4763,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1548,Z5455,Z1548,Z1548⟩,(R u45 Z2394 45)⟩,⟨⟨Z323,Z3297,Z323,Z323⟩,⟨(R u85 Z1105 85),Z4855,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1642,Z5624,Z1642,Z1642⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u76 Z486 76),Z3455,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1295,Z5143,Z1295,Z1295⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,(R u119 (R Z2839 u117 117) 119)⟩,⟨⟨Z665,Z3814,Z665,Z665⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5300,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2234,(R Z5850 u106 106),Z2234,Z2234⟩,Z3032⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3236 u55 55),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z921 84),Z4780,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1564,Z5494,Z1564,Z1564⟩,(R u40 Z2440 40)⟩,⟨⟨Z345,Z3314,Z345,Z345⟩,⟨Z1129,Z4874,Z1129,Z1129⟩,⟨(R u98 Z1751 98),Z5645,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u76 Z541 76),Z3559,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1331,Z5197,Z1331,Z1331⟩,⟨(R u40 Z2034 40),(R Z5771 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z709,Z3855,Z709,Z709⟩,⟨Z1486,Z5318,Z1486,Z1486⟩,⟨Z2256,Z5871,Z2256,Z2256⟩,Z3058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z753,Z4027,Z753,Z753⟩,⟨Z1515,Z5367,Z1515,Z1515⟩,(R u109 Z2314 109)⟩,⟨⟨Z265,Z3269,Z265,Z265⟩,⟨(R u84 Z1009 84),Z4810,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1590,Z5543,Z1590,Z1590⟩,(R u49 Z2490 49)⟩,⟨⟨(R Z401 u104 104),Z3341,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u84 Z1220 84),Z4897,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1809,Z5700,Z1809,Z1809⟩,Z2773⟩,⟨⟨(R u76 Z600 76),Z3645,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1377,Z5254,Z1377,Z1377⟩,⟨(R u40 Z2054 40),Z5808,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3176,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z780,Z4699,Z780,Z780⟩,⟨Z1534,Z5405,Z1534,Z1534⟩,(R u45 Z2333 45)⟩,⟨⟨Z294,Z3285,Z294,Z294⟩,⟨(R u85 Z1057 85),Z4833,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1616,Z5585,Z1616,Z1616⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z449 65),Z3418,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1267,Z5102,Z1267,Z1267⟩,⟨(R u45 Z1873 45),Z5728,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u119 Z2821 119)⟩,⟨⟨(R u45 Z622 45),Z3729,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1393,Z5283,Z1393,Z1393⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3203,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z816 76),Z4768,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1552,Z5463,Z1552,Z1552⟩,(R u109 Z2409 109)⟩,⟨⟨Z328,Z3301,Z328,Z328⟩,⟨(R u85 Z1109 85),Z4860,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1647,Z5631,Z1647,Z1647⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z510 u106 106),Z3470,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1315,Z5147,Z1315,Z1315⟩,⟨(R Z2003 u55 55),Z5750,(R Z2003 u55 55),(R Z2003 u55 55)⟩,(R Z2862 u55 55)⟩,⟨⟨Z682,Z3826,Z682,Z682⟩,⟨Z1459,Z5304,Z1459,Z1459⟩,⟨Z2238,Z5856,Z2238,Z2238⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u119 Z3242 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z934 u81 81),Z4784,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1568,Z5502,Z1568,Z1568⟩,Z2454⟩,⟨⟨Z349,Z3318,Z349,Z349⟩,⟨(R u119 (R u85 Z1159 85) 119),Z4878,(R u119 (R u85 Z1159 85) 119),(R u119 (R u85 Z1159 85) 119)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5650,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z546 76),Z3579,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1335,Z5214,Z1335,Z1335⟩,⟨(R u40 Z2038 40),Z5779,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u113 Z2930 113)⟩,⟨⟨Z714,Z3866,Z714,Z714⟩,⟨(R u85 Z1491 85),Z5325,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R Z2266 u12 12),Z5875,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3134 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z761,Z4255,Z761,Z761⟩,⟨Z1521,Z5371,Z1521,Z1521⟩,(R u109 Z2318 109)⟩,⟨⟨Z270,Z3273,Z270,Z270⟩,⟨(R u84 Z1013 84),Z4815,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1595,Z5562,Z1595,Z1595⟩,(R u49 Z2494 49)⟩,⟨⟨(R Z405 u104 104),Z3376,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u84 Z1227 84),Z4901,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1815 u97 97),Z5709,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2777⟩,⟨⟨(R u76 Z604 76),Z3688,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1381,Z5264,Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z5813,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2976⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3188,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z800 u12 12),Z4754,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1539,Z5413,Z1539,Z1539⟩,(R u109 Z2359 109)⟩,⟨⟨Z298,Z3289,Z298,Z298⟩,⟨(R (R u85 (R Z1072 u81 81) 85) u117 117),Z4837,(R (R u85 (R Z1072 u81 81) 85) u117 117),(R (R u85 (R Z1072 u81 81) 85) u117 117)⟩,⟨Z1630,Z5594,Z1630,Z1630⟩,(R u113 Z2549 113)⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R Z1282 u81 81),(R Z5120 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z5735 u106 106),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u119 Z2831 119)⟩,⟨⟨(R u109 Z651 109),Z3758,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1425 84),Z5287,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2222,Z5832,Z2222,Z2222⟩,Z3022⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3207,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u76 Z822 76),Z4772,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1556,Z5478,Z1556,Z1556⟩,(R u109 Z2419 109)⟩,⟨⟨Z332,Z3306,Z332,Z332⟩,⟨Z1116,Z4865,Z1116,Z1116⟩,⟨Z1653,(R Z5636 u106 106),Z1653,Z1653⟩,(R u113 Z2604 113)⟩,⟨⟨Z531,Z3475,Z531,Z531⟩,⟨Z1320,(R Z5175 u106 106),Z1320,Z1320⟩,⟨(R u119 Z2020 119),Z5756,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 Z2871 119)⟩,⟨⟨Z693,Z3845,Z693,Z693⟩,⟨Z1477,Z5308,Z1477,Z1477⟩,⟨Z2242,Z5863,Z2242,Z2242⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u119 Z3246 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z970 84),Z4790,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,Z2468⟩,⟨⟨Z353,Z3322,Z353,Z353⟩,⟨(R u85 Z1169 85),Z4882,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,Z2734⟩,⟨⟨Z551,Z3602,Z551,Z551⟩,⟨Z1340,Z5230,Z1340,Z1340⟩,⟨(R u40 Z2042 40),Z5784,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z722,Z3880,Z722,Z722⟩,⟨Z1502,Z5338,Z1502,Z1502⟩,⟨Z2274,Z5880,Z2274,Z2274⟩,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3090,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z732,Z3889,Z732,Z732⟩,⟨Z1507,Z5348,Z1507,Z1507⟩,⟨Z2285,Z5888,Z2285,Z2285⟩⟩,⟨⟨Z247,(R u119 Z3257 119),Z247,Z247⟩,⟨(R u20 Z994 20),Z4798,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1577,Z5518,Z1577,Z1577⟩,Z2480⟩,⟨⟨Z380,Z3328,Z380,Z380⟩,⟨(R u20 Z1193 20),Z4889,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1789,Z5683,Z1789,Z1789⟩,Z2756⟩,⟨⟨(R u76 Z592 76),Z3610,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1360,Z5241,Z1360,Z1360⟩,⟨(R u40 Z2047 40),Z5791,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2958⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3150 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,Z4449,Z771,Z771⟩,⟨Z1526,Z5386,Z1526,Z1526⟩,(R u109 Z2323 109)⟩,⟨⟨Z282,Z3278,Z282,Z282⟩,⟨(R u84 Z1018 84),Z4823,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1602,(R Z5571 u106 106),Z1602,Z1602⟩,(R u49 Z2499 49)⟩,⟨⟨(R u65 Z434 65),Z3385,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1257,Z5068,Z1257,Z1257⟩,⟨(R u98 Z1847 98),Z5720,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2782 u117 117)⟩,⟨⟨(R u76 Z612 76),Z3696,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1386,Z5273,Z1386,Z1386⟩,⟨Z2189,(R Z5819 u106 106),Z2189,Z2189⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z805,Z4760,Z805,Z805⟩,⟨Z1545,Z5437,Z1545,Z1545⟩,Z2382⟩,⟨⟨Z320,Z3294,Z320,Z320⟩,⟨(R Z1097 u21 21),Z4850,(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z1639,Z5612,Z1639,Z1639⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z483 u12 12),Z3443,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1288,Z5138,Z1288,Z1288⟩,⟨(R u98 Z1967 98),Z5743,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u119 (R Z2836 u117 117) 119)⟩,⟨⟨(R u109 Z660 109),Z3810,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1435 84),(R Z5296 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2230,Z5837,Z2230,Z2230⟩,Z3028⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3218,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u20 Z895 20),(R Z4777 u106 106),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1561,Z5485,Z1561,Z1561⟩,(R u109 Z2424 109)⟩,⟨⟨Z341,Z3311,Z341,Z341⟩,⟨Z1121,Z4871,Z1121,Z1121⟩,⟨Z1658,Z5642,Z1658,Z1658⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z537 u12 12),Z3553,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1326,Z5191,Z1326,Z1326⟩,⟨(R u40 Z2031 40),Z5764,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z702,Z3852,Z702,Z702⟩,⟨(R u85 Z1482 85),Z5314,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2250,Z5868,Z2250,Z2250⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3099,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z746,Z4013,Z746,Z746⟩,⟨Z1512,Z5364,Z1512,Z1512⟩,(R Z2289 u106 106)⟩,⟨⟨Z259,Z3266,Z259,Z259⟩,⟨(R u20 Z1006 20),Z4804,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1584,(R Z5535 u106 106),Z1584,Z1584⟩,(R Z2485 u104 104)⟩,⟨⟨Z390,Z3333,Z390,Z390⟩,⟨(R u84 Z1214 84),Z4894,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1798,Z5697,Z1798,Z1798⟩,Z2760⟩,⟨⟨(R u76 Z596 76),Z3620,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1371,Z5245,Z1371,Z1371⟩,⟨(R u40 Z2051 40),Z5804,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2967⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3171,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,Z4625,Z775,Z775⟩,⟨Z1530,Z5391,Z1530,Z1530⟩,(R u109 Z2327 109)⟩,⟨⟨Z288,Z3282,Z288,Z288⟩,⟨(R u84 Z1022 84),Z4830,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,Z5578,Z1606,Z1606⟩,(R u49 Z2505 49)⟩,⟨⟨(R u65 Z443 65),Z3413,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1262,Z5091,Z1262,Z1262⟩,⟨(R u98 Z1858 98),Z5724,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u119 Z2818 119)⟩,⟨⟨(R u76 Z616 76),Z3725,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1390,(R Z5278 u106 106),Z1390,Z1390⟩,⟨Z2209,Z5825,Z2209,Z2209⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3200,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z811,Z4764,Z811,Z811⟩,⟨Z1549,Z5459,Z1549,Z1549⟩,(R u45 Z2395 45)⟩,⟨⟨Z324,Z3298,Z324,Z324⟩,⟨(R u85 Z1106 85),Z4856,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1644,Z5626,Z1644,Z1644⟩,Z2575⟩,⟨⟨(R u76 Z488 76),Z3460,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1298,Z5144,Z1298,Z1298⟩,⟨(R Z1974 u104 104),Z5747,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2840⟩,⟨⟨Z671,Z3816,Z671,Z671⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2235,Z5853,Z2235,Z2235⟩,Z3034⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3238,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z922 84),Z4781,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1565,Z5499,Z1565,Z1565⟩,(R u40 Z2446 40)⟩,⟨⟨Z346,Z3315,Z346,Z346⟩,⟨(R (R Z1151 u21 21) u55 55),Z4875,(R (R Z1151 u21 21) u55 55),(R (R Z1151 u21 21) u55 55)⟩,⟨(R u98 Z1754 98),Z5646,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u76 Z542 76),Z3560,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1332,Z5203,Z1332,Z1332⟩,⟨(R u40 Z2035 40),Z5774,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u113 Z2924 113)⟩,⟨⟨Z710,Z3856,Z710,Z710⟩,⟨(R u85 Z1487 85),Z5319,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2263,Z5872,Z2263,Z2263⟩,Z3064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z755,Z4157,Z755,Z755⟩,⟨Z1516,Z5368,Z1516,Z1516⟩,(R u109 Z2315 109)⟩,⟨⟨Z267,Z3270,Z267,Z267⟩,⟨(R u84 Z1010 84),Z4811,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1591,Z5549,Z1591,Z1591⟩,(R u49 Z2491 49)⟩,⟨⟨(R Z402 u104 104),Z3372,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u84 Z1221 84),Z4898,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1812 u97 97),Z5701,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2774⟩,⟨⟨(R u76 Z601 76),Z3647,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1378,Z5260,Z1378,Z1378⟩,⟨(R u40 Z2055 40),Z5810,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2971⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3181,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z781,Z4751,Z781,Z781⟩,⟨Z1535,Z5406,Z1535,Z1535⟩,(R u45 Z2339 45)⟩,⟨⟨Z295,Z3286,Z295,Z295⟩,⟨(R u85 Z1063 85),Z4834,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1618,Z5586,Z1618,Z1618⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨⟨(R u65 Z452 65),Z3420,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1268,(R Z5108 u106 106),Z1268,Z1268⟩,⟨(R u109 Z1899 109),Z5729,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u119 Z2822 119)⟩,⟨⟨(R u45 Z628 45),Z3730,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u20 Z1403 20),Z5284,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z4769,Z818,Z818⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,(R u109 Z2410 109)⟩,⟨⟨Z329,Z3302,Z329,Z329⟩,⟨(R u85 Z1110 85),Z4862,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1648,(R Z5632 u106 106),Z1648,Z1648⟩,(R Z2600 u55 55)⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,⟨Z1317,Z5164,Z1317,Z1317⟩,⟨(R u119 Z2015 119),Z5752,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u119 Z2867 119)⟩,⟨⟨Z683,Z3830,Z683,Z683⟩,⟨Z1474,Z5305,Z1474,Z1474⟩,⟨Z2239,Z5858,Z2239,Z2239⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3243,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z941 20),Z4786,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1569,Z5504,Z1569,Z1569⟩,(R u40 Z2455 40)⟩,⟨⟨Z350,Z3319,Z350,Z350⟩,⟨(R u119 Z1165 119),Z4879,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5651,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 Z547 76),Z3598,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨(R u40 Z2039 40),Z5780,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z718,Z3868,Z718,Z718⟩,⟨Z1496,Z5326,Z1496,Z1496⟩,⟨(R Z2267 u12 12),Z5876,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3137 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z762,Z4269,Z762,Z762⟩,⟨Z1522,Z5372,Z1522,Z1522⟩,(R u109 Z2319 109)⟩,⟨⟨Z271,Z3274,Z271,Z271⟩,⟨(R u84 Z1014 84),Z4817,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1596,Z5564,Z1596,Z1596⟩,(R u49 Z2495 49)⟩,⟨⟨Z406,Z3378,Z406,Z406⟩,⟨Z1232,Z4902,Z1232,Z1232⟩,⟨(R Z1817 u97 97),Z5712,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2778⟩,⟨⟨(R u76 Z606 76),Z3689,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1382,Z5265,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z5814,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩⟩,⟨⟨⟨Z88,Z3189,Z88,Z88⟩,⟨Z801,Z4755,Z801,Z801⟩,⟨Z1540,Z5418,Z1540,Z1540⟩,(R u109 Z2363 109)⟩,⟨⟨Z299,Z3290,Z299,Z299⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u117 117),Z4840,(R (R u85 (R Z1074 u81 81) 85) u117 117),(R (R u85 (R Z1074 u81 81) 85) u117 117)⟩,⟨Z1631,Z5602,Z1631,Z1631⟩,(R u113 Z2550 113)⟩,⟨⟨Z479,Z3427,Z479,Z479⟩,⟨(R Z1283 u81 81),Z5121,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1924,(R Z5737 u106 106),Z1924,Z1924⟩,(R u119 Z2832 119)⟩,⟨⟨(R u109 Z653 109),Z3759,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5288,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2223,Z5833,Z2223,Z2223⟩,Z3023⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3208,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z823,Z4773,Z823,Z823⟩,⟨Z1557,Z5480,Z1557,Z1557⟩,(R u109 Z2420 109)⟩,⟨⟨Z333,Z3307,Z333,Z333⟩,⟨Z1117,Z4867,Z1117,Z1117⟩,⟨Z1654,Z5638,Z1654,Z1654⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R Z533 u12 12),Z3509,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1321,Z5181,Z1321,Z1321⟩,⟨Z2021,Z5757,Z2021,Z2021⟩,(R u119 Z2875 119)⟩,⟨⟨Z695,Z3847,Z695,Z695⟩,⟨(R u85 Z1478 85),Z5309,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2243,Z5864,Z2243,Z2243⟩,Z3048⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R u119 Z3248 119),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z971 84),Z4791,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1573,Z5513,Z1573,Z1573⟩,Z2471⟩,⟨⟨Z355,Z3323,Z355,Z355⟩,⟨(R u119 (R u85 Z1170 85) 119),(R Z4883 u106 106),(R u119 (R u85 Z1170 85) 119),(R u119 (R u85 Z1170 85) 119)⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,Z2736⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u40 Z2043 40),Z5785,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2942⟩,⟨⟨Z723,Z3881,Z723,Z723⟩,⟨Z1503,Z5341,Z1503,Z1503⟩,⟨(R u76 Z2275 76),Z5881,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529931 ok529931)
