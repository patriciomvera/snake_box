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
private def s458706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113039213253971786519593014) (lf 57349) (lf 57349)) (node (lf 103914654638229) (lf 3318163) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 8264925058224903012382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068439) (lf 1117005965339295822) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 10403029131) (lf 70926889558125) (lf 10403029131) (lf 10403029131)) (node (lf 10805813393) (lf 864785690951942188) (lf 10805813393) (lf 10805813393)) (node (lf 69823216672815) (lf 9150449846254446313516) (lf 69823216672815) (lf 69823216672815)) (lf 6376054815)) (node (node (lf 113811198697611) (lf 70926084087873) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915728511117) (lf 810727103401459728) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369609417) (lf 9150449850652492824628) (lf 15369609417) (lf 15369609417)) (lf 860263)) (node (node (lf 47832447049751) (lf 3162391) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460773) (lf 7084324429206577840156) (lf 134702859460773) (lf 134702859460773)) (node (lf 5302181903) (lf 9298167921729048674362) (lf 5302181903) (lf 5302181903)) (lf 13503584177088205996110))) (node (node (node (lf 1138821) (lf 140204310323415) (lf 1138821) (lf 1138821)) (node (lf 17044242358287) (lf 3162479) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311917) (lf 9297978755151535980574) (lf 68723839311917) (lf 68723839311917)) (node (lf 66526963769429) (lf 1080987063388209236) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 24740957888517) (lf 141304224653501) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691372583) (lf 1080977167783411747) (lf 3691372583) (lf 3691372583)) (node (lf 140200686117039) (lf 7600869301964008489006) (lf 140200686117039) (lf 140200686117039)) (lf 8657838169)) (node (node (lf 3288473615) (lf 141304224751857) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 864770298930003984) (lf 105015105872015) (lf 105015105872015)) (node (lf 98531217821732469624815622) (lf 8855446060660679245876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712016101)) (node (node (lf 118209782145171) (lf 3162419) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510206993) (lf 9371954901322555981888) (lf 6510206993) (lf 6510206993)) (lf 140753663492272))) (node (node (node (lf 11074183301) (lf 136905775554793) (lf 11074183301) (lf 11074183301)) (node (lf 122606218043535) (lf 3252619) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 7896134291938117009438) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711885001) (lf 9298240000213807661152) (lf 16711885001) (lf 16711885001))) (node (node (lf 112711552868493) (lf 8523604031) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908901) (lf 7084252365015470014480) (lf 1908901) (lf 1908901)) (node (lf 9371806279240076607646) (lf 7600959373956556062766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1153045214430691488)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 9150503874056812068880) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973286983) (lf 8265060179407863906358) (lf 5973286983) (lf 5973286983)) (lf 62129722466349)) (node (node (lf 14564139169) (lf 3277119) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925158) (lf 8855337961075482624028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12396716473472877395984) (lf 9150512912042392404040) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 2007157))) (node (node (node (lf 1122313) (lf 9445854497302812229816) (lf 1122313) (lf 1122313)) (node (lf 53330676293649) (lf 3211649) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244535) (lf 9371729710346070769708) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 1769560) (lf 1663131) (lf 1663131))) (node (node (lf 81605370651179753903570950) (lf 70927023841393) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102266259734666) (lf 8855148803294062952464) (lf 102266259734666) (lf 102266259734666)) (node (lf 141300197744801) (lf 9372026949020989390894) (lf 141300197744801) (lf 141300197744801)) (lf 1990885)) (node (node (lf 10182836931262867980292) (lf 3244301) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 9371909838938003128336) (lf 33538930286613) (lf 33538930286613)) (node (lf 1679437) (lf 9371909859828724056118) (lf 1679437) (lf 1679437)) (lf 139104396091565)) (node (node (lf 12550627467) (lf 3244369) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 8855401011470265925660) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 8855365009061525962828) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320629)))) (node (node (node (node (lf 548869) (lf 113039213249465437307715638) (lf 548869) (lf 548869)) (node (lf 103914386137229) (lf 3162467) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 9371729702649489375262) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076798002144061571222) (lf 9298122896727891165262) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1171595) (lf 114852675792889672658288700) (lf 1171595) (lf 1171595)) (node (lf 123705863938193) (lf 1135006070465912884) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856891438) (lf 8855337969871575646252) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 17114603743)) (node (node (lf 113811198828687) (lf 116061638510497148122693696) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884133) (lf 9150395787665754980368) (lf 130304812884133) (lf 130304812884133)) (node (lf 15302492360) (lf 8855355988668131672116) (lf 15302492360) (lf 15302492360)) (lf 7986798663)) (node (node (lf 10256777044238822162438) (lf 3293463) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759972) (lf 7600842270470639566876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 113813011087502) (lf 8855337980866691924032) (lf 113813011087502) (lf 113813011087502)) (lf 13503584177087937364014))) (node (node (node (lf 1204363) (lf 9372063017957968363702) (lf 1204363) (lf 1204363)) (node (lf 88521357615247) (lf 3285391) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 8265006123018195828766) (lf 68723570810909) (lf 68723570810909)) (node (lf 12691792317210438565960) (lf 1144046255204073556) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 81000833945388945089052676) (lf 9445872513900345131228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282290311) (lf 1008923970718318659) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866551) (lf 7527091332868290822190) (lf 140200551866551) (lf 140200551866551)) (lf 106390194929471084095537184)) (node (node (lf 97316511015053) (lf 141304224686273) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 9298023783451228373008) (lf 11879702673) (lf 11879702673)) (node (lf 113812943986823) (lf 9298239976024551850036) (lf 113812943986823) (lf 113812943986823)) (lf 16712016073)) (node (node (lf 12416376981) (lf 3309875) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669463) (lf 8855256896282189807644) (lf 135802102669463) (lf 135802102669463)) (node (lf 5167980561) (lf 9372062987713613070400) (lf 5167980561) (lf 5167980561)) (lf 7852679219))) (node (node (node (lf 1543626759) (lf 141303956299993) (lf 1543626759) (lf 1543626759)) (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 9371873817837565493278) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827037) (lf 9372081019704308629600) (lf 1827037) (lf 1827037))) (node (node (lf 7526974222789667537028) (lf 141304358953183) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515657) (lf 702640712344371216) (lf 1515657) (lf 1515657)) (node (lf 70922862583841) (lf 9371864819434403758126) (lf 70922862583841) (lf 70922862583841)) (lf 827459)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 100617462112403) (lf 8855364976076177129488) (lf 100617462112403) (lf 100617462112403)) (node (lf 128107668906183) (lf 7896134305132256542774) (lf 128107668906183) (lf 128107668906183)) (lf 68726792233005)) (node (node (lf 972878684649324680) (lf 3408193) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653868811560468630) (lf 8265060165114212745244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (lf 68727597867093))) (node (node (node (lf 13490004103) (lf 8523849851) (lf 13490004103) (lf 13490004103)) (node (lf 87046201075363972919820304) (lf 918813493921603600) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211759) (lf 7084369473998944649260) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321693) (lf 2097280) (lf 6510321693) (lf 6510321693))) (node (node (lf 81605370723245044522893318) (lf 70927023808577) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128655344124042) (lf 7527046280379342618640) (lf 128655344124042) (lf 128655344124042)) (node (lf 141300197728433) (lf 819754093865517108) (lf 141300197728433) (lf 141300197728433)) (lf 133056612319460)) (node (node (lf 83418980840616371454885892) (lf 3162383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447603) (lf 9371954874934276915216) (lf 103916265447603) (lf 103916265447603)) (node (lf 12249124504285601153036) (lf 9371954895824997842998) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007368016167116)) (node (node (lf 33537319477269) (lf 3195219) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 9150666010240467468316) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415315) (lf 1144026463994544204) (lf 135804250415315) (lf 135804250415315)) (lf 9298276040563618513076)))) (node (node (node (node (lf 548871) (lf 140204444672231) (lf 548871) (lf 548871)) (node (lf 8117414157133615939732) (lf 3309923) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 9297969747952281223198) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 141304224768189) (lf 1155085) (lf 1155085)) (node (lf 123708011454609) (lf 1080963973643788342) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251522628260181950494) (lf 9371864818334892130348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14967038111)) (node (node (lf 7600842271574581174410) (lf 141304359002337) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1433647) (lf 819734302656217104) (lf 1433647) (lf 1433647)) (node (lf 15302492292) (lf 9150512901047276126260) (lf 15302492292) (lf 15302492292)) (lf 16577781927)) (node (node (lf 12282159251) (lf 3359007) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 9371729701549977747484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5302231113) (lf 8265069192104676802624) (lf 5302231113) (lf 5302231113)) (lf 925805))) (node (node (node (lf 1409359877) (lf 9372058511608756486326) (lf 1409359877) (lf 1409359877)) (node (lf 122606352326807) (lf 3195253) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919687708) (lf 7600959365160463040542) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12691900407449987481672) (lf 9298167937122211463254) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 81000834017453136398098436) (lf 9335178535360133824700) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 89464347826477860477239304) (lf 1117015860944044099) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 140200551833775) (lf 8855256906177794457646) (lf 140200551833775) (lf 140200551833775)) (lf 141302345474265)) (node (node (lf 97317584773261) (lf 141303956119745) (lf 97317584773261) (lf 97317584773261)) (node (lf 16174686381) (lf 7896107262643771342864) (lf 16174686381) (lf 16174686381)) (node (lf 127008023109831) (lf 7896044233139708969014) (lf 127008023109831) (lf 127008023109831)) (lf 16846266603)) (node (node (lf 14563942551) (lf 3178813) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 7600923335263932383260) (lf 100617327796375) (lf 100617327796375)) (node (lf 7584096329) (lf 7896125307828606435400) (lf 7584096329) (lf 7584096329)) (lf 16443662547))) (node (node (node (lf 13355786375) (lf 141303956283625) (lf 13355786375) (lf 13355786375)) (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 8855446048566051340318) (lf 139100905906333) (lf 139100905906333)) (node (lf 1810587) (lf 1163278) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980976582788) (lf 140204310257855) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12550791341) (lf 9297861653864642740240) (lf 12550791341) (lf 12550791341)) (node (lf 96718788228421268288176160) (lf 9150512897748741242926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 843843)) (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620331187) (lf 1008885487811330064) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1044953874296258696) (lf 1008906378532257846) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 110016824881924623630434348)) (node (node (lf 10671595675) (lf 3211591) (lf 10671595675) (lf 10671595675)) (node (lf 1515703) (lf 7896134290838605381660) (lf 1515703) (lf 1515703)) (node (lf 64327403610133) (lf 9298167929425630068808) (lf 64327403610133) (lf 64327403610133)) (lf 64328208916533))) (node (node (node (lf 1187977) (lf 16980598971) (lf 1187977) (lf 1187977)) (node (lf 88521357631633) (lf 1080943082922598416) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823350956079) (lf 837764094328520748) (lf 69823350956079) (lf 69823350956079)) (lf 15101304989)) (node (node (lf 87420906365063) (lf 70926889590881) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686285) (lf 7379481334988652527632) (lf 11879686285) (lf 11879686285)) (node (lf 7121298999747529801888) (lf 9150404814656219037748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16443580645)) (node (node (lf 10537312389) (lf 3293455) (lf 10537312389) (lf 10537312389)) (node (lf 134702859460787) (lf 9298275985030361579536) (lf 134702859460787) (lf 134702859460787)) (node (lf 15906611405) (lf 9372080996614564446262) (lf 15906611405) (lf 15906611405)) (lf 9298226494919463764140)) (node (node (lf 85837127537679366701088780) (lf 3178841) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16845873339) (lf 6715389548831227346974) (lf 16845873339) (lf 16845873339)) (node (lf 122610110881943) (lf 8855446073854818779212) (lf 122610110881943) (lf 122610110881943)) (lf 1135043461982748852)))) (node (node (node (node (lf 286739) (lf 136905775308983) (lf 286739) (lf 286739)) (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 7896026205547059920926) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332287348809) (lf 9298276019115222040654) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 24740152582149) (lf 141304224719085) (lf 24740152582149) (lf 24740152582149)) (node (lf 12148121765) (lf 1080973869248479299) (lf 12148121765) (lf 12148121765)) (node (lf 140200686117051) (lf 8855401020266358947884) (lf 140200686117051) (lf 140200686117051)) (lf 9371954918370892693662)) (node (node (lf 18143082831885) (lf 141304358969537) (lf 18143082831885) (lf 18143082831885)) (node (lf 105015240155279) (lf 9150404794865009737744) (lf 105015240155279) (lf 105015240155279)) (node (lf 47834057990151) (lf 1116991671688134708) (lf 47834057990151) (lf 47834057990151)) (lf 16175145191)) (node (node (lf 12282159239) (lf 3244321) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258007) (lf 7600869292068403839004) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510207049) (lf 1080969471202066496) (lf 6510207049) (lf 6510207049)) (lf 141303419347121))) (node (node (node (lf 10000343173) (lf 70926621139033) (lf 10000343173) (lf 10000343173)) (node (lf 87421577519247) (lf 3342709) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 918821191039942686) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564384969) (lf 9372026971011221946454) (lf 14564384969) (lf 14564384969))) (node (node (lf 95117487743109) (lf 70927023792191) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368201) (lf 1144046255204073507) (lf 1368201) (lf 1368201)) (node (lf 9371810785588751548590) (lf 7600923345159537033262) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1013431976714764448)) (node (node (lf 792721505079378060) (lf 9482770506747171569856) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1466419) (lf 918813494458548240) (lf 1466419) (lf 1466419)) (node (lf 1035941177416278150) (lf 8265042165009354391606) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1925323)) (node (node (lf 14563942549) (lf 3326269) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 8855301932278463594524) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396716473472877428808) (lf 9371864833728054919240) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 16577880243))) (node (node (node (lf 11208417415) (lf 141303956185305) (lf 11208417415) (lf 11208417415)) (node (lf 53328528793617) (lf 3383707) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808194401632412) (lf 9372026940224896368670) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1826971) (lf 1458226) (lf 1826971) (lf 1826971))) (node (node (lf 25840603766799) (lf 1153061709118423230) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550791307) (lf 7084261372214724771856) (lf 12550791307) (lf 12550791307)) (node (lf 106115691389089) (lf 9371909855430677545006) (lf 106115691389089) (lf 106115691389089)) (lf 876579)) (node (node (lf 7748434236364146507923) (lf 3457285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8265105194513416765456) (lf 1482805) (lf 1482805)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (lf 139104127639757)) (node (node (lf 10671579283) (lf 3342663) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 1008892084881096732) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 9372026963314640552008) (lf 48934106488855) (lf 48934106488855)) (lf 112434528969722038816768052))) (node (node (node (lf 1006739467) (lf 16846250171) (lf 1006739467) (lf 1006739467)) (node (lf 15100813471) (lf 783713201077731358) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705591) (lf 864785692092792876) (lf 69823216705591) (lf 69823216705591)) (lf 1135030266232406172)) (node (node (lf 113810124972175) (lf 70926889394241) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906218149) (lf 9371729694952907980816) (lf 15906218149) (lf 15906218149)) (node (lf 9445602264933327044768) (lf 837768492375031860) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906676901)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7895918118056491204636) (lf 103916265447573) (lf 103916265447573)) (node (lf 1695823) (lf 8855355991966666555450) (lf 1695823) (lf 1695823)) (lf 7583948847)) (node (node (lf 86322065875085) (lf 3293529) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325083) (lf 7379481342685233922078) (lf 12819325083) (lf 12819325083)) (node (lf 135804116164807) (lf 9372026965513663807564) (lf 135804116164807) (lf 135804116164807)) (lf 69827109511223))))) (node (node (node (node (node (lf 90117) (lf 113039213253971786519461942) (lf 90117) (lf 90117)) (node (lf 121506840682645) (lf 3375457) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548349) (lf 8855220868584682405918) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155211) (lf 70926889558077) (lf 1155211) (lf 1155211)) (node (lf 12953329821) (lf 918828887084392492) (lf 12953329821) (lf 12953329821)) (node (lf 69823216672799) (lf 9298023798844391161900) (lf 69823216672799) (lf 69823216672799)) (lf 8523604047)) (node (node (lf 96217938911367) (lf 116061638510497148659695712) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812916909) (lf 7896017190651223769104) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758963845) (lf 9298059832039456702516) (lf 13758963845) (lf 13758963845)) (lf 974951)) (node (node (lf 10256632915856606773254) (lf 3211543) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134702859460757) (lf 7600833263271384809500) (lf 134702859460757) (lf 134702859460757)) (node (lf 113813078204559) (lf 7527172407557188288576) (lf 113813078204559) (lf 113813078204559)) (lf 13503584177088205996078))) (node (node (node (lf 1204357) (lf 140204310323383) (lf 1204357) (lf 1204357)) (node (lf 34636696838159) (lf 3211631) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311901) (lf 9371765731446508404766) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526426865737) (lf 1117015860944044116) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 42333143932933) (lf 141304224522429) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282355879) (lf 1080977167783411779) (lf 12282355879) (lf 12282355879)) (node (lf 140200686117023) (lf 810743596075876398) (lf 140200686117023) (lf 140200686117023)) (lf 6510288929)) (node (node (lf 2214731789) (lf 141304224751841) (lf 2214731789) (lf 2214731789)) (node (lf 855780697969049742) (lf 7896071233846752313360) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15638241481)) (node (node (lf 7896026205551422750854) (lf 3195187) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 9371756723147742019612) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583948817) (lf 9150666030031676768320) (lf 7583948817) (lf 7583948817)) (lf 1153054011597586608))) (node (node (node (lf 1220741) (lf 136905775554777) (lf 1220741) (lf 1220741)) (node (lf 122608365592719) (lf 3277175) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 8265069173412979130398) (lf 106115557138605) (lf 106115557138605)) (node (lf 1117015867454570696) (lf 9372026976508780085344) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 112710479093893) (lf 115457138711704186634616894) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515697) (lf 7379400270195359711248) (lf 1515697) (lf 1515697)) (node (lf 1581121) (lf 8855337970971087274030) (lf 1581121) (lf 1581121)) (lf 843877)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 927820693713305616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564270279) (lf 8855355989767643299894) (lf 14564270279) (lf 14564270279)) (lf 68726792429645)) (node (node (lf 828750302433935496) (lf 3309887) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 9298059818845317169180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12396716473472743178256) (lf 9298086864632337252424) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 66528306159701))) (node (node (node (lf 1140924421) (lf 9187586568371679461560) (lf 1140924421) (lf 1140924421)) (node (lf 10625612834976808796176) (lf 3244417) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244527) (lf 6715425585324827770924) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 1933420) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723237347941498886) (lf 70927023841377) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 128655344124076) (lf 9150296708473952649232) (lf 128655344124076) (lf 128655344124076)) (node (lf 106115557171361) (lf 9372062977818008420398) (lf 106115557171361) (lf 106115557171361)) (lf 1925351)) (node (node (lf 10182981046450943836164) (lf 3260685) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33538661720085) (lf 8855446040869469945872) (lf 33538661720085) (lf 33538661720085)) (node (lf 7315497035) (lf 8855446061760190873654) (lf 7315497035) (lf 7315497035)) (lf 132507057627309)) (node (node (lf 6862900449933387776138) (lf 3260753) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638710399027) (lf 8855446047466539712540) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038939215151126) (lf 1008918473160163404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576181)))) (node (node (node (node (lf 90119) (lf 140204444672243) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 3195235) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 7084360459103108497438) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076770979996205891734) (lf 9371909873022863589454) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13624270987) (lf 114852675792889672121417788) (lf 13624270987) (lf 13624270987)) (node (lf 12953329809) (lf 100061195821110) (lf 12953329809) (lf 12953329809)) (node (lf 96114251527134608856891422) (lf 7600977387255553949740) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 15101321375)) (node (node (lf 6420178585566483398790) (lf 116061638501487749844697152) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 13691846788) (lf 927840484922605620) (lf 13691846788) (lf 13691846788)) (lf 16577798375)) (node (node (lf 10256777044239291965446) (lf 3326231) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122059683872910) (lf 8265060184905422045248) (lf 122059683872910) (lf 122059683872910)) (lf 13503584173789402480686))) (node (node (node (lf 80273610948740) (lf 9372063017957968232630) (lf 80273610948740) (lf 80273610948740)) (node (lf 105014166282395) (lf 3309935) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 9298023791147809767454) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691900407449987498068) (lf 1144050653250650196) (lf 12691900407449987498068) (lf 12691900407449987498068))) (node (node (lf 81000834017446539126980612) (lf 9445872513900345131196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 1080981565829988387) (lf 15503646887) (lf 15503646887)) (node (lf 105015911243935) (lf 7600878309163263246382) (lf 105015911243935) (lf 105015911243935)) (lf 141302345490649)) (node (node (lf 88520417992841) (lf 141304224555201) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174686383) (lf 9371810759746200797200) (lf 16174686383) (lf 16174686383)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579048063176)) (node (node (lf 14563860629) (lf 3326259) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 9150404801462079504412) (lf 105015642841255) (lf 105015642841255)) (node (lf 7584096333) (lf 9372081002112122585152) (lf 7584096333) (lf 7584096333)) (lf 7986896947))) (node (node (node (lf 4764852231) (lf 141303956299961) (lf 4764852231) (lf 4764852231)) (node (lf 8191210140627843104910) (lf 3449251) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 1080950779504394270) (lf 103915996946589) (lf 103915996946589)) (node (lf 1810643) (lf 9372063014101892137072) (lf 1810643) (lf 1810643))) (node (node (lf 7527046280383705464964) (lf 141304358953151) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1908921) (lf 7895909104260166680592) (lf 1908921) (lf 1908921)) (node (lf 35738222010401) (lf 7896134300734210031662) (lf 35738222010401) (lf 35738222010401)) (lf 827427)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 102816485367955) (lf 9150512881256066826256) (lf 102816485367955) (lf 102816485367955)) (node (lf 119310502125705) (lf 8855364996966898057270) (lf 119310502125705) (lf 119310502125705)) (lf 110016824881924623630630988)) (node (node (lf 972878685320429704) (lf 3522881) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8120639543) (lf 8855355975473992138780) (lf 8120639543) (lf 8120639543)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (lf 68727597867061))) (node (node (node (lf 9731907717) (lf 8523833403) (lf 9731907717) (lf 9731907717)) (node (lf 10625756967207516225552) (lf 927820693310300176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211743) (lf 819749695819005996) (lf 35738356211743) (lf 35738356211743)) (lf 6241820701)) (node (node (lf 87420906365067) (lf 70927023743073) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417261) (lf 7600833256674315042832) (lf 1417261) (lf 1417261)) (node (lf 141300197728417) (lf 7896026217641687826484) (lf 141300197728417) (lf 141300197728417)) (lf 1876069)) (node (node (lf 10182981059645553156100) (lf 3211535) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973740181) (lf 9150666003643397701648) (lf 101716973740181) (lf 101716973740181)) (node (lf 15906480331) (lf 9150666024534118629430) (lf 15906480331) (lf 15906480331)) (lf 9298240007368016167084)) (node (node (lf 33537319477261) (lf 3424597) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528627387) (lf 9298239962830412316700) (lf 138001528627387) (lf 138001528627387)) (node (lf 119311441748119) (lf 8855401037858544992332) (lf 119311441748119) (lf 119311441748119)) (lf 1135043461982863540)))) (node (node (node (node (lf 155659) (lf 140204444672215) (lf 155659) (lf 155659)) (node (lf 8117414157133615939724) (lf 3342691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 7084369466302363254814) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287348821) (lf 9150666037728258162766) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 15944059559947) (lf 139105067245805) (lf 15944059559947) (lf 15944059559947)) (node (lf 8265006124671624773776) (lf 105558753960000) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405495) (lf 7896134299634698403884) (lf 106115691405495) (lf 106115691405495)) (lf 17114587343)) (node (node (lf 7600842271574581174406) (lf 141304359002305) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228243471) (lf 7896026197850478526480) (lf 4228243471) (lf 4228243471)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (lf 15503777959)) (node (node (lf 14429642899) (lf 3522847) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 6862999529118679597084) (lf 1499191) (lf 1499191)) (node (lf 6510207053) (lf 8855365002464456196160) (lf 6510207053) (lf 6510207053)) (lf 1056881))) (node (node (node (lf 1409392645) (lf 2039929) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282383) (lf 3228021) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 8265042151815214858270) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709622509769) (lf 9371954913417183887446) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 95117487743115) (lf 9445872510601273245884) (lf 95117487743115) (lf 95117487743115)) (node (lf 1368229) (lf 1117024657037197347) (lf 1368229) (lf 1368229)) (node (lf 140200551833759) (lf 9371765740242601426990) (lf 140200551833759) (lf 140200551833759)) (lf 141302345474209)) (node (node (lf 6493974569610265067656) (lf 141303419248833) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953460881) (lf 8265042144118633463824) (lf 12953460881) (lf 12953460881)) (node (lf 118211393151111) (lf 7896071254737473241142) (lf 118211393151111) (lf 118211393151111)) (lf 15906726091)) (node (node (lf 14564139159) (lf 3195197) (lf 14564139159) (lf 14564139159)) (node (lf 135801968418983) (lf 864776895999770652) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510157841) (lf 8265060189303468556360) (lf 6510157841) (lf 6510157841)) (lf 16443662515))) (node (node (node (lf 10134610055) (lf 141303956283609) (lf 10134610055) (lf 10134610055)) (node (lf 35736342749213) (lf 3416479) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 9150593953745941037086) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1827027) (lf 1212436) (lf 1827027) (lf 1827027))) (node (node (lf 1171471) (lf 1153061709118619870) (lf 1171471) (lf 1171471)) (node (lf 11745468555) (lf 9371648630159615164432) (lf 11745468555) (lf 11745468555)) (node (lf 106115691421881) (lf 9371873826633658515502) (lf 106115691421881) (lf 106115691421881)) (lf 843811)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177462849682) (lf 1080943082922999824) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1663051) (lf 1080963973643927606) (lf 1663051) (lf 1663051)) (lf 110016824868412175078228012)) (node (node (lf 10537361555) (lf 3227975) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 8855364982673246896156) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230546) (lf 9371954905720602493000) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 112434676557187077582389332))) (node (node (node (lf 13490069641) (lf 17114816755) (lf 13490069641) (lf 13490069641)) (node (lf 123705863954589) (lf 1080943082922860560) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956063) (lf 7379562415175108132908) (lf 69823350956063) (lf 69823350956063)) (lf 16980353229)) (node (node (lf 96216999387271) (lf 70926889590849) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906250925) (lf 7600842263873569800208) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933595545776) (lf 9297978767246163886132) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1908965)) (node (node (lf 12147990677) (lf 3326223) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 9372062961325334003728) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738445) (lf 864793388674187322) (lf 14832738445) (lf 14832738445)) (lf 9298240007367613317292)) (node (node (lf 88521223397525) (lf 3211609) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325107) (lf 7084324430306089467934) (lf 12819325107) (lf 12819325107)) (node (lf 135804250415303) (lf 9150593979034708475980) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)))) (node (node (node (node (lf 548883) (lf 140204310421719) (lf 548883) (lf 548883)) (node (lf 18144022421519) (lf 3260781) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221977629) (lf 8264961087021922041886) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526963769431) (lf 9372062995410194464846) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 24740957921293) (lf 141304224719069) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148056197) (lf 1080976068271767587) (lf 12148056197) (lf 12148056197)) (node (lf 106115691372719) (lf 8855446056262632734764) (lf 106115691372719) (lf 106115691372719)) (lf 1843297)) (node (node (lf 1140973581) (lf 141304358904033) (lf 1140973581) (lf 1140973581)) (node (lf 12819226791) (lf 9371765723749927010320) (lf 12819226791) (lf 12819226791)) (node (lf 98531217821735768226848834) (lf 1144013269855010868) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712016103)) (node (node (lf 14429905047) (lf 3277089) (lf 14429905047) (lf 14429905047)) (node (lf 65425170161687) (lf 810733700471226396) (lf 65425170161687) (lf 65425170161687)) (node (lf 7583948873) (lf 8855401031261475225664) (lf 7583948873) (lf 7583948873)) (lf 140753663525096))) (node (node (node (lf 1122437) (lf 70926621122649) (lf 1122437) (lf 1122437)) (node (lf 105014032031895) (lf 3162487) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557187741) (lf 8855355976573503766558) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904298930377) (lf 9298276023513268551766) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 112709673787525) (lf 8658083903) (lf 112709673787525) (lf 112709673787525)) (node (lf 1908903) (lf 1144046255204073539) (lf 1908903) (lf 1908903)) (node (lf 9371810785588751548574) (lf 8265006131814288850990) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9445746397716005191840)) (node (node (lf 792721505079378056) (lf 9482770506746634698944) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 32439284441139) (lf 7896125277042280857616) (lf 32439284441139) (lf 32439284441139)) (node (lf 1035945575462789254) (lf 8855337975369133785142) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1941613)) (node (node (lf 14563844233) (lf 3162431) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 9298023790048298139676) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396644405983100600336) (lf 7896134315027861192776) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 16846315699))) (node (node (node (lf 13355901063) (lf 141303956054201) (lf 13355901063) (lf 13355901063)) (node (lf 35736342732817) (lf 3408255) (lf 35736342732817) (lf 35736342732817)) (node (lf 9298010295745849426076) (lf 6715398563727063498796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1728715) (lf 1540156) (lf 1728715) (lf 1728715))) (node (node (lf 43432789811215) (lf 1153061708849987774) (lf 43432789811215) (lf 43432789811215)) (node (lf 15772115119) (lf 7526983229984559317008) (lf 15772115119) (lf 15772115119)) (node (lf 141300197744825) (lf 8855446057362144362542) (lf 141300197744825) (lf 141300197744825)) (lf 106994141370981130044981282)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 8855401004873196158992) (lf 33538661834773) (lf 33538661834773)) (node (lf 15772278987) (lf 8855401025763917086774) (lf 15772278987) (lf 15772278987)) (lf 130307900154029)) (node (node (lf 10671579275) (lf 3375437) (lf 10671579275) (lf 10671579275)) (node (lf 1581241) (lf 1080949679992766492) (lf 1581241) (lf 1581241)) (node (lf 65426915254295) (lf 9372062992111659581512) (lf 65426915254295) (lf 65426915254295)) (lf 112434676543674628493180980))) (node (node (node (lf 1812062219) (lf 9372081034555501134010) (lf 1812062219) (lf 1812062219)) (node (lf 106113677910161) (lf 918821190502735902) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576082975) (lf 7896071249239915102252) (lf 34638576082975) (lf 34638576082975)) (lf 1826911)) (node (node (lf 113811198713999) (lf 70926621089889) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992653) (lf 6715425569931664982032) (lf 12684992653) (lf 12684992653)) (node (lf 9445602263833815416992) (lf 8264979113515059462196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2007269)) (node (node (lf 47830836371475) (lf 3277077) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859493557) (lf 9150296715071022415900) (lf 134702859493557) (lf 134702859493557)) (node (lf 647239) (lf 8855364999165921312826) (lf 647239) (lf 647239)) (lf 8523669583)) (node (node (lf 103914386186389) (lf 3342681) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845889723) (lf 7527055295275178770462) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 9372062994310682837068) (lf 118211661586583) (lf 118211661586583)) (lf 66528440148023))))) (node (node (node (node (node (lf 155653) (lf 113038991888536552793096246) (lf 155653) (lf 155653)) (node (lf 103914654638221) (lf 3440993) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 9150368773764572102686) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002144061571270) (lf 8855401038958056620110) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13624254603) (lf 70926889492541) (lf 13624254603) (lf 13624254603)) (node (lf 15100813469) (lf 1144009971319816227) (lf 15100813469) (lf 15100813469)) (node (lf 69823216607263) (lf 9371810775139363586092) (lf 69823216607263) (lf 69823216607263)) (lf 15101321431)) (node (node (lf 113810124955783) (lf 116061638510497148659695680) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304007577741) (lf 8264952072126085890064) (lf 130304007577741) (lf 130304007577741)) (node (lf 15369576581) (lf 9371846808334429126708) (lf 15369576581) (lf 15369576581)) (lf 843847)) (node (node (lf 10256777031044682629126) (lf 3227927) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609439662223) (lf 7600959383852160712768) (lf 122609439662223) (lf 122609439662223)) (lf 13503521123394619293742))) (node (node (node (lf 1138823) (lf 140204310192311) (lf 1138823) (lf 1138823)) (node (lf 52228882882575) (lf 3244399) (lf 52228882882575) (lf 52228882882575)) (node (lf 33538661785629) (lf 9150422816960100646942) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769417) (lf 1117024657037197396) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42334217805837) (lf 139104664527069) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419399) (lf 1117005965339246627) (lf 11745419399) (lf 11745419399)) (node (lf 105015911309487) (lf 9150395804158429397038) (lf 105015911309487) (lf 105015911309487)) (lf 70925010280481)) (node (node (lf 79724190736521) (lf 141304224751809) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 8265006115321614434320) (lf 11879702701) (lf 11879702701)) (node (lf 118211393167559) (lf 9298167918430513791028) (lf 118211393167559) (lf 118211393167559)) (lf 16712081641)) (node (node (lf 10805764245) (lf 3227955) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 819740899725983772) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510190665) (lf 9298239982621621616704) (lf 6510190665) (lf 6510190665)) (lf 1990771))) (node (node (node (lf 1351813) (lf 136905775554745) (lf 1351813) (lf 1351813)) (node (lf 7010483411371519295630) (lf 3309943) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 8855364983772758523934) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007699) (lf 9298276029010826690656) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 141304358985975) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450121) (lf 7526974222785304559632) (lf 1450121) (lf 1450121)) (node (lf 35738356260897) (lf 9371846805035894243374) (lf 35738356260897) (lf 35738356260897)) (lf 876645)) (node (node (lf 3422740499) (lf 3195139) (lf 3422740499) (lf 3422740499)) (node (lf 92487031319406406267060242) (lf 7896134284241535614992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15638012103) (lf 9150503894947532996662) (lf 15638012103) (lf 15638012103)) (lf 68726792429613)) (node (node (lf 972865490509791368) (lf 3326271) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076626847213796245654) (lf 918820091528314908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167571) (lf 9371873840927309676616) (lf 5839167571) (lf 5839167571)) (lf 68727329415253))) (node (node (node (lf 4899020805) (lf 9445854497302006923448) (lf 4899020805) (lf 4899020805)) (node (lf 10625756950164884652048) (lf 3277185) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356244511) (lf 7084360466799689891884) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 1998964) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81605370723245044590043146) (lf 70927023841345) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 128654538801290) (lf 7084324422609508073488) (lf 128654538801290) (lf 128654538801290)) (node (lf 141300197728441) (lf 9372080992216517935150) (lf 141300197728441) (lf 141300197728441)) (lf 1990887)) (node (node (lf 10182981059645553156114) (lf 3293453) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 64325524299797) (lf 9150593946049359642640) (lf 64325524299797) (lf 64325524299797)) (node (lf 7315628109) (lf 9150593966940080570422) (lf 7315628109) (lf 7315628109)) (lf 139104127590573)) (node (node (lf 1286173) (lf 3293521) (lf 1286173) (lf 1286173)) (node (lf 105016045559987) (lf 9150593952646429409308) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038389123694614) (lf 1080976068271833164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104933028021)))) (node (node (node (node (lf 155655) (lf 136905775538391) (lf 155655) (lf 155655)) (node (lf 6936696433977169445004) (lf 3228003) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504365) (lf 810734799982854174) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061472918) (lf 8855446074954330406990) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1269899) (lf 141304224768245) (lf 1269899) (lf 1269899)) (node (lf 15100813457) (lf 1008906378532012067) (lf 15100813457) (lf 15100813457)) (node (lf 96114251527134608856825886) (lf 8855355984270085161004) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 14967038159)) (node (node (lf 7600770206283894702214) (lf 141304359002361) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 7379517363785671557136) (lf 130304812884109) (lf 130304812884109)) (node (lf 125358017413252) (lf 7896134304032744914996) (lf 125358017413252) (lf 125358017413252)) (lf 15638257863)) (node (node (lf 84023517546408279781031942) (lf 3375389) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122059683840142) (lf 8855355995265201438784) (lf 122059683840142) (lf 122059683840142)) (lf 1974385))) (node (node (node (lf 1089541) (lf 9150697582724241866934) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 3342703) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 9371810767442782191646) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12691900403601495457864) (lf 8855446079352376918102) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 81000834017453136398098442) (lf 9445872513900345000124) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 1117010363385823299) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140200551866543) (lf 7896026214343152943150) (lf 140200551866543) (lf 140200551866543)) (lf 123710025179297)) (node (node (lf 97317584773263) (lf 141303956250849) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460909) (lf 7527172381168909221904) (lf 12953460909) (lf 12953460909)) (node (lf 118210990497927) (lf 9298276004821570879540) (lf 118210990497927) (lf 118210990497927)) (lf 1925227)) (node (node (lf 10805764233) (lf 3473717) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 837755298235498524) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510190609) (lf 7600977402648716738632) (lf 6510190609) (lf 6510190609)) (lf 16577896691))) (node (node (node (lf 4764917767) (lf 136905775456473) (lf 4764917767) (lf 4764917767)) (node (lf 8191210140627843072142) (lf 3187075) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 8855401012569777553438) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810635) (lf 9372081028500401651824) (lf 1810635) (lf 1810635))) (node (node (lf 7527046286980976582794) (lf 141304358756543) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1908873) (lf 8264843985735028801552) (lf 1908873) (lf 1908873)) (node (lf 70922862567457) (lf 8265069182209072152622) (lf 70922862567457) (lf 70922862567457)) (lf 876647)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 102816619585683) (lf 9298086833846011674640) (lf 102816619585683) (lf 102816619585683)) (node (lf 15638143177) (lf 9150512902146787754038) (lf 15638143177) (lf 15638143177)) (lf 110016824881924623630630956)) (node (node (lf 972878685320413320) (lf 3547567) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362543157) (lf 9298077833243826683932) (lf 4362543157) (lf 4362543157)) (node (lf 133055269986450) (lf 8855446071655795523656) (lf 133055269986450) (lf 133055269986450)) (lf 66528305913909))) (node (node (node (lf 1122437) (lf 17114833147) (lf 1122437) (lf 1122437)) (node (lf 10625756967207516209168) (lf 927820693310562320) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956087) (lf 7896026213243641315372) (lf 69823350956087) (lf 69823350956087)) (lf 15101305037)) (node (node (lf 96216999387275) (lf 70927023743041) (lf 96216999387275) (lf 96216999387275)) (node (lf 59927477723149) (lf 6715398548333900709904) (lf 59927477723149) (lf 59927477723149)) (node (lf 141300197695649) (lf 8264961099116549947444) (lf 141300197695649) (lf 141300197695649)) (lf 7852630117)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 9298239956233342550032) (lf 134702591025331) (lf 134702591025331)) (node (lf 13758980237) (lf 9372026953419035902006) (lf 13758980237) (lf 13758980237)) (lf 8855504637150434525356)) (node (node (lf 33537050976269) (lf 3359063) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107379) (lf 9372026939125384740892) (lf 12685107379) (lf 12685107379)) (node (lf 122610110881991) (lf 9150548943038434689100) (lf 122610110881991) (lf 122610110881991)) (lf 1117027414004498612)))) (node (node (node (node (lf 286731) (lf 140204444672183) (lf 286731) (lf 286731)) (node (lf 8117414155484147122316) (lf 3178861) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860077) (lf 7600878300367170224158) (lf 68723570860077) (lf 68723570860077)) (node (lf 48934106603593) (lf 9298239990318203011150) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 24740152582155) (lf 139105067245757) (lf 24740152582155) (lf 24740152582155)) (node (lf 417827) (lf 927851479636181027) (lf 417827) (lf 417827)) (node (lf 106115691405487) (lf 8855364991469339918380) (lf 106115691405487) (lf 106115691405487)) (lf 14966972575)) (node (node (lf 7600842271574514024582) (lf 141304358969585) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819243183) (lf 8264961079325340647440) (lf 12819243183) (lf 12819243183)) (node (lf 47834058006599) (lf 963869282075836468) (lf 47834058006599) (lf 47834058006599)) (lf 1108013067185733798)) (node (node (lf 12282224791) (lf 3178785) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680279) (lf 7084360458003596869660) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583948877) (lf 9150512907644345892928) (lf 7583948877) (lf 7583948877)) (lf 8657969261))) (node (node (node (lf 9592469058911473827845) (lf 70926621139061) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 122606352326799) (lf 3277173) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714816837451367415836) (lf 8855337962174994251806) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101272279) (lf 9150666042126304673878) (lf 15101272279) (lf 15101272279))) (node (node (lf 112709673787531) (lf 2089087) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450151) (lf 1117024657037197379) (lf 1450151) (lf 1450151)) (node (lf 140200551768223) (lf 9371783754641110941742) (lf 140200551768223) (lf 140200551768223)) (lf 141302345441441)) (node (node (lf 720655664502898824) (lf 9482770506747171700960) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16174817457) (lf 8855337954478412857360) (lf 16174817457) (lf 16174817457)) (node (lf 1035945575865450695) (lf 8855301946572114755638) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1941739)) (node (node (lf 10805747849) (lf 3244349) (lf 10805747849) (lf 10805747849)) (node (lf 135801968418967) (lf 7896071240443822080028) (lf 135801968418967) (lf 135801968418967)) (node (lf 7583899665) (lf 8855355999663247949896) (lf 7583899665) (lf 7583899665)) (lf 16846348531))) (node (node (node (lf 11208351879) (lf 141303956283577) (lf 11208351879) (lf 11208351879)) (node (lf 53328528793629) (lf 3539325) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 9298167906335885885470) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1827019) (lf 1228822) (lf 1827019) (lf 1827019))) (node (node (lf 17043571204107) (lf 1153061709118619838) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772016813) (lf 6420178585559972954128) (lf 15772016813) (lf 15772016813)) (node (lf 106115691421857) (lf 1144009971320127534) (lf 106115691421857) (lf 106115691421857)) (lf 942187)) (node (node (lf 12013756563) (lf 3326211) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376486105234) (lf 1116971880478834704) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 13893214411) (lf 1116992771199762486) (lf 13893214411) (lf 13893214411)) (lf 110016824881924623227781164)) (node (node (lf 10537361547) (lf 3260743) (lf 10537361547) (lf 10537361547)) (node (lf 12953526453) (lf 9150512887853136592924) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 9150666034429723279432) (lf 1761367) (lf 1761367)) (lf 112434676557187077582389300))) (node (node (node (lf 1646729) (lf 17114816747) (lf 1646729) (lf 1646729)) (node (lf 10805829777) (lf 927827290380066844) (lf 10805829777) (lf 10805829777)) (node (lf 34638576148527) (lf 7527136367765052981292) (lf 34638576148527) (lf 34638576148527)) (lf 14832738461)) (node (node (lf 113809185431687) (lf 70926889525345) (lf 113809185431687) (lf 113809185431687)) (node (lf 12684992677) (lf 8264925050528321617936) (lf 12684992677) (lf 12684992677)) (node (lf 9445602264933595545760) (lf 7379535397975390371892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443613413)) (node (node (lf 12147925125) (lf 3178773) (lf 12147925125) (lf 12147925125)) (node (lf 134702322573477) (lf 6420178592157042720796) (lf 134702322573477) (lf 134702322573477)) (node (lf 15906480269) (lf 8265006138411358617658) (lf 15906480269) (lf 15906480269)) (lf 8523751503)) (node (node (lf 88521223397517) (lf 3227993) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 6715398556030482104350) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441649815) (lf 9150666036628746534988) (lf 119311441649815) (lf 119311441649815)) (lf 66528440377399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310421687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34636831121431) (lf 3309933) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311925) (lf 8855256897381701435422) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526426882121) (lf 1080981565829988436) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 42333143965709) (lf 141304224719037) (lf 42333143965709) (lf 42333143965709)) (node (lf 15369412773) (lf 1080976068271767619) (lf 15369412773) (lf 15369412773)) (node (lf 140200686117047) (lf 9150593961442522431532) (lf 140200686117047) (lf 140200686117047)) (lf 6510338137)) (node (node (lf 1140973577) (lf 141304358904001) (lf 1140973577) (lf 1140973577)) (node (lf 11745419407) (lf 7600896307069098344464) (lf 11745419407) (lf 11745419407)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638257865)) (node (node (lf 100615985488019) (lf 3293473) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 8264952078723155656732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5302198289) (lf 8855446067257749012544) (lf 5302198289) (lf 5302198289)) (lf 132506990739632))) (node (node (node (lf 10000375941) (lf 113643749955258445145505848) (lf 10000375941) (lf 10000375941)) (node (lf 105014032031887) (lf 3211639) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 9150503881753393463326) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272265) (lf 9372062999808240975958) (lf 15101272265) (lf 15101272265))) (node (node (lf 95118293082253) (lf 8523833407) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450149) (lf 1135043453861691459) (lf 1450149) (lf 1450149)) (node (lf 9371810785588751483038) (lf 9371810776238875213870) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1153045214564941984)) (node (node (lf 792721505079361672) (lf 9482770504547611443392) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 92484965266054652776169490) (lf 8265060158517142978576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1035945575865442438) (lf 9371846809433940754486) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 68727060930661)) (node (node (lf 14564139157) (lf 3211583) (lf 14564139157) (lf 14564139157)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 12396716463577138528272) (lf 8265069196502723313736) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 16309182643))) (node (node (node (lf 13356032135) (lf 9445854497302812360920) (lf 13356032135) (lf 13356032135)) (node (lf 53328528777233) (lf 3539327) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298023808193998979228) (lf 7084333445201925619756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056403) (lf 1556542) (lf 2056403) (lf 2056403))) (node (node (lf 43433863667727) (lf 1148555360443547838) (lf 43433863667727) (lf 43433863667727)) (node (lf 15772016779) (lf 7600770206279531741200) (lf 15772016779) (lf 15772016779)) (node (lf 106115691323553) (lf 9150593962542034059310) (lf 106115691323553) (lf 106115691323553)) (lf 1892581)) (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325524299827) (lf 9150548910053085855760) (lf 64325524299827) (lf 64325524299827)) (node (lf 13893197963) (lf 9150548930943806783542) (lf 13893197963) (lf 13893197963)) (lf 132507057823949)) (node (node (lf 12550660251) (lf 3178833) (lf 12550660251) (lf 12550660251)) (node (lf 16711688377) (lf 1116978477548601372) (lf 16711688377) (lf 16711688377)) (node (lf 65426781003847) (lf 7896134317226884448332) (lf 65426781003847) (lf 65426781003847)) (lf 112434676557187076642734132))) (node (node (node (lf 5033287691) (lf 2072701) (lf 5033287691) (lf 5033287691)) (node (lf 123705863954577) (lf 918821190502998046) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705583) (lf 8265006130714777223212) (lf 69823216705583) (lf 69823216705583)) (lf 6510338135)) (node (node (lf 96217938911371) (lf 70926621089857) (lf 96217938911371) (lf 96217938911371)) (node (lf 15906349229) (lf 7527082309176361648144) (lf 15906349229) (lf 15906349229)) (node (lf 581699) (lf 864790090139303988) (lf 581699) (lf 581699)) (lf 1876133)) (node (node (lf 30238650327047) (lf 3293461) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702591025301) (lf 9371657643955939688476) (lf 134702591025301) (lf 134702591025301)) (node (lf 5302181903) (lf 1008908577555513402) (lf 5302181903) (lf 5302181903)) (lf 8523669551)) (node (node (lf 103914386186381) (lf 3359067) (lf 103914386186381) (lf 103914386186381)) (node (lf 12550824091) (lf 7600842271570151194654) (lf 12550824091) (lf 12550824091)) (node (lf 135804653068487) (lf 963883575726997582) (lf 135804653068487) (lf 135804653068487)) (lf 69826975031351))))) (node (node (node (node (node (lf 286725) (lf 113039213253971785714155574) (lf 286725) (lf 286725)) (node (lf 121508719763613) (lf 3539297) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 9297942726354516951070) (lf 35738222026797) (lf 35738222026797)) (node (lf 8191327264458147414166) (lf 9150548944137946316878) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 10403045515) (lf 68727329366077) (lf 10403045515) (lf 10403045515)) (node (lf 106113677893777) (lf 1144009971319988270) (lf 106113677893777) (lf 106113677893777)) (node (lf 96111964126363120197550110) (lf 7600959372857044434988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101321423)) (node (node (lf 113811198697607) (lf 116061638510497148659564608) (lf 113811198697607) (lf 113811198697607)) (node (lf 103915460010125) (lf 8855247882485865283600) (lf 103915460010125) (lf 103915460010125)) (node (lf 15369609349) (lf 918833285667848244) (lf 15369609349) (lf 15369609349)) (lf 843815)) (node (node (lf 10256777044239291965458) (lf 3277079) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122059683872966) (lf 8265042170506912530496) (lf 122059683872966) (lf 122059683872966)) (lf 13503584177088205799470))) (node (node (node (lf 1204359) (lf 9372063017957968363734) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 3260783) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810925) (lf 7600923336363444011038) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048137830297584173128) (lf 1135039055815114836) (lf 103972048137830297584173128) (lf 103972048137830297584173128))) (node (node (lf 80999653353768227677749252) (lf 139104664527037) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 131948912214083) (lf 15503581351) (lf 15503581351)) (node (lf 105015911309471) (lf 9371756733043346669614) (lf 105015911309471) (lf 105015911309471)) (lf 8657838113)) (node (node (lf 88520417992845) (lf 141304224686305) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460911) (lf 8855301925681393827856) (lf 12953460911) (lf 12953460911)) (node (lf 127007486189767) (lf 9371954894725486215220) (lf 127007486189767) (lf 127007486189767)) (lf 16175145161)) (node (node (lf 10134659209) (lf 3277107) (lf 10134659209) (lf 10134659209)) (node (lf 135802505339063) (lf 8264961085922410414108) (lf 135802505339063) (lf 135802505339063)) (node (lf 7583932489) (lf 9372026958916594040896) (lf 7583932489) (lf 7583932489)) (lf 7986913395))) (node (node (node (lf 1105927) (lf 141303956300009) (lf 1105927) (lf 1105927)) (node (lf 8191075032088930599054) (lf 3342711) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 9298086841542593069086) (lf 106115557073053) (lf 106115557073053)) (node (lf 104576584825608356753915930) (lf 9372063005305799114848) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6346382602072256233604) (lf 141304358985919) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1908913) (lf 7600761199080276983824) (lf 1908913) (lf 1908913)) (node (lf 70922862583869) (lf 8855355985369596788782) (lf 70922862583869) (lf 70922862583869)) (lf 942181)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 102816619602099) (lf 8265069165716397735952) (lf 102816619602099) (lf 102816619602099)) (node (lf 13490512009) (lf 9371864823832450269238) (lf 13490512009) (lf 13490512009)) (lf 59930162339885)) (node (node (lf 972878685320429716) (lf 3350935) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651826838) (lf 7896125283639350624284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102158438002440724053245970) (lf 1080973869248577608) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329415221))) (node (node (node (lf 9731907719) (lf 9445854496202495295672) (lf 9731907719) (lf 9731907719)) (node (lf 10625756967207516225564) (lf 810727102260609040) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823350956091) (lf 8855247897879028072492) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 2015350) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370723245044590043142) (lf 70927023808609) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 128655344107658) (lf 7379472327789397770256) (lf 128655344107658) (lf 128655344107658)) (node (lf 106115557105825) (lf 7600878312461798129716) (lf 106115557105825) (lf 106115557105825)) (lf 1990891)) (node (node (lf 10182981059645083369476) (lf 3326221) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93089501971846011145191444) (lf 9298167898639304491024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7315496973) (lf 9298167919530025418806) (lf 7315496973) (lf 7315496973)) (lf 139104127393965)) (node (node (lf 18143888187405) (lf 3342673) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341499) (lf 9298167905236374257692) (lf 12819341499) (lf 12819341499)) (node (lf 119311441748167) (lf 1117004865827668044) (lf 119311441748167) (lf 119311441748167)) (lf 1135043461982863588)))) (node (node (node (node (lf 286727) (lf 136905775538359) (lf 286727) (lf 286727)) (node (lf 8117288054694580748428) (lf 3260771) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504349) (lf 8264952079822667284510) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076798001593970114710) (lf 9150593980134220103758) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1663115) (lf 141304224768237) (lf 1663115) (lf 1663115)) (node (lf 15101075617) (lf 1008906378532118582) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608588390430) (lf 9298077842039919706156) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114587351)) (node (node (lf 7600842263877932630150) (lf 141304359002353) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 7600878292670588829712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15302459524) (lf 8855364995867386429492) (lf 15302459524) (lf 15302459524)) (lf 16577781959)) (node (node (lf 10671546515) (lf 3391773) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 9150368772665060474908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999912930287337614) (lf 7896134310629814681664) (lf 999912930287337614) (lf 999912930287337614)) (lf 8657969261))) (node (node (node (lf 872488965) (lf 9372063017957162926262) (lf 872488965) (lf 872488965)) (node (lf 105014166282391) (lf 3178869) (lf 105014166282391) (lf 105014166282391)) (node (lf 95509714830349899919687724) (lf 7527172388865490616350) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12691900407449987498056) (lf 9150593984532266614870) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 81000834017453136196747268) (lf 9445872513899808129212) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 466993) (lf 1080987063388209187) (lf 466993) (lf 466993)) (node (lf 140200551866527) (lf 8264961095818015064110) (lf 140200551866527) (lf 140200551866527)) (lf 141302345490593)) (node (node (lf 88520417976457) (lf 141303956250817) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686289) (lf 7600959357463881646096) (lf 11879686289) (lf 11879686289)) (node (lf 127007083520135) (lf 9372062981116543303732) (lf 127007083520135) (lf 127007083520135)) (lf 893035)) (node (node (lf 12416458903) (lf 3522871) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322675) (lf 7379562406379015110684) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583932433) (lf 918844280784126024) (lf 7583932433) (lf 7583932433)) (lf 16846332147))) (node (node (node (lf 9597689991) (lf 136905775325369) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 3219847) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 9371909846634584522782) (lf 139100905971869) (lf 139100905971869)) (node (lf 2056413) (lf 1146892) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980775231620) (lf 140204578889919) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8560118009300832780424) (lf 8855139796094808195088) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 96718788228421268288241696) (lf 8855364992568851546158) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 942183)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 837769598330101906) (lf 9371873810140984098832) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564270217) (lf 963870381587464246) (lf 14564270217) (lf 14564270217)) (lf 110016382146554406048989228)) (node (node (lf 2080612379) (lf 3162439) (lf 2080612379) (lf 2080612379)) (node (lf 12416639157) (lf 9371864809538799108124) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610195) (lf 9150593976835685220424) (lf 64327403610195) (lf 64327403610195)) (lf 68727329169461))) (node (node (node (lf 13490004101) (lf 16980599019) (lf 13490004101) (lf 13490004101)) (node (lf 10805829789) (lf 79170474893328) (lf 10805829789) (lf 10805829789)) (node (lf 35738356146207) (lf 8264961094718503436332) (lf 35738356146207) (lf 35738356146207)) (lf 16980386013)) (node (node (lf 113809185431691) (lf 70927023611969) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685025453) (lf 7084333429808762830864) (lf 12685025453) (lf 12685025453)) (node (lf 141300197630113) (lf 8855256909476329340980) (lf 141300197630113) (lf 141300197630113)) (lf 15906709733)) (node (node (lf 12147925139) (lf 3260687) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 9372026932528314974224) (lf 103915996995733) (lf 103915996995733)) (node (lf 130305886871693) (lf 9372062982216054931510) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007368015970476)) (node (node (lf 51131384569877) (lf 3539287) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107355) (lf 9372080982320913285148) (lf 12685107355) (lf 12685107355)) (node (lf 135804653084887) (lf 9371909871923351961676) (lf 135804653084887) (lf 135804653084887)) (lf 1135041812513980596)))) (node (node (node (node (lf 548875) (lf 136905775440087) (lf 548875) (lf 548875)) (node (lf 8117414157133615890572) (lf 3195245) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 819741999237611550) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426882133) (lf 9372026966613175435342) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 15944059559941) (lf 139105067180221) (lf 15944059559941) (lf 15944059559941)) (node (lf 3557072901) (lf 1080973869248479267) (lf 3557072901) (lf 3557072901)) (node (lf 106115691405471) (lf 1116987273641623596) (lf 106115691405471) (lf 106115691405471)) (lf 17114587295)) (node (node (lf 1187857) (lf 141304358969569) (lf 1187857) (lf 1187857)) (node (lf 11879702671) (lf 8855256889685120040976) (lf 11879702671) (lf 11879702671)) (node (lf 47833655336967) (lf 1080962874132299828) (lf 47833655336967) (lf 47833655336967)) (lf 8121032777)) (node (node (lf 14429708439) (lf 3211553) (lf 14429708439) (lf 14429708439)) (node (lf 65425170161715) (lf 7379508363183486566428) (lf 65425170161715) (lf 65425170161715)) (node (lf 5302231057) (lf 9298086860234290741312) (lf 5302231057) (lf 5302231057)) (lf 141303419347177))) (node (node (node (lf 9463472261) (lf 66528440393817) (lf 9463472261) (lf 9463472261)) (node (lf 122608365609119) (lf 3309941) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 9298059819944828796958) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136903762043081) (lf 9298239994716249522262) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 112710479093899) (lf 8658083959) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515687) (lf 1135039055815114819) (lf 1515687) (lf 1515687)) (node (lf 7084410014100092207262) (lf 7527136368864564609070) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1153045214564942040)) (node (node (lf 792713258540826760) (lf 9482770506747171700928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16174686353) (lf 7600977371862391160848) (lf 16174686353) (lf 16174686353)) (node (lf 963883583378350214) (lf 7600959378354602573878) (lf 963883583378350214) (lf 963883583378350214)) (lf 2056427)) (node (node (lf 12416458901) (lf 3277117) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 8265006121918684200988) (lf 105015642742935) (lf 105015642742935)) (node (lf 7584096273) (lf 9150503904843137646664) (lf 7584096273) (lf 7584096273)) (lf 16577880275))) (node (node (node (lf 13355835527) (lf 136905641107641) (lf 13355835527) (lf 13355835527)) (node (lf 35736342749201) (lf 3359103) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298023808194401697948) (lf 9298239963929923944478) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2056415) (lf 1310752) (lf 2056415) (lf 2056415))) (node (node (lf 25839664226315) (lf 9445881521099733975230) (lf 25839664226315) (lf 25839664226315)) (node (lf 15772115117) (lf 6715326490739862650896) (lf 15772115117) (lf 15772115117)) (node (lf 141300197744829) (lf 8265105211006091182126) (lf 141300197744829) (lf 141300197744829)) (lf 876611)) (node (node (lf 14161436819) (lf 3350935) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376620322962) (lf 1143993478645710864) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15772262603) (lf 1135007169977679926) (lf 15772262603) (lf 15772262603)) (lf 132507057873101)) (node (node (lf 12550643867) (lf 3293511) (lf 12550643867) (lf 12550643867)) (node (lf 1515701) (lf 9298086840443081441308) (lf 1515701) (lf 1515701)) (node (lf 65426915254343) (lf 9298239987019668127816) (lf 65426915254343) (lf 65426915254343)) (lf 112434676557187077582258228))) (node (node (node (lf 1138699) (lf 17114816699) (lf 1138699) (lf 1138699)) (node (lf 12953329823) (lf 783713199668355102) (lf 12953329823) (lf 12953329823)) (node (lf 34638576148511) (lf 7600923344060025405484) (lf 34638576148511) (lf 34638576148511)) (lf 16980353181)) (node (node (lf 96217938927759) (lf 70926889525313) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611185293) (lf 8855220860888101011472) (lf 11611185293) (lf 11611185293)) (node (lf 9445602264933595480224) (lf 7600896326860307644468) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941733)) (node (node (lf 810733704834072708) (lf 3195157) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573461) (lf 7084261378811794538524) (lf 134702322573461) (lf 134702322573461)) (node (lf 1062970472097464460) (lf 8855337977568157040698) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8523751471)) (node (node (lf 103914654638235) (lf 3277145) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001528610995) (lf 7084333437505344225310) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415255) (lf 9298239989218691383372) (lf 135804250415255) (lf 135804250415255)) (lf 69827109511255)))) (node (node (node (node (lf 1106053) (lf 135805995245751) (lf 1106053) (lf 1106053)) (node (lf 34636831121423) (lf 3342701) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221912093) (lf 9150404802561591132190) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332287332425) (lf 1117010363385823316) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 42334217707533) (lf 141304224653533) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682631049348) (lf 1117004865827602499) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115691307167) (lf 9298167914032467279916) (lf 106115691307167) (lf 106115691307167)) (lf 6510321753)) (node (node (lf 2214731791) (lf 141304358772929) (lf 2214731791) (lf 2214731791)) (node (lf 12819226767) (lf 7600923328666862616592) (lf 12819226767) (lf 12819226767)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175145189)) (node (node (lf 118208171532435) (lf 3424553) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091763) (lf 9150395794262824747036) (lf 105015777091763) (lf 105015777091763)) (node (lf 7584096335) (lf 9298167925027583557696) (lf 7584096335) (lf 7584096335)) (lf 140753663525040))) (node (node (node (lf 1155205) (lf 141303956300021) (lf 1155205) (lf 1155205)) (node (lf 105014031999119) (lf 3228023) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 927828390294700062) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711950553) (lf 9150666047623862812768) (lf 16711950553) (lf 16711950553))) (node (node (lf 112710479126669) (lf 8523800639) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 6641530507245635469328) (lf 1351817) (lf 1351817)) (node (lf 9371810785588483047582) (lf 7527172397661583638574) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1153045214564909216)) (node (node (lf 1204243) (lf 9482761497348356702400) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 8855355968876922372112) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (lf 68727060930637)) (node (node (lf 14563942537) (lf 3244351) (lf 14563942537) (lf 14563942537)) (node (lf 7010591510958326464662) (lf 7600959364060951412764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396716473472877428752) (lf 8855365006862502707272) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 9224480056519836713138))) (node (node (node (lf 7305658333200028598407) (lf 9445854497302812360888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 53330676293661) (lf 3178881) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1622086) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 2105473) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772115083) (lf 8264852992934283558928) (lf 15772115083) (lf 15772115083)) (node (lf 141300197744817) (lf 9371954891426951331886) (lf 141300197744817) (lf 141300197744817)) (lf 1925349)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 9298122862643030704144) (lf 64324987412501) (lf 64324987412501)) (node (lf 1053955576194228362) (lf 9298122883533751631926) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139104396091597)) (node (node (lf 12550627475) (lf 3211601) (lf 12550627475) (lf 12550627475)) (node (lf 2039993) (lf 8265105201110486532124) (lf 2039993) (lf 2039993)) (node (lf 65427317907527) (lf 8265069198701746569292) (lf 65427317907527) (lf 65427317907527)) (lf 139104933028083))) (node (node (node (lf 9597722763) (lf 68727732084845) (lf 9597722763) (lf 9597722763)) (node (lf 123708011454623) (lf 864785690750451747) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705567) (lf 8855301941074556616748) (lf 69823216705567) (lf 69823216705567)) (lf 8523604055)) (node (node (lf 113810124955787) (lf 70926620958785) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906218125) (lf 7600869285471334072336) (lf 15906218125) (lf 15906218125)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (lf 1892455)) (node (node (lf 47830836371463) (lf 3326229) (lf 47830836371463) (lf 47830836371463)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 103915996881045) (lf 103915996881045)) (node (lf 647183) (lf 8855446063959214129210) (lf 647183) (lf 647183)) (lf 8523472943)) (node (node (lf 88521223348365) (lf 3440987) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845856947) (lf 7895990176750040891422) (lf 16845856947) (lf 16845856947)) (node (lf 122609976533143) (lf 1080977167783460942) (lf 122609976533143) (lf 122609976533143)) (lf 113039213253971786519593046))))))
set_option maxRecDepth 524288 in
private def p458706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc4658e670e061eac7a988090f0228fc7c4ca4114493dde72d8e630f2239a4457879f110a38527afce5b1cc61e442708e69115e1e7c442828b16d93b3604182fb1d993d764d48f4f03113c260a685cc9d6f0c440178e4f005a001c00283131cba020c75b82e505d20bec1f083f31cb639647ae8f63128e3c244d18f870df63994793c7a91e4d3ade1898e5d1ebe00c4729802f1c9e018c002800300021b8c3738f77041207fc72d8e570afe03844b4896d1286252c4ca898504c613347348f89030639641c98eb69f1300140008063000615fc070896d129626140c285d51ec60e4c1cc8e67119620c27c3c0c50a213dde39a8e63005a00bc72780311ca61b7c7b887370dce020c1898e5d1ebe0c440bc80d300ca01847bb8e5902960fcc7bc8f7b00560d541ab82e11cca22c472d836b06e60eac1788887059e017c2a28bc29eef1cd473186e70dc600bc7278083062639741888063000a000c000857f01c225b44a58985030606141c98f09073217541f08f771cce20c417088cb05f639a44428e5a9f0b1bec3744f7586b20d027afc063000a000c0008f751ebd3e0e43e888108ae135c7344f818dce1b7c7bfc3830fdd3df63768e749ef7052c1b783e506a93de60a5837702ed3dd67ba83e1062200bc727808305c20bec72d84171eef00bc727808307c20c4417082ff1cc60ba439686df05d600b47ae8947142e1e44770cee10ea13dd67ba83131cb93dd60f28f089d6b052c3dc8eb49ee717e42fe86649ee315cc2884f0987260c440188e53005e393c0418f091cb2052c1f983571ec31b9c1744f098726018c002800300023d741cc89471cce285c78485d51ec13c262bf806300060004070896912da25c44a1894b12a627744e98a2b1e113c562f085db1cbe3c547304f6f81060ba27b6c7a70dda3dae4a38a0b0db53d760318003000225ac7ae4f698ac216f2784c02f1c9e020c069806300ca00b4000857f1ece3c247b2c0cf0ac215d42de87911cc53c260178e4f00c6019417582ff05f60bc47318e5b0f2216f42b08f6510623c2446588d10e720b5c3cf858b1af53d9e37f870f0a3e397a784c7910e5e20c437488cb1e7a1bec7348f090e993d9601686e10a213d8e0318005000600047afcf5f03053d860c28f5f930a252c4b68f5d8afe03827adc007000a1eac1a24f59868a3d5e4c18f55949e268a7a9c5d50bb617847308e5f0a8614d27a8c14b06de0f941a74f4f92a626227a6ce5902960dbc0bb4f4b859e15142874f498e6a3b3a7a3c7b906ad3d1672983d702ed3d0e4a989709e8301e479fc2ff1c9d3cf636286c3116a232c3c08f3b8f2639a279cc7590dd13a0e0a08e829e6f1ee479ac7350dd13cce1f1833e9e6305042ec81889e5f0ddc3f64f1f8d961b1c1f18f1e9e5b009c1c9839b1e570d4c3dc8e669e530e6c0c64f2786ba0d0a792c32f026d3c8e527896a9e4320dc4024f1f828a3b6a78ec5410afa147a773c0251dcd3c6e72f805b1ca93c661ca81889e1b3c3472a4f178dce1f9a78ac5430a1d3c4e012873505fe0b920b5c16b000a0592788c14102c93c3e1f082e89093138472b458d9092399a2c4c5890caa1632786c0531ca13c2e0b48013015d3c264418e649e0f079c1364f0586be059a4aac95712a93c0e4e78a4d12b93c060f681eb1ca606e472b4eff8a3e16e477ecef7139d3bee01283311dcd3be619b81369def29344ee4d959dee365470788fd1b21365647d89011b293bde7098e0d11fe364a77ac34f1cb13bce19b8333199e240465c4ef190123bbe5218eed94522752775c4bf1cb93ba63f38e6480b3016472a4ee78e6a0b9235ac6b51cad3b961948ee49dc73b8c2da85b71b793b9603380f3026d3b8e5a385b1165d3b862b085109dbf216c35a84ed12793b760dc8e529db70e541a24ed9949e274276bce5907da396a76ac11b01c53b4e012801f0aea032a631c5751c9d316e1b68375059d2fc662d8c6317e211bc21c8c68812f131c441842e8127024c04b801c9da314fc2bc85d50a2a397c02b853692cf255c4b34ecf81120c7c1f982e89d9b0f9c1704ecb829600aa764c7b90dd13b1e3d686f50dd13b1618f8e5c9d871ba4760c7351cc53afe005801303193af60f5814500663aee1ad81609d730d6c1a04eb782963ad61f98356831712444df894b130a061e0c3800d03153ace01f80431c9e079c729480390061b3c4034eb18a16143c33986f711613abe43e85d10fa61f5c37683651d5b398c4508e5a9d571bec021850e9d531c24753c57d0096147a752c5d11d471444750c0431ca53a7e02b85389d3b1bec021850f1d2e20242f085db1d37397c2a18e609d331b1c36a87529d2f0e4c1cc8e590f663a561bb814b06a53a4e0b187cd02c13a4629f85431cbe3a3e2bd8e8d89fa146a745c3ad02a2068a744c7a7027e05440a38e591ca60a541af839706813a1e3e987d50ba20d64729804302ed3a163d388370bb6200a741c5d903093a06727803f019d39fe18883131cfb0b9473dc0891ca139e61ae83651cb2394c0a5803d005539de1ac835d06ca396472987b902961ba441183529ceb0a543d486da9ce70fbc04682e68a3f13f428f4e718e5e289c50d874d0d861e02737c1ff018d39b6262821f091939ae1f083e31cb20ed40a8835681630bb40f680ad815a000c05840e7843e0396072800b01cd) (q (ReplayFast.packedGroup 6 0x254c4ee8a2f130a274c5158f671f463e6c1688f649f3700c4729802f1c9e00b400280011f363eae25d8fa7843206127d1c4d909c239a43c98f691f2214427cdcd291cb2020c2ea8fa3106220bc1738fa50f5a20cc7c58e649f330b541c98cef005e393c0318065005a001400180010436037c4b4896b12da25c44a189471296254c51789a3130a274c51581850baa15fc7d78f671f463964418882f0f4a1eb44198e6501063e2c17383e107ce3c9c72d4f8b85fe0bec7318e5b0dda221c1ae87d49edf1ee472c4f478dda34ee3a7874b05d621f422e42d5893233bc031802d000a000c00082d5116a12b4258857f01c625b44b8894b12a6261451581891f463cec73488cb1cce1c0c7d88d3a9e7700bc727808305ce0bfc3c98e630e5e1e1a16accef00c60024003800300020b5473387031a761bac37b86fb1cc6399439787a70db6282c4a3896b0afe038a69dccef00c600b4002800300023c542bf81891f3e038a16ac2d5005e393c7b1821b1cae086424c8cef00c601940308007000a000c0008f3b0afe038c4b5896d128e252c4d1898513a606247b385d510623ebc3d28e59068a0f8406984bb09b213742708e6901060c6c17382ff05ee15fc3c9879f059e34ec6a585450b113cee0188e53005e393c0ff806300c200b400380050006000424d84a505460ebc1d38e591e763e44041857f05ce038c7d382eb05fe0bec17b896912d6398c72d82cf1286251c39787910e1628544d18fa51dc210441a04f3b81a604c4192832b018e034414980850aea398c2bf879116921a1c2c54d2982963d1a16ac0311ca600bc7278f630436395c0ff849919de018c032802d000600042bf80e312d2250c4ee80830e6a0b540678e6310f31e447b4449999de00bc7278063000600047c583930932395c2bf80e312d225ac4b689711286251c4a5895313ba268c4c28a2b10f23dbc0178e4f00c6019401683e101063b341f982e51cb6396417f8f271cc639943c886fb1f3121e6016800500021cb47d18185043221e445a878b0f0e1c0c73388cb1e7521e60188e53005e393c0ff8063005a3e6c25f887909aa137404187351a5112667c5839319de018c01680050006000410d80df12d625b44b889471296254c4d1898513a628ac0c2857f1f463eac45a84991cd2232c73387031e2a3ec63c586f70e5e398a24cc02f1c9e3b347b78e5b095e12642668bf69f5717541c9806500023eac72c8faf1cce1ff42ed87fb198a39843208ce29f5f1ee47b388309f570e4c0178e4f00ca00041cc8e671ece20c43d68e651f560f847938ecd1cb53eae0178fa99ede393a7d1c5d50dbe1b8c373872d1e2a399c7d188309f1733bc0188e53005e393c0318065005a001400180011ec6086c72b81ff1f1615fc071896d129626144e981890baa3eac7d48e5902963de40dc8e610bb6399c3dc8f67075e232c1a986e9105a0dac37988669f53000c0008063005e393c2bf80e312d6251c4d18fa89f5700040028cef0006018c0328f630436395c2bf80e312da252c4c281890baa274c7c580311ca63eac72c81b91cc2176c73387b91ece3eb61d788309f57000c000806301c625ac4a389a3005e393c7d4cf6f07c23d6c7338fa780c60194003800500060004071896b12da251c4a589a313a60d147b38fa58f4a1ea475b4f8b9ec6086c72b821919de034c031802d000a000c00086df0e5a15fc071896d12e2252c4a98985145606242ea8f151cce3e2c7d1c8b511963cec3c34f8b8dce1b8c41883af1f1639627d0c1831f3f25b47ceca4113093e6e25c827709813e667b485109f1b1a8c3184f77948e06247afc95713153ade7c28e649ce320c47334cef81a600c4729802f1c9e018c01683111d6e0864111821b01ba397472b81ff1f1a020c76682e905ca396c1f083f307f60bac17f82f705e23964731879119de0e4c1cc8e671a5212fc45a88d1119639a44428e71129e269c7938e650df614447b8856d1eed3c9e00380051e4d34a67af857305160322677ce630f221cbc72c83e10062394c0178e4f00c60194030802d1a52399c67788cb09521e7c6a58d3b0b12149c2a28529036e0ab41674d29805a0024003800500021c0c3d58f5b1346269c4a3894f1306283c0c486db0dd63c52677cf9719de34a4388870b059d33be73187911cb2396c37986fb0f3a0b3c732838907720d746774d299f2e398c3c88e591cb63dc43748f5f0f5a12fc73288b107120ee41ae8887059e34a43938d029f2f0e9c26c84be9f2b04c419880c69f27150c29d4f918de61bf41674f8d8062394c0178e4f1d6e086c72b81ff0446397401686e71f1a39640a58f791ef606e47328e5b1cc21cd41f98e6306ae1bb44438393000a00041aa835706b20ebc73387a70bb620dc0c487d513023e3e5268a2e9f1b00b40178e4f0062394c36f8f711d6e086c72b81ff0446397406e82190622034c03180830e6e1ce439a8ecd1f160e4c1cc8e671f1a0b5c06381311ebe12fc46888cb1eef162c7bb4f8d9d9a020c17084b705e23d7a7c5c02f1c9e3b3472d87351cc600b40188e5303fe020c3c887390e6e1b7c7b8872d0dce1b8c0318065000e00147c583e105ae033c2b08f6913ba277c4a189471342285c19e834506b20d743638e650e9621f43f74f8b9d9a020c17082f11ebe12f47c586930b153e2e45a8e630f22) (ReplayFast.packedGroup 6 0x7fc06382eb10f2399c3d583990bb61c0c7f1c18910123f864c48a01148921e603f8057005605240a685751cc61e4439785730ada15843878fdd0af2161443c866505aa277c43a89470dd2285c375874e9fbf00bc72785751cc600b403180311ca6016c7288f131f8a1e44730856100fe015c7658e5900ca00140008e570d46170c4ee894313023f7c73383990bb606227efc5751cc61e442b08e611cae1a8c2e189dd1286288439788b50ae615b402b807f005605340a48fdd0af216143c38665062221d443b82e89fbb1c3c29c853d0a021a3c40d86651fb721d43744fd787a2072a7e2c02f1c9e00b40188e5300b6394478980571f8a399c7ec8e611fae3f327ecc02d0062394c0178e4f00b6394403f8f1300ae3b2c72c87ab0aea398c03180650012001c2a187030a1e1b7437585390e5e15e436d88791def3bdc5044fd79f8a399c01680311ca600bc727805b1ca201fc78980571d9639641cc87ab0aea398c2b0806300ca002400380050002176c0c48981130626244a1894712a6277450a89a3141629141a083591fae1a8c72b812703fe031c175872f0f221c0c3a8874f1efa201443e86eb1cca20cc3f84fd78f22170a7e2c02f1c9e016c7288f1300ae01fc0188e53005a3e4c7e28fc29f271c3c2f98f929f8b3c4c387802f1c9e15d473185730ada158401680311ca6016c728807f00ae018c032872f0f223f1409381ff018e0bac015814d02923f5c2bc85851ed20b5433289df128e285c3a786eb0e6e1ba27ebc07f00ae00ac0a4814d024e07fc06385751cc61e4438785730ada14f429c810f021a17f42a28501064a08cc16a86650f3a39743748b6f10de22ec13b82791fab24ec7344fc5805e393c2ba8e630f2239840bc8f130e1e15b42b0805b1ca2015c03f80311ca6018c0328061005a395c35185c313ba27844a1894b130227d401581491f8a14f42c282d51fa7209c41883d303953f16789870f005e393c032802d000a00042ea85fd031218bc16a8fc49f9f0b0c0e54fbd927a39a2789c02f1c9e018c032802d0002397c3828fcb1e26399c7de88b50a221bdc731872f0f2215ec28f87811f133e244e94fcd9caa051c7b14f3d9e7a3972789c02d00020194031802f1c9e397c7e5870500b6394400480051f9a014c72a85e11e26148472c89d5129e261c0c4839b1cba144436f8ece9f9b00b40188e53005e393c72f805b1ca201fc7658e591e263f0a7dec02d005e393c02d8e51000201940318e5f1f963f3c0298e551f9a3984288850b0dba1b842bd8fbc9f9b016c728802d005e393c0188e53000201940318e5f1f963f447e780531caa395c7a58e650e0a00247e64fd180fe049c0ff80c89f9f00b40188e53005e393c02d8e5100fe3b2c7e78e589f873f0c72a4fcf805a00040328063005e393c72f8fcb1e96399438280090a221bdc731872f0af63df428f8ed914153f362ec8521139e250c4ee89f10af61a8c2e086290f223eca7e5c7050aea398c2bd88791dfa147a7e4ca4d139d3f1e51489e29f8b0e4c41988289f87051c0154fc180563efe0a681490cc93ef63208065001200140008827105217541c9851d1f77210c0c44f1380ca002400280010e1217841cc81890a42210e77689868373210c730405b8062394c0178e4f005a06e472a81471e26397c02d8f629f7327747dbca4d12d13d8e041802a9e273d8c73387030062394c0dc8e55028e00bc727806300ca00b40048007000600042c0851f139e27444e98943128e252c4ee8a0b12da038c188808300563c4c731872f10f23d2c73287a70dda1b6a7daca4d13e13ece7528fb18dee398a7d7c5430bea14ea7d1c5d70d4620dc3174f9b93ae1b6c4a98a109ecb396c1b78e589ec73d8c72e80311ca606e472a8147005e393c0318065005a000c00083130afe038c4b6894b13a6020c015805b1cbe1c1428f41ab835639827b1c1b91caa0eec0188e53028e00bc727806300ca00b400480030002020c015805b1cbe15fc382851f139e27444e98943128e252c4ee8a0b12da038c1888f131cc61cbc43c8f4b1cca3df475a8e589e971bec28846038c06397a79dc6df0a2139b604081f903c50b5637087b50f6e0b52042c56d010a157a677c7270aa125c64b684999482274a16acf710cc906e606980311ca600bc727806300ca01840168005000600040bc8cef05aa397411180df1ec625b44b78393072a0e6c4a5894f1cb2399c4c289d31382052c3dc8d29030a0d4c1f085d506de0dac1b98e5b093222d42468e6d0986131c72b8e6903fe23240dc8e610afe17647b38e5f01060ff4416802b049e211c48b805d052604c4167449985aa397411180050002018c0018cef01be25b44a58985030a17547b1839b1cce0e5472c89d3072601942bf8fae85ab05e406980311ca600bc7278061005a126416a839312e2399c1cc8e5902963cec10d8e5701060c5418d83f300560d3c1ab805f036e0dcc3708f4a9e7700c472982d512e2399c1cc8e5902960e4c6778063005a0014001800101be25b44a583f3130a0d5c0c286e11e2925c624c8cef00c6000c0008f65116a12b44658e690afe1e4c071897112a628ac79d872d0f0d3e664b88a0114553d9616a8393093233bc0188e53005e393c031806500c200b400180011f32395c0ff8083062a0c6c2bf80e312d225b44b889431296))) (q (q (ReplayFast.packedGroup 6 0xf841ac903f08ae048c82fc2011cad4176727870f0ac21cec73a8e650f5a1bec41f905b8fce4166339857720a3155c3744e758e5e1e4401686ed1cea396c176874f142a250c4b489a120a639648218e5d2097408482a4e758dda00240038e75128628247be86db1cb21e948254e758dda265450a874f0e960bac04c887d20b2397482390510012001c00287a91cea283c4a789a706820d141ac83e108a9411e2759047043a395a82cc6ed0012001c00284d720860f9c22a8e5906b21ea480ece75203a0d0282bca29134d4156728805701123b2a829c007000a1ea41ae8340a0a3413472c504f875e3d42826c7b92097052c1b7904987da0d5281fd03f08ad411e26184eb1cae1a8c135504593120d044a989a8a0831ea4003800500020d043ec89a30c3a4102821c3af1d6941064a38983031140fe22a81e505d602b281ec7ad107e1bd444c87e685ff0f84041873505fd3dce3dc870f075e34a441883f507ee3dca17fc2ff05cd3fce1c1889d0fd53bde2b085750ada15cc7318ff31ded40ee370850e9fe71c3c1c990331cca1bb40168009000e1e44397903b142a250c4c08a0914423df436d8e590f4a40944188e510baa17f42fc857f204e3fcc72e503b8dda0e4c3a588871cb6082481a90399cb240de0a587b906de0d4a81ac6ed0e96221c72d874f05d621f40048007000a0e543d48f7d1cba283c26b894f1e8e11644d3835907c20d0a819c7ad107e20a2818c223030940be1fc83fb0cc9405e1158e6d87d239b277bc5730ada1c3c0168ef71d561eb437d883f0fce209c44685fd0a5a3efc7b14ef78aea398c387802d000a000473085611cca3bdc29f87910e5e40bc4a189811442404472c90251ca215fc80b8785031a3fcc18882190a863972817c72f0f221bb40168009000e28543a588871cb6082480f8e57205a260c4c289471296282c809896d0db639643d290251ef639448108e5ca05b0014000902b031239442ea80570a75405e3dc80050002175480b502b800a0004814c21b0305409e1d78d2907ea0fdc3324ef79cca15d4731802d000a00042b08ef71cae07fc3c8872f203e285450b8943128e2604510901113be39648128e510afe16f43c280d90305409603f902380ae3b2a810c003000215fc111831301d1407e3768009000e00143a5874f10fa221c1758e5b09d6117422c835906de0f8472c833d1efa40764d38a29141d406e4a190199302062280bc831075e397480ac2230305404650489a12021404e50589a32023002400380051efa1ea43968341068a0d741f080831fde0b9a77bc6ed0012001c00280010d463bdc2ea81891302260c4a1894713e2282c314862f0f86403e39786daa01b015c7284ef78e1e00b400487910e5e402c728807f00ae3b2c29e8e590af23df477b85b8a0170014000821b023e060c2e189dd201329344c05007824e3942797c66d0d6d3a768028e651d2e1bec74e88070f4a1eac4198f2f1cb140163d388370ffd400e3768a2f0faa0d641f9834e9d8b0e6c76250018fce1fbc4198377100a1eac72c4f218f4e3c827ffc0051ffb00040c44ffb83ca080405682ed1cb53fe63c8872f0f0139be08b802d05d60264727807f1cdd3dfe3a787510dd61bb443e88851cca396c3d68f7e9fef1cd445082fd0ed53b6e00380051db53fd63b1875705c93fce3c08785000a0004089c48509020632088c111004a044a7f8ca0112c93f6600280011faf08740c24fd387c63c9a7e7c8a109d624ea7e1ca4d14293c4e49489331ba121e62a086a10b75150e1d783f3098101960028003000206147cf80e880c33e7c070405b8d421e542dc40318e0a1cbc3c88784805f00b401780311c9e394c02d8e5100fe3c4c02b887900c601847e140638a86142a030c87900b6394478980311ca600bc727806300ca01840168fd91cce3f4c7308fd11cae3d2c732807f0d463f3c2bc8fd704163dc406786eb0dee0bac731872f0f2217044ef8947142e1d344438fef85f6396a7ebc5830b0a398472b86a300fe015c7658e590d7200ac0a681491fae233c3324fcf8e1e05e47e88e5700fe015c7658e590a7214f42a285fd104a204c7e786b90d7e19447b888cb12361bdc72e82491cc60e5410e8fdf8f2230727e7cfd102f201fc7658e591f9e00ac7308e570d463d2c73281491fd23f5c4658e690f4220ec71f4fd99cc200b40188e53005e393c02d8e5100fe3c4c02b8ecb1cb221e47a58e650f52001400083990bb61c0c41b81891fc220127e9cf130e1e05e4016802f1c9e00c4729805b1ca221e47e880611fbe16142c18fd90ca20b5428585251fa53f662c185851fa2015c03f870f0d72398472b86a302f23b2c72c802b02923f647eb4fed9f9a398a7efc02d005e393c0188e5300b6394443c8fd11e261c3c0bc805700c214f42fe8fdf0c9a194416a81cb07be0f444144feb92a627e27efcfd100fe1ae47308e570d4605e47658e59005605247ef8fd782f2395c72e8249072a08747eb8c1a9fd31e447f3ce631fcb1bdc2884fdf9fb202143738fc49fb30b547e24fcd8e621ba27e2c1cb074e0f7c4144f599eb2062243cc05b1ca23c4c02b802f1c9e00c4729802d1f8a21e47e64fc580b6394478980571f263f6473348799f8a22d40178e4f005a00c4729805b1ca201fc78980571d9639640318065000a00047308fdf024e) (ReplayFast.packedGroup 6 0xf947bd84570f6608041048e651cae393c7908123148e259c81f509f914215843d5900f1e42201473288330dea0e0c3f8509b8412393a807c7ab000e001451d8a3d1286251c4ae89a320c20d047ad8e4f06b20f8410484569def399c2ed802d0ac2398c77b8e5d0736403c72d90991cb2052c84d8e6506ee1ecc1aa83e1117e415484ec3132042088c248896f1452270284dc5db206b00140009034a1330e6c3d583e31eb6268c4a38a3d212f22fc404500f9cce39741cd85db201e39640a5836f1ffe26244a98a451e4239943d99048a11b4094728500f9cce39741cd81790672403c7328383113a4174727820905f6117427584e50f2222fc72b83c31ada1a8c4998d68a0bb22741c187ab0736176c37d87f11066201451d8a3d148a250c4a3895312ba268c4c490611fb2406e2758e56a01f0e6c82e4ef79cc6002400385611dee396c80d8e59029642341c98e971cca1e9c41b86ed2007400c4a18a09201d400e4439002a11b398c2b0908ca12b3f0c4c05093929e286a846c5db211a399479086ed110e28ec4a1879121231cbc847ca150e9542360a583770f66422e1f98354a03715847318ef71cb60e642ed800500021e44397901b0732176c0028001142a3d74844c7ab000e00141a08f5b082210343a850879e42414c835cf5514793bde2ed8009000e3bdc72c8f511ef60e4c3d287b31cca3c843769065947a251c505900e9def3bdc72784d70bb61eac1cc90651cca0e0c44e86fb0fe220cc4028a3b147a250c4a3895d13464182832c39920bb176c0048f21147a251c50590649def176c00280011dee39647a88f7b07261ecc732903583123f847904ef78412135c2ed83991dee39941c1889d1e6f0f9c22b4ef79e42404c5278a3c9d3339843878ef720ba0e4c8198e65206a396c74c86f7097e39741ca8f36897f393c2b8856b0dee1c3c8198e65005a001c0028f731cb21ea41ae84bf128625a44d0834307c241c46cbc0030002046c2bf906b01c2138410d8e56897f393c38790331cca15ac2b88f731cb241b40018001132a365c1f083f907f63c9c33289a320de251c728896b023615fc07180e120ea0c4410c84be9b2f15ac2b88f731cb21bdc836870f005a41c43878e4f0dee1cd437487b5132a25748198e6506ba1ea42b8856b000e00142b080d3023615fc83a84b9097641ac18a896b128e268c1a18d970ece0b9c012808d0cca17f434a853c9b2f393c6cb80ad080e10545948bbb04e204e26cbc1eb082e102472b8d97046e162a74cce5b0726393c387802d0ac2398c1768887210e39741ca8e5902961ee41a9882906b220cc74c904b928625a48254e998dda28545178e990fa9421e73188871c9e0bb437680090ac2420c50a894314121cbc7be9085a0863962841c72f0ea540d682e83931dee393c836870f206e39641ca8e5d09ae40d42b58571114241a44a1896907ce41f2834c8a109ae39844ca9068a1030fa4332906f1ca241fe08d9066a0fb12ec83c907b1ca2046c835507ba0de08f433250798f6a1cc443d50698e6a0f9c17e82e709761164044821903ca08047288e57023641a283bd06f1ca141a63518264a06b0e4c81b8e59072a39748198e650012398c81a8a1512862824832c72f1ef940d61c990331cca398c3768561208639643c8872f0e9e40d417586750aee0f9c2ab855905cd417677b8e4f0e1e39842b0905d1cc61bdc2b58571207a3994834894312d226044d090651cb6414c79bcf371cb1419681e8e650dee1c3c01688a120ca39748109071a0ee3942832c70f000e001426b8f731cb21ea483883450682257c1f08359128e115c4ef82011cae048c815900d20c941a67308ef71c9e417473185710ad626544ee90691cb640bc72e8fa1a0f23e8472850798dee1c3c016907780ae41bc839c73501121ba401587b51f7d40be81e8e650ae215ac8368f731cb2414c4d1894712d6260c81781170236048c7288e5700ae08cc18f8089021540be2b8856b0dee1c3c2b0907520e641dc728906f205d41de00180010afe40ac07180e11cae0c4410c84bf0e6a0fe41fd86e90cca203c35789390ebe24f283ac4c309c2395c35181eb04d941ce8358e5100ae419472b8233063e12f2835c003000215fc07180e10622086425e50698ac2398477b8e4f20ba398c2b8856b005a22848358e5d20c6046c0918e511cae015c837820109d63f0483450639142265481e8e650e1e00b48238fa11ca2015c8378fc120c541c63d490609f8302241f88fc0a0c727747d08e5100ae257437b903f06de39643d490611346251c4c1906320d141be02b870f0bfa161429e4fa1800a000481082231f4141ae7308ef720ba398c45089dd12ba1584727903d1cca15c42b586f70e1e00b4002800109ae3dcc72c87a920c2268c4a389830d32045c08d81231ca2395c02b823304020a4c34d81890a1e175429f853d0af216e43c68ff68d3315844ae856b0ae23dcc72c84d7114240f473287a920c2268c4a3898312d6277473086f720da1c3c8338e5100ae418c832906b1cae0fac1f482330cca17f435785850d3141b63db85f91e114196002800120c941ae26b88a120d30bf422c5063805a001400082011cae143c3519062a0cf000c000857f01c60384188821907ce12f2832c6a3205a418e0c4853f0baa16ec2bc853ca0c3001c00283450682)) (q (ReplayFast.packedGroup 6 0x7ec5d380a118de1d9c3b18d6711c2358a85ece65209e39643d48e4f0ae21bdc836870f1cc239a441d8c9f0f6a203c856d00320de1e4c7278e510236398473486a1005a001c002856120a21a1c36085350a7a080429f80270b8605dc4ee8359215941467278e5102362d9471f8ef900a201cc29d50038ae215ac7308e690d423cbc3328e4703f62f940508c9d0ece1d8c72288e11c7d327e3878f348eab398474c8e690d42398c3ca87550726400c74b8e670e1e1eb441888290bfa210479790af1cb622148438e4f05da1bec82885770ce6390464f83310f45421e734870f0f5a20c42fe8f2f1cc21a847348e631cb6221438787ad0df615cc8438e691cc61e543cf8e40a15f3a5c73387ad070642bc3d6802d201942de0868e50a0071d541c98e991cd2398c3ca8e610d4200b40bc90b3200639741cd83951cce396438787b9204a34a441888291ca217f485b82231e5e31440ee824ea0073a647308e691cca20ec73186ed0eaa0e4c0048007217a399c1cc87a71cb2052c7a890031cb542f67348e631cca2204730883b07261e5435085610e1e42f472d90bf1cb21ee47d68d29105217f41fb90b71e5e22ac72050bf91021bb43d4835d0faa28bc5188a331286251c4a589a114c22864793890b080e420a85ed0b3209e1c8472c50b39cd2398c73288811cc220ec3ca86a12172424472290b71c811c863878e691cc639944408e6110761a842b990b30bfa3cbc39087b5101a22a472247219cd2398c732888107261e5473086a1105242dc72088a910e221bc6bf86e906761c8469090bb86f2219a85bc7250f460b0c43350b38e1e39a47318e6511020e4c3ca8e610d4220c441787b51152429435b8ef78d0e14d42a28ef6a14b39043928ef787be219a3aace991cd2398477b8e5d0eaa399c2ed88391172429c4034f4d829639623aacef71cba3a647348e630f2a00b400380050ac23d347ec8e4f0df641641ac838306ee396c72c888505da0f8c3aa833d20eb427c50a50598f5a1c3c82c4fd99cba39a47ec8e5b098e396c3d6870f1cc6398473486a10ac23aac29f90b7110a1c3c3ca86a1104e20cc4858a65129e278c02d85790a7a015c8524fd99cba398473486a104120e0c3d6870f1cd2398c3ca900d02ee17f4013853d0f3e1a1c45d8e429e9b1c3c77b8e5d1d3239a473187951cc21a84732888121663d3472d857320ea22cc72c8fd90f721adc34386c10bfa14d441381b7216b151443350b39cd2398c73288810f2a398435090b91fb2424633686b70caa15da7ecce611cd2399441d8e451c82359c1e98fd89e9b20ec73187950d4200b41048f4d1102001400090112026250c4a38a5f1306240c485847303053bde74c8ef70ac2398473486a11cc61e5473385db2122399441c8fb49ef71ecc7bd4fb5800a0004755853f031218bc7da8980a1233c8437688811476250c8484fc38e5e1d2a77bce631cc23a6473486a10e1e3f0c77b90b30f5a1bec82885770cda19cc3f783831cb6221485a8e30a16739a473187951cc21a84732883b110242e485985fd1e5e359c40c8e44a17319cc2bb865f115142ce7308e691cca20ec6af8e3b1c6e0e9c7ecc72510cd3bde7318e991cd2398477b8e5b216639943d68fd9075e3a527ecce611d3239a47318ef71cb642cc732870f0d423f6485bc5fd1e5e1eb47348e631cb622142b986fb210e42d63d68d6710321f9a859d0751cb215b42b98f729def3a647348e630f2a3984350802d0ac208248278e591fb23bdc2fe8e650f5a40323cfc79f058e1e6a858c71f0dd140361c182090ada15cc37d87ef02ee22547df4fc38e1e3a647348e630f2a3984350802d0ac217547d68e591fb2393c7e18e5b110a41d41768e651d561bec29f8755142e251c4ef805b0b8615e408d900d0a791d563aa86c51dc13f0e2ea870f1f5a3f647e187ad070642be37d9059a0b21fba7e1c5d50e1e3eb472c8e991cd2398c3ca80090ac2399437688810e5e3df43a58fc3141142b61a0909f928626827d6c7b91f593f6674c8e591fb239847348e631cb2396c83a8e650e1e1eb44138841110a1e5435085730df61e6c84f87e51c821adc343906f1c2a42962bf8e50a13f1fbc843c8af10de1ba283ac8850dda414c1ae883b0f5241564d587d512ae28e27ecce991cd2398c3ca8e610d4205e42b082091dee39947e2c3830f5a08243878eab0a8e3f1426a83e705f6114a77bc6ed07ce404441d88810f52250c50a8a2f14be1d543ea890b05d60d6426184529d33398474c8e670bb63bdc83a8e5d073615d472786f71fb23964852802d000a000452289531312063411190549fb30e6c2ed8fd91cb60f8c7ad89a3128e28f445f8e9c9fb30e6c2ed8561213e41742758e651cae3c847f08fd8a0eb398474c8ef71cce176c0028001210e0e4c1cc8e591ea2396c2ba8e4f1e920fcc728811b1b2e25a44b68943129626544c290751f5542ae1158e56a10f176c8438e590dee429c852cf21214a3992853c00500023dda852c89921430ddc3d987eea10f176c8508e5b000a00048438e650dea22648538e4f0e6a42ac1f090a4a1571eac0038005215a201441987f106b20d044d1894712d642aa856ca3f129625b4855cd971ca20c7c04482e8a15329044d250a78bb6001400082ff214b3d747ad50a3822e170a850c56109ae228484f8e5906de) (ReplayFast.packedGroup 6 0x243c1be83bf0a5a1d523acc6730fcd0d3e00280010d46131410e8183130226144a1894b132a28544df82670916105c2098750845720fc3d68383113a1fa20f9c40d005a39840bc85611cca1d64731875d1cce389c1cd8e5d118e23342ba8e4f0dee15ac2b8873503e618242e4850f0a561ba20f9c3991cb2052c1cd8e5d072607cc37283571e120fd433241f387260e6c72e83991cb23d4472d814b1cc2176c37487bd0cca0fd41a78e3b09c208ac0f984b703c63b140128e309c77398472b86b90d4607ac0b98bde9c4f39943ae8e670f4e103445a8e610bb620dc85387fe8ebb1584730840d1cca1d64731870f119639743ae8c9f872a396439a86f71d911d7620688cb1cba232438785611cc239943ac8e63116a00b464f875d0cda246c39a86f71d9239647fb8e5b07c64274728856b00ae41ca708d0251cb1327e387881b1b011d7620685611cc21d6473188cb119223147088e5d0e1e22d401687351c4e395c3ae8e5b193e1ee472c83e3213a394402b80890a7a00ac2aa85711f7d327e3878c9e9c63162c29e475d8e1e228410084eb127e1e343b1875d08b23b241f08e59213a1ea476d8e511346015c73f89470a7a288c2bc87889c4f001400085610d4608740c18981130a250c4a589dd12da408472880570a7a14ec2bc853f0b76048c6314e118e1e202c6c0c735193f1bdc37448e187c2427472847dfa04639423acc8b50012001c37687591cce176c3d3883720ca1ffa3acc6ed005a232c72e87910e5e1d641c983951cb2052c81b8e5b110e1d2c50a894312d240847288057011200aa3acc72f0f221bb40168005000239d472787df128628543a588871cb6082480f8e57043a060c4c18985128e252c809896d0eb121867318791119639747328e61102a243448a8755072a396481b8e5b110e390471b86131c4d1f7e016896920221d66810908d1cb11d567308d631ab6184c6a9440d9cc205e474c8e690eaa218464f8e5b1b3e399c2ed88391d2e238420686870d0a1d6445b8e3c8eb31d6429a87291b011d667338e690e1a21941e988b71ac110367308e691cce20e437a86a10ac21d643468e3b1c2210343af87df1c6138467308e691cce20e470888b71c8d384672486e8881b001c00287a50f66201472c8a3b147a250c4a3895d14be268c7ad834105fe1014208840d081e393c4858e110b4602b2724ce671cd21c3443283d3116e35a271dc7570f2634b645b8e4291c339847348e6710721bd43508f2f0eb21824470875f1a5a38c63c98e3e9a5b0f7c43287291d5523863d88007000a34b4800835906ee28f472c89470f56268c1a047599cc239a473388390dea38bc6ac88e107a61d643ef88650e1a1ba20fcc1f91c9d367e38787351d8d1d6e3ab875a993f398464f8e690d42399c74b8e611cd220e42ed8fb49b030f7c4324d2d8f621fba470ce691c66356471888e107a638b43928864993f0e0c45386f50f5a1fba430ce611d3239a435081791cca20ec64f8e670bb621744308d2d0c92192c33686091c5d34b67328e691cb6220c42e8e6110761a846968d810cae1a144568e449b0339947348e5b11062174730883b0d423cbc3048e450cba22b2696ce651cd2396c4418e6110761a847178e3b0d6e195c4564861993e399c4308d1f87260e6c1cc8e5d1ea23962430cc9f1cc2399c2ed90351cc9217642e82cb10c1327e7308e991cd2399441d87550d421c3c64f83930ae223b483686f70bfa3cbc6088e5b1106347c4148e450f6a22b268fce651cd2396c4418e610d422034679cf3919371ba43ab87931c8130467978e611cd2399441d86f70aea393c2b8856b072640dc72c83951cba225c332900303f60fa44068f391cc239a43508cf30dd21d6e3ad8c9a91db398473486a11cca15c41c9870f106220bc3dc87b51cb223b472d88ad11060d746968d251a3e1adc3458181182134b61ec83890582219a476c3930e1e20c43dc8e590f6e1ed437386e1105e398473486a10aea393c476906f1dee394408d83df10ce0b1c1668725026e1e4c5b148ed872a39747308e690d4215d472785710ad63cbc33281fb07d234b447687670ebe326e3c98c9b01422f8a476ce69214a39246c08cf311da0cec3b58d9f08863492696ce611cd21a8443e8cf30ed61e4c7218d7f11ca0cec6ce84431a4133ce3b187252176116a64fc70f1cc23a647348e6510761d543508fcd1cb6220c64f85fd1e5e1bdc6798d651ace203479c4cf3903e206479c8e44993f399474c8e691f9a396c441870f0eaa398435085750dee15c464f8831105e1ee43da8e59115a0d746b38cf30d6e1a1c1ec90b50a69327e7278e651cd2396c441870f1cc220ec3508c9f104e1ee43da8e59115a0d747228d2d0d6e0f3c1c4906f057a0afc728813702362dc27e6c70f1cc23a647348e6510761d5435085751c9e41b437b90ad0bfa3cbc85f8d65174e20347e650bf8dee207c40c8fcd200542b672786f720da1c3c7308e691cca20ec8568c9f217e20c2856ce4f0ae241b43878e69104e1e943dc87b5215a396264fc80f193d42f6727906d1cc239a4732883b217a17f444b8ba71032400a44bc3eb112e41e285ece4f20da1c3c73490bd106220bc85fc7b5174e41bc77b87931c9e394408d8e611cd21a8458a8d630e4a3be41648866974f15c42b58e611cd21a8479786651ad2)))) (q (q (ReplayFast.packedGroup 6 0x2400380050002158474c874b1fc628544a1894120da4004801c56d0aaa393c0498bd30ef62fb2800c5771f7e405c3324d8189ae080473187911b013b162b68e4e9d331b3c36686c3000e00144c089831286251c50a89a31eea34ea49ece570d7217f483786871ca214d429f87912015112673181f3005a39842b08e991cba2614762893d09d6112472b8fc31302250c4ca9047022e048c08f8e4f1ca201fc063493d8ac2398c72e89851d8a21f449e8fc31cae3f3408b87911fc71bfc36686c3000a00043a58a17128e277c2e185bf0a7e15e429a8f518baa062249ec6cf0d9a1b0c4c08943142a28bc3a5878d127a20cc3ea8e8706b2052c7a88e58930b079410082091cae393c10e8fc302462614132894b13313b160168ec509d6395c7e189811286265482381170246047c7278e5100fe3f4e17d80c69d8b1b3c3618007000a000449d89391d8a1e34419835906de39641a089a11346250c4a389dd145e260c3ec8fc31cae3f3408b85c30c2a06227e1c00500023e3e10e81829d33398c0f986ff0d9e1b343618007000a39842b084d7209e396474c887d0ce63f0c7c78833127a1e343a58a15128626044d08341068a0d641f0845306621e741668727205a395c7e680c11df215dc044831f0aae0ba27e6c00500020a4c10c81829f1f1bfc36786cd0d863e3a7e1c87d1cc6158410082091cae393c09187911f6b1bfc36686c30e96285450b8943128e26044ef902d0a7e170a7c7c5610f223ce27c2c6cf0d86001c002905506813dee7c789a09ea31b3c36686c3000e00144c089831286251c50a89a30ea60d1417583e108a53ce600280010e96285450b8a191286251c4a5898113be28cc3e98e87004e06242ea86150a7a15e42dc4e9989ae398c0f98179127624e4423884b1d32080476dc79d058a072a74cc4d712761e346c0d04f1cb21b3c36686c3000e00142b08f3706b20d044d08943142a1d3c17583e708b1262e73186cd0d8600140008d811cba262c72d88871d32285420689430c36406274cc8870ac235fa4c5c6a31cae1a6c73186cd0d86158410084eb1316241c74c8ec58d9e1b34361893b08ae1e341f08d3b07da285472c894313423b6a483c35906de241c72c4d818d46395c73186cd0d861584270898b1d8a396c4438d809d8b158473186a31cae13844c586cd0d8608048278e59120e0d6479b8e9990fa36062068d7f8f221d2a206c6cf0d8600140008a151432250c4a58981146610324c5c69b0d9a1b0c00280011066186c49e893903121e3443e898b0e96255c50f440d881a1f4a483c6cf0d86001c0028001068226844d18943128e28bc4c187d9081b184c0c441f3800a0004730840d116a07cc73489071b02241c6cf8907081a07cc7308e69116a00140008d7f1b03399c2ed88391d2e3ddc4014d7f920e10340f98e751cc21eb464dcc9b1cba38c47348e630f2a39d473086a1116a360472d8885098e242452f8943134235fc717c007000a0d641bb8e5907c60cf26c0ce691cea398435083831aff1bec3d68d7f10661fb26bfce691cc61e543cf8cf39d32358a64dce691cc61e5435088cf0f3e326c6b18cf31cb622147208673115d33ce7628e590706348419d83e71afd326e3508e630f2a209440a8e2d1c7e185c7104907881a07cc73a8e611cd21a840bc8e651076326c3aa89071cce21742ed8e2f0d1e182432e88d6920f397441d86a1116a1c3c6c08e5b1106131c4838a5f128626847e98e590f721bdc6794d819cba360477bc393072a40e26c0c70f10761a8440e8d809d33205471f47559cc239a4732883b0d4222d43aa4c9b9cc207cc7348e651076103473a86a102f2326c733885d0bb638bc34786090cba234a73ac6891e5d326e20688b503e639d47308e691cca20ec350870f11a2233c797857520da1bdc2b585711c9e199464e8e5b115a220c722880b1935327673487931cc2399441d86a103f61d6c374880b1c7e2f943b180a119392076405881d1ac939d67308e691cca20ec35087558ac2398c3ca86ed1102240c5308947142e3f0a0f9c40d116a39842b081f30eaa1bd444c8e751cba40f473385db1d2e3a6472d8ef72142396277bc7ab07c620248358eda9d333a5c2ed88990dea0e0c74c8e590f663ffc3f489891066254c52288069d330e0c74b85db11321eac82e88091c9e28f41868209128e116c4d183e11eb539d645a8005000239844658ec51cce39642ed8e970f563f8a3aac1f3081a22d473085611cc61d5473385db1d2e39d472e8ef70f66396484c8e991cb53bde2b08e631cce176c74b8e751cba22d40168ef71cb6426472c814b06ee0d541f08877213a237472886490caa40942bb4ef787063a6472c814b20913a6644e8e970bb600b43d5905d1012393c51d900f0412020c17d8943018e265408b90469ceb22d43c8872f1cea396c74c8e591d8b1ecc1bb814b1d2a12a41aa4e998f56202451d8a3d1286251c50a89a3211139d626b8f7b113a39643d5900f101139260a5837721151d560f9840d0f5a232c72e87551c630e4c1ca8e951cb11d5620681f30eaa38c271dc3310f3938c60f987ad0e1e3e12713ca4f14451d7641f87ad1fe51d56731872f0f22232c72e883f118a23243d688b5005a39840bc85610dbe155c1158e5b069e395c3ac85771f7e3aac0ff8f630fce1fb47bc805d1222) (q (ReplayFast.packedGroup 6 0x5dc4839050841300b42b682fb010608247df906d1ec63f0402b805d08b20b842748322805f397c0f9802f021b1c0c733403586b23d741a0402f9cca398c72f81f30d9e1b343618e610ac2043473490b30d421e5441d88810e96285c50c8947129615b42b98a611466242c3ea802f1cb6131c1ae8e5d1ee63962017c02f0ac239847328e631cd222040f986cf0d8620ec859809102b61b343ca874b1432252c51987d5052e00d44ac895b135a1a8450b894714c2242c1e686ff080608241b387211e7104367328e631cbe07cc37f802d1cc205e41b78393021a396c44382370cda112432a865f0cc215542ac86b91162138472e83951cb21ee476588291062015c296892d1ca2093c1118c37188e166c62b44e1910e15844c584e112764212224c66d1cc6221c1c981f30dfe1b3c361802d0ac215dc2248e5d072a39640a587b906a6409441483591ca220cc3ea8a2f128625a48104449910e1bfc7308f731cb2262c49d84e10891262e36686c31afd24ee1ae86cf0d8600140008a151432250c4a58981134228cc79387db0faa0f8430b8faa889305e422442379cca398c72d8887072607cc37f802d02f224ec32686550cbe19842aa8559116208dc72e83951cb21ee4765883100ae14b4728824f044630dc62a8599188d08de7328e5b110e1bfc36786cd0d86158411b814b0f720d4c3c8882906b2262a49dce651cc6396c443839303e61bfc36786cd0d86158449d8e5d072a39640a587b906a60d5c414883106b220cc2fe85f90faa28cc4a58a190ea60bb41ff83fd1c9e15cc332493b9cc607cc2b0893b0ce63ad411b493b9cca398c72d888703e61bfc36786cd0d8615842bb8f731cb20d7411b88b10f6a21bc438882910661f54519894b14321d4c175808305cd08de7328e5b1cb20d7444386cf0d9a1b0c11b84e1127624e43c6898b90661d2c3ea893d94321f7e5208a32846f399472d8e5906ba39840bc8e570d4634941eb81cb057e0e22086c36f0726398c72f81f30dfe1b343618e610ac240dc72c83951cba135c3ef82370cda262c43e8891124620bc2fe86b9201e15542ac87910e96285450b8943128e25a44ef856d1c9e41fc7288057046614e449e810c931719b40f98393206e39641ca8e5d1cc61bfc0bc898b0caa1ae41008ec509ae1b3436185610f220f9c22c84bb05d608cc3a78e51143e365c736c95712e5262e33684d70aee08244c586af201e0fac737498b8cda112635c85fd0d0e20bc29e884b00a2072a11bce611cbe07cc732836f072640dc72c83951cba1f7c26b8e630d9a15844c58201089221f43398891046e403c76285550dfe1b3436185610f221d2c50a8a171286251c4b489df20fe394402b82330a720a4c49ec53f214508de11b893d097625a421e8791128628547a3444984020e4c81b8e59072a112472e498b9cc2397c0f98e6506de0e4c81b8e59072a39743ef84d71cc61bfc36686c30ac2395c4c5887d1cda15542b68e4f02461e443a58a15142e250c4a3896913be41fc2e18e510a7e3a7a736c8910ce621f472f8393206e39641ca8e5d0fbe135c73186ff0d9e1b3436185610aee41b410487910e96285450b8a191286251c4a5898113be28cc736882f106624843e98be31b3a38b430a825b0b8539b600280010baa17f40c28fbf0cca0864736498b872640dc72c83951cba135c0bc893b1272211c4258eda8fbf398c3c886a31cae080434d84d71cc61b3436185610fbe21f433988910e9628544a1896920da24f4800856d1c9e41fc728823307ce12ea49ed06f046e3944149811720cd1f7e3518e5704021a6c224c4d7127624e442383e71c7611621b7ce651cc6397c0f986ff1cc215844c5836f1cb61124336893d0f221f7a743c9431302060a6e8c6cf0d860014000835d20a63e144d089a31286251c51789830fb6185c0c447df9cc6221c37f86cd0d8600b400280010ac21d2c50a8943130226848298e59208639743ef85770aae15542ac8ec91d96140402b85351ca21754111818c8fbf1ee40a586cd0d861d2c50c894b146628544a189810dfe1b3c0ff8dd08893399472d81f31cc2112473187911cc6221c36686c3005a15843a58a15143a250c4a989a112ca414c72c814b0f723a1c0f2867503fe393c2bb82ed015a046c2ac87de9d0f1b34361874b1432252c5198a151286260437f86cf1ba33a1c41988271b0317547ff44499cca398c72d888703e6158472b84490ce622c432f85770f2236024a7c94f12dd360644386cd0d8600b47da874b023e28547288943204a26848298e588893395c37f86cd0d8605e46b383d1039601d4038902d1ba22d9c4c085b51286423a1b7ce611cbe07cc4c58e630dfe1584224866d127a0804357836f10fa224449387911cc61b343618009000e001400085610e9628544a1894113023f8c08b906d200600b42bb866501023f4a1b7ce5f1316360472e8e630f220dba7e0c3f107de1992737c2fb08b10dbe27586af040219b437f86cf0d9a1b0c72f802d000e00142b083ed06b20dbc72c83411342268c4a1894713ba28544b5874f05d611648108e5100ae39bc7e085c30aaa14fc29c43ed8d9e1b3422e84571e8e285450e82fb07da250c4a98e4f1cb226844b290609b031abc3368e6309ae360443e8891124e1e44805500fa0da4002805d04f1cb2080473186cd0d86) (ReplayFast.packedGroup 6 0x1d763ae87b9172211bc5be47b988e211cc5ba475d977a2e1c2428b768adb00fc06482930ada1abc33242d785ae1ba2202c405175a106c67c4405881210145cd475b83aa075c1744755875e0d4239ac6e90a4e0212390c19b0d330f440e445eb807e3e1a2bac15503ae0d5227dc4fb1bea23fc6f844fb91fa24046f944e989d2392c4778e3e89d323fc4748e4289c308640888e5109c22bdc06e8b4889c3036c06c8cce89af303467c84af1a3512fe1f082e6819f033c7274497811a0ba2224c04920511046175842c863f0c7c728440d843208fc1178e511cae01e408c80e08087010c7a543ed872e20021e6c5eb0f6217321b7c4971cb90d3e7688e50852f0ccc27d41f39132214c0a5cf170ed104360aa81570cc900160048007000a1ea41af901c805f397c0f9802f0296043211bc7e70fde0f6443242018f661ba20a5cd9f03e6043473281f30dfe39840a58e690d4220ec1008e5b11061bdc2b887351d9239646e886e90f6a22b411b88ed1cea202c72242379cc239a435085fd101a3cbc72242019cca052c0f986ff046e0e4c81b8e590aea1bdc2b5857120da0e547278e5d052e39d446888cf04010a5e732814b046e41b40f986ff11da17f460842379cc239940a58e6910761a840f986ff0dee08dc73a881d1e6908de73081f31cca052c73486a1046e39744c285751c9e1bdc41d86ff215a17f42fc8f2f217e1d6c5d387b50dd108de37f85751c9e42f473a88d1119e1bdc2b5857120da080664e8664829707cc37f814b1196397464f8236829707cc37f8e6102960e4c1008e5b052e327c72e42978aea12fa100c14b0726228481b8e59072a397426b88970aea393c2b5857120da41a44a18969210241f20a5ce610296396c1008e5d046f15ac2b88fa0840315d472784bf075e396482989a1128626544ee902e829707cc37f802d1cc215840a58e5d0aea393c37b856b0ae241c408d90211f6e418a0a5c8a103e61b3c003800509ae413c44b8e590aea393c2b5857120da052c79b8359068226844a186990236048c7288e5720de08cc7df866507d2021c0f1414ba0da08040fd8e570cca41bc728907f1f3e40aa093c957135500be72f802f03e6043411b8e610f5a049c73a8c9a824f1eb411b88b51cc607cc7308561119620fc72e875d1cb638c43c886cd0d860d3c72b81271c9e0bb43a786fb142a1fb44a189a11c5d049e01681ff024e39640a58377204a23841aa41278f221b3c36686c3005a001c00283e3068a42744d08e511286049c03f8a15018e0bac3a742379cc2398c0f986cd0d8600140008561046e396c1b78e690f2a22143a58a151286260414b8e670bb63a5c0c442979cc60dbc73487951cc208242b086a103e61b3436182371cb622143a58a17128e27cc37f87ad052e0e4c41888290baa20cc31742979cc639a43ca86cd0ac21b0c72d88850e9628544a189a1005a0f3472e8fd91c5e0a5a1e6ce631cd21e5436685610d86396c442874b142a250c4d086cf000e00141e690430df639647ba9058879b39842b08e63041239a43ca86cd0d86396c442874b142e251c4ef805b14c228544a189a10d421b3c0038005210e0ebc72c8341068a10143bd890886df07cc08682371cb6398c0f986ff0f5a20fc1b786fb20b50dbe1b78e5d0f5a07cc37f883f104e40cc1c986cf005a0f3472c814b1ec614b475543cd8baa001c002800107c63d621b7c001000a07cc37f903307261eb441f88270baa15841d78e5903121b3c00380051302260c4a18947142a268c4c58367868210441a2423783e61bfc11b83931d2e399c3d688310bfa42ba17dca4f13e508de0f9810d070600b43ae82371fb20a5e37d9058846f398c3ae8e690f2a398410481f30d9a1b0c0bc8561046e21f43a58a17128e277c02d82971f8a424214bce631cd21e54350879f0ef6390a11bc7ad07060282104c53f1d55028637d87ee8113135c72e402f9cc6397c0f986cd0d8639842b08e65005e1d540448e5b110e082408688cb014239741ca8e588413221c36686c31ba2396408680a1805a232c72e87910e96412c50a4089916a399473080891cce176c41b8d1f214e200a044c7551196397477b8e630eaa1e444658e5d1cca07cc36786cd0d8639842b0904d1cb2028433686730ae6393c04482090e96285450e894312a626044d089651f86406c8304209800e001417d4089919639748268e59052e1e4437f802d041233cc48e891507da3a647ff85d520a2015c044816f0055082635189071cae13ac1f640a19cc21d544658e5d1cc61e4473281f30dfe1b343618561041215dc2aa80a10e9628544a189691302408472880571b0214f2050ce4f1cc21d544658e5d052e398c3c88e6503e61b3c36686c3000e00142b0887d046e1a6c48d8917123e0fb41ac83411342250c4ee8a15145e1d3c04c80a10b862fa43119040846f393c73087551196397414b8e630f2239940f986cf0d9a1b0c00380050ac208dc17dc7c90f960d044d089a31286251c4ee8a15145e260c3a790411ffe026430d85c28413232c72e82971cc61e4446288c90d9a1b0c016856101060bec10480c710fa244c08b874b1d323ffc7f1861b08190a5e10089850d46395a11bce630eaa1e440f98561046e175441288131ffe35ac48e8e98846f398c3aa87911cca07cc37f802d1cc214f4430802700ae))) (q (q (ReplayFast.packedGroup 6 0x3942083c1071ca114ce2998e5e8a4b149472f45298a52397a2c2ce5f0b0a3942087c10f1ca10d5e1ab8e5886a30d4472c44bd897a3972088c1111ca13b9e7738e62905720ac73341ab9caa06ac729453b8a76397a412c8251ccd207e40f8e66901f203c7334815902a399a1d4ce6707523952411c8231ccd0f0e3f981790672117c1e144b3896639724d6c9ad1ccd0f063f9845f06720f021e2c7f302f20ce41e243c982f2117c3f9833907910d1e1a38e588927124c72e44a9895239721d3ce67074e39721d2ce5d074a39521d6ce5d1caa0eb472c44a7894e39721d9ce67076639621dcce6707723972252c4a51cb912c62588e5c8323064472a41a18342395224dc49b1cb924de49b8e689d5f3abc73441259ca2049472742339cba395c1198e508b07397c2c18e5080ab0154728404f809e394202bce5100ae397a29bc5371cbd0f1e22f87f302f20f1a0e5c1790c2209440e543bf82f2117c19c83be870f0ce4201815b070d0e360ad87c106720e320e1c25102f2056c0e141cd84a218440ad81cc838f05e4128861102b6071a0e4c17902b618440e4438b8672100c3e0815b071513be73484ef1cad137e73484df1cb91e6673487991cc53bde77d8e6289bb395c26e8e5c89cf396c2738e56825b395c0968e50862b0c5472e41319cae04c472741299c9e04a472843199cba0c647284317862e394249cc9391cd11fa63f48e648fdf1fbc73247f18fe239923f5c7eb1cc9116622c8e5a88af115c72d445588aa396a3b5c76b1cc51dc63b88e628ec31d8473147678ece398a3b1c7631cc53b7e06980911e4902f605e8e4e85eb0bd472d42f985f2398a179c2f31cc50c0672d83011c9d0bbe1778e5a8613396c1848e628607398c1818e5a85e30bc472743059cc60c1472743079cb60c1c72742f785ee393a185ce4f0616398a186c30d1cc51f8e3f18e6486e739641b98e5286ef396472983771cc90dc672d8e6506e2396262dce6518b639621b5ce5306d639621c4c3390f82100c1c4438f8672056c20187c1071d10f621e8e5a889b113472d444f889e396a1c8c40302b61f041c843839cca396c1c18e528897112c72d43799ca60de472d437f9cb60dfc72944438886396a0b9c1731ca50d261a48e5882df05bc729434b869639620dbce53036e395a137c26f1cad0a161428e5685070a0c72b4edda1563972271ce5709c6396a0e0ce610382395a26cce5709b239720ffce571ca607fc72741a59caa394c0d28e569db7395c8038e4e84e309c472b42818502395a102ce5b1c9e081472b4ed19cb6417c7294ecf9cae3b7473048638c221f043f988628aa3184428985508a6b14d472f4eab9ca63aac7324eb188061f0475846438c863982385c70b1ccd1c463888e668e1f1c3c72f470d8e1a397a297c52f1cbd1eb673287ad1ccd0ed61da8e669d6b3dbc73345f79caa399c2fb8e608c0739543018e668777395472e83bb1ccd06e673281b91ccd17ce72f85f31cc10da672d83691cb10e8672a83a11cb10ebe7338e5d075e39621f2ce5b1cb20f9472e4ea79eca394a74fcf4d1ca50d361a68e589d17397472a8e8b1cb13a6672b8e691dbe39823b4c7691cc5133e2678e628edb1db473147578eae398a2b9c5731c9d15c62b88e628ad715ac73140c5818a393a2bbc0910e7615da05dc0bb1c9d15be731856f1c9d318e6318e62861f1cec0488403061d236e46f87f308be236a38ac5130fe61c522c4c0d30a26162202fc17901a6144c02f4e739ce6396a17ece6305fa396a1f9ce5907e63972748ce5d1cb23b3c72843e79cb60f9c72e431f863e3972737cfef1c9d39ae79f8e629c633c0473046fb8df63992717ce671cd639526f9ce911cc1374600f870d0a75367e15582cf0e160f1a6cbc1411f1d360600f870d0a7135fe0a0844887571c0c45f8782873f0eac1cf82ce9a4b0c44085c10b1ca10e8e1d183b3059d346e0a1835f193a30dc0b44cf3879e0e4264fcf7b0fb5327614a81430f520d7c1a045f38be6399a4abc95712fd326e1ac835f06a50ed672a83b51cb1068e0d18e54926b24d473448e9852a23a24a3c295110e251a62ac95713b130de84f897487ef39641fb8e5c9823008418882e4981b05040b18189177b40244ba435386a639625d3c04902822e6e10d818495ef1c0c7fc49ad874639624c5c141009a17847eb49858af600c24add0331ccd117622e8e5a92b30e4c40e4953876e0e94167494b8e5e1e3c3a549478f52050c1af87db12873dec1a1493b910a13345dd48299052399a485c59f0b2636d2413c8271ccd241e397878f110a1d32416c82d1ccd23f614a81430f560d6c1a148ef8e12147a1aac3551cb123b63828ea68a7b14f472f48e98f561b6a255c4ab1cb9125624a8e5c91c30e841d882ce88b7116c72d48cf9cce233c72e48a1809200723b9c7230e4e1db23b7c7050f1a15ec3c446f7807e1bdc28644d1807e3f92186ce5b061a393a09cc139058a04d210bc08d03ae0b9a106c2170ca20832267c7730dbe1dba157c0230052031a081c4cf055e134207ec10301fa00aa44bc393072a3d3440e48318bb220c472f405380a601fc01548618dc61c4c191832505cd20be37186e7104d20ae41586e5105d181629285870cb61812418c5d50bb614f4387c70f1ccd20761ca839b1e5639623f3c5550d2619923dcc7b30fd1) (ReplayFast.packedGroup 6 0x17e473344b989723972433c6110f82237c433485f91be1fcc3e0885e90cb237c3f9861110c9245e48b8e689247248c734492d925a39a240bc8171ccd206640c8e6690232044733485d8c221f043f988df10b920364068e669017202c733463b8c76398231bc6371cc13a5672c8e531d2a39923d7c7af1cc91ec63d88e648fcb1f9473247e18fc2399242dce6910b63982427ce61109e399a425ce67109639a21bece5306fa39921bdce5b06f639921b6ce6506da396242ace6510aa39a2422ce67108a399242bce6510ae39821c0ce650702396a1c2ce65070a394a1bace5906ea3992020c0411ca51e8646f87a08647034c22f83228407394c1018e5683eb395c0fa8e4e83f307e472941fb9ca607ec72d420b9ca6082c72741f79cb607dc72b42079cb6081c72b41fd9cb607f4727417182e2394a05bc0b71c9d24364868e68924f249c734490f921e39a2448ce5b112239a2447ce69111e398a456c8df0f82100c45648959cb62254732488d9cd2223473248939cca224c73148a59cc6229473244418882396a44ece5b1cd22274732445188a2396a453ce5b1cc6229c732443f887e396a068c0d11c9d03360668e4e818f031c72740cb8196393a769ce631da6393a0abc1571cb105560aa8e5882930524729414d829a394a0c9c1931ca9063e0c78e54833f067c72a4e899d1239520a9c1531ca9053e0a78e54828f39540a38e5282a339540a88e5888a7114c72d47ed8fda39920bbc1771ca5092e12880d308be092a122c25102f2034c22f8244841f056c0488251041d08360ad8091080609441064195832a39520cdc19b1ca918f631e8e608c7f18fc73041af9caa06bc72b41a99ca606a472a41b39caa06cc7304199833239520d8ce571caa06c473046418c82398231cc6391cc106f672981bd1cc105d60ba8e5282db05b472941c582f2056c128861103890ec672a83b11cb10c7618e8e50876f39741db8e54877b399c1de8e54909b39844268e6690a339a44288e64908339944208e66836b394c0da8e56837f395c0df8e60835b395c0d68e54806f00dc72741bb9ca606ec73041a79ca6069c72a40398072394a2a2c5451cbd153e2a78e608a93397c2a48e608a9b15347304ec79cc639947638e668f6f1edc73347b58f6a399a3ddc7bb1cb11ef63de8e588f6739943d98e588ebf1d7c731479f91be1cec3cf47a391be1cec3d146f18de2399237ace650dea398a3b2c7651cc51bbe3778e628df31be47314e779cee399a064c0c91c9d3bee729909b1cb502fe05f8e4e9cf339e472740c38186393a01ece53007a393a05cc0b91c9d020e0418e4e807f00fc727407f9ca201fc727452b8a56397a296c52d1cbd1c4e3898e5e8beb397c72a85f51cc1151e2a38e5e8a9739842a58e5e80bb017472f405180a2397a29cc5391cbd0c6e18d8e5c864339741908e509d2f3cb472c43399ca63a5c732415982f20ce40ad81588f37237c39d879a8f3b1cec3ce48a991be1cec3e088a89157237c20187c10e7622aa399c7331cc51cc63988e62888f111c72d44f991be094422f84f8925f24bc7344931926239a2222c4451cb510e621c8e5a8947128c72e44f391be117c20184f284ef09dc72b427f84fe395a24ec49d1cb9136e72e84db1cd1134e72d84d31cb9247e48f8e689233246473444f184a2117c20184f089eb237c128845f080613d227bc8df08be100c12884f6851f0a3c72b44d59cb6395c26a8e5c85230a4472b44e59cd2139472d443b8876396a48ec91d1cd1127e24f8e5c9227244c73444ed9cd213b472b4933926639a2495c92b1cd124964928e688943128472e42938526395a494c9291cd124fe49f8e68914739a44518e5a913f398c44f8e68922b245473446b59cd21ad47304921924239a2275ce691cae13ac72d47979cd21e5c731483f9cd2399c41f8e64913339a473188991cc9214e7348e6110a6399244dce6911363992423ce69108e399a42cce6910b23982465ce5d1cd2232c733458d9cd2163473048499cd2212472e40899cd2022472d4ead9d5a39a225bc4b71cb92fc65f88e5a822b045472846af9cd21abc72b45ef9cce17bc73045fd9cbe17f473348c99cd2232473345ff9cbe17fc72a45f19cc217c472a42319cae08c472a42419caa090472846019caa180473348d19cba234473342439cba090c72848cd9cba233473446ad9cc21ab472b42359cae08d472845ed9cbe17b473046ab9cd21aac730460b82f21fcc30885130c1522ce46f87c108061cec45948af91be1cec20188ae91631cec20187c111610a1e1438e5685130a2472b40f781ee3942078c0f11ca103ce0798e5084f709ec72b427584ea395a145c28b1cad0a361468e568267034c0488251026504ee12880d3027504f60488251027904e6128809101a604e209ac0d30122094409a413781a6024409b4ef981a6024477c4ee581223b92097ce57025e393a095ce5702563942060c0c11c9d03ae0758e50816702cc72740b5816a393a077c0ef1ca112ee25d8e5c8983130472e42138122100c1288212842b056c048840304290846201815b04a208423dfc7f306721f043df440188be100c19c84008a6314c472f45278a4e397a084c1091ca1163e28980d30b1d162e069858a820b041472845878a26161a07cc0f91ca103d607a8e5081ff03fc72840fb81f6)) (q (ReplayFast.packedGroup 6 0x18d463985b318f9398e572811f024601fc3518c7d0d7219b433880cc97e31a345f880711f9e1a8c63e86b90cde19b43388e63066e04ec09e80ef1d013f3e5f880710c7218d46398c7d0b4a16c463a8c7f066e04ec09e80f9017e2fcc12a8b8097e31a347e78c7317e20a3463e85a518ea394e2aa858697e32fc41468c7c97e3394c2f985f51f9e31cc34685a518ea15542c580fb1db603bc07c828103823b3c5c081ed18f2057c1708ed707ce0e641e18bf09ca73f3c639828d1ca631f27e7c0730a4a0a3431c85131f9939a603a863d0aa2185c7344fcd98fe31f42d885b70b5631cc5728c7500e6155463c8fcd1f9e190474d8c8111f63ef47e8c6930b0d3f3e2a886130a4a31ea7e6c7290a9a18846404fcb91321daa7e2c7af0cc93f0e37e838c9f830d340154fbf87c212f27dac147007a014a7d7cc7f18ea398c2ca85a70cde31dc63986870d7218f2734c7291901399e3d1875f11e2320a4a2c9450039399600e8ed91289398e63f8c7519061cfc2674e5f8c66143a72ace551902397c63d8e618c2e31e272fc52d18e6188c63c4e5d84f20a345f980db15c9395672a80571e360144012801f07be072c146828515ca046c0634e5598fa395472ccc7b1caf184c63c44298852117272acc7d0a5a31cc729c61f18f11de63bc870f0b02162463b47798ef231fc37182e5010601c477c477998ba0c4c37182e307e60b940478029004a1ddc3bc8c8518ee1a4c25784a90b1e31a429883990345394607c8bf29c9f0cdc09e4e3b8d721b04343868518ee31ec2ca8c7f1ba3246c4968c850fee32026cfc0570a75360619b813a99e71eb441349538c7a31ca470cc8118f631e4493891b190632143e487f70f5a209c36e8ee891bf14fc2b088979f621422430c3110b163b042ae82e48f830cc4196893e88bf374472f417982f2117c6cf43a39cce0e8c72c44039b02397a1cfce5d073e39620adc4030f82056c679482f9cb2238472a45758aea39623aac8971ca50a5e7338e5d0eaa3962128c8df0806094414b4773905e399a2f5c5eb1c9d0f367328e61079a3952021ce650086394a069c45f1cbe034c430414b9cca052c73146998ee6398a268ce6309a2393a206ce55081a3972308c17902b6184434c44d789ae397237bce4f0dee398a3f9ce5d12a639520f9ce691cca398c0f98e608e771cec71d456d9cd2395c2b68e4e81fb03f472840539caa39440298e4e8f7339943dc8e58855f0abc72747218c22056c39046058c221fcc30247359c9e1cd472f4e9d9d3a394a72dd03f1cb53dfe7338f7f1ca5080672c82011cc93b2672c8ec91ccd3eb67df8e5292b739944ad8e689a3f396c68f8e529f57394c72c8e67204e39727d0ce531cb2399c81b8e5a9f2f3fd47314f959cd2396c7fb8e629c9339647298e5d1c9239927c9ce5f1cce394483d8e5c9c2339447298e4f1c22397a7c5ce6720ee397a050c0a11cc908de3f988df1cca184411b40918c22024439d88df21213e1e048873b0f82237c85c4f859cce41e47314e7591be184473a410d821a3962797c61111be3cba3acc7591cc93e0e72b8e5b1cba393c80b8e529f03399c72e8fad1cb13dee7298e5f20da399a7bcce531cb639a47f98e649eeb396c7328e53201a393a17fce4f05fe398a7b9cfc11cb53dc67338e651cd240f4731422b9cb639947338e53045639a27b7cfcd1cad3d9e7298ffb1cad00be7298611005d082672982091cc93d067a08e629e133c2472940639cc2018c72f4f659caa39847d78e5e9ec7399c72e8f971cad33be7b38e668a27144c3088cee9eb3399472d8f811ca502160428e4e9e9b3dc47274d299ca639646948e669e7b3cf47334f4b9cd2396c7318fcf1cad0b5673382d51c9d3d267338fdd1cbd3c4e7898e689d97394c7658e589e8f395c7ca8e4e9e7f3f2c7274f399cae394c7278fd11ca13cde7b18e4e9e6b39847338f931cbd150e72e8e670a863962766ce5b1c9e3b3472e4d3b9a76396a796cf471cb53cae72e8f831cb53c967328e591ef2394a78bce5d1cc639447a48e589e033e2c72746c18c22094446f86c084f309e472b427384e6395a13ec27d1cad08be72b8e5d045e395211fce551cba08fc728419d833a3952116ce571caa08b472846bd91be094435e46b78c22237c35b46bb91be094430886ba8d7f094430888df0d7d235e46f87f308be235a124c25102f2117c12446b98c22094435c424f82f2117c069824e848f09440bc80d3048d0936128817908be034c12646b39cd21acc72b46b19cc21ac4734491b923639a2488c9111cd1235646f845f0fe6235246ec45f0fe6237246cc8df08be2362469c8df0fe6234a257c4af1cb908e672a82391ca108ee72e823b1ca908f672e823d1ca108a672b82291ca1231e73488c71cb9231673388c51cd102060408e4e8117022c7284087810e39421ffc3ff1cb10ff61fe8e5887df0fbc72d43f59cba0fd472c43fb87f639721fcc3f91cb90fa672e83e91cb50fae72e83eb1cb50fc61f88e5a896b12d472e44ad895a3972080c1011ca103b60768e509043208473345e99cc217a4733481b9036399a409c8131ccd183e28987f302f2183a31ac6351cc118ce3198e608bf739542fd8e5e832f065c72a46098fe618440bc86088c0f05e430885130c0d179e72f85e71cc11836308851302f21fcc30645f99cbe) (ReplayFast.packedGroup 6 0x16642cf8c7318fe1c9c19b8c79132205bc214879d0ebd26460e1815f07ae31923bcc675017e074c107816c8a2b09b40498071026a04ec05f8337170231fc12a859f17e631dc0ec8695048e063a0bfcc81053a09b401385a318f6024c13a81b11d9e2fcc0c08c690a2a15540bf822313223a6c63d853b0ef21c3c25887f7190926462f0858f05520eba3bcc7790a7505fe34d8c810a2a3f34049826d0052009c2d18edb01f605fc4c8853b0dc60b924c8c09301f61a6c7e6833704da00a4393879d1f2d145614e81b10b4631ec049827517e6060463482811702073c3348ecf038219f41368029004e31dc2cc859f18e631fc19b872718f2399c0af86a918ca280c1a48a591322145408a822705460efa28ac57f18ed0aa6329865902b10a7614e8e5918f90a7613680270b4631ec04980710cda0a3435c86870d1220c464281470322073463483df0ffa20aa136c5a318f60a746408e610b4631ec04981170ac20aa463e828d0c7a31cc801826d016a02ec0158e6920023c6c28a8ec518ee1a1c2c7426d83ce02b4136895f149e265a801c2a918fa18f463985a318f6024c0d590011d4239a2800c09318fa0a3403881350276086c05a832917e61a2c12381dd05c139a61a78e5518ed0aa61548c771ff639a27ffc57b00ad3fee2bd8e9a855339a434d809305523fec2818e549ff701c477c8fcc85531554734829d1902168c63d809300e202fc05a80bb170200ac72a85290b1e1a543498bf3190a09543fb81b110560aa402f4e698d360a742d186429cab03d4077802a853b024c14e86731caa31f472c864118e616c463f83370e4a24843d1875e9cb3168c72c4e579d9e057c63c4e55851a18fc3608922853b172414e84289ca31a8c3208c730b62166463f8c77066e39422e4c09300e2045c2b081e5050202fc056813d12be0cdc5278c7f132e09b435185b10c8231ca14ec09300e2172431f864118fa31cc2d88c7f066e0a74140813d017d0a762e4863f18fa190463985b118fe1c9404983370b3231dc1ef85a318f601c45c08e5103623b3c13a8bf3030231a472a8ef9016a02ec01582a9059e0a742874e559db603d407781ed0056116414d8347059e0e3415581b90bc214ea728c07104aa04ec72845c98b4631ec2e48c730c2a31e22e4c5a318f6024c03887291cae154463e85030a023954336828d00561ae436080b50ab21a1c49685770a7a1b8c3b545a3812601c45f88c770b4631f42cc859f18e631fc39386390aa21a8435185031caa0a0463c862119020f7c49084291ba217240154e5d8336182440c4dd1832607240b74429990610a45c045c997e231dc04985a318fa167c63f8071016a3be404985a318fa2fc463b859918e618e42cf8c7f0d4231e43108c81122a3214076877f18b9168e31a866d0d0a1ae4146409395ca024c5f88c770b4216742d18c7d18e631fc31a866d0d0a01d439385510d723cbc2808e5504f23974493892d18f242dc6418c810ab2021c3e48ee90b923f12049cae5012631f42d98c7318f616dc63f87271cae190464085a118ee155474d817f18c6161c2c4879d0d2601fc1958c850fee29fe3b982e482ff15542c38c810aaa31f432486930aee32143af88e71271024e63d8ae50cda024c53f8123023609e46e886870aaa3cbc2bb817f1f6231fc2da8c7300ea140c63c86171cd2320429483df122e248c642876b0eee1cc462e810100563eb40e48e63829e054c3324dd198f62b9463b81110b3a168c6398c7f00ea1c9c19585511caa14f438787a11ba129fe0498c7b15ca29fc63b859d0b4631cc63f80750e4e15446318e550a7a1c3c3cf8dd094ff024c3368c7b15ca1a1c2aa86b9050a0abc0bf8c7f0b6a31cc53f85291cc63fce01e8f369cc72b9433680930d0e05fc63f85b518e601d435c827917e631ec7318611030231a2731c03f0cda024c2aa86870d720a14157858b00a52a063d88fc494ff17642c788e1807e014a0bfc6871cc5024e3368c7b15ca2a0453f863d0c7e31cc63c859d0b6a31dc63f86870aaa238435e8279050a06c47678bf3170205fc0bd818102be31a463280931fe63fde00f8025018d3fce2aa8ff29feb1b947744ff3807e031c287807f0dba163c29d409383da15dc049875f129a116451483e1068e269c19e4fef8466042a7f2cea10a1d3f8e349858a9f9f16ac31e8c7c8b5f31d47e78c7f0b5616bc63e8ae51f5e0a327e7cbf118f63f8c3438fce9fc71c9c5f88c7b1d023f3e72b8c7c885310a46324e8198ea31ec731867118f22e0430b8c8107be24b435f8867051a1bec5728511013a00fa731c6b7125a23825f8c68d17e22b947408e631f9e14947f18c750b5e16b404e856718fe31f45c08fb10ce21adc49387710ab6161a7f1cfcf0a4a3f763468e529fb301d42894fcf9f9e2fc45728e6302363a0463985b30a8216a463e858318ea19b42bb8fd39f62143a7e7ce8117e22b943468fcf18e616cc2da85a918fa31fc63a8f2f125a31e43118c809f9f00ec7408bf115ca1494281851318ea16bc63f4e63807e2fc4572868d1cc631d406585a900fe1574639858f0a49398e7318fcf18e5398e2aa868d17e2398c57285b318fa0a14063858b00fd3f3e2aa8e810d1a2fc473185250b1e01fc06380750a260a147e64e819d0218d463e4e8197e22b942d9863918e5398e5728e630c72))))) (q (q (q (ReplayFast.packedGroup 6 0xcc7a64b81813e149c2928e71105a245448b8d630f222e04761417b813e149c2928ea102f605bc60c8bf317e130660a48e9f1d423dec5468c19105639c437085110aaa19943438d5119da1f3c1ae8d6712423ab43c88d6298332a343f38bf0951b23145464bf38ce619b46b38d510f9e33b20bdcea11d3601d404f85530a4e14a4292802b02f639ea5f8c51117031b847d88e71105a1e4448a89171ac52a363da8e7082f701dc7508f7b15ca192434386950d2629245478a8d0346306c738884b03960124111817b0dc21e9475a88490a2212ec01783e1003a0d1482b894c95cb15742c54a5ba1520d0252bc3e1097529462ae8585010e1992509c55d0d2623145094a498aba20b441587b50d26284e332858b010d276e03f802a813f027c74d483d866e1e8204fc83d0a4e14944ed882d0e521a8429383df10ce1bec37487931ac61e7c50187a10eae134463783371a82027c58a49db8d4220f43d6883b1aca1ca4214483d8a4e149441e882b1ce21ca431d84290f5920f6343883d0dc21eb440589db0c79282610280cc940f22046fb4a0386621e824edcf2f10763a946aa483d8d0e149c2948525105a1ca431d86bf1e5e20f403a83df04f2072443381a30df6264e011851091170cdc195810a907b1ca41ef886700851c5e42582ce8d3b1bd43b445699d823b1a2a9c5690a4a149c2a9869d0d4235643438f2f0d6e193c3378d5f1a9e1c5c4408fb28e2f1eb446c8e708d3b154c2b485250a4e1c5c34e873f8c8220b238bc64110551a763da867d8d2623622b4c5270a4a15a4416882b1aba1eb4465873f0e2e356c349867d1a66244c34e473f921e1a7238bcd5912221a766af87c91a9d15a629285690d26232c48b8919122a35646998d5b0cfb16ac2db8d3f162615542c580fb01f232b42378c188ad3212c41f858d0e52149c2928e711ac21b9c37087b51d6a1edc2a9867d0d0e24c4491892d1a6615a423384730aaa19b46988c1903ba199233ecd611ab21a8c33e869d125e34cc238846708e632b46988c1906561a54084879d0b16155416887708d3b357c7ea84eb06ba221c675876b0d070a641c4467d924a24846998d5b08ce11cc2d58d31183234fc34a81dd0aaa19cc33245699ab6357c37086e70e7e34fa2a9c83d0a4a19f42a989910f261c5c6ad833706621e7c1958b13195a218406c86951831154e292883d132619f429386831406356434f869d0d42232c4248d330aa6162c34a8eeb097615a46ad87910b5616dc69f8b1300e60ca409b8c628ad3232c6b089210656357c3ce88691186296c5298a51111610841688c6c8aa71a844658d610d3a1a7c33e85530aaa34fc2d685ab1626356c0398921066e3be46af879d10d215a446189db14b2295a501c6830d0e162c326855b0aaa1adc69f88cb124624b47388d5f1ab61b8439fc73f0ed1264e4c989ed8d46356434386b90c9a162a41ec5270a5214942c2883d13261a0c35189531ab208fc0d186bf028e212c03a81cc93272644353863d1ab120f6292867d0a5220f24c8c58d119620aa41ec31f1cf620f24a9c07507be072a41ec233021604b438b88cb0ef3212477547178f261e846ad4683905a20ac6ae87ad0d0320ec465467d8e521c9c4158d5b0f26232a33dc4fd0bb2013428e46698e161544293463f839217441ef83d70f5a183637d87ec8bc71cc446c45c990ea234a2e2c6530c1905c611f81c502e205b407e45af949a282436d45a3901a1ba228ac6fb0a1110a61ef8866819b033401080d0879708b40d1434f8bee190a136ca130db5089e8548c9c82ff01342914093879631cc0498c75085231dc2d78fcf18fe18f463e85ad15ca01d40bf8ef9066e1c9c1a7417f879631cc2148c77012616bc63c826d1d9e31d431e8c7d0b5a2b941408b8102be31947e78c7f066e09d4393817f1db6089c2b386931d363ec43d08587121e156c3b843cb84da024c63a85a50b520f2a214c26d012631d42c98597079731f41468ae484db024c63a83cb18fa3ebc13686490d0e31dc2c8859718e62b9403a863d0e4e0cdc71d855102763e2a1e5c09318ea16b42d585a515ca31fc6398071066e1c9c09e834f81261e74268426d812631d47d7826d18e616a45728071066e04f414ec03f0a1509b60498faf04da18f43938e8084db024c63a8bf118ee164c2ca85910b2e31f463f8c7315ca18d43428075051a0cdc35c813d027619c401f807f019d05fe0498c750cf605fc63d8bf118ee164c2ca85970d0631f463f8ae5190a18d448d86bf051905fe33d809318ea19f4340867f18fa2fcc64282791f5e246c35f879f11be254a049c5a318f609b4049818f07961a045f94093812609b40bf8c7d051a1de45c0829d18f218f4639863f190219b42d18c7b00e22644800816f069e31942148c770f9a1a1c2aa8fad0d7a22321e5c5a318f60a740bf8c7d18f2171431f8c810c7a31cc38b8093051a19b4136819118d20f2c3fd882b0bc61a244f686bd14b2292441e417f853a09b42d18c7b012619f40bf85c90c822e046398e510b62166413a81b11d9e395c63f8c7717e6060463283370aaa31a41a482a90a2a162c113cbf3039e19a476d80fb03da089a28ac7250f422452113cc5d17e632142428227097a264c21e89cd1906281c47186a882ff09b4049807102fe14543bc8b8104aa2fcc07c818f18ee) (q (ReplayFast.packedGroup 6 0x68a0fdc00102cd05ee04f85290a4a05ec7d081fb072a051c0d181a51d4200ac34a80ff03b6092a251c6950aba2fc20fdc17b0a4e14940fd8e71105a1a4c465872909463a844d783df10ce010c7ba873f808602842aa86730aee229a251c5250a4e1cfc0fdc5250a4e27bc0bd86e10f5a1edc251880b03f63a6a255ca17149e277a0fdc8cb0f261a4c41d86a109561adc71f872714061e843cf832b19ba21840fd44ab8d4220ec75085111cea19cc2b888811c8907ee2c18a511f5a07ea251c5251056128c32041fb9f2619941f481fb03c5128e292882b0a4e128c0bd80890a4a20ac4258a49159228cc39484ab15c92e96039813695cb1b9c18a831b05ce0bd42a382ce959305ec50d4a5d8d0e1ae2524c17b020302240804a3387ce12e250dc08914350406080855d0b161a5450dc3e70975040607f81011dd527be3da88cf1ce126be1c1837910cd230e45387ee82f71494293817b1d6a39c4349852917e51aee01e8e1115ca3b2a0bdc17b1d3510a673582e485a71b9c5d282e882f71494293817b0af2027c1698395085220ac41687a50f5a1b9c3708e770cff220c328c83b116a1a843c9890314be298c5268a41144228cc79e87d4885305ec293852509461ca4419817b0a4e15e429f88b510161a8421486450bcb1e3c44285e51205191637a8ec28bcb299451489e30b72135e2b08042899720ac251c3df05a90b4e0bd809f0a4e14a42928147034606940d481ab0d2a1a9426682d305aa12bc25186bf1aea0cec67f817302ea2edc0f58f3685ab20ac738872910ce1eb2169c4cd0d4a1a541f184f505a61afc45d8d751b4221dc20042d38d4a19440ee86bb1ae905ee04f852502f62644150c395035505ee29285270aa62a3404f817b05aa20cc394884b05420e544658e710dce1b843db82d2880b03940748117023e046c03b8f4103fe031a1cec2f7059d0dbe37086e706220b443b5878d0f090b4e0a2835d0f520a5429385290af214fc03a81cb10920b4c1f08343134626ac52789c7144627cc51c86310fb21f5c34d86c30d8a1bb443e8fd50f1a1e643c28311055a3bac167869504660be443042d386ba1ea42bc84bb0972086434a826f04663b74188804905a605bc0ba8389053200ac03b855d01d219944b68a4114661f643eb86ed10fa15c43b842d3880a33f2150c2d510961ca40bd85250a4e154c1ae809f0a52051c0d18075034a2924465823f1ce21b9c37082a107c20e741b7831506360b3c020829f05a600aa1b7c4b91f52137c08c813316010a8611f8219034a01d40a3884b06ba14a450d836f09560e7415084cb19f90e760b9817507123cdc15e81eb023204cc56442a18a4a328c68a84d7054219fc1ce89af139a27bc52e85e50c8a230a50dc35d143635cc67c817307120a645d6841f18e129262928529028e06940d182d502f6149c54683e303c213146b98a1b92621a8c6be42d582f614942938a8d013e14a441588cb072a0f8c0a381a3034a13140f086a31afa247c6b941e183ba10020bdc5250a4e027c29485470a8a05ec16a882b11960e540f042d58c9a194432485531d420d743d4883303c20e544658e710dc20b5475285610ae21bb444382ed0faa28d4509ca291436420a0f0c147034619343248ea117e200aa0bdc5531d423dec5468a4903c239c44658a1302f507864258ea11ef61b844058ea50aaa31b401581e103461a540ed866483c30e54639866503b607840e58c75909212ea639c6950396212425d82d91dd531b67d681470d2a0e546368c6f83962122636c4bb1dd60b4418d8315059e05bc14f4a4990562924465817b80560e540a3409f8a4e149404f817b0aa5306673d802a97e73a7c750802b174b15742c58e7a9517327c1a045538f5a20fc416417b9d3605ec2a986130c363554545809f0a4a149c5d2817b0aa6184c30d8bf3183131ae1af8c9d006631964d48c2182ce307e500897c983339c437386e10f4a3ad41af8143193a26a44d58a01138e25f451c81671d5e1f6401986ed0ae6305e7358770974b2a2c32686510c9205ec34d809f0aa6149c2928c171d9e080c3098c19105639c439486e11d42144416a8ba50ce615c46ab888709d63f543ce873b066e31ac04d8b109833154c0bd8525013e2a2c60b8ecf0c36184c6aa809f0aa6184c2938bf3901624545f94c178ca2192435189910b1a06ac10e882b182e092460f87c91842243c7ef889e982f087460b824d0492074407c8ba504ba2c42545c553013e05ec60c86e10f4a3ad4632869b0a4a149c2948e9b0a8a184c351861b034a3a843db8eb50f4a1b845468a8b0a2235542aa802f101631b4674835d1da205dc63780290f2215dc6a98f470f3931be2758f4b1d5a1d8c22e4c6d828a0a541ac816f068200ac4d3807714a228a40248c69929a0072632c35f0286327474d89a91356184c30d8a01138e3554674897d1472212c1c681670fb20a6c0198c5d8dda306e6318510983305ec04f85530a4e1494738882d122a19043098bf39aa61e445c0cfb11d8505ee04f85270a4a05ec5c08e71105a190448b85d11aa12fc62c580fe97032e040bd80750a52149475a835f0286327474d89a90ba228046a88ce912fa1a1c35c828d04f20f5c1c68167050a072414c8033055e068a5c0c17b17021b8475a835f0286327474d89a90ba228044be8167005a) (ReplayFast.packedGroup 6 0x6542a38e9b18ee027a63cc5671f6131de1e881ca80c3012403c8061089131d67cf80e498e70ca409d4c718af21e442dc4c6d80fe032a62ec0cf018e158408b85ba98430c041674c0f9f62306a184c30306120b3a5f9c03f1e6d2fc608d80e096031bb43d4829507c6221c64f833e87533b4410280331a35065604f83b50776151c74d83930a5206440ca83a916023a840d28c19043e3cdc08f86a30ace04d456f8adb0d0e2ede33686b88753027c0c883b51d360e4c29483a9034a2c062e88143193a0d7c4d48a0112fa059c01680331e6d0ea604f819503220eec1d485471d3614a40e686a31d422c0463185710246306410f813514ba2b7a580ce9b013e0ea42a381cd1d423f9a572c6931d9221d446c481d807a20724e6cec11cd639fa4e5cec11cfd26be440894a8f130c4c3c988bb0f0f1e1c3668788928700f476548a181fe00aa422c3d1077d0e7679189a2860f0dfc183829e8617020c17282f107390c16182830b059d207677d830d019d202e3c986a70b811f9e03c88a08a0b05140d543d99d822fca1b7c21d1d9d063e2628ece82f73b5c1aa409f9d3605ec293852506de20b475a8143031e008c3d687e70f4a20ac016809f0a5215e42e883d908c20e54572816688c30b0c03781af07ae00fc091813d16010f662e880230fce20ac03783d91076232c1ca81a3039a09d4116803f008a202a1ecc045071a34621b7c18f00de008c0bd85270a5214941b787ad0aa621140dc8e710d261414374855b10ea162c46c81c9047e068a1b7c46106de063c011835702f60d4c14d83d907223b5a230c5250a4e0dbc738869302f6063c01187e70e5220cc016809f0a5214fc0a18e9b0a0a174460586e908c2156c465858b072a0f2a1b7c17b031e008c3f38833005a14a4292853f1d6a050c74d803f008a1744605836f034608b41ef82751017046c1c68b0086df05ec0c78e9b101601bc1b747e786be3ad464d44cb8f520d7c3ec42d58b1a2644265882c831f063c0bd85270a4a3a6c2a382d50f5a20b442281c885ab3a6c0c7809f0a4e149416a8833107620b441588cb09970e5475a42d582f60b541ac835f06ca3ad476b835085ab151474d817b0a4e149416a87a5105a132c230884a8997151c74d818f039205ea16ace9b02f6151c0c7809f0a4e149416a84cb072a207475a882d0ca30f640e444cb9d3605ec0c785450a8e050429285790ca220ac1b7c4cb06dd1ede4e689ca8997149429384ca8ca31744465865115ca220c43e888102ce059401981e518c60c34068883d099d0b5674d817b031e027c29385250af20b542928527105a05ec0c78e9b0a8a151c230836f9096072216ac5d1028214fc3708eb50f6e0e540ac81d903be14442b0836f18c600cc605816715ca20ac25d83dd05aa21221b7c6ed0fb228c452789df13e6016c31888cb0d4631d20c7c17b013e149c2928579135e04fc0a8818f105639c437087a50f6a1eb474d87e70002000c0198943140639c43d685d106be1e944158833052a08bc1ef82d5109212ec77583e10686268c4d58a4f138e288c51c87d91d5e1b0c36286ed06dd250e419815106be3a6c2e8814f02a600a409f85791406250c2c1858517e229243324943852a31745db87d908ee250a5f8c5830b0a3b6c5f88664976f0a5462e87d9145e29344d08969068611d407447e78a4a149c0c78e710f5a05ec29f882b10661e944d7815106be3a6c2e886e7052a00a409f85790fce1f643eb86c30d8a1bb443e8c0b181e2fcc5db4c0f9ce21eb42e8882b045e0f7c0b382d512ea212452684bb1dd628841b74c0b8d46059c31882fb85f625da5f9c3e107c628ce17e82e68fcf308451b467f8ae21442230c86705860f642e887930f42345a0c7c9af029e054c0a88029027e05ec04f85270a4a01d40c78a33036206bc33f882d0e52118441f86930a4e14a437d87930d421ba42ad88750cca162c46c85111cea15c4339879b0fde390418f888502160ab41c0812d059d11864168833052a1ea41af85d110ce2a344658919122a243423081e502d625d44bf8a4d138e268451c83430fb238bc37586ed1f2911862e8835f0f520a543f38461068626a44d58a01138e25f451c81670fb200cc3768ac88fcf17441af87a9052a0e2c1c686fd05321f9c4a3845900660f845dbc167186e0d0a33fca33035e06c44d7818f02a20a540a78153005204fc0bd809f0dce1b843d287b50f5a0d7c2e887e7149219fc1c68299128e00cc0b38975149a268425f8342928f15cc067467f8ba20d7c14a8579128e0a3c145867f176e0d0c4d48a0112fa059c0198bf18ae6032233fc8cb0cfe13525dbc47707c6303c5d6c6a109d52b964bf89c7147225d45268a2115c9251e2e8835f052a15e44a3816712ea25fc52689c71442268451c834308c22b964658f3d10761f62524c6750a211f9e3f38510928f00cc2e8835f0af229245648887128e0f8c32888ca9593318c73580ce928f1bb44a34a33935e063c03a8151052a053c0a98029027e05ec04f85270a4a280c41687a50f6a1eb41af8a331d3607342e883db07ae11841a189a9140225f40b3816b006607940f48a499cde033c22e86730fcd118623b8461181528ce3d6835f0d26232c3538e9b140601d40e686bf10760f5c69149af8a5226bc0154a0380ea19044f7c3df039926be29485250946))) (q (q (ReplayFast.packedGroup 6 0xacc08d80a30f5a149c29285790a7e0c4c2b485670f2216f44ee8a4d14421e243c3883f116a209a254ca4d14410ace05187ad013e149c29485250952160c2c2807f18d61e4415983bb074e31ec3cf8e9b0a8e1bec01f86a103c21ba401581c900863d347ba8fad110a21bc72042b3895216142c180a30f5a027c29385290a4a328c41f8827118a1bec59c85730fda3ba444e8bf3079e3eb41c382b3077e398a651ce9b095231ac3c8858501461eb429388bb0f3e1a8437d803f03c2390c7ed88d883c33cbc28841df9bf23cbc72140b980fe0c441728fa900fe39bc0f084010216077c05c8e54993f39bc1734c9b9c4e268a641c78717e216e2640c8991dd11cd619587a08953028c3d6809f0a4e14a4292873507760e9c63d8c6b0952151c37d84b10c92195c0e58bf3039205bc0b680a1115e39bc26a83e708a512c601f858b0aaa1442254c5250a4e028c3d6809f0372209c34984b10952162c2ad8fa898f71eb441f88cb104d31ae29380a30ad1319e37d85108e6b028c3d685270a4a3a6c2b487910df600fc39a8827107e1a8445d879f1c861444610c6871e5d1cd6349858b0ab61cd25f8ca2b175b28044f24b398df62bf601f851095d320fc4134a93864a0c8a537c7a9052a0d747994203843e0464072419581060322051ce9b013e149c2a3819518f6028c1d7820314ce29bc308852912e529be0f285790092088c03c811b01c225a4526895d14b6159c7b380330151299e30881fe8fcf012480a4203813e028c1d781950a8e3a6c29385290a7e080c3f3861112e73a8474f8c188fcf15e4024822300f2046c0708973138e279c52d85670fcd296e7d88ec11d91080e0518c7b032a151c74d809f0a5215e429f803f040618447084203875e0e4c0248223040617440a08183130e26045148a4d13c625bc4ba808300560d241a68bad204239e40b342039d3e3cda051cc7b032a15142a38e9b013e0e4c2938529052a1ea40a2820307720e9c05185830b0a08cc52d8a6707520d741a089a71452258c18f8e7b0216045c09682cf1f2201145248c1903a6085463e85671ecd0ea60f28ed10ba20ea2533c09f18f6080c0518a5b046606540a287a9052a0e4c2bc853f14ce1bb439787910ace29bc1ae888705da0d0483a874c94df135453785bd0b72045c34d829294df0a544ee89df149a293c4d08a1706820d6469d4a67813e31ec10183b9074e028c52d8195028a15142a38e9b072629bc4d48a0112fa299c2e8835f0066059a533c5850b06149c2948ea118fa306252dc2330a5201fc76d80d1863e042a051c195028a1ea414a8c7b0a8e3a6c04f839314ce1844068811b0ace028c7688f6706ba296c4b040a394ce027c74d8547032a184406880a314d315542bb894d8c92162a183c7a9052a0d041a2835906ba0f8426a84568147299c29f8579013e3a6c2a381950c22034408d85451d42051429280a31df2159c3d4829507260c1c1ac83411346293c4ef87e78f2216f2183c1770f22320a051ca67013e3a6c2a3819504061844068856702360e9c3d48393060e0d7417680a30d062ba2183c53f0af2027c74d8547032a31ec1018a670c22034408d856714d2149463383a7028a1ea414a854507261354183834507c20d0459c83590f9a184c22b8b4119022cf2183c11b028a0a544d189a7149e28a44c189df129a16ec3f3869b1edd034601f8a67013e080c1d383b9032a051463d85450a8e3a6c1c985290a7e03442b085550a020c1c05a813101820b3c14f816f00550c1e0ff803f009205143d482950af20c1c1a089a3149e260c4ef818300b60864424829315171a1c2c5430786b20d740bb8a93055d03460ff803f0dda1ea414a80d102623e441678ea5060e0d744438a8a95270c1c61040d1807e032401480d10a2205dc7c886830601299e0ca81451d36027c1c98c8514ce17446354a67990a046c03c8fb1032a05143d4829518f63a6c04f83931d42299c0f28ed106ba0d044d38a2912c62fc42884a679d3615147508c85023601e40ca8049013e080c1d383b9028a1ea414a8c7b0a8e0e4c2bc853f1fce15840178a6f1346269c4d58a67149e28a44e38ef9051a0a2c4c189df129a258c51c81890b76007405486a10c26186c3648a9311963d2c21187d294df1ea414a8341068a0d641ae83e109aa0c242294a679346269c5278a291306277c4a681890b7600743098a6e8147051414a8341157e2bf453389a7014628a44a687e6990b318c2684c678ace046c59d8ef90f2237aa62ecfb901c12fc62b0802f0151080e0ca85471d36027c3088579013e0e4c74d8545032a31ec5f885850b0631fc0a285270a52149429f8ea118ba30640148c7d0ace1cbc3c8879d190615dc101867307a205bc1df82b305463214085827719360d74176830f18cd326e3d482951e5a115c50a83e1149a26841a24c858f520a5408b828b0b7a27744ef8a4d149e268450b834106ba3cb2641cdeb07a205bc6f28d090f9a1f3c3098df51bee37c4640c867124531763d4829503fe01fc76d8f39018e158463182eb0dda1cbc3c8874f142a29344d0834106ba39ba5f8c1450f520a5429f80490446060c4c389831452293c4f1896f134632741a083451d420d641ae83e11da22eb403c8bf0975b020c7378c5d175a114a63fc2b505860efa63ecfb10cfe3eb43da8fec98f7) (ReplayFast.packedGroup 6 0xa545f98ecd027e051c1ad81e904220d043fe8bde907b027c2a284b10d0e047c349883d1d361a8c32c864902ca22645f281391fce077c7508f23042605cc17e808907ce11525f2c09f0a8a12c4343811f0d2620f40b288991d361a8c2a3852518c6010c73584cf0f3204ec5ac8b690fee3d9a258c1650df63a6c04f87030af214fc2c5855500863f6c7f6822f17ca1cbc3c884b10236159c2de89dd13be29345278a2112be3fe43c280b1116a0c4426a83e7097912c60b286fb09613f363f981a297cb14fc04f8e9b0a8e059437d858b0aaa010c7f68fdb0ab6193433085450af23f34019811b00f22f9434d86b711321a743b8878d05d617044ef8a4f12be400605381ed05f92f9608d8043045e1bec0d78be50d3a1dc477c83310f422124149821505f93f367e6858a9fdb162c2aa864d0cc21a8c35c8afd1fcf047c0f38139041e2b327edc1650b161554021855b0cbe3a6c04f87ab0e0615e429f88bf072e23747ed8af7144a28ac5208a01147e26944f288011012399c30d811b0ace16ea7edc5550ab6059437d8547013e3f3408d81df1df23b7c3b641df86260e5c45f8b1b03be2be27e6c55509a13f0e3c988390d4238fa7c6c7310cc938ce1f384589aab21247de4d2d8f261a846964d198fe20d640b04c0f8d4e22dc7238e330ff635a241ec7930d4e22dc721883d16d128365208a0c981742a44df41df8546077c191497f8cde3ba24b4c8990d39118634a858b0cc2092a0b2c09f0f561c0c29f8e9b106e3f6c2e8835f1fbe05941c98ceb193a268c4d58a4f138e28f44f98a3910023e343eb88b5116e21f442489390d3618c20b2c09f1d3620dc7ed8fdf06be17440a185450a8e1eac38185290a4a15e429f8165047e068c011802908c206bc43189690066059c4ba897712fe293452789c7144226844f98a39193a18c431684cb0fae1a6c35087fd0d8a21f442487810f1a24fa4b4c5d11db6303c085872f0f221bb4188878509961f7c51244618ba2280c0e683d71a31059604f8e9b106e3f6c7ef835f0ba215142a387ab0a4e14942bc853f08c200a40a98165035e218c4b4858b0d2638ac6aa87fd1c3d25a61af85d1106e197c2ad87bf0dd23f0c68c416586be17440a182950d463e3408f8c0b13e227dc4f98001000600cc5268a29149e26844b489e312ee28c41a180e30b8205943eb83e1082e0c443c8830d05c111862e885290a4a068c34a822f039a11847e64fdf8f561c0c45f8397100241ac64e4fdb813e3a6c41b85290a4a051c7508fb919d606947e78c1898f3048c3518ea116ca1ae43368b4118f214427e7c6a3023e3f343438bf302722d927e6c58b0aba00aa7dccea1028e3ee40d14fc585fa0b927dcc4a300553ebe1d281cc9f2701e40544f7f806602ac05882eb07ce135422c4f7593be3dbe527895e9ecf047c35181cd14060b0c09d8b649e9b00fc37d8f4c9eb30c9c7de4f338cea15da01ac145052a00d40bb4f238236051c0bb81a507061a8c09c81eb159931c63518c709d8719d43368acd02ee3a060f583829ab31a8c35c8d589a9f0e642ed88371a9d39de33786b69cd3093c0aa81dd06ad399e0418143052a0d041a2835b07c2327a731c1e904c539861c1889d1ef2396637087f09caf1ecc74a41f983fe07e41234e51828a0a540bb8359208a060a722ced705cd38ee0d880e7823e039a62ecc5d0b79389e08f8d7d843603825f2c899114e20e435086b710ca35f40f6828117c935f641c86a10d6e35ce4328b648cff1bd433f43c9948225e40b043c387860adc1e44d67829e054c7e286e89abf229c3f44d5d95021ba26a8c35908a5082e0fc820b0cc904d601980790236174441b853f026a01240a085db0c5a27c44f98a4d149e26044b48977174e0614071816704320c441b283e509aa12da09ac11b1d1605441178d09026a073450183d71611353e6ae8d4187be218a699c56103ca02a268dc397028a012411185db01c234567cf818c9a130d641b283e51de933fe1b9829e99fb1ef42e64cf987ee1eec1ab4ceb8e520f4c4314ce98622020c1724c6b86220c2a572c1e701510ace18882eb05c5077e16183c083af2274275893e8147075c200409f81461eb404f85270a52149415983b51d36151c37d8ec90ab6077c41f88270d26162c5728c190c223a82572c6fb06921fb20efcc6b0f22149429380a3013e0acc1d78ae90df63a6c3d6879f0d422b94721868703c2077c656c567007d320e528802a96733b5c17042b38146027c29385250af214fc1598b390b06320c1dd83a718f61e4c74d854718d6159c397879f00b6277c5278a17195a02446f2863f008532b62b386a10df61eb40e48df10dd23dfc2bb82ed0ce63d62445c88b0f41328e1ac87ee99072ce42c285830566028c3d6809f0726149c29285790a7e2ba474d86fb0ad2159c3c881df107e39ec3748c83194632b466ec7590aed32b66f5861b1be9328e59c82b30a4a149c0518ae90f5a15a42c28e9b0df6159c0ef883f104e243c7744c838f221cbc2b382950b72320c4ee89df062229345278a211342285c7fc86c30d9e1d3c3a582eb05da21f41708f5907c2328a0efc7910d421e7c374873711b2077a651c14306892ba63d688b511762ba259cc2b301461eb42938525167231ec3c98e9b0df61a8432286e90ace1e7c2ad858b0c921a1c2bb8df09673)) (q (ReplayFast.packedGroup 6 0xa5438185290a4a15e43f0856713260c7c1838f21148628f45148a4f144e278c4d18ff909ba31c41a288b5109208cc7df43078af21c0c3c8856713260c7c2c285830bb605141cc87ab060e08cc1b384d5159615dc33a866d0526045c09685bd0f3a277470e8e2d149a188451d88049597010c3088d3e86cf159c3c882951cf6042c08b812d0b7a1e744ee8deb149a15dc33989a106ce38da183c14507321bec2ed872f0f560a543818579060e31c44ee8a4d144228ec4d084dd100a0d0444d883306b21fc23f0c09f02ca14fc1cc81f71d36176c3c8872f0e0614a42bc807f0fc220dc7908a43148a28a45008a2713f23fe43c28679117e0c4476d8fee8fc3027c0b28399007e01fc2c28e9b0bb6151c29485251e9a0c1c76d87e1040a25f673780c68fc30e6406888bf07860f8c6b081df1a610c1e63b8d5883ef027c0b28399028a1eac14a87030a4e14942bc8c8503ee012408d80791d36151c2a285db060e3c845218a3d1452293c4b789a301c60d041a2831106ba0f8439fcec1093b0bf417143078af205141cc811b00c201e468d85db060e229c26a849d0b161a1c34a869317ca3be458982930c223b4224ec6f50236156c2aa80430ee23b7c3088b12860f046c32283070d0e1a4c5f28ef916b21a8444c884912722d7c59187e1083a2c0a183c11b0b1619843268555008612740f682151dbe2b2a030c21b00c107de04f8165073205143d582950e063a6c2ed81f71e4228f452789a3068a0c1c1d4ce7b07b10c1e04f8165073207dc74d87ab028a0a542ed87031e4228f452789a306820d7429f8837148a28044fc867907520d141f08359193a3a847d8858509aa0c1c2298ead0ec221740f08fc28cf31a8c31741f7813e059474d85db0b0a0e64293852503ee22fc1e18d610c8a1ebc46e41f78a4a149c5288165013e0e642c28e9b0a8e176c4d28fb10a8a160c64281450f561c0c294823312fa229c0fb8571040e35cc33c86e70d66222c34e41f782ca3a6c64285830b0a149404f83990a8e176c4d285270f5625f439f870303ed29467d885850b0600a401080870cfe29421bdc29518ca0d020fbc4d5114e176c7d88399028a35cc54081f707d2115c1bd81c89ae71eac14a8ee90fde20cc1ac880520d60d0239fc4d5114e3a841c18ed10cfe1cfc22b83e9150125f60a282951d82191473d831f05d20f841fc8345150226a433f8a01005a3a844be835b03da05824d2cc771349359e4298ee8994f0c7c7608e7c937729344dd4c1b945225bc07149a58dea254c6ac88a500ea072c1eb87f092bf3b6c068c23301a121861f481e2907b0a541ad81e906821f8e61b816089bb1c0c3c984b1916e1e0224ec6f50b16218432f855b0aaa1db43b886e91132229c3f188b70f42234c1ad832b194d077e43b88dc82cb027c38185290a4a15e429f81651d36151c2a286fb03be160c41e8791134a159c258822d1326069418f87f318ce15dc3398a490cda1274014810b022e04b42de879d13ba277c5268a4f1442257c7fc80b1116a22dc26a8fd4893b08b40d18e5505261374424849d18351fce11680230fe6068a659c4d509793186014810a98371e7469649938f221eac38188bf072e2bdc5128a2b1482280451f89e51012200430d85b8896320f44d285670f22077c2c181650df6151c74d809f0e0614a429285790a7e1a8c0918c7113ba29345108ff9117e08fc25885770a062924336899303ce2b347278be29327051c60c44b18df6010c4c984b0934b20f43c8872f03be3a6c0b2809f0e0614a42bc853f00fe306c1168edb02160c443c28a25145629045008a3f134a279418f803f0f560a5438188bf072e2024400861b0b72158402180c902863ae41024c1b82ca3d3401f81df0b0a160c37d85270a52276c0a7814702a6359c540866510de280c774483d83be16142c181650df615142a38e9b013e149c2948525183620f4630822d034606940d78cb30fe619fc015808714a32a042e686e90e6229423f9c22d004201143f98319825a0c640854cb387820c7473d86451d82042c17287af05160a0417e88dd03da1d72630cc61047e12c4659483d8df6008c0a9867f10793186630814719673a8460c4c61872e22fc3d582950e06050c01981e71cf60f641a289a31352293c5008a3d12fa2024400861702c5306e37d803f183520f60a78f8d1acd12c67d781a283bf059404f87030a5214942bc853f0962192432a86870d2a1a4c41e81df0f22318408d80790ace15dc2de804313ba277c0198a4d149e28844af8ff9015202c445b88bf03ca22747bf4c618af21494294809f02ca12c434386950d2620f40ef87910a8a3a6c01f8c61034a32cc69688491faa3ef444e87e506b6345c69086131a3932ce3cd879d10920cac77581911e6d31863c888bf072e0c4c5f981911ada32cc195879c83bf15142a38e9b0a7e321408d807903be06940198be50f1a3be463085610b7a277c527895f015207940f684d505252f966968be498c3077c08d86fb0a22008c02281a30fe606bc3cc88390d4235ca0efc11b117e0c4c0ef828b05023be476f8137065232f43ae8d2d1e96107c6304be5913221247ea483d89621a1c32c86550c923a6c04f87030a5214942bc853f0d46047c41e872f0f2217044ee8a4d144226847fc8785117e0c445f281390ace15dc59e4be58f56) (ReplayFast.packedGroup 6 0x1d8c2c38ca705ce19643498401087224e2268cec10a221dc4022838705f907ce31e86f5013e1c1427e85790a7e3b0429285d50d1a18dc28d8587139e197c2aa8a4d008613440f9869d0eda26c43c988d310fa229c17584e906b607b421b4525934a3b042a7854d07ee027c35d86f50086134428881f30d3a00cc01180450f2622dc44988a70a4a0d6c4c088d51c961f9469549819e1a08fc7e646bb8aaa161c34986bb12df226442989348d771e4c2f2c8b71c8614a635381b08a4f226449a45259066050c37a87ab03e6052c3c981b1114e20f435387fb1c590fde37a87ab052a027c38284fd0af217840a2839902fe27444ea8a4f1452268c5218341100a20241ac8833116e22643f8430787be07220b2c151075a04d61f98356813f027c29485790a7e0594183879107ee05442f28135117e2bdc5f98a2b0ace046c50089e50b7904d64b7852702ca1494294809f060e0fdc2f286bb0402151c74d81510af20eb47458135094625ce01f802a92df027c74d852702ca1494294830707ee179435d8201106e05444c442018df6080235dc1510f22156c2c586490d2a1a4c74581a317e622fc18983b10ace15dc6648323065637e22f2ce9b02ca0fdc0a88307013e1c0c29385290a4a15e42c28651117e2bdc5128a41147e17943d3883713b6306440085d1007e0e4c4fc45e5917e2bdc5158a0113ca1e4429f86fb040230645f987370a06159c46e8de91bde184c2dc43f7860e1cbc0b2809f0e06149c29485250af214fc1fb80491d36176c2a385450bca20dc35d814107ea27c45268a2113023fe426e8ba70312061445a88bf07e6212443ac393043212ea35dc5db0f223a8474f8ecb0aba162c3248f370ace046c2bb8b3b1df237aa2f2c5db0f661bec100855b0b161a5434989e31c920fcc0e286bb116e25ba1fbc3070f221cbc0b2809f0e0614a42bc853f1d36176c1fb87a70dda20dc4b985d107ea27c44f98a4d149e288451d8a311ff213743c28f210fa622d445f83110726221c1f2808909710fde2c185851d36027c2ed85450a8e0c1c0b285270a52149437d82010bca0fdc45f86bb10ea23721fbce9b0a52059418385830b0a027c2ed85e50a4e1bec10087b30a8a151c3c8852507ee39ec1f9831f13420b842b3873b1bd615dc33981c906da1fba1fbc5db07ee21d435d88b7038a08cc4b7c8490c2212ea35dc7911c721e7416181c88bcb1ecc02183770d7615dc33980a086330fcc170430782ca027c29385290a4a0c642f281511d360c1c41b896f117e151c7d88a510ba23b045f986e90f762b2c34a8693034633ac7154acb8236174418988bf11ba33545ab8aad865204da528c529013e059418c85e502a23a6c2928527060e20dc4c4cea11f7233ac7e781a492df027c74d85250a52149c0b283190bca0c1c41b81511d161a54251822f00ea162c015864d1d421ae47b345e58632027c381857900923a6c2ed85e50f4e20dc52888bf0736088c1898801148629145148a0112de262475f80e894a30c6474d809f0bb617942a388370092059429485250af214fc528814107ea27c4526898103120e4c09a8c8494a30c6474d809f0bb617942a28547106e059429485251d423a7c015855d0946162c34983f31d822fcc08d8a51062a04dc5ae886319d60f7425d4a51823620dc17184c11dbe33ac5ae431982ca027c29385290a4a161418c81510ca222fc74d8fb1060e20dc4ed85d1183200fc4fc8ceb1c56237443a87bb0dd127e60b281510a5214940d180f9045a280c0918b5493db290451f880093b7027c74d883702ca05442c285290a4a3a8435d8fb91caa33ac63c81a4934b39ec760831705e60b92328c23f1d150c660b2809f0e0614a4292853f1d363ec42ed8319106e27b48028f21116e22fc1c989a50ca215c47528ea302820fd44f98a4f12ee144401680231a12059a328c5850b06043432881410ba20fd468489f3149e25dc0b3802d0066276a328c5850b0604347508651190527b641b85db148a28044fc83f512e5269639887bb07ee223c3dec8c710f519463de8f0887eb17443164319813e3a6c7d885450a8e16142c181650a4e14a429287b314a20804398831907260e6c19c83f5114a3ba432887ee87eb1ecc08685cd06ae0fd433243198e621ecc2ed8fb1134a0c64452867f1dd21fbc3288ea086331ecc2ed810d0b9a00ac3328ea1008a0c6445f88dd0c22358218cc22907ea0d5c18c839e934300fc7a6810d0055264e1ac87b88fc3293451d45e582ca149c183436785960722183c7b30c8907de45287ee82cb027c38185790a7e0a543d58165028a0e640fb872f0f223a6c183804906ce159c08d8079132601842de8c5d13ba08645268a2113423fe426e8785068a22d442483111f7d0d9e04f8165073207dc74d85db0a8a1cbc381852506ce20dc7908a431452283c7be8d4f19d62ab21b3c307013e059429f839903ee3a6c2ed85450a8e14a4292857906ce1f842c586870d2a1a4c2f289e3917e088c62745e58bca081426a829302621e74696889d1fa9179632c86570ca6176c5f982a901063d343c8804303fe3fcc2f288490ada04c4060879d02de2f8464c84251a39179641c86a1116e17923f0c165007e14a4330865b0aaa1574021815900550d9e63b89ec860f027c0b2853f028a0e640fb8e9b0bb615142a3872f0f56)))) (q (q (ReplayFast.packedGroup 6 0x274c28f804d02a205ea3abc6f5118518ce05c87b3013e15342a786fb0c6615542c386490cae1a1c34686930eae06e477487ed105622bc1ba89a507451d5e528879b0f421d5c15a8715040118ce2a6863312ab1e6c4d287a09117255400e463381721ecc37d888b03723ba45058511007e07b43c986330ace2f2c33b82150cc622ba319c6fb01721ecc44581b90fda0d64774887d1416144401f81ed008a1e4c2a7854d013e1c1427e85790a7e229457e85d50d1a18cc28d8587139e19842ad8a4d042a1db44d88be917c60bac47f843695fb1bec3d981b90fda0db42ef82010e222694167488b8df6144401f8021003e153405c809f0af22c8c57e87a111160ad434a87150b0e156c1004b23916e1e4c397888515ee159c1768a230ea2285e5278a1695fb1bec05c8641116e1e4c3d98ee90fda224c1b68f17134a131c46a8acb89e6369a528c793116e390c71c86a7147717840d84a21875e20aa506ca0d0db5282e05c89f98f660ddc37d89f8940b00f40bb49f98c821fb24d1ced9134527ae18e82ce93cb00f479c49e39cd6329a4edc4fd009a399433d49ab85320e1a41ecec11cf60c7c787473b852a0f8c1ca833c8a4f07a475d44fb877620aa268c9ab18aa147a24dce431c9623c472641f3828620f205cc1f30f5a134405c87270f361e7439d883f057a0b0c19b86fb0fda3ba444d889d070e3a8402185550aee01fc0b980c6817307cc3d6809f09f61bec05c868d0b0e156c2aa89890a2102e60f980b9107e027c27d86fb09a21eb42ef898913b615543ac85870aee1fb477486870d2a1a4c03f889d0a4e20ac7de82b9057e0b240348073070e042c015849b077e051a4edc09f03e61eb427d80b9107e177c4c48c668a4f027c41f85df0f5a149a4c4c06f0a4f149c2a840b9813e13ec37d84d103e61eb44d089890f221a8404f89a10e0a13f42bc853f0baa1a3428d858713a6197c32d855b0aaa157452086070dd237c45128f0d0cd2159c018807301720c4411f810a93431a1c2c389698c9a1ada27dc4d103e61eb404f870509fa15e429f81b909f6175434686330a36161c4e9865f0c9a15545208a251ff222d44b489351f7a227437d80430a221fb402283d5070d25a63c886fb0fda25a477444fb83e606e426887910f5a0a5404f87050af214fc2ef84fb0ac215542c386490cae1a1c34a86930aee209c415854d0a9e1bec03f871107261fb477483d706b225a47de889d1342050c1c38299097e0cf44d18a4f13a2288c4ef851f006216f40238311022e042a4d0c3d703560e141df84df059d25a645784e9088a369c6d188e71b3913ee0f981b909a21e443d684fb0df6010c28887ed1dd200fc022889d0ace0bb41c38c8d05860c3a27dc1f3037213443c887ad0df6010c28887ed1dd200fc02285670c7a13ec1eb8d8d070e1112333c4a91429149e391870b0dd1134604f84d11fb2134439386f503e61eb404f81b90cce1a342c38ee90ab6155444c85270f41199e0f981b909a21bd43d6809f0bbe199c3af8ee88ccf1c9c37a85270f423202293c6f5057a0b0c19887710086229c1c387ec89a31bd40f9809f0cce25a4268868d0b0e156c2aa869d0eda010c44c88a70f261a841ad8d211d8e0a6433482c9070d134604f89690f5a13442aa85870d26262441f85269313027c1fbc3f711d31ca4354c0750aa1134637a809f09a220fc44c85df0ed1134604f89690dea1e4c35086a909a10fde04f84d10bb20fdc03a86688d531444710806f0c2e15443948e3e8ccf18e40f981b90dea1eb404f85df1dd2224c45386670aaa1d9c2c386591cf6329c20082e68ccf06e437a87ad1dd2229c3f680430eda183e14c83d7070d17964ee85c08bbf156c7e8877287ef209c4168693077609662c3865f11b107ce04f81f304b20fdc2eec7270f3a174e162851287ef15e404f853f0e0a13f42eb851b13a62904512803106223fe445f88b50e5e13744ea8a291486273c52689dd13021e443d583f70ac215542dc85871c3a1a8c34a862110923bac1c9880487ef1bec6f5856715f909660f9809f0a7e0964393879d0e760cac19b87050af20fdc2aa85870c921a542bb807f0216011c786851f0bc205141cc8fba87ef1bec288801f0042042c34a85870ab60b9212cc1f30e5e027c38284fd0af214fc12c85d50d1a18cc31b851b0b0e27444e9865b0aaa15745278a410c1e282c5128f0d11d23fe401884dd0dd622d445f83110a9e14447de823f09be042c01f813d109109660f98791013e14fc1fb85550b0e192432c86870d2a1a4c2bb8259035617944298935036222740f4821117d22fb43fb8be084b317840268e2d189a38e479f8259116e22fc4298d5487ef07cc3c8809f0a7e15342a786fb0a2200fc2b38deb0bc217742ef83f70c7a37c21fbc7910df6144401f85671bca37ac2bc86670ba627ac5258a0507ee214c3548df502461fdc2de87f397e22bda1fbc01f116e1a9c6fc87f30d26236a0f9c09f03e63f640f98981013e25a41fb49818d1a18124b4c6870b0e19342ad85550d6e25a21fbc5790a7e027c38284fd03e6175c28d89cf149a25d41fb8f0d0dea3b0426888991f2a1a746318503183204fc0a386bb86b614960f6803302c113463c986a11c5907ce31e81f30a9a0fdc04f86f51d8239ec4d287a11132214c0d58ee90fe206cc3d784d10aaa) (q (ReplayFast.packedGroup 6 0x3e6c28f44d1828a0134268834298d33b5c1744be587fe0d5a51fc8bf147d294e3738356949f087c0704605809617843024a4d93ae2872525ce9f1d4e2812520c311085128fe1cd88089463147c02681aa94530a543d3870909fa3dac2d786db13a228bc4d3851f1d1a1f5400687fb0681289e3b6876905d621f421a4a01814e28040544a11886610dc1f0835906a9280617589c78ac21db20ccc2230b8d02de01f80431cae3a7c69f80b700562f940cc49c5938e27124dcc9c713710076500801c933b28044ce49d79402275a36dca290db5283e5148c6893ff28a45134949948225224faca4113e925e6520897893d3290451f4945949e251227fca4f09fd26ce5278a30933f293c4d94977949e25da4a0ca4d12810ac652582b0931f294c4c746db941e1b6a4a8ca110db5191e4ff864689ff27a427f42b1933e0ac200ec951003925264a4801c9283250400e442981063b042144e839e36296273ec70f14b314ec04f853c93fb29644fe864682e305c41374c0f981e20aa732cea11dc12f965f289f880c30464030437b82860dea727c5db1d3939362a08fa296bf2d7c0dc4afd95fa08fa2b6c7030ad90b561c982d482971bd40a54e39910e3caa71bc7a91e0112c638184b08a4f0bb42934e11828a1cea3c4c57f0f1126be37689ae95d322fc5744947807e251a564c03f159105fe27e817e9bdf05247c14dd187ae37426f4cea11e29242e2cc890a8b8f013474144ff89fe171a6d1c32b1ded0d0e14a83428a4713f4291452189fa14826b0c04b1e39147627e851c867b0a5419e4341852a0d0219fc295067d0d1614a834493f327e47554d59807a38426a7c3951d2d34fe7508f2480c73a840314d319e363d92695c3710f661fb2684ced7193f020c64f4cd58f660db442b87ec990719242bb4a059df62812640c7ad0dd131e63468693104d31de394886498e304640534c6581060b9a62ec7ad1dd1315637d87ad03723ba2627c6f5114e3ba2626c12303612f9601f87b31d2a250c792806918ee07fa5d3c8850f2a1d42449c893114a19925afc83310a622e44014b3b8c72294257ec1411f4d299e17e877093ab269c4b1ca2912c5274e429889d1dd1273e3518628900f013479844cd899a06c2334c7ab052a1c240a28399009a13441a24031813e1624018465180520ba2319c5f7105518161118f2889631cbc3c784b08ba7086c0c3456d907222dc40344fb919613ea293c2eb0106032a28dc3130407080c0d243498286149a05cc78f0f0101be7608e6b0ed900c604f80b90f6618cc1fb8afd00de15542c386fb0a06192434686930aee01fc018883f10561fb441383490cd201a401540318aaa027c2c386490aee01fc34986950d1a196432b86530f22158438284fd0af214fc2eb851b139e274c5268a4113ba28947b485b915ee00c408b86a3117e0c4452888490ada3bac03a8a6680df2bf41fb86330172027c38284fd0af214fc03785d50d1a146c4e789d5149a28a44d889870ba620fc32883b502a21ecc1a9837100861bec28886051dd1194602186fb0f6601343038f3102ae0e4c3f685111dd20dc4302c03f10fa0bb40f685128ba701bc34686050c65144e1a9835706b20f8421a406f817218cc32886fb15fa027c288806f0a261e442e94b238df6282e3d98ee88ca30fdc37d80431646227428885790a7e027c38284fd0c66175c28d89d31482289457e80b90f66007c0168023007e07b45058651117e3fe2591c0b90c662bf42bc853f013e1c1427e85d70a36010c37d89d51452290c4e98a41144a273c52689b10bae1cbc3d987050a221fbc774801f005a008c01f835906e220cc17681ed1416194445f88030f1611a423a842c95fb0fdc31980b90f66027c37a889911d23ba244dc83f1dd10fde31980b90f66226c1fb4a0b93aa28a44c389cf149a25d402681411e62230c0b0498987fa1992461c39306b20d4a450c3b502a23c3445081a28ba7010c37d87b30a22007c01185d3076a068c116835306da07322e9c5d90c7e38721fbc09f07ee1a342c3865b0ab61574303898902a23c3401543f78ba6027c4d083f68ba7027c39385d30f41226e319809f0e0a13f42bc853f107222dc2eb851b13a627545208a29144a290c3ff86d509b918ce05c87b30c66214c44d8371113a1faa44dc63310a602e43d9809f0e0a13f42bc853f15fa226c2ea868d0a36273c5268a150e5e027c3c885870aaa1bec2888ee9007e21f42b382ed0ea1226e05c863311862bf439788530f66027c38285790a7e1e442ef854d0a9e1bec10087ed1dd21c441ac837706da21f444d8a0b0a2215542c385770d2601fc41583490056041c1854a0b805a00fc2b382ed0ea228645208a0a95fb214c3cd4965875e2642461c63310a602e43d9809f0e0a15e429f88c312ca15542c3868d0d2a1a4c2a786fb0fda0d641bb836d15fa289452089d31416000428f4afd95ee00c445f831114a2070c42484bd068e3baa528cf0d0ca1282e4e989790a3e0034026816103d206c24b2c8c30e5e18cc42980b90f66027c38285790a7e1e4437d80430a223ba4016803f10fa07b42b382ed0ea2285450e8a4d1402273c4b2851f001602ba461c63310a602e43cdc7b30eaf1bd4640463381721ecc04f87050af214fc31983710eae1cbc3c7879b0f0222dc45d83e5052d1e6e3828a251482) (ReplayFast.packedGroup 6 0x41967509018a0c70e5c38281450bc228fc8358344a0c306347ab8344a0bf0c44189905d87ce0b8a82dc8910f7935461a2834107c23542826c057209941664b68f9d03091ef61f587bca0af40e45218a450db63d3c0088188a0ab163449c501f843e037a80ec9a71dda1482430c79710c508ee11d88609497276473680e291870eec786823f0056068c04386010cc9174e199813c837b0c5c08a41359d5640a409a8e9f0dda06f446187031496174c4438ea10fa6143c36e86e10a72407478d901f07e5407641b87a706aa0d5c1ac8393203a1f5280fc7030f4e0e6c80f47d380ae30622e9c1bd118620dc09a8a4b0e061e9c814872f0dda3a7c7538ed71e963bd437286e70dc20e4c29c8f21004a3c6c5218a3d0ba60b9c84989b305d61d4c3e985611d49230e814813511863ad438790331e9614d429c8603008e015c11182ed110e1cbc37690550ace1d4a82ac31300f228547db811b01bd06f609a9055037a41368268538837b0fcc012805100ba3f940de86df1f220c541745055a09a04d47ed8fed07361c0c3d385350a72175402b901f947e088c80f505187a20f1a827c33105c93d2e74f8f4aa09b1b747f241f78dea07da825c8990fdd41263878644a08f0eb41ab504590920a4a821c8370f4e0d541ab835907261f6480ed01d1e4141067db895ca07f1c0c3d38835110622dc3ea901d0ffd40b676b82fd1d820d5417386e5004a14e271cc21b0232037a2e9ce9f1d4e3b5c77a83931e4229147a783550dce40b47488e390ba63b42816ce9f1d4e3b5c77a83931e4229147a78c13205940f637688810f1e1d3281dc6df0a1d40e68088f20826b04d47538e9f1fca1b840bd50379d4e3a7c75a817a9f733b3c6e1c21d030d36b67368a46826b04d47554b778dea20fc509c8990f7104d65099029110e3a7c09a8b77076a3a8480c8d2907fe3ac42a0857d1b852e1e750850a96ef284c46190290a82159c2bd88870bb236ec6d68dc31f7219cc4584a13826a40cc4618e9f1d423f9428586eb1f6215844438ecf03d60bb475a84c51422284c4db4245843a2ddc5c3824501ed40d611180de9e73220c79c5033875e40be1f98d28826b04d4755471587621ecc37a86450fda1c6c38a502d872606dc0c383c70432088c15180551f5f39ec08a4135826a3ebc0d250299d423f4a7d7d0291d423f4c3768faea0571b9c7484faf809a1e9c7d75029826a3b3a813c8050ffe0e4c45a88b7117e212411783f30975409650a87e1100940764d98a3c95af22dc3ff41358e12230c74f813515ae4044750901900f2012c08c901d043e408a80ecea12076059280ccf0d1831404e17580a69ec30fcc1744ad7826a06aa244ce7f05ce0f842444135809a178456b81349c9b15842854c138736087480f8f2095af1c242a090131c9904d6461901d1ec2046410d8135073613141228c1315ae0ccc0de84f0826b3a7c7f286e102693d8680e85e10f4e1c2474f90190736131410e8a3f117e291c4e2848f091639ec18883e11ec20d5a80ec5e1009a1c24461901d00f2046410d90238afa25c6291897101c1407e5228f4f030d40761c985e1009a230c0f587092032131410e8187130e402477689950a42148c2cc8266a037045c05450199fca405e36f8e90a02b221c3e9501393e23f2429050118bae292a126c5f709f50916126865904890dae1b58373059d403e5068a18a01b26e450f500b9d6a3a7c1b589ad06a5401e786822d216d3fb63878feca0070c4c1f94fef92e223b27f6c5f30a693f9e1f982e69fb73c6c2fa85369fb301fc85b4fd192963f3e2b0852691673bbc29048ab9166193c4554fcd9e8233a27d5c5d70355230e01e88c3008e250c03f804b1f4714e4635c6dd0a1d021676280850dbe1432526c3290645292e2ea85db1e3614da461cc6b1f463e6c3978a4d1d561bb401e8e9f0a16143c52585611d8a15cc36e86e1110e1e442bf85350a723efc3a585d5004a014402e8f1b142a28647c887e11f6e1f7c4618f7b0bfa3eac189822301ca039c08b81ff05e2031a461c8370e06230a635cfa31f361cbc5268eab0dda3f940318a4b037a1b7436f86f30ac2221c29a85390f2215fc2f9805100ba1d2c3818a15095231ac3c24fbb844631027d1cfa30e0a29347558f9b0dda3ebc7dd8d610f4a12645128985062605927d1cfa303553efe74f836b07a20d4a7ddc5d90a8215f46dd8fb91f363aac01e8a4b1d62221c6e14fb98cae19743034a4d9d3e35644708fa31f361cbc75586ed007a142c5258561110e15043c8857b0cf629343a54faf8a8215ec54a8e9c9f471c147cd872f1d561bb401e8fe50a16292c36e86e10ac2221c3c8857b0e9628547e484a90a463fe42ea85e1116a209c7c088bb0b19230e3d3880511861f527cdcc630ded3e3617f834295cb048c5724f839cf63dfe76b82fd1efb3b041734f67809a06c27b2c7091d193d2e753817a9e73131c5084a4f80f204645274d7d80f204646be4f31873e3bd41ab836b0dca0b3c18d82e91e5700941564f2983d63b3a792c1190496087c56d4eb98f520d7475c4f2385d60b9278ecec11cf63c52518cfc914613c5618f82e89e1f05141cc83409e0b17547464f018bb21c241cc8f209def1cbc3c54ee182863c1276cc9d91cda03a275fc1dd04913ae644187d49d3b1c143978e949d2f424c3a74e9589fa))) (q (q (ReplayFast.packedGroup 6 0x3e6c194813d00d63f4a84ecfdb0baa4214850909d02a21e9c45383710f720d4c1e98864a21b22fc10e839b030e3d3c5228a3f10061e9c3d5883306e21fb2885c7050af6147a884c04d0282171c0c281830baa17841c98990a20f0f5c6875105906e3aba881c6e50dc6416a880c03f0a1d24f622c845310fa22741ac86ed0f4e1f6c49e874aa1c7438c87550ff873235ca87ec7ab0b5d43d62a08e8c87d7022446383eb0979411e1f29046a1c743d411990e2a1f725044ae80aaa1f31c14026857b0a3e05fc2a085d50bc231544b289910726327287bc963014d437e01990df015143d618f90f5003e008401d810f07ce0b84177813ca1eb40ec78a4303827a0c0c19b876aa1e71bec28750f1803e008408a50cd875e0f9486650ef8ae6142a876c16106b21fb286ac7050af643544c250eb863e3b32874c3e506e2439e3d98354a1cb1bb43a550e39cf63c5418f81150dbe438600f850ea1bf058c4bc8960a1bb1bac28750db92c6436605690d78ac2142286acf8902fd434e00f8021216d43464538c54a19f0f9475a9046a19b3ad41ab484d8baa1764415884f109a0b3a865c3e51d6a0d42864c2fd194d431e1f283ad096d35463d583991aa143167d890c38ac21432860c8350f4e1ffa85fc39306b20d0226ec57b09b942f62eb81b0a1770dc485cc7b30fdd42d61ac84569947328c0b050b389fa05040268a0ea15f40142e88a451fd618aa856c0210a1d42ae41c8a450fc23fac52f862b1206174443e8236a08f054482350a780fe3b6c85b50a586223baa851c78d0ed542862ea88b70e0642140a187ab213a3f6c1cc8809147a3d5464e88a71ae5427638186a510722b5c5228feb0c56174484ac8a7046d3f4684a874e89eb13d416184f6920f22147e88906a1370c2c18a82cea1331cdc33240df8ac2037a848c2eb0ac231b2847c31f0221418e45f83970e061eac0a29063068a015c7aa8537147a1754404508d87c20c7c7d45061828a0124830501d87324072778cef10a4540763d58145009a178480e8344a11708cc08849d593aa02b228bc7ab001a145c1a29089a0d62022638c07903d631c2843c3df10c92b5e41c8ad6a10b01847554f159cf60f9c78a50779e36180c29b506f8dc63d4a834c56114cd415e18884bc92b7232c4ad504d8e1e14d281cc7ad0fdd407e3878f529ef7134c1e984ba9ea7015c29c4f23930e1f9a78cd0931485191e0d280790232407a25fc04b0a8215f428e42b18562191a105c3e1068904d60a2907680c340a437681350f520a54397806109fa1c142d78a0d142a289410584be9e03020c7d482e10dc61b9c1758829120e232a6f7c3111d9912fe041803d1fca1b7c28585610a35082e03084fd20521cbc09a87a9052a1bb43828a0d144a25b42d78a151d4212fc1058fe50dbe142c2b081ab009a3b3c6f785811af937be73d851a9a371754321451b8e5e1e444c2874f06223c8a25fc6ed110e0bb4826420b826a1ea4814829500c213f439786ed0e0a16bc50a8ea11a36082c506896d097e419c02585810a360eec465840d143512fe03084fd20521cbc09a87a9052a1bb43828f6b13a21b6c4c3804d0bb2148c2c084be9a3739344d744bf828a12fc1f3831f1196022425c84bd072608640c644bf828a3c62105c06109fa40a439781350f520a5437687051ed6274436d8a4320223c0483381f98096160429140df810600f425f80cf0e721cdc1054061826a40a4030803d20f2037c7f6870f010a3dec29a85fd0a72014402e80571a361a0444380830e5e1bb43c8857f0e9a1d2c17585610a1a033c36f81ff041607e4173821b10e2311a340c88706ba051437687a9142a286481c909f0fbe384434087d49a37020c01e8e6f1df6031c4a38f7305ce0b8439b83290cca0c8c09d8dee81bf018483c803d20521cbc09a87a90e060e6406f8fe500c61b7429a85391ea617b4013804700ae3b3c01a857f0436047c05f81f915b9037e09a8399028a40a437687a9052a404482b4061a0521cbc37681350f5201841ae888705da037c7ed8fed00c63c3c2b089a721261d4a06fd02900c20bb409a835d1d421cbc06f870f0a6a180c0a28d1b20d2285481c909f1c22232a834c8870dda41367268752a073221c1ae86ed0f52285450c909f0fbe0d043ea83931066143c37088289a371cbc376883b1d7224f481e40df8e0641a468d4061826a018438785350c06051429c8051008e00942ea8fed209a01e47509029052a046c2bf87910ace40e4017906f01be0f9c68ad03b05cd037e0a28313072a088c68a80dea073046c59b8ef91bc13e1e2b3879111021e7c70a8f871bc1018682680791d4240a439786ed026a1ea414a870300c23f6c7f28063028a01241cc86dd0ac214e47a98027006a07947688119043606344c389630db6002405440618e06413475090290e5e046c2bf87910ace018468dcf1b1f45018603c90290dda04d40a2839920d2346c030903906b23b4426a8a43212634ea840c6550aed41861119060a0ff41c44d18e10a0fb1c0c02b831f0a6e41ee2ea8a3ea0f3051c78d8ff2a0ef088c1ca818c8bdf04fc0a38395068917a62f485ef0cc941ce7868e7b063e08fc08a5071809a1764290506f823601e41758edf015629b44a0895ca0d31ea48089068a0db3d5451e8f20a0d320dc78783991eaa28f44025067828e) (ReplayFast.packedGroup 6 0x15046188dc1076a3ad40a8835706a634dc21c846b1b09370684285d10066438c3d4835f1b8213ac6c2846b06f537063c9883b1b7e37044d2911d8e4a1e82850c7ad076a428288dc8c51192199281ed11b0df640f428b81130122438c2bd8791213a42ac44e883f18aa43d42a086a31b7a36fc470891b0322064c415511ba07a145c089809121c64454842511983ce00cc3769113222f0a540a187a906be09b44ab8160a22b4434889c3b51d6a054484a510d8af61bb4397870509fa0a543d4826d141a049c5128c9d1ff212044c250f5a10a15ec0918541165e01c40e682c3027942460a187a906be0f64356c169186e0d0a28bd0e30122044c3568517117e1c142bd8ff9144a126484881b08a2f044c35690e3117e02443828fb10af643d47428a25093242f428b4e858af622fc4e58e848a2f229c7d885231d1a143c85d8021072e0f6428b50f582261ab404890bd21c6024408986ad0af622fc38281b1200a3bbc84850af8f4e0e5c8448c9c9e33430478c89ae82f71ecc0bd46ada1c622fc08980910e0a15ec81e8ff9144a42a4356803f21e63a2480c5091a02243d2356c57b117e1c147fc8a2b1fe22eb4512849914461e4439784fd210a00cc2b381e7024642ac2df8ae50d5a1a6c00580150a4617547b688530c8540f6048857b210a3e6c7d881e70246143c284803b0ae20bf44d28ec1027a39cc1078ac69b770bf444acec10ee11ab680885410d4637146dd8bbf1b7a1a3c181c6710d7109962c686428227024408985d90baa0c0c13286ad215d1e0e02684a92012261424281828d5b421487180910e0a0c0c08985d50bb215ec13287830f221cbc45d879f1ff2385c5118a170d5a3e1c4d7903d007e3b6c84846ad8372315432188950d5a23623c1d0d10f0642be2c686b50c851e0e4e58a251cf60bf476090a9215e0b9a132c0910af6044c2ec85d50606013438290e3210a099488686dd0dbe1b8437d87830b1a0b544138d97116a261c4ff8ff88f071e4445d84c90d4e1e0c4408a651211443684290e301221c140268303022617542ec857b04ca050484e90ab0b1a44347fc8a251f3a25e46cb8393072a3ad4880803303ce3b5c0b0835906a144360268141116a20ac3b983931b2e261c4c189ff21263d544c2831108fa39ec28d82e90d8e0d1476b50ab8f2222ec3cf86a71c2e378470686890cda1af2132c21d1f36079c091910d0b1a09941ca82d50dc642aa132c21d1b2e40244ca86430d360992886c9cb099228ac4ce826282270c0c04890850226438a44dc7ad113542be76b839519391e0e3c788bb0e5e27fc84987830d4a40f284aced706ad410e3328f730e6e0ba2089c04d02821c142bd817f13b212647af8a250b8e3f5c2b6811321a93f5e2bd8fb113963ab427589d31d0b0bf47608f951cfe1dba4e9c8b50906163435a89388b8f05047eb4483900e120c2e349cb91761e4c3c382fd13950c0e8718091117e1784181856d8e0a15ec0bf8f891ff10c0e8718091117e1c148428fb10af60e6c2f0804d02fe3bc44ec8eed0f4a1e9c3d58f5f1486229c1b8880716be1fa2048c30300ae15b411690a70a6e17ec2ff8fdb0baa3d4c38686e50dc61b74871901f117e1c0c84289d30e5e1e4484e80911cf6410c08a889d1d0a0c441d58a2513d2202440187ab10660dc43f440918f2222fc3cf88db1a5a02446fc49d393a63ab473d82fd0ee20b9c2b8856b1ee53a161c983972141274e88690948bdb0b0c432456da22a0c0c02b85370baa3d4c37286e30dba407c38190e3210a1e442b685ed213a3a144e9509d8ac2159c01f850c9d0b1cbc37687a7147e290c4ff909307561d3c352c2eb1cfd17b61cd88bf0bda427451f900510061eac44e91128bdb13ac3c8872f073622fc76d8e7b0bda22743528a3f10061eac88946a58736290c52289ff1e9e0eac0c38311043204522f6c5670f221cbc1cd88bf0dda42bc742887d1486424c3a5456d8f22407c871839b00ae14dc2ea8f530e1a1c4c37286dd117e42143cf856d0bda236c3528e171bb216745b750af873622fc74290af022e427288acf530dc6407c8718e7b05fa0b9c1f090631dad444e41983710f7142be0198141215e3a142e88837148629144b18f4f1fd6307c0c483f502ce058c00585a506b2079405582eb08b9443641a8fdf215739ec17e8e44a13b0e6c5228f4f030e0864816ce7b216d1a963c990e3073622fc09687a120a235b22b6c7930d4242ac2b6430380ae14dc2ea8f530e1a1b9436e90e3203e22fc3819085221a3f6c181902d0d4a443c45f86a3215e227484e510f80fe23840cf90b6a13b22fc01981e7222540b684286dd0dca17548868fdb0e1a22fc7cd909d0066079c75686a3215e44440a8837120590c0e84290e3203e1c0c7a986dd0dca015c29b85d5221a3f6c38688bf06061a94887819311c1443e2ea910d221d444e888815102f70dc40bd511182861eac1cb8ca310121f844ba50438dda174441b8fdf02a23b5c821510f8e5e175445f80570f221a8c857889d221e39ec0cb8114a21f079c019831106520eac09e8a2500d625e43e9813f194542be41b90ae8d4b1a9441c878f215e42ac56b856d0f560e4c850c15106e20d4a181c0570a6e438c80f87031ea61b7437285d5221a1c343718f9b213a3ab4850910f033e03ac015803b0605443e02b8faea143)) (q (ReplayFast.packedGroup 6 0x15ec4c28ff908e211f42174483812a1e44397809104ce221c3768b99111e434476d908505d6149c2b0874b142a3f2425490090fc2274c382857b130a3fe40bf8e7f116a22fc45d84830baa16343b9488f9db6223a67eca170e992ece35a8ee2973342140488267012a221c3768b9905da159c0f683650e5e1e443a98a15143e12a44dc8435086e118c4c283ab203d2e66176856704662e647f88a1d21052e660588117211d27564ab8a38911f08cc84741bf83da05aa04ad0851f363ec41338095037e17442878509003e008c2b085710ad606c473d8091210a07b401989d504ce0d940a0816112ea25ec4bc8fc909521f8484f8963136a274c70880ad0e0a15ec026811702fe442c08790b70baa17842da8311046a08a467e8eb50f0e199479c88b5111e0ffc7c241bf9cf6025404890851f3607b401989d504ce0d9484881bf045a054480c90d3022e05ac4ba897b1f921f844b19129014e2e5e005910b0d5f15040d841bfa10a275473d80911f3607b40199091134a3b0404a8fb104ce0d940a0816912ea25e460f8fc9095240243f089b5146e2e5c43e888317320f8421684c30d5e0be44e987050af605fc2f085d91d921c440df49d3a03e015c29b87030f4e41ea357cec11cf6099c84282e51cfe1dac357876f117e274a5ccc9a51d8239ec7d8826705d20b9c18e86af05f21c142bd817f0bc2176476481bf8e1607040df82ce972f39ec842809106ca10d421b83e108c6119c26184c705d241f435787db0e0a15ec36a878a812b42147cd8fb113aa099c1758e7b1d82269417382e5012a17442878509007601142b88b970361085e10b8214972f0c74048908503da099c1b28b9707fa08540e082cf0722100c2bd8b98972f42140a0809103da00cc1b28afd8fc638424cbc3d507211abe80f87a7172d02560488f9b1cf60bac76082e5063a0b9c4d2908503da00cc7d889d504ce0d9484883ff07fa265c43e888308421dac3b887970ae215ac10a86af15fa406404a814112ea05a257ec03b008a0b3c2768bb2932f42144ea80911f3639ec0f6803321220bac7608e7f04ce0d944cb9127045a05ac4ba8c1f09521f8451b91290e0a15ec895878b0d8a2bf2895c8bf08da11cc1da8c14a2533c3480f85371fb61c0c45f85d52009449e04889d5210a0d941338f9b05d63b0473d81ed006642444cb84c709860b9418e8e7f134a3ec40a0816912ea307c7e484a90fc228dc04a803b008a41f43ed86d50d9e1e943d386e9203e15ec385804d22161e143c582cf0a821e3445a8e98a0fb099c842809106ca1b0c36286c70fae20cc5cb857b009a442c3c2878b0a821e3445a86b51f792e5e83e901e812b42140a082eb01223e6c7608e7b05ce0ff41ff82e503da00cc7d8826706ca14342b8856b042a1abc3e98c190af601347728ac7012a13f453a89408d5f04341a586af17322e5c2cc8b9c932f39ec17383e103da265c21849d59f360244890908503da099c119836520e60c7c78b8f1d0282044487887a907c2045c86289d506854496287831f21e144861758ca695fb1b543ed4997936a25e40b5426781222bf44cb8267210a44840f483650af6443481e820d024631aa890c09115fa265c84281e906ca3e6c88bc20d024615ec6355017821e00ec09e4c6b898a2e645d88ac706660f542784afd84ce41ca4cbc2671e1a024484281e906ca407c29b8fdb0baa174441b816b12ee27cc351862a84cf421404883652242445c89286ed110e07a457e84c5043a1cbc02681410f22265c0b0802d0a1615843a58a15143a3f244ce8266932f25d44bb8fc9132e099e88582670b66098a57ecafd210a02441b29121222e449437688870e5e1c14026814103d215ec3c89017142a28647e484a912f2148c7fc81610baa22d40168c6b1f01405e3a59017213944968428141012207a47cd8f171fc300cc262821d02c225dc4cb812304c52bf68908705222e013427e9085028202440f483650f4e17847f08f170e5e44944c18afd063e3a44878903aa24b25dc7b6800702c1448e4bd8160a22f4484382908502261ea414a804d09fa02440f4857b224608347cd803f110e1bb439791171ed6428400289d10422148c331823d03023ac4623512386ca2e641c5c3d7071544868428091203e015c29b8f530dc61b741b287a70baa1c0c8808ffd03d20504019816112ea1f8451f8e909ffb05047878399135207cc7a78ffca23f175416a509582a20ed484a43f58bb20fd259cc2eb167142f60a0804d12813f864c58fe1147d236e2f090bc91ab236c32b88d4a22b0c5c17782e4a1df0d6419e50e38d861d3a86cc7e113e14346786822d214d406e84280330a1e142486985612035428601f90eea07b05444704f5783ce00cc2e881629b8b0f6c27c4dc1821e258c08b90d89b0b1eac1cb83449a6f17440b34113809a044a2b4cc0b0689145e4f9897702c5044e1ca8d971eae3272048c09121c6044c28b903d045a370437d90a10ad206c4382857b0a821e4484281430f5a30c46df879f09d6227441f8d850fd211cc235846506b23fe464d833c8ad3044c28b8dc10df640f4116809121c6229c868857b0a8230c488a84eb1b0a11cc2358dc51a6e208c2b4511591761a846e28dbd05fa3b0473a87709b83044c28b809121c6421488a8113207a145c04881b10af63c3411690a721c6) (ReplayFast.packedGroup 6 0x3c7c3d982888b3b0d6c2cdc7ab1e1d144e18f852920e605e42b3872f0f22144a294c1170246422a289d085028202440bc82ed0066025405886fb0a1e25847f890f112f228741198ebd0ea21ecc43e8ca289eb050c1f18d8484c70244262908503d2098a245c41b02cd120e37f87051ea5109e09e806b18310a260a08ca284c713d4144424592ea05820bcc0950dea02442ce8e7b1d8226940bc8f0d04c61ecc1008151203200ec0228245098a131c1168899022a109c1ba424582f2098c0a89019008a00ec760809504021ecc78689a51cf616747cd86f501224214122887d06ea0db41ee822d022a109e18e8c5b0e363ba21eec1ed041a048c09e84f115810a263c98773177109160bc826302a24064022803b1d82025410087b31e1a269473d859d048a02448428f9b03da1bd450889b7133e258c530828911320dd41b683dd045a045485b831d022e316c05687190ac21da21eec1ed041a13c45dd437582a21ecc3dc83530e3620ba144c8bb0f262424350852884c7421404880950b3a05e41318f0d1cf609147cd81ed0dea0f8c1ba8435085a21f4262822d022a42dc14483dd035e26aa1eecf0d1cf608b485b811701220f8c84281431d823e6c0f680950dea1dc42b08571015a085c4ae8ad1213e3612144d0851f3607b41ee82d119ea33dc5c98599051233ea1eecec103da1dc45bf8571042d0dd604883e3210a050c0f689b1136e3f2484f89631b0a274c88b901e84c72694760835906b61ecc100815120320d4c01d8045076a20bc38a870c82f326947608e7b0b3a091404890851f3607b401980950dea0f7424587b30402109c43e848306da0dd4287801f007605e413184c704e20b44087811704ce436c4bd4271934a3b0473d82e50ed60c743cb82ce84c7269404a87b31d8208041b683750dea3e6c287817907c2007c1318e7b012242140f6851305a210b4878810f136e045c138827b12c62ebc5d88591015905e6011803b02f20d5a289c37506da3b044d28e7b0dea024c172876b09e60c743cb850f00760b3a213cec1012a02448428f9b03da09142ce83dd091608043d989a51cf61bd42cd84c71132120c1b68375111e109c287801f007605e41ab851305a237044db488f9d8207b41738771170a0ff42b882148b3702448428f9b03da05040198437079226d2245c09107c63844447909f10fa26c421a43dd8b3a024484280950dea0d641ad848310fa226426383dc8907025485c43dd9d820254048908506b608043d98359134a39ec2ce82451f3607b437a83dd05f2109c287895906aa28441a9801f00760f8416889b1022a05e44dd8219135a22fc2454427812242147cd81ed012a1bd401181550a1a19fc3b18767042a2fac5eb859b17850f761ad8359134a3b0473d82e5063a0f72131d0850282269473d80911f3607b401980950dea048c262821d0a4e109c131835b0622120c4cc87b310fa25e4651459d9f36025437a8e7b134a0c7c21382332249109e287801f202d100e0a88352848b02448428f9b03da025437a82eb22423b042018245098a108426388990ed61dc42b8821717ae2f0c5688599117e2f9c48d8bee848b100c786842701223e6c73d82eb1d820b9418e91211cfe269484281ed012a1bd42ce887d0ed61dc42b882170ee61e5c122822d216e2b445bb814313792b4680f81b10af615045df49bd85ce0f8445f8d85072e3d544de8488848b3c34048908503da00cc04a812318d615ec80f8f530a6e3f6c2ff8703117e1b942ea86a30d7244441228acc8b3b100c786842701223e6c73d82eb1d820b9c1f0908503da00cc04a86f5086226d44db897912c6167411690b7022e14242b080a9002605824e9c22d012242140f681431b0a406c5cb901e8b3b109c04890851f3607b473d82eb1d820b9c1f084311362427c17291211cfe02541068123090631ac0a18d850af6407a201c42701223e6c73d82eb1d820b9c1f082e5063a2694890908503da025437a85270806108426388990ed61dc444787970ae2085c5eb8bc316ee16745684403a10a02447cd9121084e39ec1758ec105ce0f84172831d134a07b404a86f5080621f43b587710ae2085c3b98797111e1ecc287803b13a52dde3d9812b13a7316c3f7488f812a02448428e11072a418c4d4901f18aa3d3c403477381221e84165871909e63d4c2bd8bb0880742140488f9b2242109c2938e7b05d63b0417383e105ca0c744d281ed012a1bd421889b11f92427c708820107ba143c37f836d06ea00ec16784030e1615ec46d817e8a4f05040f68fe0884f02447cd8e7b05d63b04172831d224239fc4d28095210a0d641ad84270832120c293900707bb3b0410087b30dea0f745bb8899117e0e6c3dc876b10aa24541e38d7087bb3b047cd81ed0dea1e4c3f687ef0a1e142438d88a50ebe00ec02282cf042e0f745dc4527a10a024404a8f9b22420bac7608e7f1cf60b941ad84270832120c1008359134a1bd409580f30a4e04ac04a87b30a1e008c022835302f20f4c3f6452781220254842835b0f660d644d2815118320d4c02283b5105e1c542014483934a07b41068123048a2b4456084f51131091609e80f3059200ec60c84f1048a0542133c14102c102565cc803f0122099c04a88870dda2e6444790d1210a0d94397879109061d3450a8a1f09521f844dc89d30e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b461eb839095870d641b290e692b714d484280d505d621d4365803f010a114c3c8872f06b62e4c57e86650c121ed439b88cf10f61ba443e86fb0d021d42369c09105d60bc401f87910e5e15fc36e86ff0e1a427428687850f3a03145118bd31af6285c20b87508ccf0244024845315a2035417586cb10ea0bc44ad811f007e1e44397857f210a050456185350a72175401386d30a263fb433383650dda16a42d6903f0d6a36f2369cb7707e61b4a333c72f0a263fb444387030ea2199c3c246d382821b445bb8b7e8da327fc36886d30f092dfe0a0897b130e06241c98ef506ae0d644db87b296ef050414a835b0da225ec4db90f295871e4439786ff0e1a1e143ce8a2515462a844a4495b8f221cbc048857f1692038c3ce896b1e861bcc50b8a2b213a438c3c24367910e1dca06ac6cb007e020c06a831116ed0356365803f15a2020c06381e5210a114c43a850b0ac202442bf80491586298429a85d512b6000c1b380d516fe0fcc1ad8acf828205845de818486cf256c00b8015210a114c365803f0106142c2b08ac3012215fc530853900a22b443c88b4915e62b3c195879d06ce3fb24add08508a61b2c01f88750106142c2b08ac3012215fc530853515a2031c0f28573010a1e44397895b023e07d45bf83f307f60d6c5c28b9315fa19925c9c5f90a1e1c0c1cc86eb000a1bea5c2c29501220124842814122461b464ff8a0f0da21e125bfc6cb007e020c68a4a618dc6298418a82e492b702442bf804912b6038a568c6cb007e2b44060850a95a31b2c01f8ad10622020c5bbd03b05c92bf60488049210a050429a85d50bfa166c1cc8f5c95a3045c365803f010a114c048857f009242144ad80e301ca005400b80770432086c098850b0ac202fc5618a610a7214d40138947159e17e42fe8ad107f20fec3324ad183c642641734acf8f221cbc381878514463db42894a618f221b8c387870d05ca0b9c3ce83f3094a0e646a5495b90ea1b2c01f84530f221cbc048857f009242140a0896d12d63edc7a18f9d142e277451589850f0a1b0c37f87030a6a3fb42ea8189072639342df874b0d42221c4ad48758d9639bc048857f0092298400186cb1bde21d471380e3022e081401f8453210a03347fb856115863e8a43ac4530f221cbc048857f009242140a0896d1e863e7451583e7130a1e143c386ff116a14d42ea8b9b00ca062426a887494c31b2c6f7803f08a6298403b83e71cde3452561c7910e5e26148798a2514461bb424c90a9142e1d2c4d7887d21f129863c8872f012215fc02490850282274c08b811f142308144bec08312f91b2e22987910e5e02442bf8049210a050401980790236159c4e986cb142229841758a6d14d643ea365c03305da02c44ae8ff1143a1d3c36486cb128129860489085028201242bf84530e5e1e4401980790236274c2b38a1105d63b7c17780ab059a25743ce8aa315422502508c17920be008481d49d381c628447a186d113a52846071873f1e861b4c4e9ca2b0f0926f61eb81c89377421429b8f370b9605624ccc0831d823f9a39fc0e3129225b2229c0910afe012484281411f3600cc03c811b08a607b439f8a6d14d625244b0896d0152029c07190c505d63b04608473f9f3642140f680331f6202440248999215a1cfa4ccc0911dbe00ec287473f9f36046c03c857f0b3225747db80e306223b0417245999f36046c03c8fb101521584862803b1d823be43b6445381223e6c08d8079210a00cc2bf80490282114c5368a6b129225b407183e706221cfa229c0911f36046c03c9085006615fc024814105fa114c27e87050b3200a44dd896d1332038a4ddc4fd093225240bf82950bc243322ccc17901c625b44a482951efd114e0488f9b027213542cc81e505fa3ec48568453114e38ca229c091023601e484280330afe01240a0817901c625b4854897908a626dc7f68d511efd26de0a08d3688a70d641af83e508a516660488f9b210a00cc024814105fa1664484899986220f9c76082e292131c1427e811b00f215fc071896d12d63d0c24c89491ede28ac47686d90152169c3c2459981223e6c842803302360bf403c857f0b3200940108539218a1b8c054895d1f6e417c071459981223e6c08d8079210a00cc7d8857f02f2038c4b58f6f01521584862801f007614e477c86e30ed905e618883e705c10246048908502f207b42cc488f82820d6c57e4407880e12423b9c6fb21391cee1ad87ab1ff9166604a85138df644020bcc0950df605e48804483891e12341c983e106ad0a261ad83e30859098e0a0835b0e7505e61448f0d0a2605e484280910f2239ec241810f216e0c5c11684c5041a048c1318ac3159e2b04563859912662b32241c09102f2159c84285130f221cbc14482ed012a045c058895d1fe212a484f8a1d0e9e1d44363887d0816054480c80450e36120c80f8c550af615046434483890605e43c8872f117e0eac7fc8e7f0af641ba38dc32f061d102e0a1835b07c60d0a144c2890246045c04881790ace42142898e7b0f220bb404a86fb0a1e007c02290d3021e08641148311062e0c3c205901f0af62e0c64587158cea0852205c72f117e0eac1cd8a23145a285c4e28751091e102c248428982f21e4439785130ace0244176908500660254058895d12c23fc437d909f12f228743a8874f10fa) (q (ReplayFast.packedGroup 6 0x39403c8f41022e08147fb478f917e253c4e0849107b23dfa3a3c091009242140a089bc8e83088c0248313130e260c4ff894f1eaa1e2407480e71d5a13ac03b80791e821abc102845d07b20e5487745ed9072235445f831315f22dcc2f683228d5f01dc7bf45998afe0242225c14307b20e5c3d590891b0904ce735899881031ecc0b240079d820bf482f4005826602042068005000e112c11781b11f3602442c087050a8235845978c3109320364512898488973e6c01f80910b02428428988870122421408f895b169a08443318eb0857f424c4bd4005826602040038117000a04c43578f9b0f2200fc048858100963cfc6df850d0de61e72002c1331f36144c376840d110e42141b281e9022e1cbc04880810b02012c38284fd000e020c2cc82950f52112c506895104da16bc5de82bf143228944eb8127145e0c4479380051ff2148c3ea83e107261ff44198f008b33020c7cd8887007e05441d68cf902ca0fcc75886e705ce02f45eb444b802a004c3c886ed0e5e1c1427e87a9141a09b450c8a25024e1d344c2834305d60c441f082e0857f0a540a18b7682671034225809105da421400380810266046c84281ed012201e401980810b02012c3828007165e2b1c053820d12ba25847e48979057e148a099c2ed03da01e4019858100961c1408b80a712ba25847e489790a46147c09982bf836207b4019861502c605ac09f8143158504ce17681ed041a2e0c197871b057e04ca225c0910236112c206908503da02440408581000e2cbc5638541210a08340d8444b881a020438280070896274404881390e81112e84281ed012200cc7b78598881b02440408007152a10342258def0e0a261408f8a2509321d066b081b0889702442068def152a0204003844b17791036048811b0819112e6f7872f0e0a13f400a807707ce39bc17386e7208e261451285130dda1ea4506440d812202042c0804b09fa001c842803300f2103426a822f0e82112c0d847418776433c14a81430e7e0c441f384b68897024403c80810b02012c38280072022148c4ec8eed1cda290c07183e7062212f425b90c7116a0e4c3d58808881b024403c908500662a5439780810b02012c38284fd000e079c5df831107ce1d04225829502861d1c4a483bb0bee25b45128991081a1e3c26088b50f01112e1f380790e5e411c0a883ad21d23bd437387a50dda417c175844b014e29d42d7895c8e8f00cc14a81430f562524445826d12c2029c3a380a88e8342140f3809100f200cc54a872f0102012c38284fd000e1d048679119052a050c37d894112791d060488081210a00cc5df83e7062201e4397858100961c14808852313a212647b78a25014e02a4258874101122e5a5dfc0790e5e1604025870501c625ac7a18f6f1456029c05487410f092ef62c0804b130a3e640714bbb852a050c4a24a95977642147cd809101021604003811b152a06c408d81e705fa2b1c7d883e71d8239cc173820f004229225ddcbbb01223e6c003813903612eee08b8f9b152b024403c9085006602042c0804b0e0a13f400390f51ac2150426a822f13a2276454a89451cda050c0718311218d2b5e14a90fc8da741ac1a140859cd63192040c081000e3c6c29c86e30dba14dc2ff85fb17762b5c01f808501062fcc286814f0ae619941fd8fa905ce0c443694ad78122046c0038f1b0a721b745dd909d0102421456b80b09777024404080071e3614e436e90851f3600cc03c811b03da08ec56bc081210a07b401980071e3614e4372896112f205940a18eba8b333e6c08d80792026166249ec1e70066257411dd0d7015102065de872f000e41dc78d85390dca411c3d586dd0a6e17fc2fd8fdb20221c0c04890850afe42743c8893d007e02146f7850d0f0a15cc51289e915ae440c332814f010207f411d493d82361e442bf872f0e0600cc03c8bbb09aa08bc1f3893d09523fe43c288b520ad24f64ae89dd015602a42df85bd05d60794350861f12792ef617e80071e3614e437183e705ce00847e94bbb8236079c09c86a3158e0c0c5a34bb98f1a01ba5d7c6750ce611623a9c6eb0df6221c3a94ac387e62b0a5ccc6df05d12e5e4b68a2501c21e0410c88b509792e4e36e86e30a1a00841744b858372190a5bbc7a9003a2542229c079006601240f3811908a635f257ec8b71e3126f60c289bb8baa40448264875a1321ba2365c079006601240f381191c72114e82080a881ab3b041f38a32800f114c365887501aa001c18889bb05ee00fc048857f210a0fcc1fd835b0a26221c758838f1a2526ee01f903b1f51256e0f4811f158d199e2e890f2800f035417588750d9600fc22987910e5e02442bf8667000e005400b895b0a263fb43818f6d14461e124add08508a61b2c01f887501aa0bac33380910afe26ec84284530d9600fc43a80d505d6199c04882f70afe1b4c29c802700a22ddc842835b05ee00fc57e90f28ccf1e44397898521e6288c44386ed19f9001e22980d505d61b2c43a87910e5e199c004800712b6144c7f688870dda1c0c3d3900f0e99256e048887501aa1b2c01f857f210a256c4ddc3f307f20b441ad89bb194201444de495ba10a1b2c06a809108a621d417b80830afe1b4c29a85390baa009c028806504320a742b980c503c62ddc2b0895a96ef2b0c57e87b30c220d5a57ec5d11a16) (ReplayFast.packedGroup 6 0x2e444387910e5e442c4e88499142e28943a686a513092c0629b803f0a221bec36f829d0a7e02e409f83951542269c7768b01009a442a580c13f017200fc28886df0df614dc1ca8aa113523d3c14e8e9b16022ee2550c7a915412ee60138537131a02e409f895f1b862792580c027007e144436e829d013e14f42e58e9b0df602e429b8395190a00a41af88e902b22c040e98e6f019d14de01f85110df61b74375829d017205440a387a906be2ee4698809f0a6e23a47448837213e28bc3ec4bb9807e144437d8151028e321488680b8932f0a644cb4bb38cc2163a5cbc09f0a6d112e45f87030f560e5c404844b148627fc57b4a218f560e5c2058a20970701cc09d82c70aa12cbe64e87a906be11dc1a14aa194de2886425834493fb0c4c072498d8baa176c2ec8e7c92bf088c024818490ff314461d85a5186921ae41b8fde90970f8464f4743898a398a05cc0b9190918de756808908a9173e1cc85658f5620122b1c57b009a1c14397803f0a7e147c24c8a25130a3fe418888b50443088428843219eda1ea451042218dd61b7436f86e10df6088414a8f60844314fc28f89d109fa3a547b687a9075e39c431b88288173088401482250f221cbc05c8027007e158c2bc83211d96018c02182950f52142c382804d0dda14fc74a4563800a14fc74d86410e0a01342bd85111bfe384c55086eb0df61f0c74a4321844200a411280b90af20a7429f809f00ea18e4320863d0e0a01342c4851f09320c8451281c31ff20f441ed88b5181e3ef2190c029004e257a110c03f0442142c288809f00ea1bcc2a842478b0e027a112c03f15462ddc379850c838f00c43b941c5838a0b240e342218f2202e40148027007e00144188b770442091c119853f0052009c03a81cb038a14441658ecb00861b7437085510ac6089452c42478442076401f8029000a2ddc05c802710621e442bf8e050d22091c13782750191088600280b9004e20c43a1831121aa151c01f802916ee14fc3c885110dba1b8437d8a590b9608842bf90a7216e04a419086a31f22089430485630d0a3b2c4748e20844b1a8c2fe82250d7e20ec1ef8e3e8ac71c0c41b83990cf243647904225874e232c4258828844302e43a1803f0a221bec375800500522ddc3c88c451bc237fc2b285630b9e23a418f83110e5e086c112822103fe033c5e982eb03e226344fe887f0e9a2854254878705a221ac6bd4743807e00a40028b770172009c4188791022a15fc3a18e05188a333c10d8def0a2237fc59786fb0dfa23a44658e791d963d8c1c48d0e96ef1c9c5514b2f8d4222147068e150d0a39da54ac84905221a847064743807e2a543a14aa38f3a0cc419b80ca952b1bcc2884743804e00a408a857f017220c401f8f3b0e061e4439780b9005204fc17482e507c20fcc1fc82eb05e20a543d583990f3a0d145518e051bc2269c36d85cb0e86424c37581591cc902e601f80b918cd0e961d284db1dd528de1ad8f8c93af0e4c77540b9832602e414e814702a228dc74d89d7190a1bb438484fd0f560a542bd8a950e5e1e4451186db0f02269c3fe8c9c93af064c05c829d146e3a6c27e81510a7e0a544eb8a9513a12b0e8368c9c946f064c05c883702a21eac0a38703007e23a409f8c8506be0a5439786ed099628bc51b85af183e00240b346ad87c21ab254ac703007e3214288872f1eda1bea53ac3110f15275e3828e8e937b13f438285ae817300fc05c850a91d3174463340b98a7e009c73e803f11d202e4320872907be275c4338c6681730eec27d882b116a15fc05c48e9804e39f44de88e90c8126f61dd84fb105622d44de49d780ea009c73e83bb132213ec423855081731c144768499144a02e45208fb117721e1a05cc72f017126f60148027007e256c11f8705063e04540858579022e3b6c285853f101627742548ff913c526662b98ec50cc9256e387893d80ae2962484c70511da3e243c5488b8b0223b47c487868e831eb482445378e1e180c78d853c8a6b02442038005210a14d47cd8581009613f4189803300f21e3c4b58bbb1d6a4254019804b062616043c78f43145625b47ce81411fae079c48445358122101c2c080050626421429a85370e8238ea3c7c0791da91d067a18a2b1f623a1229bc091080e001480884bf1f6212645128e848a6b16040a087410c09101e29a84071e3614e438986e30dba14dc2ff90770b32024400290851f360c4c0f6811b0f1e0c8c5498a4d06562b1c3b58677042d1e3e0f688bf19a62e2446e875b0c9e08522f6c4f5072e1eac8444535880e421404880050b3241dc7ed89bb1e3614e436e86e30e1a1c4c7cd853502361d1c1918a4d065617b47ca47479dae127229ac8bf0e060c4c1cb87ab215e0bf440488a714861dac4ff878d0f0d101e3c78091000a088c0248599062642143a38fed117e0e6c203853501d2039407380831e82045c76082e707c212444e089ff0f122ecc3c34535a10a0014048831304461e3c3a38fed117e0e6c2cc8049080e05044b6894f1f3a27040c684910baa0f84041842901a614d2203c03300f207b408d80e912d6253c7b789c1014e101c24747478122001411180490b320c4c3a38987129e03a403c8f9a8f1f02440029085028216643a08091000a088c02490850282166418987471fda0e6c0c68d7f0baa14dc012878f01d2))) (q (q (ReplayFast.packedGroup 6 0x5b425d8bf307f60fe48198999160105b61ef80750c821ca443180eb0aa2180c0e583090d52429c4098819044615fc60a8c4908da309a076d0a703fe0bd41498849124a088c2bf8c470106221c56440df87be01d4320872910c603ac2a886030396204c40c880d10ce0c2406f84ef01da0bd4149816d02e629544ac83151dd503b609683291dd6088c189857f17f9037e1ef80750c821ca443180eb0aa2180c0e588131032203429588671d421aa406f85eb051604dc52b80ec887f10fc3de40ed9d3e3b2c1a980ed055a0daa52bc3950eab0c7c77545eb80ea0bd42f5829302da05cc4ac84bb1dd60b6616c802a8bd71ca442489250eaa0e541b9836b0bd634a206fc3df00ea1904394886301d6154430181cb1032203429588670d520c2406f82f514aa0a4c424892514ae3a7c694835306e60dac2f5c5eb055a0b6c3744a578f520f8c830902c94ab05b40b9835306ba33b467385a115f50bd62758ed10525037e1ef80750e52154475086a9026e037c3e98e7b02de045418e82cf1f220bd414f40df826e1ca44318819101a15442958ea10d5220cc51a8f910dd21f4c09f80df1d3d28d618e82ac911315fc45f8b4e90d31bb480a455f811e157a40bce9f206639a460c47bd8f3a3f523dbc74d1f9e1d2a06fc35d0f521cb403985510bfa17e476086ed0f22221c3ea8a2f146a427c84983430e9a1d2c17582ed01bd1aa629680690aa11a7e4968931124603ac3428813102e20644068ea106121a7c28086e90aae15dc63e469f80521a7c2b386a91f5a144436f87911bee37e46c68d43110e11b43de46a98e72157a34fcfb118fa1ccc3b445eb8a023ec42b3888705da0c3c64745ab8f5205141a18e1114ad10f61818272883b1a8c08f8b4686131904394830886ff01e40198bba81d7190439480eb06131aa404f430580fe279418180c881d703ac34d86410e5220cc29f807507be18bc2a889f11f6e0c244918917125a10742bf8e0b1c0a1ddc3c8837f008e01743c78c63060a133a1bfc57f1c0a1e447d88777199629641bf86e30e262d143b5811b0609107634d853f106618bc4f887e107be01d4394805712b61c0c431841d18ca0e4c21e8a0320cd10f613c828d034600a485b441d8392072c2e782851a7d0c2618488650afe256a1bfc3291f62296473e86e3117e1da46318137063d0c263c98e050f421e7c16188651b4639f2075c6410e521aa432080eb0d3e1a843518729013e0c241ef837f10c61bec21e8d8f0b5624544908e0b1c122a345a285ad1bba1edc211841d08422f446868c930bd60cc43b18299061d1ede434888914aa1edc45f8102951b21a413a828118822f4423984231112040c3db8a548b571ca4320807507be218c37d809f0d421a8c70285ab0b6e37745a2850305022a3402b812d14b21e4437186e50e2622643b58c0f0fdd2a3670286fb151a3c6c52c87910dc622646318edf0ed52a360e48339009234fc6a487ab006a0f14013871314b110f6145892f17dd0dfe184809f0c8203ac35086a3172e256c1bf82771f7621221bfce7d00ba011c0138025003e0f7c3208075172e0724387895b01d61a8441f87290612027c3518d8f16260dfc70285b7168a09d41408c4102ee088c4658f811faa1ea401a867307262a3477584bb1dca2f9c21e437f9bfa0f7c48a89211c1638243e787c51a1a05cc5e8842306fe3a9c167803506620cac236817919952c4e6ee85110b563ec4702856716ed0c26075859f0b42190435086a30e5201d4184857f034a0f7c02b895b14b2218c36e86e50e260ce4589812d05020b3c69f8385078a1fbc4908d5a96270ce45ad8b1312420f141c0c37701410c26394864100ea0f7c2c9859f0b42027c35086a303923c6c5cb8a5910c615fc36e86e30dca1c4c11690d116f22d6c86990b702220cac490892f0f3a0c2404382cf0fde19fc10a838096f3190435183df00ea07242bf822d0e52218c2c9859f0d4204b41458281059e0c245f081ed1c3a0e040af8d1c86131ca41ef8075059e1904431870312421e7418487630fde316c1c0814303da35cc5da8b7908d6329a184cbc703da0c243b840eb8c821ca4419853f00ea0f7c317855113e2027c3f08c3900ae256c52c88630dba1b9461f81cb1406051c6328ea111c20e4c0158123034603ac5ac4c3f8e06380c31789f71f8e27c43f08c3f039208b463283930346008c01481510a2242dc3d58561022e1ffc3bac7750b8531963818803100a22fc3d58a50987f1c0c0d28e4f0b9e1dfc45f8e571d3e0ddc66b84a506a930e62bf8e02986f0e545374c31a0d6166a607c299059d2fbe70285b716892f9e4588c8497871e9c5e14bd79f621ba25e1c8bf0ffd08ae79b802b0ab215da105c383028a3aac29f86fb177e18bc33c86a1045613ac44e87ab0416115a5dfc8330fe21fb444e88390f592ef63018e7c97731c142914a4b986e05aa4c5c53717e5257e25f857d0096292a474c7091de11a9601f802b0a6f00fc0138029053a14dc5808ecb0d4a3a6c0e2803f004e04fc01480b9053a14fc28886fb0a6e2c040aa86a51d36027c36e853d1d9623a44af8edb214e09bc064495f931a088c4af900913e218b431488370bfa093c61c8593187d1a9601f8b010a221b7c3528d088b8f01346cb898b223e171a352c29d0a6e013401f85110df61b7c3758c850a7e) (ReplayFast.packedGroup 6 0x79c030892512a715542bb49259d66142a486cfb11f2923f63d488b386be050c1a147758f5205141a0462f8d6a131431e86ab0d621a6c317877500fe22cc02b87b10e061e9c45f87f30dda1e447fc8a251456288c85489e912f22eb450b881d1b3e1b7437188fd121a245c4928801073640f2492c7cb0f9240f484e8f1104b616fa48bc72f0f2242743a5490d8f4e212c1cb835f067d23f601e89430056212c2f747f38f621e9c04a858300fe0c343f98a2521523e0c76082e710960e5c19f8e6707e20d647d68a04916718f4317869b0d621ad43558775012a161c43ac5550539171e7ce803f207a143436e85c68eeb02542628123102e1c142c3855b0aaa1dd43c885670b7e2774254898508e23fe240bc123012a160c3d887a7117e1f443f98a25145627a45d6881d1b3e1b7437188170f1a41a42df481d8e06175451f85f4902f1b747ca47f38f6222fc73d8ec105fa39fc17387871ee61e342f3876b0dba367a3e8c7910ace1fcc2df47b18be6256a317c6b5098a1aac34d811f0626039c7db8e6d13ba28b434f862f0f621e443dec5670b7d1ec6203858b0aaa156c3bacfb114cd1a7e2c489850a6918be35a831301ce39b45168fb713ba047c34d869f0f221cbc3c385bf075622d484e858d0be618ba34fc6ab080e1a7c369c5550b151a7e35a831301ce39b4516896d1f3a13143558407061a162c267855d0ab61e34496891b103a1dc43c386dd0dc211b445f88271afe17da317c6dd0dc2209a2fdc56b0b8b3ec43b4459f9cf60b9a20ec709009a17841cd88b310110a2626281e905110c2636e8ff481d7058c0b581431325037e03a80df01d60c1c32042df81be03ac3208073060d0b6650180de81d7037c50180df0c821ca407586a9061220cc03a83df032e066c0c985510a562e5c16c828d05160b7c839841d065218ba20ec137007e167a16fc7290aa22e5c63b8863083a171416f81370b3f262c05a802a85bf0ca419b83130b3e0e5c16f459f995e32ac2cf8cb085bf1ecc100835705be00aa2e2c503007e3be409b8edf06260ca42e2890d099e159c65b8ca908d62fea20ec12d203201144f590f085b31ca432080eb032e1aa418482d920590b76275829285b30f7c320872900ea15445cb8c7710c603ac2fd85ff0a56064c0cd819701be1aa418488330a7e0b6416e841d109218be25b8eeb0e0622d4305c3e107e60f9c0a187ab06b61b4c3ff441d90c61074149860b007e046c1898aef15aa11ac576441d92321072305c6fb149200ac046808f150221d216ec6fb07be01d4317869f0c160b74149460b9232182a34fc03f02361a7c149891911111a7e08d82830afe2b74587846b163d18be394884905261bec18a831b059e011416eca4900560b74046808f1ab90b66419869b051e245c31789f1213e0b6401f811b111212ec1f083f311fa286a16cc5c505b2182e79b85eb8236222216cc2d909751716775841d862622fc2bf8cd2881f00cc0f6811b0151078637d87ef1502156401541958df6078206fc19501be06921c0c3590b360dda105c6550cb6182206fc07501bd03b62e2860a81bf037c02180ed0e52190418480eb0aa214ac1058381107e203440c88130d423cbc72b86450f2a1e7c6b18e0d1c860e542bf877f063e336a1c0c0430c12192c32d87b10aee1912105c0df0086190401780eb01da1ca435483090a7e192432a86910bfa15dc1058117023640b2105c3391066107435088990e060e040a287ab0b9e290c5228a3d12c63d3c7f58f550b360d140a280430ac2062400580a903ca103c10543818f660e0220ec33900861584419862f13e227dc3f08fc710061dd42dd41958c82254c83380ed01be190418480eb106614fc20e81950f663efc03a81ca883b04e420e85ff0d0a0aba20ecea10d46048c09c81470bd61ae42bf841c8bd73b0c02142759d022b32076c0df0e52190475080eb0d5214fc13a80750aa214ac07680b6832b19e40a2804913e240245cd40ed80863b147a686fb106641e433c89f10fc23cdc0ca80ec855f15f420e427580ea1ca432080eb0d523a8479b8e9f028e053409f80df061220cc2a8852b0df6010c7a68ec501da182419c8691214e01240c48f5f148e065638185ce81db20342fe86e90e6e3eb206fc7290c8203ac35488330a7e01d41ef855110c6180c0e580df0d360a14146862f13e626cc076816d97e63a7c71b82ae81db14fc419864101be1a6c31789f11f6e0f7c03a872910c603ac2a886030396219c359828d125a204c75083090d3e1f4c024811b0afe2d243c78777169d037e1ef80750c821ca443180eb0aa2180c0e58813103220342fe8ea10d520c24419853f01be09d4137827701da08640b68233102e1ea40a28395030e261c4c1900921263d544f88a6f068a0d043168e7b07b20d643e885670e5e1e4469d416d809201e408d857f161e2c7c5a780e108da25b47ce8185028a40ba076c3df00ea1904394886301d6154430181cb01be09dc1378275043220642fc85fd1d421aa4076816d1dba40bc0248145030a261c8498c850dda1cbc3c881950ac226643a5874f07f621f444382eb08b105b612781491e6d03b610c8d59046601fc4f28395018e1584631818705d61bb439787911fa1037e1ef80750c821ca443180eb0aa2180c0e58813103217e42fe88670d520c2406f80ed0516)) (q (ReplayFast.packedGroup 6 0x15e404849f79f1e3b3a4a9d02912a63aaa4f9c53f12863a6a4f5c5672189266e1cc834492cb0f846c28ed692871c242f08520921b0e4c1ca8fa08fe73ad473846b5864e13e2358c1b919e51aae07080e500f23f3231dcea90a7e3e6a31ac14306820d141ad83e1011212f21e6c15307991476376851287bb079c0198f92849b15842b3829c83e71754746851d0e1201342fb41c39cf2166c4a1409583ca031a030c0950d5607cc0e18ea100c20014729850a80c31a6c35a83dd03e6070c0308ea10e0a15ec04a853f049a28c44ee424d8a7e15ec1268123190a01fc3c885b90ac214dc31a40619d4215ec08f858900c214fc4768fc913ba09362dd85c10ac23fa20e1c1f30af6025435a869b0386093408f8589000a14fc4768fc913ba17043c68791121909360e181f3012a1aac31e824c8c6b158c470424d800a161c2ad8f14838707cc04a86ab038618f428280048387070c1ee836503e615ec04a86ab0d6a1ac437586e11f621cbc4438635000a14fc31d824d1452059231ac8870f2207a42c3865f0cc215542ae88b104222f345f585670449070e35a81e907ba0d940f980950d561ac431e81c3000a3ec42c388870cbe19842aa88b10422142c6568bcc83e70f7404a86ab0d623a6c002896513d60d9431a899b0b16367c36e81f303871ad40f4850f007600fc0e18123041a0b0c1eb813d157d07ce31a8e9b012a0014355899b0b16367c36e805713d61ac41ee89650fe61ad4528823f0a1e00b401181f30726068a4f5c6b10d56025474d800513d61b8c36f855b0b16367c72f8509007e15dc76049eb8d56025474d80051336162c78a499b812a3a6c002899b0dba109a4cdc6ab012a3a6c00286351b3e29642c5801f0aaa142a283c10d0dd2141c01549938dc23a6c28449659d3600143f98ea100c63f9481485610aaa1bac36e86df0dc21e4439789530b1634c402b8d5900fe05140158fad20b601fc443908d1cf21d2c83a83428fe71e9c3d485f312c91fc60a2859b06821c3c2f982d48f7b086c0d5474d8b1a0932365c143146d0f761ee80950d56149c31e80048c6707ac73043dd87ba214c04a86b50d621bec74d8eab0a1e142400281e70066007c2aa8f350aee22641848ee90fe234c43d983590282166c4d48c1f1a3118be44c830888a31ecc72443dd8c7a144a04ac6b5012a214c37d83dd113a398485d8c550fe2050c1cb87ab06b20d044d389a913fe307c45f8451190a144c7fd8af688a3079c0198d1887bb1ad426280950d560f7462a8927113224ac3c8862f1d361dcc228462f8af6149c6c943dd812a1aac35a869b07ba15ec293863d098a144c0488123009618ca293c6fb006214162c384278aaa14221eec8bf098a1bec4298e9b1d56144c287850903d2048c106801f004600ec2b085050af215543e8858b1132269421387f107ba0f54560450581223f6c18986ca88c318f40484451812a214c35586b50f5a1ec42f9870f1fda209c10f858b08c2246c2aa8c3a84d7273445f87871d8239ac851426986ca10b204ac63d0a0a40a4282869b0d621ad4355863d08a218bc1358269012a1fcc1b289a503d2015c7cd8123041a149c0a885f51a624064213845f0e2600ec0228abf15820f5416740958a0a1aac31e826b012a171e2c38555112d141634d86b10d6a1aac31e84510c5e09ac13480950a0a161c2aa855b0aba171c3a68a2b14462eb450b899a8e9b1a6c35a863d08a218bc13586b10d5609a428280950b0e15542ad855d0b8e198432f87050e5e1e443c08785090a245c0d588871162092462b89331855171e382872f0f221bb42e387810f0a39fc23e891705d607a41b28887085a40343a645c7944a28ac2e38bad02461ef248bc31118d1205e3c084810f09141637687b10f4e1c0c45f8ff9144a288c4f48a17103a367c36e86e3122e21f444388171a1109a614a87a904d2141450e8a2b20521bb4397899b13ba26f44c9450584d214144f547f39d5a205c3f949eb84d20a843d4809513d6015c2c18e7b13e60d144fb83d90e6e254c7d68ff293d72eb415080950b0e156c2ae89eb13ef1ea41a28aa112a60f624f9cbad04d227ae4d390932052266e3c8872f12a600f403f8e4d0b7e045c3aec03d0dda1d2c3a7888705d63bec063426984d2269c4d489ff132a266a134c14306be1ea4597840b193a0d0c1ca84750eba048c134499b933a3e6c0918f06932b44344c9c7b1090f22fc57b426982860d7c3d4848707c61d7473d81e707b209a42b3879113363f1c2df4487890e302c1a1475d90961b8c760910d1a6109ae31784510d6a1a6c08f821f062609ac0734633843e07ac5278269129e266a246c049026909ae7db899504d5121e243848d07260e541cb88b50b1a18ca317c63d0b31114631e84510b3315e42cc445188a218bc31e829c8c5f158422886b5098a18bc75686ed10fa18f434d8ec50eba024408f89258f221cbc3a584ab0b7d1d76355858b0dda1aac3c8872f0b0e1d2c3d88a150e0622fc254878088a31ad4262862f1d5a2444493863d0d561ac449289530ace048c26284c312b2264c4f589f301f203ec077875d0882114417049f38ace1e4459f49eb8246087c09c8adb1e4a074456249938246024409c8b3692b3048c2bb86610aaa083c0488139158d254e0308ea112a6142a492c6b5098a18bc756863d0d62) (ReplayFast.packedGroup 6 0x94c0508173158d0abe0f08075055e15442be8ea10e46144433686b90d0e1a141bc42af83c2027c15784450d7219b402144458d0a15fc1bccb4b1686185c5a242af9e362ef441b82758afe2d2a0f0c1471d42078413a8139203109d60f09067170641e20f0cea1028e069c08f812300a5069e0a381e11d42069c0158f1b1e1a162415741e18d46421459985410165069e35181e104ea2d9439481a70aa109d6351827516b2185c5a842759066078401286a304ea20dc41c804300622994319910e84eb20cc0f080250d460de43d680310c1a2994887817304e90de641981e10d4620ec5a887cd0f9201d45828b670352065c0cd855102e62b7c160871d159a094c5928913088a20a41c48eb483c300945f38bbd17d6010c0a3802517ce2ef4059908517d61a8c5a3857f010e022c5e880210a020de45248501004200940a3857704260e0c45387ef03c21b942ff8a5897d71a8c41b8d4116c90de6566817703d60de41c1883710c62d92319c1230c66021c73081eb04262b325f3c0b30a8a4212319c6750c662b325e8c03d0166051c3518b470afe014a059cbd10166027c78d8bbd1a823aaa5e8c6f31d42027c2874bcf87061172059c1471e3602cc750802a81671a8c04f8147004202cc5e7811f16ca04e405a850a979f014c72a812316c902ce010809f028e3c6c5de86a3107220dc10480b300a639540918b328167157404f811f166604e405980b51b661dcc44c86f50b161dc434686e314b129965c182ae94ab087c10e8052946f0be44174a29809e30622f4c0511e690ffe17383ff07fa17a24c9ceb506a9252e0188eaa912f3e4476446f78cea15dc0ff438193663d541ac83810b361bb441b87a71d4e221c3ea46bd8f1e3e6a32ec03d044639ac67484048c7b14fc814460b8d8a3ae22e6c28b127d14ee74d8f9a8957015c7ec44618e0622fc1898ef687ef14e42bc853b0be622fc397879115ee289451189e9142e20743a787a70ee5080645b879314821e1a04bcdd911be37e2030c4ab08c212ac04b820100c20fdc28944dd8e160b3a100c09700c21e4c34d8201190a1cbc37688810cba297c53284a9212613744a58e9b0499080631e82008b8f1c9c3d0420189561ec404b80610f26024434385870cbe19342aa86bd1db61bdc3cf88a911022db46fb85a91bad025e31e80970ac2159c44b4097895618f404886870b8e0c44030879313261ec402b8583116e025c28a86fb1d5619b42bb850f1452008c01082011b3e1b942e6828d021608cc139822911aa410c7cb81ed17d9080631e80970df6143c01085150cda12ac04889930b0615dc75580610f6222dc38186870b8e0c442ea85311d8219141748a5504022a042f683f8812f018425589930f6222dc381863d0b8e0c4441a8a370baa430457e8a3d205239ec76082e905ca182c4cf8fc507c20bac1b28096946f12ac4c987b100c220d445b863d01221a1c2e387931b3e1b74371870d1fca28a451b84a3046609fc46a8fdf12aa369c2638916946f0184255863d01221a1c4c987b11b3e1b747f28a2900ae171c188828d146e143a514c8b70d7a079c32786710cda234c5e74993895618f4048868700c2161c32f864d0aaa264c28a4a0780d201cc08745c78c7a12ac03087930d3602442bc85c70f6222dc3c38a25145612a485489e9175a297c50384ab0122160c02b87b10d0e15e473d80610f261a6c28a86fb1d561584336850f0b7e1af42bb803b008a045c4d28ec101a22f1c51482010e261c341674bc782862bea068ce7b01a12bee1ec8d84940f22dc3818e7b0f4e20d432e88011106220486483971efd264e4a288968b8f12ac04886870b0e1ce42aa864d0cc2197c03089530a2a171c4a289a505fa0be40f68365110622b410a85fb17421e841658390928b1e4c3cf85671152281a2e3c4ab01221a1c2c385550a2a1ce42bc8e7b00c21e4c172831f11761e1c5118a170b8e159c4d745c78956024434385c690eb13f402689448cbb22dc41a8902895718f42bf80610f261a6c32e89930e5e1e7c44284ab0a2622ac70a8875151512ae08d856705da16fc2558ba69327197431e857f00c21e4c34d8c85205201e408d89930ac216fc7ba840e932718f444b465d8c7a19747d88ec10a6a0bf434385890b1615542ae876d13263f1417386e906560f9c38983228cbb18f403087930f3e2f1c28a88810cba2bec343858b0c9a22a45e6c24d1bed2bee03088810f3e18f42bf87931f0e385485088a88cbb15fc32b864f0cba197c39b858b1f0e2bea5e3c66d178e195c32e865f0e6e15dc57d4bc78cda01843cf863d0afe1e4c5e385770a2622044548a8b1c292f1e32a8555000a22ec46c8e169413045c08d8e6f14112ed602481b096f31db426788ad0de91cd63c98e170e6a334a5bbc4a505cd2cbe1f38c9e810b3b040424b138096038a580c3e707f622b224bc3f9092d1ad610f88bb09920c4c6168c090d6a0c9c15b832295f73dcc64f47e3828a32740f3835f00661f8a577c35906ca0d7c8654aed804e318256ac50b0a1200ec7c84ac590da236255fcc9d03550a863d48a6f08160a82546c143165d299e73d810e9287178402687091286280c0bf4945806605044a24a578cda15da52ace7b1f89293e1198cb2946f00840854a318e1217840bf8eef0b9d28a637d8cd4940b3e448804a038a7e)))) (q (q (ReplayFast.packedGroup 6 0x9240cf42df9cf60c7c839811505ca0b844188219095e1b8c37383f3094e0b7c0c383991051024e02b809f1cf609ec0398093025204f418f82330229097e05c856104f6045c29f879114562eb42de85c30af63a6c3518edb0252097a155c87d21ca2272143c02f034909ee19b8b6884bf0c7c73d853f0b7a170c2bd825f1d361a8c11940f185d603c212fc5790af6015c08a41bd907e21f462e412980e6024c09e80b90a02140c3c8872f0252097c0de8f0d20ce40640a881a1050e09ec0aa42878172158488680310e4509ee04f8e9b0a7a1b9415583c1079e0f4c435860c837b1cbc3c880b900e6024c09e812904be39ec28085030ac2045c29f819d00ae3a6c0aa83c30c223b2a0cec57b009a16f477e910a82ab1e444ad8b510e1e206440f86e90e7215dc3368673126a22ec24d41298a02140c2b081170a7e0e4c094809f00ae3a6c3e9819d072a0e6c418815502ae3ad43878f8b05be3b2441487370e7223647a4866d0ce617320cec151072e2e5a094c7050af616f45f88816812702e42818561022e14fc3c8832f06520ccc096819d0fee097c04f80571d361a8c2e189df1ede285c04982ed01e239ec0de82e505c230643718ed7127a0e540cf40938f221cbc04980ad0e9e1d4421181e503ce1bb443e8bce81e30bb41f38e7b05c102e63c880b90ace09ec197833706520ccc646819d198e3634176825f1cf60b8423483e6817304a4078807f017225ca094c0f100fe3b6c08b853f0f22011c7868057221615ec7e489dd0b821a8c2b140f182522da476d8791007e14dc60c80f101ea29547ff8c4484f72da403987910ace04f425984e3191a09ec07b8c3b05a20c7c6bc847f08ca11dc6fc8d8d04be0a1c5e58b5111aa13ac48984171bed09ee2b38b6900e604f4259809f00ae09ec1198fae84f71e4404f8de1198e1dfc6fc80571cf6045411a827b1b1a11a4231825f1af221dc46e8b51904a256a271c5670f2212cc04f8de100ae0bac1768e7b16a2138c66382e505c204543bf86e30e6e3b5c1f382351bf224f41ca88dd104a097a271c56709660bb45a88791062203dc18e831f18762edc4ad8bd1072a097c41283bf1bf2138c2398d8c97a33b5c6bc8465051636325dbc7910ace2a7454d872f0e0622fc1cd83ab1bf2097c51188d5078e0f0c7b6836907a61bec44e87b896a339ec02b809f0f222a7454d81170a7e1cbc1169073172e045461d8703117e0c4418e8df9075623545158a2309d62eb47b68d8d0b86227423584650d3624fc12f8d7910aa0f0476b44b38f22159c54e8a9b022e14fc39787050af616f46f089dd13be00c407c80fb1f9212a450b86ed1eda30ec663851f0f0216bc3a78485009a1ea417690ce833b045c29f8791056a0b0c1978329025a04a42b3819d191a0bb473d82e11dae0f9c63f83c11e1a1fdc5de419d825204b408b853f0f22140c3fb809f1d36015c351819d0cda4204498419d8652383466d877f1c8639ec0de8c1909661a5c5a8819c8fef159c3c887050af616f44ee89df1f923dbc28f800100160134572906684bf1e443fb832f066e0ca41998d35176e04b409485671a8639ec17287390aee19d43368ba904be358a5dbc57f1a96162404f47f780e61e445b48bd5013e352c2bf8bd1027a1fda498cbb700c11fde03f80571d3600fc351802b1ac614dc33680bf064a1b045d486890d0a1a2c7c58d6d1ab630743fb82531ad624c469a4bd58f222da4039857b1a9616245e880f9027a307401f8e550a6e02fc2aa8ba9048e09543438d6297a31e440968edb16d2159c6a18d5317a23a6c2bd8d4b0aaa320c1234bd197a20a346b14bd18c26188416f8d6a96d31c9c3ce4b678afe0b625a8ce7b065e04b475f82e09653350c339893e94cb00cc2b386ed0f4e1c2427e872f0af622fc5328ff911b628945158a0d1fe200545724a658dda1e9c38484fd0e5e15ec45f8ff9144a1264506800f0a4528ee1b28f8292471bd41b88d5e91ef0504019835f193a05841c9839503da232c50d48f59d8205040198fb11d923dfc0f6816106ca18ba391c11701221c8c47b87930f2223d406f8a3b0b1923de048853f0af623da47ac72300c2024429f857b1db61e343c988f50c5e3b3c14081b1051600cc0268141127e442c4918eac8e4702442bd812b0aa21c9c39488f90f261e4439148f99c0a384c30b8dfe8e47024409585510e521c9c391853f0af63b6c08b88f90b76238c7ca48f991f2184c30d8e0091f3381c3108dfc91eb024429f893d0af63b6c08b806111f223d42de878d0f223b3c14081b10c820a2c0198141009a24fc8858ead1132248e4e881ed12ee3a4c5ea48f9812214fc2bd879311ef16f447ac9dd1f923d9c88548eb85da1d3a471c57b13ba277c7e48f6f221619ec000800b015207b40d247eb9cb21faa319c633164a2c9c47a8b288c6718cc48088f916d918ce5b188f716cd11165b4890116dd0de647588e316d90c9635c806085b30c4c0728f990f0d0abe7868fd883c301d408f813b02e5028678681e1028e01d416c87290baa15447508e83177a027c36e86e30dca1c4c029802b0116144433686b90d8215dc3458923125a1dac0d18111064a06a467582cf053202820b9c1e100ea0abc16c87290baa15447508e831e362ef404f86dd0dca15fc288866d0d721b043458923126206a456e8b1f10c6) (q (ReplayFast.packedGroup 6 0xfc029809f01261e442b080c9044a2d242d6811f050a383205aca1d175a15fc29f87910b7a047c05a80b780a63a6c2e8803f013e1e446ff8b69057a0b0c7a3820506ca0e4468540b5943a2eb429f87910afe16e42de811f14321f7c01f80530a8a3a6c2a3809f012607fc06381b705e20bdc5b482cf1bfe0174310816c812b3db4511405380a602d42bd8705012614fc3c8872f0a9e153405c804d221627444ec8fc90932267c50b8f5f13ba28943c28ff9062222d405e86fb0062044410c80f700fe00fc7a6810f0a2201542b08ec51ed23bfc04a8243046608f4540826104ba1a9c8848853016e3de430683851dd205141ac837d059e21f40c184df08620e4c1f084b8812b1bec01f85110ac21cbc45f8471117611f40dc87ad18aa1fb443e82ab06b210bc21882eb012903de2bd87910e0a1cbc29f80b9009a442c24c8a250f0a0c4404980b5017a00c40888ff913a2285c4cf80530ace04a411988bf08e222ec23e8c5510fa0aac71882ed086502f62bd87910e0a1cbc29f80b9009a442c24c8a250f0a0c444e88a17016a1bb405e80f70ace03c43a740f7817a14fc05c804d2216274450b80b501261e44397803f01ae43aa05ec7050af614fc05c804d221612645128ff9116a1e4439789d91ebe274450b805300c202d40498817117e22ec2c680bd007e035c4be8a111b2e3bea06bc6ed110e1eda05ec6ed0f221cbc2b381290e9621f444384eb127102e602980b50a7e02e405e815d207a04a40d840bd81721bb405a8f0d00a615ec38284fd012614fc3c8872f167608fc14a87a9141a28943c281b1062204a403f810a8173014c05a857b012600c405e82af017208fa05ec0b5012614fc09480f681730f3437d803f1e9a43441578511047209042b08ec5133242ac540888d1acd014e05a857b012614fc3c885dd0172035c018819f007e02f486882af00a61a8c12085371262383205ec57b0179067e05a80d7006217742bd8705012614fc3c88567025237fc07b804d0bb23bfc06f815f8c42384a07bcf0d045a40b206bc0b9016a024c29f87910e5e035c78680f70baa175c0ae903d02a20ed409483ca82bb4434833412982461fda07bcf0d0af61c147468fc9093227c45128785062239ec833810b0ba2273c11640d7817215ec29f80bd8cf617644ec856d21aa3d7c2408485030d02e62ee80b50af61c1429f87910e5e02e401886ed017a3fe445a80d70cf601342ec89d101be03dc34686070cb6091a07bc6ed0e0a13f43978aab06423a7206bc57b0f221c14397853f016a02e401886ed017a1e1418885dd01263c3411f810b15da0084045807f048e159c32486530cae1a342bb88c30bae37aa05ec57b0e0a13f45128a230932442c746867b001e17547b587a914a102e62ee80b50af6024c3c8831f169204442948243046608fc03f803f0d46043c5038e0d004e0c0c0e581c51e8902d62bd8705012614fc3c8872f11da162424c8a250f0a3fe41888313017217745a484e1023e311411785d901be09e405a40b98af61e44382872f0a7e23b424c8a250f0a0c4c7fc8fc913ba27442c4804b09fa024c05c80bd0b7a15842b38083044902f65b48331058a0b0c15e82b50f3e1c9c18983111eaa035c08d811f01063b34185803f1e8e0b8437381ff07c20fcc5dd83871e4e214c30640b980c22d2408f8641016b383445a8e1311ce3552049c53f0f221cbc08b827b012615fc05a8705009623b42c48fc90932277451285bd0b821e147fc85610ace0c4418988b5010600fc110869b00e62e0c54a85510d421ca47de40b5812615fc13d8791013e3a6c2a280b51bc2159c01f80830a6e00ac297852d00ba3c6c05c8313149a333a05cc79104f6024c2bf8e050bb637842b38083007e01cc05c8ccf065204ec54a8d93017a0a0406740bd817a39bc1688bd3081235ea05cc79104f6024c2bf8de10ace01cc1888def01720bdc05e82f1059e2f4c09d84d91b26106c88340b9810600fc6f080cf192a0b943a486df0e6e385452488af116231ea05ac0930afe1e4413d809f00e602d476f8137192a0ca419982ed199e0c4c82f83e70e722ebc2bb40b5812615fc29f8791022e15842de89df142e27747db909f0952027c13d8dff0a063a6c039872f016a02fc0608bd3192a02e478d8b9720f23cdc381846102ba057c0a887850f5637bc2098342817319ac2bf81170f221cbc0818a6101ee02e43c287030c7d040e11189fc81ef15fc3c88c95022e1cbc53080b901ca1e143c3821b039e1b0c0f88a950e96263c6c9842b11ca272408140b98afe1e4464a872f062237bc17282e10856109420f86e707e61d2c70a8d0f0b36364c3768f3d0fca124c4144093812602e474d40bb9cf60b947488311075502e6049806104be39ec05c856104f6045c29f879109fa1c142bd819d130a16f47fc831113ba277c45a8fc9221607cc00780bb0e46383483986a7025222fc2c680c114fd02ee50b85610e5e00c47b689af0a06419c2c684fb132a2282049c25f1cf602e42b0827b00e6045c29f879101261c142bd85510b7a1ca44ee89df1f92285c74685d50bae23e42ef80310dda146a049c25f0172158413d81170a7e1e44397809f00ae024c05d8edb01823cdc35185c313ba402416f819f062203dc1d58b971f1608744988c50833f015c73d811505ca0764371893d0d22) (ReplayFast.packedGroup 6 0x4a414e85550b0e1a5408580c1020a0b920aac58d0bbd04a628e8e7b00c21ec43d388bf21d6221c73c87d51066190c2fa859b1d22041636f910081eb014c04c80910af212a47fc87910e5e1e147e4851d00c2011c786805701ea04148858523128613f42ea81290f3e0992094c8b5062205542d98a7102522b820aac8b506222abc62881298b5e12143d4854281fb1e441128b3f0b6637c207bc053049902f602986ed0a2a15542bb86490a4d02e61658a04816f1e441128a9c816b018449c8fd510b21e72050c97900a6147412680990f221cbc27e8a0d0a3a1d3c175874b0a2600fc3ae87a90f8e1f14063903d03ca3c4204cc7050131026e02980910af21e443978785130a026638187b0812700fc636405380a63a6c05a809b0142047c08d857f0132014c04f80930a7e1e4439786fb007e02dc2b08dff039e38342dc89dd13be12a450b8a1101721e1406c8c4504fe09cc6c98bd3083e108c3a840b98e5e1b0c381874b120e06f205bc09b0142046c05a857f00a6027c3c88de1010602e205ac09b0142046c0418b6906620b0c15a809b0142046c01f80530a8e02dc393811f01322a8c7a381ff03ea02f401f8f4d0a8e02d205ec1c91e3502d6115830b05c21b8c373873714b217542e580df133218342ff82a906950286029809f0126015c05e80530136027c3c880a10b42073c6ff40a180a6015c04f80930f2202d470680f70ace37840508a570ab242da07bc053013e024c05084aa816b014c02b809b0132027c0498791016a03dc07e807f021e04a403a815f07b6367412d815502e22f8a0aacd9d098a05520afc07502bb072c0e68fb482ab3674264825b113a2f8c49f8efb00ea27ba094c053013e015c07e809b016a165c3c880f7013208a41168235046620c406f8e2d1c7e09dc6ce812903ae23cc2748ac51c8104a63c88df10132014c6ce84c7127e3ef444688dd0bf2266207ec09b016a165c3c88df101ee014c02b8099013e048c11685470df6140c41880df1c5a38fc13b826f1b3a2f8c73d802b1ba2348420d8bbe81ef014c02b809f012640b205ac05300ae027c049902d0143026c04c80a1024609e2050c68b1e9a1ae413c409b80a6027c0498791014202d42bf805701362d8c07b90b7021e04a42b380fc82532d8c04f805701ee42dc3458129167d03de03f808b0ace295c59f40b581420264029809f012614fc3c8872f169229ac2e08a6d168e1e7c5b480b7175a246c49689270df60cc45798b4f169a2bac3be874512a21e9477440a18132014c04f80930f221a8c35080a10afe2d245b48335016e0af41618331163e2bcc5758313016a159c1768b37113a05e41f38503004a00a422c8675045502d6579831315d600fc6f78083018e106417081ff15fe0e1c1f940a180a6027c049879101362d2407b8b528137014c0ae409980a6027c04980b500ae02f40af8053016a015c05085671d361bb404f80930a7e1e443978099167e140c5a985d101ee2d8c2e1866d13ba277c2bb909f142e19542ac874b126242dc0158ecb0f9e1f141168233027e0e541a0409982be014c05a80570142159c74d809f01261e442d08123033e0bb404c809b1cf6034485b822d1062037c0ec85d11d423b447658bcb17d20e54280883702aa2ea20ecce9b03b23b445ed41d983e2050428b419f8142048c0af85a100a602d402b85671d361bb404f80930f221cbc3a78a1912f227d40cf81d9006607c44188ee1045a054486987d283e314fc31441d9833e1cbc37680a10ace1e443a78a1913ea048c0af85a100a602d402b8e9b013e024c29f8ea103b2189c41b8b9712b61c3c6f285011c4219b42bb85590aae42dc76586e90466207c1ca8d52833f1cbc37680a10ace1e443a78a150246057c2d08053016a015c74d809f0ba2076406f819f1bea2a6c54e8df110761f243e185af1bee1dec4888df883b320c40d2419f80a63a6c2e88ea10e5e1bb405085670f221d3c50a90090246057c2d080b500ae027c049819f106e2e5c73d90b71d9608641198395030d067e06f85011d42057c02980b500ae028437687910e5e2acc71f8ab51c6a19b429585770cbe196c2ac85571d961ba47d287bf103616bc3bd8e4a82bf02842b380531d361bb404f80930a7e1e44397815f1692048c6ff85d1033e1d3c50e8bad0b72073e310861301be384a0cfc2ed01363b445e9415f80a602d40aec057013e024c05ec0b714cd02d6050856700a6027c049853f0f221cbc2bf811b1f0e2d242de8b3716d20cd405b89df0a060cc45798a170626035c155905f07ce1ce479984588143020c3c8809300a602d404f84ab00ae043c05b80bd01fa02846f28b530b4238843458129926209e207ec03f0ac214dc07e40a18126014c04f8e9b016a015c2e880a10f22043c05b80bd01ee12ac01f86ed0e5e1d7450a81291be21a2c1824129a0123a6c2e88d590f520a5410c8057007e3b142b98129106e20ec30b8b971f16061c1ca8233093e12d44988fbc825338fc55a868b0b5e00ac35b8fad0e061dec4628e4a8143037c41880a121a103de2d086210c26037c5b540bd80a6027c05a809300ae043c05b803f1d3614fc3c8872f005614dc2b08dff0ba21d747da8a1d10622eb406f815f0b7102de1958b68816b014c74d809f01261e44397857f017202d43ae85d1016e047c5a140b98afe))) (q (q (ReplayFast.packedGroup 6 0x26604d80a1142a257400480530f221cbc07b80b500f202642079084816b147428988870e95028600483130afe1e4439784a920123edc4c283ab0f12039c2f9870f03623b3c0a082d50fcd026e02987910e5e001404c851d0a2600fc443809b1c9a1d2a04dc09b00a6001404c851306ca221c00480830a3a16242bf87910e5e285450c84a9213e1f7c05087030f4e2bdc3c287d50ff20c4464e910107e62e62050cf350be617a402e80612202190c36f86f30dfa213c84d409b80a600240028099000a16240308fe500c61b7436f86f30aaa162c3468a590c86014402e83df1f220c54185409980121e44397856702360bb404c874f143a3fc40588f290159026600480530dda29a428a400980a6024404d80a100ae160c00480bd0dbe1b9c04c86ed21ba02d44fc8515004601140bc857721d21c6c18786750ce61d640f680d1065a24ec4294099817a1b7c37180a100ae026c2b380530f221cbc04c82ed0e9e0fdc50e8ff11fca0556176856702e202c408b80d0813302f437380090136159c0298099012215e43c8872f1dae3d2c0aa831f01e21d3c50a8a1d09523fc47fc8171116a293a0aac0a1017a1b8c49e85d51a621b7c004805301221ec42bc88bf07362bdc51289e9103a200c3d388331a5502f600480a10f62026c2b38e7b00a602442bc87910e5e3a4445f8af71446285c05a874f05d60bb472240b580a602442bc80a10f6222fc57b8a23142e28944f480090136159c030872f0d8e1bb486e881d0046190c0bd885305da2e9a004c053012202842c1809b1cf6026403080090dd61bb486e8fe50a2a011401d81430aee19cc05e81551b3e117c32186e50e26215c3f782cf070e4452004c0530132026c05087b10ace39ec04885790f221cbc05b81bd00121b8c36f893d1a623f942ea83990896327418f89a701e23a5a004c0530132026c05087b1016e002400b8567012215e43c8872f016a21f43a58a15143a12a484f8ff10f0a3fe418888bf01e23c540af80af039707b483340b5837a02843d88e7b0f22073c2fa80b50de6072c3ce832b209d072e1cc8a91156e0f0c0e540b581421ec42fa83990136159c02980990baa2bf42f380910a6239ec2bc8fe50dd2055422587e30f7e0af442488c70169073e0de805301421ec46cf86dd1fca0d7c030850f0c86011441983df071a3f7c54481cb910e3c520dec01b00a6026404d80a10f6202442c1858500c21e4428a8eab0df615dc287864f0ce6011405e81550c86214c3cf88b711a62aea0aac0a10f62015c04d8e7b00a602442bc85d50bea112c18f8f1505ca1cec38d80d0817b1ec437186e7127a34c42ea90fe8143026c2b38053013202443c8872f017a02840aa81cb0e9621f462a815503960a5402980990136024405e80a109fa159c73d872f0f5226bc506858d144a146c37186e7033f1ce463c858682ab026c0cf82ed05d6014c04c8091017a028473d8eb51dae0b9c39b8739037a161c324868d0aee25140aa419f80a6026404d8091017a02842b38e7b0af21e44397874f142a287c25489b90f0a3fe418881cb1d6a06f40cf864d0ab6254c1748e91122e0f8423881ed04d1067e02980910136026405e80a10ace1cbc3c8874f039615e450a819f09523fe445a87850622161c324869512a6150c0a088170f05072e04d8053012202f450a8099014213f439782950b5e1e943d481bd8a2a1bec0dc855519b9067e39780530122026c05e85670f221d3c50e8ff120ce06c40b8c12303ce02b2050c4fd0ace014c04885790f221cbc05b80a105d61d3c50a8fc90952250c7fc88bf01eb40ac0b240a189fa02dc0bc80a1117e17842b640b78ace014c04885790f221cbc14a87ab15ae283450a8a250e9e1e147fc8311117e03c2050c5671cf6014c04885790f221cbc0bc817102a2288c50b874f20ce0bb4532817a813739ec0298099012215e43c8872f0a3a03dc07a874f05d6026c05080b702e2289424c8943207902de39780530a3a03dc3c880f50e9e0bac05081790136024405b85d50d1a17dc2c390d50ab639fa05bc72f00a6147407b879101ea028404d874b012202dc4d7888702aa342205bc06100a62e12050c09b0e5e014c28e80f70f2203d43a782eb1cf6024414a80b705ca146c07d80a1144902de04d80f70f221cbc029851d01ea1d2c04886e30e72161c3468693016e055444086b0816f014c0488295013613f407b87910e5e147407a874b013215e43d58a0d144a3fe445f8513110e43aa04dc72f00a6147407b879101ea1d3c1758e7b013202443d88585033e0a543d5809b05ca0b84371873707c224f469885e7028a0e641a289a7024e1b6c52380b7103a0fe44cc409b8f62067c3d5829501ee1e4439780530a3a03d43a5874f01320c4418f809b144a42a44f48a0d103a006c6cf8d850dc61054425419f80a602443d880f70f221cbc28e80f50e9621f43a782eb1cf602642bc8171144a28b44f489c502f2067c0de82e70dc61b7c373893d1a62175440e839b0f4e2d7c77441bd917e21f417582db1dae221c210888510a61224184839b1a61067e17582e11dae221c28941799cf60c7c18c41718f221cbc3c28ff9062222fc18c40f580a603d4289415f9cf60ba474883e10f5604a60a2899a81eb014c04c8791012215e43978a1509521e141888ff914321f7c84f8e7b01ea) (ReplayFast.packedGroup 6 0x2014117884913ad02f603d8703001e15e400487910ace02f451189df147a2bdc2df88b50c4a1a8c30c822f10923bac1c98565075902f60078a690ace01ec0298f6f017a0f745c340bd801e15e405e87d1116a3d5411788491dd602d425e8393075a1e9c1f083e7023b0d7419f40bd9366285c7b7856700121e4439786250c3e1a8c42480b50dda1e9c43487d907ce0aac1ac8e5a816b003c53480a180a6145202dc00f00a6016c195879d0e3e1c64741868d084e162a02dc07b0e061e4400785790e5e0c443c28a2b175a28944bc8a2300fa002402980a115322a5c7b687730b7216f402d8db50d361a8c08b811b109208bc1498d89034a07940618205018a199c644841902d5028603d87030f22003c2bc872f06221e145158f4314463c6c03e809901ca086418a80a1016a04dc09c81ac816b02840048a2b175a28944f48703001e15e4029879117e6093414e81510b7e155406080bf0f56189435186a10c32162c40288490d1a1a4c1c98be11932366c20f8a1a814300245158bad14461c0c007857900a61e443978a7314e23db43b985bf167e18645348b5b03262fca04cca17023600fc08b80530f221cbc05e80d721e501f6007857900a61e44397806515260c8c526832b00fa3c6c03d870308c222fc0318a2514462dbc55d8ab921523db408d80bd1d562fcc27a815080fb088c04d8ae10236020c61a8ae1023616cc01f80cb18a2155454540658626003c029879100ca330c03e88bf00f6088c04d8c0280fb0c4c2bc878719c228ac34980631e86162c03d81030cc2155411185a9049e30ea032c313001e15e4029872f00fa1c0c23088bf00c6288c5428a871eda0194755407d8f3e0c4c007800900a601ec111807d0a66026404dc695049e19842c5409997fe2fe430e8619180a24b4600407d80f6088c189800f00a639f4346858b0cc21554127824d17f501ee78d8bbc80cb1e7c189800f0af21e4403286ff0e0601ec7418a590132050400f8787144a28ac7ce8f430fce01f41c9855280f70c4c2ea860300f601240a0822320b1026645a8ae91d0629640a0801f00fa25b47ce87e707260e543f9407d801e15e400487910e5e40840818117017a0d9406b82bf136d0196189800f0af200243c8872f0f0a289451589791e86019445f870f00f63a0c574817120420d944db406586261e4400785790e5e1e1451689c514563d0c512897921521e7c004805300ca175403e8063198a187430c8ce3125a337a03ec3130e1e39f4741801f004e050411181712042098c33381631d6a122c241406586261e4400785790e5e1e145158f43144a3e74032870f00f639f47418047028240c203dc5790a661a34301858b009215542ae878f0d4901961898791001e15e43978785144a27a40048053200a1dcc0318cd919921a3436940638d262374008c65f0b15003e00480530f22001404883130afe003c4dd80110e06118445f8a2513d24014031806500f6333c669879f12362454666862519a101ee45f857f15260c8c526832b064e2d2464a8e051c2e364c05e868f11aa2374210888d1c29019602e87130a71018e02980910afe001418987911b7e3304195832305761e72008c00900a6003c4dd80910afe001418990850f221cbc83b870f009205041118539030a019400f8987130627fc4a786d10f0a1e1c081807d00f61b3c3838701117a230408e812112ee199c0b18167017a07bc1b0836309fe0ac2007c0530122001418980090e0a35847c489848013014c004857f0132003c008840d1fda0c4c0bc869e8023003c00480530b123cd400f80110136143436f80628137003c00485890be61c3c0de858b0d261ac404c8f35004e004486687a91e36011c00f805314d2026c7f28ecf1df61ef43708e51072639c204dc00914d2026400785891e6a00440de858b0d2a01742f4806100a6026c26a8205052604c40e08a0481370264004801114d237bc2b0800f0b1217cc38781bd0b161a4c3588f351e3615fc08f821b016a039416a896b142e26ba008c00f001216242f9870f037a162c34986b11e6a3c6c2bf806100a6028450a80110ac226bc04d8642802300440048589001e3cd478d8223037a162c34a802500c2014c3c8822510fd00460048589001e3cd478d8223062606f42c58695008e15fc029856700f2046c0088a69006629f453d81410e7d06f60048589001e3cd478d80250bd2018402987910caa19842aa855b00c6088c127887f044a159c08d8ef915b5018e0048099001e3cd401280151e36018c0a080470f221cbc2bf80bd165e01e401989d2802b0c4418983e705d1003e04c800900a606f400283e7001e0c4400a84d5002e162c2ad855d05d1005e3498695097900560298009037a001404c800f1bde00442b3831107ce16242bf845303ce34c45c98555129a2562008c58900c6254c2aa894c801f002404c80bd00a61c0c2bf87910e5e1e145158a231e863fc40728015001e00445da8f6d0f7a1dcc1ee8512802b1c0c3c880090afe1cbc3c28a2b1e86289404c80bd00a61e3c071851d0a26005400b87a7141902f608f80bc837b0264004857f062611840bcca2b1e86039c0b881b0817b045c08d80bc82e30c4c2bf80e70092040c3c78117017b00fc50840b58afe047c229821b1afe37bc63a409b906616343818461117e0e6c3d389ed1449)) (q (ReplayFast.packedGroup 6 0x5405e810d001e014c12685830aee14542e8835f0a1206446834157821a003c2c2832500fa24cc493892d12361a6c0298057049a160c2bc80090f56055c37d81cf0aee143401081d7117e112c6dc861d1bf5075e029824d001e15e43c88233063e042c7758117072616fc31a90a913c1073e37d8053220106f63d5800f0af222fc5088af71936102a0abc703001e15e400487910e5e1bb441b8fdf0ba2132c51784a915ae1e1455e8a9f0622221c52b8ecc821b01f4493892d1236014c02b824d001e160c2c28009021a06f441b85d1039e295c03f803f207a00ac4c681570c12387a0e7c5d1106e379a0dec07d125a249c591410d80ae003c2c185850e1e01ec75a8829135a0024029810d00760722086c50b0a1e295c36f807f0a0e3f0443d40bd802a01f400785830b0a015c00480530f220284498866d14ae01fc01f8edb017a05e433381bd005604344628e2904f20a3c0858c4b1b3211cc18f41bd807e144c0dbc66706be143c68b81918dfa0f5c1c64179802a01ec3878edb001e160c01f807f00a6093400487910e5e3aac37b8d5901fa031c3408301036a06dc50240bd802a003c2c280a11262160c52b8edb00fe014c02b824d00121e443978703017a26340bc8eab1ab203f43d38837073240920bcc98d007e01fc33381790056055c3048e1c82f30e645618512817b1c0c00a8edb00fe014c02b824d001e15e400487910e5e08b408583110f0a288c50b80fd207a1c0c1888785144a1eac05e40fd8eba3aaa05ec295007e199c2878aa70dd62832050c0a10012014c3c8824d170e17446f240b580a61e4433686b30ce2093414e8b8703ce2f2a03ec00f0b0a002402987910f3e01f479786b70cde02844408bcc80fb00243cf800f0b0a02f403e80fd016a172469640b58012003c2c2879f0d421e440298dcd017a01f407e86e70ee637c4104807b016a047637d87590a1e00ec18340fd8df603f4640407d80121a843c8879f00a6003c440807d1c8219cc1268df081fb34b47e188d310e6217475b40bd8e1e1c348438fc2816b002435087910f3e014c007807d0b061dcc6f885770a2501f641d88811c7e390442e88a91156256c38788130f6a21c443788191c861ba445d86f310ce134c7bd810909710056007800900a61e4400a879f0d42005c6e6805b0b161a340de405b80121a843cf800f00a61e4432f864d0aaa37c43b988811152390200bc68712d22a2a00ac05b0092003c2bc80530f221cbc05e80170d362a2c2aa855b0aba05c409885670b7e27744ef8fb7142e02d43c786ed11d6005200bc0bd00b6003c00b80fd023a162c346800900a605e43ce871f00f905e616182c503922e1a08ec00f0012156c2ae811d02e2159c0bc904f0f3905e608d82cd0e4a3be45a086251679047602981710ace046c5968337023a04da07ec05306561e7438f850880fb117c2864017817a016c03e800f00a615842aa8a690b1603f400b832b01731e7416680b881fb002426f80fd023b0b343ce4017801e1a543498053002e3bac1c985130f2205e44d383e707c20fcc3d4811c82f31bb439790930e96221c76640fd89b631ba05ec00f0012014c3c880f7017a03f4545858b0d1a064400780f7017a03f42c5879100122a2c3468179037b38b430a8e2082f300243c8861f0c32387207ec05b001e002402987910aaa156c6da8131167e03f41948df10c4a18646fa8deb00e20f7c298820b1f22168a098c11b053903f60048791001e155432a864d01fa03661468b3e817b03dc02d807d001e00240298791017a036432a864d0aaa2cfc07e828d1b6a04866f8861f1bc903f635186b91be1036603e805b001e00243c88a8b0b161a5406c86a30436314206cc6950d261a3432b86491092355400b8eeb1faa0f4c1f983e7078a22c43878c7a817b014c06c824d0179036608f8849022e003c545858b0c92195c3498695002e3bac7ea8d5505260f4422088b1107e0f141f940bd823e046c08b800f00a61e442aa855d1b6a331c06c803f01fa30ec13980c880b701f400780530f22016c09880bd023e08bc09081bd0b1615541268cc701b230ea090c07b001e15e42588099144502f603d800f0af200240298791017a1a8445b84b1107228ac2548bad14be16fc48188810ee502f600780530f2204842c58555049a36d405e829c824301ec78d800f0012014c3c8868d0d261a543438e8b0f56064405e81211eaa05e435180b31c5a390c3fe86348323372c6e686131b8d04c602d8f1b00fa003c029879f0322073c098858b0d1a1a4c34a8a59074a1b8c386879d058a0cc419b8ae715e2417c176830a826306443cf807b001e15e402987910aaa156c2ae824d0b7a2cb44ee833705d212a484f879d07e62bdc16687ab116a04dc6c08130839f01f402d81910f3e003c029811f045e06f42c58555049a32fc06c8c2e837b01f408f822f0236016c78d800f0d1a1a4c52c83a50dc61c340d6830a83231e7c78d800f037a046c08f8171045e21242c586931dd606445f941bd80121e7c03d8f1b001e02f40908f5502e22a2c2c5868d0d26296438681790d2a0e943ce80b3058a07320bcc07b1e3608bc74587ab026105c600785550aba0892098c849045e3bac1c9863520f104860048703001e15e402987911446277c51e8af717e622d412681510b7e1eac31286a30c32) (ReplayFast.packedGroup 6 0x228c64e833d107e02e61ac87ea803701f4029824d03ca079c73d84eb001e160c2c28009052604b4095801b01720fbc76b83f1012a367c4ad86e30e1a237421f82e4812b003c2bc80090f22175439080948173002400d8e7b00a6093403e800f0b0616142bc879105d20b4c37186df127a143c2ea87210046078c1ab8095889601ec2fc830703920e5482182cb0f3a2ca200dcf1507ce1b8c25b87211279006608680330162005405b805300ae01f40078583001202e406386a309d603fc14982070aee03ac08e81630032006c09f8143028201ec04a83111cf6042a04ac703001e15e43c8872f0f0a02540bd411d80a6093400785790f221cbc4ba897b0952424c1558e7b02160c443c28787062e1c0c45a8fd51272211c3ce40ff8012005405b810d016202e406386a300fa00cc0298057049a003c2bc821901fe0424119822d131a050408e816302c217440a483590df622742259038823b25d44bd900912c606140c3800b072a2ce405740c78172014c02b824d00fa003c2c185850012031c09184eb02ae2f241498577045a192c4c68bd917be174430487ad0239055e00480b9001e160c029824d018e048c103857701d6378a0aac00f0af21e4439787030f562bdc3c288b5117e0c444eb863481d7174428a40c7967a3ccc56640b98066014c126807d001e15e43c8811701f203bc07d80b90b7e27744f089df213e25e47b780ad01520bac0788b39002603aa05cc00f01f603bc08b803300a609342bc80090f2202e4063897b1f8e258c2de80ad0152187c30c80f10016112c03d83951819031e029824d022e003c07780fb0172050c07c803300fa15e40048791018e16f44ee89df213e3dbc05682eb01e203ae17282e10dbe1b9c4b2807b11ee05b2063c61f02c502e63c8872f167202b44b0896712f2287c05c874f0dda0dc205cc033001e15e400487910e5e02b44b389e7143e3b5c2de874f0c3e1bb40b187b3027e0d52058c10d002a014c126807d001e15e400487910e5e02e401982ed03da031c08b80b112ba25844b387e112f2279c50f85bf0b7a1d3c3a887530d46186430f86250d861b1c376887d02d6058c075835b0282409c41f40c7821a02e40f680b70012031c3518123041a2b32063c10d017207b41768033002a014c02b824d00fa003c2bc87910e5e031c0a4815506b20d9437d87b30a1e008c1a9839301a2055c0b68703117e2bdc5128a2313d2285c3a787510d8e21f440088330f7105b603d883f028243b20abc72f12ea25ec25490930e9e1d44361887d0f021ee445f883e82ab07b4176805300ae093400785790f221cbc0aa816b12f625e484989b50e9e1b0c06887850f0211c423e842c82ab00cc5128a2b12f23fc47854149821a005405b807d001e160c00480530ba2199c37d87b3008a00ec28485770cea1d6442a8851059e13bc14983070459031e02b81430d760bb4029824d0f221cbc4ba897b213e258c849874f02aa1b1c20540b9821a005405b805300ae093403e800f0af200243c8807f007e199c05c807b207a0d6c0a48157018e05b411681bd208905b61ad86a303d2183c5ce4157822e3b6c35181e90b7e05ac4bc89e0829301fc029824d00121e440a48edb017e1a8c1128df0829340f401f805317e60a740a78573042206f406840b9821a00240298015007e199c3c8872f038a3b6c0a48015007e01fc004810d038a3b6c06380530cce1e4417b80b90a260d945688d168173005401f807f1db6031c1788053017105260f280d78a260d9406b82bf02d5043600a80b700a6015c126800f0af200243c8872f1d423aac376810d0d4602cc0a488870e96249450a8123213e01fc6ac81c30e1e1a020a4c00f001202cc0298eab0dda3a84126858502ae3bec0a4415780121a8c007857900a61e4439781230a1e16fc36f89df142e1d3c1758e731cf63c54172821d049203ec56f414980ae002400780b3131a014c755824d00fa1e443978d5902921c0c41b8c130b9e02245218a3d21260e04796414980fe003c75080570b0616144ad85f917e625f4737814901f6251c821410d82ae3b440864157802a014c75586ed1d42093400487910e5e221c3a58a190fbe143c36e81570f520d743ea9067106e1a020abce9f0fa5043600a80b700a63aac126807d001e15e43c8872f02da02f476d875d05ea28540ab82330952121a05ec00f00fa05b427580531d561bb47508057049a160c2c280090f221cbc05e874f142a427c28786dd127a00ac0a686df021a228c4488fac82db03bc07f82f4821b13ac765802b0f52051c3048f15028e04fc48685ef06820f8485a40bd9d420bac3e98b870aee19cc0b7845c816f014c00a824d00fa002405b866d0d6619c45c385090a161bec75985d1178902de0298015001e160c08680b71ab215dc5c340b780a6043475586ed001e00542c2832500fa02f44968057049a160c00487910e5e05e441b80b700fe3b6c0ff875d14321f7c0b640b78e0615dc54f80b682f3014c0868eab0f520a543768ea1001e00542c2832500fa02f4496891b049a160c3c8872f0e1e01ec0ab85770a1a1b8437988290f3a0cc41958c7f01e232443a78c5f150628643be8a0c82af00540bc89e4821b003c00a8585064a02f402b8053021a055c4ad807b0bf2064403f803f22021bcc015879d02b2074c7a341918012))))) (q (q (q (ReplayFast.packedGroup 6 0x288c5d685bf0132025202dc01b00320054389805d14b20ad415d879d001e0ab40d083b700ca160c0508a5711c1006e03e87910012003c00a82b505720aec3ce801900ba1c4c52c868d01ee006c02d82b71c42188c71f80950392082443188191469025600c80150e26017452c819b146901f63c88009002a0ad415d879d0036187c2d98b530012006c312861f0d461e440078015056a0aec3ce801900ba1c4c52c80f70d1a016c090858301f63b6c15685770c963974712405b8b1615540904017801e006400a871300ba2964346800900fa162c00b805a803703dc0078019002a1c4c02e8a590d1a0ad415d879d0012014c3c88db500363cbc04a401b801e006400a871300ba296434682b505761e7400480530f2236d42aa858b0162295c2bb8dcd0cea1a8c5e080b7045a06940f684eb003603ec14940b78f22005415a82bb0f3a014c0078db50aaa02c452b8dcd001215dc6e386211baa19cc6eb86a30cea192c00c871300ba2964346858b056e0ae430481c9107e221c05e40b1802a0ad415d879d00a61e446da800f00321c4c02e8a590d1a15542c582b7057200240588d59039240f2058c00f00320054389805d14b21a3415a82bb0f3a014c3c88db50aaa162c03f82b7057215e4004872f01621a6c49885b91db627744ef803f0952427c50b80fd039201ec11681bd10920552058c00f00320054389805d14b21a3415a82bb0f3a014c3c88db50aaa162c03f82b7057200243978dcd0ae600fc351802b1db6172c058860903923aac7d680fd118a1a0427588911fa902c600c801500ba01fc01f802b0e26064c52c4019802a0ad415d879d001e002402987910b12150405b824d1b6a15542c386490d1a15dc6e5803f0bae17644508711077a3ed40db8552802b003c2bc800900a61e4439780150e0a16242a080b70032045c07780fb049a16f44ee89df1f9212a484f8f6f142e147c4c28ff9001a000400580b11db602a405588e303ca0bac0788b3909d60aac22e848108fa43ba058c009002a1c1400785790a82006408b879100a6162412685bd13ba3f2474685d70baa12a47fc8985033a03e405b86a3017e161c3438dcd18660cdc242879d0e4a13ea00cc015016e00242a0800f00a6006405886a3017e161c34a868718662ccc12b8d86817f0024351800f00a61e4432a864d0aaa0c946d98dcd0ace05c205bc0090a82003c4d08094816300242a0800f0e0a02c405b869b0d0e246c2c38555018200242a0800f0b121c142bc80530f221dcc77f85b9009a27741168fc91e0a02fa05bc0b10012150400785890e0a15e402980b70b0e196c2aa808b01861dcc6d980c51d1a36c424c8607144a3c341168d25130903162eb861b107e36da061c00f0aaa00242a087050183030c83880c081871bb400785890116156c4e88499142e28940b885670a3502de0048541001e014c34686930d2a02dc05f80c10bb237246d885ad16610306004854100a6069412685d11b5d02fe004854100a61dcc6c18db9185e36c423985d70bb220fc27d40b7801e1a5414981e50caa192400480530f221cbc2bb80c30dee081433380d6816300242a0800f00a61e4459a80b11b9a16b46da85550b0e192432b868d0d261a542bb8dcb1f7a3f5414985d7107e22c410240b18012150400780530f221a1c2c38555049a36d200cc009002a150400780530f22006434385870c9a155419286b709d624ac4998dd706ce36d200cc009002a1504007858900a61e4400c809509de13ac42480b1016e2cd413b85ad186a36d42aa85870c92195c32c868d0d2615dc6e58dd9007e175c2ec847f114210046bb40b789da212427584ef001200542a08705001e15e402987910e5e24bc48e89290f3a0b0438f8719016e1e046ed8a250c36126474640b7802a00242a0800f00a622fc05b85870d1a31e44158ae91d6a0efc88681a4816f156c3748ec90f5a0d741c488871a0502c60048541012a003c02987911b9a24743ce8f131ba61c64443877315d23f746d940958012014c3c8879f0d42373200cc0090a82003c2c480530f221a8c6e68b33066a1e7409182cd0596057200ac015021a02c400c8095001e042407c8009007e01fc2c1858500ae02dc06080bf0ae61a92060c00f01f2284205fc03f00fe015c352897d007e01fc02b81fd018a092401582e102a63dca05bc233038a08fa04ac10d0012014c00a80b7003200fc333807f0162015c126807d001e16142bc87910e5e025408b80fb024a3b6c35185bf0d4a27744f089df017e0304254909f12f2285c15580c708ba11641ac816b01fe03ac1f583e907ca26640aa81058bf2256a07fcc0104a632ea075c1051cfd031e00484e503990256086800900a6005405b8019007e199c03f80b100ae093403e800f0b0a15e43c886a5012a2fcc4be81d30876327c3718737127a172c4cc409580ae01fc04a86a502160c4401f872f038a01ec81e870302861e145128a23215225e450b82ab12fa0794062816b06b211541f08d8521d5025610282dc803302c408680b7002a01f4007801903ca079c275801b01f60424149401b80fa014c02b824d03ce39ec275800f0b0616142bc800900360864119822d0452263406382e105d20b4c17786e30dbe24f428780230076184404a8356818f050473d83e11dae0e54225818712b617e44c190431eaa) (q (ReplayFast.packedGroup 6 0x31e3d686f110823ba2062c0c5006e268404840378e5200da062c83b1342030e04880750aa21c9c3c98e1280eb01d4048403790ce0b242a8401780120c4c06180370afa005c00887a10b8e14d415d82cb098e13cc1918cb88187162401b40b78cb22eca04dc3e107c6127201bc01700221e8415d80c3006e15547f180b700f6088c00888bb0626026c1918c088187005c008807c816f22e401b8017002200243d0831300fa018c3af82bb0e4a016c1918ce319be23c467240378022005c2e38036816b26a47a787e681331a2435b864f11ad00de2848011002e00dc7d885670f4600fc2a2871f0a1900de0088017006e01f600485c7080d00de00b801100121e8445d831305761bbc386832319921a4c46a85e30dd21ed446c4017816e1e4c05a8037002e01f46da85b3167e00442858099053902d603e8793006e005c05b890b0b4a36fc2d688bb0b122d9c6ec822311aa01ea03ec0091d821e4c05b80110b8a02d403e857f1bc101f6018809f1f62003c03e876d115a0c3408d80c7167d02d605b85c5016a00c404f8fb1001e1db403e88ad05f901f632b807c816b00dc00b85930b5a1e4c05b8011169201cc09b80c4806f1e4c04a828d006d026601d8136806f026405b80951412018401b86b70cde193c05a80c3051e2c9a061c8f311ca2dac5b788d7102a2c5c235827915c102d66fb8b6d0b2e16a470a8dd7001e027a04cc061006e1adc3378671016e131c3c980991d82171204cc095110a36946fb82910ace020c01f80c8806f1a2434380b4802f004405b80c3019a005c0418e6f006e00fc06580cf0276081201bc011059200dc06580cf025e026427c857f1b21033608d80d9026e01cc2bf8ddf1c1a169c6de4017818602dc00884c7019a005c09b82c900e613cc6c88d870b22362a00bc0b7002e1e540624017816e030c06684c70022005c6ce40cd81b2046c06687951c1a165c6f840d996c62d1c2ca8b3c819b01bc73580850dea133c06688710cee22b206bcfb1018d030e3c980b7002237c4061856702363ec45b180c7826e01ac039850c8187002405e86930bc602dc06180c59f6201ba061c0831be2071c01f88811c8222ac7378c9f0882033a05bc0b700b6155400888bb0f260c4c2c4858b0d261a5405e8ce118b21a841918223054e34c205bc011016e02d445a80090f2615fc189878911aa38346678a2b0d420c8c7a182a51e6a222c025853f0d7903061ca81450f5215a424840bf9d6a0ed40a88356817b22ec3c98e42816f019405ac8bb0f2615fc70b40b18d0a01fa050c0210a21026626484c7040900460048010812b018436086490d7d01fe797806080cb39d4030405b98420182008c9a5058e0c4c45d801100b615fc39a405b814202c400880951176269418980990d2a1ad403f8065016a016c2738da711f6368203fc011134a026434a86b50142045c04a84c3098e0a4c08d820480cb00444d280990d2a1ad405080b111760194273807e80cb026432b8649002222ec4d2831300ca22b44418ce5064e36aa032c0990d2a02540328011134a1ad445d80b70d4206e205bc2c705860ad443281b1078e0e6c1118c228133028405889a505e6026202dc0a10162004404a88bb134a0c4c02d832719be23ec670405b898e02840588011012a22ec02d88fb1b4d02d66d4832719c5026608b8ec10236162c042856f0cbe19345bc809881633b044d282c7058a0b0c15a832b016100464d280b50d26004446c40b5816a0cac1798ec1016e23644368fb10ed502de05a832b064e235404a89a50afe1a5c6ca8811016e309c6218901188902de76089a5058e0b0c10f82230362219c76340b58142269476082c7058a0b0c15a80b182360c2a050c0951176269418982f31d82028446a80b11dce0b8c43b88d90d261a3c73e8581199a3bcc57940b1862622ec05088d506520c9c195863310da236434b86930d1e02c426484c70526110417380251cfa160456e8465163902c656c8b1f0446160403d40a181420ca4193832b088a2caa050ccdf15f20cdc1998ce1120232f204ac8bb134a0c4c050809501622be419b879319c102c6194832b0f262dba050c0610d12236432786b6812b269408d811705e610a40428327065602546318099899e110406640959176131c03fc7931b4d019645d89a506260bcc760805b064e0ccc1718af51802337c06d88770cfa333202dc2f31d82269426380651852016c0ed81dd05cd016e26389a51d820bcc032805b185101961118065065222ec5928da101b623546c8807b0d26236403ec65f0b1d01961118cbb05c60b9406e8485011e36446d0869310ee163c46b807a80b7131c45d8da111aa1a5c46c824f10ee21cc7178d7480a70d6c0a18fa50685006e2be8b128033012481a401789ee0a2a00ac81b0dd1003e324864d0b1d0026004800f002a006402e871314b21a3402d807d055a005c2c5806504160ee200bc01500320174389807d055a016c0078a590d1a005c15a82bb0f3a002400d80b5064a03dc02987910e5e160c0508a5700fe00fc76d802b0216172c13f82290c12199488d8819076624dc0ac888d11221a043ae407d802e005415a82bb0f3a006c05a80f7001e0064389805d14b21a340298791063a0c942c585550262036202dc01b0d3603dc00c800f0af21e44397807b0e06016c18887851456) (ReplayFast.packedGroup 6 0x1e64191417980ca055c0a8817b030a08c40bc818703da0024214417983be05e20c3c17b02ae01940c288bf062609bc5c84185917e0c4c0f481850cb2198c0e888dd172106160f4824b0c921a5c1088b9082f722fc3818313002201940ab815102f607a4262821f14f22fd46048b7514ee2fdc48c820d122624746028429180e300c3fa872f110e1cf436d87b31382120a0bdc06502ae05440bd83e106ae3bd437387b305c60a640d7839082f70c4c0328157036200242148079023607b40bd85d712bd05ee45f81511e36068c2ff817b03be2be41408b9082f722fc65a817986ae1eec46e406580ca444a0b8c31101c505be45a8a74816f04641ee406580120192052c5d502dd01960328179014a411c7d88ec10dd20bf4756876b0f3203f43a340a582ae02dc03281731d5a3ec40b881790dca1b9c3d9819118c615ac17e876b0afe1e5c0528e010b12162c3468e82814b05e408d815702e60544431892f122a0b241d083691df23bd45908b57162211b41f24065816e05c40bc815702a200441d683e521d2411c77a85d110ba1b9c032817b089e113464b8de7190a02945ee40658d4217440088c630236388c5aa809500ca09f414884ba82f717447d885c50ee20cc418680d702362d5205bc0b7117e22dc7568fb1030a411a007c6a7001d02de030817902ae05ec00890470dca34c40d886a7190a003e08f857d03ce04e45a38acd016e003c107417b82f2055c0c390470322318c2b5857102f63a6c203858b00c6196434a81b1043e079c1078b7c83233ab47d88dba830f3ab47d881858dca34c46dd817b82f21abc0ab856118c600cc2c48535036214fc5728f0311d905e60048f8282e7174444e86fb217505c641988370f66248a0b7c5d71d0505b61798a3682af419c0ab811f0349055e0d581570b1242140d2815d970605ca0acc11f02e5055e00481570f66395c1bb86f5075a004482541578012055c842807b035620dc0ae81591f6a29042bf8cd1034a078408f8329169505660d5807b1e36055c842815d106e054475081590055058e09e81a482b3056473d415d8e5206a443141598afe046c0048ec1169601cc76f81370652334480182e282af002404f902882ab2a2c05981a482a7012c811414b8f762f920a4c70d1d0503de37c82f901ed04ee0f3816a826b220437687db0faa17444198835026301841a7412f8a7e421200ec4fd00960072096c72f137904ae21d844705cd049629f81218af2421208ec3d9009204d4012898d1e6904360d2810982861aea07fc9a3068903f6153832281f31be407bc041053d03c61898581121103be760859e81d73c3438883bd146903760f581a481b70a545dd814312d6007407489a91519036639883f1146503362ea80c281931ecc1b683a10805030e030864280fb14fc32140758096012403d40379d6a100a00bcfef01d1004606180370022005c3d681b90012313a00bc009018600dc03a8ecf00fa005c00887b11f060e5464e857b134e27fc4e540c380fa00dc03a8ecf0282005c00884c7016200cc0f6888f0192220c1b280c302c1032675a8ecf03da00cc0a081b918aa1bec43e860d21da0d64061c979136a39ec21b843105d60bb41f08f7c817b002463140b18012321204cc009009a18f488540979c8637e42d28dd880fb01d401b81b0802301d401b81b1001201f41cd88b9006e0184008879311aa35a46b687a10b8e1c9469e8d6f0b4a23c46a3875f1ae101f603e88b900220f1c1e182bb054600243c987a111aa3b043a384c7159501f603a8037038101d603a86a7099200dc0308017002222ec2e387a101220b2c27c8da111aa1a4c12c87b080eb00446e286a7099200dc03087931b3900de0048017006e15e4350801111761e4c2bd807d00ea025c387895b1f16026446c864f0d6e033441d80c88133005c01b857b0f2600442bc807d00ea025c7c588bb0d4202f472586b700fe20ec337814a812f22ec41c88d51c9501d600b80370af615e404880df0baa256c1ef8c76806f002406c80db117600dc35080110f26235404b80751c8e392c04f8098812f036446a87931176030c01b86a1002e004404b87a1016202f470b88a50b0a1ada04bc793002e1c343928729127a02f470b80970d1a01fa058c0d911aa030c37a80370d42005c00882370f421b9437380bd127a02c43b440db9072036601b80c30f5a033e38780090c89032600480bd0bc63b1a061c8bb1076005c01b80570d42030c03d8f8b131a032404f80df1c1e386c35b8b510cde353470c8e01072a220c2e88fa08193005c7c5895b0e1e20ec350801101920334409911d017903363c980090022391c71f881b0bc642c43d040c98f26002400b80911076004402d86b70c9e236404b87a10e3e1c947528e2a818720ec01b86a10022217403a809f0f2623547258e4701331e8402d82bb05962b5203ac6a11c1e026470d4037802201d4061883b0a821a843c980371b9e44746e640378f2620ec35080370b8e38fa061c6a10a8201d400880c30f261e846e680311c19030e03a85410d42005c06187250e521e4c6e640c38a821a8406188391c1e00c46e740c38de21eb438580c30122067c37440c38d4200c439387931c1901d600b80c51342024437d80750aa21ca438e80c310721eb4064897f0d6d03263448685104d01d600b89a100e9))) (q (q (ReplayFast.packedGroup 6 0x1d0445f83131d82004c4b1894f13fe1bd403c857f02361e3c3c3810300021e3450081ab03da0322057c85300c23bb4025858111da1c1429180818a7e346a00cc09f1d55004e05f89ff0022004c01b87b301020e6c2ed86450e2600647c180af028203ac317411982823d3c60f81fb031103ae45f801111321bd441980df10061664522826b183e00cc0f68ca2815f00dc0088e5706ee0f1c1e981188033004c01b80810bb60e6c45f8223062600641f0818a80330c4c0098037129e021403c811b0031020600987b30341004e00888990dea004c44d8395028a1c0c3d585db147e291451e8f4f1eaa12341d48344802702fc03280130102051c2bf9064814b0f841f180a481030e5c3d58703117e050c04088090bda28f47aa8d8507c2029617e857f01dd02060a183970f561c0c45f801111321bd405286e30dca1c4c040835906b61fa44198801147a3d546c28bc7013639ec0c38f948103050c1cb87ab0e0622fc1a08127148e200430b837b005a00cc040401380ca0e5c3d58703117e0044009880910020294419862e80271bd44ff8065117e03241f18ec100222264135839712c628f47aa84f51b0a3d6c00980eb0ed21dac2b082eb01ba02ba075c9ff00ca22fc3c687870626419a064cec100223e5417e878d1cfe1e1a05fceed00ca175c2bd85411ec902ee38285d9009a05fc2c08192810302f4288406580223dc202cc5550b1d00de02c903d006e1ecc0b2801100120194428875680cb00dc02c8151203200ec05d8009134a1bec06487b302ca0044022889904e20bac32280bf02ae01940f6808118b605b4075831d0e260d5c0cd88bf0a8215ec2a883e11eca02444e880f5133e34f46628469085902fe1ac80bb801201640a89019008a00ec01b87b306a60eb400886fb113226941ba8644806f02040ab85d100ca0d9402c8151017e0bac1768ca720323ec476089a5002200ec0228037106e1e9c0cd88bf0e0640145218a3d13fe26cc3ec8eaf0d8a1dac3c680ba817f02040ab85d100ca0d940f6816b02ae01940f680810ba2255c51c8979136a02fc4ba87e106ca01640a890191e2e269401d8045006e20dc3d387d90d862f0c0cdc0810baa175c05281490e261b9441782cf07ae100a01bc06502ae0ed401b819b072102fe0ab806506ca020444386ed086a1f741f08837017d0686008883f0ead066e1da83d7006d023687b897a810302042fa81b100b2294403d8e9b03420242040c081011a06c2069c011127224d419a84f0811b055c0328059098a066c04681a1076a00dc2fb80d3114106860ab806500b240f40f6808d06ca13141068f0d02a222fc0d98e7b183201141c88b95174613c419680f5064e0b820cfc6f511323b0460b408d8062004442983cd0f661bec28a87590aaa02320adc34702b60a64077419b80b202440ab806503d240f42a7820d024615ec56385d31761064e2918a030a41046637a8a1281eb1a4c0ef408181ea016602c8119010106463828d6082f70864117811f01c104660ab81190ba205ec03d8119106e055c05880330f4e00247d8806506ca06444bd895712c628e43eb887d032631c405b82eb0ac222520c9c17b00f61e9c0ab806506ca046441b80591e3602c40c8895714721f6436187d7110621f44fd89750fc200241d68151045e21240d185d5035e18ac802869b116a3f5443089388323055c0df8064823305ec08c41858a7e3aa20bdc00900b201940ab83f302663b0401981ed02f301e42c0804b0b12046c002853f11da27444ec8f6f1cda029c15980e282970c44171411980b234c4372816481a70a6c0d98390811b01840a88643033617c41ab814b13110166046807b0b021c1403a831300ca055c00485891d82016403c803303da046c3c78fb112da25ac76484991ede1c446778d61081e280403085a5030e333202cc00902a210a45f980d300b22932069ce6b01a502360a881790762023400484291cd62934069ced317e502360bc8393117e0c4c0328157011a131410f8119091e270c4ce8742811b055c03281ed117e02340c2819300ca055c45f8179076202340bd8185032208541fe819b01a616242f540d383aa3a0c37180d30eb5064618980110d6619dc7ea818702362be20c3c32b06450616046815700ca07b40c28187042a192432788dc830f196433188dc830b15fc08d8063158d05ee0d8817907620044277832302ae01940f688bf062605ec1418b9082f705e41d8801109de0c8c18980111232247c0ab806503da0a0c5c68b8f0c36066c5c5408d82f20ec4526815700ca07b445f8313001215fc76081ad1dbe0b94171808f011a05ec32482151722018c5c4417b8afe22fc18981df0b16334a0bcc8bf00ca055c0a8817902f606140c882b9155a05440ab8065117e05e40bd818503220adc15a819f09e2061a0cfc17902a2055c03288bf02f606140c882a700f20c4c0cf81b1014a046c4af888916c217fc2c586610c9a08520cfc15700ca22fc0bd818503da064a0c8c1ed00220c8c5498a4d064e0cac0c381910327046c569419183221acc33b8fd48323085410b83fd14a5061e0f684c502320834560418582ae01940bd81ed02f205440a588dd0c92196434b86890d261a3c10a81a300b23c6c1918a4d0b020c9c5638119052505ee0bc8151002200247608e6b1f622fcc631876d00b2) (ReplayFast.packedGroup 6 0x2452d4059844601e4189858d00b1005e2c0801680b301d402c8e9b00fa160476c40599d42018484286430a1601642f940f1817a02040138003119603c40a8814f010203c40018e7b1d4216340308027118a3a7c8058a29183201540ab90851fca3ac408386df1f221f04172415780063a8474f8c1900aa28a475a854d00123ec476089a51d920dac4118352829f05141ca8c3713523d3c4fb414d934a3a7c37786f9074600e451440f1817a02040138003118a2324465814d1042053c61b89a71dda02ec078414f9cf63a8474f900b1d9628a402a8157029d053605e8081004e000c465895b017627447aa8c371d3e3ad47508a29183201540b2870b10460d4c0a6836a82cb232c0138081017a256c05d89d11eaa30dc0ab80031d3e3a8460c80551452402c0a7415780123b020a7c897029b00244d240bd8006419c03d807511960c4c0018647025a06aa040c0031196020405e807b20ce0c4c03a8647025b25b424c819081831ea40a28341068a06341ac83e1043a3b4422b40bd9196000c04080c10179048675087d300123eb47568fb10ad636ea060c90d009a02ec2ec89d91ebe06240a29036817b02f44658003004e22d44ad8e7d0626088c0129037018200241ec40bd9196000c48680811d42009c46288c90baa20947d087a9017a03c4189807500f2088c2468987129e03a40d0812081e33a840048fb10a2215c42b58fad0fa502f60a285d5009a02ec30389d9029a3d7c01a818d043a3b42040c0610b1a06ac486815106de40dc0a28183130e3bb403e90850c8615e42ea8bb90be501f604c8e9a804f018c46540039196018c001807d009a009c38280bd0176064c88580610b1a020205ec0091f6222d4465800300fa0134096857b004e274424c8f5512ee28940648e7b06ca38444db858d11ea3ec44e680bd01e104b60198fb1017a27347cd853f2216126451280f18ede01ba03ec02700061c1427e88cb116a00dc14a80630f52050c1af80f1000201f439786ed1ed626f413689d1144625d40938c9d116611d43c585790a32024469b8df280fb232c0018027118a232445a8ec1006e018c1af81430f520ea41a1909f136226a460f89a7129e27fc7868fb1016a01f473f876f1f2a1db420080bd02ca053c2818c1881e300dc4658003004e232445a80f10e5a1cbc73d816d134e26a484f8eed13fe253c60f89b11f6201f473f876f0eda442c05e853f02c903c64658003004e22d4004803700c61c143d4835f02860ea41a189a7213e26c44d48c1f13fe3b0403e8e7f0af61e2a03ec03705d601f473540b5806e0d7c0a187a907520d0c84f89b11352307c077808505d601f617e82890219009e00188cb116a01d4013807d006e064403187a90e0a13f44e884991eaa0dfc51288b3081605ac396884a80fb02ec4218198804f000c03a88cb116a009c2ea85f70282088c096898702ae0632013c58d0006160403a88cb062622d4013807d129e38ea03ec03700c2269c03e80630f52102c45984fd11da03c44e8872d06fe212a013c8cb000622d40a08157025a3c8a001c0030b1a17cc0308e9b0c85000e03d870f119622d40d4895b1cfa0c4c03a8051004e02d475a80030726066a001c0b504460c4c0a087e7130e260c7ce894f12ee26fc24784910006059c0b0840902e5000e001857f01d102d60a08063072a02d464e4027804e088c0a083591a9e1f9c7ce89bf09220f844c9835f00c506a640d870f00122e020d0c3130a5a15fc3c780bd1315066e183882c831700242c5840682db004c3d483d9116505ae18985810f1505962b585870af6024402583130f1d055e1c988cb072a232475a8e690b020c4c1118061116a055c4ec84991cda289408187870b1216dc62141578b021634030870511da02040bf4135805a00cc05e850c825b16041898eed13fe253c47687870b6a040a075c5d101763bb4075412586be0ebc57740fd8a7e003c81980afa10a15e403a8145015e0e4c76784491f3e35f2057d0851d42142c7f280af0ac240a42bc8075135e28547678fb71af902be37086dd11961634414400f8a7e02bc00781ab006e0d7c1dd85f713221ea414a807b1f361bb409a812d145d003e1dd85f7132206c4030807b001e06aa05cc0b9006d034e382858109fa00dc29180b993a20dfc0d540af8a8201ea052c03300f2252204dc521024a148a032c1e10349018e00480138022226400989a701a6055c03180650f560e5c05c406382ae1bd400883e107c60bfc05280af1d823e54077809b0f32046c07e83231d8e0ae415188bf072e04dc58780631635055e06980110f350546023804d1e6903ae0a0898712f6201c3f3816712b600047a840d38026290c008883310a620fc45f8703017e00dc1cd85db100502fe3d583ec817302e419f40af87c60bf2009c01111321bd4009885314160044009885311321bd462e80bf0af60e5c3d580af1dda02fc4a188bf1cf60f64008801310a627fc44c86f504d603243f580d306b214fc19f88ef1352003460f86bb0355034e008885300c2226437a8ee90fd6190c3d783d7036217c446e80d2817f02bc00989ff0dea1ec402b88bf0e0602fc064801110a6018474d8fe50c8617542f640bf8f5600440098853113215e418487eb1a6214f41ac8c31103902be00989ff0022226437a80af0e8202fc2bf826a817f)) (q (ReplayFast.packedGroup 6 0x6cc43a809883673b0479a85f3004a3b9c0ec8b77012905460a287a910663b0405d883b02a2009417383e106860d141ac835d072a078a0a8cec11f621c3c374814500ea000c4c68e7d091a06d42fe881f109206cc1f38ead143624e40a88458836705147d381d0810f15fc7d8811b028a1ea403a80031d820c4473f905f1dce0b8c1ae83e10686269c4d48eed129e307c0d980e10432021c3878f351cfa1ba441d881f0ef1021e043809883c70bf41f3863683bf25844bc8108817b20ec05e41dd9d820bcc18a82e283b70dcc74f83f306d60e7c18d835705d21b94795409b8e120e6c2f0804d100a290c5228eed1e9e250c04d81410c090766008807b0b1a3cd42f9805d108a02520ebc89900263b04030819510a624fc46687570942125c54041d585f20e1407c40db80123f5a031c0db00c5074e5bf803683a30d742d541cfa122004a0e6c5d11dc102f61af80bc82f705ec11f415b8716056a0e4c5d9097d071e0048e84838b012c4b84023804631f200bc04b002d057e18f815e838720742f941c1896208020dfc079081d06f655080628373050c51041b79f7206aa0dac049173506ce0248e26835f00cc57241ad8e0628fa086c10d006d06a615080628343046c294419b8e124072089c11300c50656030896e832701246be41899fbe018a0c1c0031ec505f661b806281eb03d4001417794ba01820bac53f0a2505ce39985fa82d7281c04841679a3e24320b2cec10e8d055e4cb844282a310f4030414f85da4482096ca6f00c504160418ac881e33ad414b40e980063e02067c003105102e64698002815f000c413409d8e72157a04ac0031055022e03d83bb00ea000c2fb80b9105623b400781b8801b0d6401981ed001a00dc03d8295028613f4045807500f22504122408b801a00dc04589ab194d022e11f83bb00060f543aa400d801a00ee03c81ed00660d6401d84fd1d82021c4ba90bd052a0fcc0bc40878282149203ec141079100ee3878a5b07161d02006c14103da00cc1ac91210076003403e805702c225ec4b180a7022e048c068407d828207b401990b3224500360f6803306b2000c0058f17194e269418f82f913560e3c16482b7074e0f543a08eeb109a0864567400380061eb400680ce80070034001801111a2002403e87b11e6a007c0088e9b1f6200140c585550a1901fe74d80ae80fb01f4078807e80fb000c41d815101d2002403e8011116a15fc0968883020e297c53184a90fbe3cf475c407f800601f4006883b00221e4c4ad8813012a041402b814f0d42002446888cf036a055c043807f051a3ecc5aa8de7013a2f72043cd231ba205d4015808b010e19947d885711d45055e001807d001a20ec008879312b6204c04a8057050203420a8c0030d4200443c9800d00f601f4468804700ea39f45a88813012a08cc0ab817d1aca0a140a8415798a601fc1468285187a2b8c04e8b7a829f000c35080110f2620ec074800d00f601f4468835906ba053c02380751cfa2d44409809504663b440a8833b02fa309462984ad051a2bb4085802102ed05466b28bab00fe0a346a2809d1631053e074835d001201f40018011116a04b486440958d42048c04a8e3f16ca0cdc038813c825b15fc76082fd20be01647cc878e822325044ab86c91472132a083c7930d42240a078c00d12b6175400187b1107601ec03e8011006604942e889b712ae27ec350862a81d3003400480c78e1e296a062c62d05f6059a05ec7a902861f5c4ea8168810307b452588fc80770a5478b401587f23c72006c003002200542c4807d001a048c08b88d10b0e155400487330f2622d404080bd1e1a0342006c0150006004446885870aaa0024399864d0cc216243c9807d116a00ec00686a7036202f429f8fd312a6145402281251e2e3c7478a838f160207b410a8883174102f6026857b00121c148858499144a1e0436a8f171e3a3c541f084d106ba0d6c021400d801a020629f8003002200247d8801511a21412006c03b002a000c008858911a2161c00487330af61e4c382807d0b8227744f08fc912f2147c006804d006e06ac35d8f148077005400180110b1223442c380090e6615ec3c9870500fa1a842a085c113ba27847e489790a3e19ec00080371e2a419c1a4810c802b000c008857b00fa001400a85c70e4e0b1419583370aa2018401d852902222d1c35382328077000c0088005002a171c16287270aa2018419a833706620cac29f857b0f26002403e88b50236222c5a38aeb163e3b0482f8421083e106447f82e3169a2b1c57f8b4b0cee2c043f24015800600440048fb1000a14fc2bd879300fa00ec16282c70aa2018400a8e0d02361a9c5a481b1065e3b044e3819c8077000c00880050af61e4c03e803b02362e945a4403b80060044002857b0f26234400a86a11c1a1adc062866f032a031c01d8550802b000c008857b0f2600247d880050a7e1c1445a80611c1a1a9c0d88233009a311488589d109323d5451287810e5a1b5400a8f171e3a38140a283e103020d1203ec0030022002401340598f2615fc3c34027885212b4042401590420052001c0b11196009c04080bd01e2000c189807500f2088c29f80170e1e00242bf80e912da42a461b8a5a8007232c4648003004e020405e80f100b2088c03c8075062642142bc80e912da04b4854870f186e) (ReplayFast.packedGroup 6 0x39ec06a808113c5007e01f8f0d1cf6000c2fb801f0776035418f823f0e9a06c404a810b1dd6213c128401f807e018400b80371f6239ec0018ec1002215ec2c680b5003e3ab46dd893918c613ac095843903ce2e7a00fc38b003e34445cf80a30cae197c2c3403f934a39ec00b80031d82050401f8e911d6a3e0c008857b003e021c07580610b1a017c4d6815b1a222e7c2ba809309e20a0a049cd2f0022340449c8fbd08e2227c3b0875f194a085407d809280bf00442c6857b009a000c6b7805f012a27444ec85d5133e3d7c0c6847308fe0332043cec1007e3a44008857b002e0e4c02f89d11f9212644cf89f1144a021c2a083f4810f0e4c7c18ec11d22004400f8eb51cf6005c00180610b1a025404380cd07c211e4077835102ae36a2066cfb11d8210b421882eb10fa1dc42b8856b07fd021e00884c308da11a40e7405f8e0a02ec0bf858d0baa025201fce7b00061ea401f8393072a03544f1814f1e3a0c7c067801f07c226a484f8c1f13623af4216823309863baa01fc7a9028239ec00183411352427c7a789b1100e018401f80d513c6053c78e801f07c210b421a84c310fa220c82a403f82821ea41a089a91e9e201c4d389ff002e0044089858d0af6036c09a838b063a211467840179d82005c73d805f007e3c547bf839507521ea40a28345134e26a44ff8f4f010e033406c811301b503664ad87b10baa174408c40cd802e39ec01f8f7f1d823c541d487a900be05141ca8345134e3bb40088ead01b202647d8895b0bfa36ec2b88120810f005c73d803f1efe3b0478a83a90f52017c0a28395068a269c776835f01321c3c5eb80171cf600fc7bf8ec11e2a0ea43d4805f028a0e541a289a71dda0d7c04c895b0f961f340088ead103e355a01fc017106600fc043836506ba0332043c017007e015c4ad85fd0e1e39ec0438ea10056008c2c1809d8ad60272067c1451c2220f41a140cd8e1e3b0475a8ec9029a033a043c017007e256c2ea87b10e1e017c2e88a5b0f52021c4f186cb072a04644d44087806607b444780819e3a0f84040403f80be005c41981310af61c1401f87a906ba0ea40be84d1134e14fc2a08eed019a05fa01fc03f05f2021c1b980f8810f005c73d8ec1007e0be417386f9010e1c142bd805f1066011414f815b0696025460c85d501e605fc76989d112ee07a201fc18706ca021c00b857b00be269473d88331d82296c38581d105ce05444e8897703d2318c01f86a501e631b20f4c0171cf604c4008805f106623d20e8c1310e0a15ec00f80870622017c026883300060bac735803303a202ec885817f0a7e03320e8c141002220cc4e8849912ee267c5128169136e1f240308437086a130c23381cf8ede3ef2043c017026215ec02f8e7b1d820b9417c8135030e0d940434187802e05ee8058e9f134a296c750870b0e2228a416740879066005c02f81310af604d47608e7b05d20f8417282f905d610a44d28141006607b452d870b02a227444bb899f010e05a20a8c70502fe175404a834d074601b451441359d8239ec17483e108521c143d4835d02fa13444d4853f183e0424814413180be005c76089e31d223c743d4814506ba0f841a189a7213e3bb44d8809901cf0d740a7808103da021e3e4843480bf005c73d8833000600dc03d805f077603544f18015194e0c7c839823f012a0d7417c8eeb0c0217dc2c3883b0c9a0e9442481770712084c0f586a31739017e03d857b0e0a005c73d883300be039c83380870a8204c2073c0171cf6017c03d857b0e0a14fc833808780223ab401b816d134e3bb47e38e8d1f623e546dd878d0ac2318c2de85b90c36313202fc07b006e005c73d805f0a7e419c00f814302da269c4d48eed183e442c0008e9280bf00dc1d48e7b20ce05b402f89a9098a307c0868f9a80bf0d740b6909f13623ec400f813508621f240e7401f83ca07b408240179066005c00f842900f600dc001805f0022021c03085f7012a0ef419181871eb1021e2148311010615f40c889d113b23d54736816d01ce01f60ff810480bf01ec2c48429006e1ea47608b2f001e0eec002831511da02544e885f71eaa1b2c08281e103fd007e00b807b0afa13f401b80750006046c03c8589003e0c44189800f0776022c00288ed107627444ec837f1cda05740bd8778803f01ec2be84fd006e01d43c7896d12d612641bf81910355005e419857f003e021c02f811b14b61c3c2c4803b04460c4c081801712da39b429f8a2d0d3e42141b281ed006601f201dceb507e640cc1d780f106ae00ec046c02901a9007e419801f010f01e402f401f9066007c02fc08508523ec46318f9b0a6e2fcc03782a500d2061c02f84a50a5a025200fc1450f520a542bf88330006046c04382eb05fa0d7400f808d1d42054404c85410e0a17644e884d120fe276c4af81c51eaa0f848298311036708641c984c082a320ec17e835d05f2046c2bf8833000605442a3809f1dbe2bfc1eb838882a33ec4203850d0aaa1d8c3b38a8b1269023601981ed011a26da00fc35d1f62046c3d4857f000601840a88f351d3617a400f90c303b23f942868edf08a60e2c3b1876716162c141bc8d5482a3051414a807509fa05444d38eed141e00cc04c41518b1205147088341000a0e4c31c8094810f15fc14a80751066021c3c7896d12d642a47ce849902a2)))) (q (q (q (ReplayFast.packedGroup 6 0x270401d818f091d003e01b80030f4e176c007811b004100ee7a586e11f2900862bf81ad1b5a040a007c0030f4e00dc41b809b001a3a7c011400d806e000c3d38141001a176c2e8800f0736007c7c18365023229140d6401f8092007a007c037000600342ed883700663b0474883f3023601e4024800f01aa059401483110afe306c0e9400f80f2046c2e8814100660d940f689b7018a437c4ab85a513f618aa006c033006e000c760800d1d220fcc08d80791f62003c0f68017037e029c2b082eb05ce00840bc8e9b0a19005e024895d1f923edc4f9850f004215fc0b882e8801f00347608e911f6200dc02480790236000c06a816500420c442bf80e312da12644f9850e801b000c01b839b00661e9c0068049009a3e0c3818e9b03da22fc00789750fc2070c00b400f80763e0a006c00d00ee3dfc0f6836500f2000c01b839b00c2050401987a7117e00fc02d80910af2003c10c821d00a2045c03185d511b624f402b81610e26042c4ba9051062212a402f878680c7045c10c80910af222fc1cd81ad11d2290c02b89ff02160c4418e878720a2017e2da85b71a71016e29f841d1d35014601b821d000622fc03b8f7f06ca01e400880611d820244028805b05ca0ba417c80f51d320e4469385b11a09016e048839b063a03ec8288b0d0b622c52028c0790122000c45f80771efe0d9401b839b1d82014417480fb160e056c58b405183da0ff407a8bed0e2a025a01fc003117e01dc7bf8365006e3b043c6803f12ea25e47e484a9136a27cc2cc800f0f0e39fc23d846f082100fe03b8f7f00770d941338036801f000c03b8f7f06ca00dc1cd800f006d00367d88011006e000c006811b044615fc070896b1ede00943c688bf16cd00960198ec11f2a07b4500401f84460e6c0c68f5f148e06b2007c1411d0e0912006c003001a3a6c45f8f8303da0d9438180370736050401987a7001e17540b089750fc2005e40088330185003e001839b02821e9c7bb81ac801b000c01b87a70bc21c2400689431dda290c0d6400d8236088c0a94003802e007c03a800f0afe321408d8079006600fc0018037004a00340a084fd0b1a00ec2c48313154a1cfa001c03f001e3214019801f00f2046c2bf80750006014402d805d82860a54019807909fa0074052873f135225b418888fd193a03841f081b280b73ec401f8f351d364382028c0750626018c27e81d8807f003c6428033003e01e42bf8075002e174401f83130f1e25b47ce87df00b60144031405b806e296c0cc870e807f00fc00f8c8500f2003c03a801700b600ec01b405b824a174401980030286016c4db813b02d20eec11781ed1435016e0a18295022225d2028c6c9099500fe00785d1190a00cc00f8079023615fc03a8793001a0a540a1803f03da220c05e403f9d820bf482f89d30dae1cfa006c0111d6a0fcc07883af001a02341ab40258be61c3c75a80e9015e00442c6400f8162007c02f857f007e003c028807f004a1a843c980510e1e00fc0078145003e01e408d8295002e3b0402e8fb11d4214fc37490850a1a430c02d802f0b7e277403a8fb712820384558880d101e2aa40c08a8e80bb007c0078079007e00943508051028a046c14a8075002e3b0402e8561005e16ec4ee89e113be3edc4a087df1ede1e3c36480ab1d720bac82f405d8d42005c7d987930b8227844fa863080a3003c012801f0236005c2be80510a8217640e486a11f9227744f888790c4e15847d94051803e003c7508fb1004a046c02f80fd0a2215843c9819c801f009400f805f001e01ec2be84fd02361e4c476808b1f921a842f24025803e046c02f8075000615fc012807b07761d342c48191000a27640ae8e6d045e2124852878e804b017c01f8081003e15fc03c811b0f5201d400b80031d823ec402e80990e1e0094374896d0f1e064c07083111092086477584bd0306207c40783e71cfa01447738edf0d062c2202ec14500f2046c4e889d91eaa39b41a083430f1e064c070839307c20c444248219096d009602f801f007e05143d490a901020d0c1f081dd06820e4c7ce8ea11f62005c760870f0fe21ba4043802500ba014417382f9012602544238716812714cc2968004810f05142bf811b000639f44c6880d036a212425c8fd30a8e027c5568b4a81030d641ae81e280bf00fc3d4801f00ea0c4c02f807b028a0e542bf80810f1e25b48548f9d023a0d12040c395028a3b040de839d0cb9017e058801f0afa0c4c03a878f12da12642c4812f221500fe00f9033018e15f401b822300ea3a8404c831313b239b420240239d421f4a00fc03f003e256c2fe870f1d421f4c7e98023013e027201fc01f0f6239ec2e8803f06be017c1af807b072a05b406c89a8807f031c00fc01f010200fc1af8a3a810339ec76080d506ba3a4201fc0810f520ea483383950132051407f401f803e00fc0d5801f1cf6021c04c89d11eaa024c7bf81670ee9024e00f8087013227447aa803f035202067d88ea10101021e00f8e7b1d82021a01fc01f1cf63b04833803f010f035474887a9019e269c7768098807f005c00f90670bb201342a08e7b0e0a02ec4e889d91f923d547af89f10cf23ec4750803f20fe02060bd82f919fd00fe0088f7f1d5a13ac0b380c0803f39ec01f80370286007c2a085d100be05b44d389a91dda307c0fd910a80bf) (ReplayFast.packedGroup 6 0x291c4d389ff1f6200740c481c70045003e00f89a9183e003400e800f1d82042478a401f803a003c73d800d11fa05b441e401d801e007c833400f803e000c08d8021001e069409c801d02b2069c01f9010803b003c00f81aa801f00740068003001e13f4025837f13a216240c28004801f007401085d5003e003c7608f1b1d061b74015839300760bf406a8e7307ce3ab40448dbb08b200a42b881a3041e08ba01dc003004200ac3fd801f0baa3a0c36e800d001e0074040807902360e2c0ef80250f3207b4019807902363b040df80a70ac20bac06b877112422c22015c01f0042175474187130dba0524001800f001a01e408d8c9d134e26a47768963183e00943cc80330baa073402380c30a1e216c0368045059d007601085d500f2046c00f800f001a0a540018397005600cc0a18c9d134e26a44ff8963003a3a0c2bf8313117e1b743c3878d004900ae2ea8fab072e3a0c2bf8313117e1b74101896d1cda42a4516812d019100860018703003e0084015804b01a500ae001800d003e0084015800f00762334040811b0bea06ac0d881390afe2d14581858b0716023c06a402b801a003c001801f004200ec040811b00560e4c02081f90bea15fc0d581b102722d14581838b02020352020c00d0006007c010803b00f2046c4e88f6f035615fc02085f5036204e474d81af11be2cc2020c04b00b900ae0068003003e00843d3802b100a20cc55f89a71dda011c0fc85f5018500ee3d38397212e00ae51e8f55157d0086006800300420e5c7908a43147a27fc7aa812d1f6215fc45f80c88043000c41b801f001e00343d38081004220143ff8393116a00ac01d8005009a00fc020404d845e21240d28a1b097600cc0a185d103da1ab2020c11b02721a8c0598b59160a0e2c0cb8a1a807f2a2c3268176807700ac00187a7106e00843ff88b502360034025857d00ba1624842402b80061e9c41b80210ffe22d4402839300f2046c00f800f001a037c015804b0afa257c02e81c50622057410c87788057003400780810236007c04f857f1696344409c822f034a0e2c50d4021801a003c0408003106e046c00f87a71486291451e8eed13fe307c7aa89b3097e00ec1c9802106860f840ee802b01be151c04f813704e900ae00f800d001e000c41b8fb10afe3f947ab85d1045e212426584bb096e1b140b740219e3604fc0a18ea1034a00ac09c808f02b2008201dc01f14863bb425f8f1b147a3d54006800f0102000c3d38ac3067e051c75083e100560774047806500430554842401f801e003400187a707320514010803b0bb6007c04087030b3641ac020403b80060084006800f007e02042cd89a71352307c4a780490afe1e3c0c983110076042476740478a7e3aa474d403f804215fc010822300061e9c0068145003e012408d83991d821aac7d88de9044e25b2010c00d00060e6401089a71352049c7768c1f148e250c38180411d36011c2ea893d0e261c340268023007d01364d2800f001a3b0478a8ca705f2030c42d82cf021206ea023c003001a00844d38eed12860e640938a470e06010474d909f13621e9c76081ad0b9e3c5478e83e101ce40a2020c5db1e4100fe38188bf017d008e00187a7106620dc74d81c30185008673d81451d822bec0af400f801a000c0088835001e045c08d8123063e03440d080571e1a15e4518400f800620d4008800d0f4e003c01d835d00420e640a2859b213e28bc75c86c3116e008a010c00d0022003c01d80211e3a0f8401f909f11fa419a01fc011029e220c1ae89b1039610d2010c011001e00ec0068003110620d42bf8703116e1e4c0108905020e133201dcec105fa4172011c80120d60d02010ca5f14c612a43ef860b0f01003e0018835002200343d38311063e15fc38188b700b2289451589e912f23d0c40087ff0f1e03941c983990baa011c10c81a30052051c08480d4801b000c7608037001e3a4408d8079009200ec00683110afe22dc0718f9900b10036006800f007e008c76083f303ba00840208003007620d4748811b006e05941718883009a27ac0388b710ece2d02026c07316e21d946f4854f0a8e03b45ae403f8082000c01d8835007e003c1f981dd1d823a4408d82cd026e1e4c5b540418076003c00680410e5240a2020c00300460b2442f403b807e003c1f981dd006e3b04748811b001a000c02082cd0dde04dc026883700761ca47f2404d8dde2164026870d0a921caa026c57f0bc21624002863916890106006800f004606ec006800f00460b2476083f303ba008401f8e91000620dc431811b006e00ec09c807300ce4214765808f1516162c3498d54807f003c1f981dd1d823a4408d800d006e000c0208797007e008401188370bb60b24431803b027201cc0338849210a27ac765808f1516162c7f1868d12721d7c6f6403b8bb615fc5a58b5d13021624105803a8083003c1f981dd1d823a4408d800d000620d402082cd0dde1c643938725026e421445b8b730dd21a4c3dd80b88083003c1f981dd0f4100fe007800d0f2e06ec011403b8d1a062a011c3f303ba3a7c76081db1dea03dc1cf402187e63a7c01c80411e61003e0108003001a008c0078003006e0e6c00687a7035a29147a781b680473a7c01b85e1004500860078003006e0e6c008800d0236088c2bf8313117e040c16c894f0f1a)) (q (ReplayFast.packedGroup 5 0x46c05580a905d607940f58c1105ca00a43d58ecf034a176c02483390069003e0018ec10002001c006807902361bd401981ed001e25840df80a70ac20bac6088510801f0004003831100061d0400986f51d8242a40078561002e0fcc00840178f56050c1ad834307c2004605082e8801f000c006874100020c44003800f12f242a400f859d1d82000c009800d023606fc4b1801100f21bd41f98016802300cc084803707e6176c32881d2801f25e401040018afe000c006807902361bd4760800f0f1a1e4c7ca88990ed61a741758561000225e4008802512ba3edc07180218092007e0848036800301e44b0896d00010046006811b0afe000c37a800f0f1a3b043c988990ed60bac34e85610022007c10485ba803f000c76088990d3a158437a876b05d63e542bf800d00f2046c00e80ab12ba3edc07280e30092007c35187bc803f25e4086401d80063b0444c869d005a19fc0b981d70d460a1a008c07913ba277c7db8f6f0003038c00080aa801f000c3a087030afe003403c811b0f0e1e1445a88b70daa1b5c36c8011003e007426b85bd13ba277c7db8f6f01c60004024800f01ba02a200ec979001a00cc00e80370042003e0018899001a046c37a8dbb001e15844b389e70b790086084800c803f25e48548003001a004c29f80050412007401b8143021203541f381e30112128c85f84ba803b050402480a48023000c44c800d00f2046c4b0896d13c2038c000800f0022135c10485bc8023003403c811b00061bd476081ed037e029c2b082eb0ee1003e0018899001a01e408d80130dea0bf41f380891b7634cc22c400d800615fc00e8a25001a1d040e08010801b0074512800f0afe10a41888705001a1e1200ec0032152126400e817511d9007604283e11d82000c0098b2f02661d043d586cb025241e2008c00318c6067a006c6d50d9a000c009857f1d822cbc099804b02ea003428f89a30d95003e0018e6b0dea3b043c687931f95003600180130afe1c140ba804b0a3e3f244ee89d91cda162400280850852125418a8311004e00f4202807d023e086c40581e11132214c030893880070034001803d010639ac2148c63020a3e6c35280cb03fe01a463980f28007003404283e11cd6000c760800f13c604cc2bf88fd134e427c77689ff145e18ec0e087a71f62318c29d91050ee1003e0078003006e22fc008800d010639ac00187a71d823ec46318f9b00de1dc4352805b0d32248448786a9106e176c71e400f801a10a418880031d8206e44d389ff003a22fc0c4876f001d00760068fb118c601ba007c8370a750036006801d003e26a460f8109001a000c007801f024e) (ReplayFast.packedGroup 4 0x45c091823301a23c3402a804f0cd23b1c0c184dc801715ec382801100023c741f08ec11e2a07b4748835b029e0c7c01980031f6202b405385610016147c4e88f55133e014c00b8a270e3225547b840018066004476080790236000427e804b0b12001429f88ed13a227647b78bbb1cda00741f9814b0035000608d857f00f200cc0018fb11d8200045158bad1fe20074009800f140202a43c685610ee2003444c85c10d423a6c28a4013800228ac7f8801d175a000c08d857f00f23ec476081af0ac200343b8880b113100460018012801b007400680030dea14fc00890d7016d0076006803300f2046c1759000802314fc006803300f2046c00186f50476003e001801303ca07b41f384d5114e1162003c00114562eb4001800704120042003c0030e82004c228800d09ae28ac7f88a25215201e408d80ab01520bac0f2800703d610942cd81a4800f000c00983e7114e0e0c22d4001803a27a4001800d001e135c00087410e0615fc08d8eab0a7e3a6c00f800712ce279c2de85bb0eee1a8c72781a4803f000c0078eab1d36010c006802f034a04e40ac40118006003426b857f0236004200ec003001a003c26b857f023625844f080071d5614fc008c5bd0b761e343c9801c800f000c006800f09ae004c2288ec100020c44003874100f2))) (q (q (ReplayFast.packedGroup 3 0x144d28011063e39ec05880011d56015c018854b022a002c087400f800602c40008208800f01ac0b14005802202c408d80790006000426b8fb11d82001c2bf85890096421429f910b13a227647e48f6f1cda277407085bb0b7a086434d878d0f2622643b582eb05e602b40f2825510922e9414940018006004476080011d223c5478e814306b60f8400287410f560d0c4d48c1f02110036087816b022a002e09e8232800b3b0400880011e2a07b400a8ca70006002c29f8541000a14543b387630ae2149c62a82150d26065445b879317d9002e2bd801100023c741f08ca705f23b0478a89a5063e3a4400181df0016) (ReplayFast.packedGroup 2 0x135c22881a120e606740cd87931ee1004e00180b10002252a005c011000a3c744d28ca7063e39ec0588fb100ae0b5c006853100160044058800100063c240028f1d194e3ec416b870d0e261d04381805707f600544d281d508a2160c2c28665112607dc1be82cf0072306409f81470672176c6b9400b8006)) (q (ReplayFast.packedGroup 1 0x478e83e1001e001c02b80190019001e3d6831f1cf611440cd823f1e1a051c80c80070215002e009800b001e00440028f1d07c20c7c00180b10002) (ReplayFast.packedGroup 0 0x12000c00580110162001473d831f134a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok458706 : (runProg 6 (evenMask 217) (s458706,get4 s458706 0) p458706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h55 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2787 55)
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s458706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3021,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z709,Z3756,Z709,Z709⟩,⟨Z1496,Z5217,Z1496,Z1496⟩,⟨Z2234,(R Z5820 u106 106),Z2234,Z2234⟩⟩,⟨⟨(R u65 Z225 65),Z3169,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z814 76),Z4271,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1571,Z5370,Z1571,Z1571⟩,(R u45 Z2395 45)⟩,⟨⟨Z342,Z3284,Z342,Z342⟩,⟨Z1116,(R Z4819 u106 106),Z1116,Z1116⟩,⟨(R u98 Z1750 98),Z5539,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u55 (R u49 Z2576 49) 55)⟩,⟨⟨Z531,Z3422,Z531,Z531⟩,⟨Z1332,Z5077,Z1332,Z1332⟩,⟨(R u55 Z1996 55),Z5700,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u55 Z2808 55)⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z735,Z3818,Z735,Z735⟩,⟨Z1515,Z5245,Z1515,Z1515⟩,⟨Z2254,(R Z5843 u106 106),Z2254,Z2254⟩⟩,⟨⟨Z264,Z3199,Z264,Z264⟩,⟨(R u20 Z941 20),Z4633,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1588,Z5423,Z1588,Z1588⟩,(R u40 Z2452 40)⟩,⟨⟨(R u40 Z363 40),Z3301,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1172,(R Z4852 u106 106),Z1172,Z1172⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,(R u84 Z2669 84)⟩,⟨⟨Z554,Z3553,Z554,Z554⟩,⟨Z1370,Z5113,Z1370,Z1370⟩,⟨(R u40 Z2039 40),Z5746,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z768,Z3854,Z768,Z768⟩,⟨Z1536,Z5286,Z1536,Z1536⟩,⟨(R u76 Z2288 76),Z5864,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z289,(R u55 Z3231 55),Z289,Z289⟩,⟨(R u84 Z1015 84),Z4757,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1605,Z5465,Z1605,Z1605⟩,(R Z2487 u104 104)⟩,⟨⟨(R u1 Z408 1),Z3317,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1259,Z4873,Z1259,Z1259⟩,⟨(R u40 Z1823 40),Z5620,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2750⟩,⟨⟨(R u76 Z610 76),Z3610,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1389,Z5153,Z1389,Z1389⟩,⟨(R u40 Z2055 40),Z5765,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2946⟩⟩,⟨⟨⟨Z141,Z3101,Z141,Z141⟩,⟨Z797,Z3888,Z797,Z797⟩,⟨Z1554,Z5326,Z1554,Z1554⟩,⟨(R u109 Z2326 109),Z5885,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z322,Z3266,Z322,Z322⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4780,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1642,Z5505,Z1642,Z1642⟩,(R u113 Z2508 113)⟩,⟨⟨(R Z480 u12 12),Z3375,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1300,Z4893,Z1300,Z1300⟩,⟨Z1924,Z5642,Z1924,Z1924⟩,Z2775⟩,⟨⟨(R u109 Z664 109),Z3691,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨Z2209,Z5792,Z2209,Z2209⟩,Z2976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3025,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z714,Z3765,Z714,Z714⟩,⟨Z1503,Z5221,Z1503,Z1503⟩,⟨Z2238,Z5826,Z2238,Z2238⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3181,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z818,Z4415,Z818,Z818⟩,⟨Z1575,Z5378,Z1575,Z1575⟩,(R u109 Z2411 109)⟩,⟨⟨Z346,Z3288,Z346,Z346⟩,⟨Z1120,Z4823,Z1120,Z1120⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5555,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z536 u12 12),Z3428,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1336,Z5094,Z1336,Z1336⟩,⟨(R (R Z2026 u104 104) u119 119),Z5713,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,(R u55 Z2812 55)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3047,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z752,Z3823,Z752,Z752⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨(R Z2264 u12 12),(R Z5849 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨Z269,Z3205,Z269,Z269⟩,⟨(R u84 Z970 84),Z4675,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1592,Z5434,Z1592,Z1592⟩,Z2458⟩,⟨⟨Z382,Z3305,Z382,Z382⟩,⟨(R u84 Z1214 84),Z4857,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1798,Z5582,Z1798,Z1798⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 Z594 76),Z3560,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1377,Z5123,Z1377,Z1377⟩,⟨(R u40 Z2043 40),Z5751,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z773,Z3858,Z773,Z773⟩,⟨Z1541,Z5291,Z1541,Z1541⟩,⟨(R u109 Z2313 109),Z5868,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z295,Z3243,Z295,Z295⟩,⟨(R u84 Z1019 84),(R Z4761 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1616,Z5480,Z1616,Z1616⟩,(R u49 Z2493 49)⟩,⟨⟨(R u65 Z437 65),Z3321,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1264,Z4879,Z1264,Z1264⟩,⟨Z1852,Z5626,Z1852,Z1852⟩,Z2754⟩,⟨⟨(R u76 Z615 76),Z3615,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1393,Z5160,Z1393,Z1393⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2958⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u45 Z3108 45),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z801,Z4015,Z801,Z801⟩,⟨Z1558,Z5341,Z1558,Z1558⟩,⟨(R u45 Z2333 45),Z5890,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z326,Z3271,Z326,Z326⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4790,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1647,(R Z5514 u106 106),Z1647,Z1647⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨Z1315,Z4897,Z1315,Z1315⟩,⟨(R Z1949 u34 34),Z5646,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2781⟩,⟨⟨Z683,Z3699,Z683,Z683⟩,⟨Z1476,Z5187,Z1476,Z1476⟩,⟨Z2218,(R Z5801 u106 106),Z2218,Z2218⟩,Z2994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3030,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z720,Z3773,Z720,Z720⟩,⟨Z1507,Z5233,Z1507,Z1507⟩,⟨Z2242,Z5830,Z2242,Z2242⟩⟩,⟨⟨Z247,Z3188,Z247,Z247⟩,⟨Z823,Z4455,Z823,Z823⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,(R u109 Z2421 109)⟩,⟨⟨Z350,Z3293,Z350,Z350⟩,⟨Z1129,(R Z4831 u106 106),Z1129,Z1129⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5563,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u76 Z541 76),Z3460,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1340,Z5101,Z1340,Z1340⟩,⟨(R u40 Z2031 40),Z5727,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u55 (R u40 Z2843 40) 55)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3051,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z757,Z3843,Z757,Z757⟩,⟨Z1523,Z5269,Z1523,Z1523⟩,⟨(R Z2268 u12 12),Z5855,(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨Z273,Z3209,Z273,Z273⟩,⟨(R u20 Z1006 20),Z4699,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1597,Z5439,Z1597,Z1597⟩,Z2473⟩,⟨⟨Z393,Z3309,Z393,Z393⟩,⟨(R u84 Z1221 84),Z4862,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1808,Z5592,Z1808,Z1808⟩,(R u113 Z2712 113)⟩,⟨⟨(R u76 Z598 76),Z3598,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1381,Z5140,Z1381,Z1381⟩,⟨(R u40 Z2047 40),Z5755,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3089,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z777,Z3874,Z777,Z777⟩,⟨Z1546,Z5303,Z1546,Z1546⟩,⟨(R u109 Z2317 109),Z5874,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z299,Z3256,Z299,Z299⟩,⟨(R u85 Z1051 85),Z4766,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1630,Z5485,Z1630,Z1630⟩,(R u49 Z2497 49)⟩,⟨⟨(R u65 Z446 65),Z3325,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1283 u81 81),(R Z4884 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z1869 u104 104),(R Z5633 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2758⟩,⟨⟨(R u109 Z648 109),Z3644,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5166,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2152,Z5781,Z2152,Z2152⟩,Z2966⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R u109 Z3141 109),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z805,Z4033,Z805,Z805⟩,⟨Z1562,(R Z5356 u106 106),Z1562,Z1562⟩,(R u109 Z2359 109)⟩,⟨⟨Z331,Z3276,Z331,Z331⟩,⟨(R u85 Z1105 85),Z4803,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1653,Z5518,Z1653,Z1653⟩,(R u113 Z2550 113)⟩,⟨⟨(R u76 Z496 76),Z3388,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1321,Z4901,Z1321,Z1321⟩,⟨(R u98 Z1967 98),Z5652,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2785⟩,⟨⟨Z693,Z3725,Z693,Z693⟩,⟨(R u85 Z1482 85),Z5195,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2222,Z5807,Z2222,Z2222⟩,(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3035,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z724,Z3813,Z724,Z724⟩,⟨Z1511,Z5241,Z1511,Z1511⟩,⟨Z2247,Z5835,Z2247,Z2247⟩⟩,⟨⟨Z259,Z3195,Z259,Z259⟩,⟨(R u84 Z920 84),Z4575,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1583,Z5404,Z1583,Z1583⟩,Z2433⟩,⟨⟨Z355,Z3297,Z355,Z355⟩,⟨Z1163,Z4835,Z1163,Z1163⟩,⟨Z1783,(R Z5569 u106 106),Z1783,Z1783⟩,(R u84 Z2661 84)⟩,⟨⟨(R u76 Z546 76),Z3471,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1357,Z5107,Z1357,Z1357⟩,⟨(R u40 Z2035 40),(R Z5734 u106 106),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3058,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z761,Z3849,Z761,Z761⟩,⟨Z1527,(R Z5278 u106 106),Z1527,Z1527⟩,⟨(R u76 Z2277 76),Z5859,(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨Z285,Z3218,Z285,Z285⟩,⟨(R u84 Z1010 84),Z4717,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1601,Z5456,Z1601,Z1601⟩,(R Z2483 u104 104)⟩,⟨⟨(R Z403 u104 104),Z3313,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1235,(R Z4869 u106 106),Z1235,Z1235⟩,⟨(R Z1814 u97 97),Z5612,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u76 Z604 76),Z3604,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨(R u40 Z2051 40),Z5760,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3095,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z786,Z3881,Z786,Z786⟩,⟨Z1550,Z5309,Z1550,Z1550⟩,⟨(R u109 Z2321 109),Z5879,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z308,(R Z3261 u119 119),Z308,Z308⟩,⟨(R u85 Z1063 85),Z4773,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1638,Z5498,Z1638,Z1638⟩,(R u49 Z2501 49)⟩,⟨⟨Z455,Z3334,Z455,Z455⟩,⟨Z1288,Z4889,Z1288,Z1288⟩,⟨(R u109 Z1906 109),Z5638,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2768⟩,⟨⟨(R u109 Z657 109),Z3651,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1435 84),(R Z5173 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2198,Z5785,Z2198,Z2198⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u109 Z3151 109),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z810 76),Z4195,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1566,(R Z5366 u106 106),Z1566,Z1566⟩,(R Z2381 u106 106)⟩,⟨⟨Z335,Z3280,Z335,Z335⟩,⟨(R u85 Z1109 85),Z4812,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1657,(R Z5525 u106 106),Z1657,Z1657⟩,(R u113 Z2555 113)⟩,⟨⟨Z512,Z3415,Z512,Z512⟩,⟨Z1326,Z5067,Z1326,Z1326⟩,⟨Z1977,Z5676,Z1977,Z1977⟩,(R u55 Z2797 55)⟩,⟨⟨Z702,Z3730,Z702,Z702⟩,⟨(R u85 Z1487 85),Z5212,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2229,Z5813,Z2229,Z2229⟩,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3022,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z710,Z3758,Z710,Z710⟩,⟨Z1500,Z5218,Z1500,Z1500⟩,⟨Z2235,Z5823,Z2235,Z2235⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3171,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u76 Z815 76),Z4279,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1572,Z5371,Z1572,Z1572⟩,(R u45 Z2396 45)⟩,⟨⟨Z343,Z3285,Z343,Z343⟩,⟨Z1117,Z4820,Z1117,Z1117⟩,⟨(R u98 Z1751 98),Z5549,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R Z533 u12 12),Z3424,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1333,Z5080,Z1333,Z1333⟩,⟨Z2016,Z5708,Z2016,Z2016⟩,(R u55 Z2809 55)⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z741,Z3820,Z741,Z741⟩,⟨Z1516,Z5246,Z1516,Z1516⟩,⟨Z2256,(R Z5844 u106 106),Z2256,Z2256⟩⟩,⟨⟨Z265,Z3200,Z265,Z265⟩,⟨(R u84 Z967 84),Z4635,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1589,(R Z5424 u106 106),Z1589,Z1589⟩,(R u40 Z2453 40)⟩,⟨⟨(R u40 Z368 40),Z3302,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1180 u119 119),Z4853,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1791,Z5578,Z1791,Z1791⟩,(R u84 Z2670 84)⟩,⟨⟨Z564,Z3555,Z564,Z564⟩,⟨Z1371,Z5114,Z1371,Z1371⟩,⟨(R u40 Z2040 40),Z5747,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R Z2892 u104 104)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3081,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z770,Z3855,Z770,Z770⟩,⟨Z1537,Z5287,Z1537,Z1537⟩,⟨(R Z2289 u106 106),Z5865,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨Z291,Z3234,Z291,Z291⟩,⟨(R u84 Z1016 84),Z4758,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,(R u49 Z2490 49)⟩,⟨⟨(R u1 Z414 1),Z3318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1260,(R Z4876 u106 106),Z1260,Z1260⟩,⟨(R u98 Z1846 98),Z5621,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2751⟩,⟨⟨(R u76 Z612 76),Z3611,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1390,Z5155,Z1390,Z1390⟩,⟨(R u40 Z2056 40),Z5766,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2949⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3102,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z798 u12 12),Z3889,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1555,Z5327,Z1555,Z1555⟩,⟨(R u109 Z2327 109),Z5886,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z323,Z3267,Z323,Z323⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4781,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1644,Z5507,Z1644,Z1644⟩,(R u113 Z2511 113)⟩,⟨⟨(R Z481 u12 12),Z3376,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1305,Z4894,Z1305,Z1305⟩,⟨(R u40 Z1927 40),Z5643,(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z2776⟩,⟨⟨Z665,Z3692,Z665,Z665⟩,⟨Z1448,Z5183,Z1448,Z1448⟩,⟨Z2212,(R Z5797 u106 106),Z2212,Z2212⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3026,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,Z3767,Z715,Z715⟩,⟨Z1504,Z5224,Z1504,Z1504⟩,⟨Z2239,Z5827,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z233 65),Z3182,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z820 76),(R Z4443 u106 106),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1576,Z5382,Z1576,Z1576⟩,(R u109 Z2412 109)⟩,⟨⟨Z347,Z3290,Z347,Z347⟩,⟨Z1121,Z4825,Z1121,Z1121⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z5559 u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z537 u12 12),Z3430,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1337,Z5096,Z1337,Z1337⟩,⟨(R (R Z2027 u104 104) u119 119),Z5720,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,(R u55 Z2813 55)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3048,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z753,Z3824,Z753,Z753⟩,⟨Z1520,Z5266,Z1520,Z1520⟩,⟨(R Z2265 u12 12),(R Z5851 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩⟩,⟨⟨Z270,Z3206,Z270,Z270⟩,⟨(R u84 Z971 84),Z4677,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1593,Z5435,Z1593,Z1593⟩,Z2467⟩,⟨⟨Z384,Z3306,Z384,Z384⟩,⟨(R u84 Z1215 84),Z4858,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,Z2675⟩,⟨⟨(R u76 Z595 76),Z3561,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1378,Z5124,Z1378,Z1378⟩,⟨(R u40 Z2044 40),Z5752,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3085,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z774,Z3861,Z774,Z774⟩,⟨Z1543,(R Z5294 u106 106),Z1543,Z1543⟩,⟨(R u109 Z2314 109),Z5870,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z296,Z3244,Z296,Z296⟩,⟨(R u84 Z1020 84),Z4762,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1618,Z5482,Z1618,Z1618⟩,(R u49 Z2494 49)⟩,⟨⟨(R u65 Z440 65),Z3322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1267,Z4880,Z1267,Z1267⟩,⟨Z1853,Z5628,Z1853,Z1853⟩,Z2755⟩,⟨⟨(R u76 Z616 76),Z3619,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u20 Z1403 20),Z5161,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u109 Z2122 109),Z5775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2959⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u45 Z3121 45),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z802 u12 12),Z4017,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1559,(R Z5345 u106 106),Z1559,Z1559⟩,(R u45 Z2336 45)⟩,⟨⟨Z328,Z3272,Z328,Z328⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨Z1648,Z5515,Z1648,Z1648⟩,Z2522⟩,⟨⟨(R Z485 u12 12),Z3384,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1317,Z4898,Z1317,Z1317⟩,⟨(R u98 Z1956 98),Z5647,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2782⟩,⟨⟨Z685,Z3710,Z685,Z685⟩,⟨Z1477,Z5188,Z1477,Z1477⟩,⟨Z2219,Z5803,Z2219,Z2219⟩,(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3031,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z721,Z3774,Z721,Z721⟩,⟨Z1508,Z5236,Z1508,Z1508⟩,⟨Z2243,Z5832,Z2243,Z2243⟩⟩,⟨⟨Z249,Z3189,Z249,Z249⟩,⟨Z827,(R Z4527 u106 106),Z827,Z827⟩,⟨Z1580,Z5391,Z1580,Z1580⟩,(R u109 Z2422 109)⟩,⟨⟨Z351,Z3294,Z351,Z351⟩,⟨(R u55 Z1149 55),Z4832,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,(R u113 Z2617 113)⟩,⟨⟨(R u76 Z542 76),Z3467,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1341,Z5103,Z1341,Z1341⟩,⟨(R u40 Z2032 40),Z5728,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u55 (R u40 Z2848 40) 55)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3052,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z3845,Z758,Z758⟩,⟨Z1524,Z5272,Z1524,Z1524⟩,⟨Z2273,Z5856,Z2273,Z2273⟩⟩,⟨⟨Z276,Z3210,Z276,Z276⟩,⟨(R u84 Z1007 84),Z4709,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1598,Z5442,Z1598,Z1598⟩,Z2477⟩,⟨⟨Z400,Z3310,Z400,Z400⟩,⟨(R u84 Z1225 84),Z4863,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1809,Z5602,Z1809,Z1809⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 Z601 76),Z3599,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1382,(R Z5141 u106 106),Z1382,Z1382⟩,⟨(R u40 Z2048 40),Z5756,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z780,Z3875,Z780,Z780⟩,⟨Z1547,Z5304,Z1547,Z1547⟩,⟨(R u109 Z2318 109),Z5875,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z300,(R Z3258 u119 119),Z300,Z300⟩,⟨(R u85 Z1052 85),Z4767,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1633,Z5487,Z1633,Z1633⟩,(R u49 Z2498 49)⟩,⟨⟨(R u65 Z447 65),Z3326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1285 u81 81),(R Z4885 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1871,(R Z5634 u106 106),Z1871,Z1871⟩,Z2759⟩,⟨⟨(R u109 Z651 109),Z3645,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1429 84),Z5168,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2157 u34 34),Z5782,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2967⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u109 Z3143 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z807,Z4035,Z807,Z807⟩,⟨Z1563,Z5363,Z1563,Z1563⟩,(R u109 Z2363 109)⟩,⟨⟨Z332,Z3277,Z332,Z332⟩,⟨(R u85 Z1106 85),Z4805,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1654,Z5519,Z1654,Z1654⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u76 Z497 76),Z3390,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1322,Z4902,Z1322,Z1322⟩,⟨(R u98 Z1968 98),(R Z5656 u106 106),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2786⟩,⟨⟨Z698,Z3726,Z698,Z698⟩,⟨(R u85 Z1484 85),Z5197,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2223,Z5808,Z2223,Z2223⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3037,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z729,Z3814,Z729,Z729⟩,⟨Z1512,Z5242,Z1512,Z1512⟩,⟨Z2248,Z5836,Z2248,Z2248⟩⟩,⟨⟨Z261,Z3196,Z261,Z261⟩,⟨(R u84 Z923 84),Z4605,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1584,Z5408,Z1584,Z1584⟩,Z2435⟩,⟨⟨(R u40 Z357 40),Z3298,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u85 Z1166 85),Z4837,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1786,(R Z5571 u106 106),Z1786,Z1786⟩,(R u84 Z2663 84)⟩,⟨⟨(R u76 Z548 76),Z3472,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1360,(R Z5108 u106 106),Z1360,Z1360⟩,⟨(R u40 Z2036 40),Z5739,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3064,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z762,Z3850,Z762,Z762⟩,⟨Z1529,Z5281,Z1529,Z1529⟩,⟨Z2285,Z5860,Z2285,Z2285⟩⟩,⟨⟨Z286,(R u55 Z3220 55),Z286,Z286⟩,⟨(R u84 Z1011 84),Z4719,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1602,Z5459,Z1602,Z1602⟩,Z2484⟩,⟨⟨(R Z404 u104 104),Z3314,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1236,Z4870,Z1236,Z1236⟩,⟨(R Z1815 u97 97),Z5613,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2734⟩,⟨⟨(R u76 Z606 76),Z3606,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1386,Z5146,Z1386,Z1386⟩,⟨(R u40 Z2052 40),Z5762,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3097,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z791,Z3882,Z791,Z791⟩,⟨Z1551,Z5314,Z1551,Z1551⟩,⟨(R u109 Z2322 109),Z5880,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z309,(R Z3262 u119 119),Z309,Z309⟩,⟨(R u85 Z1064 85),Z4775,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1639,Z5499,Z1639,Z1639⟩,(R u49 Z2505 49)⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨Z1294,Z4890,Z1294,Z1294⟩,⟨(R u109 Z1911 109),Z5639,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2770⟩,⟨⟨(R u109 Z659 109),Z3671,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5174 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2199,Z5787,Z2199,Z2199⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3153,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z811,Z4217,Z811,Z811⟩,⟨Z1567,Z5367,Z1567,Z1567⟩,Z2382⟩,⟨⟨Z336,Z3281,Z336,Z336⟩,⟨(R u85 Z1110 85),Z4813,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1658,Z5527,Z1658,Z1658⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z525,Z3417,Z525,Z525⟩,⟨Z1327,Z5070,Z1327,Z1327⟩,⟨(R u55 (R u40 Z1983 40) 55),Z5683,(R u55 (R u40 Z1983 40) 55),(R u55 (R u40 Z1983 40) 55)⟩,(R u55 Z2804 55)⟩,⟨⟨Z703,Z3732,Z703,Z703⟩,⟨(R u85 Z1488 85),Z5213,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2230,Z5815,Z2230,Z2230⟩,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z711,Z3760,Z711,Z711⟩,⟨Z1501,Z5219,Z1501,Z1501⟩,⟨Z2236,Z5824,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z227 65),Z3173,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z816 76),Z4365,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1573,Z5372,Z1573,Z1573⟩,(R u109 Z2409 109)⟩,⟨⟨Z344,Z3286,Z344,Z344⟩,⟨Z1118,Z4821,Z1118,Z1118⟩,⟨(R u98 Z1754 98),Z5550,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨(R Z534 u12 12),Z3425,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1334,Z5086,Z1334,Z1334⟩,⟨Z2021,Z5709,Z2021,Z2021⟩,(R u55 Z2810 55)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3044,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z742,Z3821,Z742,Z742⟩,⟨Z1517,Z5255,Z1517,Z1517⟩,⟨Z2259,(R Z5847 u106 106),Z2259,Z2259⟩⟩,⟨⟨Z267,Z3201,Z267,Z267⟩,⟨(R u84 Z968 84),Z4637,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1590,Z5428,Z1590,Z1590⟩,Z2454⟩,⟨⟨Z380,Z3303,Z380,Z380⟩,⟨(R u84 Z1209 84),Z4854,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1796,Z5579,Z1796,Z1796⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z592 76),Z3557,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,(R Z5120 u106 106),Z1373,Z1373⟩,⟨(R u40 Z2041 40),Z5748,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2893⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3082,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z771,Z3856,Z771,Z771⟩,⟨Z1539,Z5288,Z1539,Z1539⟩,⟨(R u45 Z2307 45),Z5866,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z293,Z3238,Z293,Z293⟩,⟨(R u84 Z1017 84),Z4759,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1609,Z5472,Z1609,Z1609⟩,(R u49 Z2491 49)⟩,⟨⟨(R u1 Z420 1),Z3319,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1261,Z4877,Z1261,Z1261⟩,⟨(R u98 Z1847 98),Z5622,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2752⟩,⟨⟨(R u76 Z613 76),Z3612,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1391,(R Z5158 u106 106),Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5767,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2952⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3103,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z799 u12 12),Z3890,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1556,Z5329,Z1556,Z1556⟩,⟨(R u109 Z2328 109),Z5888,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z324,Z3268,Z324,Z324⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4788,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1645,Z5508,Z1645,Z1645⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z482 u12 12),Z3378,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1307,Z4895,Z1307,Z1307⟩,⟨(R u40 Z1938 40),Z5644,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z2778⟩,⟨⟨Z671,Z3694,Z671,Z671⟩,⟨Z1474,Z5184,Z1474,Z1474⟩,⟨Z2215,(R Z5798 u106 106),Z2215,Z2215⟩,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3028,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z718,Z3769,Z718,Z718⟩,⟨Z1505,(R Z5228 u106 106),Z1505,Z1505⟩,⟨Z2240,Z5828,Z2240,Z2240⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3185,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u76 Z821 76),Z4449,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1577,Z5386,Z1577,Z1577⟩,(R u109 Z2419 109)⟩,⟨⟨Z348,Z3291,Z348,Z348⟩,⟨Z1122,Z4828,Z1122,Z1122⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5560,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 Z2604 113)⟩,⟨⟨Z538,Z3451,Z538,Z538⟩,⟨Z1338,Z5097,Z1338,Z1338⟩,⟨(R (R Z2028 u104 104) u119 119),Z5721,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,Z2840⟩⟩,⟨⟨⟨Z35,Z3049,Z35,Z35⟩,⟨Z755,Z3825,Z755,Z755⟩,⟨Z1521,Z5267,Z1521,Z1521⟩,⟨(R Z2266 u12 12),Z5853,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z271,Z3207,Z271,Z271⟩,⟨(R Z988 u81 81),Z4683,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1594,Z5437,Z1594,Z1594⟩,Z2468⟩,⟨⟨Z387,Z3307,Z387,Z387⟩,⟨(R u84 Z1219 84),Z4859,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1800,Z5584,Z1800,Z1800⟩,Z2681⟩,⟨⟨(R u76 Z596 76),Z3568,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1379,(R Z5131 u106 106),Z1379,Z1379⟩,⟨(R u40 Z2045 40),Z5753,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3086,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z775,Z3866,Z775,Z775⟩,⟨Z1544,Z5299,Z1544,Z1544⟩,⟨(R u109 Z2315 109),Z5871,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z297,Z3247,Z297,Z297⟩,⟨(R u84 Z1021 84),Z4763,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1622,Z5483,Z1622,Z1622⟩,(R u49 Z2495 49)⟩,⟨⟨(R u65 Z441 65),Z3323,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1273,Z4881,Z1273,Z1273⟩,⟨(R u98 Z1858 98),Z5629,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2756⟩,⟨⟨(R u76 Z617 76),Z3620,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u20 Z1405 20),Z5163,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5779,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2962⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R u109 Z3134 109),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z803 u12 12),Z4019,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1560,Z5346,Z1560,Z1560⟩,(R u109 Z2357 109)⟩,⟨⟨Z329,Z3273,Z329,Z329⟩,⟨Z1096,Z4800,Z1096,Z1096⟩,⟨Z1651,Z5516,Z1651,Z1651⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z486 76),Z3385,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1318,Z4899,Z1318,Z1318⟩,⟨(R u98 Z1957 98),Z5649,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2783⟩,⟨⟨Z688,Z3716,Z688,Z688⟩,⟨(R u85 Z1478 85),Z5189,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3032,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z722,Z3810,Z722,Z722⟩,⟨Z1509,Z5239,Z1509,Z1509⟩,⟨Z2244,Z5833,Z2244,Z2244⟩⟩,⟨⟨Z250,Z3191,Z250,Z250⟩,⟨(R u49 (R u1 Z850 1) 49),Z4557,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,Z5393,Z1581,Z1581⟩,(R u109 Z2423 109)⟩,⟨⟨Z352,Z3295,Z352,Z352⟩,⟨(R u85 Z1157 85),Z4833,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1770,(R Z5566 u106 106),Z1770,Z1770⟩,(R Z2626 u119 119)⟩,⟨⟨(R u76 Z544 76),Z3469,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨(R u40 Z2033 40),Z5729,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u40 Z2854 40)⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3053,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z759,Z3847,Z759,Z759⟩,⟨Z1525,Z5273,Z1525,Z1525⟩,⟨(R u76 Z2275 76),Z5857,(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨Z277,Z3211,Z277,Z277⟩,⟨(R u84 Z1008 84),Z4711,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1599,Z5453,Z1599,Z1599⟩,Z2480⟩,⟨⟨(R Z401 u104 104),Z3311,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u84 Z1226 84),Z4864,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1812 u97 97),Z5604,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R u76 Z602 76),Z3601,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1383,Z5142,Z1383,Z1383⟩,⟨(R u40 Z2049 40),Z5757,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3091,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z781,Z3879,Z781,Z781⟩,⟨Z1548,Z5305,Z1548,Z1548⟩,⟨(R u109 Z2319 109),Z5876,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z302,(R Z3259 u119 119),Z302,Z302⟩,⟨(R u85 Z1053 85),Z4769,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1635,(R Z5493 u106 106),Z1635,Z1635⟩,(R u49 Z2499 49)⟩,⟨⟨(R u65 Z449 65),Z3327,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1286 u81 81),(R Z4886 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u109 Z1899 109),(R Z5635 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2760⟩,⟨⟨(R u109 Z653 109),Z3647,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 Z1431 84),Z5169,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,Z2968⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R u109 Z3145 109),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u76 Z808 76),Z4157,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1564,Z5364,Z1564,Z1564⟩,(R u109 Z2364 109)⟩,⟨⟨Z333,Z3278,Z333,Z333⟩,⟨(R u85 Z1107 85),Z4808,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1655,Z5522,Z1655,Z1655⟩,(R u113 Z2553 113)⟩,⟨⟨(R u76 Z499 76),Z3412,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1323,Z5058,Z1323,Z1323⟩,⟨(R u98 Z1969 98),Z5658,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u55 Z2795 55)⟩,⟨⟨Z699,Z3727,Z699,Z699⟩,⟨Z1485,Z5209,Z1485,Z1485⟩,⟨Z2224,Z5811,Z2224,Z2224⟩,Z3003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z730,Z3816,Z730,Z730⟩,⟨Z1513,Z5243,Z1513,Z1513⟩,⟨Z2250,(R Z5839 u106 106),Z2250,Z2250⟩⟩,⟨⟨Z262,Z3197,Z262,Z262⟩,⟨(R u84 Z924 84),Z4607,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1586,Z5409,Z1586,Z1586⟩,(R u40 Z2440 40)⟩,⟨⟨(R u40 Z360 40),Z3299,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u85 Z1167 85),Z4841,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1787,Z5573,Z1787,Z1787⟩,(R u84 Z2664 84)⟩,⟨⟨Z550,Z3473,Z550,Z550⟩,⟨Z1366,Z5110,Z1366,Z1366⟩,⟨(R u40 Z2037 40),Z5743,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R (R Z2889 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3077,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z764,Z3852,Z764,Z764⟩,⟨Z1533,Z5282,Z1533,Z1533⟩,⟨(R u76 Z2286 76),Z5861,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z287,(R u55 Z3226 55),Z287,Z287⟩,⟨(R u84 Z1012 84),Z4723,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1603,Z5463,Z1603,Z1603⟩,(R Z2485 u104 104)⟩,⟨⟨(R Z405 u104 104),Z3315,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1256,Z4871,Z1256,Z1256⟩,⟨(R Z1817 u97 97),Z5616,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2745⟩,⟨⟨(R u76 Z607 76),Z3608,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1387,Z5147,Z1387,Z1387⟩,⟨(R u40 Z2053 40),Z5763,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3099,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z792,Z3886,Z792,Z792⟩,⟨Z1552,Z5316,Z1552,Z1552⟩,⟨(R u109 Z2323 109),Z5881,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z320,(R Z3263 u119 119),Z320,Z320⟩,⟨(R u85 Z1065 85),Z4776,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1640,Z5500,Z1640,Z1640⟩,(R u113 Z2506 113)⟩,⟨⟨Z466,Z3372,Z466,Z466⟩,⟨Z1295,Z4891,Z1295,Z1295⟩,⟨(R u109 Z1912 109),Z5640,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2772⟩,⟨⟨(R u109 Z660 109),Z3689,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1438 84),(R Z5175 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2203,Z5790,Z2203,Z2203⟩,Z2972⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3158,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z812,Z4219,Z812,Z812⟩,⟨Z1568,Z5368,Z1568,Z1568⟩,(R u45 Z2383 45)⟩,⟨⟨Z340,Z3282,Z340,Z340⟩,⟨(R u85 Z1111 85),Z4817,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z529,Z3418,Z529,Z529⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨(R u40 Z1984 40),(R Z5688 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u55 Z2805 55)⟩,⟨⟨Z705,Z3733,Z705,Z705⟩,⟨(R u85 Z1490 85),Z5214,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2232,(R Z5817 u106 106),Z2232,Z2232⟩,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3024,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z713,Z3764,Z713,Z713⟩,⟨Z1502,Z5220,Z1502,Z1502⟩,⟨Z2237,Z5825,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z231 65),Z3176,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z817,Z4367,Z817,Z817⟩,⟨Z1574,Z5374,Z1574,Z1574⟩,(R u109 Z2410 109)⟩,⟨⟨Z345,Z3287,Z345,Z345⟩,⟨Z1119,Z4822,Z1119,Z1119⟩,⟨(R u98 Z1757 98),(R Z5552 u106 106),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R Z535 u12 12),Z3427,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨(R (R Z2024 u104 104) u119 119),Z5712,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,(R u55 Z2811 55)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3046,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z748,Z3822,Z748,Z748⟩,⟨Z1518,Z5260,Z1518,Z1518⟩,⟨Z2263,(R Z5848 u106 106),Z2263,Z2263⟩⟩,⟨⟨Z268,Z3202,Z268,Z268⟩,⟨(R u84 Z969 84),(R Z4659 u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1591,Z5430,Z1591,Z1591⟩,(R u40 Z2455 40)⟩,⟨⟨Z381,Z3304,Z381,Z381⟩,⟨(R u84 Z1213 84),Z4855,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1797,Z5580,Z1797,Z1797⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 Z593 76),Z3559,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨(R u40 Z2042 40),Z5749,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z88,Z3083,Z88,Z88⟩,⟨Z772,Z3857,Z772,Z772⟩,⟨Z1540,Z5290,Z1540,Z1540⟩,⟨(R u45 Z2312 45),Z5867,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z294,Z3241,Z294,Z294⟩,⟨(R u84 Z1018 84),Z4760,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1610,Z5477,Z1610,Z1610⟩,(R u49 Z2492 49)⟩,⟨⟨(R u65 Z434 65),Z3320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1262,Z4878,Z1262,Z1262⟩,⟨(R u98 Z1848 98),Z5624,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2753⟩,⟨⟨(R u76 Z614 76),Z3613,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨Z2107,(R Z5770 u106 106),Z2107,Z2107⟩,Z2953⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3104,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z800 u12 12),Z3995,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1557,Z5336,Z1557,Z1557⟩,⟨(R u45 Z2330 45),Z5889,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z325,Z3270,Z325,Z325⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4789,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1646,Z5513,Z1646,Z1646⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z483 u12 12),Z3380,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1309,Z4896,Z1309,Z1309⟩,⟨(R u40 Z1940 40),Z5645,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2780⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,⟨(R u85 Z1475 85),Z5185,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2217,(R Z5799 u106 106),Z2217,Z2217⟩,(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3029,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z719,Z3771,Z719,Z719⟩,⟨Z1506,Z5230,Z1506,Z1506⟩,⟨Z2241,Z5829,Z2241,Z2241⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3186,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u76 Z822 76),Z4451,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1578,Z5388,Z1578,Z1578⟩,(R u109 Z2420 109)⟩,⟨⟨Z349,Z3292,Z349,Z349⟩,⟨Z1128,Z4830,Z1128,Z1128⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5562,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u76 Z539 76),Z3452,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1339,Z5099,Z1339,Z1339⟩,⟨(R Z2029 u119 119),Z5726,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u55 Z2842 55)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3050,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z756,Z3842,Z756,Z756⟩,⟨Z1522,Z5268,Z1522,Z1522⟩,⟨(R Z2267 u12 12),Z5854,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z272,Z3208,Z272,Z272⟩,⟨(R u20 Z1000 20),Z4693,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1595,Z5438,Z1595,Z1595⟩,Z2471⟩,⟨⟨Z390,Z3308,Z390,Z390⟩,⟨(R u84 Z1220 84),Z4860,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1801,Z5585,Z1801,Z1801⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨(R u76 Z597 76),Z3579,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1380,Z5138,Z1380,Z1380⟩,⟨(R u40 Z2046 40),(R Z5754 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z776,Z3868,Z776,Z776⟩,⟨Z1545,Z5302,Z1545,Z1545⟩,⟨(R u109 Z2316 109),Z5873,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z298,Z3250,Z298,Z298⟩,⟨(R u84 Z1022 84),Z4764,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1629,Z5484,Z1629,Z1629⟩,(R u49 Z2496 49)⟩,⟨⟨(R u65 Z443 65),Z3324,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1282 u81 81),Z4882,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1859 98),(R Z5632 u106 106),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2757⟩,⟨⟨(R u45 Z622 45),Z3642,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u84 Z1422 84),Z5164,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2139,Z5780,Z2139,Z2139⟩,Z2965⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u109 Z3139 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u76 Z804 76),(R Z4023 u106 106),(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1561,Z5347,Z1561,Z1561⟩,(R u109 Z2358 109)⟩,⟨⟨Z330,Z3274,Z330,Z330⟩,⟨(R u85 Z1104 85),Z4802,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1652,Z5517,Z1652,Z1652⟩,(R u113 Z2549 113)⟩,⟨⟨(R u76 Z488 76),Z3386,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1320,Z4900,Z1320,Z1320⟩,⟨Z1960,Z5651,Z1960,Z1960⟩,Z2784⟩,⟨⟨Z690,Z3724,Z690,Z690⟩,⟨(R u85 Z1481 85),Z5192,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2221,Z5806,Z2221,Z2221⟩,(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3033,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z723,Z3811,Z723,Z723⟩,⟨Z1510,(R Z5240 u106 106),Z1510,Z1510⟩,⟨Z2245,Z5834,Z2245,Z2245⟩⟩,⟨⟨Z258,Z3193,Z258,Z258⟩,⟨(R u20 Z897 20),Z4573,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1582,(R Z5400 u106 106),Z1582,Z1582⟩,(R u109 Z2424 109)⟩,⟨⟨Z353,Z3296,Z353,Z353⟩,⟨(R u85 Z1158 85),Z4834,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1774,(R Z5568 u106 106),Z1774,Z1774⟩,(R u20 Z2648 20)⟩,⟨⟨(R u76 Z545 76),Z3470,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1354,Z5105,Z1354,Z1354⟩,⟨(R u40 Z2034 40),Z5730,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z760,Z3848,Z760,Z760⟩,⟨Z1526,Z5275,Z1526,Z1526⟩,⟨Z2276,Z5858,Z2276,Z2276⟩⟩,⟨⟨Z282,(R u55 Z3216 55),Z282,Z282⟩,⟨(R u84 Z1009 84),Z4715,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1600,Z5455,Z1600,Z1600⟩,(R Z2482 u104 104)⟩,⟨⟨(R Z402 u104 104),Z3312,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u84 Z1227 84),Z4868,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1813 u97 97),Z5609,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u76 Z603 76),Z3602,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1384,Z5143,Z1384,Z1384⟩,⟨(R u40 Z2050 40),Z5758,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3094,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z785,Z3880,Z785,Z785⟩,⟨Z1549,Z5308,Z1549,Z1549⟩,⟨(R u109 Z2320 109),Z5877,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z303,Z3260,Z303,Z303⟩,⟨(R u85 Z1058 85),Z4771,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1636,Z5494,Z1636,Z1636⟩,(R u49 Z2500 49)⟩,⟨⟨(R u65 Z452 65),Z3328,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1287 u81 81),(R Z4888 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u109 Z1905 109),(R Z5636 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2763⟩,⟨⟨(R u109 Z654 109),Z3649,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5170,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2197,Z5784,Z2197,Z2197⟩,Z2969⟩⟩,⟨⟨⟨Z194,(R u109 Z3147 109),Z194,Z194⟩,⟨(R u76 Z809 76),Z4193,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1565,Z5365,Z1565,Z1565⟩,(R u109 Z2365 109)⟩,⟨⟨Z334,Z3279,Z334,Z334⟩,⟨(R u85 Z1108 85),Z4809,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1656,Z5524,Z1656,Z1656⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R Z510 u106 106),Z3413,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1324,Z5062,Z1324,Z1324⟩,⟨(R Z1974 u104 104),Z5668,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u55 Z2796 55)⟩,⟨⟨Z700,Z3729,Z700,Z700⟩,⟨Z1486,Z5211,Z1486,Z1486⟩,⟨Z2225,Z5812,Z2225,Z2225⟩,Z3005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3041,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z732,Z3817,Z732,Z732⟩,⟨Z1514,Z5244,Z1514,Z1514⟩,⟨Z2253,(R Z5840 u106 106),Z2253,Z2253⟩⟩,⟨⟨Z263,Z3198,Z263,Z263⟩,⟨(R Z934 u81 81),Z4611,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1587,Z5410,Z1587,Z1587⟩,(R u40 Z2446 40)⟩,⟨⟨(R u40 Z362 40),Z3300,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u85 Z1169 85),Z4851,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,(R u84 Z2667 84)⟩,⟨⟨Z551,Z3510,Z551,Z551⟩,⟨Z1368,Z5112,Z1368,Z1368⟩,⟨(R u40 Z2038 40),Z5745,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3079,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z767,Z3853,Z767,Z767⟩,⟨Z1535,(R Z5285 u106 106),Z1535,Z1535⟩,⟨(R u76 Z2287 76),Z5863,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z288,(R u55 Z3229 55),Z288,Z288⟩,⟨(R u84 Z1014 84),Z4754,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1604,Z5464,Z1604,Z1604⟩,(R Z2486 u104 104)⟩,⟨⟨Z406,Z3316,Z406,Z406⟩,⟨Z1257,Z4872,Z1257,Z1257⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,Z2748⟩,⟨⟨(R u76 Z609 76),Z3609,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1388,Z5149,Z1388,Z1388⟩,⟨(R u40 Z2054 40),Z5764,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2942⟩⟩,⟨⟨⟨Z139,Z3100,Z139,Z139⟩,⟨Z793,Z3887,Z793,Z793⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z5883,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z321,Z3264,Z321,Z321⟩,⟨(R u85 Z1069 85),Z4779,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1641,Z5502,Z1641,Z1641⟩,(R u113 Z2507 113)⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨Z1298,Z4892,Z1298,Z1298⟩,⟨(R Z1920 u97 97),Z5641,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2774⟩,⟨⟨(R u109 Z663 109),Z3690,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5178,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2206,Z5791,Z2206,Z2206⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3163,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z813,Z4269,Z813,Z813⟩,⟨Z1569,Z5369,Z1569,Z1569⟩,(R u45 Z2394 45)⟩,⟨⟨Z341,Z3283,Z341,Z341⟩,⟨(R u85 Z1112 85),Z4818,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2575⟩,⟨⟨Z530,Z3420,Z530,Z530⟩,⟨Z1331,Z5074,Z1331,Z1331⟩,⟨(R u55 (R u40 Z1987 40) 55),Z5698,(R u55 (R u40 Z1987 40) 55),(R u55 (R u40 Z1987 40) 55)⟩,(R u55 Z2807 55)⟩,⟨⟨Z708,Z3737,Z708,Z708⟩,⟨(R u85 Z1491 85),Z5216,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2233,(R Z5819 u106 106),Z2233,Z2233⟩,Z3020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p458706 ok458706)
