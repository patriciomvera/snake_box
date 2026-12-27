import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s485038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956283609) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 3506559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866551) (lf 9298023803242437673012) (lf 140200551866551) (lf 140200551866551)) (lf 15101321423)) (node (node (lf 7526974222789667537028) (lf 140203773386943) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 9371765723749927010320) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 1008911876090396736) (lf 15638143177) (lf 15638143177)) (lf 1892455)) (node (node (lf 1220755) (lf 3178765) (lf 1220755) (lf 1220755)) (node (lf 134702591025301) (lf 864776895999770652) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 9372026976508780085344) (lf 53331750412305) (lf 53331750412305)) (lf 69826438094895)) (node (node (lf 103914654638221) (lf 3244369) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 864785692092792876) (lf 68723839311901) (lf 68723839311901)) (lf 1777753) (lf 16309182643))) (node (node (node (lf 172037) (lf 16980598971) (lf 172037) (lf 172037)) (node (lf 89464347826477860477239304) (lf 6346382602065745772560) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 70922862583869) (lf 9371810780636921724982) (lf 70922862583869) (lf 70922862583869)) (lf 70925010214945)) (node (node (lf 81605370723245044590043146) (lf 70927023611969) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403384938639) (lf 8855355968876922372112) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448781) (lf 8855355999663247949896) (lf 5436448781) (lf 5436448781)) (lf 15638241481)) (node (node (lf 10537312403) (lf 3277077) (lf 10537312403) (lf 10537312403)) (node (lf 16577405111) (lf 9372026939125384740892) (lf 16577405111) (lf 16577405111)) (node (lf 101553901350691461298454544) (lf 1998964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203773255855)) (node (node (lf 10551960982613777399822) (lf 3440993) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (lf 12691900407449987481672) (lf 136905641205941))) (node (node (node (lf 1006739467) (lf 139105067180221) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009300832780424) (lf 7526983229984559317008) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197695649) (lf 8855446061760190873654) (lf 141300197695649) (lf 141300197695649)) (lf 9445746397716005191888)) (node (node (lf 1187857) (lf 141304359002361) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 9371954874934276915216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062970472298815628) (lf 9150512914241415659596) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 68727060930661)) (node (node (lf 1220745) (lf 3227955) (lf 1220745) (lf 1220745)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (lf 123709085556881) (lf 111225898279995991730552880)) (node (node (lf 35736342749201) (lf 3211631) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356244527) (lf 9298023799943902789678) (lf 35738356244527) (lf 35738356244527)) (lf 1827037) (lf 113039213253971786519461942))) (node (node (node (lf 80999653353768227677749252) (lf 70927023792239) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685025453) (lf 8855220860888101011472) (lf 12685025453) (lf 12685025453)) (node (lf 14430101705) (lf 1135009369000935482) (lf 14430101705) (lf 14430101705)) (lf 1925351)) (node (node (lf 114910844559503) (lf 141303956250817) (lf 114910844559503) (lf 114910844559503)) (node (lf 1089973376620322962) (lf 7600842270470639566876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16040714443) (lf 8855446074954330406990) (lf 16040714443) (lf 16040714443)) (lf 139104127590605)) (node (node (lf 12550643867) (lf 3326271) (lf 12550643867) (lf 12550643867)) (node (lf 12685107355) (lf 9371729710346070769708) (lf 12685107355) (lf 12685107355)) (lf 64327403610133) (lf 8892402629997261095088)) (node (node (lf 15100813471) (lf 3211639) (lf 15100813471) (lf 15100813471)) (node (lf 96111964126363120197550110) (lf 9371909855430677545006) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8389402717) (lf 9372063017957162926262)))) (node (node (node (node (lf 90119) (lf 141303956054201) (lf 90119) (lf 90119)) (node (lf 12148056197) (lf 3244417) (lf 12148056197) (lf 12148056197)) (node (lf 105015642808479) (lf 963869282075836468) (lf 105015642808479) (lf 105015642808479)) (lf 17114587351)) (node (node (lf 7527046286980976582788) (lf 9445881521099197104318) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702671) (lf 7527136352371890192400) (lf 11879702671) (lf 11879702671)) (node (lf 1044953874766045320) (lf 9371909865326282195008) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1908967)) (node (node (lf 1269907) (lf 3293453) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535388905489) (lf 9372081032898448162936) (lf 44535388905489) (lf 44535388905489)) (lf 110621361578709332567638062)) (node (node (lf 121506572181645) (lf 3359063) (lf 121506572181645) (lf 121506572181645)) (node (lf 95507501207548606221221916) (lf 9150449846254446313516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 53332287348809) (lf 68727597867093))) (node (node (node (lf 11074117765) (lf 16846315707) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 7379400270195359711248) (lf 1368201) (lf 1368201)) (node (lf 96718788228421268288241696) (lf 8855364996966898057270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141302345490649)) (node (node (lf 96217938927759) (lf 70926889525345) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834161) (lf 7896134284241535614992) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323595) (lf 1080973869248577608) (lf 130306155323595) (lf 130306155323595)) (lf 1925227)) (node (node (lf 810733704834072708) (lf 3522847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388647) (lf 6715398556030482104350) (lf 12282388647) (lf 12282388647)) (lf 132505178595533) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (node (lf 139101174472877) (lf 7896026214343152943150) (lf 139101174472877) (lf 139101174472877)) (lf 136903762043081) (lf 1117027414004498612))) (node (node (node (lf 13624254603) (lf 141304224653533) (lf 13624254603) (lf 13624254603)) (node (lf 15772115117) (lf 6420241635954756255760) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933595545760) (lf 9372062982216054931510) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9445746397715736690848)) (node (node (lf 44532435656717) (lf 141304358969585) (lf 44532435656717) (lf 44532435656717)) (node (lf 92487031319406406334308386) (lf 9298275985030361579536) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12322848423588720623630) (lf 1144026463994544204) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 68726792233005)) (node (node (lf 1515681) (lf 3522871) (lf 1515681) (lf 1515681)) (node (lf 16711688377) (lf 8265042151815214858270) (lf 16711688377) (lf 16711688377)) (lf 132505178546321) (lf 141303419363537)) (node (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211743) (lf 8855337970971087274030) (lf 35738356211743) (lf 35738356211743)) (lf 1810587) (lf 140204444672243))) (node (node (node (lf 81000834017453136196747268) (lf 115457138711704186634747966) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 810727103401459728) (lf 11611185293) (lf 11611185293)) (node (lf 14362984648) (lf 8855337980866691924032) (lf 14362984648) (lf 14362984648)) (lf 1876069)) (node (node (lf 114909770817677) (lf 9482770506747171700928) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299827) (lf 9371729701549977747484) (lf 64325524299827) (lf 64325524299827)) (node (lf 14966972559) (lf 9298239990318203011150) (lf 14966972559) (lf 14966972559)) (lf 8855504637150434525356)) (node (node (lf 12550627467) (lf 3178821) (lf 12550627467) (lf 12550627467)) (node (lf 16845889723) (lf 7084369473998944649260) (lf 16845889723) (lf 16845889723)) (lf 65427317923927) (lf 1990771)) (node (node (lf 12953329821) (lf 3309943) (lf 12953329821) (lf 12953329821)) (node (lf 96114251527134608588390430) (lf 9298239972726016966702) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101304989) (lf 66528440393817)))) (node (node (node (node (lf 9518673074317735018500) (lf 9187586568371679461560) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12282355879) (lf 963870381587218467) (lf 12282355879) (lf 12282355879)) (node (lf 7084410014100092207262) (lf 9371954894725486215220) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114587295)) (node (node (lf 43431850270727) (lf 70927023841401) (lf 43431850270727) (lf 43431850270727)) (node (lf 131403519221903) (lf 9298023783451228373008) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 9371954901322555981888) (lf 15772262603) (lf 15772262603)) (lf 2023655)) (node (node (lf 14161436819) (lf 3244303) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 9371864809538799108124) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 1310752) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 3227993) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714816837451367415836) (lf 9298059827641410191404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526963769429) (lf 112434676557187077582258228))) (node (node (node (lf 2617368583) (lf 70926889558077) (lf 2617368583) (lf 2617368583)) (node (lf 1351817) (lf 8264843985735028801552) (lf 1351817) (lf 1351817)) (node (lf 106115691421857) (lf 1116992771199762486) (lf 106115691421857) (lf 106115691421857)) (lf 123709890961569)) (node (node (lf 113810124955787) (lf 70926621089857) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702673) (lf 9371873810140984098832) (lf 11879702673) (lf 11879702673)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (lf 15906726091)) (node (node (lf 1499295) (lf 3277089) (lf 1499295) (lf 1499295)) (node (lf 16577454263) (lf 8855220868584682405918) (lf 16577454263) (lf 16577454263)) (lf 114912858284177) (lf 70926084202605)) (node (node (lf 10671579279) (lf 3342691) (lf 10671579279) (lf 10671579279)) (node (lf 7084401006900703232156) (lf 9150422825756193669166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101272265) (lf 66528440377431))) (node (node (node (lf 1269899) (lf 139104664527037) (lf 1269899) (lf 1269899)) (node (lf 102266259734666) (lf 8855211853688846254096) (lf 102266259734666) (lf 102266259734666)) (node (lf 5704884297) (lf 9371810782835944980538) (lf 5704884297) (lf 5704884297)) (lf 942181)) (node (node (lf 79724190736521) (lf 141304358904001) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 7084261378811794538524) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 9371954907919625748556) (lf 131405666967755) (lf 131405666967755)) (lf 110016824868412175078228012)) (node (node (lf 14563942549) (lf 3277117) (lf 14563942549) (lf 14563942549)) (node (lf 33539064487963) (lf 1080950779504394270) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906966672) (lf 132507057856721)) (node (node (lf 10625756967207516225564) (lf 3482023) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638576148527) (lf 9371864819434403758126) (lf 34638576148527) (lf 34638576148527)) (lf 2056403) (lf 136905775440087))) (node (node (node (lf 86321394720901) (lf 141304358985975) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218125) (lf 9371756716550672252944) (lf 15906218125) (lf 15906218125)) (node (lf 1646665) (lf 8855355995265201438784) (lf 1646665) (lf 1646665)) (lf 958565)) (node (node (lf 6493974569610265067656) (lf 9482761497348356702400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101716973740181) (lf 7896026204447548293148) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523156041) (lf 1117024657037197396) (lf 44535523156041) (lf 44535523156041)) (lf 1957999)) (node (node (lf 33537319477269) (lf 3293509) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 8855256905078282829868) (lf 1548349) (lf 1548349)) (lf 14564384979) (lf 16577896691)) (node (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405471) (lf 819754093865517108) (lf 106115691405471) (lf 106115691405471)) (lf 1135030266232406172) (lf 113643749955258445145505848)))) (node (node (node (node (lf 9799024772) (lf 8523833403) (lf 9799024772) (lf 9799024772)) (node (lf 860209) (lf 113255335444515) (lf 860209) (lf 860209)) (node (lf 9371810785588483047582) (lf 864791189650931766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 53332555800657)) (node (node (lf 43433863667727) (lf 70927023808625) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 8855337954478412857360) (lf 12819226767) (lf 12819226767)) (node (lf 1053955576194228362) (lf 9372062987713613070400) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16175145191)) (node (node (lf 10182981059645553156114) (lf 3408145) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105015777091763) (lf 1116978477548601372) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298487368) (lf 1704016) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 132507191861423)) (node (node (lf 1302559) (lf 3473755) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 9298086849239174463532) (lf 139101174472891) (lf 139101174472891)) (lf 12691792317210438565960) (lf 139104933028083))) (node (node (node (lf 1187977) (lf 114852675792889672121417788) (lf 1187977) (lf 1187977)) (node (lf 1908913) (lf 9371648630159615164432) (lf 1908913) (lf 1908913)) (node (lf 141300197744817) (lf 8855401025763917086774) (lf 141300197744817) (lf 141300197744817)) (lf 141302345441489)) (node (node (lf 927828394321764490) (lf 116061638510497148659695680) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686381) (lf 9371909838938003128336) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769868) (lf 9372026963314640552008) (lf 990906280989769868) (lf 990906280989769868)) (lf 1958123)) (node (node (lf 14429708435) (lf 3457321) (lf 14429708435) (lf 14429708435)) (node (lf 12416639157) (lf 810734799982854174) (lf 12416639157) (lf 12416639157)) (lf 123709085556937) (lf 70926084186193)) (node (node (lf 14966579343) (lf 3260781) (lf 14966579343) (lf 14966579343)) (node (lf 9298010295745849426076) (lf 864786791604420654) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1007699) (lf 66528440148023))) (node (node (node (lf 24740957921293) (lf 9445872513900345000124) (lf 24740957921293) (lf 24740957921293)) (node (lf 128655344124042) (lf 7379481334988652527632) (lf 128655344124042) (lf 128655344124042)) (node (lf 1459221259950292996) (lf 8855355991966666555450) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 13060808272824844976162)) (node (node (lf 88520417992841) (lf 141304224751809) (lf 88520417992841) (lf 88520417992841)) (node (lf 837769598330101906) (lf 7084324429206577840156) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448463) (lf 9372062994310682837068) (lf 14027448463) (lf 14027448463)) (lf 130307900154029)) (node (node (lf 3959676955) (lf 3211583) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559963) (lf 7084333445201925619756) (lf 105016045559963) (lf 105016045559963)) (lf 16309182611) (lf 141303419314385)) (node (node (lf 10805829789) (lf 3277173) (lf 10805829789) (lf 10805829789)) (node (lf 34638307647519) (lf 9371873826633658515502) (lf 34638307647519) (lf 34638307647519)) (lf 2056347) (lf 9372063017957968363734))) (node (node (node (lf 112711552868493) (lf 141304358887615) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 819734302656217104) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532535098593320968) (lf 8265069192104676802624) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16443613413)) (node (node (lf 7674638256168252850312) (lf 3260675) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 99517816152213) (lf 837755298235498524) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 9150593984532266614870) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574767)) (node (node (lf 103914654638235) (lf 3490127) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 8264979109117012951084) (lf 35738221977629) (lf 35738221977629)) (lf 1761491) (lf 16846348531)) (node (node (lf 123708011454609) (lf 3416479) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691307167) (lf 8855274923874838855732) (lf 106115691307167) (lf 106115691307167)) (lf 6376054815) (lf 136905775554777))))) (node (node (node (node (node (lf 90117) (lf 141303956283577) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 3539327) (lf 12148121765) (lf 12148121765)) (node (lf 105015911243935) (lf 9371810779537410097204) (lf 105015911243935) (lf 105015911243935)) (lf 17114603743)) (node (node (lf 7527046280383705464964) (lf 9445881521099734106334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 837748701165731856) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564270217) (lf 1080969471202066496) (lf 14564270217) (lf 14564270217)) (lf 7986864231)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 7896071240443822080028) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843434513) (lf 9372063005305799114848) (lf 62127843434513) (lf 62127843434513)) (lf 110621361578709332567834702)) (node (node (lf 121506840682637) (lf 3260753) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 7896071249239915102252) (lf 68723570810925) (lf 68723570810925)) (lf 53332287348821) (lf 9224480056519836713138))) (node (node (node (lf 9463472261) (lf 17114816755) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 6420169578360718196752) (lf 1368229) (lf 1368229)) (node (lf 70922862583841) (lf 918834385179476022) (lf 70922862583841) (lf 70922862583841)) (lf 106390194929471084095537232)) (node (node (lf 81605370723245044590043142) (lf 70926889590897) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 9150503874056812068880) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 9371864833728054919240) (lf 59928820162573) (lf 59928820162573)) (lf 16712081641)) (node (node (lf 10537312389) (lf 3293461) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841255) (lf 9372062967922403770396) (lf 105015642841255) (lf 105015642841255)) (node (lf 101553901350691461164236816) (lf 2015350) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9372026984762366017742)) (node (node (lf 10805829787) (lf 3473761) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021021) (lf 9372080991117006307372) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509769) (lf 1135043461982863588))) (node (node (node (lf 9597722763) (lf 141304224719085) (lf 9597722763) (lf 9597722763)) (node (lf 12550791341) (lf 8264852992934283558928) (lf 12550791341) (lf 12550791341)) (node (lf 141300197630113) (lf 9150593966940080570422) (lf 141300197630113) (lf 141300197630113)) (lf 8302034753247350751392)) (node (node (lf 18143082831885) (lf 141304359002353) (lf 18143082831885) (lf 18143082831885)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 1080976068271833164) (lf 1695823) (lf 1695823)) (lf 68727060930637)) (node (node (lf 1515669) (lf 3277107) (lf 1515669) (lf 1515669)) (node (lf 1515701) (lf 9298023791147809767454) (lf 1515701) (lf 1515701)) (lf 132505178579089) (lf 141303419363565)) (node (node (lf 53328528793617) (lf 3244399) (lf 53328528793617) (lf 53328528793617)) (node (lf 35738356244511) (lf 9371810776238875213870) (lf 35738356244511) (lf 35738356244511)) (lf 1810643) (lf 113038991888536552793096246))) (node (node (node (lf 81000833945388945089052676) (lf 70927023792191) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 9150368766067990708240) (lf 11879686285) (lf 11879686285)) (node (lf 15503843529) (lf 9150593969139103825978) (lf 15503843529) (lf 15503843529)) (lf 1990887)) (node (node (lf 88520417976457) (lf 141303956119745) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 9150593980134220103758) (lf 13893197967) (lf 13893197967)) (lf 139104127590573)) (node (node (lf 10671579275) (lf 3350935) (lf 10671579275) (lf 10671579275)) (node (lf 16845873339) (lf 7084360466799689891884) (lf 16845873339) (lf 16845873339)) (lf 7852433429) (lf 9445818464107209818288)) (node (node (lf 106113677910161) (lf 3228023) (lf 106113677910161) (lf 106113677910161)) (node (lf 96114251527134608856891438) (lf 8855446057362144362542) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510321693) (lf 9372058511608756486326)))) (node (node (node (node (lf 155655) (lf 9445854497302812360920) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 3277185) (lf 15369412773) (lf 15369412773)) (node (lf 140200551833775) (lf 1008905279020630068) (lf 140200551833775) (lf 140200551833775)) (lf 14967038111)) (node (node (lf 1171471) (lf 9445881518900173848766) (lf 1171471) (lf 1171471)) (node (lf 16040468655) (lf 864770298930003984) (lf 16040468655) (lf 16040468655)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (lf 16577847527)) (node (node (lf 1466515) (lf 3326221) (lf 1466515) (lf 1466515)) (node (lf 9002857885867424759956) (lf 9371810766343270563868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 1146892) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332299202606)) (node (node (lf 121508719730829) (lf 3539287) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919687724) (lf 9298023798844391161900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 66526963769431) (lf 68727597867061))) (node (node (node (lf 11074183301) (lf 9372081034555501134010) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 7526974222785304559632) (lf 1908903) (lf 1908903)) (node (lf 96718788228421268288176160) (lf 963870381587464246) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345490641)) (node (node (lf 113810124972175) (lf 70926889525313) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 8265069165716397735952) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082829) (lf 1144024264971288648) (lf 114912724082829) (lf 114912724082829)) (lf 7449976939)) (node (node (lf 1302675) (lf 3178785) (lf 1302675) (lf 1302675)) (node (lf 135801968418983) (lf 6862972508620426952734) (lf 135801968418983) (lf 135801968418983)) (lf 114912858316945) (lf 9372026984762097385646)) (node (node (lf 14966595743) (lf 3228003) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472861) (lf 9371765740242601426990) (lf 139101174472861) (lf 139101174472861)) (lf 14564384969) (lf 1135041812513980596))) (node (node (node (lf 10403045515) (lf 141304224653501) (lf 10403045515) (lf 10403045515)) (node (lf 12550791307) (lf 7084324422609508073488) (lf 12550791307) (lf 12550791307)) (node (lf 9445602264933595480224) (lf 864793388674187322) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9445746396616225063072)) (node (node (lf 82208726765350394861289480) (lf 141304358969569) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 92487031301390908245950482) (lf 9372062961325334003728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 8855401037858544992332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016824881924623630630988)) (node (node (lf 1777825) (lf 3178813) (lf 1777825) (lf 1777825)) (node (lf 2039993) (lf 8855337962174994251806) (lf 2039993) (lf 2039993)) (lf 8855446076609906966728) (lf 141303419363505)) (node (node (lf 53330676293649) (lf 3342703) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356146207) (lf 9371846805035894243374) (lf 35738356146207) (lf 35738356146207)) (lf 1827019) (lf 140204444672231))) (node (node (node (lf 81000834017453136398098436) (lf 115457138711704186634616894) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218149) (lf 7896017190651223769104) (lf 15906218149) (lf 15906218149)) (node (lf 15436726472) (lf 9371846814931498893376) (lf 15436726472) (lf 15436726472)) (lf 860261)) (node (node (lf 114910844559501) (lf 9482770506747171569856) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412501) (lf 6715425576528734748700) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040714383) (lf 9372026966613175435342) (lf 16040714383) (lf 16040714383)) (lf 9298240007368015970476)) (node (node (lf 6862900449933387776138) (lf 3195205) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824091) (lf 7379517379178834346028) (lf 12550824091) (lf 12550824091)) (lf 12618104422856315822162) (lf 7986913395)) (node (node (lf 15100813469) (lf 3342711) (lf 15100813469) (lf 15100813469)) (node (lf 96114251522628260181950494) (lf 9372026949020989390894) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16980353229) (lf 70926621139033)))) (node (node (node (node (lf 1138821) (lf 9445854497302006923448) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1144016568389681187) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751548590) (lf 9298276004821570879540) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9371954918370892693662)) (node (node (lf 25840603766799) (lf 70927023841393) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 9371810759746200797200) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 9298239982621621616704) (lf 13758980235) (lf 13758980235)) (lf 1892519)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 927827290783072284) (lf 65424767508531) (lf 65424767508531)) (node (lf 53331750363153) (lf 1458226) (lf 53331750363153) (lf 53331750363153)) (lf 132507192090799)) (node (node (lf 8117414157133615939724) (lf 3277145) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899516968988) (lf 9371846803936382615596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 66526426865737) (lf 112434528969722038816768052))) (node (node (node (lf 4899086345) (lf 70926889492541) (lf 4899086345) (lf 4899086345)) (node (lf 1908901) (lf 8855139796094808195088) (lf 1908901) (lf 1908901)) (node (lf 141300197744829) (lf 1135007169977679926) (lf 141300197744829) (lf 141300197744829)) (lf 141302345474257)) (node (node (lf 113811198697611) (lf 70926620958785) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686383) (lf 1080943082922999824) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323533) (lf 9298167929425630068808) (lf 130306155323533) (lf 130306155323533)) (lf 1941739)) (node (node (lf 1761439) (lf 3293473) (lf 1761439) (lf 1761439)) (node (lf 16577388711) (lf 9150368773764572102686) (lf 16577388711) (lf 16577388711)) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 12819095707) (lf 3178861) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401697964) (lf 9371783754641110941742) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16711950553) (lf 66528440377399))) (node (node (node (lf 1663115) (lf 139104664395965) (lf 1663115) (lf 1663115)) (node (lf 128655344124076) (lf 9297933711458680799248) (lf 128655344124076) (lf 128655344124076)) (node (lf 6778626121) (lf 8265042167208377647162) (lf 6778626121) (lf 6778626121)) (lf 876647)) (node (node (lf 88520417992845) (lf 141304358772929) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 7526983236581629083676) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 9150666036628746534988) (lf 114912858300559) (lf 114912858300559)) (lf 139104396091627)) (node (node (lf 14563942537) (lf 3309885) (lf 14563942537) (lf 14563942537)) (node (lf 67624059232307) (lf 9298239963929923944478) (lf 67624059232307) (lf 67624059232307)) (lf 8855446076609906933904) (lf 141303419347153)) (node (node (lf 87046201075363972919820304) (lf 3178869) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576148511) (lf 927837186387722286) (lf 34638576148511) (lf 34638576148511)) (lf 1728667) (lf 140204310421719))) (node (node (node (lf 95117487743109) (lf 141304358985967) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812916909) (lf 6863008529720864587792) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 9150503900445091135552) (lf 5973352521) (lf 5973352521)) (lf 827429)) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702591025331) (lf 8855256896282189807644) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412365) (lf 1135039055815114836) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574827)) (node (node (lf 33537319477261) (lf 3342661) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 9371765739143089799212) (lf 68723570860077) (lf 68723570860077)) (lf 14967054551) (lf 16846332147)) (node (node (lf 12953329809) (lf 3187075) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117051) (lf 7896026217641687826484) (lf 140200686117051) (lf 140200686117051)) (lf 6510338135) (lf 113643749955257345633878072)))) (node (node (node (node (lf 1089541) (lf 17114833147) (lf 1089541) (lf 1089541)) (node (lf 466953) (lf 139646433132579) (lf 466953) (lf 466953)) (node (lf 9371806279240076607646) (lf 7896071254737473241142) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 70925010280529)) (node (node (lf 81604190059559036492267526) (lf 70927023808609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16040583343) (lf 918813494458548240) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 9372081002112122585152) (lf 1679437) (lf 1679437)) (lf 16712016103)) (node (node (lf 10182981059645083369476) (lf 3457297) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639155) (lf 1144000075715477532) (lf 12416639155) (lf 12416639155)) (node (lf 101553310987325458780586000) (lf 1769560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773485263)) (node (node (lf 34636831121423) (lf 3318163) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (lf 12691900407449987498068) (lf 139104664576181))) (node (node (node (lf 13490069641) (lf 141304224768237) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 6420178585559972954128) (lf 1515657) (lf 1515657)) (node (lf 141300197744801) (lf 9150548930943806783542) (lf 141300197744801) (lf 141300197744801)) (lf 123709622460577)) (node (node (lf 927837190414786698) (lf 116061638510497148659564608) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12953460881) (lf 8855446040869469945872) (lf 12953460881) (lf 12953460881)) (node (lf 1062963875027697804) (lf 9372062992111659581512) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056427)) (node (node (lf 14429905055) (lf 3391789) (lf 14429905055) (lf 14429905055)) (node (lf 12953526455) (lf 6863008537417445982238) (lf 12953526455) (lf 12953526455)) (lf 132505178579145) (lf 111225898279995991999184976)) (node (node (lf 8191210140627843104910) (lf 3309933) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808193998979228) (lf 8265006131814288850990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1007691) (lf 69826975031351))) (node (node (node (lf 42333143965709) (lf 9445872513899808129212) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 1459221260487163908) (lf 8855364999165921312826) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 1892581)) (node (node (lf 114908697059465) (lf 141304224686305) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376620331187) (lf 9371720694350722990108) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131406606508239) (lf 9372081008709192351820) (lf 131406606508239) (lf 131406606508239)) (lf 132507057823949)) (node (node (lf 10671595675) (lf 3244351) (lf 10671595675) (lf 10671595675)) (node (lf 12685107379) (lf 7527055302971760164908) (lf 12685107379) (lf 12685107379)) (lf 133055269986450) (lf 141303419117745)) (node (node (lf 123705863954589) (lf 3309941) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216672815) (lf 1080959575597416494) (lf 69823216672815) (lf 69823216672815)) (lf 9224371956932425629850) (lf 9372063017957968363702))) (node (node (node (lf 112710479093893) (lf 141304358756543) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 7896026197850478526480) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335817) (lf 8855365002464456196160) (lf 14564335817) (lf 14564335817)) (lf 15906676901)) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322573477) (lf 9371783744745506291740) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 9371954913417183887446) (lf 62127843434569) (lf 62127843434569)) (lf 62129856700463)) (node (node (lf 86322065875085) (lf 3539279) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 7379562415175108132908) (lf 68723839311925) (lf 68723839311925)) (lf 16577716439) (lf 16577880275)) (node (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200686117039) (lf 9297996781644673400884) (lf 140200686117039) (lf 140200686117039)) (lf 8523604047) (lf 141303956299993))))) (node (node (node (node (node (lf 155653) (lf 136905641238745) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 3178881) (lf 11611185285) (lf 11611185285)) (node (lf 140200551866543) (lf 8855364995867386429492) (lf 140200551866543) (lf 140200551866543)) (lf 15101321375)) (node (node (lf 7527046286980976582794) (lf 9445881521099734106302) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61027123585039) (lf 8264979093723850162192) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668971721) (lf 1116998268757901376) (lf 128107668971721) (lf 128107668971721)) (lf 16040927463)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8265006121918684200988) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 9372063014101892137072) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332567834670)) (node (node (lf 121508719763613) (lf 3293521) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 8265006130714777223212) (lf 68723570810909) (lf 68723570810909)) (lf 48934106603593) (lf 2007157))) (node (node (node (lf 10000343173) (lf 17114816747) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 6715317483540607893520) (lf 1450151) (lf 1450151)) (node (lf 35738222010401) (lf 7896125297933001785398) (lf 35738222010401) (lf 35738222010401)) (lf 106390194929471084095471648)) (node (node (lf 81605370723245044522893318) (lf 70926889590881) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 9371864802941729341456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755149) (lf 927851480038883400) (lf 6241755149) (lf 6241755149)) (lf 16175145161)) (node (node (lf 12147990677) (lf 3326229) (lf 12147990677) (lf 12147990677)) (node (lf 12819292339) (lf 7084324430306089467934) (lf 12819292339) (lf 12819292339)) (node (lf 114912858317001) (lf 2097280) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762366017710)) (node (node (lf 105014166282395) (lf 3514795) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 810743596075876398) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930391) (lf 9298276040563618513076))) (node (node (node (lf 10403029131) (lf 141304224719069) (lf 10403029131) (lf 10403029131)) (node (lf 11745468555) (lf 8855148803294062952464) (lf 11745468555) (lf 11745468555)) (node (lf 7121298999747529801888) (lf 9371954895824997842998) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9445746397716005191840)) (node (node (lf 44531361898509) (lf 141304359002337) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 1117004865827668044) (lf 61028331806735) (lf 61028331806735)) (lf 68727060930605)) (node (node (lf 1777813) (lf 3309875) (lf 1777813) (lf 1777813)) (node (lf 16711622837) (lf 9371810767442782191646) (lf 16711622837) (lf 16711622837)) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 35736342732817) (lf 3260783) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956091) (lf 7527172397661583638574) (lf 69823350956091) (lf 69823350956091)) (lf 1810635) (lf 113039213253971785714155574))) (node (node (node (lf 81000834017446539126980612) (lf 70927023726655) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 9297942718657935556624) (lf 15906250925) (lf 15906250925)) (node (lf 15503909071) (lf 9372062984415078187066) (lf 15503909071) (lf 15503909071)) (lf 1990891)) (node (node (lf 114908697043081) (lf 141303419248833) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834789) (lf 8264925057125391384604) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717199) (lf 9371954909019137376334) (lf 131405532717199) (lf 131405532717199)) (lf 9298240007368016167116)) (node (node (lf 12550660251) (lf 3375425) (lf 12550660251) (lf 12550660251)) (node (lf 12819325107) (lf 7379508371979579588652) (lf 12819325107) (lf 12819325107)) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 123705863954577) (lf 3252619) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251527134608856891422) (lf 9150593962542034059310) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 15101305037) (lf 2039929)))) (node (node (node (node (lf 155659) (lf 9445854497302812360888) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 783713199668355102) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551833759) (lf 1080962874132299828) (lf 140200551833759) (lf 140200551833759)) (lf 17114587343)) (node (node (lf 17043571204103) (lf 9408965512754617893054) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015240155279) (lf 8265006115321614434320) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 9150593972437638709312) (lf 5302231115) (lf 5302231115)) (lf 1958119)) (node (node (lf 1728659) (lf 3162383) (lf 1728659) (lf 1728659)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 1163278) (lf 53331750395921) (lf 53331750395921)) (lf 110621361574202983892762670)) (node (node (lf 6936696433977169445004) (lf 3178841) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899919687708) (lf 9371810775139363586092) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 66526426882121) (lf 112434676557187077582389332))) (node (node (node (lf 738671712145571973) (lf 2072701) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1450149) (lf 7600761199080276983824) (lf 1450149) (lf 1450149)) (node (lf 96718788228421268019740704) (lf 1008906378532257846) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 123709890961617)) (node (node (lf 113811198713999) (lf 70926889394241) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 8855364976076177129488) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 8855401035659521736776) (lf 130305886871693) (lf 130305886871693)) (lf 16040960235)) (node (node (lf 1499283) (lf 3211553) (lf 1499283) (lf 1499283)) (node (lf 16577388723) (lf 7084333437505344225310) (lf 16577388723) (lf 16577388723)) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 105014166282383) (lf 3260771) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 7896044228741662457902) (lf 139100905971885) (lf 139100905971885)) (lf 16711885015) (lf 1135043461982748852))) (node (node (node (lf 1171595) (lf 141304224522429) (lf 1171595) (lf 1171595)) (node (lf 15772115119) (lf 7379472327789397770256) (lf 15772115119) (lf 15772115119)) (node (lf 9445602264933327044768) (lf 8265006138411358617658) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 843877)) (node (node (lf 82209907429036952849072140) (lf 141304358969537) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 92487031319405306755432466) (lf 9372080975723843518480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12322920488879339945998) (lf 8855446073854818779212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110016824881924623630630956)) (node (node (lf 1777801) (lf 3195197) (lf 1777801) (lf 1777801)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 10625612834976808796176) (lf 3375473) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956079) (lf 8855355985369596788782) (lf 69823350956079) (lf 69823350956079)) (lf 2056415) (lf 140204444672215))) (node (node (node (lf 95117487743115) (lf 115457138711704186097745982) (lf 95117487743115) (lf 95117487743115)) (node (lf 12684992653) (lf 8264952072126085890064) (lf 12684992653) (lf 12684992653)) (node (lf 15436792008) (lf 7600977398250670227520) (lf 15436792008) (lf 15436792008)) (lf 7852630117)) (node (node (lf 114909770817673) (lf 9482770506746634698944) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524299797) (lf 9371756723147742019612) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092566125297806) (lf 9372062995410194464846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 7896026213243641315372) (lf 16845856947) (lf 16845856947)) (lf 1540295950055694418) (lf 7852679219)) (node (node (lf 106113677893777) (lf 3375481) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405495) (lf 9372062977818008420398) (lf 106115691405495) (lf 106115691405495)) (lf 14832738461) (lf 70926621122649)))) (node (node (node (node (lf 1204357) (lf 9445854496202495295672) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 1080976068271767587) (lf 126456052433063) (lf 126456052433063)) (node (lf 9371810785588751548574) (lf 9372062981116543303732) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1843297)) (node (node (lf 43432789811215) (lf 70927023841377) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 7527172381168909221904) (lf 11745419407) (lf 11745419407)) (node (lf 15772278987) (lf 9372026958916594040896) (lf 15772278987) (lf 15772278987)) (lf 8121098345)) (node (node (lf 10182836931262867980292) (lf 3293455) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65425170161715) (lf 8855364982673246896156) (lf 65425170161715) (lf 65425170161715)) (node (lf 62127843385361) (lf 1540156) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735759)) (node (node (lf 8117414155484147122316) (lf 3293529) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 8855355984270085161004) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769417) (lf 112434676543674628493180980))) (node (node (node (lf 9731907717) (lf 68727329366077) (lf 9731907717) (lf 9731907717)) (node (lf 1515697) (lf 9150287701274697891856) (lf 1515697) (lf 1515697)) (node (lf 141300197744825) (lf 1144014369366638646) (lf 141300197744825) (lf 141300197744825)) (lf 123709890896033)) (node (node (lf 113811198828687) (lf 70926084087873) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460909) (lf 1116971880478834704) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629901) (lf 9371954905720602493000) (lf 130306960629901) (lf 130306960629901)) (lf 16846282987)) (node (node (lf 1761463) (lf 3326241) (lf 1761463) (lf 1761463)) (node (lf 9076653869361651925158) (lf 9297942726354516951070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709085573265) (lf 70926084202577)) (node (node (lf 105014032031887) (lf 3195245) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 7379562416274619760686) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16711885001) (lf 69827109511255))) (node (node (node (lf 1155085) (lf 9445872513900345131228) (lf 1155085) (lf 1155085)) (node (lf 128654538801290) (lf 9371720687753653223440) (lf 128654538801290) (lf 128654538801290)) (node (lf 1459221260487196744) (lf 918836584202731578) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 942183)) (node (node (lf 97316511015053) (lf 141304224751857) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 9371657643955939688476) (lf 133603213631667) (lf 133603213631667)) (node (lf 14966989007) (lf 9298239989218691383372) (lf 14966989007) (lf 14966989007)) (lf 132507057873101)) (node (node (lf 972878685320413320) (lf 3326269) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105016045559987) (lf 9372026940224896368670) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609772716176) (lf 141303419347121)) (node (node (lf 10625756967207516225552) (lf 3195253) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705591) (lf 8265069182209072152622) (lf 69823216705591) (lf 69823216705591)) (lf 2056395) (lf 140204310323415))) (node (node (node (lf 112709673787525) (lf 141304358953199) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 7527091316375616405520) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416009) (lf 9298077853035035983936) (lf 5436416009) (lf 5436416009)) (lf 15906709733)) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996995733) (lf 9371765730346996776988) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843434573) (lf 1144046255204073556) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574823)) (node (node (lf 33537050976269) (lf 3424585) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 7084387488397454164012) (lf 68723570860061) (lf 68723570860061)) (lf 16577667287) (lf 16443662547)) (node (node (lf 15100813457) (lf 3219847) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 7527109350565335220276) (lf 106115691372719) (lf 106115691372719)) (lf 6510338127) (lf 141303956300021)))) (node (node (node (node (lf 1409392645) (lf 16980599027) (lf 1409392645) (lf 1409392645)) (node (lf 860217) (lf 1144046255204073507) (lf 860217) (lf 860217)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (lf 53332287299617)) (node (node (lf 81605370651179753903570950) (lf 70927023743073) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16040452239) (lf 7896125277042280857616) (lf 16040452239) (lf 16040452239)) (node (lf 5167996941) (lf 918844280784126024) (lf 5167996941) (lf 5167996941)) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 3178773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 9371909845535072895004) (lf 135802102669491) (lf 135802102669491)) (node (lf 101553901283135817486237712) (lf 1933420) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 10551960966121102983182) (lf 3375457) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 103916399665309) (lf 9298239971626505338924) (lf 103916399665309) (lf 103916399665309)) (lf 12691900403601495457864) (lf 139104933028069))) (node (node (node (lf 1646729) (lf 141304224768189) (lf 1646729) (lf 1646729)) (node (lf 1908921) (lf 6715326490739862650896) (lf 1908921) (lf 1908921)) (node (lf 106115557105825) (lf 9298122883533751631926) (lf 106115557105825) (lf 106115557105825)) (lf 141302345441441)) (node (node (lf 927837191354318991) (lf 116061638510497148122693696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174817457) (lf 9150593946049359642640) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132620) (lf 8265069198701746569292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1925323)) (node (node (lf 117659959279762) (lf 3162419) (lf 117659959279762) (lf 117659959279762)) (node (lf 1515703) (lf 7896026205547059920926) (lf 1515703) (lf 1515703)) (lf 114912724066449) (lf 111225898279995991999184944)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (lf 1007643) (lf 113039213253971786519593046))) (node (node (node (lf 42334217707533) (lf 9445872510601273245884) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723149) (lf 7600842263873569800208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1459221260487196676) (lf 1008908577555513402) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 1925349)) (node (node (lf 97317584773263) (lf 141304224555201) (lf 97317584773263) (lf 97317584773263)) (node (lf 1089971177462849682) (lf 7084333436405832597532) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 122609573945487) (lf 1080977167783460942) (lf 122609573945487) (lf 122609573945487)) (lf 139104396091597)) (node (node (lf 10537361555) (lf 3277119) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 7600842279266732589100) (lf 103916399648923) (lf 103916399648923)) (lf 7852466261) (lf 9445818464107210014928)) (node (node (lf 10805829777) (lf 3342709) (lf 10805829777) (lf 10805829777)) (node (lf 69823216672799) (lf 1135002771931168814) (lf 69823216672799) (lf 69823216672799)) (lf 6510321749) (lf 9372063017957968232630))) (node (node (node (lf 112711552835717) (lf 140204578889919) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884109) (lf 8264961079325340647440) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638077641) (lf 9298086860234290741312) (lf 15638077641) (lf 15638077641)) (lf 16443547813)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 7379562406379015110684) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 9372026971011221946454) (lf 44535523123217) (lf 44535523123217)) (lf 69826438324303)) (node (node (lf 88521223348365) (lf 3178833) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221912093) (lf 7527136367765052981292) (lf 35738221912093) (lf 35738221912093)) (lf 1827031) (lf 16577880243)) (node (node (lf 303139) (lf 3383707) (lf 303139) (lf 303139)) (node (lf 140200686117023) (lf 864790090139303988) (lf 140200686117023) (lf 140200686117023)) (lf 6375989279) (lf 141303956299961))))) (node (node (node (node (node (lf 286725) (lf 136905641107641) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 3211649) (lf 15369347237) (lf 15369347237)) (node (lf 140200551866527) (lf 9150512901047276126260) (lf 140200551866527) (lf 140200551866527)) (lf 14967038159)) (node (node (lf 7527046286980775231620) (lf 9445881521099733975230) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 7379562399781945344016) (lf 12819243183) (lf 12819243183)) (node (lf 119311039013001) (lf 1144019866924777536) (lf 119311039013001) (lf 119311039013001)) (lf 16577798375)) (node (node (lf 14161191059) (lf 3260685) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8855301932278463594524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418185) (lf 9372081028500401651824) (lf 62127843418185) (lf 62127843418185)) (lf 110620845065368920025317422)) (node (node (lf 103914386137229) (lf 3342673) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 8855301941074556616748) (lf 68723570745373) (lf 68723570745373)) (lf 66526426882133) (lf 66528306159669))) (node (node (node (lf 10000375941) (lf 17114816699) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 7084252365015470014480) (lf 1515687) (lf 1515687)) (node (lf 70922862567457) (lf 8855355989767643299894) (lf 70922862567457) (lf 70922862567457)) (lf 123710025179345)) (node (node (lf 113809185431691) (lf 70926889590849) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 927820693713305616) (lf 3288702993) (lf 3288702993)) (node (lf 7315496973) (lf 8265069196502723313736) (lf 7315496973) (lf 7315496973)) (lf 16712016073)) (node (node (lf 12147925125) (lf 3359007) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322675) (lf 9371720695450234617886) (lf 135802505322675) (lf 135802505322675)) (lf 123709085573325) (lf 8855513644349823500462)) (node (node (lf 10805829775) (lf 3162467) (lf 10805829775) (lf 10805829775)) (node (lf 139101174472885) (lf 9371756733043346669614) (lf 139101174472885) (lf 139101174472885)) (lf 15101272279) (lf 1135043461982863540))) (node (node (node (lf 1155211) (lf 141304224719037) (lf 1155211) (lf 1155211)) (node (lf 12550774923) (lf 9150296708473952649232) (lf 12550774923) (lf 12550774923)) (node (lf 9445602264933595545776) (lf 9298239977124063477814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9445746397716005126304)) (node (node (lf 44532435656719) (lf 141304359002305) (lf 44532435656719) (lf 44532435656719)) (node (lf 92484965266054652776169490) (lf 9372026932528314974224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12322920488879407095882) (lf 1135019264605585484) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 62129722466349)) (node (node (lf 1319049) (lf 3326259) (lf 1319049) (lf 1319049)) (node (lf 1581241) (lf 7527172388865490616350) (lf 1581241) (lf 1581241)) (lf 123709085524113) (lf 132507192107185)) (node (node (lf 53328528777233) (lf 3285391) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356211759) (lf 8265042160611307880494) (lf 35738356211759) (lf 35738356211759)) (lf 2056413) (lf 113039213249465437307715638))) (node (node (node (lf 81000834017453136398098442) (lf 69826975227967) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12684992677) (lf 9371729694952907980816) (lf 12684992677) (lf 12684992677)) (node (lf 126458200178888) (lf 8265042170506912530496) (lf 126458200178888) (lf 126458200178888)) (lf 133056612319460)) (node (node (lf 97317584773261) (lf 9482770506747171700960) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538661834773) (lf 9150368772665060474908) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040845519) (lf 9150666037728258162766) (lf 16040845519) (lf 16040845519)) (lf 9298240007368016167084)) (node (node (lf 12550627475) (lf 3547567) (lf 12550627475) (lf 12550627475)) (node (lf 12819325083) (lf 8264952087519248678956) (lf 12819325083) (lf 12819325083)) (lf 65426915254355) (lf 9445818463007429755056)) (node (node (lf 10805813393) (lf 3277175) (lf 10805813393) (lf 10805813393)) (node (lf 96114251527134608856825886) (lf 9371954891426951331886) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 16980386013) (lf 70926621139061)))) (node (node (node (node (lf 286739) (lf 9445854497302812229816) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 864785690750451747) (lf 3691372583) (lf 3691372583)) (node (lf 140200551768223) (lf 1144013269855010868) (lf 140200551768223) (lf 140200551768223)) (lf 14966972575)) (node (node (lf 25839664226311) (lf 2105473) (lf 25839664226311) (lf 25839664226311)) (node (lf 131404458762415) (lf 8855301925681393827856) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893214411) (lf 9298167925027583557696) (lf 13893214411) (lf 13893214411)) (lf 16040911015)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 8855355975473992138780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 1212436) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735787)) (node (node (lf 8117288054694580748428) (lf 3211609) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899919622172) (lf 8265042159511796252716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 53332287332425) (lf 112434676557187077582389300))) (node (node (node (lf 1006706695) (lf 70926889558125) (lf 1006706695) (lf 1006706695)) (node (lf 1515685) (lf 702640712344371216) (lf 1515685) (lf 1515685)) (node (lf 106115691421881) (lf 1080963973643927606) (lf 106115691421881) (lf 106115691421881)) (lf 141302345474265)) (node (node (lf 96217938911371) (lf 70926621089889) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 9150512881256066826256) (lf 12953460911) (lf 12953460911)) (node (lf 130306960662733) (lf 8855446071655795523656) (lf 130306960662733) (lf 130306960662733)) (lf 16846266603)) (node (node (lf 1761427) (lf 3244321) (lf 1761427) (lf 1761427)) (node (lf 12819292327) (lf 8264925058224903012382) (lf 12819292327) (lf 12819292327)) (lf 132505178595529) (lf 1974385)) (node (node (lf 122606352326799) (lf 3309923) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 8264979110216524578862) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930377) (lf 2023543))) (node (node (node (lf 13624270987) (lf 139104664527069) (lf 13624270987) (lf 13624270987)) (node (lf 15772115083) (lf 7527046280379342618640) (lf 15772115083) (lf 15772115083)) (node (lf 9445602263833815416992) (lf 9298023806540972556346) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 876645)) (node (node (lf 82209907429036952849055752) (lf 141304358904033) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 92487031319406406267060242) (lf 6420178592157042720796) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (lf 110016382146554406048989228)) (node (node (lf 1777849) (lf 3244349) (lf 1777849) (lf 1777849)) (node (lf 34638710399027) (lf 9150512888952648220702) (lf 34638710399027) (lf 34638710399027)) (lf 8855378520966094717072) (lf 141303419347177)) (node (node (lf 10625756950164884652048) (lf 3457393) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956063) (lf 9298077843139431333934) (lf 69823350956063) (lf 69823350956063)) (lf 1826971) (lf 140204444672183))) (node (node (node (lf 112709673787531) (lf 115457138711701987074490430) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906349229) (lf 8855247882485865283600) (lf 15906349229) (lf 15906349229)) (node (lf 15436792014) (lf 8265060184905422045248) (lf 15436792014) (lf 15436792014)) (lf 893029)) (node (node (lf 114910844690577) (lf 9482770504547611443392) (lf 114910844690577) (lf 114910844690577)) (node (lf 103916265447603) (lf 819740899725983772) (lf 103916265447603) (lf 103916265447603)) (node (lf 1712209) (lf 1144031961552699476) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 18143888187405) (lf 3260741) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 8264961094718503436332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14564384979) (lf 7986896947)) (node (node (lf 123705863938193) (lf 3424633) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405487) (lf 9372080992216517935150) (lf 106115691405487) (lf 106115691405487)) (lf 16980353181) (lf 113643749955258445950943320)))) (node (node (node (node (lf 1204363) (lf 8523849851) (lf 1204363) (lf 1204363)) (node (lf 466993) (lf 1117004865827602467) (lf 466993) (lf 466993)) (node (lf 9371810785588751483038) (lf 8264979114614571089974) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332690018385)) (node (node (lf 43433863553039) (lf 70927023841345) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040452263) (lf 8265042144118633463824) (lf 16040452263) (lf 16040452263)) (node (lf 13893197963) (lf 9298276011418640646208) (lf 13893197963) (lf 13893197963)) (lf 8121032777)) (node (node (lf 10182981046450943836164) (lf 3326223) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544570728486) (lf 9371873816738053865500) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 62128917192721) (lf 1556542) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735727)) (node (node (lf 8117414157133615890572) (lf 3342681) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 9371864818334892130348) (lf 106115557187741) (lf 106115557187741)) (lf 103972048137830297584173128) (lf 112434676557187076642734132))) (node (node (node (lf 13490004101) (lf 114852675792889672658419804) (lf 13490004101) (lf 13490004101)) (node (lf 1450121) (lf 9297861653864642740240) (lf 1450121) (lf 1450121)) (node (lf 106115691323553) (lf 8265105215404137693238) (lf 106115691323553) (lf 106115691323553)) (lf 141302345474209)) (node (node (lf 783713206245908618) (lf 116061638510497148659695712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879686289) (lf 8265105194513416765456) (lf 11879686289) (lf 11879686289)) (node (lf 1062970472298815690) (lf 9298239987019668127816) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040943819)) (node (node (lf 12282224787) (lf 3309861) (lf 12282224787) (lf 12282224787)) (node (lf 8120639543) (lf 9371729702649489375262) (lf 8120639543) (lf 8120639543)) (lf 132505178595473) (lf 70926084202545)) (node (node (lf 12819095695) (lf 3244397) (lf 12819095695) (lf 12819095695)) (node (lf 9298023808194401632412) (lf 7527136368864564609070) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117015867454570696) (lf 69827109511223))) (node (node (node (lf 24740152582149) (lf 9445872513900345131196) (lf 24740152582149) (lf 24740152582149)) (node (lf 128655344107658) (lf 7084333429808762830864) (lf 128655344107658) (lf 128655344107658)) (node (lf 1459212463857270788) (lf 8265060181606887161914) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 942187)) (node (node (lf 114908697059469) (lf 141304224751841) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602945163411) (lf 6641602571436743295004) (lf 133602945163411) (lf 133602945163411)) (node (lf 16040730831) (lf 9372026965513663807564) (lf 16040730831) (lf 16040730831)) (lf 139104127639757)) (node (node (lf 2080612379) (lf 3162431) (lf 2080612379) (lf 2080612379)) (node (lf 12819341499) (lf 9372062969021915398174) (lf 12819341499) (lf 12819341499)) (lf 5839167571) (lf 132507057660081)) (node (node (lf 10625756967207516209168) (lf 3228021) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705567) (lf 9150512897748741242926) (lf 69823216705567) (lf 69823216705567)) (lf 1663131) (lf 140204310192311))) (node (node (node (lf 112710479126669) (lf 141304358953151) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 7600878292670588829712) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 9371864829330008408128) (lf 7047159881) (lf 7047159881)) (lf 16443580645)) (node (node (lf 7674638256168252850316) (lf 3227907) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460787) (lf 7527109337371195686940) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523155985) (lf 1144050653250650196) (lf 44535523155985) (lf 44535523155985)) (lf 69826572574799)) (node (node (lf 88521223397517) (lf 3359055) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977645) (lf 837764094328520748) (lf 35738221977645) (lf 35738221977645)) (lf 1777879) (lf 16443662515)) (node (node (lf 15101075617) (lf 3391869) (lf 15101075617) (lf 15101075617)) (node (lf 106115691372703) (lf 837768492375031860) (lf 106115691372703) (lf 106115691372703)) (lf 8523604055) (lf 136905775554793)))) (node (node (node (node (lf 106501) (lf 16980599019) (lf 106501) (lf 106501)) (node (lf 860169) (lf 5829873768000938803216) (lf 860169) (lf 860169)) (node (lf 35738356260897) (lf 9298023804341949300790) (lf 35738356260897) (lf 35738356260897)) (lf 70925010280481)) (node (node (lf 81605370723237347941498886) (lf 70927023743041) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 8265060158517142978576) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315529805) (lf 8265060189303468556360) (lf 7315529805) (lf 7315529805)) (lf 16175145189)) (node (node (lf 10182981059645553156100) (lf 3227925) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819308727) (lf 8855446047466539712540) (lf 12819308727) (lf 12819308727)) (node (lf 101553901350691461298487312) (lf 1949806) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203773452463)) (node (node (lf 86441664369572614550798350) (lf 3408225) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 9372026947921477763116) (lf 139100906021045) (lf 139100906021045)) (lf 12691900407449987498056) (lf 139104933028021))) (node (node (node (lf 1138699) (lf 139105067245805) (lf 1138699) (lf 1138699)) (node (lf 1908873) (lf 7084261372214724771856) (lf 1908873) (lf 1908873)) (node (lf 141300197728417) (lf 9371909859828724056118) (lf 141300197728417) (lf 141300197728417)) (lf 141302345375905)) (node (node (lf 927837191354310794) (lf 116061638510494949099438144) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16174686353) (lf 9298167898639304491024) (lf 16174686353) (lf 16174686353)) (node (lf 1062970472097464460) (lf 8855365009061525962828) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941613)) (node (node (lf 1319061) (lf 3195187) (lf 1319061) (lf 1319061)) (node (lf 16711622839) (lf 8855256897381701435422) (lf 16711622839) (lf 16711622839)) (lf 132506252353741) (lf 111225898279995991998988336)) (node (node (lf 53328528793629) (lf 3162479) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356244535) (lf 9150449847353957941294) (lf 35738356244535) (lf 35738356244535)) (lf 104576584825608356753915930) (lf 113039213253971786519593014))) (node (node (node (lf 42334217805837) (lf 2089087) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 8264925050528321617936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 11953940565911115726852) (lf 1080966172667183162) (lf 11953940565911115726852) (lf 11953940565911115726852)) (lf 1990885)) (node (node (lf 114909770817679) (lf 141303956250849) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089973376486105234) (lf 7379481341585722294300) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405666967695) (lf 1117005965339295822) (lf 131405666967695) (lf 131405666967695)) (lf 132507057627309)) (node (node (lf 10537361547) (lf 3309887) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 9297942734051098345516) (lf 138001394393267) (lf 138001394393267)) (lf 5973385237) (lf 9445818464107210014896)) (node (node (lf 12953329823) (lf 3162487) (lf 12953329823) (lf 12953329823)) (node (lf 69823216607263) (lf 1144009971320127534) (lf 69823216607263) (lf 69823216607263)) (lf 6510321741) (lf 9150697582724241866934))) (node (node (node (lf 6346382602072256233604) (lf 140204310388927) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8855256889685120040976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399305) (lf 9371873836529263165504) (lf 14027399305) (lf 14027399305)) (lf 1099008067021611172)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 7600923335263932383260) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192783) (lf 9150666047623862812768) (lf 62128917192783) (lf 62128917192783)) (lf 69826438291535)) (node (node (lf 103914654638229) (lf 3211601) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311917) (lf 7600923344060025405484) (lf 68723839311917) (lf 68723839311917)) (lf 2023639) (lf 16846315699)) (node (node (lf 417827) (lf 3408255) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 8265006135112823734324) (lf 105015911309471) (lf 105015911309471)) (lf 15101321431) (lf 141303956283625))))))
set_option maxRecDepth 524288 in
private def p485038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e546dc82cc8fb71f6c69143f387e6345a3ecc7d91a4538de355873110661b323efc7df1a4538d617382cc9c67135c24442df85be344a718c76f0cb138be32e865b10ce218c391cd1f0e463492201c4031a2d0fbe1f78d1690fb0c6c194824087730ee468a46ef9a4621f468b45598d421a94374427d9a2a09f4685429d82ce15642ed404d853a013207bc0f7046e03ca0cbc05102c2095a0c6c1970b920632375c6ef0cba1baa214c015002e01fa10bc429042e10aa057c0af00311f86021801885b30c9416c47dd8cc21a4c15282ad04ad1d263ee86630fc11c8e3a487228d231a446914e2d891e18342ed4e2b827e050c2224e298b8e1704444868b110d2b763bb87a4879b2b741e68ae907962b521e6c3cd079e2b3a56ecb0b15ba0f7c5684e278492199a712c15f02c20962087c10f02c20b7a6f5cd131bd60b72667cccf19a622cc6664ccf916222d46674bd7833202f46868bd7155e02645314bd7812602545eb4c0d981a22d46054b3996722fdc2038c0e9c470d3412b4087810e342a710c05104b1387e49e89f312950a6614c8d0c9c3b342468188a91a09386e18a87be8ae315c43ba855a9c330ad422743f187e2345a6c6cd8d0dc9044608781110bb51e8e3d187ab068a204a70bc7770ccd251e47f89469c2b165c709c96b13ea263a219c4331a2d21e643c8d1e9c231f8c4b449d793ca275a707c8ff122d244e6fd879291f723ec489436186c60d842ed4e0d8922123c3914e0b8e46347a6dccdb91279381e7038c409c1311cc6ef4e078f9e33fa702c6031bc137ae20082de820b041417e8dea9c0717ac3d14de59bca344a700c9f512b137fe2c18c2e9b4b2184680468d8d1a347a0bdc17b1a15203e68b8da51a25202e405823d101d23ce4be82e311e502e605c8d0c9bfb1e346fdc96f138e27626fcc1051a2537de114848908d936de3bb8db68ec71d8c11c875c9beb1a7c3334dd99bb2269a479c2cb0fc723cc49e477d8efa1f8a0d2c1a51a2123d64b588f5131e16726f9c68d0e861ab43924df193be27cc4b44def93ca25020c3c1871a1537b64e3895c937323ec4dc4deb86ca0b7a6f4cda713c115ee68686910af613a4237417f82fe3442359c3b5076605b412d806684e30d3402386b304e2095a6f3c303108e1e9a17ac1050efa0bd416e4de5808635b26f1c4eb08dd034e0698d0c9bc317943204ddf8aba19c422a4ddd8ed61fa43de429b9a3e0a6c68b4d8f8ed6363a6ebc16d02fe019c12e8d14809b096c0268dd69a631ccc355870280af030400d825b00ae342c0218d3090971acc425826f0dcd1b7e36f86d504a9376e03389bb1213266c4844dd993e626ca6ebc6b904a9375614086b90e4d374e35c87229ba3186c4cac7390a3109b61368d1491fb23f44ca4dcf904a209c12c4d819b02269a476c8ed1a4923be4778d249b9b010c069817d0101372e4e38982820f0a746864103820e040c2ed47458e8a34723fcc7f91a3537264f9890c9b8f011c00c498d8fd21dac2ce898d131e23cc47a89df13aa1ef4326879290f321e468b4dc59a2a0bd46894145828a346a29bc53701f1370e3be8d129b831d2468c4dbf8d9e1b2c12d882d077536860828da09b5736ac68547e3864e1f8a6dec61d0b4136ee3f18d229b5b36b46854db993e6274a6b7c04704da35ba6dbc10505ea0d5416f4d9f8d16367a6dac5371a3136ce1b28dac9b6320cc45c4daf85c60e226d6c0470d7209626d5c04704b136a63b5866d135323d44d48658800f001c002876f059d369e4fa893e9b4b041417a835505b1368e3598d709b431df4170491591fa24526cfc87f0e5936760208d9b84e2342a6ccc64f0c9a365e43382850e1936561a782c89b270adc07a4d9193ea243a6c7c7e90f85363633287a2823f1acc13882548233047c0028118887710ec68847fb8ff6348a6c5c6ad0e861b9a6c4c00d00d1361e175811a9b0b032428d4d83857e03d26c0c9f312f935fe16c8d129afb35f468f44198832345a6bec6ad0e861ca26bdc7a31a4118f631e8d1082a30544687435b9a260d6c68a4d7985e60bec120438b884220c41c54d7788e2130c6bac56508d135ce00f8d4f094e25cc034890b91fe242a3a9c6790ea6210c3734d71809a0a641b282589adf0d5c1284d6d820a00626b5c7531a3935a63be86669acf11c4348801f1a9e34746b28d210ce234da6b2c7710cf2199a6b1c01b004e116c2af8d0e9ac319a43378d5f8cce35763598d1c9ab700842af845a9ab313640268d530d1a0a7435c8d350a921c9a6abc2e702291f063e086550f891e4641685610f1a1e4433682ed1aab34744258d149aa713ac346846a9aa31a043418d1f09d611aa6a7c01f094e19bc22c4d4d85fa041416e4d4b864a042c09e4d498ed603f408581011a26343c0ff82eb062a0b2a6a3c6710aba128422a4d278d561ccc6934d4585020a146a1c2551a8301346864d3f85d20bb46898d0f020a009c00c4d3d83fe1db432c4d3b86c2014412b4d3988e211ec22a855d1a3534de238847b1a36157422d4d3589b202ea699c45508b2157c00d8d0f1a6305f403f4d2f883e066c1f34d2d81be069c05c40d7869a0d3c689832d02160b82035c25d02ea019e033800300d5028e06080d701d2343468882850143066c004c0a10012028a695c49b094e1544694c0d71a15349e337849f0d95) (ReplayFast.packedGroup 6 0x1afc25d485d911e1e141b886bf10b9216e44786bf06e2216a25fc0550d7e12fa25cc05509de12e20f6c1ed1a2107be0f78d10815302a468641e383c634420eec1dd1a2107ce0f98d1083eb07d468840f1811601540de80f081f306f4277808b01f103ee02a84ef037a03ea07bc1bd00aa13bc04580f681e7022c2778055037a03ca07ac08b09de015407a4d29811601542778d828a6b14d468c40e39a22038c68540d99a22036468640ed9a3203b468845318a62346203cc0791a1501b60368d0a8a93152468c40e99a2234640748d0a8f0734346948d1881cb342c0728d1880df01bc68540a7814e343206dcd1901b6343220ac4151a2d106e20d8d16832701541b881bd03250656089805506e206520c8c371022606f40c842c38f5e0b0c3c2878286df0ef41b882c306dd1c7638e8d1e8e2b1c5468f44e59a3e139468644e189c2347a390c7211a3d02d605a8d0c8e331c6468f44e789ce347a276c08b0de213bc27640ab81563432058c0b11a1902b60568d0c89af347c26b8d1889d7347c2758d0c89a734342698d18899f133c68c44d99a32136468644d589aa3462274c4e91a19137668c84dd1a1902ee05d8d0c85c30b8468942db85b6344a20bc4171a2d35f66928d7d1a391c963928d1e8e531ca468f472d8e5a347a395c72b1a3d02f605e8d0c814734640518d0a8e931d246914145828a343a3ebc7d71a451f3e3e78d2286430c84691440d881a345a19ac7af077a0b0c19a42d185a2344a1f6c3ed1a2d10062008d1685ab0b54689431f863e345a192cd17064a344a1ffc3ff1a2d10262048d168817102c68b43f587ea345a474c8e91a491e463c88d249aa7347c6a98d0c81a334340688d0a835b345c68881ad1a19138e2718d0c8547345c68f82a31a19137e68f8d0d09be3462183c2c306e2044c183430d82261e14161830c82ab06f42c0811302a90c2e16183710f0a044c185402d8226015401644439a4a110c68844399a4a10e468b475b9a4a1d6c68c47559a4a1d5468e44379a2210dc68b443d9a2a10f468842919a3e0a4468640dd9a220374686428f9a2e0a3c68f4287850e345a3a6cd1f0e9a34623abcd1d0eae3462073cd1101ce342a077cd1101de3462070cd1901c2343206acd0b01aa3432075cd0b01d63462146cd17051a3432144c2891a1923ae4758d248f4b1e9469047ab8f5634823d6c7ad1a411e9e3d38d209b17349468f8d8b1a390ede1db8d14876b0ed468a43b387663452373c6e71a391bb63768d1c9b27022c27780551b25099e1338d1484d709ac68e426584ca3472130c2611a2909e668a82791a3909ce68e82731a29098e1318d0a84eb347413a8d0a84ef345413b8d0a84d309a4685427b9a1609ec68e427d84fa34723cdc79b1a410be668982f91a1d0bf66898d0f05fa348217bcd151a420bdc6894d799a4235e468942f19a1e0bc4689430985861e141b88308873f0e7c68a43ad875a34521d7c3af1a290e961d28d14861f0dc40898785061d0e761ce8d148607348468a83031a1d0bfe68782ff1a290e6e1cd8d14824b049468741d983b234420f5c1eb1a2107a60f48d10834b069468b417d9a22343c0be8d0a827f343c09f8d1081a734440698d0a83cf079c68841819a2a342c0c08d1082ff34540bf8d0e82a334440a88d1a8c6b346431a8d108c7f3494688863f1a3118ee6888d190c76346a06fcd111a1a037c68c4d2d9a2234346968d18902316043c287af102119fe3c286bf0cfd12262c084ef0911154e2a98d188b6f16dc68d46878d0e348a345cd1f0d16348a347c68f1a3d1dc669087711a450cb61968d229b87370c691487f9a46345c43f8d1e8aff15fc69143319a2e0cc469147f99a421fe469145758aea346a1aecd1506ba344a177cd1505de344a18dc31b1a250c9e6918d17064e344a1aacd151a260d5468b4dc59b8a343a6fccdf91a1d0b4e1698d129a97345c6a58d128e4f1c9c68f46e58dca3472375c6eb1a391ba63748d1c8aa3154468c4d2b9a1a34ac68c454f8a9e3462699cd0b1a66344236ac6d51a391b6636c8d1c8daf1b5c68e45298a523462293c5271a3114ae2958d188a4b149468c45418a82346229fc53f1a31150e2a18d188db71b6c68e44b59a1612d468e44af9a3a12bc68c44a99a3212a468e46e18dc2347229ec53d1a3112f602a86bf09de12f2260c0550d7e13bc260407580ea342a256cd1d095a342a255cd0b0956346225bc6bf09de12da259cd1d1a1612cc68c453b8a76346229cc5391a3109fe35f805506e209fa445c88f0de21ebc1de888a9a7734ec68a426f9a3a09bc68a43659a260d9468b4d719a2e344c6b88d0c86af34541ab8d1685330a6468b426d84da342a6cdcd9b1a391ae635c8d1e81af035c6914e4f90ce390468e811f8026047a726c66f002634fc41a876b0f29392600986b91c910cae23e846a86471a0c433870486330c8c18c8240816f02dc686431d863a0cac1204e4b9c8a047219cc339061d39261458254924b07fc07f876d05d60b2a2bac5751a4523fe47f89249c8f0b8c17582dc865b0cb4689407d80e601f42aa4e35869a38d2473c8e71a4938c60ff8e309c8b1f8c48e4e4380260a0412a42dd85ba344a720c6831a61265624f89949c7f1b6c3b343bb8776345271ec13103f538ee197831f048138e635587310d9536e63b680ff05d6)) (q (ReplayFast.packedGroup 6 0x19260de8581111e13bc3244887911e1ebc1de88868c8716040de84ef0c8518ce68c86331a4918de69286371a2118c668d86311a2118be68d862f1a4918b668d862d1a31233e4678d24918b23146924885911e1bc41de87af1109223637883bd0f5e2232444c88f0de20ef44444883911e1bc43d78882880f101c68b41b1836234320d9c1b31a2d06d668b81b51a19068e0d18d1090e3348c4388d2490e734944398d1e808b0114685404f809e3432025c04b1a1901260248d0a86bf34541af8d1286db0db4689436b86d6344a1b4c3691a2d0d9e1b38d1686b3345c1ac8d1486c70d8c68a47178e2e347a38fc71f1a3d103e2078d16880b101468b40b3816634323eac7d51a451f4e3e98d228f9b1f3469145a58b4a346a2d3c5a71a35168e2d18d1a8adf15bc68d44138826345a40ac5810f0a223c40a480d911e1ebc3c2880c9027223c3d785811025232e4658d2491af235c69248df91be34923e8c7d11a451f2e3e58d22901716043c287af111e202a2d6c5ad1a351f263e48d228b5f16bc68d45a98b52346a46dcd131a1e353469047738ee634823bac7751a411e7e3cf8d20901334944048d1a8ffb348c3fe8d248603343c1808d2085e734841798d12900734844018d24900f34844038d1a860b34841828d0e85f7344c17d8d20805700ac68740298052342a3b2c88f0de213bc3b242a58de2022c1de82a482ef34440bb8d0a82f705ec68741899a1e062468541799a2a05e468841859a2a061468841839a22060c685418b9a2a062c68541238246343a460c8c11a49230e46d8d2490b3230c692483d9a2a20f4692483b9a4a20ec68e4853911e1e141b88858907f348441f8d1c909f34744278d208f331e6469043a387463452423cd151a4a211c69048519a42214c68a48419a2a34744288d208f5334544208d1c87430e8468a40898112342a042c0851a1501fe03f8d0a8107020c68547539a42349468e87531a3104060808d0e8217042c68943b1876234520ddc7a91a4104a60948d0e831f06f404583bd037501560898055037a063a0c6c11300aa0dc40de818c8b6316c468d45b38b66346a0a4c1491a21050e0a18d0e829f053c68d414b9a22052c68d45b58b6a346a2d5c5ab1a35049e0938d0e8243048468743298652344a14bc2971a3d0a5614a8d0c865f0cbc68b43338666348a150cd1f0542343214fcd17053e347a3ffcd250ffe3482402cd1b100a34823fbcd210fee348a0a9cd1102a6346a0a3c1471a21008e0118d0a829b053468d41418282343a012c0251a1d11f623e8d188a5b14b468c45478a8e3462243cd1b090e3462240c4811a35121668d84851a3115162a28d188f0334746908d651a451dee3bd8d228ef31de4691477f8efe344a3bbc7811a251d7e69087771a250b5e16b8d128da71b4c68e46dd8dba347235fc88f0de21afc3af4763911e1afc27786f10ec51d9e44784ef0d7e1d9a297c52f1a3114ce2998d188ea334743a88d188f3b1e7469047a18f42348233bc6771a4119f633e8d208cf3348433c8d1c8dc71b8c68e46758cea347233dc67b1a3902060408d0a830f343c0c38d1480ef01dc68544b19a3212c46854d3f9a7e342a038c0711a1501ee03d8d0a9ac7358c68540279a1e009c685407380e6342a023c0471a15010e68680431a151a163428d1e8e97347c3a58d248e8f347c3a38d1c85170a2c68f4107820e347a43cc8791a49134668f84d11a311c4e3898d1e8e231c4468f470f8e1e347a3a2cd1f0e8a34622bbc5771a35120e2418d1a88ff11fc68c4d379a6e346223dcd1b08f634626accd1f1a1a356468c4d519aa23432149c2931a2d34d66868d351a311d7644786bf0de213bc3ae47618d7e1bc4277876090ab223c35f878510a9215e44783710f0a1afc42b471b8e36347a35bc6b71a3d1ac63588d1c8d5f1abc68e46b58d6a347a356cd1f0d5a347269ccd391a31359e68c8d671a45113e4478371037a113a1fbc3f71a2d0ea61d48d14872b0e5468a444d911e06f41de844c91c3238469248e391c634921d3c3a71a290ff61fe8d16888f223c1de8371088d077e0ef8d10886b345c21a8d24885f34542178d1691a7234c69248cd919a34921ccc3991a2911160de83bd06e21112224c88f037a0ef41b884488897223c1de8371037a112a1d5c3ab1a2907de0fb8d1083e307c468844319a2a34442188d1683f307e46884397872e3452468c8d11a490fe61fc8d16918f231c69244419a4a110468848e591ca349246ec8dd1a49236646c8d2487f70fec68b41fb83f634422aac5551a31152e2a58d188a9b153468c48f191e2349243acd251a3e21d4691484d9a4a213468a48499a3a212469248c99192349231ecd250c7a346a46ac8d51a4910fe6928d11087e34523accd250eb234623a7cd250e9e34723facd251a461fd469048439a4a34744218d209003349468d88011a41211669288451a4121de68b8d2510ee348a3fdcd250ff6346a3a1cd251a3e1d0c68e443b9a4a10ec68b44339a4a10cc68a4d559aaa34926b5cd251ad634626c1cd251b82347a31ccd251a3618e468c44118822345a05fc0bf1a1906ae0d58d10837306e468648819a3e220468b487b9a2e21ec69241af9a2206bc68645738ae6346a26dcd1f09b63462315cd250c563462314cd250c52346a313cd1b0c4e346225dc05509de) (ReplayFast.packedGroup 6 0x2e0c28a8b891c5e06d4060849b014e2e140fa81451c9a05bc03381d7120627d449640a7836a39340da80a716fe13fc5c382bf007203ec0a546df8bd612f2053c6150a2a06d42478e5f1cb202b405384b9097617ac36f8d169cb300e40798d291cb1397e0da8e4d80de01d400c4e198e2a23aa691c0a70031348627e8e288a2b06d401c85150b6616d45c28b7b0a222e1c15f8d2103ce03ec03b4d218a2a16cc5c285b516f614445c381b5057e13e45bf8ad902961b6e01c81bf01f2348a28ac4fd170614545bd8585170114560da80390a071a9c24444fd836a00e429b8b7f09fa2e1427c84ff16f62e1c35284890b5513f62d385e50bfe190c0fa41b5949606d429b8b7f0a0213f42818513970a2dec5c38e5f0b4d06d65258b830a2a2e1428985010a2e2dec5bf8b87091e38642da8b810db606d406480c5097212ec2f686d503f602c405a82548db713ac38a80c71c9a34620daca4b0a2a2e142808b7f0a262dec28b8b8708c62e0c70c8b810b6a2e242478d21096a1b6c36e86d51716199c45287890eea1dcc3b888eb0f7218347168b6909da223402581b5081602da690c48f093612dc33786ab0b8217b436784ed136e010c4f2807f12da006c22c45159496179428a80c9018a07846908e65891e12e2690cb8314962dfc05e84fd0a062dec5c386a5056611bc348868d0eca348228ac515149639945bf84fd0a062dec72f8b869cd31a942444e658a2a1794300864303d610a47328e67804e36fa732c5150abe2e02688c7750e7d14562f28a4b0b6216cc5bd84fd0a2a2dfc5c386011a22191c0a54e638cc635ea730c50b0b622e12287cb7d1cbe2e1c285850f170a292c71d81f49cbf1a9472ec03d0911396e46f8b810b262e2229bc53708e611845bd45378a6e169c5c245378a6e292c28985ab16f514de3038e5b0072397430e8b850c86179c2f285e91c662e0415f853701f6029c043855f004d397672d80390b56169c5bd8b850a0a14445be8b87057e14dc07d80ab00ee2c940df8ad89cb715dc2308b7b03ea385c5c24e59970a2e1c2858b7d0a2e292c247851116f600ec72c84890d4e11845c4858b170539665c38b850a162df42888b7b0b6a05445c48b810ac622bc47885eb096e210a72bc99b1375395642186e69ca7210c47444ef8d3e13ba728c623134227c44ba84789c93149c2948e490a4a2dec5c2848f0bb61dd45c0858f1c9f158c0a24e4d8ac60542724cb87170a20744118b8b115223b239fc7730bb51cee387866684331cec10c873e9c7f040471ec0270fc138ee5c38b7d1c6613d428385e716fe2dec30086430b611cae3f889a113e227ba394c72b0cc21ca2719cb8716fa2e2c36186ea9c5f161c5c04e2b96f6164c5c04e29970638662c18b809c2f163c5c04e0d970e198432d88770f961cd43988b890dd222bc37dc52717091be637c8b870cc209540238e0316fe36d401c8d288df32d64142866104a6095400b86f90df62e345bf84070802119409e4e038d1a1314701868d098a1a443308b8d10ce1c045ac8e0d14960254592840304ae011c06181a89c0b38145be4e038d1a1a4c7018a4b1c1b150c2a48e0796fa2dec702c4511701380e04b809516b22c9415982a5081d37ae0b083a30bde0642691c0ab1649348646788df171a1ed45c44d1f857e14da68ec9af08b2346e4cd89709a332e245c18b8d0f6a1a2c3b887d89a2f2e245c08b8b0f1219e43738d138cca35ea688cb8917062e0446188cf17162e343c487b50ee21f6432d8d7a9a170a042768d5d092e0952447c2b9056a23c243ece4f1a15047e68e811f1a151e167268d0a86e3392468f431d9a460c74689432b8656346219cce3d1a210c6668b83191a25044e1b8878502260ce23eec87d1a2501f668c807d1a15043e0878d1285b3345c16c8d128de337ac68b45719a4215c468d43bd911e0ef4714408b8de20ef404587dc9b1b34846c68d1c8ab3156468e4b399672345a0dec88f037a0dc470c4d0f86e20ef47158d0e9a2b38ec68b44ef911e13bc71f4d0d9c5e3462057c0af1a191f8668687e11a152b766908add1a2510a62148d0a809b347c0268d0c8b03347c2c08e328e471c8c68c46b38d6634526f9ce071a4537966898e171a4135a66898d691a45040e0818d0e85eb343c6898d2305ea34526dbcd0f1a2a344c6908db71a2d349668f8d1d1be6349236fc6df1a39212e6928d1510963472082cd131a1e345c0828d2080af344468680571a1d378e6868d0f1bca342a3d7cd1f1bc634322bdc57b1a451e8e3d7888f1a4216043d14df79c1a347a6f3c88f0b0213bc70241118222344a6f0c581111e13bc6f04dd79c0634823becd231a2e1df46894dd59a1e34546928de71a41374e27785811bed09c668582711a390d861b08d149b9b343c6eb8d109b3b367468e4537837a022c29b4da19a1e344c6d08d229adb343c6b68d129b8f374c68f4dc19a22343c6858dcd1a1936fe6e38d0a9b3f345c6918d9f1a3d36ce6ea8d1e9b5b345c6898d1f1b66342a6d1cdad1a3d35be68a8d0b1ade345a6b2cdbf1a29203e68a880f1a1d353668b8d1d1a1a368c689464b8b0206f444784ef0c9507860f08d1083b7076c68841e583ca34420d4cd110352345a0dbcd17036e34320d3cd11034e3432323c88f09de06f432346418b02223c27786408c8b223c0de85810c89))) (q (q (ReplayFast.packedGroup 6 0x14ec2a480890e022d640ae88eb0bde087c0ad81d9036a064c023829e836b057410c88eb1712029c0978b7f171a033c37b8b871ad614ec2a480890dfa1bfc5078847075e06d43368b6313661e1c150c9f3134e196214fc193049706440918082843f292c0978b7f164a02541eb8b75049602e210cc12f16fe2e3406786f7170e1c045ac82b30d4a05745c288951136218435f8b8b17121b4c2da834b102a1e045c087d10bf1033e0ae8b85171a04bc5bf80a7019e227444a889b170e2e2c5c4853b0a921a945258089043216d41a581d9102a204c59287990f3a1a2c04a86670e2602f210cc61f0b69033e0ae8b85014e360c477829f0a7a292c2da80cf03862c940998e28819f029c14f853d1496360c097872916fe033c0ec8b25012a041a067c0a702ba0a7c6c18b870a7a292c15588ed0bd62e140978b7f171a17ec56c85e30c4a26744d189fd13a225dc48d89cf04321d0410f80cf097e122c263429f82ba029c6c1812f170e2e145bf8b8d0bf62df42a885df053e03a431289a313a2273c2538218853f04bc0538d8302ba154401d8729056223bc5c682a115b20a7c0ad8161164a2dd41eb82a30b6a0d2c078815502f50a860ae80a71b062e145c6812f037e2c94098813316d22e0c3dd868b1c1619946dd429f825e029c6c1815d0aa200ec39482b111de1a9c0ac84cb164a16d41a58155024a048c1068241053e066c15044cb825e029c6c1815d0aa21ca45be8b7f171a17ec05484cb134a2804279818f0c161a3423746d782020062279c12f16fe17ec201886d10322dd2265c48d12f2131a0aec12f16fe2e342fd80a702ba18fc31586d70a7215142a38b7d1c662e1c5258089091a235c37b82ab17121ca434a8741139a27f44bb89fb09960254592815b031e1024279886e8daf029c0ae8639171a04bc5bf8b7b0dae1bdc72d8b8682bb029c0ae8b870a7e151470346fb8c8a07aa37cc12f0d22119a044ca4b01122df236dc34b102905765c6812f16fe029c37b815d0a721b5e09785138d1a11aa0d2c12f0d1a119a0aec12f0e5e2dfc5c686f711262e2c2f388991712029c5be8b811c0e151c35385af0696204c3458e0b103e1ab442d84a70abe061c04241598cb61974705412f814e05745c3812f02b22e3444e8b850a4e14b47034159834a04bc0ae8b87014e183440d81590a262e1445786db17120cfc3e78883110e203426f8721081a1a9c5ac8b251c0e024c2958a4a834b04bc0ae8b87014e2e2c71988a90df505665b4860d170204bc0ae8b87014e206c2898b85115e2e2436d81a51112221c39087cd16b22e0c1e883d90b062dd4592816502b2052a0d2c12f1036144c0d286d71c0e17ac42a86e08daf2e042ae812f02ba2e1c5c288af06b316d45c441a5825e05745c3881b0a262e144578b890c1a2e040d285f30e62220c70687cd0cce2e0c36b85830b6a381a0d2c6650df22b6440d860d025e05745c380a7115e2e243e488830e421c7429585eb1c92292c4298359038e0694208471d82ba029c5be8e070dd214c425380848df3206c5b48b81025e17bc2898b850db6214c1d183af16ea2d8c1628563101d1b6e097815d170e22bc5c4881b0c1a2e043ce87990be6220c3e687f90bf3160c5c145f38e3a1c6c33345139702029c293852d16fa11445bd450f858a2d8a0acc889031e137a044cad900b602160428013011104be5c0812f16f605640ae80a70b1e164c5c28513171104be0ac815d014e14b42928531170a38cc5258b810b0616445c18b890ad615843cf8799108e04d45b1812f0a1d15ae099813f0aaf070c592415982ba2e1c0538639170a056429285310b5616d45be8a4b17062e242ef85f30d2a188c4d089f113de155c5b4856b0295155e19b87b90fe1056605386390aae05640d0c5750b6d05660ac8b83014e18e45c2814b02662c940e18a4b0a56381a0acc0a70c7205742ab88ef11e2206c3068b8902962e142b285f30f722da42b58a4b0a562df42ef8623133a27f4493814502622c940df8ad91bd605640cd888d09bd05660988b2516ea056420586f9034115ae0e181311649155e40085379c9e2e0228ac9b10cb1144e29388d71c65143e17382dc89fb1cac31144f38f6e2da20dacb89170a1cbc0538b8d113635ac47586ab0cda20b4366415d814e14bc5bd85291c09029e0538b7d036a144c5bd850f1cc216c40a885b5170e2e145c086a50a1a292c15f8563093e19e40ae8765108613f20aec1b509e62dfc053851316f6143c0a88b810ac62df40ae8e61170e16d438a8d188a2706d40538b7d0a0a142428944f3836a029c5be84f309ee144e5c281f5149506d628981b51709144e0538b7d0c3a13cc286850b0a0a18845bf8a4b170e2dec01c82bf0b6a03ec07c86db17022b640388d230242158c24f88430cf213f66bd86650dd906d60538e07014e38ec01e8e690b6105760538b7d0a6e2dfc27984f509e2144a053c4fd1706029c095815d0bf22c920aec4fd170614540ae8b851702155c2d98b890b622dec34b81b503ea1794053812d16d20cdc3dc87490ad6180c4c4864713fa27b43f8415d814e06d468b8d210bda01dc0ae80550241348656c81bf02562c9268bc51502951be623686f90d19145628a8d211709145605384fd170606d401c85e503ea190c3018b8d020204b40aa8b6906961eec3a440a789fa) (ReplayFast.packedGroup 6 0x86410b8c390c1a069460d88c70369086642c81b4842f30dc46281b5987a1e2461540cf819e11ea0d2c50b0a2e309453d848f09da02b40558ba907962cf20aec7f50ff6033e230855d185503362318461019a139c43f87490efa36ec61f86a70ed21dc4067815d0ffa069461b86170c3a21bc21d89fb183627f44b2821705d22fcc184830b04062db41be812515e106963b8887f187e1d2447188d711be306c61e8c39102e0aa443489fb13fa25944e681a50bca190c215842d106a087439e41a5987230f432f8665043630920aec61b102a30dc1a486411836179c44b8c3c819f1a9c3f28a11036a16bc3388c370c42228444e8895183630e461e843708621d9c36e82e9184a1e3c25089d304e227cc49e82c8819b069423080cd019e06d439a815d18720afc15c8763056629ec5d48d0b0126183c59e40cf88c2069410c80cd08c6033c10f8c370c32185c30d88770876306c19b84ed0c1e106420a83591872145c155435990ee30fc46a82b3187a1d8440b886b13fe27e44fb883906fe090c5b64337819a123c612850d055729ec14fc03b0911087e067860109da171424a848f0c82309443b88d711be36ec61e8c390cbe086e36186e48433086430e8c370c02190c2e284ec834b118c23084e9034a0864067861d186e06dc09e864902021ff401e8154843306d431085b1186d069623084eb019a06920dac7fb10ee1d220d2c2991a8206b405b80dd02ba21dc0cfc43b0831057639a87651871033e3ef874918761dc43f68876819b1a9c352874918721cd443b40bd8d5a1abc4444089970202f40668b850112033c5c485910b55033e04480cd170a02f401980af0f9a16a4353861f0292204a044c0cd170a02f45c08b830b060d6405380bd170203345c28b830b0600cc05788af114a2e1c5c5814b028a14ec2a4881b0ac6292c04481c30bde37ac5928b750c2204c4095815b019e2da40c88771075e143c17040cd817a03342d840cf806602bc44387b9081a2da2066c0bd014e14e42a28e330bce151c04480af0c061bec01940bd806602bc09780bd019a2e241a585ad0f9a204c34d846a819b02f45bd8b810066164c2d38b85115e381c5c38b7b1702164c0a587e5014e14fc2a18b850b6e292c0998556806702bc01988c511822e145c480cf0199048e32c8dd90da1033609780cd16fe05744d089f113de048c5b48d77026a2e0a0aec12f014e02bc01988c516fe2e142fa86230bba2e02091c0af006623045c4833710b22e1c34a85370fe5033605380cc8067029c0918033019b11ec5bd4033814e048c31c8b85025e2dfc2fa8b8b0bc2188c4d089f112ea03344788b890d2e0574525803308f1057605385431c09048e0668b89015e029c0918b85119e38cc29c8e2a824703345c480cf8b222e02066c0af11962e140678b7b0b6a38a40678b7b014e02bc46588c91c6616d41a5803d0a7a292c5c280cd02aa15aa066c0cf16f6029c05788cb119238cc2da86a706961f344088b8b170e14f452582ab170a17840978b7f0bea18944ce899f134627f44fc89d112ee27dc48d80cd026607ea066c0a7149604bc5bf816d03b22c9404a80b90992033401f85bb1ae620da067cb81015e232c5c2858f1c9e200205ec12f08d102be06780af16f605745c2812f16fe2e342fd80a702462e2434b8595017a2e042ee84fd0436394205ecb8d025e2dfc053815d024623bc6c1870116b202bc5c28b89017a1edc5b4886708122c940e18a4b0a86381a091c0af16f604bc5bf81231aee2e0a091c0af16f605740da8b84817b02bc0ae8b8d025e2dfc05380bd03ba154c0678d830246219c0d68e0308d5048e053815d170a04bc5bf8b8d0bf602f40ec8ad90bc602bc0678625134227c44f78b7b02462e2434b859502a21fbc2b18b80824702bc5bd815d170a385c3fd40cf815e2dec0ae8b85171a226c10c8b89036a1be205ec0af16f605745c28b8d019e1be405e8123113606d45c440bd964a04bc5bf80a716b2026406f80bc824702bc06786f902ba2e340978b7f014e048c5c3855311de23b42a586f701d21f442f587231bee12fc3564123834a2c940978b7f014e360c091819f1495069605780cf0df22c945c683dd043d033e59280af171a033c43383dd034a087e09a8b68819f0864592812f16fe087c0918a4b012a02f410c821f0246033c5254123814e048c074421f843202bc5bd815d170a029c0d28d83036a23ba10cc0af16f605745c28b8d113621845c481a5036b385c2d64123971a04bc5bf80a70dee2e1c2a18d6b094e2df2067cb25025e067c5bf40af825e2dfc5c680a7019e1bdc3808b8716b214ec2a48a4b011202bc433812303b22c940cfc0950531048e5c680cf015e219c053812f16fe1bdc5c3854914961c045ac815d170a070c592840916d21eec0998b82815f05745c280a7025e2dfc5c680cf0dee2e1c2a48a4b015e048c0e18b25036e380c099846e824702bc10c815d170a029c0978b7f171a033c37b8b870a762df42ef85490112292c2fd862503b2267459289fd012a249c4fd819f0b7a21aa057c03d014e04bc5bf8b8d019e1bdc5c382191ad614ec2a4808914961c045ac815d170a06d446a87fb0ffa1fd45c58835015e076459280950243350469640af8386055459281230242061c06180ae836b029c0978b7f171a033c37b8b870432)) (q (ReplayFast.packedGroup 6 0x91a059c0b3092e13b4307824786ae1052059c0b1016610620b4c20f019a118c230852d0a4a14c429784d909ae1354267847b048e0ebc17c82f50ef6086c2b6843311da21342ed816302d2105210dc47b0ee215743b4865f0cca1f2443b87ed04361cc467842f588c2118c066820f0a62136426b84d508f6091c1d782f90026005c23e82f51b761f7c43b82ff0b92061c09443af8ef21bbc6dd42f988c2118c066820f0a62136426b84d508f6091c23e82f91b761f7c43b83af05ff0c0c17f8814875f118423180cd041e149429884d909ae135423d824705f236ec43b87df05ea0ebc2e485e1830e02022e4c47b099e135423e84d90a6214b41ab85c902fe10c41da834b102a214408181288b93030c30f8a85058a29b21d7c46108c6033410785250a62136426b84d508f6091c17c8dbb10ee1f7c23e852f0a5a0bd4013834b102a0d5c1d782c5027e030c30f8a6c875f16b439884a718b10be617a87710dae049c1ab847b0aba009c17c813e848f0bd4080813d027e063c2ec816302b60594123877100321574013812705f3030c54182c514d1091e6dd87df1112233446083af0769083e2318461041e370c46d8df91b4236ec3ef82dd0d4e0be41a285e1102a232446085c90a4a091c0938d6c848f093c1238d690cfe1baa2e4c46108c6083c6e18dbb0fbe1a9c46d8df905ba0d142f0881510ea183424480371ada17242ab45e1841e11842318dc30369177e1548041018a25ac6c8809c8bbb009c6f18d6d0b93125c27645bd9b360952154c4a1055116ee3c788b90b7327544fa8a068b5f156c2ed45ad8cf2357a2b6c749098f0d2c21244078ab617c42ed44038aba3212107c20f019a118c2308101027a04fc0a181450c1e187c2138403084a101c1fe84c7189a0b145ff8125024e2c142b5c1731b7d131e324852c884b1d246dd86a7102a1dc2201c4270c3e183c1a784490806063c26c84eb0c9221946268c91104e0dba201c61f0b9205943228c4c841f083c0a2431784d20902184c6710f25083e2d687fd0d4e15ac23084630a1e0ba40668101027a00f409f84c710ee06dc6dd86650cbe083c1a68309062e0a1c1498241005608341228018862f104c6d58439018603c4534420f836e066409f803d02021ff417485af07e2100c184820f084a2ff2184c125024e0c246df822d02e6030c0788a2e841f11845d28c091672083c2fb83171292259c4c58a030ada16e443545af85d216bc6258bf7024a0c241018af906fa2dda2d7c8d911c2238c62e861d0a4a1b9441a8c60898f1184080813f027a16b43fe856b08c6143c17484c7069e16a420f8c4b119a236447088e31a1e36ec62e822d056a199432f861d06121b9c2928bf917f61b0c5fa45ad8ad61184231850f05d2131c3a4860d10ee0d3c080813d027e107c2d485ad09b2063c0b18019024e2fda2d6c61d18ba234c62545a982ca0dba2b5c46108c61574287421f85361c92066c46308c2087c066850e8aaf350400c4543893e1ccc6134537891e39940818517804e0062287c7710fea1f7a286c9450a17046c264c99b124511e66cd86ec819f18740a240cd88f200f406780cd0992370c27981450b0612242c586a7186113f647c801089e711c41ee44cb89da02c223cc47908e213241ee8dc2899300f4067846308c21f7c35384890b69131e43887791b75122e276804a88f300f410f80cf08c6118423c86010b6212242ae86a70d4a1a8461887df0e9230bc332877910ea23143998c330dca1e2c24785e517e2040c2768e65024e1f8223ccc2d086f15740a243af824e006210fc471043e0ebc3b88dc3085b0f740a2442b857e1d921eec6710ac600844928e1108b50ebe10f846308c206d2154c01f08b1087e067846308c2087c10b87de843f033c30d821f0ee21fb462186a70db5087e2318461043e1d246dd86a70b5e1b6c3b8421f843e1dc43e482a90b610e064e3896e86b30604042433784fa1bb2154c7ed0aba30c210fc0cf08c611843ef82170b5d086615f82b3016d085e3538e5c819f033423184610a5a149429784d708f6033c23d8219042e157410f8dc31b761f7c3fe88c1119a0aa46118c330d860aaa154c55d05520bb45f88c33061e20d410186ea855337e416e8c19186604941c08aee843f11ec10c82170aba30b423d855d08e2162c10e821f05d20aa46aa82ab84de1baa154c55d05521f7c4608c230d8630ca154c55d0f9230c210fc76d0ce211ec2ae8dbb0cca197c10d86ab043e1bd469e89af134e266c4f9897113a634e4361878c843f157461a421d8eda07fc338879313a627644f989c7127a25bc165800508b5086623d847d0431086e338847b0aba1b94374882d0f1a27644e3896f1ace366a10cc7ed0aba1b6c61842178aba30ba067c7711b76033c3ef41a58cf21b92067c7f50fca05743988dff1be503362318461019e0334296852f09ae11f423d8c37187222bc39888b51876306c1a4881502bb35743c040cd819e118423180cd02ba186c61b86011bc2190461285c7185615743b88dbb11121c6c24f878082bb118c230815d0ff21dc43ef415d819a033c2308463034a05740dac5b50fbd06962da874882bb1dec3bc86650c1a1f244448c3b09c21c5461c88b1115e228c60d8c37187a179c42985db075234ea067c46308c205743ef874918761dc443b8875019e) (ReplayFast.packedGroup 6 0x13b44e189c9137e125c4f2899b13e625b44c289b30a321474367861d0182096c69947d18c36185c4ca87bb93921e864cd89848f171ae43334787820236fa3a0c6f70e8239723bec7710fea21d43ec477b8fea1f623a0c0b30ee2118c23086a70d4217cc3ec473d8d5a1e02395c6790ccd1bde0598771014a118c23084c308e2120c24087f90fb2217c30686f7050a13b4247849702ba127c33786ab0e66182c4e189c9137e27944cd89f312da26144d984590a3a1b3c00d80c104b6020a37bc7710ff21f6438d872106420ccc18b412d90821baa059c0a5098602cc096852d0a4a14c429784d909ae1bdc19646f5804e1bd238ec2ad05491bde2ae8671062211c41ee86f70e3a007c22d896913e624f44868331050a1c2437c817e8e3b0c441ee818702fa0cc4389c2850e120d3c20f819b127e38041f046f78eda1574338831108e21bdc00f845b12d225b44b789f313ca271c49e890d136e276419882850e121be437f8339094e186421f47098eda07fc1748d948dff09bc375882d1aaa1bee3f6878c8df3066c06180088def11c418883dd004e011c04046f59bf236fa377c299016d1b6e35c87248da7130c28d8519018e1ccc27546978086020a34acd551b1509e606080c5030210a2139c27304f2090210ec5e50c8504b605980a50622118c23084c308e2087434a8239047e1a94350812d06620cb409883dd027e104c34b86c30da612846df46d38eda07fc6ef896913e624f416482e910951b0e30e849f1bbe25ac4fa897f0a32146c39980c70f5d1a5e1a78dbf0aae212c00c84a101ea03240cd84970976290234ace5d01650876052832d0166186c3f6855d0ce2029418884c308e21db410e82e9007a16842448993131e1a944e389f5130625bc4ea89951bbe351c3c6849b04fa20b43754625818a14de4b585370a39142e013850a8c4735746cd8d448c3320bc71c45f98ce217e230bc2850e6a2194305c7090ca61c2a2fdc0271ad917e615485dd004217de2b1845a885b0c442164317808e095413183168beb172428e45e38536368a1f6c3f507da36aa2e4c0c702a109d613a827b0481142e0c3827d010d077e39a86210a4102ce059814483b33574285416986b60b7a059c471014a0c441ee832c814b02cc231846102d21f7c6e180a50ee203fc00a85c908e2086a0b4c0a5006e02cc23184610bc61dc428787f91b7605a42af860d002a11842fa82e305ba0b9c09e816303b2077c0d48889104e206c1da45f58c1a118c230813d02c607840ef81a9034e22242ea882509da199c29787a1181a2ff22f1c5f50bc6029400a82e101660b741048345061e0d6a2fac0b3014a00542e487e508e21db41ed45e38166029400a85c90fca11c43b483da8b930bac6e18e46819b1db41758792814b02cc231846108e2029408580cd0e9236ec3f287690ee2160617583da8a170d341a7850384de095a203c50b13b50f6e2b180210ce2244c22d42c593ca25b2066c60d014a042c00b80fd01660334231846108e200f4095840702960f6c3ef86a702d20f543fa84890abe008429685250a62132c08d8117058a0b9c0b6808103f610c44448825104e1e042538c54899724844e3896f1ac2116a1edc0a5021603f4059847107b5109630d843e880f029408580fd0166118c230847102c61f7c1edc77107ab0bac10dc563004219c408d845b036b0e0449040a58166118c230813d0032029426381630fbe1d2443f820f0a4a14bc10d4163807a16d4058c34b02a90296230813d02c602c424b803f0c1e066401e80b3019a118c261814b03b206a40ee81e10292077c0da8dbb084a1da43bc87711b861dec175856103fe03fc2ed83d5041e0a1429780a511da0b341a7884c87ab03fc0ff803f0986135c1ed80a5059a0f541df8c86814b24fc4a289f51336243c49180a50002046a1edc3db078e011c0628a92836b058c24b860f016603340da87790ee2370c3bd87c90ac2176c20384d710ea1c8430d87ed17ca0f1c646440783fe183c10788890a5e23c4338882d109a0d3c6dc41b590be058c24b860f08c611843ef8169041e14940da82e1104e22244608406836b02cc010855f01620a1423184610fbe1f940cc80cd098611c407f8d61008e116c4b4896b12da25bc4f989f513ca271c4868957131e26dc49080090b42046c08b805b058a0bac1f387f50b5a22b471c41698d4e1602059c46308c2130c23881690166040409e8145027e06d428784130032131e30780b102c6063a209c61d004e12840648d47075f146c29b896a841f183c24b84ca836b11840598101028a05a409f861d027a183c01e814308c6192421184250a061f7c3bc877111121fb43d78c8d018e113415d8abc816705a4231846101661f7c3538e5d08c2118c0da80b388c2118c1d78169041e130c23886650cbe1dc43bd80b30f9221dc43f8735098e12040a886710c4215b4209882f093e38e44ca848b8a6e26d2209c48b096a104a2b6c2a909420bfe17f896a8a6f27d44bf44c790ee21fc2ae87ed0e6a131c3528cf0898f15743f68735091208dc3b28cf08917061c13e86e908560212209c60d091e38b42458536816711843a485b508c21d2423184c701650bfe4fa897f0a3102ce230874902d21a9c17a80b30dad0be6300864285eb00dc24440b3841e10cc0b480b305360d5c20942478866)))) (q (q (q (ReplayFast.packedGroup 6 0x18c12d817310b32104373485188c6139c270811f028a1ab433c86670202009c35687730eea00640bd80450bb6213c25a88390be204fc32487429073213c25a81a490330b8c1d84817869a178a0bdc17b0312176a1aec26b04ca0902190c49b02da018a08fc0570ed6118423187af08e219c4190811f06ba00842b1845b12da25bc4f289c7120a27643f984a1018a0104032806304b605b40b7817508620d541db83b1105a0b8c3ca47f3853636b23bec2e305da0d546bf435d823e0c8427084e708c2118c3d78057064a19c4356847106ba128400f80c500820aa44b689e5120a019412d8365084b0a6c129435d8ed61ab40a287e906b90e5e3bb855a823f015c3b586ad08c2118c3d784c308e2047c1cb87e9084a1bde2ae86710942007c0628041055225ac4b6896f13ea27944e3897f120a276428d806300ca1e4c3c6861b0c3a05b412d82e3070a20b432ac43f077514b6353833f102110962ae80570fd20c44338876b098611c4296802107b6116c17182ed12d225ac4b7827d13e627d44e3890d12ae263c4ec878d105a1b1c32a819b03020eec21285a08d8f0a0402382548cab0024063818107760ee420e834d07c114b602b87e9007a04c409f8489018e066c11c86a701f2291a1cbc67108c2118c3d784710a5a1204241811f064219c4356846108c61ebc261847106360ca40a280210ac6116c4b489f3121a052c063819b00120a0418b411f8642015c3b586ad09c2139c23084630f5e047c3f4855d06ba031401e848904721a9c07a8ab486bb1574238810b072e0f6c01e82e305da391c2448d7f04fa0d7c3bb855906ba12d42ed411f8ce2118423187af08e2047c296c4a1003e031402082a9028a25b44f2814b120a132e0b78062823f0c84338846108c61ebc23886f50042158c22d896913e62434261810b027a06640a580c7098e002400c8281023d0f5620684090e490c86230846300ae1dac3d7847106421fa42ae8581072f00f409f8489018e08e435380f915690c862388219828a03fc1ea415d82e20472059c29b1a49029611a833480af118c23084c3014a02cc02b852d0a4a14c429784d909ae11fc23e847b065a057433786ab062211c40ff82190fea1fbc14283970642129c6a7896912da27cc4f289bf127a24344ab89b70e1a1be432a8333069e09741f182c906f61b42190c31102ba1fbc1cb87710fea1f64438828506421df2199c847087e23c2190c047050a0c8419986f702da1b1c3f9834f0fa2205c38e80830036009c07f855f05ce132c08e48179762162c5d646c78d8e1fce0c08155030d1b1e142834f0fa2315c5d786c70e3a2de23e8c16106dd1df6023866f0d56182c4e189bf138a27944f989c712da26cc4ae8d630106096c13686cd069e20b41f1841d11e108660ae847104320cc237bc04701020214014826304810866398866f050a0e5c30589c3137e27944f9896d1366353c6b180470106096c71b826c80af029402b832c82cf08643b2405782ce13ac230846301661bdc3f7873509c6015c261847109421f446a784bb0cde1d8c4b6856d13ca186c4db87f91a4e2294669477b85c61eaa37bc16709d6015c059877108c611842618471072e14de2508d610b5a3504154873312d225ac4f989f5137e25fc305851d0502030406481a7016d0e5e3b8885f10ca1dea0b3c0a50662015c06280b30ee2118c23084c308e212840b387f50ff2186c28d898113ca25b46a785ac82cf1dc426187d910be059c142815d0e66353c17fc60b12d2072e4f989be82cf128406284c30efa05746a787390a6d015e052833102ce118405987710fea015c37b84eb0fa21ccc27184c308e2127c33781c3039612dc6eb86a11cb9072e6698ccb0b0e162c17f845483871a943b082370911059e02b86f709d61f4402184e909c6186c3b188650e66127c40b8cd71bc2340202bc6f709d61f4439986ab008613a427180b30ee2118c23084c308e21fe424f866f0fb2217c40b887100ae12dc2f68dd70cba059c30589c3139226fc4f2899b13e625b44c289b308b21474367801b0182096c03f416780860a0412a81671b55015e23080a501661bdc27584e309d2010c3e884810ff21dc423187d9102e21c440c885f093e1ccc26184710fe6015c1cb80d504c6072c12840578cde1aac2618281016a02b43058b4d1542270c4df81c313ca27cc4b689b308b21b3c0108056872f010c1cb825118b20d3c1364397979a059c0e580d301562d341e581bf18e22c3c1908445072d072e02180b7154202142d48181072e072c6384167808609b42d4836f016e059c0398d228fe7217c23887f3199a0a0431e88c511a635ec638865d083e20de136825490331d8415982bf026202da40bc49f0e661d8c44485c7104a209c40d84b719aa20cc3fec26d04ad1fce30587bb0a311fc64218d7a8e830acc3b246f78166118c23084c308e21bdc3a087ef0fa21fc430d86ab0e6a127c3378995130225fc4f289f512da26d422a8d270d9e157c416883304b60c0c0c3835707711fc6230846301661dc405287f90fb21834205840109da12546d547ef8ee21fd443b87d88fa3118c059815c8e831bdc059877108c6118443f87d90d4e39743fc46f78166118c23084710dee1d043e8815c8fbf18046f047d18e661aac14287710986127c33787d10fea1f6442f860d0c16) (ReplayFast.packedGroup 6 0x118423187af00ae130c238876b0fd205f20cfc879033d139e062861d01ee2af410e8aa282fb19b424f86c30aba377c37b817d12d625bc4fa89c712fe27646e8878d0f2620b441a82e3087e09b41dd418b823e118423187af098611c424f866f03160514010845912d625b44fa89e512fe241427380c50082018c035851d0a3605bc39787390c2a200419944e7823e11c42318057090612040c5814509ce0c44435875f06360ca435c878b062e19f414587dc90d7127c337802108b225a44f9893d0ede178e35c886c89cf11c4230846300ae047c0c5814509ce1ebc2f1875f021604f443582e1029605940c745e3893e19bc010845912d227cc49e81ff0ede03fc35c886d062a0a6c2f18e351add21b602380ff03fe0b2c16782e7069a1ff2435c11f093e11c4337846108c60514010845912d627d4496897f0f5e130c09e8199035216d42d880c70da61474310872f10f223bc20e843310a305c40e647858606211c6ea845f8cbe1eb216bc75f11b509a635c83168317047c337849f0902118423187af00ae130c238876b03160c440a280210ac60f7422c896b12da25bc4fa89e5138e25fc48289d904d20314020806500c601ac28e825b02da05bc1ad87390d8a10fc40c879484d3127c337802108b225bc4e389d906220f742b186b9008e09a46df878504da0b4e1ad825684d3011c16982d704ae199c134867e87ab0a2c18b429d8296028606380a08347245c0d18458839f0ae43b3418b80ae1dac08f866f093e118423187af098611c40c58d4f018a010400f896b12da25bc4fa89e5138e25fc48289d90a3a0194031873904b60974362816d028a158c0b78795087e0b8c175835b0761062e35c818a8347258c4b9418b823e139c23084630f5e015c238866f093e130c0a280210ac6117c4b4896f13e6271c49e890d13b2062c3f983dd019a1f9c3dc87b710f233ba0c5cd49027a06640a580c7031e00240b2829c823f118423187af03460104062818b10a2015c08f86ad0cf237943b784e109ce130c23881cf07aa0c44435822904760cd4436486b88c2118c27384e10d5a047c428818b03461ebc0628041039e0f5418880570cf237943b784c308e221ac436c01d01fe07fc2af84a108ae25a44b5896d13e627d44f2893d12fe241416582cf0a360b8c173834d0c3a210421886b290d7118423184e709c21ab408f88510316068c3d780c50082073c1ea86791bca015c290c489045608f419a43d5803a19e4238813d0e7e00f4427855f0912128435284570dce25b412d89e5120a01920e7c4630d5a047c33c8de508e2130c23087af10a2062c0d181cf026221aa0e7c199003a010406280ff0d5a06a41ea861d02de126c0e7892f126227944e3891f1306241c08a852100c20b9c397825b025921ae01e8057023e1ab423186791bca0c5423087af0346062c42885f1818a157c244823901ea29e20d1c03d034617c418f83110316214402b811f0d5a118c33c8de50ede19e46f280ff03fe11c42af84890d4a055443582cb059e0b8c173834d108209f40c083b890d7008407f8943128a271c4cd896f1246115c08d849b05ce20e642081a48be3068c0c5811f0d5a118c33c8de500ae118419e83350456374a0d1c18b10a2047c356846309c2139c23081a28803366c206428f807a122411e8154834721ac09e803d091200f433c823d0d4a055441c81a310d1062e08f86ad08c619e46f2885100ae1dbc27084e708c21ebc261847109061204010818b09420314020828f0622100418f832f029609ce07f81ff02de018c480890313e627d449e897f05960b3c28d82e305ce0d343108841086609cc1d944018262052c079c0c50942066c079816f1482287c2f68e64851f1ebc35686791bca128401080c50082120c07f8471051e0f5409e814b0e7e16d40b7884f00c61eb448282e313ca247c08a43d5808203140cc81a902de018c480890313e627d4486897f0012147428d82810e5e188443c8724851f031433c8de5062a0a3c0a5819b01e628f2147c6791bca0c540a580c501e605bc0c7815b1449062e2408483023e1ab423186791bca214407f80570ede138427384610f5e130c238818b0be20c7c197827507aa103439f872b0ae21dcc2ed8045003200a468a8747051e1c94374840100f605aa39fc109021a1cfc333440d8cf2213c25a86ec87ab0c7c1978275062207fc356840d081206a41ea8d25018e1cbc3a386211a2a148401488f3041917c635686791bca17c419e814b066a031c0cd8225042203e451d8d9b0d8d21ae33c8109021a199c3b985db109e12d423c45f186221ab433c8de50ede17c4333477590821e922f8c7730eea17c40d1886a8be306640ff84c3018e063c263816503b20b3c49f89f5121e002414ec2811b55062e2408483023e1ab427084e708c611840c5814f0e561dd414e81b3021204f214ec6790d5a1dcc2ed884f096a20e43768719042a09d20c5c11f0d5a118c33c8de509c2139c23087af00ae0c542d8814b033621b400b81090256199c0ec8b3b0ee60dbc14e8841096a062c2f8486d818e04f40c784c702ca19e400c81d9182e29cc31080731086362a435c5db109e12d40c186310be121a6688866690a3047c356846308c21ebc2618851018a01040a2801f094219e4238803d027e122430e86a50a3625fc4fa890300ca)) (q (ReplayFast.packedGroup 6 0x77e0ef843b108623c20efc7350fd6186c67f40f388e2008413981b701fe120c24081df02960324079803f0532357405b8255056e03ea0efc1df029509ce34186ab093e19bc68e8e3083bf16c433c8043036e077c40088431a26210c4008679029e1eb4139873f081a09f413d830684e7010c0db8019027a00a41978d1504ea0a3406a84390eaa0b020efc7350c4221840b38d0111061abc4118666816b0294369802102fa047c02b84c308e202d42af828f03be1284062804108ae0ffc4b5896d13ea27944bf89050a3a018c032873502da05d412d843b10860d5c1db41df814a05f436980b51cba047c14780570d4e1a940ef86010c1a09cc21d88ee84e71cd430d8da483bf1a942af811f00ae118c27685d5092a123c0ef8733093e330a0efc6a50d4e1cac2ac81a504fa210c3cd82e70fd621844418c14816b1b4c07f817d00ae047c2618471016a031402083ff029603ce33c84a1004205bc0318903120a27d44f2897f123e077c40088430f5a0b8c08a40b5829611c402b811f02fa1b4c0528483016a005400b81090902118426180c707fe19e407984ed0b8218346cd82730c0210ac4008843067a239c36a875501f2020a19ec80107d909ce33c85b50b620cf44218d1304e50cf631088611a0633ec3dc8c4484e719e442186e711d61d5421980f9032201fa079c495091e366c04186e9057e03e205ac48109060294369802102fa015c3b7811f08c2130c23880b50942031402083ff01e604f419e814b06220cbc13940f3818a183c0d981a909da05bc07b85c5091e015451540b58902120c05286d302fa047c02b846308c2130c23880b5027a0cf42da85b10296031c1ff80f3018e1834204842b8e6a18844308d0108562b02204c6791086344c1f643ff8d061aac399849f0cde14746c08e3087db210c1f688ea81e7031c19784c309da175424a848f092e00640148d1507fe21f433c82750e5603cc37643ff90be218421c88eb11de210c15982b9057e127c7218a5a816b120424180a50da605f402b811f08c6130c307820f09da175424a848f016a0ffc2048daa816b06a40a785b50b62006401480b510fa19e439580f30f5a1bb4183827c81e7210c420879b0c42220c1738c10816b217c43080b507f223bc47582b30ec2210a05ac215062d0296369802101fe015c3b781ff023e1a0c261847110ce0c5443e80f30abe029400b81d9059e24fc4a189f5138e27044b7845b08ae193c25086230e19029605286d302fa047c02b846308c211c401e80b4814b1b4c079855f0986015c08f886710fa0c5401080ff0ede07fc2308471014a148400b81d9059e24fc4a189f5138e27044b78d9908b502962af88670c1e029427684a10baa123c4468cc88a4304f401e8520814b157c261886710fa0c54307820f09da175424a888d186a02942de40f38986015c08f886710fa0c5436980ff02fa1dbc0ff868308c61184238848301e6138c27480b5002e04240ec82cf127e250c4fa89c7138227844b787bf0b5a1f943b98d11111a213c20082a90c9e1c0c39787350c5e239a200cd5d080121f634186ab0cde39047188875938614de4f289aa816b03fc26180b5067a0cd411182110a6e21c601685568a6f010c43840b590ce03fc261813d041e02d400c8871005a14dc102866504a921c618a876f03fe1f8443e89c313ca2504167834d069e09b412840f3862a219c3b7868301e6052a10ccdef12b5029610880a5054903ce14284c3043203cc0508911122e27944b18941139634c46ae886c8da705f423084c308e2051409f861d0da613a401e848904721a9c71f84a1003e032407d851b130227944b6845710e2161c55b821d153921c62508aa3157a21be2f28e648da7118409f861d023e015c063803d091208e435386a501f21b4c300860d156e2af43da8ac08da7031c30e84ed0b8a1254247864315761ccc39a85a190860692216c0f7153d086630784ed0bae063a0cfc76f0d06219c18a87bf1bd224920bec4c308e205f418883dd033e21ac2508d4712d627d409f897f0c3a36120cfc471085a05f20c5c26f04a905f602b876f08e208643f4858108e2130c230811f0432040409f813d0826083c00c411f823e16840c584630ebe00f424486a10f15047e2d0817d0316047c23084630f5e015c238876f033e0c4407f81ff0986157c24f866f0042116c4b4896b12da27cc4fa89e5127a25fc48282cf05961b4c6e8834d05c60b9c423843f076a05b40c080c50d87010403145f192fe178e4fa8902833f05f40c5811f09c2118423187af00ae130c238855f093e19bc010845b12d225ac4f989f5127a25fc3698dd1033e0c542f180c50be212ec01d8a74833f06a414d819e8bc71dbc18a85e28b4311c42308057031605f408f87e90ed6118c2d0852d0ac21384261849f0d86377c1ed896b198a0bb44fa84b70bca25fc2f58dd1087e386447845a188e2015c0c5817d023e19b42d0810b0fd21dac23883db05c60bb432ac35b1afd16862b087e90ed607fc07f82eb019a274c4ea89f313ea24f44c782cd124a0d3418883151b7a06a432a85a10c3610ea32ac4110e4210520bec17d0316047c23084630f5e11c443580c50082128c2618d4f003e25ac4b689f513ca25fc4828dd10da601946e6825b04ba0c0c42386548da71874369486b804e1e1a0bec18b023e) (ReplayFast.packedGroup 6 0x262e348898988da00dc237411f8eda047a434c04f10d10ffe07f83fe8117022c3464941928223c23e2c6830f89261633c8d8c930707fc6dc4979893e34aa4a4c6791291077e34181de8efb0bac3be4617898a185a30cc66d0c3109e6063827885b3042c16c497790be3432100c2851b6507f60fe8200859b07fc166497588e6351a163c1ff058d0b2e0ff82ca859307fc16442cf83fe0b3a195c689065525c60138de2825f04bc5bf47af8d1a1eba4b7c35b0ffb011c3fe496d85be0b741a6831107c525964138886852f0a5c1458240900f201c0dd4957893e19bc01084588b431d0c2d0494990820cda2d0c6ad0b41205e07f82e70ede07fc40b82ca873b09b40238257010a0e8c1ce87a68e57061c39549419926323c4578c96927f10841f1417b8bb601140bd493d82da0212493c6a50ecd248e3b8866690731ab441c491b8d4e204a40bc2cd062a205a48bc0c300c124360238256920f208442d49038ee235ea47cc5eb10b51cf6345873c8f330bdc3af879891e7218c3df48e3907e213c2ed45ab8b561432465c6b91195238613786ec91b73504083818a91b309bc3734869809621a246ac9c7120d232e083825891931ae4083883691431a3c10a489d8c3a166244ac1b7054602da43fc427029521f62ba874883bf1aac39881de8f8b1fac43087c490ef211c3d246d390ee1b4a43ac6f9027d1b5607f86d48fe31cc438147b59aba366c37447b185ba0b84171834d07211bc644686f08c4b1ec43da86250cb11eee3af879b8cf21fc23ccc10b02d11d763ae85210ec91e1e4fa89b48ee70c94170473f938614de29b86588e57009c094470b8cde353c253825d12e2395c36845e18086009c2f046ff8cde353c25389711cae1b2a37bc0271b811b666cd832e82f7009c0bd80808dab05c46ab46d386621d22343c8610d5619bc3988e310c4b21d4381427581fe09d22fcc1cb136516be35086870ccd14be3dd8e408a5b0b9c0ba811c8a4b0b9c0ba801d0229118e421880111cd0296310814a80af210c473403788e2015c01b85250a5e135c23d8683014a1dac3f484630b5e1aac085852d008e399c1ed82e305da1776136835b04ae199416f452d8ce215743f4876b08e2129c6a7896912de27cc4e389a713b219643c9878d142e0b8c41a852d0ca916be338847b0aba1fa43b5847d08fe042c2d789d9138e25bc69b801b003e36fa2d7c10b1aba1e4c3c682e3105a1b94375865f0cf60994298c7dd05b9118e338847b0aba1fa4341847108c21aac69e89af134e266c4f9897113a634dc6a780cd00361e1a230c67108f615743f4876b023e27644e3896f1a6e006c00f80210f0d047e3c982e90dfd029601b805709ae1a0c23d84d509b214bc298852508c6130c23880a50ebe10ac355866f023e157c010845b12d227cc4df8d970437042c192836505c1047e355875f0d06236c1928867050a1c344e189e512da353c37a40a58d060294355866f1c6226bc4cd89711a9e358c6ad8786814b02942af8d5d0b5a06943b9884310821e6c430888305ce303a052c13f10d6030c6ae85ad034a1dcc42187990fd621844418aca806f086c08f80370e661aac05280570d06130c238849f0cde156437a802108b225a44b689f313ca26fc4db8d310e0e1b3c433804708c1156624f86251a9d086e274811f006e1ccc35580a500ae1a0c2618471093e19bc10d896912da27cc4f289bf136e34c438386cf1a82219c230c28104b60d94128421b8cde127c6a784590042177201bc0a500ae118c2618471006e042c10d84610855120615880f488c31fa43b586f71b7e366c02380271aba095c1ed82ed06b5086e0528037023e118c23084c308e210ac338821b050a0514010856308b625a414ec9f3121a0a7210dc6710216130c1928d4b028a1df40cc860f041e086c276800b092a0d942ef8d9b04ad10e64b9890b00c90b564f289e30f7d00de02b811f08c202942868867021613a4271868308c6130c23884390ed617e44b4896b13e627d44df89df131e00dc3f4855d0f7e0c4409e8dbd034d00de28686830216155c01b8d4110ce05142b18481111a0b542ac870b0e5e1cd431788490b6a239a2accd5d0c463514135802c890335743bf836d0cce095c16f82e10cf6044c13742d58216155c29084811a821434433888d05aa0c4409e81b1072e176a16ac0371aba0b5433d87dd18690b563338c350fba0b5410282568a4335046ae828904ca0952286c1b71a9512d64f989de88730294231842b8ebe16b2214c84f0f5510366f689c482231d7c08885ae881709b403f440984de094a1ffc1ff0a1a0b2a1f6c76f03fe35ec3d587e505c61f0c6f482ca867b20046bd432f853235746a1428f92020f94146c9f312ad09ee0d686ee84eb07fc17381710596391408a41eb8d061cd40efc8610e0505f6413888c81e701840ba826e816b34a46c986e8814b05f402b811f08c6118426184710da6008405280b509c613a413980f3051e07ac72e855f004211c4250845712d627d44bf8679023e015c26186a70d4a077c30a85190e6a210c31b8e651b1907ae261846108c6015c0be86d3014a02d427184e908e2047c010827301e60a3c0db804301a602dc01e855f023e015c231846109121a9c35281df03ee07ac13a813d0816394c39a886119e909d633c80150852020425a86d90e7d))) (q (q (ReplayFast.packedGroup 6 0x1a4c34686890afa15e4180866f094e097435589c511ee196460a84731212279c4d9891700ca2bc45fa86ce86031bf40808301060a0504093824100320994028805311c61e8c61ac7550dcd30ce25781a4985b048c37e846b0d261a24616810106020c142ab8521004a0902091c9fd0ede308c37e81ff08d6196c33186810d1a1a243d581bb105a30cc33784a704ba1aac0914917808205cc48b4c3390860d2e1a5881295e31fac57849b59a820d5c4da4c2398460512618c04102da05fc061806298331cc4382459f9832167a617c82d1c72211a611ca0f10d627f43b78c230cde07fc617846b0d0227143464c2f98461bf400f84a71aea27f43b7866f060607fc235865b0cc61a0434686ab182a19644b489e708ba164c3d587bd10c2211a616c01f094e35d44fe876f0cde07fc6a88d530d56271460a865912d2279c22e88d70b260c5443387c098571a443c04c238dfa11ac3318c22984b126c4704c23908219e418187aa983720241204c198c3e04fa04dc0410186026a4f2c6b904c2279237ec6fd0a25305e1408d6e8dfb21ac37e86ab0cda27f43b684a7003e30544b4845d0aba27e260ac1ff0542280e3408683140530461a0844696db1a2c100442586ae109237ec5130dfa21aa49fc865127d235e6a08299036e02fa37ec9fd16da357460889f90ce20104174876d03fe157423584690cb61a0434885650fd22e9459d8793093612844e98d6b096a0a842a586e51bba1bcc46b86fd19cd3046290846b0d261a240808557004a00ac0a1824096db283c1378d5d13fa1db43418b6d0ce2007c4fc846b1aea1fa42ae865b170621846ee89e713c20e044a6845d0f1a126c41686ec96db2db44fc855d14013036140828518130d5c1294b6d84de35744fe876d1a820cbc235846903b2351432d86810d22159418a88670f8e279c4f089eb0702369c4b082cf07d603f40cc801913f202e44ba80df16da2e0a40cc2cf05960d3440c4bff8fda26aa5fec0c9027d004600f801097f71cbc2a94bf9869a0b3237dc66d105e1bea2f0c7830bc12fde30a85988137066c04d4b6d80261f9c431842316da1f0c0cc89eb017e258414083e291e71f9c4794b6d8fce218c2118b6d0f7d2e1e0cd813e93fb2e1c4fe4bf581821cbc5c4c63f0aa52e1e5c386f50a261aac4fc8b8917e7097441a866d003e129c2ae86d1176328f422e49a39bf2268a5c3cdf9170e0b5c17e875f0cf20b7c5d88be5020a16b41b6868913f22fcc2398bf5067e204c5f84bf590ce19e456e88430fd6221465d4bf3970e0bf43af84291bf20b7c1b6836b16fe11a42bc857d0bb510a633c842897e3210c3d54be58cf21a343568de497632e1c3af8baf8d2216b25c3cb890dea283c3b589f90aba35d43f48b87094225d459d8969008212d46a98d511a9a219c6ee4b87941e27e46ba855d1aba19c437a801f171237e4289868317520d945c38bad8fd21dac16f82e105c60c443c98b251b1d2ea634187e91aea15743b5867110ce37744f389e10702253422e878d093620b44188d6b0dca196c2354ba58d061dac3f3883110c21e3c59287bc971b1f943e04b899bf237141ad82df170f198c2354b859be21efa5c1cd6b1095203e192880e9703210c56e4b7f9aba014c5bec4a909312dee2ec885296f3126c0344ad183262b42496c5e3125a0732193c32706ca36825bbc10f03252dd66a080be96db27ac4b083e496d32c943c64b638cca35c259ec90b12e52cee338801f08ba25cc1c0890b13b21e4c3c68383070a01a259cc7c30f7a0c4442f886110ce10ec0d4836508292c964a689e095f319c422e8dfb0f292bc643087bc95df25544ee4ad992162772551c25b00c12a761c7890912a52a166b585529507351412b834d07c529ee43c8d830e5129e633e8677052d29ce3af8285020928f668d89ba944b20d43c64a0b9322282a369c5750da5177602385dc943f1ae43fe4a1792aa26f2508c9b70d9d283e3488a038afe119a500c4c508e632924ffc6910aea119a4fec2d7026a11a24f9c9f3117527ee1b2825693f315dc23449f7893e38224fac043017127ce4b38a0890bb1ae4486485790ba171c42b49f1820e1c9a4f7c8791af927b615882a493cb0a2c12a49e3820e1cb24efc2710599132e06484ca93ab35044e8c35b04de357412b49a39b8a05a218cc0410186268a178cd5d06ca0c6412986e9050e19ec178431984ca09ac178cdf906ca0c646bf82e105e2198c12082930429273e0b98150939b030c0c7819b148126ae3b682e91355271e6ae8d41136927166a786ab137f346c47b49b5853209624d8c8350f2926be4e9899f0dd526b6355870c935720c43c749a786da0b824d2c66505c1268e0cd809c93430a042de499f905a1e524cdcda713330c5438447b190661ec24b1c06112c6018a3d8c7b113320e3c1c9834d05c60b7a4ccc4210649258e12d849b0dd125864b1896092ab258c4aa493592c624d2499c99b126519664e3865889fb271c27e4991938e2712008c9e5002125ae4f28990923f279448f496793ca278a4a6c9f513a924ee4fa896a927327d44a6492992ce24a2110c9d1044124de4fc893a8cb326b432c48f7935e19622dfc9990b7d088649c822083fb24dc0fe401191ee00422dec0471aba16f24cec8330e661d8c42d8ce88acf159c34889958aca26222b4c5650ad2) (ReplayFast.packedGroup 6 0x1f5408585568fab03fc1a78d96860f0cdc09180711a8234b40c688d7083e14846ae834310ca112c1838afd15fe2c2c3c08d770faa2c0a183c867083e112c19f8b0a80e30cdc0918071026f05d40b88c4480e3235c03886ad06860cdc0918d410a42041c6d2825501b2363405d826b1bda063407d873d021604dc11d82e7062a0c1c57540d9820e16f2038c3430cf20cdc09188d701b2010c6228071017206c456e875f02161f8401480230a4210046cd85ad03222c1c4218de305e637aa039c13308d101c606c8c4511ae0d0c33c80d515ba042c3f0807500e601c458388430dda19842354b07866e107c0918171160d2b7646b833701b2311420f8123008603fc6ae8d9b1bae283a19ec55f067921c6340846a81b3235c09183430cf20cdc6e98d410a42042c6fb8df3083e10840d380d9108602fc14a8dd517222b7417d887095bb1d7c16f8add048620042398b6497231d7c171837b05be2b74121880108e62e426eac8431aba1d7c33c825b0dce1d3c6ea4df7866e048c0ba80b9034e06340648a2908e627e26f9cdd30216048c01088d7094214846a083430ebe37b40d380d9017e283c23589f90d260a04433868908e6157c6bc845712da25844b94ded81f600d42ab4b0788922c1a6e9c337024605d446b802101fe0b9c6e9891d0229374e19b834f024603fc3f18d97141d2fc633c8bf0960f1cd46e98b069bd7042c3af8add05ba1a6c3ee40a58c3602926f1c5211aba350412a86e7052a1d3c1204ddb82160b726ecc0ff1baf095c1a688671b2e0c546d38959150537566bc87aa9ba71d9434c846a9a3b23fc4ee4343868604846a988d70686311409185630ce20084250845d12d212d468e4dd182ea04626e6c00d00c136b60cb81949a8f0d041874d1d941e11a44fc8d5110ce15946ee4c5790ce2a0a61bc25b065d30662f481908d9b25cc47f81188a971aac0918171072625444a989b912661b44366849b0e5e153c2a580c10c2a075a5bec8270b510d0e19b812302e20bb450789f90ed615843f481190992276c184430b86860c2a59ec6ab10ca3062542c0db01c21f724f4cb3d08b9222e25a87c08f8b1ac40278b7c867f222c2e68884866f30dc46b8d53141e11ac2348d510cb6159419f83370f8a375c31f80df0a9a126c6ea47c5866e0cfc2358661141e354446b8d53186e37446224337867e11a42b2846b0cb6283c6a888d71aa630dc3e28d55150a0cdc6e68c56866f198432d849b09420cda3e2c46b0cb630dc6d6812311ae354c507846b0cc2351a19fc4690aca11ac32d8a0f1aa2354c61b88d7067e1f1468e8dd70f06374c43381231b9a126c2a6861513d218e26ebc565093e37566e68dd3908e315a6e6c1230ac6373268ec7c51aa60cfc35584690aca11ac3308a0f1aa230dc091802111ae129c6a0835b04ae096c68e8d0d0216373469e47c591ae354c5078d5108d60cfc23485650d12198c32d812313f2219c3e24dd18cde129c6a0835b04ae096412d82810bf10cfe234856508d6198432d8a0f1aa2354c61b88d702460cfc6aa8d0d1ba609f4376849b1ba1374e0918d551a1a196c5c185650942374662b8dcd90ce048c010867108ba25a425a8ddd13f10cfe234846b0d12198c32d8a0f067e354a13bc2770481232602188c8881b10341f34dc1833202e2206c40d0e0936f60da81168bf31aac39888650d9e17e43824c37986e283a6dcc603111136ce3b8816f0ef5345e0108d16986f235c18a876f1aa2048c07f81ff1aa611a443385650f8e279c4f08da71b2e350461b81d89b5b210462b4c45834e31126d2c1a71b1936861ad88ca9b330d1c2264d978ede0c541674d95820e02ea6c8c34d119735044654d8d9a82041c05f4d85865a370c6abc10b1aad360608e8e45059935f63978731171135b63b5831517ea249269ec75f1a7934e607f81170ede0c5469c4d67900216da6afc26f1aba1bb26adc5e90c85355e1ad82e09a970c4418a8d2a9a8f1f9c0cf8d4104de0b4a6a1cd41017134f617b81689a731f1c628c4b5123927a63f489e88f8b187c3f5873113d2314457887c50ede0c44695c10b05ee0b7219fc9f90aca048c61f8c3d02161dac42082f715ba0b7419f88129a5312cc6b586ea9a4311cc64e4d1d8cde20b442386d10ac62ec268cc76f0541345e25084ca9a27096c0344d0d8cc6196c2af85630679342e0a482408ee70d543b94a858c7e037c5424cfb853235ba678c35519df0bdc665c75f05bd332633784a71bb61b3a662c91f12093216137832e98c31f9c3b587bc98bb0c4417182ca98af0bdc3af87aa98ab19e46bd477b8ef604524f4cddd0ac227a447e859a98a31fac4f484b511fa28142cd88b70ac220b43d1477382161dca622c04301a602e2621c72f0dcd30fe2b281230ede30f44fc43ed90820fb261ec6830c3e1fac57889e911fa166c2b088410f4530ee2f3885a8893112411a844a98731aac337849f0e66349c1c386ce986f19bc355865893c71ae44f14c338d5a1d0c7054c2d9ad61ed2091c12310d5308e4718c330bb52fee355825d120226cc0338e370d9e030431c8bfa8247048c0a24c15883e05cc433834f1116112c5858c5102c21f442e3819297eb37a43e349fd82e604fa322c6030c890c0648b813e8247283c00f8c2313fa07fc3b78d75024630b4020846b08d2196c33086630d02)) (q (ReplayFast.packedGroup 6 0xb8c43b496b8d1a2622497c34d1b011dee3bd860a8fe31aac3f848e5999e31c2328c6830ede2bc22a7c771175d11a63568e0a821f1a442bf846e81d701c404682850246024450789f908d6196c349810f0ca211a425980eb0abe153c5e98757054911a6328810f08d61a4c33084690afa283c4fc809100e20234142812302ea2394152871d13da1d5c2a9854f0bca36b42af8b128ca327e40488650921b17bc6d648e582ea219c5ec8ae1111a38942e3819490e31f5418a876f17e9043e0918071011a024450789f91aea11ac32d8661021e042c33186830abe15321f6c35b0811043e4338683050a0c543b78d6d04de1f1c42089e70dce2644076c72f0c15024650183ed0246008403884c5011a0a144728a0f13f2219c234846b0abe15e42be865b0cc2198c3498689175203b404884b30a9e35ac3ab833f054a2f7a048c08d10ce01c4091817516fe0734048833f0fd61e8c58d8cf711c61e7c08741cd82ea030c0c68a2e81db0234433810b024601c414280c101d605d4076819b083e07342a5828d125503b607680ef10e20a946bc826b041a004c12a48e587da048c50789f9021611ac6ba855f0cc6153669e835b0ce22eb21f6c08d0246280c1f68a0f10ce0c543b787d51aea2fd21f6c12301fe02345078867062a11ac6ba8d6d0cb6198c1f6423181fe076418a876f17ea365a0ebcd9b0461045e3af821a81cb35741378c0c811b048c50789f908d6198c04680e50042157c0eb866f0f2e24744b48a0508ba126c253811701d235f42a686150c7e20cc43087eb116d1e5e3558683043614560ff8d18822f05c408b81190daa03f4171832505b90ec63378021094e27a403541d7824627e4072808d08d6198c32d8a0f1aea1a0c0eb84b301d6153c6b5821b01fe0b9c3b7827115e237a416642779b362432075c4b30246157c6ba80c101d205c40758c2c83af048c4fc855f00420394046846b0cc6198432d8a0f1aea1a0c038817503ae03040618091043603fc173876f023a314457841d782ea0104341821b01fe0b9c3b7811d123a248425a88d515e235ac4b140eb8fd6187c213859b03ae24d44cb40e591ca27e2046c46b0d121a4c331865b13f2283c6ba868302461dcc0ff80ff0ede00842af88e5011a1aac337851511ee196447f8d1b13ce1174578849b094e10cc072854f0a9a230c46f8d871af5039607f80e501d6045c08d816d05c60bac42387a50776200c13b408d941e27e423586630ee623943b7868907621e5c048808d096624b613e8358812335ac5c4408d925a01c40208a0f13f211ac34486630ee61dbc091802111ca1e5c0d480ff03fe35d43418af10fd6279c27e8091011a0d2c5a7492d941e27e42358689024623941d8855f125a1fac1a58ab48f2f198c32d8d75024630f449643b1941e27e423584690cc61dcc47281230abe1dbc34486930cc2196c6ba868300e203044968c3f15e21fac21880e901da279c4f0804111aa25341ab826f04ae0ec4009849b10e21bb4106882d10820b8c3388796925b196c5c148e58246157c500807090e303bc685477b8e5e1ed21d8c02100c605b41db83b1105a210417185630ed62be208ac2ed02291a3e3fc85b68a0735741ab85028ca3048c239855f194917e617182ed1995102e2b785da866f0c4417042c78302011c2054231808e35744fd41379aba3032039c2e305d60d541d8407182460cdc09b8d530462010c038878301760a5414481230686008405c88d710e2283c235846913f21a244338d750cc604ec09c855f1a720b743f080231af101c61188c4511ae010c038828100e602fa038c0710e661aac0918a0f13f235d419184730abe270c4b5889c846301c419b81230462235c2538d41020e36946c680bb083e0664060892d00d508c603884a711ae21c4118833700e2097409183431a8234b420f866f0ca202ec6e08281051217e4347828d058e1d7c085854b10ce0cb416e82e105e6090c22280328a970fa41f38311069a0b82163c68f051a1f8c038833704ba19bc46b8871024635041a182311a5a194405d82810bf2370420f80ff05ce0d3c3ea82c70a960f9c3b887f50622196c42f87da8d1f01c433782310246007419b896917f6157c22e46518cde1aac12e801d018203840358cc9120a24243978731058a26ec22e86d10abe20b431c880111e20d1c222454b91ae0cdc20f823100e20974091801d068603fc17387d5060e13e4328894f0a96247c4168db289f30b9c1a7838884630cdc03884f91a82041c35c8da50176095415b827f046203ea27cc8d700e2048c19b87331a821a3c05d80b90512069c20f818d01922c1c5148a33144e28b427c88e514611a3e19b80710e661aac12e80c119910c1e07f82e7069e0b3206dc5ed032901c603883070e8a1ab41a183371a82148408388cb0e520954393882704d6198c347868511ae363405d85a901b62a140858d7905b90c1e038833702460c1c0b681750f0612cc3bd430780e20cdc091830700861e0c2598c45017215340d88c190ef7366c042430780e21f141a18679066e048c00e8d4111ae3574696841f060e35ac4218753034a096c135849b095e2b742a980b91b82185431581b103a234444978931123e23546c4877a95bb350469688d7083e030406d802d00ce240446a87e312a22b743b887f501ae36bc3d24add91ae) (q (ReplayFast.packedGroup 6 0x20a3fdc76b11e517de01085f68dfb151c29a81228da705cc4188a3515922dec0c946c3803e11646a7867117c918f61a68d9706b518e650f83c48c5f0fa41f28281069a368a2fbc6710bed18a6157844c839f080436386a5039d168e14d85bc8ae3169c286441781fe0b2c16782e7069a10cc20b410d821a15c2022c045175d073601085630da505760b7801d0d8501160a285a3008a18e42b1802102ba1aac36989690ce22ea42bf86630d021dac10d81ff0541057601085a30ac619c402286290c7218f431786fd039a24744b4845b08ba11c4250808d09da12540248d9b03ae095c17580ff02ba0d5a0e6c1cd086635541ab826f1aba0edc3fe8d3b00a907363f186fd0ac61fec07b81cc8ff7075c3b687ad81fe265a37ec6fd123a1f8c6428d4d138e0bb43b680ff17f11bf62b18c8505da05c408c46d38cde127c22e462382e61e122d1c801008a18e45d486d30cc62fd441688431a4e19bc3cb89b2820b210c5fa409d8ebe0412022c045100218e431e809d09862ebc262807111be168c433898917ea211c4618843118a237420f8733192914be2d880708687211c5e9409d975e18e4297849f0cde0274238863d0c5e185439986ab11be219c1a18e41024627244e087a10f0e233c36780c10192031c12d80270086138c25b80828687127c3378021068611744338e4113821e1c693882d075f34345d4434392d2072c37e409d86860512001c49f0cde031c0cd851b12fa26046e482c508b20004001809c868718e431e86150686031c297849f075e255a297c04507432004421835f97ea2ea21a1c045100218e431e8615068619e44218b9106be35ec3d687690ebe0b8c07f83150596250c4c88dcb04320e5631188670c1635746cd8c4286bf01141a188430cf2200448143438c72185424f8957127625fc28c87331721086606484a10a35075635a8873107a1dfc1af882a808b16c40ea80451aa5040e1ca86e6808b16c40ea83430742011431c863d0c5e185410c852f020637e443e88d311be25c443380c91cca128429085570ff62a9243ecdf912e2032473284a10a42155c54487fb804a03ea081c52f0c2a18bc31e86390c5216c402283a103aa237c081886702e214842b187fb190e2c0444685d903211fee2b182ed11a611141a08c0e8fb31dac338856300421e5422e882d0936128423c452f8c2a18f431c85b1008a0e840ea862f0c52086446f8d5110ce34c44e087870aee11b43308d27105a20d4297896e820735542978102843308640a244c7804e19b436586cf106a096c0c3807e84330bac07f82190fb2251210cc0ff05d61db45018307124a0b341e884c7019208623ecc4c90ac6008408d46fd91be0f3e4338e40843303fc175876d04320d3c2638d4102de07640e984a30e6624c46e5851e84330f3c10c82cc898f27ec205c661175107561d080450c7218f430a80c703362ebc14281d501410f8611d80f883ab372449581d4879f0f841f38311062a217c3fd887c878b1ae44b743a18b620e8431c40458b6218e402283a1898601c4262868d0b4e119a022c63d083e16c431c840b105a355433687d9008a127c2b1802108ba25a41628dc9136e349c6a980c7033620dc00440458fb218f420f840b1aaa231441e85b10c5218e431786150dfa011424784b6808b107c0c38027105a127c1d081c50916011455a43a1883e2c441e783c515a62bdc26383a1010d1f6631e841f0816355441686390c7a032430a8baf0917349c24588ce8f131db4395c2eb01fe0b3236bc0ff0289102e36b8bae808b0124022840b12d51b5e31e841f0b6218a431c862f0c2a1f64612804311be1a0c3b58867020619b469889c313820b146f7896713ae1e1c2bb846d0cc61b5c693872b0f7e0c446a48e470ac61e4a395c66d0f12127c010845c8daf009c36b410391be1dac1a184e3008609f44e689c31bde27546ae825713f60c54164886d06c60b8c081872a984b107c297c0c90686138c46f88670a5e27344e487a10aee11b432d8661185a1cbc612851e985b196c42549cd91be219c6a08d5d04de351412b860b06c21cbc2b786e70cb611b2297c733094614bc28f48df8aea262a3ecc63d0c5218e430a80c7050a02846e4897d0fb2237c39984a30a3d237e07b80eb09da123c2eb84a113991f6631c863d050a02846e4897d018e185446786290c7203ac3ec848f09d9233e399849f0a3d1f6631c863d050a028470789cb083e18a4075827d09da1bac24a872f11be233c376860b0cb6197c43385750fb130666a08256906f0a0402386b9106d2fee33882a897eb196c7314bd385ee1d7c3d34baf8d1a2ea62bb89889723354c2d187ae91eb157c01088f508ad130600e8175018a018a25dc4c10b8a12ea434c04f009621a42ed84bd0d5d2e262e085cb096d2dfe2cb8e1308ad2ac62628867156128963368a2496cb157470a8dde969f157470a89749627356c0ed45b5840609fa10bc2170b692c1e3b588670f792c0e6df801915fb124c25e4aeb8aca25aa2bfc57f13152b76722811891fb23f44ed4ab584da021a542c7e313a61e4a50fc34d069e287a519c2031a8d043e01b810e945315f44b54a018ede0c541838a00940724943b682eb07a60b32500c2cf13f70d343fe4851883e21424efcd5508660eca21ac78301710c7e18f84350831265e17389de90ef) (ReplayFast.packedGroup 6 0x5ec09b8629081e2ed45db8451177106ee31d8045084e2ebc02a817b026e18a45448a8708a22a2a0bdc5470a6a023209bc41d175e01543148361009618ec30a817b03320fe40dd8137045e030c0b981bd03a61bac498825b11aa007c48b422f80aa05ec1fc81bb0b7906f602a817b07f206ec2de8045175e18ec025805506c218a40bd83f907fa06ec09b83f107ee18b46ae85d304a6092415a824a826f0aac1d583a9010a030c09b80851446292402f8a5a83772ebc02a862906c2012c31d80450e6206ec2a28baf00960114398805502f60fc41fb83fd07f20d8431d8833037a215c2e941bd9a0e2b1443080c3008e36ac12886610cca06f41a487da83772ebc022873100aa05ec1fb83fd07f20d845f588610d5d05ee31d804502f60abc4e6805502f60fd411785b303760fbc1fd8045105e18b45d782770ffa198433286bb0fb6215443087e71a1109de5d780450e6201543148361009614cc31d422f837605ec157805507de0fd41fd8baf0c520d84025862d0c7601146ae8249049e030c125842f04de1ba432d8675045e1f6c43087e71595092e227834106920b6c174824a849f357413b424b81861b4c537889914e1092632f86e50dd2207442983a8845f01142d2880d1b7506ee0bd805507ea04245d780550c5205ec1fd8361009618ec02287310a6606ec3418861158e2d5404a8687022d06ee157805507ea0fec5d786290c7601143b887f90fb6196c330839d03760d042274109975e015431483610c4e15dc23d89f9099e04220bdc17b175e0154314841d06c2012c316863b008a1d241a6835706ce08bc1248679034a16f4374882d003e05cc12d8a9d122d09263988833120e106c5f4422f849e3574124822f049602123a4c17b175e01543148361009618ec02285d30e921ee46ae87310a66305c419841a8f7336ac0d280c3094e1cc45504749975e01543148361009618ec022840b1b560694061873114c1174e5d780550c520d84025862d0c7601143a48d5d103e174c398885b179a129c6b74749975e015431483610c5a189c31d80451b56174412c825300a60ea4688822f037a19e41a088068ba7357440f873110b6151660b8533894e030c550417b975e01543148361009618b431d804502f615142e985331aba207c42a45d386ae0da4429453384a60ea442981bd103614ca2e8c3671c4115162a286eb0b7a06c46ae826f018605cc51b8e2503251516417873108372b140498b5282f72ebc02a862906c2012c31686270c76011420d85d90ba6175c2e88545018605ec3a486eb04fa158c4188bdc8e9320bc3988be88ba3176442983ab07520214061814502de288a20dc045175e01541b08629083620bc3988a6117d2174442b83a88837012c31d8045175e01541b0862908361bac2a280c304fa0d1c0de4545975e01541b0804514c2299445185b314c5106e5d780550c52012c316863b008a106c1d485450326030c0b98a228c5314e4293808c883701145d7862d00aa17445248a5b0836214c1d58a2300be021220dc81b1042299c20d886106611746025863b0c5a030c04283ab032205122a2c27d10a606f440d88210a670cec20d43618a8a14cc0464055809618b4313863b175e0114142819b0f721d2444488270ba217542ec88251036063c02a84490c522cac59a882f06c228ec06189fa86c3151c29a80ea80ab063c0cd8423168620c4417826f06c20edc06180550dfa28fa3dcc045175e189c2d987491112206c1af47498b6601145d7863b0096280c3dc857502621d223dcc04b0c7601145d78a030b6621942118ab51932169c0988c890f72308255ac04b0c7601145d78a030b662194142862917da169c0988be10f722eaa501c19b10ca108c1428b45166e18a631482af044e0a921b0c3610ff927361a3844e932f31c42d88c8308a231a2117c73104ba129c4cb8b95046a08bc13f4997884e1cc412e84a718e206f45ca496d8cde24ae12e8e3691bb14e429380708ddf151429980708d5f169c2d987488ae3158c6434275924a0512025c04b11bd06c641688310555012e5d7804510c216c4038852704ea012c3f38571067e16cc67b8cbb08a23362025c04b12ba24842d880710a4e09d429a84d3175e0114430862d0c4e18ec085810d0ae20cfc3578d41016e06c42ed86bb06da0962357c4230ebe0a044b682e305e60bf417b862902e231dc63584510231012e13a875f0b6201c4293853309a6130c5d7804510c21a0c31686270c7626443f8810b021a19e4357804b03620dac69e87b505be05ac0c682fc84eb16c403885350a4e14cc26984c3175e011443086830c5a189c31d86ef021a1a1c13a86790d5e279c02581b1132202dc140870d0d52069429087b5053230544204275975e011443085b100e21bbc3b785270a66134c26186830c4e18ec34388dd0f7e1f940a28021130a09d442046af8cf2176c47186af0dc923761888315036e169c084c10d027a16cc08488dc8ddf2ebc02288610b6201c43b785350d061f9c4958c610f7e15941888315036e04f400b86ee925719c45d78683008a21842d880710986279c4c887f113c225343f389ab190a067c0a24903820e23ce6a080ba91bb238c4c248db88e201c2462c5e50979230e35688da90fb130c038483d8ac6260a212c6b9084920ae2b18983069a21720f7c08703de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0a0848880df15fc03681230c3a08e411f86a10d4a1a7435389890afa15e403780c901f6128455e8aab153e1fac3f483f10976015c42188f107c221a425c80bb017217541fd813b111a0ea21f0c5ed0c4628c2037c23f0472040401383e100de03e43f043e1818e1f82037c02700da040430e8aab07e21f82036c1010c3a00dc0368239047e11cc03780270fc2031c07c8a9680df032407d8a9680db00dc30e806d019201bc00983f508e62a5a037c1010c3a11cc0648a9701ee348a036c06f006e04042bf861d004e11cc00c87e1018e2a5c1f0806d0286204a1f0c3f707c220421fac1010a2e00dc08080f7015a02ac1fa801887ef08d411c881087eb03dc30e802501f611cc25082b705762f1c5a48c9f171e319c1e584bb186d0eee18183ba80df00dc26181010afe18740378019004e009406484a108e62a5c64f8cb1082603ec24784b90fd60afc15d884511e101be30e803700de11cc658406f802600dc080857f0c3a1fac3f4847300da1f8469180c9152d01b624b8037018e2a5c07b806d00de327c24f85a1108619e427686ed0c0e19844c443f18afe187406384c3098a144c4b5821707e200ec07c823909110fc655e87eb026a29f43db8ac110f204cc0cd8a42875329f416b83150f6e21e4560427b803e19c422d838113b224ec4c7897312161dac57587e904f50e163bf82de86fb09ac3ee435981be240a153c4df120509ee13d878d0f2603041c1838500c109ee3f4876b0aba165c59d8a250c2a126c3a2855084bf11c400f8d4f17ca19c469b424b8d72094c13f8da283f30e7c09441ef84ba1b1a0f5cdf90ebe0bf416f417793b20e044fb416782fe10fc42383b4826311c4091847309ad044632789aa8197008427e409189860242025c68310ce0a144d6404584960d646cd81ef0752059c025827b0c022ebc1ac824b095a011446f84c305ca072c50289c1026207e4069863103d600dc43087350c2a0fc44168841107e220c65c8ac7173e11d415380cb123224dc5d4846504be044445e817706fa2c82172c8610e6a2684305425f84e21dbc6d386d904be0c5417282c887e307ac1ac867904f600dc37386610cca11b42d28c5487530d641258d9a82cf04c40258baf049607e402280430752069c0b343a98d122ea20f7c1eb049607e409880d3010a05dc13d86010c62138c688804303de00541ac83a911c615bc2ad43a983f2092c09880d3010a076c021835903d6012c5d780450dd63154402816686b3092c09881f901a618c40228baf04f6130c46f804b0e6a1aac24f866f03be27042718787096e349c367883304b60d620fcc045175e09ec30088df10c2012c39a81f90c8e17941d4876307df127c66b43a9808a09ec300804b0c8e07ac1258400873b32e467a845119ad0cc6411883f18a907e630188830b8e191a0f5c24b0c2a01145d7804b0e6a04c446f814b1c9e19c43f38861008607ac418882f04fa07e450288bf084633ea0fcc76b0d0612d43df81f9065d07ae3b587e703d616e43c6427b826214ba13bc6a50ec9092e2bb81310b6201c446f804b10de128430084c304960a045d780450e6a1854236865b0cc21a2413b89c90f42147c06080c90eba2184250873519ae0cfc124427790c21cd40ef8d4104b21d743728cd71042220a125c5b102622ebc022804b0e6a185403884c311be218430589c90f42128428f80c101920924318833f1cca2f4466b82890eca1a6409b422f81fe08ba124cd4104f508be0ec8d9683f30c544e841eb90c21f9c45b41bd8c0213b2098c5b100962ebc2628045026206f42f284bb096e17542478491133a27fc4b786830d0d06f60258131093e2ebc02287630d56131439a8615197e180427685d50b8a191c0de81c1119e122c550897d105e07e40e58c7103d6229c3fc8cd283830304062826d06b106f6419885b19a904c60258baf098a011439a86150262096c6ce8d9b003e0314250851f0be20192098c0450b62012c5d780eb0c0213b42e2864702a216c40258baf01d618042768495092e095c1a68045026227441ab80ff0c2e270c6f78d970d2204da098c5b100962ebc075860109da125424785c50baa011409881bb8dd21bac4298678826316c45d780eb009618042768497008a125412a82b30eca1a645d441098e6a33ac3a08bd8809716c4025405586ae1ff2025cbaf00aa18a41b08109009604c40bdc65b175104de2bb846c8263357413786e880972ebc02a817b026e18a41b080450e62012c6348c7108a2320a025cbaf00aa042402287310c76012c0dd80c30cde305c355808d09860d840e081bd045e11445a8813117b508be5d780550c520d845a68131179906f65d7805506c2042402287310c76012c0dd80c3038219bc60b86ab011a130c5a58bc90263103c5d780450b4e16cc09886af0d06218450e8d050c4a33f20ddcbaf008a1cc402a817b0c520d8454c8aa108a22aca084cbaf00aa05ec09b862906c218ec022842702121cc44cb410980aa04240dd83310d5d06ee0848baf0c760114213805502f604dc314886118ee31ac2288c86821318ec02581bb01862ebc02a862906c2189c02281091106206c6cd86ea821306f431d804b0376030c5d789a1008a109c02a817b026e0cc40a2822f0ac60422117cbb9080a09c462541bd975e012c31d81bb01862684022842700aa) (ReplayFast.packedGroup 6 0x349c367882d10660e0c1b98801027206b465f812b180a316c4738b8902c2209c1b7888d05a21a442ba850e835b04e40408d270d5619bc24f87330d9e0dfc01b8451057a06b42f68c6c835b020421786ab0cde127c39986cf008e349c1bf825b006e114415e81ad18da095435e84b68273020469386ab0cde127c39986cf06fe30e401b8b1515fe0af42284081827202046934139809e127c2388733016326dc4dd82c50f42353c4ab851d0b9238fa040c49f0cde00dc03a87330d561b3c04081ad11e6013c01b807508e21ccc2ac814b018e29741428c16810320b40278045021e00dc03a8733155a3384095813910ca22946758ce7067e1fe2027c66f093e1ccc01b8081098a070c0d78d27009e031c062807501620b1c013855f19b906be23889b713760b143d0828908a902c624f866f0386013c04080c7098a00dc39986ab0d9e30e41bf8b1503d231ea040c03700ea07b402780370e660204280827919b9020601b80750e6602c467081af094632fc04088c5092602e20d7c03700ea27d424f80808163013c0878733035e071c13983a5038a0d1c0db8c8b083e02c20e2c03d02aa01ba058cc8b084607144238b1f11e2061c01e80b0874b069c0e34273809e06bc27b8733097633320e3c03700ea350a0d7c04f09ee00dc03a8d430103013c03a84710e661aac3028b130cde06bc0218081043a069a040c0850102096c6b18a3d0d9d06be33787330d5612ec6a78b0f058a0164508404f80ea1ccc0d783a5098a09cc24f8abb006e013c05c8605038e2a82027c043009e128c4628aa0874b00dc03a8733074906be01b80750e6606bc26283a583862ab21bac5ed160506be01b80750e6609cc55681af15650a2628c82798b22085c6734273806e01d40f6c1ad11e5071e10e81e0835f14042c88217158506b61598450821f11c4399849f021e26dc4dd82c50f42353c4ab89f71c7e13142fa410f893e00dc03a84710e661aac6938835035a13140d78043098e02ec4ab828112d2072c087832319f506be0d684c5093e00dc03a84710e661aac25d8d4f12d235040e580bb05020a64144832308a2237c2ae8cc2835b00dc03a84710e6606b422882b3035e156447941af835a11441598235045a0af46938835105a127c01b807508e21ccc3558047098e255c49d897f0a3a02ec355866d0e661b3c12d80c7030235941db830d06b506b6355866d093e1ccc367825b1a4e20d401b8075155a32fc25d81af04f206b473341af806e1ccc24f8cbf097601d43558043098e06b62b18cdc8273011440088f119c20ccc0e38b15074a0fe2095c82d008a338409581390c4222b42188c7a8273011440081ae825720b4022837f06e620cc63d8c5b10020fcc4734079887e23aa03ac07508e21ccc26280c1093e156428e8077835a260203ac1ed00ee1ccc3558037025601d403c8dbf11ae04e41408323021d04e66a080bf04aa198409c898883db01dc4e182c508e212ec0dfc9571c7d06be21988f081ab096c06a412b897601da06ac25d06ae02a66a0825080ef1ccc06a84a301520adc15f82b105762e540958bcd18e2097403b8d4104a20f1c1ab40d588e203540698451035e06fc30e88df1c7e008413985aa837f1ccc24f80c108e2148c6668981008a0b144ab806e835f127c2bf80370e660354228804308e206bc4338cd7017e18446e7888c835f1ccc35582810646270c0d6c2c512ae21aa054c45100761ccc25180fb037e2e540d680a9169a090c14c8c5907ae0f0c1e98cd718e201dc0f68b0f08be0cfc21f88c706ea33520d6c4a308a200ec07d8037035e06b45ba41af8e6600dc65f8bcd0e02335c6a080bf035e078c63883c7078201dc62c8827111a117e3eb898a837f128c12e81be83930b146a741bf9a8200dc3998a15018211c435581a711ae043c05f8b4d0d06219c140829519ae0c8c19f89c9138210fc3d08da918e2148c42383c907861854478807718b2200c19a835a82571ccc1128235056e0ac406a84a302562e5412e8d4104a20d6c1ab83350afd04ae25d80d480ef1ccc03b82b7057e0ac415d8c1d0256037406a84a3184e350412a86bd097a17b42f28af303923102095c4c5006e30a203bc03b0e66114401b8c29098a117c07d80430a8601d403b8b8900322bcc10e8c41037e04ac59f421d843a011222fc73301ba034c22884a30976309a228c6a50ec1113e33c82f70ee910be250866f0e661aac12e86ce883736d42a48122880b130c2a480eb0e890ff629e812287f3117c3d343f782c61f2c41383f71311058e41383f7110e2214306861118fa2d0c0b18a91012a1eba0b1c82707ee221c30686110c06323c0b18b4318fa22141fc8c930e2e2f0404c87ae82c72d0c30f819b00e2058c0a243f9904e221c3068c7d0c06323c27f8611168622141fb80df01322f0438f898887ef182444387cc87eb0fd45468a8f11522a421fac3f5116a22b456243f5957622ac55f43f1958222d4563406f80de040401e848904721a7435389890bfe356c32486430bca0fc471e803d018e03e41f043f18192128407d8a2b153605cc2ae878487c3085c0378101007a00dc1f083f11ab6192432187850bca179c24486a5130a127c51581731ccd0fc62ff8a29098a2abc553858715510f862bf87e9155e13144b58133148e066c14d8bd6875301bc036812280df)) (q (ReplayFast.packedGroup 6 0x2dba06dc0a1009e1d2c0e782c1039a107c06d83cb078e098c25181ed14ea290409d896a83db013c3468201091e12f446285ed03f604cc4c440a78986029a06dc0a1009e1d2c0e781cd083e0b0413186b90946296c09f81751446389406d41cf814201fc22182b5047208dc11a804f0d720c5c1b88255094609740b98017149e0dd451041cd809e295c54782c104c6128c54480a7091e00dc4628a870a222a32053c68d0401028602784210142029c15f82b9057a1ae452581ef14ad029e39c84210142013c05386b9151e298415a81ef14a1029e11c8237046a01fc02782bb056e029c0bfc25d04d102864198739009e05fc05086b5039a073c3b3869f0d3208cc3338829049507360278821103607343b382330495073635a81af8d1a1c92050c4210e72073405081af10ae216c2f385eb03da1d9c1398279889607ca139c49f18e107b63b8804f0d161ce411e87f70cee111c24f873b11c906be050804f039a1a2c4198739039e1d9c38787150d3e06bc3e98666839f10845f48c93088e112c19d81e3188e0f645a940a1809e07343458739039e02840f687670db507b63458421106608cc11e844719262f0434f83df0d72092c5a185a91ad1073e0e6842110b6179c2f581ed0ece1a8c11e81cf093e111c637889b18e507b6027868b0db5073639c8863039a028442d85eb039e1d9c1f741cf814217ac210823d088e127c63b40a1884220cc39c8c9b0142341a0e6c8330e72013c44385c10c221834304885b039a1d9c38781ae839b2d4c674809917d106be2108833009e08fc11e868501ea111c23381cf178105fe0bf857f10c606bc0e3c81b10b607162e08886835f108439c8a9301422b1a0bfc42110661ce45628a9101431d9c11e844680ff013c450804f00ef04d44b54075814204fa035c25b04ba0d6c129404f80d611cc24f8077044a08ac3b0804f0e66328403a80770d262624303848f09da071403f416185c60fe203bc16100ee01fe027849f00ea130c03587330d5619bc23981af13ee24ec162897f136e146428e8d270d9e187441a81c700fe1bdc0bf8059161906be0d781c7893e01ac239873300ea130c040893b12fe147406085190c3a25a40e58249079e15fa0d7c06b08e619bc027849f035e1ccc355807f193e187437b8d4f0dfe0b1441689b70d9e10bc12d843f02fe0eea03fc66f093e01d427187330d5612dc25d85ed0086009c4b881c700fe096c36789b30afe1a0c28a41c7897601ac03a806d01a501de24f8075098601ac39986150cde11cc2b680770a3107162f284b6835f01d4274806b0ec607146f0806b009e1ccc0d741c580d6186c3b1804f0e6611cc65741c3893e33320d6c55d1a4105860b0807500d6013c39981ad09da123c0d7c49f08e632820d6c07500d6013c39986070c0206b46568caf0b0632a20b0c1af02c201d40278763035a07140e184ed0c0e18343078989063e19843448761046e0ae415f8a4d14b2303412e8316838706b43b1857f00ea130c0278733091e125424b849f0a3a2a544be82bf04b2072c3f1876106ca390411f876f10be03d468f81c2838b05840d781ad0ec601d402780c703520714276848f093e2f140498b46838b058406381a9018a06bc03a86070c1a262418f86610d12051c18b41c3887606a420c8311082e21aa0dfc2e30d6506be2bf86830e6601d426186ab05021c1c4e487a113860b1403581ad093e146430e8081027d06b6239806a82c301d4035804f0e66058415282b30afe219c09c847319710586142807500d6013c2bf8867027211cc5e541398c1a22342ea84ec80eb01ac0278123011a01c426280750096270c095c2c5010311cc4ab4075809e283a035c06b028a2ea433180750ee6042c0408969039a34f203ac0751752198c32d857f0d060514010849f0cde01ac26286ab0d0e14544b489b308ba0734617833c821f00842b182eb0eda20bc57c40b185aa270a035c06b010225a44d98d270cde127c217882d106621ac01083af08b9020603a8285098a0a72035c081009e011403585750d2202c469389b7058a073434740b1906a20cc3f7406b8102008424f806b008e19bc39986ab01621b2c41688331752198c686845d0f2e25a2058c683009e023403a84c5008a1ccc35589b3136e072c28a82c503be1c1c1b281cd0502200412c85b70d7a181c276408190d601ae03a87330d56128c062825d0cde1b3c4dd890900d6273c0334075881601d446f808109463504027807109861ccc3558d7110ce39044e087870cde1b3c12d825d05a501d602788df010201d433780b081ab03240b7806681a32d8c10d40b18946013c03884c30e661aac0ff876f0a2a14dc4d989c30d9e1c1c698828110ce0352040c6ab0cde127c39980b10d9e096c6a080d111be043c3b781ff0d56013c337807505021cfc040410f893e1ccc355866f01621b2c367825b1a82043c2058256821f20b41ad8835106620041af40d188160952058c04f00ea01c426187330d5626cc0e587071a620a0442f88df03be219c6a081b717520c7c05b86610d261a2406883168103013c03884c30e661aac38380759aa2237a027c075006e020426288f3009e02c4355873312d2072c04084c511be0a0419182988163020426284711a9e06fa040c04f093e11c439980b10102013c24f866f008a043c01b87330d56) (ReplayFast.packedGroup 6 0x191402241ed8e7218841448be283b7183402c872100b61c6c0cb8252825b20cc12e8b9c8127016406d405b80b2016c04980da80bf206c47c405b80b6017c15682b505720adc02c8099047208b45de8bbb025a1ce44548bbf1782206c0ed81ed0aa217ac42d826083db136c2f988870f91076e33f879c8127024c13041cd8baa1adc057c8870d161c9a054c4df09ca128c39c86df18e1024e02d805f055a0ad415c82b700b2026435c80931036216c1de85eb0e4e00dc2aa84a30e7231c2049c059013220cc02d805f055a0ad415c82b7192625041fa87390126136c26883f7189e0f4460f87cf110e00dc2e384bf0aa9024e35c872718fa1a2c04b81631195016e02f82ad056a0ae415b80590132180c13082630d7220cc02e8bc11522016c3938c7d0d16025c44388271195016e649873909d6149c04980c318ea2d0c02d81db1611017640d8c3a80b3073443280990e6207b402c82b1055e0ab41598cd7158e2e7c64a805d063e021202cc1ed10ca02640278731067602a402c8085063e02bc1428beb057a2f0a057c0431a6902a643280990e620ae415a8c9500bf1084130405980b20264398804f10ca0cec19e82851a8209440578a550d92017c12e80a8815f219404c804f0e62017402d8b9f15b60af437780af1736108445683a317450cf65b0805d14cd0cee07082bf050a2faa054cacd14ce28e414283a3015101660f688650132013c3988bd119ae0a1415e82b9057e1bbc6a08c77172e2a946688251084222b402c8cdb07462c42057c0af00ba2a4a18fc42308420602169c555006e15420f6c099009e07b414280e10502350469a41ed90ca0264027873103da2fac29f853b0a522f9c16989f905ab163c5ef41ed90ca0264027873105620abc1598ac7192a108c0f688dd0a4e33ac0f0809516a907b643282af01321cc41598c950842108c24d82d5055e1cc41598c951a0222b415682b103d90b5643280990e620acc1578c951a0222b424d86ab0986182c4e087870cde1b2a0f6c7311a0e013c355855308e211ec37f81ed0cde011c6178a3d1a650b4e5e582b319710a26022864b0b821922134cde1008906be6f3804482ff1db42c0412d825a2eec4578bbc825b22cc4588be28133357413280990e8e0a2c129812d104e06bc306817e83df0cd409e41dd89ae1c9a0e7c0ef087a0b020d7c68d0e4d04be2e0817e825b357404c828b0e8e06ba084c7df008902662908239050a219409681cf01820734134812f021207bc210809903ba0a220f7c2390a4204242a982651aba09cc0f6847a8213131408441dd8aa611ec6ae8235123607b4615412f839e09a40e6812d10ca148414281dd0c1e280c0f7812f0512026421e8c95115e32420f7c1cd0a4207743078a03039e09a40968865050a09946ae842103de09ce33c885883df07b40a5412f839a14840ee860f1406073c1348865025e10f464a873509a904be0ee85cd0b8207344328521050a04bc429883117de0abc64d412f83ba183c096812f039a148450181ef0ff2186c26a41ef847208d414e41dd839e09a40e680c1025a2194290828504ca357411c82350afe07bc12584b3018609cc37381dd1082108404c8289053b204c0a54099839e09a40e6812d10ca14841428099055e2f9c4578bea813310840e78269039a04b44328099115e3252144cc99055e2fb20eec239046a20343f381dc84e708e411a86790dc220343f38e1c83df03046ae80c509da093c25685d50b8a06ec0f742699aba148411c8237046a08943ab82b3018a0c5a125c0370aa907b611c82350fda20540eecd051a062fb445a82af1931073e0968521050a21940e681cf05620abc15983f11525073e5f38a67057e0aec5f588b5178504b64328521050a09946ae8045039e04b40ee867903da299c15f86e917d61cd42a041ed84ca357415882b3158e1ba439a81ec83bb08e411a88150fda2b2c1588bec839f01141328d5d0c0622240e785c71036094c32082b303da1baa096c0c110ca09946ae85210496030c06286350eae07b409686eb03ba06ec157882104a5092e060804504ca148411c82370b7a093c15782b303ba07bc25684b3091206f407541ef8dd60e8c042412d808a09942908239046a03140f6812d102a1fb466c805d174107b6293853901d507764328421015e325439a81dd0c0a07b412784b3010a05940c781da83db030c02c81db161507764328421192a1cd40578d5d14062d1431a809518fe149c37581bb18ee208402e824e839f209c6dc412f90ca148414282651aba026415782bb04a6297c5978be7012a209c5ea860d1111035e308860f0e51026621085211aba099404c8b4101ae1d1c09780da813308e411b8235045a026414b88651922073619f857e81332eec129809907be31e4648860d032f209c0bfc8870afd04be09780d70516077416040d788422194648833f0c222224413882301ae3132097c421089205cc58285211aba066c0cb8b41031e17040c940db8d72089411a823704720f52050c03901e900ce050807f009e036c15d82b7027604bc019413b847208dc11a817e825f04bc06d82b7083e039c251825d09762d6a097c0db056e0aec050804f0e9608e411b823500fe029c35c831704aa097407b805300a204bc1e3868d12d61c94100860910e600dc2bc85db0c6e04d45b88b6b0a22))) (q (q (ReplayFast.packedGroup 6 0x286027827701d5026602d80330132013c3b28865050a08ac33a8689054a2f44306833f017a199c3bc88888133026402d868d0e2a15fc43187e719b2202c5d44099806e016c01980990d1a1c5438880a510c60282052c12d194502863b8873d0cce1a7c3b3409980b600cc027876510ca0a1433c822b0d120a945e8860d067e02f4491405b80b6029404c409380660d1c223405b80b6011404986410bce028406b87390e6a1bac35681a504fa1b94239855d018a128433a8c9d053e2a6a06bc28903ea028402d82890382011404986410bce171c06b80e303ee2a3a071c8a7112e2b0c56388870f9e29fc1e481e11489035e66a8ac509ee14246748037196d028602280930c82179c02d80a1008a038c6ae80d681c720cc24f8cd481af0694418855d19e5028602280930c82179c02d87390e6a1ab437581a51b3620c4250855d198d024e301860101250266019805b0132028406b804704da038c0778083010e03e40c040ef81de1ce40e140ef804e011c6ae87b5049e25244e88669069a06c441e40e3806608ec0118083010e038c01d831f089a03bc63c40a1818a028407a803b01de32f46708507194d03be262851281af026402d8033084203bc06b80f5047600ec2238c7918ce13c463740d78842026402d804702761ce439a80d70f6a366c2de824f0cf219ec33a86eb104e214c2f780870046009c69f82970ac6302c1a08c808277016c04c80ef084200cc13c8c8a81df028406281970e72338427b8ccc81432aec55584f5153d026602d80990e7203bc050813b032f1ed46cd824f0cf21bac04288210bde214a09dc0a101de026439c805b04fa24b437580850846031c1d58a8c825f0bb409f40a181de026439a8739006e0284283812f196a1c842de412f8066227c44c889318ce32c46598349089a111c0f1839916920f5c62940a1806e026439a805b014103be04c873500b600cc06284a1153e03d401d80a1825a327a04cc05b199a12842bf88631a0204e4390805b199a127c2de405b80b6026409787210c1a1c6c05081971b55028607780a500b6042401980c501422aea097c0ef014a016c0848d0110c615fa077c0a50132016c2bf80ef0e42218c0848037196a04b62398bae820708fc11d87eb1026340a077c57f10c61ce4019805b021202942de80ef018a028456040ef8c1a221c2e38e6481bb0e64081409980b60424247803310ca1cd414284ed0c1a02a45f5861b054a084c5d4405b8132024c06e8735098a0cfc02d8ce081bb15fc06e87390d5a024c04c849b01de13fc27d868d175e2bac3f58a29110e208c3338b650cf103be5d7861b0fd6017c67140e7910e18244b540e19b860cb408582e081bb02645d7861b0afe1fac02f8cfe81af1ce434684688153219439a8d00813306bc049c09310ca1cd42628cea81271a346e3405f8d1a085c23540598bfe09a2019c05901b6026402f87390066016404982910d72350412a89e505720ad421088330e5202a464940a788e2354a04bc423027d024e02f80c500b21ae41458033047208d45d7868d0afe204c3f5872510c60afc565405f80be016426b406b90261fac64c405f80b200cc3a68239046e08d411682970e5100ce019805d8b8e04ba02dc61b11bd00ce02f809300ba0a040ed805b00b2026411a82250d72094c12a8d41104e005c06b80330846029c3a6809704020aec3458089110e01ac308860903dd029e0618621094610b2019c0d700b6016435c805d050209546a0805f0126076c04c80dd0e72128c01982bf014e32fa019c05d0502016c02c86b904a6076c02f80d701ba026412a8d4101260314019835b087a128c11a822515122a7c1e3861b14ea0cd446f40dd81de025a06bc05d0502016c02c86b904a6209c12a8d4103b601143018641110e1d345b640978e9a154202fc099012612ec02c874d012e017c211809300ba0a040ed805b013208d411286b904a6095439380170d16221c3088609027a0cd41ad806b0892022204bc05d0502016c02c80d680bf0174140805b00b2025c02f80d78d6a209c12940978126017414081db00b6016404c82bf01de037410086b904aa014c1de84bc80bf024c02e828100b6016404c80970bd6216c02f8afd0399025e049805d0502016c02c8099012e0b0425d874c812f024c02e81db00b6016404c82bd087a20cc12e812d1732294c39c809706b1017e02c80990bd6216c4f2405d80b2036c04c805900b6076c06b80e10276017407381cd1066097402f8b5e81cf026402c805b03b6035c070813b09760176073805d0e72073a02ec74d01de15440e6805d106609745af40e781ce02120e7c0db0d7209546a080c509462f3415f8a5a8277038406b805b00b2026411280db0d72094c12a8d41039e07c409d843d074607b436486c5179a1d3415f80c514b507b65e081ed179d073e35c8255002e094c1b880db0bda2c0c3a681cf106609744838b5e83e3038406b81db00b62d745ad81ed16b20aec15e81f1149213dc2a841ed80b20264210831f094607363a681ce81c3016414540d780b208e411b8235045a0a5c211805b00b2026411281cd16b204ec0f6874d058203840cd86b91a762cb406b818e83db18841448bba839b076c02c82bd039a0ef435c8726839b024c04c82bd03da0aec0ed805904c2154413181cd097d098e2e584be84c3) (ReplayFast.packedGroup 6 0xd3c341826d04a20a0406c89cb12c20fa40cc843509861a1a06ec04300b21e0c431805b01ba1f9c3b5882f0cda038c3c685630bf5034e41787e710c61cc406980d881c725345038d35020e1cc445c40dd817a016c3af834d10c60164019810b05c20b7c18d82f71b2220cc223833f0e62326c64a879f0dde1afc64c86a50fd604d42db40bd808601643c1805b017a25744c88d350502041c06cc683167902f602c87830086036402180590f06218c26c80bc81b30a0469a40bd9b820f9a02dc0dd017a010c02c878300b615fc43184b3006603646cd85bd1aba0a540cb86970e5e1d4400a80290046009c6ec80e30fce1dac41882ed0ce216ea071c75f1af214c206ec0bd0086016c2bf80590966178413e80d91aba37644ea40bd84e202f2069ca0b117102f62bf80bd06220c540698d570cca25ba06bc3150ebe352a069c57f01a60cfc05e83150622268402d88630066035c3af8ddb05e6111c5e182a5042616b206bc57f00b6268405e8311062a034c06b86830216218c02c84b301c60e0406e809110d619c40108d3681c7218c4ae89e707ce31840cc8565027903764c8877a81af19a432d865f0cf2376c17189951749034e2bf80bd062a01643a284d701a502f602c84b301ae03743568745017a065c4b740dd81ae016c2bf886313420f8c4ad8def00b212cc019833f008e366c2de8d5d01060a940138227042208bc610844712dd035e02d857f10c626841f1895d11f6016425980c101d2066c004840501ae0cfc501824f0f6a05940c7865b0afa262206bc0590182016c2bf886313420f8c4ae88fb01d2066c0048405098602f4069c6ad0afe0164259824f1b3625bc1b687b5037607140ac40bd80b202f4127405b80b2108c074805a817b1d1425980471b361ed437586690cf220b4410882b004e142c3e880868153370c6ed405b80b212cc21184211259016602d80590295016e06e834700b6034c01980a901ba08f43b380bd0c42108c02c804501ad037605e80a90c42108c02c804500b600cc22680d300e2249c06bc8df0f5e017c4318573191a324444387e70661034e05e805b09d502f6054862108460164022803310ca1d9411e844d19220cfc46f40a98c42108c02c8045006602a42268c8b0e6a2eba054c059029d02860858ddb1afe199432f80dc80b3016c019861b00b2130c03880a10e72249c05484230512366464540a9815202f4060805b0142128c39c8059098601c4238861b0a4607244c040bd80b6028402780590986240a054c0a1009e016c02c84c30086034c6ca40a180b601642618071042e028402d861b015202f42bf80e315d633e430480ee8153028405480a100b2130c06b868b00b6278a06bc0590986186c02d88631a060a243d785ff0c8209a42f48cd91646035c24681570bfa13340ce892912f503be44388271b22318a05ec0a101531fb43f5873c8143016c02c84c30c3600cc4328735014203bc07c8691131615ec05488890b8e19040d787ed017902a602d80590e6a00cc26180a101de03e42bd88650c3602a4682864104d21fb42f3898481f321943f5833f1a0903be02d80590986085c038405981de013c02c40ef81de040c0d8805b09d6017c084405981de040c0d8833f00b2042401b812c80b303bc19f8735036204ec30d805b006603e43b28059015233ac42784e90c8103e639a86890d461a9c4c480a919d60e74303826880b303bc19f813b0cf2186c01987a30eca198c33280a91312016437240ef820606c409d805b00661dc44c5857b01f2190413485e701de070462a82170f9a354c39a87650739070602787390ece13ac02f8ce682071fac2bf40f980b604ec3b8869101f213ac02785ac817b013c05e80a881f3016c2bd8691036204ec30d803300e2339423880f9020602f605e8780836304ec02d861b0066219443184eb1aa6017c2bd84710362226444881c101f2040c39e41c18ee219042f38ce901de1d9c62a41b199c609a439e849f198104ee02d87ed02762194275805f0aba337a09dc13b0afd06be39a804f0066340c67f87d3017a37d43b2413b8fda016c405810909d600dc19f812d88e632ea084c61b19c6038c67641038e721d9c657803719c103e63b8861b006e1a9467085af0e721cd435640ef8ee219dc3fb8d7a814b0d341a784088133066c0a5405b8afe016c019809909de0294346878b01de1c5441188870c1211ba077c0a510c6016c04c80f90d1a2ebc4c4857d0a2609a435280ee81f302640528863021200dc5d7861b08e632d2052c8630132016c019804f0eca0a1405081390dba08ac3518109054a2fb45f388a517dd026605280990066016c13b8bae813302642bf40d799da2d5c27b81e515950266019805b014a09dc06b87170d4a026443187eb006e017c67684f7053e2b2a077c61b02061222071c6030c82171c44340d78132127c07140a58066016c04c857f10c6035c0778765050a04e411586a3054a2fb45e587eb0a0a0292077c05b0132127c06b871901c712842de40d780b600cc0508512814b01145f3409980b600cc04c80a1014a1d9c3528512814b00cc02d80990142144c052857f0066016c04c80a10d5a1a3407180d70fd62ea2071c03300b60264050805e81af218c66c8667104626242be8886814b11c42bf803300b6026405086790fce2ebc30d8aeb16c9)) (q (ReplayFast.packedGroup 6 0x4418a8d9701fe04fc43180150846066c1f2895b12ba0b1447d83190986067409140118d5a004205fc0af050a059400980d91386259c2bf86831b2e056436b40af80b202bc0e480bf0026016405781c9054d02fe0b281ff002a076c0388471120602ee33780ba815f05940ff8015031604b433781db00e211c405780bb938a1a0c2bf40af802a076c02c81071a82048405f88cb1b1a1ae405d817306c606e420d80af0e5104b600a80590026137c096812102e602fa0c5c015039a05bc05fc059017e004c3a284df1186041c4658d8d16fa1ca205fcd410846005402c81db00e211c46a7896912e6072c49a818b017602fc060819903a6187c23d41cd80b2136409040139aba004a0e4c52b0a7a01c20c5c281020e036606c857e81af059400a842104ba0c1c70f80d6825b1d1441c401180220c542bf401182ca004400280ff025a062c164419f8356184a0c5c05900261d1400a818b08420ba433c873d10c604fc02081730186066c1478962831701643a2826f027e09cc00a80c3084600cc0a08143028a03c4226855d151504b607f805900261d1400a834f014a09bc1408273027e026c488896701a615fa055cb250f25004600a804100b2004c3a2816503fe0b3c1a780a504de0a041398925002204fc488809a802715fc00983150d061f9c3fd819f13c2266c0c54013825a004c0e4895b0a9e0c5419f834f127e0a146a0886508420f940cc8281039a171c2ec80b7015602fa0f0c13f039f03fc29241cd869e1084432801500b200cc49f83e505020a140cc8d4104b202fc05b87d109ba037c444844b02e62c2a0e4c12d10ca259c0b280590a9e0c543df87c702b21f942b2812f808a11ec2db412d8d06153a009c8410cf221940098969039609bc0968d4504e6182c09780908317062c0a241c58016365c2bf418b802625a425a816503c1004e0e280130afe1f9c0cf4013838a00540e680590392073c0ed87a90026219402c8033054a08ac11381450fda205426a888919ed004e137818b04a6005c00983a303f1079610982a4839319c400f81c90bee116c091855d08f5078e33d802b0419073600a81c50ce209bc6a2801f039a196c0f181cf08b5078e00a81650ce2007c43284710392130c0e7845d09360aac397860b1386259c09b81e182b215fa0edc05909b1073e2ae8e4e839b00540e2867104de007c02c88e10dce126c29481c908b1071602c8679108223840e681c50a7603aa0e6c8410cf2238402c85290389072623880ea838f1ab43a281c584de09ca0e1c09512c50706253801f08ba353c2af8130817b011405e41b1936e06be23881c8817b02f46a7419d88e2353a0b2c76f0afd058e4a584b5062a0514084c7eb0211056643183150fd61efa0abc01f0277129c22e412f80b200cc352853b0d7e357a096c72f0e62357446c41039aba306206ec25d10662e2c7138c4e81af05d427c40b180663042055c01500b200cc06f80ad0156112c0c981730799026616e839b05c101de19680a8802b00542bf405b90ca2cf43f8828510f9010e3368bb10c31005602d805910c6010c20e842308420c7c03b8683067e1aac04c80b101ae005433785630fce1dac417819f0f1a274c150835b1425035e07482c6802b035c3558683002a19bc69e826d03fe1dbc07f865912862062058c09900ee1a0c021831f0842107402d83c1077e03644e18def12ce1fec05880151a7a09b43b780ff103102c60218059084603a421082c681330164021842301d2108401382c680ef010c211813f0086108403b80d7063e108c431805b00b203a446483c50d720b1c13688370ede287c436801b010a19bc4a18da709360e044ac845d07d6157c04c40778086108431c805b00b2010c2118421105e19b407483c5058e20f4013404380b600cc02180770fce1dac417866d0162037414088371b46011c35c8857069a095412d80e305da040c225813e8207218c64d8163192d038e3c78aef0715037602180e30336052c02d804300ee02c406e831501c6066c09f882f0fce00cc40583c510ae0bb464b8c111825038e02d886300ee1f9c3b580dd06220c54071810b0cda20bc1f3834d1afe0b8c3c7894d140e22ec081880b0c3e04fc03b87e700b6010c05883c5069a016c4178857192e28cc42e410380b6010c03b80b10fce1dac336882f062a042c1888d7f05c61e3c4ee8955078a217412d8393029605c40a240e3821619b4417895b051a275c502878f11760b8c6bf835b05da04bc30f814481bb016c0218077016219b4417876b0fce218c06989e113d625344b0878d0c5e066c2b1813e81a71f9c08440b1850a034a03bc04310c6016c06e80b101c601dc142873101b2072c0858a051b6234f2071c75f10c600cc18880d71bb6042c07c8833088e0b840718c99038e325a03bc0b100b600cc07c83c5088e01dc081410990c604b2058c0dd0086218c02d831501620424096caeb0f81042650f831513c227ac6d389611b2e18bc07f8b8681631dbc18a8863050a1a0c05880d8820720cc4318c21038e307a071c79f07ee326a06ec7eb01ba1d7c07140f98ebe0bcc18d8dda81df01142db40e38086016c04c8baf10c60a1406c89cb12c2042c2a540dd80b61fac337804303fe1dbc5d782850d061aac39f80d8817b11c42db404390c6016c02c8043017a0d3406e83151b22) (q (ReplayFast.packedGroup 6 0x1bc09f403381f604fa012c145021600dc024805d009e11cc25080330d62138c24b848f018a006402c8a95004a19e405a4033809212840a2847300ba00dc2bf810b0066399402c875f05ae0bf40f5832510ce328c413860d0de1016625081ac806700cc0a2847300ba013c2618059082604fa02cc75f05fa10a2019c04909420514239805d006e042c02c8d23012621bc019409397fa2a52044c55d167501762bf814515d625ac024813f026a187416b87e908e62d3a024c57f028a042c0138e3f0bf6012402c896b14522bac09f813500da187416b8d5b0ed61fa409484730ce21574171859911fa1e4a02cc1bd006701b409f40159be21172009c77f134d00460098097002604fc0198011011201dc4318013002a07ac3f380591932202c0a24015802a00441ad40598066004404480770026016419f805d0126136c1308143024605143f5861f12363232019c0130066050c226813e802b004c0198d0f002604fc04c8011011201dc4318013002a05140b98b0b0fd6187c64c8c91101617a43af8b7681330044044807700b20cfc04984db0c22363400980930c22173c02e8015027e05cc0cd8ad0812700440448077002637e444389650709022600880131b8a0bf405884210afe1f9c044880b08050226009814480d7097413f808880b71824308813c8027004c00880590066042c02d857f10c61f9c0358093067e02643a880a91aba0d6c4e8826f1a7602841708d7f00a6089c32f877f0eee20346248c65077e0f4c64c8b57074e11340d58d5f095e176a054c01101510266049806b0026004404c80a98652028600880331aba275415283ec8133026403580110216004c6ae835b04de0b8432f86e6813315fc049806b00b61f9c43180110216004c00a801d105a1a0c3b586710ac61e344e989d9096a0e043df8d5d06b609bc22e831109360b8432f86e8812701ac02d857f0fce1dac008810b0026005400e80590d5a1d1404982e3013220b41d6839f0ce2158c57c87930936274c37484b50cbe0cdc069409981260b8c02c80130e8a1ab4035805b0afe1f9c3b580110216005400e86710ac61e4c4e989d9096a0e04069845d0622126c37586e50cbe0262049c06b0afe016c008810b002a007433885630126126c22e8969096a034c18886548127016400980930e8a01ac155409380b2004c3a2806b00b615fc3f3876b002220b404980a1062219c42b18b6901a5024e2bf886300b6024c2b8806b00261ea4073857e812701ac00987a900b615fc431842301ce1f9c0a58561101633da035c05b0afe0054210883105da05d4054809318021084431806b180502a600a817500b620c4210857f0fce218c05880a9192e3264035c81b00d502a61a2830f04662032035c42110c6214c2e085ef110e2c2a02dc0130a9e0044009805b0022042c3af80a905be0bec1708863006603e469e8447002a05d4210801300b22c2c2d6818d01ba1f74035815281bb1d4434d8c9519321fac4578045192102a64318033002203e40858d3d088e00540ba8421002635743af805906d60db40548b0b0b5a06340ca85c10b8617144278c2317ea1d4414e40a98022004c02dc33f17c9004e02d801100261d7c00a801d00b2129c0858d3d02ea0974054894f12a20b1446a81a100d102a608581750f61016e00a805b036202a400a405b802a016c054c4a701b9016e05480111366072c02d868301c1037606e87310d5619bc36740dd8022004c00a825d0f3102a60088015069a0d6c210817504ba20cc1c78951137225b2009c011002a19b4071834d00260d6c176825d0716285c495401381c60d34009876b0ed20044345832d01520d6c41780150066108412e8857016203745c5820b04fd06860ce8041015d058e25388f481c7004400980438ed60382009c82f0cda004400a80590066004c23880e30086158c6fe85f6808720bc336801d0fda1f9c0ce8487090a370c1628563094e26dc0218af905c60bb416f82db002e0c7409686d10d52099c12b412d84b61ae412b40e3802620bc0088015069a0d6c210817504ba0e3c0d7894e8027004c3f3857e8027004c1a6801106b620bc336801505da038a009c01102c62764009810b025a0b8c16f81658cc62ea20b1c01502b30e0406b410f82de046206bc66d003a158c09d40138ac21bea008c011002600540ac84a7021d004e00980d682b3035c00980d70022005441786ab0e62129c37f861908e226cc09181cb0986035c39888650c160a140ed412d905e19b43ca878f0ac21f943f380450341038e12e80e281b327643ca40d782b2004402c8671002a007c4f38381017f1a3426b8d3708d502be26f8070802305940ff80af002202fc06b828501b2270c355866f0afe1a0c29b410989ae144a06bc011017e00542bf8baf062a04244f38381038102fe1a78059038d004605780bf128a071406b80130021035e0968165017e251418389530842005412e883313fa0e3a05fc0af03a6035c14280d9138637bc05f40d7825a074c06b8833002a132421081dd02c615fa0eec25d071e05cc0f041c18cde07020e9c015025a132405789090cf2357400f805900261d140f081cd8082030c0b9896283171a340ee412d80b204b44a18947132227ac0c581c78026071a0c5c0af02b20a1406c41598afe0c540848bae825b15fc05780bf038a) (ReplayFast.packedGroup 6 0x219c5d980a385c21dfc446402b82fa2eac59b809514ce0f240f98bc2802b361401580a9002a013c5d7402b8152005401580a312d2072c05580d7009611ec05840d7805600540518973121602a401283c5018f129c07340ab8ee602a40b240a381461dcc33280ab002a009406b8054814702ac01285630156005401280a3018d039e0a580dd81860572063c0d70789028e00a80ab0cda1dac054805d005600940858867050a1aac01080d70bee1174238849b01621c344e189c90bba09b448f8537122a0b8c00780a3127a0472058c4c313f102ae054810b05ee33c40088801108e0fe2054c35b01620094054855f002a042c67787e90cda02ac4ca80c701ba0424238816281c712d46ee40dd8d062c1c0ac89e6818f042c05480250abe33bc00a866d015626543fe83c50cca1a0c5d640ab8fd21dac33186810d1a0b8416f886706220b8c05587be8163005402783c506b600540278025015200442af802b0216010400e84a3018a34f43b587e90cda1a340588993131e23544a684cb0f261e4421f81be8163042c01580150152009400e8d3d0fd2013c35c80c5094601041ad801103aa157c4ca80c7087e02c4482806500c6096c096816d1a76014c1db884d131228a42bc85da816302a4008843f132a0054085802b004a34f433687e90ed6013c35c80c509460d6c058831103aa157c4b389d71b1e1f043c98791131228a4329885f05c615e41d986b3076a096c485818502f226f42ed86cf09c21cbc70540d3826a2622058c10b01620b8c32a40b1802a02c433687e90ed600942af81770f25031e30e859a8153042c67880250ac21fa43b580150cda0c943be879313b20e043b9866501ae25ba00ac025021602a406980210abe031c331865f0ed21d7c4ca8671002a0c943be83db0f2611c423989d3021212d43418af11705005606986650cbe1d7c13780111aaa19c434a86ed0d062c1c24d8014818f02a4012855f0042034c08587730022357406e849b01c6031c3a1826f0d2a09cc334876b08ba0e044ec879305c605a2071c0dd093635743b980111aaa02a4012855f004200ac2b2899512d6196c433828504de1b9c3978d6b08e6131417f845681bb35743b980111aaa02a4012855f0216037406389950cb6238206ec773002235543a182aa818f1a0c2a640a980562ebc5d4865b0cc2198c3b9801106b609bc42582530eaa079202ec681175100f65fb81fa80572754015804f1b4100ae012810b00ba130c0388471018e00ac192835519e21df428681b701520b642b0803d0aca0bbc4c6815510be218421f84148057042c012805d0986031c4ea802b002201c423880210abe19bc22d893b131e16743f287e9068500ae0388565131211fc330835b1a82155c01587fc81a71f943f4875f089d031e02e84c308f601c205acd5504fa34a202ec05d1b4102c63af8d2a81530094085832506aa06dc15185ab1afe00f420882ef02aa10c202ec683004a042c69e89d50ed619b435584d900e211c423d85610bee28644df402b84ae08140164025804a00ac26c805d06b6009401584c300ba203c6e28077016202d44e1896701520c44341886703d61dac3df87e9028902d6008804b1706197c4d140a980ba3714085865480bb00ac01284d7016a02a46a680c7028a02d419282d70dea02a4012810b04360d94193865f0ed235fc17187e90d063574020855d027e030c0b9805d003e19c46b5879315b2258a063c565016a086c3318988816b051437a801f005602d40588285018e02a401280111ad6130c6ae80dd01a6243c43a40dd9aba00943af82d705fa1d4c42187a504ca09ac3ff81410fb9034e4a6893b0aba19c42bf845d0ed61fa424d878d105a1b92063c02b004a135c01280a90cf2157437a86750cbe196c33480b5002235ac01584c302160a142bf876b10ce1a0c3f484d5099e26242b28579175a1ef41b5836d13ce176c44688fb109218cc47388ed0df2110440840b58056009426c40b1804a135c01540a990d600ac26180250afe136426b86ab01520b5c53983250096272448a887481532fcc0a240998ebe00445f8409384ca0df2015c86b004a024c18d832d064a0c440158aeb0d72048c12f8969096a00446c1868d08fe11ec391872710be1f043f48a791bc900ae0918025003e024c19683250622042c3418867012e07ac1b58099005602862bc839681330094091809306220cb400f8683064a219c04b81eb05fa1d7c23886610cba1aa44c485650856353c1ad870b12d220b425a8b8d0f4900ae012812301260c44196801f0d060c94433809703d60bf43af801106360ca423880990cde129c6a7835b04ba1aac4b482c50e1612d414689b7105a1b3c1b6872f0142223401585db0c66239c3d587e50cb626543e0402b81260c941968867004a048c23e847f00220c4408580530932006429c802b11da1f7420e82b51505028609184711a9e25cc485825d094e17042e5862b097e154406089fd00cd0266188801f0d06219c04b847d08fe00441ae8752812f11ec3b587e90ce22e1469b4093824611c401282d70afe11ec2ae847d0fd2024c2b2859d05ae00943388993070234dc00f886a81270b5c2bf87e902162624331813f0286376c4088dc5024a049c2b58b1880bb1fa43b5883110c22bc4213861f13e5016606383e0804b009409181450093))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc5d784730abe2bac3f5861b16fd00ae2bf8baf0212135c238827a8027009400a802b02ea01ec2b182ed0d9a004c012802b003a00540ba807b0ac619c403e806b0bed01f602080c5094227a4031407b804a00540158175003a0104009807b018a12840318905058a2ebc23986c280f7009400a802b02ea004c5f2804104ba01ac6b9402b8056004c5f2802b01f21d7c03d80130216036c03e8dbf0cfa19dc0118241052e01fa015c57f00561fa43b58025002a0bb403d80a313b20e0423985f68147158418440a1829e0c3a045c2ed0ed6158c4d8407b802601ec08480f90ebe004c0088d83006e1ae403e865b0e4e11fc53c407d80261a343c5407b80f615fc0098015004a0bb43b58563106a19b43ca89d9070219b40128021017d01ee2bf80130022005401284b30b420bb43b5802b0fd20f6c035c471021100ae5d780138afe0054012802b0026013c6ae85bd1b360282009c07b0056011c009831b06520044012810b00b600640118029065609040358155088501ae008801306360ca4015804702160064011802900f60cac120875b00b601ac060807d0c7e022a03ec02500260c6c0aa407b8056011c009831b06520c44433828500220054012810b098600dc00c802300fa0a9438e807b083e066c1f4895d1322012c6ae80a181460bb4055407d81a61984344831680d70284008806b0c7e00ac074804700260ca44338285021600dc26a8019004600a403d82a50fba299c3ac817d00fa094203dc63f01d2110c3ad833900f61552050c01100d618fc01580e9008e004c18d832902160064011802906560904221875b01170ce403d855080d7004c1888867050a0054012841f033601aa015c0130622219c1428015004a00ac20f819b018601ae1f4895f1266214202dc47b13f100ae012801502ea004c43380110056016c035808b067228e4062863e81170054012886700260ca4015805b00d602840ca836b026a057c4c4866101163892050c285002218dc2f785ed11da02545e18a6717de2f44062837b067a1d6c6b585b5174d025615982a480d7016c0158025002a05d4009806b012a06542e085c7111902562e785d9111901ae00883390c7e131406281391459016e0a580130652004422182a5004a00540ba8867050a016c0f48ae880b7004c194801108860a941428011119a234c012801502ea07a45728ae70b1604d4571402b80260ca44f68025002a05d44338285029600ac02784c51aba051c6c9825504a6014c028805b0b820654574813915c1016e2628867050a05f42768bd880570044009832913da219c14281e70c7e0304012801502ea2ba4572813515c626242c485830b16196c3308adf15ce14f42a488c107621b92009c867002a0094085802b014205d402d80d9044a08a41098013090203c40a5899500d62c7457a813303e62b541e48b0a8027042c012801510ce00ac050805b01b2089c1128013088a02a2009c02b0216009400a88670142016c06c82130026052c4ca806b018a2ac455c857d09da175c2e2819480d700ac0858025002a219c050805b01b2084c1138223045608944c480110c7e0054012810b026607a404a8d6b04fe09740358b2707922dca04ac0d711da23bc13f88111085004e015810b004a005443380a100b6036410981750026004457a8a39018a18fc4ca8b1d0afa15e40998ad5012a0f4c58b8afb099e090c1b585db15b609746b584af049503660ba8011054a1c744f6822d046a0abc15980a901ae2b6c51c8b0b04ba0ddc0628d5d0ea60c3c57640d781ae18dc2f788ec81af06546d6836b134902a60ba841f01860634513405b8216004c02d40a18216004c050805b80b62232050c015004a028417680a91aba366c055c5630ce21dac4338683050a004405584c501ae20b406c896913a617dc3ec847302f503664338683039612d41ca865b175226546ee40d78ac619c4010879515f2274c4ec81cb0702182c28385f681571dac6b584b31a521ba4416865b0f2a2ea44ca80e313a502a6012801505da219c34186ab0cda158c50d80aa814300ac433828500220054012810b0ebe0b8416e834d0486093417180a3009e1aac0508dbf01ae130c06c863f01d202a44e183230e5e35f42a8847b00f6157c58d40d98d56219c3418285083e066c697840d12b224e41c686c5071102a648f80a90049035e0128867050a005402589c31396247c4b08d2f0153052c2af81188147004433c88430dce1d540f28de48143009400a817102da042c3af82e106d600ac12180130022013c31f80e9004219bc042849b095612c40a5855f08ba25a40e5804b0986028c05085da814715f40cf402b90ce0a1400a8025021600ac05481ab01462f7c2af814a81571dac41a85630cb20362051c17d014502a6433828502e202a42e785d902b6223457440a982e2063c2e0861103222ba2015c8670d060a140088015004a042c0158171083e066c5948b37159e283459688cd031a231c4688b330b7a2cd459887b30d5620d436086590ebe25742a5402b802a0094085802b069a0b846bf86650ebe094c1018149061d00ae1428015004a00ac02785bd018a05d4433810b027a15f4054817d14ce079c574402b8156219c142810b027a15f401580a88157004431f814b10ce0a14085813d0afa02a40be8bd917ce00dc16a8bca8153) (ReplayFast.packedGroup 6 0x1f9405e401b862a006c340806f000a21ac0e089690fc6365c09f86b902620014008800300ea360c140818a80df04c40028011069a287c6c8834f0d72211c18181670336030c00181c1094e360c26b804312d225cc100885f051a242c1f4841d0d65006e3468995000a0c543b7801b0f8e217c098800500221ae4037401b80362782037c06f008501d60058005038225a46e4809b1ab101be09f80038c3a01bc6a981230986000a026c4c309d601d41ef85de8087135c391401b9276070443540138f8e279c003c66f0cb100160088843000a250c0268077000e004c3b783150085001e03b80070cf200441a6834f04e2022c00d8d5d1706212c08180a50eaa03140f282a50f0208a41088867062a03d453b8139150101de02680110f750136003800513ce00443f287f510ce1a0c00780258ede386a003c00513ce250c00888430cf2362c3a186ad0b42126c3468be5003615fc5d780250ede0c540988995000e01343f287c10f86217c3268d251c160a0426184eb09ae068c03a404d8022210c33c8d8b17ca006c2bf8315000a250c3b7804382c20b2200dc34f04dd00160088005074100660e6814a800b235400888430cf2010c6c587430d5a16845f2825b09360134098854f1b3601dc6ce800509ae031400f8064800b00443a186ad1b1601dc137834f062a1a343c587691b36013446a83811c161c9c42f8245000a365c4a389eb132a040400c87c70036193422c40058d5a1d0c002807f839a04fa03bc68d09d627c2026c8d504b609bc6cd817500ce0304026801d1b3a01a2026c4eb1205012607f826f1b360b9c3ea81751c95010e0078011108619e400988670d061dbc18a804300fe01dc045809109860c543b7886711aa00444f089eb1b4e258416782c9000e00346ae886b0126012414284c507c60fac6b58379038501264358d5d062a004402680491ad60484372817316f1024e0808b83109613143a782f50aad022e008834d069e022a03fc3150ede1a0c4338679002203fc03f87c710e227846d38d97069a022e5c1826f098a040a03fc0ff062a1dbc34188670022210c33c89950cc2198c349807f05c60b9c3d287e50f7e27846d38d97045e02946a08095109501fe07f83150ede1a0c43382cb128e27ac3df858700420ffa021c013062a1dbc34188670022010c03bc7c70f7e26543f28104808719e44c8801310ce00b41a78d5d0022210c1ca831511aa27846d387d51b2e001c00680430dca1b9c24d825b13fa01a2021c991002600444218679072a1a0c43383810e5e35ac38184730c9e0aa2016cd5d0022212c137872f1a8a182a012c011108619e400780ff1b2e1dc43fa87a505c60b34007876f0ed20282009c011002500560e480b680271fd43b8879a801f003c021802d007e009400a810b0afe1f840118013188a01dc07c815480ef0bb43f4876b07b5004e0078043005a00fc009857f09d6219c26c804f006e00942af824f011632aa01fc47108e60262016c0a30ebe00b4012801502ea010c049800f0216157c250847308ae25a44b9828d121601fc17185f900ee0b741888325009a01a403380d5007e03040d380b9016e00dc083824310ce022c5c9404d84b6013412e83771a82357462b407f808600942af802d08e6024c250845712e623fc03f40a3805a009400a817500860bb42b086cd12e900b6054802d001a009400a81750086024c007855f01461d7c05f80d10cc235746b0813a81a3009400a8175015200b400680430abe02fc0078093014635c400884d900e211c46a784571ad6210c24d81a4817f024c6de8024814704540da80a28153009400a81750086024c007825b04ba0cbc6ae80110ea60bb42b086cd014719c469b809989b201c2016c013004a003c00a8175005a35cc26c88da805b00b41718025002a0bb404c40a180221fd43cd402d801e1364007807108fe009400a81750216155c090802d031a08241028ad6812700840124043975e003c5d485770cb6198434486930a1a004402184d9009e024c0a680a28127003c02184d9009e00542bb850d0296107c2bf88671752198c012810b05da155c2908093063602a422282df0116300a049cba90cc60054012810b01420b72021c015001e15dc286814b083e00940b8801117521a4c34486630cc2196c2bf8045021601c402d84710906013c05182ed0ed6158c04983db008604f417087e5105a06e40a7817d017d028e02288011086028c6bc888f1869024e1888867001e00942fb8969051a35040498a82817f004447588e7057a1112055c6791086357423c40a985a2044c10181028087005401286710bee25cc1c0895513b20e343ca834d0085028e33c8b80811718340be401381a2003e009800f022d01fe6e88014801f004c00787690435003e045800f0116004c051847300fd028e012801505da0f6c3f4807e8117004c6e1821a801f19c40128563002a0bb4009800f008200ac341808b0fd21e4c4e989db043612d42648663021e265459c408b802601fe5d486630435003e007801303ad003e0098015004a042c03f86ab01160d9410d80e10bf21da43af8683106a19b4010856305421e54007840681430824050408b802a00944e980a30ebe370c336808a8147004c10d407f8026005401283650fe61ae414d821b05b2094c3af820304fe08d4187407b8042)) (q (ReplayFast.packedGroup 6 0x2bc4ec802b0afe041c46a8ba50aca02b201cc03b00d200e426c88d681330b9c2b180a480d3003c2598d9b015634a41388671105a20f44354039801e00ec034803905c601fc174801480ff09bc1ab89de807301a401d803904de0d5c2198d55076604941db403980d2005404c8039008a1bf431f855d018629a40928a2e807335ac034803b00720b4c24d8099002a19c4020801f027e030c0318905058a116403f845d0b26051203fc01500820514007876d003e157459d849b0aaa11c403f409993fa01a6007809905ce05d403440999ad6003c01d8d5d04de0d5c5c184331aaa10943a986eb076619ec314830d068a23c2034c00f01fe010400f8d6b1aba035c0348099034a1b9433880f901b6196c490857f07021fa469b8136813335ac007803b09360264478843b01ba02fe05f890480d3035c07f801f1ad61f9406d8753034a200412d849b0abe01a4662811c81b703fc3b685630ce203e447f89dd0f25035e07f882d10861db42b1867101f234743ca40bf923e073a05acd5d04ca0a1c1294049862a00143b586710042158c49282eb08ba01243f1849b135d00ee01d847b0afe0014338855d016a014400740b5800a15fc01d847b0fd200dc33880111ad6212c05a80bf0cb6197c4bb801f1346265469b8315111625a201dc0050ce215fc3b580111ad600ec425826f016a355432d865f003e1bac24d80bf1346048c18a84d710ce1a0c06b843708b9035e4b484b5132a1f1a05fc26f002235ac6aa86eb093602d400f884b0cbe0014338857f0ed601c42b1845d12e60e0448589d901ba18fc21f88f10fca03343c989d106b60b8c00b82de807700142bf876b001e00ec17483150042158c1ff403b802a19c4038803b0aba15fc028c2e90eda1fa454280be807711ec09184d70afe0c5406d8150807300e441680c1002a357400f803b1ae203444e380df0eda0ba41a681730722252c4a887e311aa3734166403b807220ec4248d6b002a0144091853d0075014600a800f0eda007c338882d1aba133c08584d50afe1a0c0a2855d0fd21e344e989d9096a145446a80ad0aca15e423287bd0586176c379866700a20d9c62f86e31c4502b64c4813f0cb6073201dcd6b0246040c2bf40399ad6005401d81230a561bac6cd8265015a00e408240ad80721f946b5852b0dd6366c1328d5d0dca19d4103865b002a02b406b82f1003e01fc07d803e815b02b407dc0f1027d00ee6b58d5d08e200ec29e86e50dd6081c3508d9b04ca0bc400f81050fca03ec03f82931835041647388f108760fcc07889c681f735746b586eb1b36007c13286e50d42081c32d84710fca01fc06bc8090482345410a407f8ce2157407d8dfb08b500566ae800500fe35ac42181a50132005429583fc813318a42938057853627ba00acd5d0cf20014082807f0ea6096c6b58843034a126c00f8015013212a406b8265021e04fc0b980c3122e241416281410286044c0c98a3100ae045451a87ff1a2a09043498214822b16542c8845680af210c002829304821ffc02b83fb11e1044e0a18141020201440d983670ba205ac149812504821ffc1fc40159a820a640db801481af210c0028d5d008a035c40088f110f61e6c1fd85d11a2101fe0a28005013a19e40828d5d0a9e01c43b7801f020e042c03f88610d061fac07187bf0aca0c44080813f027a05cc30f81cd084e066446a893103a101fe2a78d5d000a19e40828071003e041c4f388d500fd043e135830503c5042e14d818a820f1d443a2841b06c204fc3f580c30c3e0d2c55e41058966009c6cd80470f6a106c041410388c2003a07dc55d023d03e6010811480fb007c03e40f583be0b92075c041098101ce176807281cf03fc50040e38d062bc2070cc31030d036e389801280871a34021409783c2003a038cd590afe136446b8867001e0c5403886830026025c00f847107ba38fa06cc313001d035e022846281ab0be402240d39ab60112068c25d186d02fe4cc8012817b1c2400940bb910615fa05cc4d30f8902be3388bfe81532104253866f185d029e39a861b116d02960ba8add0f11028e1b389c6814314a429d808c81371cd4262860a813335ac42484af0dc902566bb85f68127013c27680ea811700143b681d90e5501be33882e90eda03fc2b1802102e21e5468e81148027004c2bf405b80421b5200dc921039d004e009868d1752004c002801b0d720c543b7805b10da250c1c0866f0042157c040806b80d6116a02dc005003603fc02d8013062a1dbc008801d00820704253896912e61f8c48582cb0faa18f406e82e3108e10fc1da83b302da344a02dc013003603fc0028d911b2e250c1c0806f00b501de0228d6680df029c4ab405b800a00446c184df015e11c4337802108b2116c4bc855f0089004e18a876f03fe001435588670d06004c3418005009e1aac00d806f09b219bc010807100b61454238855f00eb25a422d406f8aca2624330868310ce001400d83150ede01bc3f2802513ce27841c089911b4e012c43684c3033a35d2037c56513121a0c433800500360c543b7806f00ea250c4a3838113d61efc2c6866f0042161c22d40758cc6196c00d80ff062a1dbc00882cb0faa21da037c005009e04ba00dc06f00360512037c68310ce001435583150ede07fc33789a90a2a27844b4886b0f8e1efc05d85650b1a) (ReplayFast.packedGroup 6 0x35740ba80eb00c2126c12d86ec80330024421800d0082005406280050cf209bc1ab84331abe0c841db400d8012001400a85bd0b460a04262800d0036270c2a7868301ea0064383401b9bde3574004800500aa075c2a7876f0f5a21aa00cc86b0cae193c00480ab095a126c00285a31aba01540eb80150f5a00844a1838108b211c4239808d0126200430380ee801b002400285a31b3619e400a8d5d0e5e1cd472a4009801a0024435400d8012093c1a68d9b002a357400681d700aa03fc17587890616250c4a28381099219c42b180210bee117407c898308e614141c3804516cd00360078011001216f414080470afe3574073894307022644006872f0e861a0c4338231012a182a006c57f00123574073894307020122004c00f001a0bac00e80091a82005433884a10ac6006422e8e1101150036004800f0afe1dac00a800d062a006c05e88c310ce051434187e9170a25d200dc00f0afe00340048671002a250c4a3838113d60aa42388024801b0034007857f002a00a40a286710ed61fa44ba855d1225002600a80090aca006c4b5813f01ee009c02c83a900e635d2013c1450037006c01383570061009e00780bf002a008e25080ea803700242b28041002a0314006800f0afe0c5400d89251286264446a896b1312131414288670cb6182c397802e8037159418a801512d62624262828510ce196c43a89111c1e37bc4e580bd005900260208015018a0034007857f00361a04341805d00761fa418a802713c2243c3e0885f186634942618281013e002400583d70046365a013c05d002a24ec4ba401b802a15fc007801b004e0034036887b10f200a40628577028a052c07b8015098a2aa453584ed0616014c2814027801e003400a857f003601b401480c5004e0c445d78577098a05140a580f7155229ac1858503041e091a013c00f002a15fc00d876b00ae1f0c3f2827512860e04013406d8ed60c5402b87c710ce2eba02bc9e11b4e09d200dc00f0afe005402b83150036363a02bc57f0fd20034007876b002a00a403787c30f7a0c4442f80570166023403e807300d901f60d4843b027e091c20a801d01fe15840ba892e80db031407b861d00da2adc536830b0266091a039c1bd0b8a035202bc57f0ed61fa403787bd10be1f0c1888015042e003c0068029002a031401b8057098a2abc60380f7035204fc185824680df005400dc01b13cd00ee6ae86810d061d0c01c4025807635446a98867004900ee2bf80150fca1fa4013c0270aee03ba013c47117f5003600a8011001a0304062801781920922006c00f0022005c03482e90afe1f9c3b580150076271c0db834d004e1f8c16682c901fa0c44250800d167604f42ae8576804f274c013403b8022005c034800f0afe0054020803b0afe1f9c3b58015175e1284044403b90621f9c262868310c21cd401d88b9014e21fa034cd5d04de302201dca051412072c4eb81110e05005e2bf87e70022003c3b5801505020a6414d84c50d06218404d89c31392259c48f89150f7e1ef400483110aca066409e80170202073c281403990f2087a018c01d0afe1dac00a86710ac6128403e845d02da05bc0ba8381086209bc4ec83b700e6267a017c01d1aba212c0ba89628057186c0a2402985c60ba403f40278ce226aa00ccd410a06006436c40239286006e1c089748033271c1a680a4802b15fc01d800f0072357400a89b500aa0d5c05a826f04a6140c00b84250032006c3418861004e1f9c3b6802313ce0e04014857713220e0401d800f0072357400a89b500aa0d5c05a826f04a6007c2818017084a006400d868310c2009c3f3876d0ce230342ae878d08ba34dc416849b012203b415540298ce2007c0a2855d0f1a11744c4882d0936196c37640238fce008a013c7e70eda274c25a80238f7a1efc2b28311028a04fc09e880b0186050420780f11595006e6ae803b002a09bc21280190ce2015400f8039001e03fc2bf82eb0ac61f9c20380cc803319e4420827301421bb200ac03b1aba00543a2810a802b008c00a800f0076009c00c89c7069a026401d89c706d20a6405180b91a82357408688d7036e137405b8db5184500660118015001e006c01d802708f6023426a80910046010400a81750042003c07f803903fe35744c888d5019615fc09b88610cb6006439780a10056182c047806900c20da412d80bb0dda243451c401988f604dc32d88d500420062013c015004605d400782e7004203fc01c81ff1aba157c08e891d124223fc26481cb096a1f8c1c088d513ba02bc33c80710a9e01043b7868310c2194406582cd059615a42b3802f00620d341a9835101b2009c2388477012200a422e849b094a12742df80690c161cbc39b86e90442096c0fe406980820a040478aa304a500a6020864f08a61c340478062804f116c22b864f0cd619cc252849d0b7e088414187370e09008e00a803b096616f41278d9b008e168c149828706ce009c3a8802b010a020c0118029048201a40c8814880d3366c259803b0b46009c0158085002a00e40078183080220c4037402b9b6a152404640278076093c1b48d9b0966005401c800f1aba065c37581bb01d220b4037884e802b00e401d8d5d002a12cc1278d9b008e009c1b480870106062420d81ba802b00543388039001e0ba401d8d5d003e01c402081450aba))) (q (q (ReplayFast.packedGroup 5 0x1e200cc2eb0ac22a143c44017801e00bc009400d801e004c00081450afe0c54492894313222ebc02784f3001a01c200ac01f094e23dc68d845c801b02c40254009809e0002002c66f0d561a0c00f800904ba2fcc002890112d2353c180803e8013129c00f866f0d561a0c004855d08ba25a428a800e8013129c00f866f0d561a0c6db830303fe1dbc28a8659138a24044b489b313ce00fc22e80a901c20d5c2c283b501c610ca002c515013900060028015001200342908001053235040db81010aae02dc01a8032801b00140048001002e007c006829b00d2357400a80c509421a3400c801b02622eba00dc1230986147428d872f005600e200cc04112fe178c0164017800a003414d8015001200042508d5d006e27bc6cf868d0e5a22045d787eb042e139c09f400d800a0024000801a8013003436c40018012153c0028001053601a40ba80151aba005c6a08d7101a2364407f82e70ede0b344a188d5112a03040134017800a000414d80691aba005c12980290032241200bc00500020a6c0348015069a0d9407f82e70ede0b344a188d50045000600a8005000235744da8d71017e00ec06080168077005400280011aba26d40ba80d1004f12840334001802a0314020801d0002272448480290076009c2508062807700044e48909002a010468b400580120012018c76d002500be33680088053003400e8041002a031412d80f2804f0024002816d02ea0d5c2188841076d006e000800d003e005400684a11392242402080c500ca018c12d816d13fa0024002835710820c0c1dc4001802a1314006801b003e00044858987027e0514239861d0431009607b805880030054006801b094200040728041018a00b200dc00101ca0054006801b120a008a00dc00d0002039400cc91f0049000600a84c50012003406286791aba006439787351096210c37381a504b6126c000891f003600960e7800e8003010448289110001006e0068015018a1314004867900321cbc6ae873510861b9c12d81a50936006c01380250a35009e00486791096005400680cf123e025a00dc04112fa25fc6e485e30003027c0008064803300242a78683002a13140068041018a182c383885f10c2195c00d80270052128428e897d12fe37242f1809f00020064016c9fd00c500a648f800d003a003c01480198012210c00a800d018a19e46af80190936242c4c3851c8053073c0064027923e37bc004800d000a0054238808d004a003c07f81cf0a060d5c03f8433041e317420a401b8012210c0068041002a031448289111302027c00080190036128428e802588e6051200dc00d0082005406280090cf2) (ReplayFast.packedGroup 4 0xc14d400780020014007810915d611c42af84a7038225cc48588ff01ba001c47a87e50fd6360c31f8332800f007407f852c800b00240388009000e05140008007000615fc002886a800f001c23d800700021aac238800f0afe1a0c33780210abe145403a4007800e00344354007801a000c00781ff0afe1dbc341800b1752198400086ab000e248402a800f00b6052a005c57f001a000400886ab0d06003c3b7800303fe157c01080071242002c17182e7086609b41ab83b305d6211a008c683000602342618687001d00360068145001a000c2bf80050001003600781ff0afe1dbc341800d00021aac2bb801100ee19b42b18014802315fc001808d0986077c4e48909018d002e005800e801b15fc341800f0ede07fc00086ab0cde157c00a400b81fe046a001c017001a003c018801303fe15fc18a87e900061a0c43387bf13ce196435580008007003c00586b90002364450f834f069a00342bf8aeb00261fa418a8017006200442ae801f094e055c4b48973070212d43f1890b13b21f0449280e10f261e3442f82e3105a010c1da8473000610fa005c00d0afe2bac00780130fd20c5400b803100220064000886b0d721574028815712d224ec1c084b50fc637244c789d90f82365c3c6885f001620b40218473009a165c001805f0c2a)) (q (ReplayFast.packedGroup 3 0x23fc4c7881715d60424238800b0b32046c2ce861f05d61f9443c8d83108e10cc474400b800e000c07481a9030210c401e400980420004337855f000a01aa003c005175e001c002800309d6235a003c007000200340058008801b003400380c50002128c09f802501ee0ea40b981230c0208740698a2a8013031402084730011003600e8007018a010400084a3001a002c032812b1209002e0028003001500360078001000e128c05f80ea8013007c25384391a9d001e2bf800700020014001810909ae2bac2388d4f1276263c0048a7b0fd6167a003c0710afe00140078109000e11c43f4817e8017096c2124009800a) (q (ReplayFast.packedGroup 1 0x157c24f8473010225a449d896b00f61f8c4c78aeb102e227400181a9000a21e409a82468013003c07f8007000a000c2af8021001225a44b9893b0fc6) (ReplayFast.packedGroup 0 0x57f000e21ac0028baf0012003c0038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok485038 : (runProg 6 (evenMask 217) (s485038,get4 s485038 0) p485038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h35 h76 h106
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s485038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3090,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z3885,Z908,Z908⟩,⟨Z1592,Z5540,Z1592,Z1592⟩,(R u109 Z2410 109)⟩,⟨⟨Z295,Z3257,Z295,Z295⟩,⟨Z1129,Z4837,Z1129,Z1129⟩,⟨(R u99 Z1852 99),(R Z5733 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2575⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3372,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1330,(R Z5141 u106 106),Z1330,Z1330⟩,⟨Z2039,Z5865,Z2039,Z2039⟩,Z2807⟩,⟨⟨Z711,Z3691,Z711,Z711⟩,⟨Z1516,(R Z5366 u106 106),Z1516,Z1516⟩,Z2242,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u109 Z3141 109),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u20 Z1006 20),Z4752,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1610,Z5607,Z1610,Z1610⟩,Z2455⟩,⟨⟨Z324,Z3274,Z324,Z324⟩,⟨Z1174,Z4872,Z1174,Z1174⟩,⟨(R u34 Z1937 34),Z5757,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u76 Z486 76),Z3417,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u75 Z1377 75),Z5189,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2055,Z5888,Z2055,Z2055⟩,Z2833⟩,⟨⟨(R Z750 u11 11),Z3760,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1535,Z5416,Z1535,Z1535⟩,(R Z2268 u12 12),Z2987⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3193,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1022 84),Z4775,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1651,Z5643,Z1651,Z1651⟩,Z2482⟩,⟨⟨Z353,Z3291,Z353,Z353⟩,⟨Z1232,Z4897,Z1232,Z1232⟩,⟨(R Z1976 u98 98),Z5793,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2745⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3557,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨(R u84 Z1431 84),Z5263,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2071,Z2865⟩,⟨⟨Z785,Z3820,Z785,Z785⟩,⟨Z1555,Z5462,Z1555,Z1555⟩,(R u109 Z2313 109),Z3022⟩⟩,⟨⟨⟨Z268,Z3216,Z268,Z268⟩,⟨(R u85 Z1104 85),Z4809,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u99 Z1796 99),(R Z5691 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2511 113)⟩,⟨⟨Z389,Z3308,Z389,Z389⟩,⟨(R Z1287 u81 81),Z5094,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u99 Z2015 99),Z5828,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2777⟩,⟨⟨(R u109 Z654 109),Z3612,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u85 Z1481 85),Z5326,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2152,Z2889⟩,⟨⟨(R u76 Z810 76),Z3852,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1574,Z5498,Z1574,Z1574⟩,(R u45 Z2332 45),Z3050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3097,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z923 84),Z3889,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1596,(R Z5566 u106 106),Z1596,Z1596⟩,(R u109 Z2420 109)⟩,⟨⟨Z299,Z3261,Z299,Z299⟩,⟨(R u85 Z1158 85),Z4850,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R Z1870 u98 98),Z5742,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3378,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1336,Z5146,Z1336,Z1336⟩,⟨Z2043,Z5872,Z2043,Z2043⟩,Z2811⟩,⟨⟨Z715,Z3716,Z715,Z715⟩,⟨Z1521,Z5370,Z1521,Z1521⟩,Z2247,Z2958⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3150 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z4758,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1629,Z5628,Z1629,Z1629⟩,Z2467⟩,⟨⟨Z334,Z3278,Z334,Z334⟩,⟨(R u20 Z1200 20),Z4877,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1953,(R Z5770 u106 106),Z1953,Z1953⟩,Z2681⟩,⟨⟨(R Z510 u106 106),Z3467,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u75 Z1381 75),Z5209,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2059,Z2837⟩,⟨⟨(R u75 Z756 75),Z3767,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1541,Z5437,Z1541,Z1541⟩,Z2276,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1058 85),Z4784,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1655,Z5651,Z1655,Z1655⟩,Z2486⟩,⟨⟨Z368,Z3295,Z368,Z368⟩,⟨Z1257,Z4901,Z1257,Z1257⟩,⟨(R Z1999 u35 35),(R Z5801 u106 106),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z2754⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z3579,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,⟨(R u84 Z1438 84),Z5272,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2075,Z2874⟩,⟨⟨Z793,Z3824,Z793,Z793⟩,⟨Z1559,Z5469,Z1559,Z1559⟩,(R u109 Z2317 109),Z3026⟩⟩,⟨⟨⟨Z272,Z3233,Z272,Z272⟩,⟨(R u85 Z1108 85),(R Z4819 u106 106),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5713,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,Z2522⟩,⟨⟨Z394,Z3312,Z394,Z394⟩,⟨Z1295,Z5101,Z1295,Z1295⟩,⟨(R u99 Z2021 99),Z5833,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2783⟩,⟨⟨(R u109 Z664 109),Z3632,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u85 Z1488 85),Z5341,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2195,Z2893⟩,⟨⟨(R u76 Z815 76),Z3856,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1578,Z5504,Z1578,Z1578⟩,(R u109 Z2359 109),Z3055⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3102,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z967 84),Z4445,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1600,Z5580,Z1600,Z1600⟩,(R u109 Z2424 109)⟩,⟨⟨Z307,Z3265,Z307,Z307⟩,⟨Z1165,Z4857,Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z5746,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u65 Z452 65),Z3385,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨Z2047,Z5877,Z2047,Z2047⟩,Z2816⟩,⟨⟨Z720,Z3727,Z720,Z720⟩,⟨Z1525,Z5380,Z1525,Z1525⟩,Z2254,Z2969⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3171,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1014 84),Z4763,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1635,(R Z5635 u106 106),Z1635,Z1635⟩,Z2474⟩,⟨⟨Z341,Z3282,Z341,Z341⟩,⟨(R u84 Z1214 84),Z4882,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1965,Z5780,Z1965,Z1965⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3472,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R u75 Z1386 75),Z5218,(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2063,Z2842⟩,⟨⟨(R u75 Z761 75),Z3774,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1547,Z5451,Z1547,Z1547⟩,(R u76 Z2286 76),Z3002⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3202,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4795,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨(R u34 Z1723 34),Z5662,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u49 Z2492 49)⟩,⟨⟨Z380,Z3299,Z380,Z380⟩,⟨Z1262,Z5062,Z1262,Z1262⟩,⟨Z2006,Z5810,Z2006,Z2006⟩,Z2759⟩,⟨⟨(R u76 Z604 76),Z3602,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1453,(R Z5294 u106 106),Z1453,Z1453⟩,Z2080,Z2878⟩,⟨⟨(R Z800 u12 12),Z3830,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1564,Z5480,Z1564,Z1564⟩,(R u109 Z2323 109),Z3033⟩⟩,⟨⟨⟨Z284,Z3238,Z284,Z284⟩,⟨(R u85 Z1112 85),Z4825,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1818,Z5721,Z1818,Z1818⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z400,Z3316,Z400,Z400⟩,⟨Z1317,Z5121,Z1317,Z1317⟩,⟨Z2031,(R Z5847 u106 106),Z2031,Z2031⟩,Z2787⟩,⟨⟨Z683,Z3639,Z683,Z683⟩,⟨Z1500,Z5348,Z1500,Z1500⟩,(R u75 Z2219 75),(R u113 Z2921 113)⟩,⟨⟨Z819,Z3861,Z819,Z819⟩,⟨Z1582,(R Z5514 u106 106),Z1582,Z1582⟩,(R Z2381 u106 106),Z3077⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u45 Z3121 45),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u20 Z1002 20),(R Z4621 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1604,(R Z5601 u106 106),Z1604,Z1604⟩,Z2446⟩,⟨⟨Z320,Z3269,Z320,Z320⟩,⟨(R u85 Z1169 85),Z4864,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R Z1920 u97 97),Z5751,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z482 u12 12),Z3393,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1368,(R Z5175 u106 106),Z1368,Z1368⟩,⟨Z2051,Z5884,Z2051,Z2051⟩,Z2823⟩,⟨⟨Z724,Z3738,Z724,Z724⟩,⟨Z1530,Z5395,Z1530,Z1530⟩,(R Z2264 u12 12),Z2973⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3182,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1018 84),Z4767,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1641,Z5639,Z1641,Z1641⟩,Z2478⟩,⟨⟨(R Z348 u67 67),Z3286,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u84 Z1221 84),Z4893,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1972 u98 98),Z5785,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R u75 Z551 75),Z3512,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u84 Z1422 84),(R Z5228 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2067,Z2854⟩,⟨⟨(R u75 Z768 75),Z3814,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1551,(R Z5457 u106 106),Z1551,Z1551⟩,(R u45 Z2307 45),Z3009⟩⟩,⟨⟨⟨Z261,Z3207,Z261,Z261⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4803,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5676,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨Z384,Z3303,Z384,Z384⟩,⟨(R Z1282 u81 81),Z5077,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u99 Z2010 99),Z5815,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2770⟩,⟨⟨(R u45 Z634 45),Z3608,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1476,Z5316,Z1476,Z1476⟩,(R u109 Z2128 109),Z2883⟩,⟨⟨(R u76 Z804 76),Z3847,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1570,Z5487,Z1570,Z1570⟩,(R u109 Z2327 109),Z3046⟩⟩,⟨⟨⟨Z289,Z3246,Z289,Z289⟩,⟨Z1120,(R Z4831 u106 106),Z1120,Z1120⟩,⟨(R Z1843 u35 35),Z5727,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2553 113)⟩,⟨⟨Z404,Z3323,Z404,Z404⟩,⟨Z1322,(R Z5131 u106 106),Z1322,Z1322⟩,⟨Z2035,Z5854,Z2035,Z2035⟩,Z2796⟩,⟨⟨Z700,Z3686,Z700,Z700⟩,⟨Z1512,Z5358,Z1512,Z1512⟩,(R u99 (R u75 Z2230 75) 99),(R u113 Z2930 113)⟩,⟨⟨Z823,Z3875,Z823,Z823⟩,⟨Z1587,Z5528,Z1587,Z1587⟩,(R u45 Z2395 45),Z3081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3091,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),Z3886,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1593,Z5541,Z1593,Z1593⟩,(R u109 Z2411 109)⟩,⟨⟨Z296,Z3258,Z296,Z296⟩,⟨Z1139,(R Z4842 u106 106),Z1139,Z1139⟩,⟨(R u99 Z1853 99),(R Z5734 u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u65 Z437 65),Z3373,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1333,Z5142,Z1333,Z1333⟩,⟨Z2040,Z5867,Z2040,Z2040⟩,Z2808⟩,⟨⟨Z712,Z3692,Z712,Z712⟩,⟨Z1518,Z5367,Z1518,Z1518⟩,Z2243,Z2942⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3143 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z4753,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1616,(R Z5618 u106 106),Z1616,Z1616⟩,Z2456⟩,⟨⟨Z325,Z3275,Z325,Z325⟩,⟨Z1175,Z4873,Z1175,Z1175⟩,⟨Z1940,Z5760,Z1940,Z1940⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z496 76),Z3418,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1378,Z5191,Z1378,Z1378⟩,⟨Z2056,Z5889,Z2056,Z2056⟩,Z2834⟩,⟨⟨(R u75 Z751 75),Z3761,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1536,Z5417,Z1536,Z1536⟩,Z2273,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3195,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1051 85),Z4779,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1652,Z5644,Z1652,Z1652⟩,Z2483⟩,⟨⟨Z355,Z3292,Z355,Z355⟩,⟨Z1235,Z4898,Z1235,Z1235⟩,⟨Z1977,(R Z5798 u106 106),Z1977,Z1977⟩,Z2748⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3559,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5266,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2072,Z2868⟩,⟨⟨Z786,Z3821,Z786,Z786⟩,⟨Z1556,Z5463,Z1556,Z1556⟩,(R u109 Z2314 109),Z3023⟩⟩,⟨⟨⟨Z269,Z3218,Z269,Z269⟩,⟨(R u85 Z1105 85),Z4810,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u99 Z1797 99),Z5699,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2512 113)⟩,⟨⟨Z390,Z3309,Z390,Z390⟩,⟨Z1288,Z5096,Z1288,Z1288⟩,⟨(R u99 Z2016 99),Z5829,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2778⟩,⟨⟨(R u109 Z659 109),Z3613,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1482 85),Z5329,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u34 Z2156 34),Z2890⟩,⟨⟨Z811,Z3853,Z811,Z811⟩,⟨Z1575,Z5499,Z1575,Z1575⟩,(R u45 Z2333 45),Z3051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3099,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z924 84),Z3890,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1597,(R Z5567 u106 106),Z1597,Z1597⟩,(R u109 Z2421 109)⟩,⟨⟨Z300,Z3262,Z300,Z300⟩,⟨(R u85 Z1159 85),(R Z4852 u106 106),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,(R u113 Z2612 113)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3380,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1337,Z5147,Z1337,Z1337⟩,⟨Z2044,Z5873,Z2044,Z2044⟩,Z2812⟩,⟨⟨Z717,Z3724,Z717,Z717⟩,⟨Z1522,Z5371,Z1522,Z1522⟩,Z2248,Z2959⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3153,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),Z4759,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1630,(R Z5632 u106 106),Z1630,Z1630⟩,Z2469⟩,⟨⟨Z335,Z3279,Z335,Z335⟩,⟨(R u20 Z1201 20),Z4878,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1954,(R Z5773 u106 106),Z1954,Z1954⟩,(R u49 Z2682 49)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3469,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨Z1382,Z5210,Z1382,Z1382⟩,Z2060,Z2838⟩,⟨⟨(R u75 Z757 75),Z3769,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1542,Z5442,Z1542,Z1542⟩,(R u76 Z2277 76),(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3199,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1063 85),Z4788,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1656,(R Z5656 u106 106),Z1656,Z1656⟩,Z2487⟩,⟨⟨Z374,Z3296,Z374,Z374⟩,⟨Z1259,Z4902,Z1259,Z1259⟩,⟨Z2001,Z5803,Z2001,Z2001⟩,Z2755⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3598,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5273,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2077,Z2875⟩,⟨⟨Z797,Z3825,Z797,Z797⟩,⟨Z1561,Z5472,Z1561,Z1561⟩,(R u109 Z2319 109),Z3030⟩⟩,⟨⟨⟨Z273,Z3234,Z273,Z273⟩,⟨(R u85 Z1109 85),Z4820,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5716,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,(R u49 (R u34 Z2525 34) 49)⟩,⟨⟨Z395,Z3313,Z395,Z395⟩,⟨Z1298,Z5102,Z1298,Z1298⟩,⟨(R u99 Z2022 99),Z5834,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2784⟩,⟨⟨Z665,Z3633,Z665,Z665⟩,⟨(R u85 Z1490 85),Z5342,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R Z2212 u11 11),(R u49 Z2895 49)⟩,⟨⟨(R u76 Z816 76),Z3857,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1579,Z5505,Z1579,Z1579⟩,(R u109 Z2363 109),Z3058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),Z4509,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1601,Z5584,Z1601,Z1601⟩,Z2433⟩,⟨⟨Z308,Z3266,Z308,Z308⟩,⟨(R u85 Z1166 85),Z4858,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u109 Z1906 109),Z5748,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨Z1345,(R Z5165 u106 106),Z1345,Z1345⟩,⟨Z2048,Z5879,Z2048,Z2048⟩,Z2817⟩,⟨⟨Z721,Z3729,Z721,Z721⟩,⟨Z1526,Z5381,Z1526,Z1526⟩,Z2256,Z2970⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3173,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1015 84),Z4764,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1636,(R Z5636 u106 106),Z1636,Z1636⟩,Z2475⟩,⟨⟨Z342,Z3283,Z342,Z342⟩,⟨(R u84 Z1215 84),(R Z4885 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1966,Z5781,Z1966,Z1966⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3473,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R u75 Z1387 75),Z5219,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2064,Z2843⟩,⟨⟨(R u75 Z762 75),Z3810,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1548,Z5453,Z1548,Z1548⟩,(R u76 Z2287 76),Z3003⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3203,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4797,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨(R u34 Z1724 34),Z5667,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u49 Z2495 49)⟩,⟨⟨Z381,Z3300,Z381,Z381⟩,⟨Z1273,Z5064,Z1273,Z1273⟩,⟨Z2007,Z5811,Z2007,Z2007⟩,Z2762⟩,⟨⟨(R u76 Z609 76),Z3603,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1454,Z5308,Z1454,Z1454⟩,Z2081,Z2880⟩,⟨⟨Z801,Z3842,Z801,Z801⟩,⟨Z1565,(R Z5481 u106 106),Z1565,Z1565⟩,(R u109 Z2324 109),Z3037⟩⟩,⟨⟨⟨Z285,Z3239,Z285,Z285⟩,⟨Z1117,Z4826,Z1117,Z1117⟩,⟨(R u34 Z1829 34),Z5722,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u49 (R u34 Z2532 34) 49)⟩,⟨⟨Z401,Z3318,Z401,Z401⟩,⟨Z1318,Z5123,Z1318,Z1318⟩,⟨Z2032,(R Z5848 u106 106),Z2032,Z2032⟩,Z2789⟩,⟨⟨Z685,Z3641,Z685,Z685⟩,⟨Z1509,Z5351,Z1509,Z1509⟩,(R u99 Z2220 99),(R u113 Z2924 113)⟩,⟨⟨(R u76 Z820 76),Z3866,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1583,Z5515,Z1583,Z1583⟩,(R u45 Z2383 45),Z3078⟩⟩⟩,⟨⟨⟨⟨Z35,(R u109 Z3134 109),Z35,Z35⟩,⟨(R u20 Z1003 20),(R Z4669 u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1605,Z5602,Z1605,Z1605⟩,Z2452⟩,⟨⟨Z321,Z3270,Z321,Z321⟩,⟨(R u85 Z1170 85),(R Z4869 u106 106),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z483 u12 12),Z3395,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u75 Z1370 75),(R Z5177 u106 106),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2052,Z5885,Z2052,Z2052⟩,Z2827⟩,⟨⟨Z732,Z3756,Z732,Z732⟩,⟨Z1531,Z5411,Z1531,Z1531⟩,(R Z2265 u12 12),Z2979⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3186,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1019 84),Z4769,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1642,Z5640,Z1642,Z1642⟩,Z2479⟩,⟨⟨(R Z349 u67 67),Z3287,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u84 Z1225 84),Z4894,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1973 u98 98),Z5787,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u75 Z557 75),Z3528,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u84 Z1425 84),Z5235,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2068,Z2861⟩,⟨⟨Z774,Z3816,Z774,Z774⟩,⟨Z1552,Z5459,Z1552,Z1552⟩,(R u45 Z2309 45),Z3018⟩⟩,⟨⟨⟨Z262,Z3208,Z262,Z262⟩,⟨Z1076,Z4804,Z1076,Z1076⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5683,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2506 113)⟩,⟨⟨Z386,Z3304,Z386,Z386⟩,⟨(R Z1283 u81 81),Z5087,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2011,Z5816,Z2011,Z2011⟩,Z2772⟩,⟨⟨(R u109 Z648 109),Z3609,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u85 Z1478 85),Z5318,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R (R Z2133 u97 97) u106 106),Z2886⟩,⟨⟨Z807,Z3848,Z807,Z807⟩,⟨Z1571,(R Z5490 u106 106),Z1571,Z1571⟩,(R u109 Z2328 109),Z3047⟩⟩,⟨⟨⟨Z291,Z3247,Z291,Z291⟩,⟨Z1121,Z4832,Z1121,Z1121⟩,⟨(R u99 Z1849 99),Z5728,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2555 113)⟩,⟨⟨Z405,Z3324,Z405,Z405⟩,⟨Z1323,Z5137,Z1323,Z1323⟩,⟨Z2036,Z5856,Z2036,Z2036⟩,Z2797⟩,⟨⟨Z702,Z3688,Z702,Z702⟩,⟨Z1513,Z5363,Z1513,Z1513⟩,(R u99 Z2232 99),(R u113 Z2933 113)⟩,⟨⟨Z827,Z3880,Z827,Z827⟩,⟨Z1588,Z5530,Z1588,Z1588⟩,(R u45 Z2396 45),Z3084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3092,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z921 84),Z3887,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1594,Z5562,Z1594,Z1594⟩,(R u109 Z2412 109)⟩,⟨⟨Z297,Z3259,Z297,Z297⟩,⟨Z1149,Z4844,Z1149,Z1149⟩,⟨Z1861,(R Z5735 u106 106),Z1861,Z1861⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z440 65),Z3375,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1334,Z5143,Z1334,Z1334⟩,⟨Z2041,Z5870,Z2041,Z2041⟩,Z2809⟩,⟨⟨Z713,Z3694,Z713,Z713⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,Z2244,Z2946⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3145 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z4755,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1618,Z5619,Z1618,Z1618⟩,Z2459⟩,⟨⟨Z326,Z3276,Z326,Z326⟩,⟨Z1180,Z4875,Z1180,Z1180⟩,⟨(R u34 Z1942 34),(R Z5761 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 Z497 76),Z3420,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u75 Z1379 75),Z5197,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2057,Z5890,Z2057,Z2057⟩,Z2835⟩,⟨⟨Z753,Z3763,Z753,Z753⟩,⟨Z1538,(R Z5424 u106 106),Z1538,Z1538⟩,Z2274,Z2994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3196,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1052 85),Z4780,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1653,Z5646,Z1653,Z1653⟩,Z2484⟩,⟨⟨Z357,Z3293,Z357,Z357⟩,⟨Z1236,Z4899,Z1236,Z1236⟩,⟨Z1987,(R Z5799 u106 106),Z1987,Z1987⟩,Z2749⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3560,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨(R u84 Z1435 84),Z5267,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2073,Z2869⟩,⟨⟨Z791,Z3822,Z791,Z791⟩,⟨Z1557,Z5464,Z1557,Z1557⟩,(R u109 Z2315 109),Z3024⟩⟩,⟨⟨⟨Z270,Z3220,Z270,Z270⟩,⟨(R u85 Z1106 85),Z4811,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u99 Z1808 99),Z5706,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z392,Z3310,Z392,Z392⟩,⟨Z1293,Z5097,Z1293,Z1293⟩,⟨Z2019,Z5831,Z2019,Z2019⟩,Z2781⟩,⟨⟨(R u109 Z660 109),Z3614,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1484 85),Z5330,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2189,Z2891⟩,⟨⟨Z812,Z3854,Z812,Z812⟩,⟨Z1576,Z5500,Z1576,Z1576⟩,(R u109 Z2357 109),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z934 u81 81),Z4193,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1598,(R Z5568 u106 106),Z1598,Z1598⟩,(R u109 Z2422 109)⟩,⟨⟨Z305,Z3263,Z305,Z305⟩,⟨Z1163,Z4854,Z1163,Z1163⟩,⟨(R u45 Z1873 45),Z5744,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3382,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1338,Z5148,Z1338,Z1338⟩,⟨Z2045,Z5874,Z2045,Z2045⟩,Z2813⟩,⟨⟨Z718,Z3725,Z718,Z718⟩,⟨Z1523,Z5372,Z1523,Z1523⟩,Z2250,Z2967⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3158,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1012 84),Z4760,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1631,(R Z5633 u106 106),Z1631,Z1631⟩,Z2472⟩,⟨⟨Z336,Z3280,Z336,Z336⟩,⟨(R u84 Z1209 84),Z4879,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1960,Z5775,Z1960,Z1960⟩,(R u113 Z2708 113)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3470,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨(R u75 Z1383 75),Z5211,(R u75 Z1383 75),(R u75 Z1383 75)⟩,Z2061,Z2839⟩,⟨⟨Z758,Z3771,Z758,Z758⟩,⟨Z1544,Z5448,Z1544,Z1544⟩,(R u76 Z2278 76),(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3200,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1064 85),Z4789,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1657,Z5658,Z1657,Z1657⟩,(R u49 Z2490 49)⟩,⟨⟨Z377,Z3297,Z377,Z377⟩,⟨Z1260,Z4903,Z1260,Z1260⟩,⟨(R Z2003 u35 35),Z5807,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2756⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3599,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,Z2078,Z2876⟩,⟨⟨(R Z798 u12 12),Z3826,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1562,Z5477,Z1562,Z1562⟩,(R u109 Z2320 109),Z3031⟩⟩,⟨⟨⟨Z276,Z3235,Z276,Z276⟩,⟨(R u85 Z1110 85),Z4821,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5717,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z397,Z3314,Z397,Z397⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨Z2027,Z5836,Z2027,Z2027⟩,Z2785⟩,⟨⟨Z671,Z3635,Z671,Z671⟩,⟨(R u85 Z1491 85),Z5346,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R (R Z2215 u11 11) u35 35),(R u49 Z2902 49)⟩,⟨⟨Z817,Z3858,Z817,Z817⟩,⟨Z1580,Z5507,Z1580,Z1580⟩,(R u109 Z2364 109),Z3064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z4605,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1602,Z5585,Z1602,Z1602⟩,Z2435⟩,⟨⟨Z309,Z3267,Z309,Z309⟩,⟨(R u85 Z1167 85),Z4859,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u109 Z1911 109),Z5749,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u20 Z2646 20)⟩,⟨⟨(R Z480 u12 12),Z3388,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1354,Z5168,Z1354,Z1354⟩,⟨Z2049,Z5880,Z2049,Z2049⟩,Z2821⟩,⟨⟨Z722,Z3730,Z722,Z722⟩,⟨Z1528,Z5386,Z1528,Z1528⟩,Z2259,Z2971⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3176,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z4765,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1639,(R Z5637 u106 106),Z1639,Z1639⟩,Z2476⟩,⟨⟨Z346,Z3284,Z346,Z346⟩,⟨(R u84 Z1219 84),(R Z4886 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1970,Z5782,Z1970,Z1970⟩,(R u113 Z2718 113)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3475,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,Z2065,Z2848⟩,⟨⟨Z764,Z3811,Z764,Z764⟩,⟨Z1549,Z5454,Z1549,Z1549⟩,(R u76 Z2288 76),Z3005⟩⟩,⟨⟨⟨Z247,Z3205,Z247,Z247⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4798,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5673 u106 106),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u49 Z2496 49)⟩,⟨⟨Z382,Z3301,Z382,Z382⟩,⟨Z1274,Z5072,Z1274,Z1274⟩,⟨(R u99 Z2008 99),Z5812,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2763⟩,⟨⟨(R u76 Z617 76),Z3604,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1474,Z5309,Z1474,Z1474⟩,Z2082,Z2881⟩,⟨⟨(R Z802 u12 12),Z3843,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1566,Z5483,Z1566,Z1566⟩,(R u109 Z2325 109),Z3042⟩⟩,⟨⟨⟨Z286,Z3242,Z286,Z286⟩,⟨Z1118,Z4829,Z1118,Z1118⟩,⟨(R u34 Z1831 34),Z5723,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u113 Z2549 113)⟩,⟨⟨Z402,Z3320,Z402,Z402⟩,⟨Z1320,Z5126,Z1320,Z1320⟩,⟨Z2033,(R Z5849 u106 106),Z2033,Z2033⟩,Z2792⟩,⟨⟨Z688,Z3654,Z688,Z688⟩,⟨Z1510,Z5352,Z1510,Z1510⟩,(R u99 Z2223 99),(R u113 Z2927 113)⟩,⟨⟨(R u76 Z821 76),Z3868,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1584,Z5523,Z1584,Z1584⟩,(R u45 Z2384 45),Z3079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u109 Z3137 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1004 20),Z4717,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,Z2453⟩,⟨⟨Z322,Z3272,Z322,Z322⟩,⟨(R u85 Z1171 85),Z4870,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u34 Z1931 34),(R Z5754 u106 106),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u84 Z2664 84)⟩,⟨⟨Z484,Z3412,Z484,Z484⟩,⟨Z1371,Z5182,Z1371,Z1371⟩,⟨Z2053,Z5886,Z2053,Z2053⟩,Z2830⟩,⟨⟨(R Z746 u11 11),Z3758,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1532,Z5413,Z1532,Z1532⟩,(R Z2266 u12 12),Z2983⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3188,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1020 84),Z4771,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1646,Z5641,Z1646,Z1646⟩,Z2480⟩,⟨⟨(R Z351 u67 67),Z3288,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u84 Z1226 84),Z4895,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1974,Z5791,Z1974,Z1974⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3553,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5241,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2069,Z2862⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,(R u45 Z2311 45),Z3020⟩⟩,⟨⟨⟨Z263,Z3210,Z263,Z263⟩,⟨Z1096,Z4805,Z1096,Z1096⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5688 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2507 113)⟩,⟨⟨Z387,Z3306,Z387,Z387⟩,⟨(R Z1285 u81 81),Z5091,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2012,(R Z5819 u106 106),Z2012,Z2012⟩,Z2774⟩,⟨⟨(R u109 Z651 109),Z3610,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1479,Z5319,Z1479,Z1479⟩,(R u34 Z2150 34),Z2887⟩,⟨⟨(R u76 Z808 76),Z3849,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1572,(R Z5492 u106 106),Z1572,Z1572⟩,(R u45 Z2330 45),Z3048⟩⟩,⟨⟨⟨Z292,Z3250,Z292,Z292⟩,⟨Z1122,Z4833,Z1122,Z1122⟩,⟨(R u99 Z1850 99),Z5730,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2557 113)⟩,⟨⟨Z406,Z3326,Z406,Z406⟩,⟨Z1324,Z5138,Z1324,Z1324⟩,⟨Z2037,Z5859,Z2037,Z2037⟩,Z2801⟩,⟨⟨Z708,Z3689,Z708,Z708⟩,⟨Z1514,Z5364,Z1514,Z1514⟩,(R u99 (R u75 Z2233 75) 99),(R u113 Z2934 113)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3881,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z5535 u106 106),Z1589,Z1589⟩,(R u45 Z2397 45),Z3085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3094,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z922 84),Z3888,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1595,Z5563,Z1595,Z1595⟩,(R u109 Z2419 109)⟩,⟨⟨Z298,Z3260,Z298,Z298⟩,⟨(R u85 Z1157 85),Z4849,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1862,(R Z5737 u106 106),Z1862,Z1862⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z441 65),Z3376,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5144,Z1335,Z1335⟩,⟨Z2042,Z5871,Z2042,Z2042⟩,Z2810⟩,⟨⟨Z714,Z3696,Z714,Z714⟩,⟨Z1520,Z5369,Z1520,Z1520⟩,Z2245,Z2950⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3147 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1009 84),Z4757,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1622,Z5621,Z1622,Z1622⟩,Z2466⟩,⟨⟨Z330,Z3277,Z330,Z330⟩,⟨(R u20 Z1194 20),(R Z4876 u106 106),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u34 Z1943 34),Z5763,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 Z499 76),Z3460,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1380,Z5207,Z1380,Z1380⟩,Z2058,Z2836⟩,⟨⟨(R u75 Z755 75),Z3765,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1539,Z5430,Z1539,Z1539⟩,(R u76 Z2275 76),(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3197,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1057 85),Z4781,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1654,Z5648,Z1654,Z1654⟩,Z2485⟩,⟨⟨Z362,Z3294,Z362,Z362⟩,⟨Z1256,Z4900,Z1256,Z1256⟩,⟨(R Z1998 u35 35),(R Z5800 u106 106),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2750⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z3561,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5268,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2074,Z2870⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,⟨Z1558,Z5468,Z1558,Z1558⟩,(R u109 Z2316 109),Z3025⟩⟩,⟨⟨⟨Z271,Z3229,Z271,Z271⟩,⟨(R u85 Z1107 85),Z4812,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5712,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z393,Z3311,Z393,Z393⟩,⟨Z1294,Z5099,Z1294,Z1294⟩,⟨(R u99 Z2020 99),Z5832,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2782⟩,⟨⟨(R u109 Z663 109),Z3620,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u85 Z1487 85),Z5335,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2192,Z2892⟩,⟨⟨(R u76 Z814 76),Z3855,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1577,Z5502,Z1577,Z1577⟩,(R u109 Z2358 109),Z3053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3101,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z941 20),Z4269,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1599,(R Z5571 u106 106),Z1599,Z1599⟩,(R u109 Z2423 109)⟩,⟨⟨Z306,Z3264,Z306,Z306⟩,⟨Z1164,Z4855,Z1164,Z1164⟩,⟨(R u109 Z1899 109),Z5745,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z449 65),Z3384,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1340,Z5161,Z1340,Z1340⟩,⟨Z2046,Z5875,Z2046,Z2046⟩,Z2815⟩,⟨⟨Z719,Z3726,Z719,Z719⟩,⟨Z1524,Z5377,Z1524,Z1524⟩,Z2253,Z2968⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3169,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1013 84),(R Z4761 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1633,(R Z5634 u106 106),Z1633,Z1633⟩,Z2473⟩,⟨⟨Z340,Z3281,Z340,Z340⟩,⟨(R u84 Z1213 84),Z4880,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1964,Z5779,Z1964,Z1964⟩,(R u113 Z2712 113)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3471,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R u75 Z1384 75),Z5217,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2062,Z2840⟩,⟨⟨Z759,Z3773,Z759,Z759⟩,⟨Z1545,Z5449,Z1545,Z1545⟩,Z2285,Z2999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3201,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1069 85),Z4790,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1658,Z5661,Z1658,Z1658⟩,(R u49 Z2491 49)⟩,⟨⟨Z379,Z3298,Z379,Z379⟩,⟨Z1261,Z5058,Z1261,Z1261⟩,⟨(R u99 Z2004 99),Z5808,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2757⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z3601,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨Z1448,Z5289,Z1448,Z1448⟩,Z2079,Z2877⟩,⟨⟨(R Z799 u12 12),Z3829,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1563,Z5479,Z1563,Z1563⟩,(R u109 Z2321 109),Z3032⟩⟩,⟨⟨⟨Z277,Z3236,Z277,Z277⟩,⟨(R u85 Z1111 85),Z4822,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5720,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z399,Z3315,Z399,Z399⟩,⟨Z1315,(R Z5120 u106 106),Z1315,Z1315⟩,⟨Z2030,(R Z5842 u106 106),Z2030,Z2030⟩,Z2786⟩,⟨⟨Z682,Z3637,Z682,Z682⟩,⟨Z1496,Z5347,Z1496,Z1496⟩,(R u99 Z2217 99),(R u49 Z2908 49)⟩,⟨⟨Z818,Z3860,Z818,Z818⟩,⟨Z1581,Z5508,Z1581,Z1581⟩,(R u109 Z2365 109),Z3073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3108 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),Z4609,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1603,Z5593,Z1603,Z1603⟩,Z2440⟩,⟨⟨Z310,Z3268,Z310,Z310⟩,⟨(R u85 Z1168 85),Z4863,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u109 Z1912 109),Z5750,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u20 Z2648 20)⟩,⟨⟨(R Z481 u12 12),Z3390,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1366 u11 11),Z5171,(R Z1366 u11 11),(R Z1366 u11 11)⟩,⟨Z2050,Z5881,Z2050,Z2050⟩,Z2822⟩,⟨⟨Z723,Z3732,Z723,Z723⟩,⟨Z1529,Z5389,Z1529,Z1529⟩,Z2263,Z2972⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3179,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),Z4766,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1640,Z5638,Z1640,Z1640⟩,Z2477⟩,⟨⟨(R Z347 u67 67),Z3285,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u84 Z1220 84),Z4889,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1971 u98 98),Z5784,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u75 Z550 75),Z3495,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u20 Z1403 20),Z5221,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2066,Z2849⟩,⟨⟨(R u75 Z767 75),Z3813,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1550,Z5455,Z1550,Z1550⟩,(R Z2289 u106 106),Z3006⟩⟩,⟨⟨⟨Z259,Z3206,Z259,Z259⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4802,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5675,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u49 Z2499 49)⟩,⟨⟨Z383,Z3302,Z383,Z383⟩,⟨Z1277,Z5074,Z1277,Z1277⟩,⟨(R u99 Z2009 99),Z5813,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2768⟩,⟨⟨(R u45 Z622 45),Z3606,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u85 Z1475 85),Z5311,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u45 Z2084 45),Z2882⟩,⟨⟨(R Z803 u12 12),Z3845,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1569,Z5485,Z1569,Z1569⟩,(R u109 Z2326 109),Z3044⟩⟩,⟨⟨⟨Z288,Z3244,Z288,Z288⟩,⟨Z1119,Z4830,Z1119,Z1119⟩,⟨(R u34 Z1832 34),Z5724,(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u113 Z2550 113)⟩,⟨⟨Z403,Z3321,Z403,Z403⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨Z2034,(R Z5851 u106 106),Z2034,Z2034⟩,Z2795⟩,⟨⟨Z699,Z3680,Z699,Z699⟩,⟨Z1511,(R Z5356 u106 106),Z1511,Z1511⟩,(R u99 (R u75 Z2224 75) 99),(R u113 Z2928 113)⟩,⟨⟨(R u76 Z822 76),Z3874,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1585,(R Z5525 u106 106),Z1585,Z1585⟩,(R u45 Z2394 45),Z3080⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u109 Z3139 109),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u20 Z1005 20),Z4751,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1609,Z5606,Z1609,Z1609⟩,Z2454⟩,⟨⟨Z323,Z3273,Z323,Z323⟩,⟨Z1173,Z4871,Z1173,Z1173⟩,⟨(R u34 Z1936 34),Z5756,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z485 u12 12),Z3415,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u75 Z1373 75),Z5183,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2054,Z5887,Z2054,Z2054⟩,Z2831⟩,⟨⟨Z748,Z3759,Z748,Z748⟩,⟨Z1533,Z5414,Z1533,Z1533⟩,(R Z2267 u12 12),Z2985⟩⟩,⟨⟨⟨Z194,Z3189,Z194,Z194⟩,⟨(R u84 Z1021 84),Z4773,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1648,Z5642,Z1648,Z1648⟩,Z2481⟩,⟨⟨(R Z352 u67 67),Z3289,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u84 Z1227 84),Z4896,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1975 u98 98),Z5792,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2734⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3555,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨(R u84 Z1429 84),Z5243,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2070,Z2864⟩,⟨⟨Z781,Z3818,Z781,Z781⟩,⟨Z1554,Z5461,Z1554,Z1554⟩,(R u45 Z2312 45),Z3021⟩⟩,⟨⟨⟨Z267,Z3211,Z267,Z267⟩,⟨(R Z1099 u21 21),Z4808,(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨(R u34 Z1738 34),(R Z5689 u106 106),(R u34 Z1738 34),(R u34 Z1738 34)⟩,(R u113 Z2508 113)⟩,⟨⟨Z388,Z3307,Z388,Z388⟩,⟨(R Z1286 u81 81),Z5092,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2013,(R Z5820 u106 106),Z2013,Z2013⟩,Z2776⟩,⟨⟨(R u109 Z653 109),Z3611,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1480,Z5325,Z1480,Z1480⟩,(R u34 Z2151 34),Z2888⟩,⟨⟨(R u76 Z809 76),Z3850,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1573,(R Z5493 u106 106),Z1573,Z1573⟩,(R u45 Z2331 45),Z3049⟩⟩,⟨⟨⟨Z294,Z3255,Z294,Z294⟩,⟨Z1128,Z4834,Z1128,Z1128⟩,⟨(R u99 Z1851 99),Z5731,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2574 u98 98)⟩,⟨⟨(R u1 Z414 1),Z3328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,Z5140,Z1326,Z1326⟩,⟨Z2038,Z5863,Z2038,Z2038⟩,Z2804⟩,⟨⟨Z709,Z3690,Z709,Z709⟩,⟨Z1515,Z5365,Z1515,Z1515⟩,(R u99 (R u75 Z2235 75) 99),(R u113 Z2937 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3882,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,Z5537,Z1591,Z1591⟩,(R u109 Z2409 109),Z3089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p485038 ok485038)
