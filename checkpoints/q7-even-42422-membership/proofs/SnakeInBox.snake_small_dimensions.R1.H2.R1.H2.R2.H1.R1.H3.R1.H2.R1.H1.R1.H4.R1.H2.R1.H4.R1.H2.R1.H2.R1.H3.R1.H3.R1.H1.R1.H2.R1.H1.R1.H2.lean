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
private def s486340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104933028069) (lf 57349) (lf 57349)) (node (lf 12819095695) (lf 3359063) (lf 12819095695) (lf 12819095695)) (node (lf 139100905906333) (lf 7084324430306089467934) (lf 139100905906333) (lf 139100905906333)) (node (lf 2056413) (lf 9371909869724328706120) (lf 2056413) (lf 2056413))) (node (node (lf 42334217707533) (lf 9445854497302812229816) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772115117) (lf 918841536836894748) (lf 15772115117) (lf 15772115117)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 9372081028500401651824) (lf 876645) (lf 876645))) (node (node (lf 18143082831885) (lf 70927023841393) (lf 18143082831885) (lf 18143082831885)) (node (lf 63225475784723) (lf 702640712344371216) (lf 63225475784723) (lf 63225475784723)) (node (lf 121510062301325) (lf 7379535397975390371892) (lf 121510062301325) (lf 121510062301325)) (lf 62129722712141)) (node (node (lf 14429905031) (lf 3326221) (lf 14429905031) (lf 14429905031)) (node (lf 16711622839) (lf 9150512881256066826256) (lf 16711622839) (lf 16711622839)) (node (lf 123709085556937) (lf 9372026955618059157562) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762365821102))) (node (node (node (lf 1204359) (lf 113039213253971786519593046) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209168) (lf 3309923) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956079) (lf 9297996769550045495326) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369885) (lf 8855401037858544992332) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 68727329366077) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 1144009971319816227) (lf 12684992677) (lf 12684992677)) (node (lf 6778691657) (lf 9150593961442522431532) (lf 6778691657) (lf 6778691657)) (lf 1925315)) (node (node (lf 114908697043081) (lf 70926621089857) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376486105234) (lf 6862963493724590800912) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 114912858300559) (lf 1008905279020630068) (lf 114912858300559) (lf 114912858300559)) (lf 139104127639757)) (node (node (lf 972878685320413320) (lf 3359007) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16845873339) (lf 9297870667660967264284) (lf 16845873339) (lf 16845873339)) (node (lf 5839167571) (lf 8265069192104676802624) (lf 5839167571) (lf 5839167571)) (lf 132507192074449))) (node (node (node (lf 1105927) (lf 140204310192311) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 3457393) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608588390430) (lf 8855355976573503766558) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967038159) (lf 9150548944137946316878) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603766799) (lf 9445872513900345000124) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702671) (lf 1116999922857476160) (lf 11879702671) (lf 11879702671)) (node (lf 1468229559387750406) (lf 9371810776238875213870) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 974951)) (node (node (lf 12013707411) (lf 141304224751857) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 810727103401459728) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523155985) (lf 9371810780636921724982) (lf 44535523155985) (lf 44535523155985)) (lf 69826572574799)) (node (node (lf 88521223397517) (lf 3195197) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977629) (lf 7379562406379015110684) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577716439) (lf 9150593972437638709312) (lf 16577716439) (lf 16577716439)) (lf 9445818463007429755056))) (node (node (node (lf 1812045835) (lf 136905775554793) (lf 1812045835) (lf 1812045835)) (node (lf 1515687) (lf 3424633) (lf 1515687) (lf 1515687)) (node (lf 7084410014100092207262) (lf 7527055302971760164908) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709890961617) (lf 1117024657037197396) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 113809185431687) (lf 141304358887647) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460911) (lf 1135019269370642508) (lf 12953460911) (lf 12953460911)) (node (lf 13893214411) (lf 9150512897748741242926) (lf 13893214411) (lf 13893214411)) (lf 16175145161)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819308727) (lf 9371810759746200797200) (lf 12819308727) (lf 12819308727)) (node (lf 101553901350691461298487368) (lf 8855301948771138011194) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 140203907735783)) (node (node (lf 8117414155484147122316) (lf 3293509) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 9371846795140289593372) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709622509769) (lf 9371864833728054919240) (lf 123709622509769) (lf 123709622509769)) (lf 2007157)))) (node (node (node (node (lf 90119) (lf 9298276040563618513076) (lf 90119) (lf 90119)) (node (lf 35736342749213) (lf 3227993) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 7084333437505344225310) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1826971) (lf 9371954905720602493000) (lf 1826971) (lf 1826971))) (node (node (lf 81000833945388945089052676) (lf 16980599027) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266259734666) (lf 1080971123422527516) (lf 102266259734666) (lf 102266259734666)) (node (lf 141300197695649) (lf 9371810775139363586092) (lf 141300197695649) (lf 141300197695649)) (node (lf 843811) (lf 1212436) (lf 843811) (lf 843811))) (node (node (lf 82209907429036952849072140) (lf 70927023808609) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 63225878437907) (lf 9297861653864642740240) (lf 63225878437907) (lf 63225878437907)) (node (lf 990906280989769868) (lf 9298023803242437673012) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727060930637)) (node (node (lf 1515669) (lf 3260687) (lf 1515669) (lf 1515669)) (node (lf 1581241) (lf 8855446040869469945872) (lf 1581241) (lf 1581241)) (node (lf 123709085556881) (lf 900825484228100160) (lf 123709085556881) (lf 123709085556881)) (lf 70926084202605))) (node (node (node (lf 1597587) (lf 113039213253971785714155574) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 3244397) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705591) (lf 8265006123018195828766) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 9150593979034708475980) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 139105067245757) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906349229) (lf 107214463991860) (lf 15906349229) (lf 15906349229)) (node (lf 1459212463857270788) (lf 9372062976718496792620) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 7852630117)) (node (node (lf 114909770817673) (lf 116061638510497148659564608) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524299827) (lf 9297933711458680799248) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717199) (lf 8855446060660679245876) (lf 131405532717199) (lf 131405532717199)) (lf 132507057627309)) (node (node (lf 10537361547) (lf 3277089) (lf 10537361547) (lf 10537361547)) (node (lf 12819325083) (lf 9297933718055750565916) (lf 12819325083) (lf 12819325083)) (node (lf 5973385237) (lf 9371873836529263165504) (lf 5973385237) (lf 5973385237)) (lf 141303419347177))) (node (node (node (lf 1171591) (lf 9150697582724241866934) (lf 1171591) (lf 1171591)) (node (lf 11611185285) (lf 3195253) (lf 11611185285) (lf 11611185285)) (node (lf 140200686117051) (lf 8265069173412979130398) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 9298167932724164952142) (lf 17114587295) (lf 17114587295))) (node (node (lf 43432789794827) (lf 2089087) (lf 43432789794827) (lf 43432789794827)) (node (lf 11745419407) (lf 918844288233209928) (lf 11745419407) (lf 11745419407)) (node (lf 729161) (lf 8265042160611307880494) (lf 729161) (lf 729161)) (lf 16040911015)) (node (node (lf 1728659) (lf 141304224555201) (lf 1728659) (lf 1728659)) (node (lf 134702859460757) (lf 7600878292670588829712) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412305) (lf 8265069186607118663734) (lf 53331750412305) (lf 53331750412305)) (lf 61030076637231)) (node (node (lf 103914654638229) (lf 3326269) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 7896071240443822080028) (lf 68723839311901) (lf 68723839311901)) (node (lf 48934106603593) (lf 9298239982621621616704) (lf 48934106603593) (lf 48934106603593)) (lf 7986896947))) (node (node (node (lf 1155211) (lf 141303956299993) (lf 1155211) (lf 1155211)) (node (lf 1515685) (lf 3416479) (lf 1515685) (lf 1515685)) (node (lf 9371810785588483047582) (lf 7084360466799689891884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474209) (lf 1144050653250650196) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 96217938911371) (lf 140204578889919) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 123158389325908) (lf 11879686289) (lf 11879686289)) (node (lf 13893197963) (lf 1144009971320127534) (lf 13893197963) (lf 13893197963)) (lf 7449976939)) (node (node (lf 810733704834072708) (lf 3260675) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322675) (lf 8265042144118633463824) (lf 135802505322675) (lf 135802505322675)) (node (lf 101553901350691461298454544) (lf 8265042167208377647162) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203907735727)) (node (node (lf 34636696870927) (lf 3227975) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 9298077833243826683932) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384969) (lf 8855365006862502707272) (lf 14564384969) (lf 14564384969)) (lf 68727329415253)))) (node (node (node (node (lf 286731) (lf 1135043461982748852) (lf 286731) (lf 286731)) (node (lf 35736342732817) (lf 3375457) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356244535) (lf 8264925058224903012382) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 7896134317226884448332) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017453136398098436) (lf 17114816747) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 128655344124042) (lf 918841536971112478) (lf 128655344124042) (lf 128655344124042)) (node (lf 9445602264933595545760) (lf 9298059827641410191404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 1556542) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015053) (lf 70927023611969) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319405306755432466) (lf 7084261372214724771856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1062970472298815628) (lf 900818887158333492) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 110016824881924623630630988)) (node (node (lf 1777825) (lf 3178773) (lf 1777825) (lf 1777825)) (node (lf 34638710399027) (lf 9298239956233342550032) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178546321) (lf 9371846814931498893376) (lf 132505178546321) (lf 132505178546321)) (lf 111225898279995991999184976))) (node (node (node (lf 106501) (lf 140204444672231) (lf 106501) (lf 106501)) (node (lf 10805813393) (lf 3162479) (lf 10805813393) (lf 10805813393)) (node (lf 34638307647519) (lf 7527172388865490616350) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510338127) (lf 9372026965513663807564) (lf 6510338127) (lf 6510338127))) (node (node (lf 7527046280383705464964) (lf 141304224719037) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1144016568389681187) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839118409) (lf 7379535394676855488558) (lf 5839118409) (lf 5839118409)) (lf 16443580645)) (node (node (lf 7674638247921714299016) (lf 141304359002337) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740181) (lf 7527055287578597376016) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071971074416656526) (lf 9372062981116543303732) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9298240007368016167116)) (node (node (lf 12550627475) (lf 3506477) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 6715425576528734748700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986683991) (lf 1116998268757901376) (lf 7986683991) (lf 7986683991)) (lf 132507057660081))) (node (node (node (lf 13490004103) (lf 70926621139061) (lf 13490004103) (lf 13490004103)) (node (lf 1026919682631049348) (lf 3342709) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200686117039) (lf 8855446048566051340318) (lf 140200686117039) (lf 140200686117039)) (node (lf 70925010280481) (lf 9372026966613175435342) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 81605370651179753903570950) (lf 69826975227967) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16040452239) (lf 963880284506996808) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013001) (lf 7600977388355065577518) (lf 119311039013001) (lf 119311039013001)) (lf 8121032777)) (node (node (lf 46732801187861) (lf 141303419248833) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 7600896307069098344464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 9371954895824997842998) (lf 44535388905489) (lf 44535388905489)) (lf 110621361578709332567834670)) (node (node (lf 103914386137229) (lf 3277119) (lf 103914386137229) (lf 103914386137229)) (node (lf 95507501207548606221221916) (lf 9298023790048298139676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332287332425) (lf 9372081002112122585152) (lf 53332287332425) (lf 53332287332425)) (lf 16846332147))) (node (node (node (lf 13624270987) (lf 141303956283625) (lf 13624270987) (lf 13624270987)) (node (lf 1450121) (lf 3211649) (lf 1450121) (lf 1450121)) (node (lf 70922862583869) (lf 7084369473998944649260) (lf 70922862583869) (lf 70922862583869)) (node (lf 141302345375905) (lf 9150666047623862812768) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 113811198828687) (lf 9445881521099734106334) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 1144046255204073507) (lf 16174686353) (lf 16174686353)) (node (lf 7315529805) (lf 9298167915131978907694) (lf 7315529805) (lf 7315529805)) (lf 1941739)) (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 12819292327) (lf 7600977371862391160848) (lf 12819292327) (lf 12819292327)) (node (lf 132505178595533) (lf 9371864826031473524794) (lf 132505178595533) (lf 132505178595533)) (lf 131407411798191)) (node (node (lf 105014166282395) (lf 3359055) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 9298086840443081441308) (lf 106115557138605) (lf 106115557138605)) (node (lf 16711950553) (lf 1008916274136907848) (lf 16711950553) (lf 16711950553)) (lf 112434676557187077582389332)))) (node (node (node (node (lf 1138821) (lf 69827109511255) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 3162467) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356211759) (lf 9371729702649489375262) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 1080976068271833164) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835723) (lf 2072701) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 878307492130979886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663171) (lf 8855355984270085161004) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1949806) (lf 1925351) (lf 1925351))) (node (node (lf 97317584773263) (lf 70926889525345) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213631667) (lf 8264852992934283558928) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 8855355988668131672116) (lf 61028331806735) (lf 61028331806735)) (lf 110016824868412175078228012)) (node (node (lf 14563844233) (lf 3293461) (lf 14563844233) (lf 14563844233)) (node (lf 12685107379) (lf 9372080975723843518480) (lf 12685107379) (lf 12685107379)) (node (lf 8855378520966094717072) (lf 9150503900445091135552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192107241))) (node (node (node (lf 10000375941) (lf 136905775440055) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 3285391) (lf 12953329809) (lf 12953329809)) (node (lf 96111964126363120197550110) (lf 8265042151815214858270) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321431) (lf 1080977167783460942) (lf 15101321431) (lf 15101321431))) (node (node (lf 1171471) (lf 139104664527037) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 107215269298240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6912925775) (lf 8265006131814288850990) (lf 6912925775) (lf 6912925775)) (lf 1099008067021611172)) (node (node (lf 1204243) (lf 141304358969537) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 9150368766067990708240) (lf 134702859460787) (lf 134702859460787)) (node (lf 1712209) (lf 7896071254737473241142) (lf 1712209) (lf 1712209)) (lf 9298226494919463764140)) (node (node (lf 33537319477269) (lf 3277107) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 9297969746852769595420) (lf 33539064504349) (lf 33539064504349)) (node (lf 135804653084887) (lf 8855401031261475225664) (lf 135804653084887) (lf 135804653084887)) (lf 9445818464107210014896))) (node (node (node (lf 13490069641) (lf 113643749955258445950943320) (lf 13490069641) (lf 13490069641)) (node (lf 466993) (lf 3252619) (lf 466993) (lf 466993)) (node (lf 105015642808479) (lf 9298239963929923944478) (lf 105015642808479) (lf 105015642808479)) (node (lf 123710025179345) (lf 1117010363385823316) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370723245044522893318) (lf 141304358985967) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127557845983368) (lf 9371864819434403758126) (lf 127557845983368) (lf 127557845983368)) (lf 16175145189)) (node (node (lf 10182981059645083369476) (lf 9482770506746634698944) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65425170161715) (lf 864770298930003984) (lf 65425170161715) (lf 65425170161715)) (node (lf 62128917192777) (lf 7379562422871689527354) (lf 62128917192777) (lf 62128917192777)) (lf 110621361574202983892762670)) (node (node (lf 6936696433977169445004) (lf 3178821) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714816837451367415836) (lf 900805693018800156) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12691792317210438565960) (lf 8265060189303468556360) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16577880275))) (node (node (node (lf 24740957888523) (lf 141303956185305) (lf 24740957888523) (lf 24740957888523)) (node (lf 1908873) (lf 918841536031588368) (lf 1908873) (lf 1908873)) (node (lf 106115691421857) (lf 7527136367765052981292) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 9372063005305799114848) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7600842271574581174410) (lf 9445881518900173848766) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 30240126951443) (lf 7084252365015470014480) (lf 30240126951443) (lf 30240126951443)) (node (lf 130306155323595) (lf 9298276001523035996206) (lf 130306155323595) (lf 130306155323595)) (lf 2056427)) (node (node (lf 1761415) (lf 3195149) (lf 1761415) (lf 1761415)) (node (lf 8120639543) (lf 9298077826646756917264) (lf 8120639543) (lf 8120639543)) (node (lf 114912858284177) (lf 1116994970223018042) (lf 114912858284177) (lf 114912858284177)) (lf 140203773255855)) (node (node (lf 105014166282383) (lf 3244369) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472861) (lf 1144000075715477532) (lf 139101174472861) (lf 139101174472861)) (node (lf 104576584825608356753915930) (lf 1144024264971288648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 112434676543674628493180980))))) (node (node (node (node (node (lf 90117) (lf 139104933028021) (lf 90117) (lf 90117)) (node (lf 14966579343) (lf 3408215) (lf 14966579343) (lf 14966579343)) (node (lf 7084401006900703232156) (lf 9297933719155262193694) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1810587) (lf 8855446071655795523656) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888517) (lf 9445854497302006923448) (lf 24740957888517) (lf 24740957888517)) (node (lf 12550791307) (lf 927827290380066844) (lf 12550791307) (lf 12550791307)) (node (lf 106115557105825) (lf 8855301941074556616748) (lf 106115557105825) (lf 106115557105825)) (node (lf 942181) (lf 9372081032898448162936) (lf 942181) (lf 942181))) (node (node (lf 44531361898509) (lf 70927023841377) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284424723) (lf 8264843985735028801552) (lf 32439284424723) (lf 32439284424723)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (lf 68726792478797)) (node (node (lf 963870386419810438) (lf 3162383) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12953526453) (lf 9298086833846011674640) (lf 12953526453) (lf 12953526453)) (node (lf 132505178579145) (lf 9372062984415078187066) (lf 132505178579145) (lf 132505178579145)) (lf 9372026984762097385646))) (node (node (node (lf 1597575) (lf 113039213253971786519593014) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 3342691) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 9298122895628379537484) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479126669) (lf 141304224768245) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 878307492533633076) (lf 11611185293) (lf 11611185293)) (node (lf 6778691661) (lf 9371954890327439704108) (lf 6778691661) (lf 6778691661)) (lf 1990851)) (node (node (lf 97317584773261) (lf 70926620958785) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376620322962) (lf 7084324422609508073488) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131406606508239) (lf 1080962874132299828) (lf 131406606508239) (lf 131406606508239)) (lf 139104127639725)) (node (node (lf 3959676955) (lf 3178785) (lf 3959676955) (lf 3959676955)) (node (lf 12819325107) (lf 9371657643955939688476) (lf 12819325107) (lf 12819325107)) (node (lf 16309215443) (lf 8855365002464456196160) (lf 16309215443) (lf 16309215443)) (lf 141303419363537))) (node (node (node (lf 122887) (lf 9372063017957968363734) (lf 122887) (lf 122887)) (node (lf 417827) (lf 3482023) (lf 417827) (lf 417827)) (node (lf 96114251522628260181950494) (lf 9150503881753393463326) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587351) (lf 9371909873022863589454) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789811215) (lf 9445872513899808129212) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468655) (lf 1135014321366990912) (lf 16040468655) (lf 16040468655)) (node (lf 1468229559387799558) (lf 7527172397661583638574) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 16040927463)) (node (node (lf 14161191059) (lf 141304224751841) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 8855247882485865283600) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 7600959378354602573878) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574767)) (node (node (lf 86322065875085) (lf 3244349) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 7527136358968959959068) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108007568621101266) (lf 9298167925027583557696) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1990771))) (node (node (node (lf 1812062219) (lf 136905775554777) (lf 1812062219) (lf 1812062219)) (node (lf 1368201) (lf 3449251) (lf 1368201) (lf 1368201)) (node (lf 9371810785588751548590) (lf 7600842279266732589100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345474265) (lf 1135039055815114836) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938927759) (lf 141304358887615) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 1008919579315667022) (lf 11879702673) (lf 11879702673)) (node (lf 15772262603) (lf 9371873826633658515502) (lf 15772262603) (lf 15772262603)) (lf 16712016073)) (node (node (lf 10537312389) (lf 3195139) (lf 10537312389) (lf 10537312389)) (node (lf 16577405111) (lf 7527172381168909221904) (lf 16577405111) (lf 16577405111)) (node (lf 101553310987325458780586000) (lf 9298023806540972556346) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507192058063)) (node (node (lf 8117414157133615890572) (lf 3342661) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 918820091528314908) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904298930391) (lf 927851480038883400) (lf 136904298930391) (lf 136904298930391)) (lf 68727597867123)))) (node (node (node (node (lf 155655) (lf 1135043461982863540) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 3277145) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 7600842271570151194654) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2056403) (lf 9298239987019668127816) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 16980599019) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128655344124076) (lf 783713199668355102) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197630113) (lf 7527172396562072010796) (lf 141300197630113) (lf 141300197630113)) (node (lf 942187) (lf 1310752) (lf 942187) (lf 942187))) (node (node (lf 82209907429036952849072136) (lf 70927023808577) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 92484965266054652776169490) (lf 9371648630159615164432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1062963875027697804) (lf 9371810779537410097204) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 68727060930605)) (node (node (lf 1777813) (lf 3293455) (lf 1777813) (lf 1777813)) (node (lf 16711688377) (lf 9298167898639304491024) (lf 16711688377) (lf 16711688377)) (node (lf 132505178579089) (lf 8265042170506912530496) (lf 132505178579089) (lf 132505178579089)) (lf 62129856946257))) (node (node (node (lf 873778601320824964) (lf 113039213249465437307715638) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12953329823) (lf 3260781) (lf 12953329823) (lf 12953329823)) (node (lf 34638576082975) (lf 8855301933377975222302) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832738461) (lf 9371954907919625748556) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 139105067180221) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218125) (lf 900827140072210486) (lf 15906218125) (lf 15906218125)) (node (lf 1459221259950292996) (lf 9372080991117006307372) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 893029)) (node (node (lf 114910844690577) (lf 116061638510497148122693696) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412501) (lf 9371720687753653223440) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491791) (lf 9150593965840568942644) (lf 131406606491791) (lf 131406606491791)) (lf 139104127590605)) (node (node (lf 12550643867) (lf 3293473) (lf 12550643867) (lf 12550643867)) (node (lf 16845889723) (lf 9371720694350722990108) (lf 16845889723) (lf 16845889723)) (node (lf 64327403610133) (lf 963875879145603136) (lf 64327403610133) (lf 64327403610133)) (lf 132507057856721))) (node (node (node (lf 11208351879) (lf 9372063017957162926262) (lf 11208351879) (lf 11208351879)) (node (lf 15369347237) (lf 3228021) (lf 15369347237) (lf 15369347237)) (node (lf 106115691372719) (lf 8855364983772758523934) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 9371954909019137376334) (lf 1843297) (lf 1843297))) (node (node (lf 43433863536651) (lf 70927023792239) (lf 43433863536651) (lf 43433863536651)) (node (lf 16040452263) (lf 927851479636181027) (lf 16040452263) (lf 16040452263)) (node (lf 5973352521) (lf 8855337970971087274030) (lf 5973352521) (lf 5973352521)) (lf 16577781927)) (node (node (lf 12013756563) (lf 141303956250849) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 8855256889685120040976) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434513) (lf 9371873831031705026614) (lf 62127843434513) (lf 62127843434513)) (lf 69826438291535)) (node (node (lf 103914654638221) (lf 3162431) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810925) (lf 8265006121918684200988) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426882133) (lf 9372026958916594040896) (lf 66526426882133) (lf 66526426882133)) (lf 8255332403))) (node (node (node (lf 13624254603) (lf 141303956299961) (lf 13624254603) (lf 13624254603)) (node (lf 1351817) (lf 3359103) (lf 1351817) (lf 1351817)) (node (lf 9371806279240076607646) (lf 7379508371979579588652) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 141302345441489) (lf 1144052852273938516) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 113810124955787) (lf 140204310388959) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 131954482479188) (lf 16174686381) (lf 16174686381)) (node (lf 8634004080183119200394) (lf 9371909855430677545006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040960235)) (node (node (lf 1302675) (lf 3285391) (lf 1302675) (lf 1302675)) (node (lf 12282388647) (lf 8855337954478412857360) (lf 12282388647) (lf 12282388647)) (node (lf 101553901350691461164236816) (lf 7896125300132025040954) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507191861423)) (node (node (lf 86441664369572614550798350) (lf 3260743) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399599773) (lf 9371864809538799108124) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711885015) (lf 9150512912042392404040) (lf 16711885015) (lf 16711885015)) (lf 68727597867093)))) (node (node (node (node (lf 286739) (lf 2023543) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 3440993) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244527) (lf 8855220868584682405918) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 8265069198701746569292) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743115) (lf 17114816699) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 107212987596830) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595480224) (lf 9371846803936382615596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925349) (lf 1704016) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 70926889590897) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319406406267060242) (lf 7379409277394614468624) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1695823) (lf 9298059832039456702516) (lf 1695823) (lf 1695823)) (lf 110016824881924623630630956)) (node (node (lf 1777801) (lf 3195157) (lf 1777801) (lf 1777801)) (node (lf 105016045559987) (lf 9372026932528314974224) (lf 105016045559987) (lf 105016045559987)) (node (lf 132506252353681) (lf 7600977398250670227520) (lf 132506252353681) (lf 132506252353681)) (lf 111225898279995991998988336))) (node (node (node (lf 172037) (lf 140204444672215) (lf 172037) (lf 172037)) (node (lf 15100813469) (lf 3211631) (lf 15100813469) (lf 15100813469)) (node (lf 69823216672815) (lf 7600959365160463040542) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376054863) (lf 9372062994310682837068) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980976582794) (lf 141304224653533) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 900827140743299136) (lf 103915460010125) (lf 103915460010125)) (node (lf 6912860233) (lf 7379562416274619760686) (lf 6912860233) (lf 6912860233)) (lf 16443613413)) (node (node (lf 7674638256168252850316) (lf 141304359002305) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025331) (lf 7600842263873569800208) (lf 134702591025331) (lf 134702591025331)) (node (lf 8781650092566125297806) (lf 7379535399074901999670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298240007368016167084)) (node (node (lf 6862900449933387776138) (lf 3162419) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 12618104422856315822162) (lf 1135012667535818816) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141303419314385))) (node (node (node (lf 9731907717) (lf 66528440393817) (lf 9731907717) (lf 9731907717)) (node (lf 12282355879) (lf 3162487) (lf 12282355879) (lf 12282355879)) (node (lf 140200686117023) (lf 9150593953745941037086) (lf 140200686117023) (lf 140200686117023)) (node (lf 70925010214945) (lf 9298276019115222040654) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 81605370723237347941498886) (lf 115457138711704186634616894) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 1008916280780783688) (lf 131404458746023) (lf 131404458746023)) (node (lf 127557846040777) (lf 7896125293534955274286) (lf 127557846040777) (lf 127557846040777)) (lf 16175145191)) (node (node (lf 10182836931262867980292) (lf 9482770506747171700960) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 7379562399781945344016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 9298239977124063477814) (lf 62128917192781) (lf 62128917192781)) (lf 110620845065368920025317422)) (node (node (lf 121506572181645) (lf 3309887) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899919687724) (lf 9371810766343270563868) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66526963769429) (lf 7600977402648716738632) (lf 66526963769429) (lf 66526963769429)) (lf 16443662547))) (node (node (node (lf 1269899) (lf 141303956283609) (lf 1269899) (lf 1269899)) (node (lf 1908913) (lf 3244417) (lf 1908913) (lf 1908913)) (node (lf 70922862583841) (lf 9297978762848117375020) (lf 70922862583841) (lf 70922862583841)) (node (lf 9445746397716005191888) (lf 9298240000213807661152) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 6420178585566483398790) (lf 9445881521099734106302) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8855301943827497320592) (lf 5829873768000938803216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436448781) (lf 9371954891426951331886) (lf 5436448781) (lf 5436448781)) (lf 16846282987)) (node (node (lf 1499295) (lf 3350935) (lf 1499295) (lf 1499295)) (node (lf 16577454263) (lf 918813494458548240) (lf 16577454263) (lf 16577454263)) (node (lf 114912858316945) (lf 8265069188806141919290) (lf 114912858316945) (lf 114912858316945)) (lf 140203773452495)) (node (node (lf 10805829775) (lf 3490127) (lf 10805829775) (lf 10805829775)) (node (lf 106115557138589) (lf 1008892084881096732) (lf 106115557138589) (lf 106115557138589)) (node (lf 16711885001) (lf 1080973869248577608) (lf 16711885001) (lf 16711885001)) (lf 112434676557187077582389300)))) (node (node (node (node (lf 1204357) (lf 69827109511223) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225564) (lf 3195235) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356211743) (lf 7600869293167915466782) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 1117004865827668044) (lf 8389402717) (lf 8389402717))) (node (node (lf 86321394720901) (lf 70926889558125) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685025453) (lf 900827139535339566) (lf 12685025453) (lf 12685025453)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1998964) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817679) (lf 70926889525313) (lf 114909770817679) (lf 114909770817679)) (node (lf 837769598330101906) (lf 8855148803294062952464) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7449731087) (lf 9371864822732938641460) (lf 7449731087) (lf 7449731087)) (lf 110016824881924623227781164)) (node (node (lf 14564139157) (lf 3326229) (lf 14564139157) (lf 14564139157)) (node (lf 103916399648923) (lf 6420178592157042720796) (lf 103916399648923) (lf 103916399648923)) (node (lf 8855446076609906966672) (lf 9298077853035035983936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363565))) (node (node (node (lf 11074117765) (lf 140204310421719) (lf 11074117765) (lf 11074117765)) (node (lf 15100813457) (lf 3309935) (lf 15100813457) (lf 15100813457)) (node (lf 96114251527134608856891438) (lf 8855337962174994251806) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101321423) (lf 1117005965339295822) (lf 15101321423) (lf 15101321423))) (node (node (lf 25839664226315) (lf 139104664395965) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433647) (lf 963877535526600768) (lf 1433647) (lf 1433647)) (node (lf 1468229559387799624) (lf 8855301942174068244526) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 1892455)) (node (node (lf 3422724115) (lf 141304358904033) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 9297942718657935556624) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 8265006136212335362102) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007367613317292)) (node (node (lf 33537319477261) (lf 3309875) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 9371756723147742019612) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967054551) (lf 9298122889031309770816) (lf 14967054551) (lf 14967054551)) (lf 8892402629997261095088))) (node (node (node (lf 1646729) (lf 113643749955258445145505848) (lf 1646729) (lf 1646729)) (node (lf 860209) (lf 3277175) (lf 860209) (lf 860209)) (node (lf 140200551833775) (lf 9372026940224896368670) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345490649) (lf 1080987063388209236) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96216999387275) (lf 141304358953199) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477613) (lf 1008918479804039244) (lf 4362477613) (lf 4362477613)) (node (lf 1044953874766045320) (lf 927837186387722286) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 16712016101)) (node (node (lf 83418980840616371454885892) (lf 9482770504547611443392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091763) (lf 8265006115321614434320) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750363153) (lf 7600923351756606799930) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735787)) (node (node (lf 8117288054694580748428) (lf 3195205) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899516968988) (lf 7896107269240841109532) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12691900403601495457864) (lf 8855355999663247949896) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 16577880243))) (node (node (node (lf 42333143932939) (lf 141303956054201) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118009300832780424) (lf 927848735286345744) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197744829) (lf 7600923344060025405484) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397715736690848) (lf 9372081019704308629600) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7600842271574581174406) (lf 9408965512754617893054) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 63225610018867) (lf 7379400270195359711248) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912724082829) (lf 9372062977818008420398) (lf 114912724082829) (lf 114912724082829)) (lf 1925323)) (node (node (lf 1761463) (lf 3244301) (lf 1761463) (lf 1761463)) (node (lf 12416639157) (lf 9371864802941729341456) (lf 12416639157) (lf 12416639157)) (node (lf 132506252353743) (lf 9150593969139103825978) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762366017742)) (node (node (lf 10671579279) (lf 3260753) (lf 10671579279) (lf 10671579279)) (node (lf 103915996946589) (lf 9298122869240100470812) (lf 103915996946589) (lf 103915996946589)) (node (lf 1827037) (lf 8265105225299742343240) (lf 1827037) (lf 1827037)) (lf 112434676557187076642734132))))) (node (node (node (node (node (lf 155653) (lf 139104664461493) (lf 155653) (lf 155653)) (node (lf 8191210140627843104910) (lf 3178841) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 6715398556030482104350) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1827019) (lf 9150593976835685220424) (lf 1827019) (lf 1827019))) (node (node (lf 42334217805837) (lf 9445854496202495295672) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772115119) (lf 927848736091652124) (lf 15772115119) (lf 15772115119)) (node (lf 141300197728433) (lf 9150449846254446313516) (lf 141300197728433) (lf 141300197728433)) (node (lf 876647) (lf 1146892) (lf 876647) (lf 876647))) (node (node (lf 44532435656719) (lf 70927023841345) (lf 44532435656719) (lf 44532435656719)) (node (lf 63225878470707) (lf 8855139796094808195088) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306960629901) (lf 7600923348458071916596) (lf 130306960629901) (lf 130306960629901)) (lf 68726792478765)) (node (node (lf 1319061) (lf 3211535) (lf 1319061) (lf 1319061)) (node (lf 1515701) (lf 9371873810140984098832) (lf 1515701) (lf 1515701)) (node (lf 114912724066449) (lf 7527172407557188288576) (lf 114912724066449) (lf 114912724066449)) (lf 9372022478413690945710))) (node (node (node (lf 1204363) (lf 113039213253971786519461942) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 3178861) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576148527) (lf 7527136360068471586846) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980386013) (lf 9371909871923351961676) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552868493) (lf 141304224768237) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218149) (lf 900827139937992756) (lf 15906218149) (lf 15906218149)) (node (lf 5704884229) (lf 9298239971626505338924) (lf 5704884229) (lf 5704884229)) (lf 1089999768121016514)) (node (node (lf 114909770817677) (lf 70926084087873) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 7527046280379342618640) (lf 1482805) (lf 1482805)) (node (lf 122609573945487) (lf 1116991671688134708) (lf 122609573945487) (lf 122609573945487)) (lf 132507057823949)) (node (node (lf 10671595675) (lf 3211553) (lf 10671595675) (lf 10671595675)) (node (lf 105015911276699) (lf 7084324429206577840156) (lf 105015911276699) (lf 105015911276699)) (node (lf 1089988771729391762) (lf 9150512907644345892928) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303419363505))) (node (node (node (lf 9597689991) (lf 9372063017957968363702) (lf 9597689991) (lf 9597689991)) (node (lf 3557138469) (lf 3506545) (lf 3557138469) (lf 3557138469)) (node (lf 106115691405487) (lf 9371864810638310735902) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587343) (lf 8855446074954330406990) (lf 17114587343) (lf 17114587343))) (node (node (lf 43433863553039) (lf 9335178535360133824700) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 1144021520621748288) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646665) (lf 7600959373956556062766) (lf 1646665) (lf 1646665)) (lf 16577798375)) (node (node (lf 1269907) (lf 141304224686305) (lf 1269907) (lf 1269907)) (node (lf 103915996881045) (lf 9371756716550672252944) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523123217) (lf 8265042165009354391606) (lf 44535523123217) (lf 44535523123217)) (lf 62129856700463)) (node (node (lf 103914386186381) (lf 3277117) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 7600923335263932383260) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777753) (lf 9371954901322555981888) (lf 1777753) (lf 1777753)) (lf 7986913395))) (node (node (node (lf 9597722763) (lf 136905775554745) (lf 9597722763) (lf 9597722763)) (node (lf 1908903) (lf 3187075) (lf 1908903) (lf 1908903)) (node (lf 9371810785588751548574) (lf 9297942734051098345516) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345474257) (lf 1144046255204073556) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 113810124972175) (lf 141304358756543) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 1117005970372755534) (lf 16174686383) (lf 16174686383)) (node (lf 13758980235) (lf 1080959575597416494) (lf 13758980235) (lf 13758980235)) (lf 9150666052579048063176)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841255) (lf 7600959357463881646096) (lf 105015642841255) (lf 105015642841255)) (node (lf 101553901283135817486237712) (lf 9371810782835944980538) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192058031)) (node (node (lf 1302559) (lf 3162439) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 8855355975473992138780) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272279) (lf 7896134315027861192776) (lf 15101272279) (lf 15101272279)) (lf 66528306159701)))) (node (node (node (node (lf 286727) (lf 1117027414004498612) (lf 286727) (lf 286727)) (node (lf 35736342749201) (lf 3391835) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298023808193998979228) (lf 783713202218582046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1728667) (lf 9372026963314640552008) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017453136398098442) (lf 16980598971) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 128654538801290) (lf 878307491057238046) (lf 128654538801290) (lf 128654538801290)) (node (lf 7121298999747529801888) (lf 7600959372857044434988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942115) (lf 1458226) (lf 942115) (lf 942115))) (node (node (lf 79724190736521) (lf 70927023743073) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319406406334308386) (lf 6346391609265000529936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722466349)) (node (node (lf 1319049) (lf 3326223) (lf 1319049) (lf 1319049)) (node (lf 2039993) (lf 9371954874934276915216) (lf 2039993) (lf 2039993)) (node (lf 132506252353737) (lf 8855337980866691924032) (lf 132506252353737) (lf 132506252353737)) (lf 70926084202577))) (node (node (node (lf 1089541) (lf 140204444672243) (lf 1089541) (lf 1089541)) (node (lf 15100813471) (lf 3309933) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705583) (lf 9298023791147809767454) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353181) (lf 9150666036628746534988) (lf 16980353181) (lf 16980353181))) (node (node (lf 6346382602072256233604) (lf 141304224719085) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 878307492936286266) (lf 103915728511117) (lf 103915728511117)) (node (lf 1459221260487163908) (lf 7600878309163263246382) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 958565)) (node (node (lf 6493974569610265067656) (lf 141304359002361) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64325524299797) (lf 6641611572038928285712) (lf 64325524299797) (lf 64325524299797)) (node (lf 1071978771065200842) (lf 9371954894725486215220) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 130307497500845)) (node (node (lf 10671579275) (lf 3326241) (lf 10671579275) (lf 10671579275)) (node (lf 12550824091) (lf 7084333436405832597532) (lf 12550824091) (lf 12550824091)) (node (lf 7852433429) (lf 1008911876090396736) (lf 7852433429) (lf 7852433429)) (lf 141303419347153))) (node (node (node (lf 1368199) (lf 9372058511608756486326) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 3277173) (lf 12148056197) (lf 12148056197)) (node (lf 106115691372703) (lf 1080950779504394270) (lf 106115691372703) (lf 106115691372703)) (node (lf 70925010280529) (lf 9150666037728258162766) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 43433863667727) (lf 70927023792191) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 927851487487967304) (lf 12819226767) (lf 12819226767)) (node (lf 5973352521) (lf 9150485876150976970798) (lf 5973352521) (lf 5973352521)) (lf 1108016365787996326)) (node (node (lf 14161436819) (lf 141303956250817) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 9371765723749927010320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 8855446061760190873654) (lf 53331750395977) (lf 53331750395977)) (lf 69826438094895)) (node (node (lf 121506840682637) (lf 3211583) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810909) (lf 8855301932278463594524) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287348809) (lf 9298276011418640646208) (lf 53332287348809) (lf 53332287348809)) (lf 7718199347))) (node (node (node (lf 10403045515) (lf 136905775456473) (lf 10403045515) (lf 10403045515)) (node (lf 1908901) (lf 3383707) (lf 1908901) (lf 1908901)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 9371954913417183887446) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 96217938911367) (lf 140204310388927) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 136352529055828) (lf 12953460881) (lf 12953460881)) (node (lf 1679437) (lf 8855446057362144362542) (lf 1679437) (lf 1679437)) (lf 16846266603)) (node (node (lf 1499283) (lf 3293443) (lf 1499283) (lf 1499283)) (node (lf 135801968418983) (lf 9150485859658302554128) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912858317001) (lf 8855355991966666555450) (lf 114912858317001) (lf 114912858317001)) (lf 140203773485263)) (node (node (lf 10551960982613777399822) (lf 3293511) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139100906021037) (lf 927827290783072284) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904298930377) (lf 9298086864632337252424) (lf 136904298930377) (lf 136904298930377)) (lf 68727597867061)))) (node (node (node (node (lf 9518673074317735018500) (lf 66528440377431) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244511) (lf 9150368773764572102686) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 8855365009061525962828) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049483) (lf 16846315707) (lf 95118293049483) (lf 95118293049483)) (node (lf 59927477723149) (lf 864785690750451747) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602264933327044768) (lf 7600977387255553949740) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1990885) (lf 1769560) (lf 1990885) (lf 1990885))) (node (node (lf 88520417992841) (lf 70926889590881) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 7526983229984559317008) (lf 102816619602099) (lf 102816619602099)) (node (lf 7449747535) (lf 9371846808334429126708) (lf 7449747535) (lf 7449747535)) (lf 110016382146554406048989228)) (node (node (lf 1777849) (lf 3227925) (lf 1777849) (lf 1777849)) (node (lf 12819341499) (lf 9298275985030361579536) (lf 12819341499) (lf 12819341499)) (node (lf 8855446076609906966728) (lf 8265060184905422045248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 111225898279995991730552880))) (node (node (node (lf 9463472261) (lf 140204444672183) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893777) (lf 3244399) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672799) (lf 900806792530427934) (lf 69823216672799) (lf 69823216672799)) (node (lf 6376054815) (lf 9372081008709192351820) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980775231620) (lf 141304224653501) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 918841539252813888) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302198279) (lf 7600923345159537033262) (lf 5302198279) (lf 5302198279)) (lf 15906676901)) (node (node (lf 7674638256168252850312) (lf 141304358969585) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996995749) (lf 8264925050528321617936) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071978771065200782) (lf 8264979114614571089974) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 3195187) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 7600869292068403839004) (lf 35738222026781) (lf 35738222026781)) (node (lf 135804250415315) (lf 1144019866924777536) (lf 135804250415315) (lf 135804250415315)) (lf 141303419117745))) (node (node (node (lf 13490004101) (lf 70926621139033) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 3211639) (lf 15503581351) (lf 15503581351)) (node (lf 140200551866551) (lf 9298167906335885885470) (lf 140200551866551) (lf 140200551866551)) (node (lf 106390194929471084095537232) (lf 9372062995410194464846) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 81605370723245044590043146) (lf 115457138711701987074490430) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 118761216090248) (lf 8855355985369596788782) (lf 118761216090248) (lf 118761216090248)) (lf 16712016103)) (node (node (lf 10182981046450943836164) (lf 9482770506747171700928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 7527136352371890192400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 9372026953419035902006) (lf 53331750395921) (lf 53331750395921)) (lf 110621361578709332567638062)) (node (node (lf 121508719730837) (lf 3326271) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899919687708) (lf 7527172387765978988572) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 66526426865737) (lf 918844280784126024) (lf 66526426865737) (lf 66526426865737)) (lf 16443662515))) (node (node (node (lf 1663115) (lf 136905641238745) (lf 1663115) (lf 1663115)) (node (lf 1515657) (lf 3277185) (lf 1515657) (lf 1515657)) (node (lf 70922862567457) (lf 7084387488397454164012) (lf 70922862567457) (lf 70922862567457)) (node (lf 8302034753247350751392) (lf 9372026976508780085344) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7600770206283894702214) (lf 9445881521099733975230) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 6346382602065745772560) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 9298239972726016966702) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819)) (node (node (lf 1761439) (lf 3514795) (lf 1761439) (lf 1761439)) (node (lf 16577388711) (lf 8265060158517142978576) (lf 16577388711) (lf 16577388711)) (node (lf 123709085573321) (lf 8855364999165921312826) (lf 123709085573321) (lf 123709085573321)) (lf 140203773452463)) (node (node (lf 12819112095) (lf 3178833) (lf 12819112095) (lf 12819112095)) (node (lf 139101174472885) (lf 1080949679992766492) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117015867454570696) (lf 1117002666804412488) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 112434676557187077582258228)))) (node (node (node (node (lf 1597573) (lf 66528440148023) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 3228003) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956087) (lf 8264961087021922041886) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321693) (lf 1135019264605585484) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743109) (lf 70926889558077) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686285) (lf 927848737299611694) (lf 11879686285) (lf 11879686285)) (node (lf 5704884297) (lf 9298086849239174463532) (lf 5704884297) (lf 5704884297)) (node (lf 1892547) (lf 2015350) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559503) (lf 70926889394241) (lf 114910844559503) (lf 114910844559503)) (node (lf 1089973376620331187) (lf 9297870661063897497616) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 100949364644900102929465358) (lf 8265069185507607035956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104396091627)) (node (node (lf 14563942537) (lf 3473693) (lf 14563942537) (lf 14563942537)) (node (lf 138001394393267) (lf 7084261378811794538524) (lf 138001394393267) (lf 138001394393267)) (node (lf 8855446076609906933904) (lf 9371864829330008408128) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192107217))) (node (node (node (lf 11074183301) (lf 140204310421687) (lf 11074183301) (lf 11074183301)) (node (lf 15101075617) (lf 3342703) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608856891422) (lf 9150485867354883948574) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 17114603743) (lf 8265105228598277226574) (lf 17114603743) (lf 17114603743))) (node (node (lf 43431850270731) (lf 9445872513900345131228) (lf 43431850270731) (lf 43431850270731)) (node (lf 61027123585039) (lf 1008913531800387648) (lf 61027123585039) (lf 61027123585039)) (node (lf 1468220762757857286) (lf 9150449847353957941294) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 7986864231)) (node (node (lf 1220755) (lf 141304358904001) (lf 1220755) (lf 1220755)) (node (lf 134702322573477) (lf 9371729694952907980816) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 9150449851752004452406) (lf 53331750412365) (lf 53331750412365)) (lf 1957999)) (node (node (lf 33537050976269) (lf 3326259) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577667287) (lf 9371909865326282195008) (lf 16577667287) (lf 16577667287)) (lf 9445818464107209818288))) (node (node (node (lf 1138699) (lf 113643749955257345633878072) (lf 1138699) (lf 1138699)) (node (lf 860217) (lf 3342711) (lf 860217) (lf 860217)) (node (lf 140200551833759) (lf 9372062969021915398174) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345490641) (lf 1117015860944044116) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 113809185431691) (lf 141304358953183) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 1080976068271767587) (lf 7583703057) (lf 7583703057)) (node (lf 1044953874766045320) (lf 8265069182209072152622) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15638241481)) (node (node (lf 10182981059645553156100) (lf 9482761497348356702400) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639155) (lf 8855301925681393827856) (lf 12416639155) (lf 12416639155)) (node (lf 62127843385361) (lf 864793388674187322) (lf 62127843385361) (lf 62127843385361)) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 3227973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 9150485866255372320796) (lf 106115557187765) (lf 106115557187765)) (node (lf 12691900407449987498056) (lf 9150503904843137646664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16846315699))) (node (node (node (lf 24740957921293) (lf 9445854497302812360920) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550791341) (lf 878307490923020316) (lf 12550791341) (lf 12550791341)) (node (lf 141300197744825) (lf 864785692092792876) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746396616225063072) (lf 9298276037806919712880) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 7600842271574514024582) (lf 2105473) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 32439150206995) (lf 7526974222785304559632) (lf 32439150206995) (lf 32439150206995)) (node (lf 130305886871693) (lf 9372080992216517935150) (lf 130305886871693) (lf 130305886871693)) (lf 1941613)) (node (node (lf 12282224787) (lf 3260685) (lf 12282224787) (lf 12282224787)) (node (lf 12953526455) (lf 8265069165716397735952) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573265) (lf 9371954898024021098554) (lf 123709085573265) (lf 123709085573265)) (lf 9372026984762366017710)) (node (node (lf 12819095707) (lf 3293521) (lf 12819095707) (lf 12819095707)) (node (lf 139100905971885) (lf 8855446047466539712540) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810643) (lf 8855401035659521736776) (lf 1810643) (lf 1810643)) (lf 139104933028083))))) (node (node (node (node (node (lf 286725) (lf 1135043461982863588) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 3211609) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 6862972508620426952734) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2056415) (lf 9298167929425630068808) (lf 2056415) (lf 2056415))) (node (node (lf 80999653353768227677749252) (lf 17114833147) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772115083) (lf 107212853379100) (lf 15772115083) (lf 15772115083)) (node (lf 141300197728417) (lf 9298023798844391161900) (lf 141300197728417) (lf 141300197728417)) (node (lf 942183) (lf 1163278) (lf 942183) (lf 942183))) (node (node (lf 44532435656717) (lf 70927023808625) (lf 44532435656717) (lf 44532435656717)) (node (lf 63225610002451) (lf 9150287701274697891856) (lf 63225610002451) (lf 63225610002451)) (node (lf 1062970472298815690) (lf 8265006135112823734324) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68727060930661)) (node (node (lf 1220745) (lf 3244303) (lf 1220745) (lf 1220745)) (node (lf 16711622837) (lf 1080943082922999824) (lf 16711622837) (lf 16711622837)) (node (lf 132506252353741) (lf 7600959383852160712768) (lf 132506252353741) (lf 132506252353741)) (lf 1974385))) (node (node (node (lf 1597579) (lf 113038991888536552793096246) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 3195245) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576148511) (lf 7600923336363444011038) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304989) (lf 8855446073854818779212) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 139105067245805) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 918841538447507508) (lf 12684992653) (lf 12684992653)) (node (lf 1459221260487196744) (lf 9372026947921477763116) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1876069)) (node (node (lf 114910844559501) (lf 116061638510497148659695680) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538661834773) (lf 8855211853688846254096) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967695) (lf 1144013269855010868) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091565)) (node (node (lf 10537361555) (lf 3244321) (lf 10537361555) (lf 10537361555)) (node (lf 138001528610995) (lf 7527046286976412385308) (lf 138001528610995) (lf 138001528610995)) (node (lf 7852466261) (lf 9298086860234290741312) (lf 7852466261) (lf 7852466261)) (lf 132507191877809))) (node (node (node (lf 1122439) (lf 9372063017957968232630) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 3178869) (lf 12148121765) (lf 12148121765)) (node (lf 106115691405471) (lf 927828390294700062) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966972575) (lf 9150593980134220103758) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603750411) (lf 9445872510601273245884) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226791) (lf 918844280247222307) (lf 12819226791) (lf 12819226791)) (node (lf 663625) (lf 900815588623450158) (lf 663625) (lf 663625)) (lf 16577847527)) (node (node (lf 1466515) (lf 141304224686273) (lf 1466515) (lf 1466515)) (node (lf 134702859460773) (lf 7527091316375616405520) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192783) (lf 9371846809433940754486) (lf 62128917192783) (lf 62128917192783)) (lf 69826438324303)) (node (node (lf 88521223348365) (lf 3309885) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 864776895999770652) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332287348821) (lf 9150666030031676768320) (lf 53332287348821) (lf 53332287348821)) (lf 7852679219))) (node (node (node (lf 10403029131) (lf 141303956300009) (lf 10403029131) (lf 10403029131)) (node (lf 1450149) (lf 3219847) (lf 1450149) (lf 1450149)) (node (lf 9371810785588751483038) (lf 9371729710346070769708) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890896033) (lf 1135043453861691476) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113811198713999) (lf 140204578889967) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953460909) (lf 1144027568137027662) (lf 12953460909) (lf 12953460909)) (node (lf 15772278987) (lf 1135002771931168814) (lf 15772278987) (lf 15772278987)) (lf 1925227)) (node (node (lf 12147925125) (lf 3227907) (lf 12147925125) (lf 12147925125)) (node (lf 12819292339) (lf 900799095949033488) (lf 12819292339) (lf 12819292339)) (node (lf 101553901350691461298487312) (lf 7600959380553625829434) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203907735759)) (node (node (lf 34636831121423) (lf 3211591) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665309) (lf 9150503880653881835548) (lf 103916399665309) (lf 103916399665309)) (node (lf 136903762043081) (lf 8265069196502723313736) (lf 136903762043081) (lf 136903762043081)) (lf 66528306159669)))) (node (node (node (node (lf 155659) (lf 1135041812513980596) (lf 155659) (lf 155659)) (node (lf 53328528793617) (lf 3318163) (lf 53328528793617) (lf 53328528793617)) (node (lf 1564735) (lf 7895990176750040891422) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9372062992111659581512) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136196747268) (lf 17114816755) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128655344107658) (lf 900827138461597726) (lf 128655344107658) (lf 128655344107658)) (node (lf 9445602264933595545776) (lf 8855337969871575646252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13060808272824844976162) (lf 1540156) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 88520417992845) (lf 70927023743041) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031301390908245950482) (lf 6420178585559972954128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097464460) (lf 7600959377255090946100) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68726792233005)) (node (node (lf 1515681) (lf 3457297) (lf 1515681) (lf 1515681)) (node (lf 1531963) (lf 9150666003643397701648) (lf 1531963) (lf 1531963)) (node (lf 123709085524113) (lf 9298059838636526469184) (lf 123709085524113) (lf 123709085524113)) (lf 70926084186193))) (node (node (node (lf 1409392645) (lf 136905775538359) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910161) (lf 3342701) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705567) (lf 9371810767442782191646) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338135) (lf 9298239989218691383372) (lf 6510338135) (lf 6510338135))) (node (node (lf 7526974222789667537028) (lf 141304224719069) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812916909) (lf 900827140340645946) (lf 130304812916909) (lf 130304812916909)) (node (lf 1459221260487196676) (lf 9371765740242601426990) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 15906709733)) (node (node (lf 7674566190327676371080) (lf 141304359002353) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916265447603) (lf 7084333429808762830864) (lf 103916265447603) (lf 103916265447603)) (node (lf 999913480378728590) (lf 9298276004821570879540) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104127393965)) (node (node (lf 12550660251) (lf 3457325) (lf 12550660251) (lf 12550660251)) (node (lf 16845856947) (lf 9371729701549977747484) (lf 16845856947) (lf 16845856947)) (node (lf 1761367) (lf 1080969471202066496) (lf 1761367) (lf 1761367)) (lf 141303419347121))) (node (node (node (lf 4899086345) (lf 2039929) (lf 4899086345) (lf 4899086345)) (node (lf 15369412773) (lf 3309941) (lf 15369412773) (lf 15369412773)) (node (lf 106115691307167) (lf 1116979577060229150) (lf 106115691307167) (lf 106115691307167)) (node (lf 53332287299617) (lf 9298239990318203011150) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81604190059559036492267526) (lf 70927023726655) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16040583343) (lf 109964249694280) (lf 16040583343) (lf 16040583343)) (node (lf 128107668971721) (lf 9371846805035894243374) (lf 128107668971721) (lf 128107668971721)) (lf 8121098345)) (node (node (lf 1220629) (lf 141303956119745) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7527109330774125920272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 9298167919530025418806) (lf 62127843418185) (lf 62127843418185)) (lf 110621361578709332567834702)) (node (node (lf 121508719763613) (lf 3244351) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570745373) (lf 9150449837458353291292) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769431) (lf 9372062987713613070400) (lf 66526963769431) (lf 66526963769431)) (lf 16577896691))) (node (node (node (lf 1171595) (lf 136905775325369) (lf 1171595) (lf 1171595)) (node (lf 1515697) (lf 3178881) (lf 1515697) (lf 1515697)) (node (lf 35738356260897) (lf 8855247897879028072492) (lf 35738356260897) (lf 35738356260897)) (node (lf 141302345441441) (lf 9372026971011221946454) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 113811198697607) (lf 140204310257855) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174817457) (lf 139646433132579) (lf 16174817457) (lf 16174817457)) (node (lf 5167996941) (lf 9150593962542034059310) (lf 5167996941) (lf 5167996941)) (lf 15906726091)) (node (node (lf 1761427) (lf 3318163) (lf 1761427) (lf 1761427)) (node (lf 16577388723) (lf 9371846788543219826704) (lf 16577388723) (lf 16577388723)) (node (lf 123709085573325) (lf 9150503897146556252218) (lf 123709085573325) (lf 123709085573325)) (lf 140203773485231)) (node (node (lf 88521357615247) (lf 3342663) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 8855364982673246896156) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101272265) (lf 9371873840927309676616) (lf 15101272265) (lf 15101272265)) (lf 66528305913909)))) (node (node (node (node (lf 1106053) (lf 66528440377399) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 3514795) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 9297942726354516951070) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 1008918473160163404) (lf 6510321749) (lf 6510321749))) (node (node (lf 112710479093899) (lf 9372081034555501134010) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865974057410572) (lf 878307491996762156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 9445602263833815416992) (lf 8265060173910305767468) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876163) (lf 1933420) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 70926889590849) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945179827) (lf 7600770206279531741200) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465167) (lf 918833285667848244) (lf 5436465167) (lf 5436465167)) (lf 110016824881924623630434348)) (node (node (lf 14563942549) (lf 3277077) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559963) (lf 9372062961325334003728) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265082710607389065360) (lf 8855355995265201438784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 111225898279994892218925104))) (node (node (node (lf 10000343173) (lf 136905775440087) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 3260783) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216607263) (lf 7896107270340352737310) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523604047) (lf 963883575726997582) (lf 8523604047) (lf 8523604047))) (node (node (lf 7527046286980976582788) (lf 139104664527069) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304812884109) (lf 927848738507571264) (lf 130304812884109) (lf 130304812884109)) (node (lf 6912925769) (lf 864786791604420654) (lf 6912925769) (lf 6912925769)) (lf 16443547813)) (node (node (lf 7674638256168252833928) (lf 141304358969569) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996995733) (lf 8855220860888101011472) (lf 103915996995733) (lf 103915996995733)) (node (lf 1071978770998050958) (lf 8855274924974350483510) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9298240007368015970476)) (node (node (lf 18143888187405) (lf 3227955) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 8264952078723155656732) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564384979) (lf 8265105220901695832128) (lf 14564384979) (lf 14564384979)) (lf 9445818464107210014928))) (node (node (node (lf 1187977) (lf 70926621122649) (lf 1187977) (lf 1187977)) (node (lf 1035927981531652230) (lf 3228023) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140200551866543) (lf 9371954882630858309662) (lf 140200551866543) (lf 140200551866543)) (node (lf 106390194929471084095471648) (lf 9372081009808703979598) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 81605370723245044590043142) (lf 141304358985975) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 127557309112456) (lf 9298077843139431333934) (lf 127557309112456) (lf 127557309112456)) (lf 15638257865)) (node (node (lf 10182981059645553156114) (lf 9482770506747171569856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1499191) (lf 7600923328666862616592) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 9372062982216054931510) (lf 62127843418129) (lf 62127843418129)) (lf 110621361578709332299202606)) (node (node (lf 121508719730829) (lf 3350935) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 7600959364060951412764) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66526963769417) (lf 7896125307828606435400) (lf 66526963769417) (lf 66526963769417)) (lf 16846348531))) (node (node (node (lf 1155085) (lf 136905641107641) (lf 1155085) (lf 1155085)) (node (lf 1908921) (lf 3342721) (lf 1908921) (lf 1908921)) (node (lf 106115691421881) (lf 7379562415175108132908) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 9298276029010826690656) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7600842263877932630150) (lf 9445881521099197104318) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 6420169578360718196752) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315496973) (lf 9372026949020989390894) (lf 7315496973) (lf 7315496973)) (lf 1958123)) (node (node (lf 1499271) (lf 3178765) (lf 1499271) (lf 1499271)) (node (lf 9076653869361651925158) (lf 8855355968876922372112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595529) (lf 1080966172667183162) (lf 132505178595529) (lf 132505178595529)) (lf 131407143362735)) (node (node (lf 14966595743) (lf 3211601) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472877) (lf 1116978477548601372) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007643) (lf 1135017065582329928) (lf 1007643) (lf 1007643)) (lf 112434528969722038816768052)))) (node (node (node (node (lf 1138823) (lf 69826975031351) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516225552) (lf 3260771) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356146207) (lf 8264979101420431556638) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 8265105227498765598796) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787525) (lf 70926889492541) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906250925) (lf 1008913530592428078) (lf 15906250925) (lf 15906250925)) (node (lf 6778626121) (lf 8855446056262632734764) (lf 6778626121) (lf 6778626121)) (node (lf 1990891) (lf 2097280) (lf 1990891) (lf 1990891))) (node (node (lf 88520417976457) (lf 70926621089889) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177462849682) (lf 6420241635954756255760) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405666967755) (lf 9371873829932193398836) (lf 131405666967755) (lf 131405666967755)) (lf 132507057873101)) (node (node (lf 14564139169) (lf 3490077) (lf 14564139169) (lf 14564139169)) (node (lf 12685107355) (lf 7526983236581629083676) (lf 12685107355) (lf 12685107355)) (node (lf 8855446076609772716176) (lf 927847081992372288) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507192107185))) (node (node (node (lf 738671712145571973) (lf 140204310323415) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 123708011454609) (lf 3375473) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608856825886) (lf 9371846796239801221150) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321375) (lf 8855401038958056620110) (lf 15101321375) (lf 15101321375))) (node (node (lf 17043571204103) (lf 9445872513900345131196) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819243183) (lf 1080971125838446656) (lf 12819243183) (lf 12819243183)) (node (lf 1468229558850879494) (lf 9298023799943902789678) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 909415)) (node (node (lf 10403094675) (lf 141304358772929) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 7527082309176361648144) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 9298023804341949300790) (lf 62127843434573) (lf 62127843434573)) (lf 62129856929871)) (node (node (lf 85837127663781805736280076) (lf 3178813) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 7527109337371195686940) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577650899) (lf 8855446067257749012544) (lf 16577650899) (lf 16577650899)) (lf 9445818464106941382832))) (node (node (node (lf 1006739467) (lf 141303956300021) (lf 1006739467) (lf 1006739467)) (node (lf 1450151) (lf 3375481) (lf 1450151) (lf 1450151)) (node (lf 140200551768223) (lf 7084333445201925619756) (lf 140200551768223) (lf 140200551768223)) (node (lf 123710025113761) (lf 1144037459110920276) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 96216999387271) (lf 141304358953151) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 1080976073842098252) (lf 11879702701) (lf 11879702701)) (node (lf 5302231115) (lf 8855364992568851546158) (lf 5302231115) (lf 5302231115)) (lf 16712081641)) (node (node (lf 10537312403) (lf 3162371) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 9298023783451228373008) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192721) (lf 8265006138411358617658) (lf 62128917192721) (lf 62128917192721)) (lf 132507192090799)) (node (node (lf 8117414157133615939724) (lf 3260741) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 9298059818845317169180) (lf 106115557187757) (lf 106115557187757)) (node (lf 12691900407449987481672) (lf 9298077857433082495048) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 16309182643))) (node (node (node (lf 42333143965709) (lf 9445854497302812360888) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772016813) (lf 900827138327379996) (lf 15772016813) (lf 15772016813)) (node (lf 141300197744801) (lf 7896071249239915102252) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 9372063014101892137072) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 70927023841401) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 7600761199080276983824) (lf 63225878454323) (lf 63225878454323)) (node (lf 130306960662733) (lf 7084387492795500675124) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930667)) (node (node (lf 14429905055) (lf 3293453) (lf 14429905055) (lf 14429905055)) (node (lf 1515703) (lf 8855364976076177129488) (lf 1515703) (lf 1515703)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (lf 8855513644349823500462)) (node (node (lf 105014032031887) (lf 3342673) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 9372026939125384740892) (lf 139100905971869) (lf 139100905971869)) (node (lf 1810635) (lf 9150548940839411433544) (lf 1810635) (lf 1810635)) (lf 139104664576181))))))
set_option maxRecDepth 524288 in
private def p486340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389c6ed86a5122217cc3718ff91c613ffe1c68e9f121e24947158dd915b63ff635285f31ff71b8c7fcc8311105385e70c89251c2d115622a831e9f8f15d43b98fc71d2538a67148e2d1246389a714c921124a38a27fbcce11cfe24447384ce19246242c73a4cdf83ca03e47438cdf166e03345bf4cdf8186030466f4b8183ca03e47438ce11702033459c4ce18182030c6704ff5816a3a127f9c07305213fc61e98fef936629944df42cd859a3a1a7f6c9031202380a7f5c1e5040207d47438e8b00be04040684fe986b2208a7f3c49b0b6e1f4c2d24fe585ce125a223c4471d213f8e17684969fc322b4439815d82ba1cc27efc14b029a18527eec7d50d493f6e50285dc937b25cc4de4fd98b5e213c2ee447b88f63a42471c8e31d313f5e4b089d894972964525498d92e626327eacfc30fed26264b589889fa70e841cf86149fa33a14743806501593f3e3bd8e989ecb3d944d94fcd9306291a7e5c6b311720d244044fc9899a3e927dac63d1f55115622a83208283050419f8fb4900f18a4403499f90be1f3c1a488b1101125d64ba899e9e8f299c4e641c383863a12440ce911e8e3a3243ec87d04ee22027e3c78d1d3103d607a8e869f8b1fc47e1c9df147229327b5c1411d193d863ea8f608f7b1ef413987b692c325844d947db8fb63daa7e0c9bd0fe625cc52841f183e23a2a4b2c9db12ca281c2ed4fbf94a629944ec4fbd94b226da7ddc1d11d093ee64c48fb794722742515c96b14553ed61d183209f673d2452a4fb189c6139414741c983923a2a378c29301190aae1c780690de20aac1474faf869222c4405433782821f6c19b831e9f5b1f3c42f8844821f043c7434fab8c4619ca7d4c7850ae21df27d3c6510bb93e962d386ad094d3e663e2885310410b3e74c82cf1d213cae3e28f2a80df0a4c0378f989f471e2c374874e81f7149c3d180fa916b1bc445a82a90e651c7e394871f051903ee363878281f303e400f80fa9f430234516897f941e25fa7cfc3911e5d256645a848712b13e764a389511c0d3e6e1688293052a3a140328f998dee0a327cbc4cb0c9a158a7cac2bb0dee1dfa7c9c6f70ef53e463268f8f8f1e15827c6c6bf0dd21e2c3a94f8b854e3a3a7c4c9591d3d256e4ad8e9e9ec73d8c4f44f3b9e763a427c3c065021e071c0574f859e0a286a7c1ca6513c927ee51c89fa9f030b447434f199e32158a09fc143027e18523cec79d1d2d218e4318e949eaf0e3c1688f569eff27d44c1ca6513053df6034802a9ef7214c3e285db140a281c4b0896514a62924410867f0fed3de62ed89e514ca2812471c8e31d2125be4f6868f12de28827bbce8f066e3a327bac6bf097d062e0c58e948aff15fc09a44db8dc215dc26d4f73930e3dc652c89e89edf1f6c7464f6d8f463a4a7a1c1411e8521363ed8f4d10993d567aa8e849ed70da44264f69909a3a72797c007000a3cba7b3cf571d093d965328a469ec7296451a4eef80d20a9c7774f2f8f8e3cba7b0c141066e0e4c1904f5f89da1c427a0c6c71e813d762bf8e929eb70e8c7ab4f59864a0f427abc0690dee0a427aac06905213d4e3e28f518d523d3e4b28a1b0d1d3d3635d84be9e97001c00287c906253d2653389b49e8f050419b839306353d163788ef09e871f6c191498b92de262a7a0c8ed0f093cfe02f8f3d85563a1279dc6810cfe232446f874f0f1a3a7a79cc32702b13cde340867f1e6b234415e87589e670e441864f318d0619fc2d8882a9e5f0ca41884f2d94ce2612795c853104d3ca62658517097d3c2600f8f0882bb1a7c403415782ba00140ab4869871e0a4223fc47f1d1514d64348e9c8a6314c430285349e4f1bac3cd87329e4b01247434f2382b63c86007808e9e3f0cac0ac497192e625c278ec4bf0ac23c6678c89e49e370bc40984f1994ca27d26d2cf191b4a391c4908da09b4b247c4928da49e33393472289231b453c5e18d8e8c9e2b0bc41768cdf124a32d2786cf0d1d313c4e4158f1194b63c3e51c89ea88d311a47484f0d8dd61e6c3c04f0b900e3a6a784c6f1051919be3378e8a9e0f3c1c2ae855f1bcd3c1e5be855916c9065e0cb8e889e0b299c4f34f039d1a0e647474f018206034a77fc333067a09ea77ec02f00293bee238889d07a53be60188ec509ee3bde4f1808f130325cc4c04ef58d8e149c3ce877e9de71acc3d688ad0e653bc603782cd07460a42777c39505113bb60db81549dd705040154ee98f5a3a5a773c7db0d493b9628187ad0b353b8e3e786b30d493b862d481549dbf00b401c84ad0b523a2276dc2a3054a3b6a76ec2a705523b6e7428ec51d2d3b6635386ab1daf1a9476ac6f11d2d3b4e2d484ac9da30c9c0a94825904a1a1c4144ecf913216ac3f887f50d520cb4766ce97116a3a3a765c6c10a2e3b2602184be9d8f1b0402185b109813b1601884f70d5612aa761c67f0d0a1c62760c6830d161c6275fc33f02820c7a75ec367028e060a75dc6ad0b4e13cc2534eb98dd21e2c75041138226166a75bc2bb057a3ad61468eb380de3a1a758c329065a3a347448141007200aa757c39f00e60a3a756c46f03ce10fa755c049023607cc07a4ea9871e0e44746836f028e0c8a048c295037a0236046800301213a9e07f8113024a3a1c74582bd01af079c06ac0d50012035a752c4ed09ee166c751c1131d093a8635584f10e21) (q (ReplayFast.packedGroup 6 0x3a3a1f9c3f31d1d0d561d9814f0fc20d521f3c3e71d1d0d2674d8e8f06923a221fdc3fb1d1d0d1674783451d110fc61f88e8e87cb0f94747416582ca3a220b0c1611d11088e1118e8a846708cc74541f183e23a420cfce95033e3a2a0e3ce8b1d12071c74241859d120614745410f9d16043c742423184623a2a0e5ce8f1d0a072c74541c99d1e072474441979d16065c74a46679d26199c74546719d3e3a2c3388e928cdb3a2c749866d1d29046e7458e8702363a4a755ce8b1d0e3aac74944d78a72135a35cc7e10dfa1ae226cc5c509b1134e2e2853909a513762e2853909b916762ce8e928beb17d474a46c58d8a3a72363ce990d8e3a72365c6cb1d391b263648e988f9f3a6c3e78e9c86df0dbc74e4f6f9ede3a72476ce9d1d2223b474c45bd9d3a16f474a43739d220dcc74e48639d36218c74e439b9d1e0e6c746432f9d1e0cbc746435d86ba3a321b4ce9d1d220da474643939d1e3a341c98e909eef3ddc7444f6b9ed63a2275ece911d7a3a323bfc77f1d311cc63988e968e6f1cdc74b47358e6a3a5a2cdc59b1d25044e7438e8502263a4a752ce871d4a3a4a2ccc5991d251c863908e968ae315c4749456f8ade3a4a2b9c5731d2515b62b68e928b13162474945878b0e3a4a2c5c58b1d25026604c8e848a0b3a142828e9689ff3a5c27f8e9289f33a4c27c8e96815702ac742472d8e5a3a5a395c72b1d2d16162c28e928a1b01dc37e85390a19144603b86fd0a721442054c0a91d09027e04f8e8489fb3a5c27e8e8489f73a1427d8e928a0f1bf429c85068a073a5c74285031d25160e2c18e928b03160474942b98dfa01dc1d982b891f323f439e8813081e23e2366c73d10261b32298c0b90e7a14e429844d58b8a14e426a4eaf9d5e3a3a154ce9705523a3a1d1ce8d07463a42778ce911d1a3bc474343959d1e0e5474842cd859a3a4279ecf8b1d093bd679e8e968def1bdc74c4ea99d2e3a1c74e8e931dea3a621cccea91d390a9e00c82a707320a22802c4c90b623eb27fcc0190dee3fe2801c59f0b3613142898ec89e0f1e1c3358f070b2a144c75343658d7a23443a8435b86ca0d6c13d5001857603ce0798e8686bf0d7c1b6827a9fff386c0ad4ffd94ca26427fdc37b06a93fe6161828c9337090c09d87c706560c3a4b9c973133525ae192832b063d212625689df12d629344cb8fc71d921a1c36087f71d3a213c4244fc7801605627d6c4ad1cbe2a9a1b7c36f1d193e3e22e88f50c2608127c6c4ad1cbe12ea4a9c9531d3d2bae1218aea9e0f1e1c3c4859f0cd63a7a764c4ad1cc312fc72fcf8313b1397612188a11a2d396e2fd85ff0a6d386e4b08990874f3a341d38e90863f0c7c7464e198d7a3e8a70bc35f1d1935e62788f8e8e4b1c943e04d778a2a3e326b7cfad1d39349e25784ad09da13242cb866b1d2910362068e8e9a4705cc1204d1b86e20d8413d4d198dd21e243884d178f8e04ec19587f91eca0c42627c015148e310e532895e97f3227c23a8bd0908b211474e444988923a425fbcf071bd12fd61ac8d569087210c74e4bf38dd21e2444f871297cf212474e4ba3864e0c42576c6c1097d0c861908e8c95531afc5544aeb8f921a3a574c6930d222344466877b9d321dec74f4aa98a363b22222c4451d2123a61ae836b04f5102e2058e8e90973a744748e9083a33a74746836f109102d60168033016a074474447ad8dba1b8439a473b8d7e1e1c3d68aa90ead0ade74782b71d090b4636b86e10ef901be168806e826704cc138812e83c701cc0d5828e83b3078c30181d88e6f1cec349873681db006c01280ac81d303b4074802a80930124032802a86370d9c18d48478d321a7c42147a3908e1a6c425477b8f461dea554c5151d252a9e28984bb097a1afc0218e990a4e3a1a543c4e10c8a1852540c18503121232485c6010bf623dc36388f48e5f0e2c49c848e8e471f5440444a389461c8c5d7841f17451c8e21084231735128e5e98bad086e2e72250c2810d4906a60d481ab0521025604a81a903c111560a581ab06410ed635386ab0d5a3a5c74d88b70e4e1cbc39188ad11723a7c74784a1093e128c1da8455150224444928e611cca37cc575890a95033a7c1da845508ea3a2c1198e5b121e2ba472e8df11cbe242e3fe838d1ff9115623a8e8b0466248c4908e5a8783115474643b59d3e11d474584711d220f0449189211216396c116823b1cca37cc6268bf50c7a17bc1da86731aee15d422b8cde87833a7c543892515020f044018e5c878334841e08bf2950f2a1c69183c117e92a1e4018e6095033a7c23a8e8b047608b42388e91121e2a043ff88031bea39a45fb8c4f15da0ed43528d791f8e2a9a540ca8117ee0f046924a818be21ff41c68a8107822fe45ec8a871ff12a065548d271ff23442250c6ab1d2e1ab474d88ad1d3e22e474784751d1622dc3538e1704662a042508e191242386c4018be30782345a540ce9f08ea3a2c1198a8117ce2b7c6ed8d1900b617bc3ff86a50dae13625f3ce9f08ea3a2c11d822d046611c4748890f124238cc5f38c431bba18f41da85ef0ce635bc2ba8aa788ae2e02540ce9f08ea3a2c11985f10ffa0e344018d19121e2a041e08d1b154e3fe46864a8197d62a045ea8ff99ff61a9268ccd1907822f9270bc6ab1d2e1ab474d88ad1d3e1a9c71487fd071a385c2508fff15be) (ReplayFast.packedGroup 6 0x3a5a35ac6b51d2d02be0578e849f033a247dd8e8e8147028c74245019d2614047424eb19d623a1204dc09b1d09029e0538e849dbf3b7c74240399d1200e4742409d813a3a12034c0691d09019674380651d091b0e3618e988ecb1d9474c47a59d321e9474f479f9d321e7c74b42c385863a627b6cf811d31238e4718e9e8a3f3a6428f8e928ebf1d7c74c475d8eba3a623adc75b1d311e7674c879d1d250b1e1638e908f6f23f437e873d0a721eda3ddc6fd0e7a14e43dd48bd91fa1bf43f088bc917f23f41d987e10dfa22fa3b8c7711d311dbe3b78e988edb1db474c46f58dea3a62377c6ef1d2d1bb63768e968de71bcc74c46eb9d321bac74b449791fa0ecc1038496889b113474843f787ee3a3a1efc3df1d1d125647e8207081e12524a6c94d1d3d253e4a78e9e87eb0fd474743dd87ba3a3a229c4531d21123e47e840f0766123a112c2251d1508ae1158e8a88fb3a4423e8e9e88ef3a3c23b8e90927f24fc74f493992723a7a1f1c3e31d1d1236103840f07661232248c8fd040e103c1d98490892723f420783b3040e124a1fcc3f91d1d08f611e8e8a846f08dc74544799d1e3a2c23c8e90847f08fc74544819d3e120474743e187c23a3a49ec93d1d3d113e2278e90926724cc74f44899d3e1224745495192a23a7a4a4c9491d3d11462288e9084830904745459f8b3e3a4a2cac5951d25165e2cb8e92928f251c74f495d92ba3a7a46dce9f1d32236c74e48b39d2e22cc74f4935926a3a7a337ce9f0cde3a524a0c9411d3d121e74f8e8b090e3a3a3d9ce9f0f663a4a3d4ce9f0f523a5a42fce9f1d3a217c74d48ad9d3e3a5c4568e9a90e73a7c74a88731d3522be74f88af1d35219e74f88671d3921e674f88791d29237e7488e9f11be3a7229ace9f0a6a3a523cdce9f1d321e6c74b447f9d3e11fc748447b9d3e11ec7474ecd9d9a3a7a772ce931d2e3a147728e9e9dd33a7c7748e929e373a7c7b68e988cd73a7c74a866b1d2511862308e9081fb03f474345b99d3a16e474a48dd9d3e237474e48e19d3e238474c48eb9d3223ac74e45bb8b763a520fbc1f71d15080e1018e868b83170474e48ef9d2223bc74e48e59d22239474f465f9d16197c74945239d32148c749465d9d3e1974749465b9d3e196c74a46599d2a1964749450b80ee14e437e850a918f23f43f083b30dfa231a461c8fd0dfa0ecc46148c58dfa0ecc3f088c48a1f01dc37e850e8a1301dc29c8508846b08d474540e381c63a1a06fc0df1d0d08be1178e8a845308a4745423984723a2a11dc23b1d1504b605c8077040e04b209ac2070a7202e409a413780ee14e410381368267081c03b8539017204ca097c0b90a7201dc103812e826302e429c807702613a8e05c80770a723c6a2bec57d1d25047e745811f1d09045674581151d0d04a674981291d1515e62bc8e92814b029474245938b263a4a049c0931d0916462c88e92824b3a2c74981251d0911ae7438ea31d25048674281211d25037606e8e86822f3a4c08b8e8688cb119474843b188d63a420efc0770766081c0ef41e1829e01dc1d981e083bb0ecc0a7820703b90bd620783b305ea0ec23b9c7731d311d9e3b38e988ec71d8c74c45299d3214a4743452b9d3214ac74347798ef23a62078c0f11d0d1dae3b58e988eef1ddc74c452f817214e429745378e7a02e429b453381721cf429c85328a5b1cf429c852c81cb039474340e181c23a1a075c0eb1d0d039e0738e8681df03bc74345219d0e148474945259d26149474340f781ee3a1a191c3231d190c7618e8e8c88cf119c7484f0d9d3e3c3474b477d8efa3a623c0c7811d311e163c28e988f071e0c74c40f981f23a1a784cf091d2d3a9e7498ea71d091e8e3d18e9c8317062c744484190823a72417c82f1d3920d641a8e9c907b20f474e436386c63a7241cc8391d39117622e8e909c2f385c74e43779026103c17a8376862b0c54746431986323a321b0c3611d210d9e74883671d190db674e836d1d19116622c8e9088b7116c748444b88963a424aac9551d3d3b3e7678e9e821b3a1c0868e8483f33a4474581f91d0d0b5e7488e9905ae3a1a293ce991d0e149c749404b80963a1a022c0451d0d0d3617a83b3029e0d321a9c14f0fc20bd41a941a1840e17140a781a086a30bd41d987e1029e0d4201fc14f00ee00fa245ce9f09163a2a3dace9f0f6a3a4a3d7ce9f0f5e3a5a241ce8f09063a2a162ce99058a3a1a08cce8b02323a1a15fc2bf1d211e9e74c87a71d251ec674b87b11d25048e74581231d0904ae745812b1d250476749811d1d0d044674281111d0d121674f84851d1d049e74281271d250b061608e8692af255c74f480990123a6a407c80f1d3520464088e9a9017202c74d4f279d3e3a647938e96881310247474407880e3a3a202c4051d1d1cce3998e968e731ce474b47278e4e3a5a394c7291d2d02860508e8485430a8474742a5854a3a5a14fc29f1d2d0ab674782ad1d090a6e14d8e8e855f3a5c1578e8e853b0a7474242b19d2e0ac474242b39d1e0acc74242a385463a1215ace85056a3a5a15bc2b71d2d3b7676e8e8e8fff1ffc74d43359d1a0cd4747433b9d1a0cec744433f9d1a3a2419f8e9a86733a3c74d83391d193bfe74d8eff1d190c5e18b8e8c86633a241988e8c869f0bd43f083b3069d0fa61f48e8e87fb0ff474743ff87fe))) (q (ReplayFast.packedGroup 6 0x1f866918e8a87673a7c74a8e931e0e3a121adce9106b63a320a7c3b30fc2053c7fd481391d23a32103cfad1d2502e647e8207102602e47c7473d8e7a02e472d445588aa3a3218dce9106363a321e0c3c11d213a5e47e83b3040e3f8a168c2d11d31211e4238e9c8e773a7c39d8e9692173a6c7f38e94881f23f4207890a82bb3a6c0ae8e968f5b1eb474b4e899fd63a4268dc8fd040e0ecc7f240b59d1e02d47424a818766103c5408e888e4b346c748453991fa14e43924e879d3e3a6c74b8fe11d292ba65748e9281d303a474340499d0e01247424aa7954e3a4a391ce9b0e463a3204ac14f07660252076c0ed1d09349e74f8d271d2501be74c806f1d0d1cbe1d9840f0e5d1dee3bd8e929f6b3a347ee8e9a9dcf3a347738e9c827f04fc7444d6f9d3635bc74f43379d123a3474e83371d1d3d867448e8f1d1a3a6c7b08e909f533a4c7d48e9881f73a7c74e8e991d2603ec743471f8e3e3a5a45ace9f1d1e22d474b41419d1a3a2474881411d35171647e85c50a723ed27d7cfdf1d193eae2e288fd0a723eaa403c8071d351f6e74e8e910fb63a327cece891d1e3a7c7d78e9a9f373a247478e9b1f963a5a155ce8505563a5a7cacfd31d1d267e7478e9b1d3a3a244cf8e9e9eaf3a1474c8f571d0d3cfe79f8e968aff081c05c857e89b7171426d4f439d123a347a18e9c9e773cec74e49599d3e3a3c74b89591d153e4e7ce8e9e9dd73a247758e8c9f173e4c74c4f879d163a247428f871d0d3df67be8e849ecf3a1c7cd8e989e833a4474e8f411d313d6e7ca8e989e8b3a447468e991eb63a12779cf671d313bbe7478e851dde3a42426ce8d109a3a72440ce8f11023a22771ce911d2e3a1c7a28e8c8cfb171410388fd0a7219f2116c22d1d15089e1138e8a83eb3a2c0fa8e9084033a441008e8683e73a2c0f98e868cf323f429c82070cf119ce2e288fd0a7219ca33bc8fd040e171433b467b840e171447e85390cf523d647e8813081e23d233ac5c5040e14e433a46659d26199474f46699d3e19a474546639d2a198c74f46619d2a1984749493b92763a7a498c9311d3d23ce47e873d081e204c47948fb8e7a103c40988fa91ef23f439e840f11ed23c647e873d102623c20fdc1fb1d0d07f60fe8e9083ff3a440ff8e8683df3a2c0f78e8691af3a7446b8e9e91b33a7c46c8e9891cf3a644738e9c80cf019c742407180e23a1a036c06d1d0d01ae0358e84873b3a3c1ce8e8c875f0ebc74643ad875a3a321cfc39f1d1d0e9674883a51d190eae1d58e9087530ea474843979d220e5c74743a187423a3a3b4c7691d311dd63ba8e9888bf117c748445788ae3a4206dc0db1d0d16fe2df8e9c907f20fc74e45b59d2a16d474e483b90763a72419c8331d39178e2f18e948bcb179474a45e18bc23a522dbc5b71d29170e2e288130b85118e2318e90910b17143f088fd110921fe47e88130fc221fa441c8fd102617144414937926e3a7a4a1c9431d3d252e4a58e9e906f20dc74e483190623a7243ec5c50fc2204c47e887c8bd717ac74a482d905a3a722f6c5ed1d29179e2f38e949d7f3a347448ebf1d351f463e88e9a8fa71f4c74d480390063a6a43dce9f10f63a52437ce9510de3a72435ce9d10d63a7a1a1ce8906863a6a1a0ce8f06823a6a199ce9b06663a32432ce9d10ca3a6a43bce9b10ee3a521a3ce9b068e3a3a1a5ce9b06963a2219ece8d067a3a6a01ec03d1d1100ee01d8e848f7f23f439e85390f7d0b6639e80b9081e0b620e0ce8b03823a120e1c1c31d11074e74481d31d090fae1f58e8e839f3a3c0e78e8a839b3a2c0e68e8483af3a3c0eb8e8483ab3a240ea8e8e838b3a3c0e28e8482c7058c7444097812e3a12496c92d1d3d25164a28e9e925f24bc74f48a59d3e229474b48c191fa1f841d988c091533a3c4548e9a91473a7c4518e9a914f3a6c4538e96916f3a5c45b8e9a8ffb1ff474d43ef87de3a3a458ce8f1d3e22c474d48bb9d3622ec747440188023a3a45cce8f1d2e22e474d48ab9d1e22ac74b43ed87da3a3a05bc0b71d0902ce0598e84815b02b474240b181623a12406ce9b1d3e3a5c7798e92829b0534746414b82963a320a1c1431d1104f609e8e88828f051c746440388063a3a102c80d1d3505a60b48e8883b7081c05c840f040901de0a78077040e076a0ecc14f00ee0ecc10381d88bdf17bc74a45f18be23a520c7c18f1d1506260c48e88832b065474a41919d16064474a45f38be63a522f4c5e91d29066e744819b1d29059e0b38e8882bf057c744436b86d63a32165c2cb1d310b261648e8686e30dc4748437586ea3a7216ace9905aa3a1a169ce9105a63a62436ce9510da3a72438ce9f10e23a6a43ace9510ea3a6a430ce9b10c23a720cece8b033a3a520c6c18d1d1500d601a8e8483333a240cc8e948327064c74a4187830e3a2201bc0371d1115d62ba8e928b1f163c74944d19d2a134474944cf9d2a133c749458d8b1a3a4a3efce971d363b8c74e47d98fb23a723ebc7d71d391f763ee8e8c8fab1f7c74647b99d361f5474647618ec23a623ccce990f323a5a38ec71d1d2d1bf647e873d0dfa1ee23dec8fd0dfa14e439e87bc8f8323f429c86fd0f8115de2bb8e928af715ec74947ab9d2e1eac74947a19d321e84749480190023a6a402c8051d351ac63588e9a8d6f1adc74d46b39d361acc74b46af8d5e) (q (ReplayFast.packedGroup 6 0x297c46083ef07fe31d463482f70b5a220252fc16f02a2320c48f8c85110e191463e8a9710021ff442d88f11066218c511c5c718fd216e3b9876d0d49154e63e812f0ade15d463c849d18ed154617b8c68834723dc0ed8526816f2e9403f80b38166006405b416f98fa05bc63b81a302a204bc2e885d51902154c642416f8346054409785750ada15e46408fd3164631f42e385d318fe321442d85ab10061ff4458817b18d205bc2a8485b82ea0614317c20f1801068e0a88c83025e19ac64081a30ada15e42f485f318f22c8c63f8c850c3218bc36786551426298c530857f18e218d40c8457f86f2207442d41a3825e19ac2bf81a303db16f42fa41a3834631fc097866b190206440ba8c01041e2c8c2b98e9c834704bc33581510afe256c4ae88870c8a32140c88c810c5e20746388635164615cc63c86190caa284453689a1031605cc600820b174a3a640d181e711f6149a0d1c173180231d40d1864511c6116c0f685370df60a2a31ac20f02e630022bfc8730ab73fe463e455794461a3a2a9c56f12863f4a2a8c327063d151622e88f9106914f640d8c70834f32146408787025e32244848ee912ae1ba435488990e250546097857718ee15c474d412f825e31e40d3855118ee155c80985ef032e17cc6418c8118fa1b842aa8b2305e216b427886b302a21efc456854482a3069c29e8c7b025e154463b8557032e31f42d68c7902a2404c64185f30ece3a322a8c1a7025e31e42a685510aa514f60d3812f18f214f42a08553990208ec59141a78aa6069c6404553825e31e454b864f0a7a15542a9854d0ca631ec5918c8318ee015c17885f3026e04d474a8c7d174a026c811815f0b5a13c445686b30a8b3c2c34f8738834f04bc74e812f1fc2016c80785ee82a304bc63c815118f614f429f853b0afd04be2ad8c7f025e05ac0d386351801069e2ad8c7f1d46069c6408c7d0b4217c464285ef18ee1b442a2823b0c4604bc0b68c7106f220743d185b30c7a280433c8a6d14be216a0d3c12f0a8a3eb47e5862b0146069c03b815e9f972e94105816b18013eb60c88ea39d463eb46404ea3825e156c63f854500ae188c11d86750c7a322409e816d034231c41c6881f0f4504be2ad8c7f202232147e5812f190217bc2638c768a8f299c4d2412f8a8a151c04f8a97025e31ec28b80488a8f15140978c7b0a8e320c1788057026e06423f5c6290a1904be32590110a8a1384812812f01ce0374284850b0c521c7c3f5412f80ae04bc751900aa04b13842a28a970146027c5d290230a5e191c600820b0321408e07080dd00553eb62ad8faca023151402b90110be217cc6408c770ab2320c1789023046204dc0515023a02217c464085f318ee1564641854505e2150c63d8ba503223a5602b820b026a3a52808c55b18fe404463b85c918f940462a280570dc613722adc54500ae054463d855b1902150c2a38c7719061b8426e85e88ab7179431186390cea08ea2a2cb230ab6054463d85490a8a152c2bfcc8118ee320c80885e48ab72c8c2bf8c810ab6157c63b8c832043016c37084d6a03f211c1464e8589c214222bfce85164615fc63d85450a9631dc8088c82a01f1b8426e457f9d0a188c591900f190615742bf501d80723df280dc7d31fcd403e31d900e9d0b188c59185ef0be231dc2a2855d18f6320c31d8e85203319e40c85017802e007c05650158d363c2a809c5530bde32022abcc792022320c2a9855719022c8c7f0823aa0231b84269500f8ce6252c742500d80b6136a0a8c151099a15fe63b84d589a609e426a415182a21794640415182a22c8c2ad85e918ed0546320815100ae40343278c810cea189431186271fa631f4178857f026e03747fa85a9007140360a880570bd2179463b8c810a9a156463c8c8305e215fc09b80e5014630041058ba482a319048068c77201e404411d82290462065c2f58c8118022e946428c7d0a9a054463c8c6909c214b429787670ed6043c6448c5f037a10dc484846707d2255a808c23b2015403e8068c7704763e3c640500d80b208ec2f484db20173204641855318f2157c59184e10ab231dc02c84d5190632042a98c790ab231dc2f98197190a31f42d6891f12ba18a428388aca013283c5165007915a1cca29cc6d90a71401663b8c7b096231fa801c7871e363ba43748715144a3fee5328a190d7e1a3a7f5c56f0ae23fac2b68c771902138430a87d318fa17447fcc5ad03153fae6418c811112223c64389191f113f9e3e886149fcb0c940ad479394b2277425547918eb61a9212ec25904ba1e5212dc79104b61e4a7f1c13d007201227f0cc8318f23f4c29f854f0c4a31ec63b863b0cea17ba7efc89d0ff53f764b180148f073c6c2ce47818f061a643c04fd3990631e464387090e6d3f2e2e58c7c9f7731dc2ea8c7c9f5b31fc2e38c7c9f1f174463e4f0799061a6434888df10621e343c48c850e6a247c74fc56f19013a6e74d8c789d3b31e463b8e9b893a31f274cc1ab07de18b40ee4e9581ca3002749c2f10afd3a4651084ab1d1f283c4f04e8d990a31fc64488190d8e3a2e3e788428fd7321463e8c870fd61acc399869f1e153a166428c7f18fa251449d8c8719121fac40c87cf10861a447854e5b85d60b9c4ae42a79d1e3a341538e849a47401474948fd9ff23a62474d0031d250d7e74e835f1d19) (ReplayFast.packedGroup 6 0x5d43174109804a060a027c0e9009e24c44968c81190a11640a8810918f6068c5098a6314c2042c63884b102f631fa0d1c151025e03a4027893118f6320431886550c2e31f2085c0e9009e24b46428379125e320c367855b10b904260a88c7b01d2013c4988c810c6224b4642892f19061b3c0978c7700b6133c2f48c7d18fe185c32a8a13142a298c5218a61131e29042bf8c7106fe04242c2810b04ba3fe442e410b98f203a4027892f190624c40a88c7b025e1d1428d8c5f023a3a94129827b1daa1ad439a410998e203a4027892d190a24bc64186cf1262320444c88c902a231ec0978b230b360b7427687950f2e1d1439f851b0d56317c38c845b144a28a45328a59139627742208ec5041e0422027c15118f604bc64381a3190a14f43358c8112ba18c430d8f1b1dd219545088a6d1402013c63b85e90b06164463e851b18fe31e459180b70b4213dc03280b1002e03d4111863518e220742d9404f825e14f43358c8102a231ec3188c870c36195450a8a43131e284c5318a61034625747748f1b190a2a5426286d10d5617dc5918597009e13b4801851b0fc6217412c8379021618d463845f7825e162c74d453d83463214074812f0a7a320449d8fd30b023eea29ec1a3190a11662e98c7c8347068c63b85f3034f016c29e41a398fa03a449b8c810ba23fe443940e98c3203a463b81a31902054463d8c890c6e04bc54a85f7190a256c36885d71dd2069c63e86170caa284c5318a6110b2127435587e52005069e644815118f604bc0d185f712b63c6c3a68c5f01d2320464281a7103631c446884591802083c591858b1d3917de0748151200a03a463b81a30bee32020d3c0e9034632240a88c7b025e069c114859d0c323c6c30e88d10a3607e230ec12f034632040a88c7b191218dc0d38223174a187407486190cae284c5318a6118ee1c7464286d10bae065c42c85ad18f91c760748c77034632047c7853483d7046c07c41a7980203a464481a7086a07c40bd8c70834f1864600815118f61c740f58b23018603e430c871d03d6069c59141eb825e07ac092471d8c3203a463b81a3190204bc0f88f1b0bee256a30cc0e918ee068c6408c89121232140f885f79f1e17aa0f5cc8902a231ec09787411906162c77484f718f1069e600815103d631ea074c15118f6322409787fd0e821d346418c5f0b06164459180b701d223440d38223180207ae06182cc834f32243fe80e911a204bc0a88c7b0e82320c2c88b230e9a317c0d18c81041e300422c8c71103e05d463f40e983463204097815118f632243fe87411906164459180e9034e083c600851b0401069e074871d03463204097815118f632243fe87411906160c63c86190b2202dc59186370cae088c5088c0114da030c4d08a6b03d617dc46940e980b604bc0a88c7b19121ff43a08c830e3a3ba42c18591016e2c8c3a68c5f034632040d389410a6a21ac42f8c87114203a41118c0101861d2e7598eaa81d32a5c10781a11802058c0af8f81020203a20d3c05b025e054463d8c890ffa1d04641871d1dd2160c2c880b70e9a317c17286e10346255c3168837034a088c0d381df00d2288a0d3c1a30e3a255c642812f02a231ec64487fd0e82320c77485830b2202dc3a3874b152a22c41ff81a70d5231a451287e7147f299450c868e9447077c4f8c1dd02c602c241bc62d1646054463d8c01018610bc21a8c7518e222341f781ab05ea2314141835f062a03d435b801704a11c760a88c7b19121ff43a08c830e9a317c17286e103463204481890911961bf46438c850e3a2a5c2f9838d110a1f7c63e883714451ff60d18c811912054463d812f152e27c448689031212320c6438c850b0616443708b23016e28fc2f9838d044622144418c010ffa200436380c30d4a1d7c07c4a3f8ca217ca4f8c12f0346016c78d895b0a7a17ca12dc4f704b5235634387f08a7b1b8c26c41a382a231ec6448637025e068c338865d14be16042c6858f18f23f4c6418b23016e137c4a1874105ba32143c086cf0f2a28fc53689f114d614740618c01034a076c22c853d11a9297e63b812f0346132433541a3825e068c64185870b1a3a72390c677046502de59180b718f1154e1c68884834732240978907190a068c2c08c7703e213242f141f182a240120d1c1510f0e31ec64487411202321c3128907190a04bc63c8c7d1d3a163c37185ed071a220c3638fcf11161bac46184f70b523e04059416f8d221a4c7e74151825e0544641816f034632244868c810ade15d474e41a383e205bc0a88c83025e191444381a30aa6320448f8a5f190a0e0441a88f111ea21fc293877908ba1b8c62f8c011d3a03042b98b2283e305bc0a88c83025e321c7e989191d3d068e638864518fa05bc0a88c83025e221c2a98c81123e321452f81f111ee23d43bc883318be31fc21284310b8e31d460081af034606420f8c16f110e154c0f887211d3a18a445e872a8e4331f42d3816f02a2320c640891f072f17cc64241f182de054464188870aa6320448f8c850c8a31f454b81f110b61e244788f0710661a9463f87210b8e17cc74e41f18d3e3a345d288870c8a05bc0a88c83025e247c642882d11e21de474a85730c523fac59188c1072e084c0f884609d2b05440978c791d3a1cd42bc84f701653a364438c7118fa05bc31685531902)))) (q (q (ReplayFast.packedGroup 6 0x194c0c850d7915a254a86acf250d663b5475990b521a61b843df84d7115a21cc135827500aa1ce415490d5027a00ac3518f0aa1ab0d3440850d39daa1acc12e8735114e22b477a878d119613cc718864511e1434602d84d6a19f22b440850cd9e7a3c0c147869f0641432e409831ea1931fdc1948eeaa18f22643f84f359e6a43160a3836707460c8a861c6e921831aac57550bf895642f6019818a990b13c46428ec4a1770e8c14450b993c6260404550b794b2295c41150b59d663b54160829f05193af61008ebc94a7299452950b39dea0a3c78190b1865a2502857c8b7101d3ede7db8a36a15b3cf4056440b8f161ba43e482430d7a13c43558e9115d600c40198a19143e299451c8a2513723ae438a830f0626226414983cb064a0e3c7c0840aa1570aa414550a99d6628522fbc2430bee0c3a853c8731e1542961668ed51d69428e4bb90a1887a272e53289ca83f307e474e509f84860c9c0dc830f1c36054a84ec6bd0f1a426e465874e990321446405099912623ea84bc02501e5425604381bd0551424e14682e9026d3a4635e86e909e21aac7488aeaa12311fc4ad508f902242361928152a11731fc3ac45059daa141270cc6bd0dd21aac70c8aeb211328d4843ca59143942167de89cea107188c7425081915a097283fc13316e941f63e486bd11a20d644118fb3133541ee154828ca0f306a40d95077a036019c015507580be0222839c9f712f3299c4bc507185c2256a837cf031e2d41b60e38168a0d704f480e416b91c605aa834c7b906ba0dac37b8fd30c6a1adc1618812a0cf06bc0ed506580d204ec121830f06260c9c1c79010a0c706e410b5061869222c47ce905f8d2a204282ec7b91d7d416e37b8634a0b30b0c31a50578322035e08280d6a0ab0bac3e05053800212aa828c26504ee0dda7d3c8551f4d413e45c825c8a0b3bd42824fe7828a05247f386a48a0b1acc45b85050e71413645c8808a097406c352504991721cca823c8b70a0a0972822c3250805310e1c78c42a087070c0e986149e8b0b3c7a25041864a0cb41c98f16a07f0e8c81ec2cf051540ee3ea85a4874f0e9c3ee8322a0730aec034828ca06f06dc044498f8276263a81ac1b902b540ce458848712b940c60d582f4a05f3c0c144502d8ef2210a815c325101d40a60f980f29f5b1f3c46488cf1f59409e4ec902594ca28c212cc4f30206144c7e082591d8a1e3c40d502380ca043c0e080ae8363019415d828d1eaa019479e862f05ea03cc0d8809d2045404e79e828ca0233cf4147500f90be402e4568f0aa00b0b943df500389ce3d527f5c7cf10be237c4214fe18c763eaa4feca0f13f93f4e37b86a49f9704f47be4fc18f9e217c7ddc8db10853eb642f88429f1f1bac3ef4f4791721cda799c2df05b13cb64da8f4708713c1e3e3824306523cca775c2a90e6e22647668ed790ae1fc2751c1e70202035274fc069015d3a7616680f29d371bdc3be45478a8e264a74ac06501613a367668f269cbb03fc08181cb01d936c631186749913224447b4c858206206e4ed881b0ac932063e382430652227415587f31eca0c3254bc039152d31fe76a8ef51d6d31f676a8eb698f3226c68c4757857a1e3446787558eaa1a143ab4c7780723baa63ac5ad095931c609c8f6b00660052634c4ed1fe90d16075802a85670d1415982508c6b01a4146829d0c69310e1678ef2980304140cb4ba585620ad413d4a979f020adc7fa4a958f1a194c2b44a159daa2852536cf03064129ae100818294c706d40aa4a6186563dbc4b54a5f856e1cda520cfcd0fed288e1958a10942b0e3c1c88a1385520a3a2d0c5a1149d28462d680330d5a3f542564a0194b227724d0c6a91cb9263e19589418b5a00cc3568159095a24de22d8996925f016c2f9838d034106b632380eb035a076a496c64f007213cc0838ebb11a7158c42ec81b13b5216640d8a26906f117427987fd8ffa276a40dca6713ed1ff653389f70ac11f9e02c81308fcb18ec33a47e39f0202ba3cbc8b9101d1e5600a874d9886276239fc45d00be040c4ed8f2d01a11c8677a828c8e3b090c42788630f8e0ca444e86ad1f820c4222ec4f308b91b463f989271492299c53846cf85de1efa32bc6b31dad19562d38db08c6f071c0564635854609ea317c1af05e91876167877c8c371a547b446199d6600aa30bc7cf10be2f9a2fbc9bb0b4305642c5ca0f133115fe77a87388ab725a400a4551898a134a29ec5a70315134e35685ad0066266c7eb84ac88bb00c4255445b9472277a22cc1cb01650e5e15b873886f31b8c26942dd85521cda12ec6b30e61096676a87de8447016426e41f180b606820d1c53511be1e8a0b5c47f08d1042e3718884816f31f408581a3190202dc0b58c850ba617a20b5c0b703463204085804f01d220cc2f386e30ca2063c44140b7834632040858c7d18fe171c1cb812f021631f40d18c8118fe171c02780e9123e24546418c870322062c2c18591110e16b459180b7041e18b474c8c0118ea19240b9816b034a07c463881dd0f9e0ffc2a883228347042c0d185ee83e3013c07488f5103a117463841a3821604bc2c0858d1fa618942c780b701d218f4390804e821731dc0f8810b190a13242f5410b83e231dc63e804f0baa1794640891f1d3a320c63b8c7d0baa0644427812f0b0e162c64085f51646) (q (ReplayFast.packedGroup 6 0x133c2f49112a22f07ec07951139f5e277c30a8f2503f6060c85a8812a1ef0e94875c3670645434e51a9087a10e1a3a478c1b121a6218c3dc88f10a5a190487548f18f72126427390f68f6f444c47885770dc21eda478d113113e1e2437481b10f721afc28984c51c5e13c42ba85251ce623c44318f0b1cfa1a44484874f146a29644f484bb03a316bc0e848f1913e1e244658e8111e223e44488ef0a22706c43dc86b31a4b17cc785440b83621ee47b5833f06423c0c0d887b9067e3dac19084c5081622644468d250dd2230c4f081d3201300e40b44d258f720cfc3598be58be60812205c5f3101506c635f840b0aea15b42bc857703622f9480491090dd2444c44c88b10a26131488b885f064e144c26285a9006643fc35589e11f1a2fa469085cf1a49445e3558f84a22b265c0ac51098d6622b476a87309e0b3c144da500997ca06c420585210a4a15dc2bc856d0d7e144c26291090dd21aac7c287cf2226226445788a3116204fc88a89e18d563b1427b829513c2402438c51159f0a019487e849b0b7e1692889cbe5098a144c35f81b1081615b42bb91090dd21aac7c2885f0f9e44468858f0a9f0b16c45758f850975442645686b30e621a7c0d38f0a97cb131420585750ada15e42bb81b117ca144c4cc87cf02131ba43c481092211443664f8e2701022e227fecffd13c904263c486e90d7e16a401986ab095a3e3476489d90b5e01045328a310e9e1d4c46782bb04020dcc08480f2a213131487f910d22111f8e03280390fc5443644c910f00ca00e474a80af221a1002887c6ab1d8a13dc4f090090e21443601c8e951f0e346c32884751b7d4426884889f0692203c885c6dd1d0d44267178e7309ee1944883c0391f0d441677a90a4a203091c1a650ff84ea09dc26c50fd8072410c05750f589b2014402a802aa13f09c413984d897cb06c40d38be49da307cc1204e8780b613625f2c6b3098a144c0d889990f9e102c2bb856d02ba081445c8be500b60e141a68d3184da1362639c49b029216925f2c40b0aee15b4359815d116e22e445384c50a2606c44cc87cf040a148429285790aea04fc7928be50b7e185403681fb01e605940d9827d21f92f96792813f13be185403681fb00b6059c0b2818503061364057865108ea06ec1b9827309262f2a4efc49b0b4926de0b280ae90d3090c34183111daa3acc166886893331afc3e4885511960ffe2d888211e2212ea0d8c3ff136e22c445188af081615b42bb84a50d561ba429085250af21afc2628999031616f4193803302761f3c37488730d7e144c5f284bf008206440ca81b902a626444cb8a65147228c44ef8ec517d2081434886930d2e210c7f581b111921d625f4c34d048e093474a4be580662794532899113b2054c76281b50372019405980af002e006c00e85a50c2a07bc079827d036526662898aeb143628845338a0f13ce266425f800b000206440c58ba783723b424dbc40b0aea15b42bb83ff0af2131443989531192257425289b70f9e3c2c40586b70706062c1a6903307e60fc405984f7036e2e9c5f4870b17c926de35586e90d7e144c3e48aeb143628845338a0f13ce28cc4f084bf0e9e1d6476280410016000415d80650316064425580f30e1a1c240b9820106b2427c76e8c72894b1acc74343ff8be6102c29285770af215b42ba8513098a129469885bd0f121f3c4db818b07fe0814348884317ce221c47b837287ff0e1487f83fd07fe0d1c05984f721e943fe1a68247049a3a5427b8295193142261b987a2936f1ba43e782430d7e3c2c40583850d221a4c35b832510862f9c46483570e9e28d452c89e9136e277425f8ec500160194185818b071e0d3476e828e9a63129420585770ada1acc3e790fe894b1afc2898d2d0bd21292696c8cb0dd21aac3c48aeb0fff42243a744a59196102c29285770ada15d4880869f0fa2097447888b90ffe12940c583271a5a34c2880c40b0aee15b48804d2d923e34b2881ce751cfe245474051018d6643fe1028f0b11720e140c5834d048e43f676a8734894b1f247188e6f1cfe399440e84a503160644806c13b213d102e80690c109aa102a87dc1f321f543e631d852d0bfe19ca205d00d08161afc28984c510c643e42d786410bc212ec29689e513d213845328a59144a28d47d188c921e6254c44c8eb8a1f3403470c90f8a1f703fc07950f98816403456fc86321ce1e2c3e784f115be43de87190d0a1eb38a41c28d97069a0fd2879c78b0d7e13c47168793122a242475c8fa321e3409451247938d5613c46bc8f1d13f200043c950e38dba1b14352500da1c640348784e919d221efa878c40b10c6438c3e786e10d663a443df900a9d231b8474850e389aa438a877c2750699438e2f490e2a1db27d42b450e38816218c3e790e309c214b4875c64521d3210c36290d0a1cf139c42386450a59438e20588630f9e438a872c52d0c1e23da871c6b302ba081445c805b032a43560c584d704da0d32205d0d50816430637087bb1d2309c426b440ba1aa1ba435f8513098a102c2d784bb13ce299c50d90c0881743542058e1989c214b42fd85068817435428984c50f1613c470c8e911c42207c002840aa1ab135486a50e1864e06f40178152a1bf138429650dd915a21cc4a950d5a0424354270852d0c8a18ec2f990d721b71e344658e7521b3) (ReplayFast.packedGroup 6 0x144c79a50038d7e144c1d1847f12b6232432287590a6e0aec8014feb8dd21e2484d4ebf898a042455488290dd2031c3dc89e914b228d42898ebf06de1ee435f8f349053031c3dc84c502122aa44f48a59146a279453289d9137e14c42bb856d0a261acc41480331daa396c12e8735113222e414981bd1fd616a425683b507ae431479b83989fd70424298856d0aee1acc2628aa9018e1ee44148e5b1daa097445c81bd13ca29944ec87351db60a7c1498899137e133c2688fcb828e204c88b4829818e1ee475f833f0d6613140848aa913d628e452d85310aee15b45f2836f0f723afc1ab86bf0b62442442a88cb105107be46f9088818f042402186bf0a26131406390db0d5607bc2d480331d9107be08485310ada15e42628aa921b6279453289d91d8a031c3558edf1d3e07bc3e789e914b2273c51281c71f0243d45f990c31fd6190429b849909ce3f2c02890e309b1430e34e86c521863f2a7f5cfeb1f5a0af41c88eaca1eb0a4c03480b0a1b7031c0f787cf098a042455489e714ce258c29885770ada1acc0a6813d21b6190429b849909ce13a487190f4a1b70424298856d0aee131455489e714ce258c359814d1f0e04f406381ef0f9e27a452c89870086144c86d82bd22233a8c0c250db8a260dcc74490db03061b8c86150db8a260dcc7448be703061b14861c05109b13e1e3598e5a8363017479f80b0818f07bc26281090a6215dc2bc856d0aea144c0d885bd1552279453289d91d8a218c3e7824313d2296451a89e714ce258c4c880430d7e062c09d8033002a031c0c88ba711623b74405895d07e602ca5d3c13b174d031e37487890e9e1d4c46488cf018e02ec3d18ff716ba113458d4efd8f121d3a0d8caa913ce299c4b181b0829b090c021814c9cb73b5477a87349083017c77e41ef898a042455489e714ce286c29885770ada1afc28990c303de266488441ef8d7e13140848aa913ce299c50d90c312c614c42bb856d0363090c02186b30316053609d8033002a3b5479f8734821307bc08484d50ad9042672d810903de06c435f90db029a144c26285af0976279453289d909aa427c87f86ab1d8a15d42bc85771dbe21042d480331f19210642f87b91d7e1f8c7c3884106d212344ad414d8a26131435f90db0b5e12ec4f28a6513b2190472d81ef0362170c24d814d2221445e18f8323064a0e3c1ec51118d563b1476f8048a1ef1ee478550dba1ee04240f781b109aa14942909111115e228c7d790db2077126c81d50db9f5e436a888c1ef021243dc0d8885f0f72444287bce5b021207bc0d886bf0a2613142d884bb13ca29944ec87b9098a13543558ec50af21494290840b00ca3b7c7b5833f015e074c0e189df21ee228c30a50f7901e1a5c024509d821e02ba72dc109115a07bc26a856d0aee43da084c1ef03621ee428984c51cb613542ba856d0af215dc084909ca1ef3b5412e509d8a26131435f90f70b5e12ec4f28a65140a06c43dc81ef1cb6135429085250aee15b484e9117114e22dc7d7836f0b7e0c8c88dc3ad0c29445e2d486b30b5e13140ae884f0bb50d161b781471e4a0d140c150f783621ee40f78e5b09aa15dc2bc856d0aea144c262810903de06c472d84d50a4214942bb856d034e1acc3dc815d114e22dc87b509d8d661ee419f81a70409396e0f781b10f721afc28984c510aa232c2d884bb13d227ac52c8a39146a296c412882106ae1a0c3458ebf213a102e2d480331a4507be0d887b9081621cc0f78adf867222c440541ef83de16f40d8840b03de408c28984c515be15d42bb85250a421ee472d88af114643de7d789df21b7444c30a4adf8362102c0f790232182386456f502390e6402a0f7d0db03de38642b64ebd800212fa716cf251d7907be2f481ee878323ec1e041efa1b638b429085250aee15e42ba840b0362144c26286e90f72396c44c88af114627847d7806513be43f430a81ef075a0c820f7c0330dd2278403286ab0f721afc192911b14b2270c51a90f70e9e1d6415d9117097e279453289d909561c340f781b907b63c942378ebc83df019481181ef002e03ca88bc041222d43de46890f69cb721cc35586e90f721afc785880b12a625743498325067e0ccc464846d0066446c52c89c3146a1d3c3ac82bb1cb612fc4f28a6513b212ac76287090e1a0f4c1c78f549cb7010475e8191091a396c75b511b93d2265425f800b02a644660dc81909c5b436c20588731c5943ce25f8009011d38b686084f10d561e2c37486bf0a2638b456e90e90bd23882874c81510321ffe3ff868ea1b7102c43981b120171ee474cc6b320153a460da80ae881706c43dc840b14630ce450ec14714d91e5e359879692e325c400a48f194ce289a3dbc00b02a5102e74881b10f72102c2b684e10a5a18ec320864521b6218c874440b9d22102c0d887b90d7e144c26287b7113223c437487890d5627840328a1d10c643cc2bc8a310b5e12ec4f289e914ca29645128a3517e61d3c3a98293119e0aec85d4a318f121ba435f8a310e9e232446783690f4528c65188a65144a2fcc149836f028e06440598e990645287635f88cb0e9e28d45188a5914ca27a450e8a6f097e12ec020800d0b5e3af43478471102a249a748c5770dc23a42889c36f1e4a07ec0c148f18be606c435987b9040a0cf43db88a711e2148445b852509a2))) (q (q (ReplayFast.packedGroup 6 0x44f6063913d09aa15b42bb8ff6829b05340d3814d09aa15dc87f909f018e18dc37b914708e2123c8a851539b92370c48f8dcca2a313542ba915115822af42e98ab8a2a3031c37b87cf21c63a1a55fc471087527ae37586c70f9e195c8a38471091e2afc560891f157925a630a806721f9053606386370d8e1f3c12182d10086218c414814d113e27ac2b685790aee062c09d8327229a1bdc8a3839108e20c2c4dc89b3147229944b489bf10820f4c1ea8293229f06d4059514d8d8e452e1ab91498b7a2f9a8a3c6c711da18728a2c8ed108927ae44f90f309e21e3c297860f0bfe13844618e2f0dc21f020a6c63710c6031c36387cf04860b440218513098a1acc4f5856d0aee062c09d8327029a258c4b48a671472279c4dc8aa7097e16bc3438be706ae0c3a868c6eb0d661b1c3e786a493d71acc06386eb0c6e1f3c363886310520b4429784990d4920a63208645108518de1688043018e144c26286c10f9212fc4f289eb14ca28e44ec8a5b105213542d888550ada15dc41383590c6e3fdc762904f859e3bba7fbc6eb209d18de41484d50aea15dc262851305a2010c36084bf13d628e452d87c910aa16c441090ff22863e3c413856d13ce299c4da896313ca29944df80c71fee1aac7c286e70c6d3fde02186eb0d6609740a68735113204f41498f3f1fee43428a1c6e31105434612183d307ae0c9417c81b5002a00b40b44ff784860c0c155803100293e3e464890f1fed20a67c785f3105141b63e48243008604ec0198841002a0adc02e9065051e0d641ca4f8f898a144c16880430d8212fc4f38a67143626d44f28a6513b21f2406386ab1d8a2bac37380690c6e3cf414682cf06b241940c54637898a27647628069137e144c44f86370ada15e47c78327007243d405781b5038e11d41eb8c438722310a7c7c0690f92090c7c7813b20ca412e188835918853e3e44f803921ea02bc0da81c708ea0f6a31bc9d91d8a1aac51289f509e21e3c6bc84ab0aca1c6c329802d006603fc149863698e3040404348298d66031c37584c50a260b4402186c1097e279c53389b512c61f2451388b91022090c021832510520d22513c4c50a260b4402186c1097e279c53389b512c61f240c5824302760c9c42082ab062120a609d831110820e3c15b831580d20a3a168c0c710521b1c29384d505a217a47e042d1a096031c16886ab0a4e13c43c784c50a260c544ee833909aa289c36e90d0944f20a443187cf040927767b3889f0e350c563c784f10d5628945138a2914ca299c52c895f13ee27742b08ec50956194c0008003000e00b40198c71067e41b2168d04b018e20a436387cf0a4e13543cb82d111b63f043cd85e121b90b46063852710521b1c8258f8f21e6135443185290a560b4489c86b30dd61f3c238848f1582450c55e85e1062a08128a1c909123e2b143b38abe862b009c3638be710860c543bc8290a1e709c48795141911a230a89fc7cf1e1544de3e7911f90c63c2a86ac8ed05ae1df2825c0c710521b1c3e785270a52144c26284d510c616f45f388431f821d9c3bc904b0d5613c43c790d5223e436441b511f80ca3d5c89f86dd226e135c0be911ea27f13c41028f0b11760fa42838d6ca1ab1aac44f8f670e3628a452c89dd217d412e3598f0b117244e426a820500b64352168c6b30dd6135443186c70f9e23b416b884305a216d426b8f0b114e22dc825861503fe447a89ec8630f9e1acc45c8f0aa27718a4461513984ea09dc26b513384c6099426b4d258d8e00a47c748299052349450ec3390f722872896c8cd10453496063912d1ece1b042938513098a13546928ec513b229944f284bf00123be40de818a9a4b44b40638527105214ac2948147226e1aac26284f109aa062c01984ab13ba296451480651ece242c8998d24a26f1a5c36e91358092015426b513389e21aac44c87190e361b9c3c78f6d052222bc451911aa25b20a43dc912d0f2f0ce43cb5131914e22dc30a512d8d6620a43dc80c70a4e14ac26a912d1a4a22b445388cd11ea2f9419984710bde064432984911b89349626a87b91a4944be4668824a25b031c29384d5105244a62f48e2ca23f014402c80f294331bdc88f497d85521ce2414ca19105200bc36080c70a4e144c26284f31e4a25f4762806f13b227745328a5913ca25ec25f80091df2022c7598f6d036e43ea4bec4c50a26031c50c852709e620a43e486c10dd625f489490d0a2573acc7b6907aa25322e435986e1224f0aa439950f384e6135a825c02700da412a4bec02f0276090c19381bd1d663db4146829105260e3c18889b51372299c51c89e712fa43ca892c9b9224728e44be5121820e023288fcf6d0521447637b90db9eda404a861c6f70519426e36482569747193c2ec4a198f92090c36080c70a4e1314414813b0066426c35584f10956276453289b314321a3c3738f6d20ca3bcc1ac838f17460e5284dc065018e1bac77a8f359eda0a3275fcf2504020b5c0794829818e149c0a5c4d50315042606c875908460f42063c0c7098a042455489e914b228d44f28a65144a276429885770af215b42ba80430d7e144c41486e90d563b1475f80331d9216a479a886302960af43ac88c906de400e2de87a2829701a437487b90e7a0da41d1831d06460ce400d814b015e43d40ee8bf320053cd637487b90d7e) (ReplayFast.packedGroup 6 0x7060de8184834f283c06389d70d8e0ad40e0814d0f7213143558963006616a410385af06de069c5f34a0f89aa0ad24ebc2b503821aac26a840b12c7053419f82b50f72258a4eac9d713a927264eb89c8935b275c4d64015941e00524d5ca0f135527b650789ec8d1f28e4347455b9472156a510ca39146d259e52c896694132964504499594b2265250fca5914ad285e5338fdc941b299c52449db94ce276a4e0ca671381264e533899292bf29944af49f3942e27ca4d7ca43135d17e653485f88d1f287c347496d94421a3a2fcca0d0bf100564b6801492cf259c00a495f92be0052390c0691daa1c8283bc7c721910ece3c483b29fcf00a47f350418d4641da7c2c6c11f0917de09d85f68e3b1c7429a4feba2a6257205cc64901711cee39d879a9e773cec476415d8d66057268bc2431a2d2fde5fb859c9d4b13c475243978d660e5a3cbc7b90f2d3f0635e8fea9f5b0a5487a41b180be06c27adc14522250ace01e82b29e530cac82047578a321d5a63cc6a918f13b6e4688fac9cbb041472e431b828e0c6a754c6eb1d5103ee46d80fa816b00c405a45458c921512574c8c915d133864908ce09d770af47ad431184860c42748c4cd1d7531ee0218f288617090c185430f84860c3a186c24306190c4e121831293cb3dbc4f24adf8dee451a50dc6c71f8127a60a88c7a89d7126427545e78d8e16f47e042b58bce134426780c7029a1ee415a88630b7a1bdc363884317ce1de41b68e170c69279636383692289179e15a80c70d8e05343dc886310520b44297849909ce13a487184d700a201540a3802a856b07040a687b905a2010c0638513098a1b0425f89e514ca26fc4ec818b143615d42b685790aee148c28f84cf09a21aac01984ab0bce21cc56f8873056a1a4434986970d6e01a48348edb064a0ccc40289e91152257438786351de611b412b838f002e3a441e84edb8f72202c18f88af11463eba4f4c0690d6e1a4c1928333100a22a44ae828d1de611b4149838f07a50ad643987b915d63c2c10288af11460cf415a8fd31152126c88d8ef28bcf286c2b6857905a20534262851300861b0425f85770382134426780c70a4627a452c89cf13ca29944df85e70d221a4c35b8edb20233c0c7e5c06920213b6e3dc889f1e8a01a446684711db60aec16582c31f96006c77f906d86420c7c1c7904b86ae10ea7e5d0f5015e06d47e54edb8efa3bcc642c89311e922a616582c304f5179e50d856d0af20b440a684c50382134426780c70a3e148c3dc8aeb190a0ce4102880f0bce22a445d8faf0642277c1cd8614990b144c02186c1097e279453289d9137e1ee444f80690dee0ad47da801d21ea02bc05881b51db60a747e54aeb8f720ccc43bc8770409286e16884c50a26010c36084bf0316279453289d90562070215ac6990d921ddc31a42b189e21aac01984aa8383053406386eb0d660ad450d856d0af215dc291851f0bc20e5c39a825d208e0ac44538aeb0d8e3b9c00e8027093643fc05789690c2a07042d48475092e2ae2575c4c50a260b4402186c1097e27945328a05056a031c50d856d0bc221542d890ff22862bac2d485da95d7053415a87b9067e321250dc4d5056b1acc06386eb029a1ee41688a1b0d8e34944318ee7105200740138499093614bc2b685790aee133c26880b1015e097482382b1056a229c1af861503560c8a50dc6b3143615b42bb8e5a94370b440a687b90f2e1acc063913921e6286c270852f0c761914575879b21b92bae3758f451dea01a4466848f08e20a3456287770d49289e23a822094371acc8108e5a936b23b47b449b38ada18de270852f0bf614322f0c79b0c6d0e5e45c83968b4b194c0cb414d85a2010c0638513098a05342d286c711b6217c7e085af097a279453289bf13b217843a686ab1d8a17a426a8edf0ada15e42bb895312b62264458846d21ea01a462180af036a0f5a3a6c79b21ad17862f084d50ae916960a682d10086031c28984c50d8212fc4f289e714ca299c4df89d9136a169426a856d0af215dc291851f0c6e1aac7628f851dbe01a405880af05263b740da884103a6070c80d874d064a258e0d38c848e9b3b1462186ab0e9a0f640028703095518de37590808b4b131428982d100861b0425f89e714ce286c4da896313ca29944ec814d018e21cc2d288b113661aac762863715d615d42bb86e712a63cf40348779051926ce37586b320da0d2440845a5898a144c16880430d8212fc4f38a67136a279453289d9029a031c5138ec500d218dc2b685790a46147c42080390b4a02bc3e887d32085210609d83270e9916960348039015e074c0e1884110e6081440586971146185409f85e90b4921060348039136d1d363e4824320960c3a31bc2d1098a144c02186c1097e279453289d90d5613c485f414d9082069c42084d50c6e053489e86ab018e1b1c3e7824305a2010c28984c5221604ec01985a90e9a3b2425682070d0e27642d78a6517ce210c4d983570eda4192885c8410c6e05343e78349190b442c10248418c6e053489e80c70f9e090c1688043098a218c642856d0af21bdc0c5813b22a21d36762874d1081454679e8069051e02cc1f783e7101540267c09008990b031c31b87cf10c61b1c414814d227a0b4428984c50f1e14bc642849909ce13842748f3d21c6135c02a80590161)) (q (ReplayFast.packedGroup 6 0x12fc25e86bb0d0e1afc36085af1ede3eec0e886f700be3b0a0e8c6ad0b5a12b44ec8f83097e1b047b786890d0e1aec4f1897103a204e4427836f14c22842761c05d1d85445e26280c70d5a042c01891171099455636084ba9a471ab401885ad095a278c4b9813b0656056c0db8190909b042c01880c70d5a131428991551ed6062c26a909f0b4e348c25682071ede21344ec85af0d7e3e0c1b784bf15520cdc18f80411c5a059c0c28a810c3211bc55c515f9eee29b252cc05f020229621adced50746457c1458735057e1ad41ad515f9daa0a7c152835b9ed60e8c1ad8f1706460cc434d827b058e0a4400f8256a2ab042c01880c70d5a131428982430f8e062c26a85a70af215b42bb8d23095a278c22d8981149a455427b83b522a6149c29186f715be457c1498eaf22c706148b0c10103b6079c58a515f80be45768af808aa2ab131406386ad021600c40c585a7095a116c52689d912c23e0c26a82070b5e348c2ba85770ada1f1c289915522ba3baa8afc101030945763e383290ff21fdc44c889d109e236c4a951558f8e1afc25f800b1dd641dc194884f10ae0c441c881eea27b1b1c13d88a906ea444e0268256a217017c0698101032d432646d877c9e3f1f1c19490c89d3f0a4c1464a399daa3acc3cb49b79d8a1ba4747896c8f2f0b34148414d8b5e12ea085c0c70d5a1314289879709aa169c0858033081612b44ec89e31f0625cc78f81471ede21341b7896b2279042e3cb84d50ada15e487f80c7098a144c01c814d147226dc29380432166042c4f389c11d3e00e44508fad221526de51c814d00721e5c26a856d0af2031c26285130d7e45544db8001097e279c4e0915d22263a7e7c08e9ea2bb00e40328e950fc602bc14988a121e9455606385a709aa1ab426285130f8a348c00383b482173dbc36385270086031c2628513154e0dbc2d7810a909b3dbc36384d50a4e010c06385a721fe1ab42628513040e12b42d789d906de3e0c085c84d17ce042c46d50b38b4e1b042d888531ef212fa51cc79709aa00e451c49b7829a3dbc7b580390f2e13542b68579018e169c35684c50a263b24021836f00ca26dc18f414d8f2e135406385a70d5a131428982430f8e05341da91552166456662191531eca3cba8aac4c5018e1ab43cb84d5029a169c256845b149a42cc8a9c7c70652420645087f8876b1afc37483b4829b00e43cb84d50aee15b406385a70d5a13148aa9081029a0ca48ae9153040e12b42d79158a2bb1f1c4b08ef522b7291c5218736a2b3116c52689d912c21f1c19482ab0ff21fdc186889d109e0d5c46d87a2a1031e5c26a856d0af242048abcef51d29455606387970b4e135435684c51a4616c48a98f05154d42ce7c090b2a2a7031c8a3814d9f020adc0a6514785563cba89ec6bf1f8e12fa897c6e90eb13a863c78ea0931f236c29a8842909304ec195831112e20e3c02e8f3f051d1e5e26280c70d5a062c01985ad095a278c4b989d91f061e5c28985bd131e3dbc0a3836f12d621247e38f4c931f13144c780c6a22f16b425689e312e63c7e09d8f1e9f771ab401985ad095a116c526832d14221fe4427889d1f75444e06388a1007213142988aa90af215b44f38fad1382442e74f90f59ed63dbc0da81c7222e28dc2378368a19322743f950bf8a3e25a2859cf3d029942c635f86e912dd42062988a3892df25bc25f4fdd869e09b426b4faf8d8e1f5c473884294d31a3c4dc4797818e1ab426285130d821f143cb818b006616b42568ec91d1e002c006804312da01943738a6921623b0e7b68be59e060a42534c0c70d5a1f1436084c5006616b42568e8f0a263b24006896d0dce010c032800b0dd242ca533c3af0645299634f832294b3079c0684a579ed63ddc8044a4985761c82521c8990ff128e62bc856d146301a477a80b0941f1264101852c8f2f031c3e286c10d5a1314289818b0656134c01985ad142220747c643b59e9e25b44f38e8f097e0b4600084ac856b1cd4398829311320f6212ccf49034f0d64783414d8af215b405940c7829a1ee4518879705a2069c02f84c5037a031c14a8ef8818f144c0a680c705a2069c1da82590ada15dc15a87970b5243fc84f90d10bc22b7c247847115711e5e0a683b50bcf0dbc82e42b58d8e010c3dc84c510c6279415a85e703a226fc4ec8ec50d661e5c37587351a4a06f423887310526226451b41d19f06074425e42b580861ee419f8f6b0642081440586b3113213dc76289d914023e0c51484bf1e060a547614259818e0ed436381a705a2010c0a687b9098a144c26a82b510c612f441485af0a5e126412c49d7913e283a1daca390aee15b4063851f0a46275c2d88513098a0b4402186c1097e3c3c52d89e713b627040d3814d0f723b1435986eb0bc23fdc39a873110aa0a4c44c88b7114e3ebc521840b037a0ed451b4a438f7241740a08357225d28e626a89d692c7021c4b1808893af144c26282d100861b0425f89e713b627040d3814d0f72031c15a85230a3e15b42bb8ec50bc23fdc35986eb0e621cd444c88b7114e0a4c7d789d7037a283e88b8a0f146f0f5c1ed838f064a0c82507c47106cd275e3dc833f17c90ad64f7898d05a2069c02f8043029a144c08182b501a1258e14984ed0e690ad60818f8313ea279c4ed897900be1314762803109e61e5c04485630416) (ReplayFast.packedGroup 6 0xc941ab87f723ba3caa8e3c7d50d49179e7b585e71eee471c3dc8a6ca4270d5c78b521189923b12907c5b11e5548367df8822a4173ddc7b5920aa38f179c7bb8f6b238e482e7b78a6ca3df3f3c3bf88c90576110a5edcee9116922061b388809287103423684388bcf2f6c4a185e69fbf22b4391494397b63dbc4a18f6b06de0c7c192818b240e3f7a601c46f03b6079c61691ef1805482642b87faa40f1aa414a80310b4e132427b917d095947d636391f49fbf062c7b58bdb1ede0dbc18f8325128600c435685a7099212b422d8a4d218a481c42b8fdea40f00c425689d91f06465c55490b5030a2a040b281bb08de2f02902c5170a2a1b1c901c6f711b645aa900c66d0b3947fe27c84eaa3fb184c46051fb83be2e728fcc979134a085a75acf6d1d6947de1b483a31e8547d63758ee69def00c42798ef708b947ce36388ed0dd60b5c3c24bdb92863dac8e3905d06ce062c2d884c917b547b626489e71e1e276c52d84ad09523cc427688d123d947c679281f323a23acc07e8eab23063db25edc17302f6061461b8ad10376079c5ed816323a1115622a81dea3df0b9c24651ed919a17828f5d1dd0fe147a67888f2aa3cf1a7c77851e5919220821e6c98113c50f2e3568031095e278c22d8981149a1fdc3f883cb079a023a730c0430a2e131c73091e3898e11728f0c3a323bf1bdc1678290a3bb283452a51db8d5a12bc7e187f8a3b3232c41051c79286062c2d891c6a3af272452851d5930229428e9c4cb0a2e2f5a8e8cf250c311cfe0218517098e1cfa8e7c3d7239b25fc4e34f35806206ec08384f3098e11744ec89e31f062604044808d001201741498295097e3b5428a8f34a39719ac774859ca3933adc147838f0875471e42991c580621ab42d384c912ca12b28b6c6f722d9470e2618f7301a147064718f1b0f0146fe35b86b1115146f6170848ca37713c46ef51b99d1e28b28dbc36f1ed146d609280b2a36722843f842d1948e29347c1845b05a213028d8c0ff01a546be5108a74a35b16f40f751ab80d613aa866c06921990cc6198833b04f546a643c86e4800f16742cb878709da1c445128a29147e280400384aea34f1bdc7e551a58d5e1e6437251a38d7e14542638e61094d46864e48a2ea313123c6c7517d88b629345008a2911423b043fc4e179ede3dac1988e17063d42ce25390699cbe1302663c4990a0e13c45644943a0d2250c2f347838ce21e0a4a1c18b0b4e00e47b584c91bc62b3c8c4818b0b4e13245678de320d200e47b586c72166145c4a181c7024a05a45b3833b0186031461a8cc7045a16743ce87a10ebe1ae477349438316169c2648de32166145c8348f6f14ae0dbc7a18943113a19446fb8df1111a189446049438d8e236c8cb91751e36211445086f31bee23144a185010b2942ce0c585a709922b3c8be4e0b88ea363c8598e0a9b27367c24e8d92a33f36cc6c7849d1b3546763d486e4a33712346114e9788ea131c28b81051b0e3a5c5b251998a0616628cbc6eb0d8e1e6c46d8fcea317462c494519587460a3a859c2ef092d3f262788fc8a0d300e47b5906900860124859818aa30714542638acca16713242d88acf15a2169c0bd905ca0d3295c01c8f6b0d8241a4859905d067e1ee41ab81690642071c1c7818b099216c426089ef13aa0d9c0bd88d108de10f45689182a327019407a519189921e2c28a84f10c9e3c728c7cf0f0985463668c84ed1f59462e50f8a72a16741a401c8f6b0316169c26490b3159e462628d8048a30f3ba43358594a0d300e47b5906920ba0cfc0b481c7031605ec1b38173099216c45688c372307079c0245069a0d213240c551798dee0c52834ca5720d222843e286ab0d82062c2d388530b621fc426089ed149d231e5678048917f231c30088bea2db3db43bf5069a0d2140c3ce85990242140c3ce86eb1cb61a4434a86af0d6a1dfc8bc88a8a0d3131c834916d0dd6460c28b8acd1bc6062c2d3905d067e1ee47da837f040a203c36188831159461679f9038a30745b483484c700723dac8c1833f0f72203c0b488b7115a071c329818b009219f45695183898e00e47b580490a7a2b3a8c0c8e31e1945b62638a5722da145c765918113de41740c58367030a26b4082864f08de45fe0f3821ea2db13c483484c70d82295c7b3916f0982279c78788f114b645b482e833f0f720d5c102880f109e22647608826a2db276c52b8f6700ca1aac450916d1f4a1bdc7b6869d0d861b240cd8c77008a18d28b7c5b1031545b637b916ca0d3131c34886930d2a1a5c8bc90690d661abc35a916f0a2e42cc0c5516f80ca31dc022804b04f61e7c8b750698d2e1a442638a5722fe145c8c0905d0d62061c834518189e2374c4508ded0c52141c30788c4a2ff1a5c8bec0391ed601228bdc2e305b145e67b5833106fe0c7a8bbc435186545d646d877aa2e70b0c14651718996145456590b0a2df0b143bf516d91e21c6c7b687870efd45ae7b68784a2d31f1c194911798860c4286ac2ab0621213636390d48217031c26285130d5a042c018884d0b5a12b44f18973222e3b0c0a3916b09aa102c8b4516ba22e144c26280c702162134761800b0d5a00c42d684ad13c625cc7765037820e40da776ceed032145a61b78fc794c23f1a8b3ceb322cb3c0c1548fbb9daa0a3a761c6ad006216b425689d91f06))))) (q (q (q (ReplayFast.packedGroup 6 0x132475992611e4a4a7c2d781d50dee1b1c7b68a1b051a0a4407b80fd0efe4a1c1ef80ff03e61e1c2b584730b26362a0ead29f0b5e0bf42648f9b056648444ec8f2524c204f45008a290d7e40240ea92a102c61862804c6ab09ee49f437487cf0692402401b803d254a0a4c14d87150f12267c42f86910d6242cc5f352a58dd240943e78349101e202c348869310be3b6c75b92a38f121d4294fc4c91f360acc90889d91f063c947598a011452278c4c0803109ee1aac94f86f70d8e3db403780f70efe03fc3c3808b0e2a002434284c0a54313dc24c850f15914a7e17e82b30d5613dc9088a01145249f42648f9b13b6281c3e783491016213c42f92870bb949f644c8d191161402609e81689f37179c17e82b30b621b3c680c349027a4022367c6c10f9213243558243242226dc4ec86f71f062584260800b008649847598f6d06b249f414842b385fa0d242f38ed50d6622e415487330e721e1c2768d0100721c840348f810566140c172828f081a02b4266839501fe4a7c3e7899f1f36218443286cf092a047c454529f8b621b0494f8c7b0a2e3e0c4fa85649a030bf435988b906924a2417e84c900621acc45c82a90692179c12187c90b621b0494f804300be13044f38f0f142e296c408884f104e0d6417c8303072a340294fc6c10f923b5475990a5051a28541ac8f6d253b234494dc82b2527296c52a8f0f1e924a4a8a2c6c706e6451294cc45b09524a5e276897ca52b2b348684a6b9e4a0dcc53552938626002c26052918ca2087a947c90d0e214a3642a8826a517237c6b752898f9e203a936ca01095d489e26385171bc942ce1b1837504f50bf617e818a9dbb448c0444c8f90f609ea17ed26d05fa1aa42f385a7191e0ca4903915322b23b5e526845b2441323e26485a724da1bdc17e85e70f8e323c36390b31dba116c5268ed7244e45d276ec4c90b4e1aa490892211dba129c03484ed016942ce36386f70d523acc7b6828d0f0a1dfc1498f3d1dba236c3c384f71402226c514871a991f13242d386a90f8e1b042d8885305a21fc476b9289008642cc27b84f10e1e1c2479e8f1b191d4a2637b8eb31eda4984146926b00623cf2943c65103094a1615d9283830a48b602f810124594a0602184cb0a2e12f28b9c6f7053645ca93fc6c70dee45d490284cb097949f61c78312a3bf0e548ef527b8dee0b3c7a0526da4da062a93cc5af098549de46487a2a4eb0aec777526da4da00e417e86e90bce1f1c12186a90d7e3d3c4f38a3f148e27642d384c91f92454c5548edd1f023f42936c2fd0bce090c37486a90f8e1afc51f923f93b248c6908818aa28f16bc2fa4c818dd21e2c6bb871505763a7a17ec5e71daa451c91f82fd065249b401c87211dea01a416182cf051e48c464091970d8e49d4281879d1fea1cdc7e78887206149d623884c70a2e361c68792738706123a640c6ad034e0d644dc8c811e1e49c42819186a4e3131c765523186521f1c2d384c9246248bc44e9196a4db179c3e3914705fa0ca4018926d031549be16791c0a4db169c9189221232e116c44e8857149a1fd217ec5e7228e48fc154813d05fa00e439080691f022a5c16180ad0a06131c28b8acd203a49a6023813503090bf60c585e7228e48fc02f8ed5055240f402187c704861ab401885a7244227644ed845b1f06272c4af89f7149a49a43ce926b232e1b1c42b8fcf1d761fdc3f888c9064a0be417e8899087611b423981c9081949ae360835924a549a626484f30206145c7658f97232d49963638ebaa07b0e5481e523f9daa3acc7b68721051a0a4415492611e4a1ab407e81f30c5e224c3c287810d763cd43ce51478bce48fc35f926524d2010c28d818b0992496425f8f05228d49a691f8ef5007204f48e891830a06499e2358e94a4cb48fc0348a970a06062c26385150b4e378a91fd23f0315498e06c92579f7210fa55fc8cf157d16e62da85b90c2948fe01886ad0d7e179c91f83291daa1f1c26485a7246248844ec89e308b63e0c4b089c9149a2aa43fb87f9109e215c44c9257030a3ba40dd92611e0e0e44237835706220f44005829309821ccc2d786910d2a2f9a930cf251d660b3492fc20101f9497607f8598a4b7257c4bb523f8d7e48fc021851b0062062c92cc6ad0992169c764523f85523b5485a8eb3051a0b24018818524ae062c26485a72442276c503925917b61abc35a923ea4b3215c2ef5257830a04f428a84c72306062c49691d0a4431ab4910525584f621ec240895ca4a71ab4264920f0b4e3efc256525185760af4927c39505154116189830f071e4112926c293024a02b2925c97113c612ba924c03112cd491e4718780a48b11ac0328f25040203d2921c7870b3949061c783109daf1aa476b4fd188d63f4291fc189247b061c13d4ed791363b5a91dc46b0fc53a8644d8ea0a473226c3fc5237857648d679280f6a46706d404652318d821ab42d888530b4e132416887f6a45f1ab419487c70ff2291c526896108b6451c256522d83ce033a915c325201148a64ec9052a44f145c6f1520181fe0404900512d90a244b2912c9ef131a034a911c2ed026d48862d384c90959487e0f381848bbf19442ef521d825619c43da859ca4370a5445086a9006213dc2d38719243346e4257515f9ed6457a857c6b3215d485e456880ea42b214c3e283210646) (q (ReplayFast.packedGroup 6 0x21443e288209c1716c40c84de58d663c2a6c9d02b02a5350e2638a108d9b045413d45e7828e43aa1e2c065021e03d21dbc7870e6506060c08184860b13240cb41818d9a0c1417e85e7143616f418282fd0d9a179c50d86c711b635bc1e283b7099249ec0f3813d02fe0604547901c8bcf062c0ea85e7076e0c1417e86b31a86131c3ce85031cb5350e0ea86cd060a465c23a82fd155e124493d43c5860a1b3436383c5240531a63498f0a878b062c0ea83c50bcf227c23a86cd0bce0edc1828c430ca2132493d84911b1e35648c88d8a95d3189446143c58d9a0c1417e87cf03aa1acc8cb91f308ea124455784c9098e218c1e28f0a892312441378492955f2acc8684aab913e46345f946cf9b26361a182c30503150f161db803908d6140c3678e94860b0edc01c81d50bce04f4264830507220f1415e851b198a2b346b380691efa09f402682d905c60b840568d8708de071a1e2c1d50bce0c141c882fd0d9a132409e83b700720194792929d252a3aac23580f701ea080c1e28aab06ae0124237849909362abc559904305c2224c2498d6e955711bc0248ab315560b841b1848c878b3f4413e8aaf1ef90c1617e86cd099204f41db803903aa179c121837315d2010c28d8aa9159a350c4f388f11bca0f1435590b100d23df418282fb009a011c6b38d0f06960d0c8e9928b113e2fcc7058d190526071c63451d38d321b1431a82bf04f5382e44f87890ca2382c6f391918c4a45021e2c3b703aa0bf41558a49244e0f146b38cc517ae11140e384751b0d37962648ae91552279c47880430d7e0edc0ea92a51bca46440e391d2a54b1324574851b159a04f41db803914920f1466291d31efa0afc0e38047020a04d45b24ae9876e2ba26f2c6e90d5613c43c58eb9079e1c521e2c3b703aa0aac5248d67198a3bd42228c8d078a361a366c6cd03152ba694a92448d9b179c3e481d505fa16c4366839106b2379495284c900861b047d9929309822324466882713ce213c7a489db1e960c3419292a70d5612ac37b84f115d21dec34d8204a54f1acc45692a10d362022952c35907221f2435e88d1057a20ac52e89d51d5a06126f2c5e70d9a0d640ea83910b621f241db80390d82379441588c911a204f494e916b8dee45aa950c6eb0f363f3a94ec69d009137962f3899989924a4a366c5b10bce1f241db86cd1332379409e84c900861b042608f0f14b61bdc167926f10aa208446487810f0a1e8434e86c9203a011c92fc1890c69266636685e70f920edc17e82431bca1324021851b1332489c35590b0a44f1acc2818ee91cb5379636683b724891b362d883b7099a1b346f2813d244e145c566917182f240726f2c3b700ca1f4e16b8f2524bd1b3617e84cd0bce1f2494a85191bca1f4c02189990d9a1aac8b846cd959a0edc17e86b3149222b46628f0b0cae0b1c43886cc9bcb13342d892950a3237942e186391bce4a6e3278184a52b0edc01c813d23060122946c43d019a10ea83cc07303fa0ea483c50b3a26242cc30a5287909e0812921c4c31e222082789cf1309854796374829512ee28940468bf30e2a03fc3359242876f0edc0c550cf88de06ec468839111f2124c5e98d65035640c430081dea01f1aac8f14fb38f924a6a786cfb310550ede0ea84c91e1a017c1db82951df23e6e0dd8184876f07541db8f9b24f61bdc3638f0d05fa1f3c2649197252a195c238851715661e743bf82c315013e6e786804300be0bf41db87cf0992075428d8aa9159a279c4f789db131a484476a86570d963e6c15e8cc501a60b64799810305c220342388d869f370edc2648f0d0a362aa44f385e70486017c0188043142e0dcc6a182f91a1e07540c2816503762f5a786c3b705fa07542f38f0d0d8e1f3c759927b0dee3db4148828d0efe1e1417588e70c5e03f401186571fa61adc15c4f0d899207542f382430d7e49841c88f0d0d5613dc14a86e91d8a26dc0c289d913c628040dd846f1f06272c4e48a291df20f4438a800905f612fc3a0874508753c3617e83b70f9e1acc80790b524c213240ea8471119e06140dd865109262f046c58d910c4e1c9e31e86768d9f1c9c2cc43b785fa13240ea85e70f9216c436086cf008613044f38f831e1e3d244ed89f514b6484435983b71e1a3e6c1c88359061a209c192884f10aa433a7cdc2cf23021e0442a91e49e1b1e1c3ce84f30206145c2b243c998e206121dbc2fd0b621b0426486cf008613044f389db24221acc7878a5b0bce00c402f89ef131a25e43e481d50a3647646808e891daa22b46198f9b1bda11fc6c383b7078e0f246b38c8d010e09f40608cc48d9f1b042d885e70f9213240ea92871e4a3acc93086f70d9e3db4148839106b203f4317889325264a3478652878b62179c26481d524c2476636087c907220d6494e515d91322572859c4ff04b93e6e02f803103760404044896309e63ba2638c05f037631c2680c85523b11e5e75983950f2d0ace1898fb3104507560c581d505fa34020eac2fd1f36132415984f7006248444ec89e31f0626040ea805f15524a1c859829322b94a7e7e98363201142ce859813d0d8e1f3c1a488bb25423f4c35b86b102d2006401b818922e644f2943c05f036a07240808088a16704f43e7834902d2203c01b803d11fa0624804c6b12279075615982fd2422276c4fb84f71f36) (ReplayFast.packedGroup 6 0x1a6415d914b0ea23edc220471b8d7e00cc26485a9095a3c944ec80f7204a0aec3a84539a63210fa271c1e51e4a03d21f5cc3518fa1c0c0c0813b24c213dc27183eb0a7222c442f88db090e25544ab8f1b0cde19a426385a90a22375229cc74b00de1b1c27b86ab0f9e4ac43c78a0114521c6c7598f6d22e6286437b88990efe0a343e083e50d62218440443eb8d8e13dc0db931710c63acc7b6917314321bdc8b5877f051a0f7c1f588db07da11cc88f8bcf17862f4448a85390b0e2f2a271cc3524c2206c75984e3090e3aac988c6e90d7e060426392b1258a14543c589d91b0e4094210874e89c7498463e8c3510363acc3818789119e4c444319313023619b42ce859709c61a4c358931a89c73acc3e788070a1e126427186a50d8a4c6e37e82c105360a32989c789098e14543de8de8a6231ba435f921113b240943a785151d55359e3388ed0903731f435f8c350e061f3c0c0813b24c206dc7598d671036447c34886930d624c5c431931322964c4437484f70d561e24467847326360a4c14d930f0e2a3e8437e82bb144a03fc66f90a0a6373adc8e493199f6e1d42989c18102764c5c27b86bf0d560e3c147829105260aec9879312a62f06dc01985a924224c5649b8154a627060440d93118cd6218c0f6530f8dd21e24467871521e21d4288fc7cf0066423c4cb845b2422447a40dc4f7098e4ac428a81070f16206a6b3c6e909ee1aac44c88b124fa1e24467847311e2443c53884c91256218c32581ec986b31f438192610d6622e461a8065056e359c3759197072e1ccc281879f098e4c3c0e5810f015a0074868530f91721acc3e78473155e12541c592f3868220226b3cc35078a498461a8c7f056e019438188b90d6631f43e78ed5216a28541cb87330a06460c6b3865710121b143df885ea04f18f447b4d67898e14546b38cc507ce0f745eb8d87042208245b280e3186530d638188b90d6631f43e781811daa409c61a89b8a04f0604019813b0e0631f435988b91daa3acc154930f211e0a347b687330f0e0aec9798eab0d161a0c35f851523c6409c3a952f3830200cc09d870318fa1acc45c8ed51d66498450a82a9261e423c1468f6d0f9e0c4419288091d56218c42f84c70a2a4bca987c8b90d661f3c4cb8c35986a447a986c1f301f94c2e01390d0a5330c94185508f8f9e06dc6c94c7d8e06060493086c1211e019463e86ab1e7a4a6495ecf6d21854a6609d8f3d06b21f2412188d10dd21a3c7a789b914b628cc981830f20ca208c1c783250d261a7c427828910120aec458878906c929a65349302a11f49843e486c10e06060409d824318fa3acc847929925f64c0c4dc845b25623aaa94cc6ab136e131c755508f82763acc27b81b7211e4bec0378f6d260626e4891808d01fe48d2847c6ab06b21f2409d824300662344374868f147e265c4dc8a5b144a0c3c411927d064a213c8478695101531f638181810276498435992991d663b541548a15051a4c0c7b689b9144231f4755529991721acc1ac813b1d663b541548a15051a1ccc98182bb1eda26e47a488d1144227348e484730e753d5e01992bc986b00cc26485a925311c0e0c092610d5a16b43e3832b186a1c0c98780650276090c0198f25261616f479e930d13360c441ab838f1eae0a3c35f92e90dd21a6434f86f9147e11ac7b489d901ea349c32488f6a61f019409d82b7261a2854188530d806626e44dd845b0b1612b4257815b098e13b40da846b01654c2e26489408e07060419587c70b5a1ab4121803324c21b041ac899b09a626e44b08f4908b61a3c5238a55095e1fe4907912d09da1c0c2639186986b060419587c70b5a04ec019926125ca06dc0f98191099248842698c3513b2109c4b08310a5cb0cac2d686ad027600cc0ad899708b612bc27b8eb325c94826354889b24110f1679281f307894c2679281f325e94c1e7818a18a60b0e2424a53038f920d64189530188d64bfe7b680f6a5fb16f44c75121836e01bc27a9120a5f70e3c50cceb314314be627a808ca5ef3c9497aceb31eda03f2979c8cf0c9a37bc6f382a91daa171439c52f18dbe1efa963c7cf06de4b1a977c8d711ba1852976c7c70656155c4b98152a5d70dbc7b792d3828e4b4a974c5150d521ba435f82430f8e155c84389bd146a266c7d184331aed4b9e1b7831ea5cb04ec3e3832b142a056c70d8310a59f1d2c3e286a90dd2234435f85151f4628d47b89087001a382c2614c7d8a2a234463e92cea5c719ac97052c98f724b22970c8730be94b7e1548ed50e714b763138674a5b71f644ef52d98a6a17d296bc97114794b56149828ea5a73c0c19152d18c2a3e5437c8290a59f0aa476a88b51d6e1cea63ec8cf0f1a1d541548c7ca59b0d5c1ac92c6a5970a4c75b52c9867229b2963c14706720c7a962d2b1204e35da961c6bf0a2a12fa960c5031dd21cda95fc7c9147d4af62799036a5770a4c04752b98d361a442d485ad214d4ade1c985e6a56b3acc8ef52b3802e006407e52b1898e0ac2957c03314c216b4956c7c702b225cc2ab52ab8b5a0562954c2cd1ddd4a9e1c992a586724a563dc8320a5131aa4388520390c62f9a7d0c6ab09ee3e8438a51f3932a25ea8e9c017003203d28c8c3931ede179a8c6c3931ede0c72875c2a9214942c60a98325065622e43599288a0570e4c1b384609fa3))) (q (ReplayFast.packedGroup 6 0x1ee40a38049013e00ec04e809b1e4622b439b87a910260c7c28a832517693c8e1cf846f030206e47914c91a4c20e7c11a83c5030206e437883271daa141477a8515176a31ae0f181dc8e4716a485343c38a2a131c5eb4235a4c2060437886b3073e45dc75990b51e4a051c999823508de11c40f98115115a03f4164932507861c8c19e803f23e11c8e3dc83210e4609f443984cd18d50f0e3dc832507860c84391827d10e613346485325915a3b543dc86b305261ccc3d49324a6673c941cf8181037a03d40f981d9020e145457f4235a2ee051c792839f0302498485a823517ef06f40ec813704ea014c2468a7d0c311ca626384be846b3b540c081bd09e614542638dd317ae361c3158235046e4aec3948bf69e4712447915177873e06040de9261006604ec1938f251d664ccc0f980fd057645dc4c88152a2ef0e7c1c88181064e04ec812896106220c2c34586870a2a131c8bb8758a6670e7c0c08327037a0764083851517694cc626392c2a42f1acc90b4f238f1a3c8c5e6532f828e1ee4391831f0daa204a996c64d21b14cae85a8ed51d660a3439982c90f5209ea994c147063d4c9e09d828f071e234498183591e9227348e453259dfe203a791c39f0f7e09dc247851517891bc6378839f03020cb479180330b5a0f14991c6a909ee0a548be84aea64316bc98fc84f0be947fe3c591fea34725cc5284f238de21d2c3788181073e0cb401986ad0b5a468c37584c7095a278c4c08973078a00cc27981bd1d6a3c8a8d1c6f1078a06042d686ad00660e7c19684f3037a12bc4f1897302b6002c8d1531d898e12b298dc1bd02ad3ad61498eb4a633132c0c852e5801e021a95dc1e303c146661c18354a29323448e44bb3898e3b2247cc29321491bc60c0839f065a06e4930846f00661ab42d686f111424c6447c931125f6268453948f9a6320e7c37888a1030216b4019926108de3c940dc832d05260a54032846b01ea07ec47c84ed0166165c4b2c62703b923e635691db095e1f0c3e289e3073227241ea46f1a63223e43ce86f108d64662378c39f24c223e497d86eb263206042d686ad006611bc0dc832d25ca29cc44e919712ca461c8e584ed01fe12bc4f18eb31eda2604378828c94e71ab41ea89c31402292c91087f90ff61f0c3e2884f0d8e0dbc8a448f9a63206042d686ad073e4984237832d0d7e23e42358c7f0a06165c2cc864b0f0e3ba4467889d125629bc539902514961d4434587f891f34c640c085ad0d5a00cc1cf92611e4a06e419692e51d663b5485a8147176623e495d8899113a3ba439884ed095e278c4c089731e4523e60c0839f1e4a49840dc8eb3216a4b940a38bb31daa4c6414988f91132227477487329767076423781b9065a1a5c35a802b007e09d41aa848d176523e60c09261073e06e4972832d08de3acc76a8293051e0ebc1c781d9263216b4356803307aa270c5008a4b095e488425687f909da02048c387c5176a124425888f8a633060401985ad073e06e419686ad098e4c5e256931393c625cc0ab53118dd206040dc83db138a271c51589ab0e321c4c27687870b32165407f864b04414b3e7748730a577060423781b907b6270c951c99502ad473604391cd07a1491e449862e976b11bc5da8bc515fe0bb41c1848ca3ff1e1c3c79246a1b70f647f78310a05f0e141a84ed3806613247694fc78dd2233c951439f873e23cc9754f5f8b3a165c3c38f5e9bd30a4c8174d2790ae471247cc8cf08e6349c2de85c111ee23e2693c5ad1b5531f626386bf0a2a4b1c5e1c0330d5a16b476484ad13c6051c1b789731f8d23ce1cf9307073e051c9649261178631f446888f31bd20e7c0a38e0b0dd21aac3608181006616b43e28d271d663c0c4ec89e3147e26044b98013002205641928321219a1a7c27b81b725760a3a6f4d261178631f446888f30dd21b041cf8de90ce2046c2ce878723fe1ee419c88b121b64b3451a8a1f104a213c40551ff9bd249849678bc29bd30e7c6f48a1ca23f11ac0b980f49bd349845e18c7d11a223cc37486ab0d820e7c0c080330b5a1f140a38eb31e06349c4ec89e314a628fc4b9882b00260d5c78b8323064a1a7c0ad828f036e3cf2693cc7d17861aac0c080331a4e12bc27b846a91e7131c28a878b262223cc49e8de8a23b045c08e881298fb2f0c9308181073e1b044668c7d1439436e3a88eb325920aec01080f698fb1aac01985ad0f8a226c42887f1148e29348128a5308b63f4498384ad09623f021e6c3cd095d25960c085ad0066132442985b112ca488261ac035032a09ea5e1c39f22cd250e377807123fd23e62d684c91bf123ce26385151bdd206e47c860711e50fae95889d912c20c2c192880a873f0fac1cf871b80ca4472381c0650dce436a1cfc3eb24c21c0c63e8c350e36206c235885f11621ba435f80650d56060479e89430cd6165c27d850117860e7c1d08fb78b7217d25e1c71b0e0631f41f5806511623cf442f87cf18d20a3a4a1c4e30276090c01984c90b5212b479289d913c603dc4e58a3f12e60aec0aa8159036a0c9417f82fb1285206e35f8181098e4ac428a878b262227646f48485127a3e0c3dd8def09761b142d78eda8e3730d43748c7d07d61aac381818124c21e24989846b078a233c35f80650f9e11cc2718f3d0e36218c40d838f246e14e240dc28f0512) (q (ReplayFast.packedGroup 6 0x257c4f38a33132212fc26384c92396140c2cc80b30f0e06d43aa88cb216129065f6809b0a36010c35f8a4103014ab604d8bed0a36010c35f818101fe29068ca8a41255a4bb695b83930d3e3f2a956c6ab0dd249d401982430276150c02e83951e7a0a3c7f281b5255a480c696847b11621022956c13b048600cc2d6832b25593f9634f86930d561ba461a92031a5a3f944588722a4071a7c34c83730b7a480a7f2c6e90d5630d409d824300661f24696855708f622c44b98fe5080930d609d824300664bb2520d2750066146c02182b71e4230d4007813902764a9c35685ad03a2131c52051958302026c28d9194a66b13240c853338f7243125f6cbed0136146c99d8190a3f33b54154925097db026c28d8181036e04045f68aff16ca076426391f897db026c28d8101030206dc02f8043026647e40ec8a8317ae4ccc86287b90b5a2fb2999c03302760c9c924895f12f62644044849d02b547e604d8101030206dc02f80330a36010c35f91f909ee4ccc044933512ee090c09d895ea3f347e499e8147254d4cf604d8101030200cc154851b00be010c121813b069a150a8fcc09b0202060401982a90a36017c02186bf0d5a16b45208243027647e42a186e724a1290628d8043256e051c1b391910d3e1a543e18f2924a22f6c069885114814cee0c0919589924652988c66b08ea4c4299cc68f149947e6121813b23f14cde3e39086a66b0e5402f86e9256e051c1b392a71e2e1a7c3e186a924a20a4c1fd8087150628fc4bb533380be1ba428d80430d7e034c4c2898b12f228ec04380890e1a1d4a95fc2430276285a66dc243257d303660680c319b50c5677a8314a64b0adc22c530f8f0e396a790cef51e413ec698781cf1f614c3e20486291f633ec42875301865a054a94ac8630be947e63e3801512d947c676a91e5872a284a8cac5a91bc5460e0dc810515fd45de192832d252943c64af8990a15b0d5c19150a783963eee03490ac9e43090c6e9c0691daa46521cfc05d073d30d61cf805d0a87034c201c967130d0e7e1ca8fba869b3b5492840a3864a0cac1c98402813706041cf817d0a8601940518f252602150c1e2839f00ca028c3e9846f1e4a026c0c092b113c626b47b680f701fa03fc0f282168147150c032809b0de20e7c0c086e90d7e3c941e2926108de028c23580f701ea138c35582bb040607ec61a84ed0b32165c3c382e512ca02cc13f8dd309d619ac330901b119e0d341cc8538986b150c0328f25014611ac07a80f70576026c37886ab03020f1493084e30d7e1ba41cf90a705820b246e9866b10e616743c387b3186a1c54512902506ca07b261acf21007630d26e9c03308de16a476989d913c6272c4b98ba702ae1ee40a3908f064a234497340a38a863c9403280a301ee0aec87840a3813613c42a18515098e2f5c0518dd2a1e3026c9628180a14f227c7e390f11a313d6655590f11f8d3c861498fad015a18ac516c1a503b9150e04d839f0302150c93084f71e4a3acc7b6930925ea03dc23781e501fe47e40484543813613dc9308f250d7e150c1cf809b052a06043788eb31d5611bc3558a2d01ee138c15d82c1261e3d644e58f210f72051c84788d106de0c7c191833304fa1234027508f888210fc1ab8fa1871e0c8a790cf591396258404d839f052a1aac93086bf03023acc79286f10a863aac51680f705764c3c271846f02760c9c1c88bf706163c8421f87cf10be0d5c34888c910893d6604d86ab0a860604017839f13b247942d484ae945b1aac3748295005e03fc08e80911f4225ec4bf87870f12280451684af0e3216a444c866b10e62574791c38909193c86930839f08de150c04d8295030200bc378813b064e2fdc5d88d250d06270c98889951132423a692c32707220f422a1c39f01363c942a18eb31eda1bdc98480f7051a0ba415c826b026d150e7929261013606041cf878b1d66349407b80f5058207cc23781d9020e3c8c57d8b0515f22bfc2a18951160534961cf809b0f161ba414a80ff1f412ec609d832707220c42544ca0125612a1631581e08137026c542879d0dd61bc41cf8eb3216a3db450c8781051a1dfc44982a50d361b2436192611e4a4bd407b862f022e44740a38eff063d2a1604d839f03022a140da81bd08d6140c5444a8581360e7c0c08f25150a01942358503078a03d42cb81fb12ca2a2677a80b2950b3c9404d89430de21acc1cf8181005e3acc9308ed5216a3aac2378bb11dd222b4406825d05260a9427684ff150a167407a84e30c9619740fd821b2036269c4d4899522463c846c94a859d663aac0ec926108de03fc08b803f011a25dc89189611396271454287cf10be0e647ac8808950b498423788d117ee1ee40a391d1151229f45428745091a0e0c8364bf782760e449814bb1873e060404d8eb31d560764930846f216a3b5437888cf09260d345e08bc514fa2f4c3ef84b1107e2f221a6c8d108de124c40d8bd281370e7c0c0809b02fb06f40dc83c481373c94930809b0dd61bc41cf81811d6642d47b69309051a324497a80f708de0a945fb81d9026e34940a3817d04ea0c9c1ac834d176132467b68720976b276c1e1c4ed0e4612a211ac02321a1026e792823500ca026c07a81fb073e0f140c081b90de214140ee83c28137460c1cf8181046a0f140dc92610de203fc088810d1922) (ReplayFast.packedGroup 6 0x19bc23781d51d9a24c42f7866b0cc6192c17e820909c2141a104c46f1f0200e444c84f1082e084410487e310b2404c06b898313ea131c2b1441788de2fac2118417173e2efc0d683ed1fe91006337846f03aa3b3449889450bde196c3358663158e062c27a810708de11b49b5937926f62c8407280e701ba128c1f7840105112c8627a8b7715fa2dec3c583ef0802105c0378b20a6f7041c0f38133162a45840d28afca6f3041c04d813316e14dae083850d0c22138403b809b02662bfa563c66f08de075476686a90bde08240db82fd0cd613d433781070a161cfc42cc4c716c6039461847e39d7221649b541d58cde17bc32d866b0cc6192c3f181d50de214a49bd937d0d5213d428684c7106e377c56386ff26f14dfe50091e2a6fb041c237879b26de22d29bdc64b0cde19ac32d85ef0fc60754237871aa6f31aa426384f10a0e4de43e292298d823bf4914896ea6f311b429a88db12aa37843b5842119854db63e3821986564dca0eac46f08da04140f381d52026035c4c389831f7a268c79e936d043210229bbc6c11ea54dd63e391a726e704ec188536d88de11b4781936d06560c947c0840ca6e31e6c39b84c709da158a9b6c38f1e061f1c1888b138276062a0eac1e7020a04cc58981db034a184429781d5036e2bfa589c4c7162508660da8218929700cc25747e38bde4db4325866f0cd6196c9b880650de211bc35f852d09ce13843f182b7152e131c35680b50b5a1cdc39c8f8d129624ec2d78df51bf220649b447e38d7e11bc9ba80ff0fc62a2451a9372a6eb1afc9bb93751f454dde2108d7726eb28ec4fe936aa6e31bc423781070d7e14b427384e126e21e2c27a856713ea40949b9cd7708423e8a9b8c97d26df1a9c26384f311a6478a9b6c66f08de19ac15e80d7131a28f42988d7700c54dae3c584f10acd45fe4c189a30c9645fa9b4c6910d2a210a9b3ceb3051d4d967b5833106414d8e0f381050a2e010c76589ef131a035452c9013857601a437b9012a6c344e4879848c9a7b11bc0dc8d249a731e8c6a08d3d103234e280ac6912029410619c87b910153f9e34f8fe72081168e2d185c30f9d4d7e19383108a2300bc0de81030111142e28885ff0a15177650485dca6bb17ec302850685070a0c015535b8592095a8d9c6a923654d661d08896a6af1bec275535580be4d4e01792be86f30de42f94463859e118a9a8c82d0d494d3e31688bc88c70e8c231534d8f8a2344410534b9efa00ac272c4e50a194d2623c84649c37386c0ab5225a502145c0219224a68f1b04789509d839642729a2c1b5037242729a1c961148e1fda9a0cecb0e35469e1c78391234d4cfe3638be6a333091c8cc5311a5863dc451a8d771de94c3e308852ea5fb1f241ac85b10d82010c28b8ecb1e26279c2178f4926054abe3e4835917624aba976c059026a09cc26e52e393361f1c195842706214abe8e58312a55b23247b452778a6a2f9a900c6950d224bf28e5c38f1f95418e2379062a32b3b3423d840488fb11ac07a436186c211f423450d5864e435288bc6e10f7609c426e50ef85761d6282bc5130a2a49127b1c6c11d9612ec28987d29e1b0c9c88b4efd8d8228fa714d30f0ea932363748efc95971afc5548f630eb126c67148d9692eb146c5548f630ea91d5e131826509b10b6e3758fce852f026c02f8181005e146c0218007057a090c09d92bf0a8628cc786920080c7026c28d8043000e0af40c0905721de0adc01984c718fa32345548acb0276279c4f78f71142e263451a806301ae1d5c24381cb1d9a361c5eb8ded05b6188414b81bf12ea26c2877c05f005e010c15e851b1e02261495f8c7ca0af026c28d8007057a465485890569e03017c78050b1930e3f967b892709e433c0c8554f0d8f0e1d526e9c1bd020207645804beda5923c0c3569214950701748b246cf84f6204c197831e81db04ec50a83590f923c3498140078136060435f80430a362fb407686cf0dd21aac99d8c6b1ba6051c5418069218a0e8c34f87c30f7245dc14785ad11420a4c00393110cd92a0e0a386ab0dd204940dc8069218a0e8c34f87c30f7245dc14785ad114202843fc8a832671374e0c0809b0d9e31ac35f80430a361aac99d80ed03221afc355933b0dd200cc0dc8c351ba6279c51984c30b5e4b8c37487891a5a1d3c1b9886324ed374e4c98ba698d7131c9588b659cbe2aa2367cbed0d9e290677a8dd28d9f2fb404d80ed03020c9c1558a410322026c28d80ed17da29241558181064e29043678b651e4200cc02186bf020a140c2cb85990cc21e1c7f28f3f1daa31ac0594fe582764afc2ad8a3313721d4c345831096cb2d945998b51098e11148e58b5708ea4cd2367c18102763c84019809b008603fc2a1805d1e7e1c8476a82bf051e11140c88fe50a06461c23a86ce9fcb0604193809b098e04d4687826b21dd290609d851b00861afc264933b15521a0c4f38f49062103b65f6809b03024ab452090b125da1afc021851b0d564cec93a92c500664cfc02e83951e7a0a3c7f281b501da064409d82430d561ba41088213268234b41b992af24054d0623d866b1b414cfe09d82430dd21afc95f801513ce28cc4b684c30ea61f242d78789267b0dcc0d1533b806613242d48ec8a1632fb4976809b17da0adc1cf8f21255a49d40c080330a36010c35f813b257e)))) (q (q (ReplayFast.packedGroup 6 0x119c335866f03fe062c0778f450a2e04143cd86eb0c9606dc017936f00be258c4bb865b9f0649c2233c1d503fe062c077866b0cde119c252c5e51c59119e16b88e302761f24252820108ce0d5c23483b108f60e3c9af44a591c61e6c16b894f094a019437588e30f360b5c3be86c30d92253c10083611d7e04340888ba504f63a34793803b04a20d4445644a592c226fc4dc91230dd6041c0db92b514323ad4193838f011a0ad627682b483ff062c07781d511c6196c335866f0cc6179425282d70bde026c29481ff1e4a080471687c910322134485814503060d5c233898f9372116c958446782760c3c1898327071e11ec233490b91c6406c30a88a30de60eac44b484d8292242a40cc13b06564ad450c81b91ece22841c790da83ff075425285ef013614a407782d70bca238c32d86630a6a1b1c4c78faf108e21343ec861512a207fc1d48466894b19ac27885e501de19ac2528f83098e3b2c99e44a593ea2764335866f020a062c07781d511c6192c28b85670f0e206423d84a510e622c44aa44a5806616b4252494f8d22253a40cc10512ee204447189bf037220624a7c6930ef920663c38adf059e1bdc7a280690efa0a3412183270f9204ec7868c430d760a4c1ec89bd0dfe1c1c2ab4811836e00bc83a419b833609ea378c4c71e3249c2104c2cf051907560c5866b0c96082401981d50b5a1ab4077865b0cd619bc33186f1102226444ec84ad095e131427980070a66139c0358ef514820a3c195813b206a0e52408c81108f63b341ca82a91daa10247e58eaf00ed20464b086f10b5a206440849498a6a46b240cc1331ba5204652087c70ffb04ec86a46f18de226444b090eb1dc628e419687c702764902378c5ad21d60cb40dc8156894b1aac27884ae83ab19ac337864b094a145426381d513ea3e0c96180090de2062a0a0c7b9028112960c5866b098e21cc077865b0cde198c32582090d6622b44088f0b064a1a7c3e187b9094a1e1c3fe84ed0afd129643986b3115a3c2c34f90150a2a129439984fd01560adc05280a90a5a460c40c47fd82761afc28a864b1e3a158402189f50402258477a830f062243543998357071e11ec49d84648413131c28a84f125621e2c3fe40ef841203ba49fc5ef0135234e458904081df03bc263866a8fdb3d244e6843c81df03bc0c5450789e21aac08281e70ac627d44fc8983140212ac000800301a103be335866f0c96141c08280ef09e2234c15840ef8a0e19ac07788730d6622b478588110f861f3c3dc832502760d6418789b91e1e49c2283c0ef10e619ac337864b0a0e1acc45687ed127e3c2c40887c30f720c9409d8359061e26e451089fb03aa0ede63f88d10eaa3b5477a83b6927f03bc28388ad0d6621cc89f47ed81de141c45686b310e6196c335866f0cc6192c89f85e109da1acc4568f2700661fb44f38f8313b627d425481d525721c8c27e80a910333c947f347ed8d8212fc0048c910de33d5c83981d48a0f03bc439866b0cde198c32584f1056227644ed8f8313ee07542b1856100ca03fc3c5841714361b0425d850708de4d02283cf250a0e031c97f450789e2026c29485071b0a377449f88191bc1105e2d784bb0d8216f217ec293056e4bec0dc832d07a1075608384f30ac503be2f782fd0de203bc29481d50cd6198c263841709e2141c6c2894f12a225246ee8ddb1bbe1fb4450870b1a1a0fc464544178bde0bf4077866b0de208240ea866f0cc61bac3cd841719212e7e1ef873295133dac01c8ab30091105e263864b020e3a149b784f30e6225246c240ef8bde0bf4378820903aa196c335866f0c96105c5448b9f01de25444a4852d098e126427084e709d21cc439b8bbf020e4dba5dfcc7f18ee010498840ef8a5a131c24c84e109d236142798c7f18ee03bc6594b9f8c9619bc335865b0bde075410482fd082e1bc4296860f173d2bee0838bc124462bea5cfc6bf0b5a131c5e188d111f637e2590c6ad0b5a00cc98e4ac789d212648f18c769513192c337866b0bde075410482fd0cb6105c378852d09ce13a40c586bf0dd21e2c3548a890e9e1d4c75b842d12620a4c0dc832d11420f448d0871295132a2451a493185762f9242cc74f08661d4a20bc41703151f8e01c86a90e221c5445082931f0202b220bc32b0276105c42c89ba882f04ec19587c725c62ec44cd8311084a1f8c083841690b3162c2d6803302b1105e09d832b0f8e105c1c887e31d6606dc50a821d09ea1e2c4d489fb0acd105e20b908506211f8e8e592e91da90bf610481d50cd619bc325810503ce0bf415e87e301ad0bf633781e70cd6041410481d50cb6198c325804305fa216449880d501a201a415d800f0dee1c841468f5511420a4c14e838f128a0ebc1d688c503b6300c58e8275026925161948ff122d124c60ea866f0cd604148bf485983ce06ec52c821d131226a217ec04303ce041417e87e314b10bf60f3810505fa1f8e4c189a3043d105e21c843f06ae0d6446485352005100637b90108423079c082821f1346269c4c1899514b2034417e800f000606e498042098bde082433541d58bde19ac0ea82098a26145c04d41d58cde11bc2f7866b03aa3b34104821109e216b42638dd485fb04140f3901301a90846104866f08de075476685ef0cb619ac33185070b5a1844270809b03ce076c62342098802) (q (ReplayFast.packedGroup 6 0xb3c3378f4520f23a5c14640678de219b40c581b701de192c0218019003e00bc054806708ea040402f8221005e269495f91e08153040402f80a7134626a44c19123245a021c15d82932185006637886610cb219b40c5804301de192c00c805f005e04040db80a903ce029c4d189a9134a260c89192bf245a021c15d82930dee0a3414580731e0601dc0ed839a81531bc4336818b003206dc080802f00be010c077864b00ce02a44d489a522464afc04382930dee40fa033c64b01de010c0c586f10cda19643308067036e04041bd91df055201cc03a80770c2a21342db889b117a2fec584858f0afa2f7c2588bf086f71bdc81e40a9836e289a033c1b7020200bc02f86130de601dc033824302764afc4b389a512f6021c14980a7059e0eac14540a788e6079c10e40678c2606dc08081470fba0e9c23981e703b60e6c5ce8af3073a0bb4190832306f6125200cc6f10cc21964610871d0b0e00640a383a70132185403381fd074a02a405381b28b0f13ec28f86f5235502a60a38067074a00ac35185e68133051c2db903a8033062c378871d028e3084149866d01de11cc0f380190ade161c28180a9013200ac34e86a318663aec84789cd13823cf40dc89d680331bc433681e701de062c61086590b26029c00c81db1e7a0e6e2398a688033308405380190de219b40f380ef08e61c740a3818b128a06cc1cd8a69837212445ce49458c261bc438e81470cb2062c07781af128a178c2de817f119a23d419187b90b5a21447344945984200ec378871d028e1964336818b01de06540b98a691e2e3dbc3dc8355119a23d452f85ad07fa39aa2c9c5ef0de219b40f380ef0e3a051c32c859303b625147be4593828e019c015869d0d421a8c2c9894595222a4c24e8a8e8b27019c0a381a5035e02bc19185930afa0dbc05c8fce8e3b3084378866d0316010c121813b1fe2406462380ef03161bc43368c211fe2402480c89ab234e079c239813b0526192c37b8f3d03720c9c44f8d3d043a25144df80bb12c23cb4185871d0f9e453280cc293138e34f479e4ff19842402437886610cda062c0778ff1004a051474bc6f71d2d3fc661090091fe21bdc1679078a013062c09d824305261bc4336804301de0adc79f84750372310c1938c47138e0f427f8cc210de21984336818b01de1bdc0348e979e7a0b3c148847503720c9c44f914103ba2f445dc83831a3530860348e9703563d1474b81ab038a1ee45eb86f10cc2196433680ef184217945344c21919a11cc0a3835d0dee0a3496491790fb2227c8a083af11ea3742534c1470306419c19141c58f7216f4431836f267d06ae5eb86f10d56062c42686610cb219b4077820908e6079c8d38a691fe213ec2c480ad0356184c37981dd20263cb42de88631f5d06ae30a81a5038a06ac44f88c318413fc60c58bd70de21aac104866d01de11cc0f38a69234e04ec3258ff5016206d407f85930afa08744d1896113964c0c37b86c710c61f3c8a591ee94d3469c09d824320123fc436087c914d13fc601a803b003a1b1c2de88630f9e4cfc1b186f7051a0b0c7f85009806a00ec00e91a70dce40e414682c31e5a1b1c801c5bd10c61f3c94f933e9fe340247e94f2d82764abc1ac8f2c84133fc480186e70411400e3e486c104861aac34789b91082413a7f8c5bd10c6377a786c2430d821f244b64e9797ae1bc40c580ef14be1aa474b8dd38b5a374c68b4e9781de1bc452f866d031600cc20085ad08ea06e41968a731ba70e3c8bc4bd78de21984336818b008603bc37585030f3a00cc39a87370d4e1a4434a86b3113216b45eb8e971506374a74bc8c1111a45e26e9c14700864adc23981e7202630cc84789cf13a228044c48c7501b2033c262851324b930ce46488cd0b7a46da5ebc2430276345c19587c7234e310c3fc839f189d1bc607786f10c763f9c297485d82763c32378c64b01de062c28b84c710ba1bac0218dd30bde06443788c330c7e19e4313862317ae378c0dc85ad072d1bc60c881050c9603bc0c58517098e217437580431ba617bc0f385e50be206546f18ddf1d2e16b437884ed072d3f9e2ff90189eaf1f148964f1d86de3dbc99f4c75806631d242ed2b110ba35e278cc58f0afa060275ac47503ce076c2488b109d171a443bf4ddf91da42225cac1bb113a2c1c5ca91fd03bd0e9e1b383a69ba7145c26384f30206158c4fa89f91f06280425f867f23c534368d384009967110421e82bb071e3bca63ac6ad18e9311e0198014980701748ef4be588e60aec809849103721bdc5ce81a903b92efe96d861494bf226444d889d0f3a140c52f47d985c212522fbc6610cb21b1c7d78843108e3dbc3ec85750bee06042b7857d217d15d62ba858d1f9d279675d90390dc24152485c8631d1520668d38d168fb713c4077878f0c96131c3c98d790d0a27e44fb8a0111e20ac43888ea11132227c43187cf0692202a337c2cf0e4119ae47686c713ca178c3ed45f78f8e0cac2d680330f460d5c2fb4663848600cc35685ad0f8e12b44ec89e312c22122233c4c7082d07fe21f83572559075606880d500be4612077c0ef03aa07fc3cd8adf03fe062c0ea866b0cde192c23386630276090c02181050f361bac28b8819036e00bc9b7805f24b6258a40cc5170f9204ec93889e71f063d244fa90d51d9a0adc9b8466383aa) (ReplayFast.packedGroup 6 0x16042b7809a951316342bd809a927f0fd41f183209097224c47b415d864a0cb4195918c8043008484b41498bca05220a2c0a7003203bc2de81451192233c1b981498be21e8a0a2c1450a2624fa0a2c93f014e16f479280190cc2196407785210af615bc0ae884f05aa05140a487a3030623dc448889301d603c414841498cda03bc32c8661014e16f4290815d109e0b54239857d1e4a00641b181490c2601b40fd88f7031603cc3ec87db8b5a36d20a4c0a70a4215ec2b7815d109e051432c86610b7a2efc053836f06ae19b407786590cc216f4290815d109e0b5423980190d7e05240b6c99b031505264dc89611e9228844df89cd191a1bb475991c9142a0a4c2f682a8828b196433080a70b7a0064077813d028a052430a816d0fae1e8c5f38891110e1a4439885ad11361e2473142d594d60dcc0a281490f46212c30a415d8ade15ec29080a70b7a198432c866d02ba29ac0c58145029218542f885ad109639a20aec0190d7e03bc325847302ba12944948a6f14e225844e589c115121f6c5488f6f03160e6416a4a918f8e2ec40c54a899daa3acc8b3839d142a0aec21f818b14d304ec97144a59132227416e415d913632348d78928814f006407788cb0bde026c2b780a702ba2144252881b0be239a4707849d1c650b560dc83d482bb05744e889970bde026c2b780a70afa148400c80ef1196198432c866d1e4a051c42684a510360b5475980f303f6185437c83af05210b5623987b9057641b41928333067e0ce43ec81b91b3a364424e815682bb029c3dc85ef013615bc2bd85210a26006407788cb0d7a198432c866d144232340a3884d0d6623fc03681fb075a4b2472d83210366076419f40a78bde026c2be856f0af61484289801901de232c35e86610cb219b479280a7109a34b40ae86b311fe296c03681fb144203cc15d87590dce097485a8e5b059a433c45c415d803203bc46585ef0136029c3e4856f0af6148428986bd0cb219b469682d51046213c0c5803302ba403445c48ff8d66185489886ed0e610b56792835706b208042f2884d030617c40a288fe814f006407788cb0bde026c79287c90afa1af442880a71fa2208c2d7835706b208040c180251d39029e35680190d7a03bc46585ef0136144c52d8a21191a295450688511e3e43ac83e818a8033006405382d493bb3db475980f6931f250c47fd13102b919e6262809a814f23fc2f880a685671f2446692fb0565029e0c8863b01de19e43128627014e03bc0c585ef032606dc2638afb17be245c5ee48ff803224fa3edc32d0315188e311850c8eef1f3c431880a8cd71bac895439d9d6641ea19dc7c910a2288c0c542d58a4e24fa053c5ef014e0b5400c80ef0136144c293863b0cf218943138623098e0cec33587770fb611cc1ce8b2113b2278c7c189c9082e0bf40598f25028e0dbc0728182873b11cc03280391c2e295c5448d1b1fe90cee00c809b0a4e03bc16a863b0cf2131c31186270c4a144c053864b0d820cec1ce86eb0f721acc8238397101e2bac3cf8475067e125c0dc8bc0814f0b5400c80ef0c96029c2f7809b0a26149c31d86790c4a1f6c360833b19211f6e43187cf0eee3792053c0a7003201943ed810b0fa51f6e3ed87c705aa006403280ef0136149c31d84c70cf21894311898f113a0adc54b8737065616b43b38a1111fe37e24c7cff91bed1f6e16a801901de226c2f7809b0a4e18ec33c86250c46131c8dd42d58bde0b522c9c78f0b250b560cf82d48f2722746c78d59111a23023bbc6ab0fb50cee3c784c70f250b5600c82d5021e0194792902885ab006404d866d01de0b5c3bc876b0ee21ddc05382d5119a0e743dc84c715b23834352878f0d650b5600c82d7014e026c3bb87710ef20b1416a8513033a19b4077864b1ede263c42184c7082e3e0c4fa8d79234a09ec5d2803b0d6a0944773833b067a16b4567498f8cda218c436827b131e1aa43ed498f8cda065c35a84c70b5a2b3c77347ed898e2f0a378c4c50bef144c04d439d81de214400c818b0b5a17bc2f88df50136131c29340a781de029c3e3839d0d820d648968a551e921c740c545ed86523bea2c9c6ad09e23a844ee870287d726e422d8b20874b2c8401c439d814e062c38e89b908b62c84053818b0e3a26e422d839d1e9227342de80191e4a4bec03280ef0cda11ac29385f708e6138c07b88c9057610fa1cec0190bda026c590852683571a8c01540a78316006464880191e4a029c09d801925f606ac1ce8019021e019436387cf10c607cc1e285bd205a03ca0d5c0a70276006497d81ab073b263c98141ab827603bc36385bd0f9e218c421914d0c7a19e431283ea81770d6446687ed2605029e00c806508d6149c033cf2525fd0066077864b0086062c378866d0032007c033839d08e6079c1d28593048604ec8d386f7134606ac019829320323cf400a89ab037234f405389bf0176272c7968439144f1b1c3e788632295268e52f86a9128b16b468b471d86564dd22c9c3a50de219b4077839d00ce006401086610cb2062c2c982930bcf45e420083ad228206e424881dd17f1164e0f38473080206e4248889f0bce164c15d8be520ce3bca2f3cf6f0f721f7446688f5118237422c9c9d7137e272c84788cd0d8e30ca1d2c0671dea2f5a1cec0670032008400f86f10cc219b40c580ef0dee))) (q (q (ReplayFast.packedGroup 6 0x6407785e50be205cc0a486bd11962bc473f90e91cdd111e00c80ef0f1205141438c0b09d62dac5bb849d170d0d3600c8145050e087460584eb0cda03bc23a834d0f122f5a1a6c145069a111c1b98148888f0d3400c866d01de11d40a28287043a302c4658d9d07ef364424e8db4869b19b4053834d0202006452480ef08ea0514143821d03160fdc2d6888a87ef32dc22b82ab1ab90d3633680ef08ea00640a28287043a302c5aa8b53093a2d62143c58f0afa001a10ec46d0032051460584eb014e19b4325828703ca113c225834d088e04040dd83f7043a1cdc4d48293224600c46384447828a0a1c227844b0e410fde0a28287089e112c39080ef003219b4053814509d6302c143844f08a6112c1a68447089a198476a8877051622241738496869b0b741fc83f7016604041a680b315ee2c7c0428b30889700640a28c0b09d6029c33680ef0f12112c5848019014e03bc3c48145050e111c2268453089e13ac336889f08ee22fc43b44779d022e44465810100d23d5414486990d3e346c1c58844889700640778789028a0a1c2268453089e13ac67b88cb02910a1e33680ef050e0b845ee8145050e112c23b85f112d2111422880ef1136198400c85e31f961a6434f86f9108a22f446588511d05178e00c80ef0f12051460584eb014e1834336447792d20a1c1708145088a112c2288019181613ac05386610cda03bc76a8889062a040424b847705521cd434886af0bc621144658851172d125e24b838307160c7419489f0862b3b5418a49f182022e545a189071689222634a87310e6a222446083f68bc703bc2f1887f1ed125a614382bb12d2222e3598019028a302c27580a70cda396c76a805f020200c412e873511720a4c63889771306222a4b4c019028a302c143845109d6029c33680ef0f1218344b486bd11962e4c62d80c31a5a4cca4b4c2e1028a112c2288019181619b407787cf10c62114348869922a208141c184969117146c2c6c04301a50a1e2c68019028a302c23684eb014e198433680ef11160e3c1ca83a9050e25a4359825d0e421cd444c803103760a4c8e78c7092d31e2444f914112d233d2143c2871daa0a045df89f10165222e2c68019028a302c27580a70cda03bc43b888b16763b543c4860d24ea227c4b44b3b9eaa097408084f70f122dda445c019028a302c27580a70cda03bc4458f5504ba04043c48b36911700640a284eb014e19640778ed50df61e24609853719bd21de00c8145181613ac05386610cda03bc43b8ed511162cec3c488c319aa13dc77748778032051460584eb0cc2196433680ef1eaa2ce4148828b00ea0fdc80d8bbf1a361acc1c1887696773b54445878911862c2693a860d89ee04045bb458d8032051460584eb014e198433680ef0c1a2c2459d858d1daa222c45e4b3b872a0eac460458d85160fdc4608d1b110e163259cc3a91fe52c2659c87370e42129476a82a9020206ec58481a903bd2ce644d878912d32e440608c588c1b00640a28c0b09d6029c33086590cda03bc59d86130c1a18445f28b39020225a45fd8737056e16b444e8ce697f7226c3c48cf497cb184c46083f907ee02cc080818b036e2bda59dc0ef003205142758c0b1676226c3c48b3719ea2fec45f83f69677029c33680ef003205142758c0b17ca1cdc59c8101056e0e2468d4b398032051427580ef166e2cec48985f116712f9600c81451816029c330866d01de301c1fb8be503be04040dd8af6981716042b78006980f03bc00c8661028a2fec58f8b31180e23041fc8af7010a02ca603c887111a2cf41d888cb06e52fee053866d0cc2040405983f903ba062a5f2c2b71182346c443888d0b1b0df41d844eb8b1a15ec0034145814e198432c866d003203bc15e81e717ca13ac47b88930c16183c3098891110e076c5fd8491028a301c6058b0f0202472a605c57d0a36302a5fdc1db03ce11cc616889d11360aa44c78409020201dc78c8b1097e3146c6714be5814e19b40f380ef08e6006415e86590be213ac40d88f70f9e16f43078613110e076c80a8be70a3614dc1b18c0b0fb2309a275c5f101de006433680a705aa13ac2de81730f4513ae053866d01de006416a85f1119e11cc2758dcf0bca05cc6de881d1a8113ae053866d01de006416a85f1119e0af40a28cfb0bca05cc675881d195d0b560f388cf08e60af46178c19028b1f64170826105b1029e16a80a7028a218c00c865901de16f44958eb309d524ae644884689d713ac2908513028a213405385bd1e4a03bc00c82d5119e19b42398a9315e62a2435f86610cb2192c49586b304ba1cd447f88a7117207ec7ad88f7092203cc1c8827d1ac924ae46786e90f121aac6468a33204a23c4537892b113e2f9438a8e31052623dc449828e97cb13dc4c7cf951f9513ae0a2884d014e16f479280ef00320b54467866d08e6218c3e78af315262a2435f86590c9603dc07a84e3057607ec4c787891f8e28f481289d514de11044958357113240545f342d5814e05144318a930cc219642de8a6b24060b54012852109d52f7e0da80390dd2227c3558aab144a28bc4e483db21ea0f5c12182ff1ff52f761c4849697af365c2f78daf093a36325dfc789052a13dc5df8c9904de09a415c4bbf88ea1e2414a84f71b2e346c64c4ba58d562bee14a8bf295e7163c2be809a9527) (ReplayFast.packedGroup 6 0x391493086530a3a234429a80a5203d057e4058eb3022213b42c7805901fe13143c586bf0a2a13742b286e313ea27dc7c188f1097616bc2d8815f21ce031c3548c809017044427680ff098a1e2c51d89fd0a2a1592318c899251222c22e5c47b12b9163e178809089bf0a4c26f45799e4a4c3228ec50b0221137e14a839504b73acc1444111822243cc12d411189e20444048878b0a2a042c70a425b8122096a1dcca011d89096e3c584f515ba03fc26286e90d7e14542b28e1513ea27dc06380e501ce409447886a91ea6310466a874f147e1c5421b87c7052a4642118cdb10031024637087ba802313d4017801125d20d64037899b13723c3c891912101164c24004851326322bb2008c02f09ea1aa43e286c101221ba428a88d104623e8c7058a351476421c4bf8011206d02460379307012206f419688a12246271497d83d884631aa43e286c10dd214544688fa3146a3dc4843800d098505c6196916682c71acc19c904c81c7064404d811b0a2a045426e86e10dc6057c3c6878b01c5057e71f8e4d0b9638e2071c09b022a046c26e86e30dc21b742628515021e03fc0718563013a22d2071c0e30b8e173c71d40e39c82174c71b40db9d0a13842fd852c813b27d44fb8f8312f24b0c000800903820222049cf191b862b0c2bc80930236036c04e8c2d2566082c5e8815f23a1027604985791b4e16146cd84df1e32370c31880df1b92036c65f87450a3a27cc522878108d6046c324858f04b5024e06f858502c60ba402c8f191b862b0c071812d012602740508bd1041630b409e81710055038e071823117a1058e6cd8dc9190e1c3439b40e38af2369c0718cbf019a202c61640e3830216146cd8125010a321c78c80df1fd61b8c02c8da704fa0ee46848247070e146c45440df9eba16440c040db9e32370c561811b01c6037c06d8c2d04162f440af8163005520ce28d879c9017369c65f80c504522d7a3b7c58503010ee619281b51ac60ee4203449da0be202a04bcdb31b1e00646e1849d1b3615c42b984e11b923fac5af818b0b5a21cc48681911ba2084c107864517a230b431581a50ede01dc0ee901b03b602ac2818097256e1e24104476f8032370c329821317a2069431580770a061dbc04d85270ae21e246e4476f803217cc2c18fea8b1f0394071809b0ede19446e1867b0b1d1dbe65f809b1b4e00646e186530b0a16446cd8dc91d4a1d143758e8b0e6117363b78da7125e146c47585cd03ce419c61645cd8ede369c28b889310662f946dd85cd0b1e370c0c885c71b652fee92b80ce97cb369c6dd84b11b1d1dbe49788351a7e224c32288f70ef232fc2188c2d035e076c11485cd96be24bc41a8d3f11262fec2e68431018632fc5f28da68b9b224c4978bfb16be20b441888331b7623241c7884f158630b432488f70b9a369c25880c50a2e32fc21f876f0ed2273c4e586a5140229bc35389290c96166c27684a70956171c85e45cd821617341168dc28b9b363c6dd85cd03212fee41a883317f607cc6164bfb9a7e07942188cbf1e4a060c01280f517cb191447b8778925f224c41988f50c8a192431e8dc317ca30b432881e7013624bc0c54be59c1636ea419c64311ea20ca5c5cb8b16b62d7448c8b5e97172e2c492891d17212e2e5c4891b17152f765c68925172519d633a801897af3c948c94b9589aa193c2658b6894af2f5c5ca846f14ad2f5e1c4848d14ad2e5600c8b9525ba18ec5df4b9580323dac01c8169067e2e545dfc4d503012e5608584cd0b4e36225c3c0ad0b0a3fd25b6c6c10b62484472f84c296771b0c3578fd296131f741904af1806212b44f1898100323be404780870f3a13b407f88e893e3046c4ee49698a4e2772445c0310086145c26384f31e02261c5008f71095619fc25f48898dee0a2c15c8ef2808b011430c4283806e3dac1b7804705063d0a43bc2cb05863dbc7b5833125cd21b6363886d0f4219b626786e48cc31b1c3cd90c88cb300c4991460d8d8e236c3d2877c8be31324553436d9ede3d0c1b693648bdf3d9478f45e583021b847e745e3898a132c293818089d70a5481c44db9ed61ee419f8320892f072424388b1080d11de26a819688b3132c35684d508ba06044ec85131f0612f2229c4db0f361dac3cc88570c9a22147028ccd047608b45b680c11879113e019855a889b1af446882bd225d112e465878d14921d5210ec4f11c6103be4ed8b20814f1b843df4019843a17bc04d863b003203bc0538fe70a590146028805901ed111e09d844683f33acc0fc4447942a4c0a1a6c63b0a65087605384c704390a1e07f81031e7a1162119c7350e6e2304359421d8032029c28c80ef0c9608743c68569020604142b084ed01fe0a1c11980b2850f006405385190c9603bc3c6821d0ad2040c6bc8ef4843b00644fa8f83155105263c68e51200a338a053c5ef014d05161ca8fca814f00640a28c0b09d60d340a4821d014e0524349834d0032051400386590a6e13a48f2421d9daa0aa439a414980320514143821d181613ac0778789029236346cb849d1b5d052600c8145069a03bc3c4866d014e111c08086ab24ea1ba4003851309d60834225844d093a31340a48ce4889b00640a28c0b09d631040a48cd4889700640a284eb069a03bc3c4866d014e111c080820d0d5649d437480070a2630ec665814988be)) (q (ReplayFast.packedGroup 6 0x173c41487c11d3520a63638471113e09b413b848f1b922b0c65f86d9086e1bdc4448c2d0c5e3b9a3c5c21d08e2230c31286290f161f0436f8277105213c42478d95121236623c5c0710d8e3a6a10ec78f119a1e2c2e788c30c5220a43e0821c9053173c314847104ee123c2788d9c8b9f11c444f878f1ba2173c740478b913e1e3c03888f50bf61924322864311861e2c3e0875b0c611e2e62c8e4f019a33d2318c471113e01c413c82770d8604c42478be513ca32fa2aac0710c621bdc2aa88cd0f161ef644388c30f7717ec47a478b88e21e3c5b085cf1725155603886310a2e15544618629081a13c45b8463188e2227c3c78b9116be173e3e08277091d155636386070c1e239c2978784878f01c41e3804d213510362fd85ff0a5d0f1e1e3817306e20dac1ba826504c606140c8817b0276137426585b125fa30da1e3c51706e2098c12f8105026a079c1e38173162d0f1e082825f04c604d41b881e700e21bdc1ba8261041a131c9b1846f091a2c42106c1ad0c8e419c148414d81ae061204ec6730031024614982951e060a2a038c3c70a2604443c586e90d7e14c4265814d00e203fc06e80e709e215944fa89f71f0640944b0897911e212fc6bb8fa3001600040048091021e0224045809d036a0a4c26f8de9090e18c42068433085a4a62048c1110d7e0f1c28984cb00e203fc3c580910a6213c42b289f51f0612ec2d885af204a3e8c6bb80e5029a193c2aa852d0c76380c61c82f1086e1eec36f81ee80e3053408884cb078e024441480710c9e155429686470c7630e45b4820d1b151556088864f078e024430285ff09c219d42788dd8829b044426583c721f21ef2038c3c70aaa01c4325863b127614b427089510222132c1e385310d7e144c3c584f10ac227d40f98f83029a2532038c11109960f1c29886bf0a2602445b5852d09c201c460384f11bb2173c25d8f71146a3c940f990011aed173e2d885cf10be3772603c3c709c225425b5c3c70c821914323935d129a254608884cb0122061427885ab1ba9253608884cb012213c46c28de11862375c21185b110be07ba2aac11109960f1c048878b16d6253470185551bb6138429685fb0c0e190432286470a1a37f44ad8f89048216c442f88c50395253608884cb078e02443c5863b0a5a13844a348298222132c1e380910f1620a431d852d0bfe13843398951128f13c46ed48298222132c1e380910f16301c3de848b090e11fc610882916d6155470c8dda9053122423f84870916044426586bf078e144c048878b0dd2253449e89470f7609b436c86d310521d3c7078a350b9e3dc425d48298222132c1e3809111a230cc296864110523b6c7b792e9030930ce24c84e70d4a3b9c3e78329069e22846894c218222132c3de83c701221e2c701893d0f763e4c70486d3114213c476d8dd90c82437a3dec11101221e2c3de864d1c05301e08884cb078e14c4048878b0c9e2b4c7018b6905de1eec083827904ee06847f14bef864a12725bfc4f11c4d2b763558f4e948b191447d860f0a6527f650082b1899a0ac21e3c091078e026a274c4e709d20a42405c0330b5a0cac3e3889b23b5147685b8a3482230444298809102220f1e635818082230f1c27a8eb301221afc04d85130d561474405811110c6478c26389d91f06409420b90e719010446088880b0486024435f83c701361aac28e84f51d661ba43e38c79210e14d451a8c810d321a7c4f9c6fb105214b2088c3c702220a5435f86ab0a3a3dbc63e915e82230f1c35584f50f161ba4088871490170f1c27a880a8b1f041c0db808c8a3b13d4048809b0a261e2c374858f0a3a0a4c38a8a25204a3e8c46887e3a3ce431228ec51d0b1f13d4048809b0a261e2c37482430f92336c8438a25146a1c543a98fa30576234426f451d9d66024404d851313fa4dfc51a43c79d66024435f809b0a261e2c37486ab09e227cc38a82930a3a163c4fe8a3514023dc426383c68b1f16f437480910d5613c43c589f30a3a1c4404d858f18f222843f190108b1f006404892948a3b1aac27889f31d661474640858f14691476278878b0dd2024435589f30e22026c34c86fb0a5a1904322851d0fc6226c485451d8dd21aac7868e8f0a3927f63c586e90ea63e8c15d88d1217527ce278880b8d5604423f1c53521cd172e43990408b1f280428ed2b103150446263851c81c70af493a40a58c564d2a048c0a5098a1e2c374851501c61aac27890f30216024470a850b00ca147408887e3246e4b1228eca2514523e0c50083c7a0a64b0a088c10b0f1613c428a90f30122385428580a516fe1aac26a801901c61ba475c8715113204441e3887312ba14749b083c48a3b0064439895d1c8a40cc1098bef07e612721e3c5150f16006472286530789044644c80191c8a04440af8653123a11e46d1415f803221cc2e54111913200641e383bd113e368c6ba88730892254a071c5150d7e0294262878b0dd22aa42988f71146a1d4c7d182bb057a044488b8b7f19be04146258379045a038a088c5150f161afc37484c515523dc451a8753057a3e8c29880a5218200645bf81050be6038e72288c91c9a242484840a5898a1e2c07f80a50a322aa47c189f509e21592052c15f0032202c759811109da163c07f84c50f161afc28a8d770aca3e8c15d89f511923e0c20b810b01c6) (ReplayFast.packedGroup 6 0x1b1c466829f04e609bc12f87e11e4221fc428837717e902fe44686291182142406385730a462dbc05f861482930a7c76a802905860a2c3cf894f0e66223439a86290efa1b1c4668781051a01cc03a83c7216a03fc080810305e6148c2b684830c2a23040c281bd25762f8405fc4c9109900a685a8273057a233c1a6858901fe00a43c880bf0292078c1708bf0829314640a441e3a16a1674262851b12ea392c4928da8817f16243c88029069a233c85a82bd0f16191c16a858d017e1e940f184831b96247c6e2458d805242d43c5864705aa16243c8834d119e0af414f8ed508e216343f0c6b3209116362c68190817f00a485a878b0c8e0b5428985890f2203fc1a688cf0fc2120c6e58dc5048230bc48c81cb017e37440188191117220c635f92588fc31e2c30385fb0052233c85a82bd0fc2230444e8cfd05c237423f0c78b0c8e00a485a82d5119e0af406387e110c613246c882e1199d1f86139826f0f611e2e2c487910f151ec6441819083c716243c88029069a233c85a82bd03c60b84679891f19ed078e23885890f2200a41a688cf03c6247c6e547a59b9e0b8467d47919daa42d4139827104de097c3d882e5020618d23c5c58901fe0d3485a85310a6e13e4318c10b0b3d1636139826f10ae221473f8e7919f624941708dce805342d42c6863105ca162407f834d053e3b5485a802911ee224c44383150e661cdc08186a709da167401884c516ca12aa014c63105ca0b8440d834d216a146c32186491daa42d4139826f1b4a20d4418879103ce00a40c880230f151e466138c49124a312a014ced5216a09cc13781e703060644014878b910a1f7a318c58901fe0d3485a829f1daa09cc138826f04be18d414581010206224c3d888f70c8a18362ce909f032116261a688cf216a0af414f8ed50b121834145889311ee191428d8cdd1e2a2cca306c2bd119e162417182e105ca2e2c44388f70c921914306847308e209041f7851b162e10545a8460d8a362d5a2c4c58905c60b841728bdd16c116266798b3d05e20bb467b892519810d3646790b5057a0a7c76a80190c1a0d3431886b30f162cf4178873519ee1e342c4478b853e3b5485a82e305ca2e4c39a878d0f1518c6139826f110a215c5cb82e319f5183600c829f1daa42d4139826f0c7a23dc3068601110e0a2c33982e50e661cdc359856f0b4e221442b851b1c750d3607f88cf053e3b5485a834d0202040c33387b10f161e4439b863104660b84446828a869b03fc00c829f216a09cc1388721062a0b8417286310f4a13f428184dd069a018a3d2c73707de02ca3c8c019053e42d4139826f02061e2c7a3888510ae38cc0408ca88f1700642b785810a3613246f7473f80324c947d585028c63233c23880e91b961e34318863f0e7e0c5428180b3035e076c113473f820201f41138bd28c63233c2388dcb0f1a03a476a82d5185e199c0618da90ade1cdc1198d9d111a020418a460d9126409a2f2cc6700fa2eba283c6490c8e1e02275c26f04ce06148688f6f06de0d5418f41e388e242d476a829f0a0e30a4275879f03c60f1a283c27304e209bc133850711520b8c4678b5b1b8a030c6d0858d8c8a23dc2aac60f0a6d141e0f38cb9051a033421b80c100ea36846e28b5b0c8a08a6297812a83c7078c27582c304520bca275c471119e371440d864911ee224c447848b8732357a0f1c471092206ec5e590b51daa079c0f18c2903b617ec0ef43c78dee097c1378271078d0c663c7848f04ee0df43e08d4c835300e403480710dee1b1c8f081851ed6131c0d48ee723a2145c28386530c9e48020d4c0710802131c70b818500d2478437b81a90632097c1e3c27320b10c66263846f1c2e1b1c2468a5715662af408584d70ca6236c2f241a988de09c4246805b156504be28b858c814b015c098404f825e0f1c03880a505da0ba410e81a9009d0876139827104de15520d4c1a9014a0ba4237812309ea0a542858c608353029417482ed025e01c4139827104de0f1c28b86f70c6a183414a89e9083e04cc02f80430d82382c8e140a5825e01c43d280a505e60874149846f0352107c20c842108260a7437b84f50c1a145c2458b71169e2dec5a38b1514f2224c317877306321a94353873e8917145c02f84f500861b0431b91c301a22d242d8898500321f844bc9232835304bc03887a5014a087423782f3053a1bdc27a8b31030a06f457b81a91509029609783c709160b9c139827104de01c437b863511fa0a3427a82950376007c0128027164a029457a421d96ba0bcc14e84f516aa087427089b30c462d4c2ac8b5a843b145c5ab412f80e211c410e812f05e20bac17786f7164613ac597412f8f1e11c410e8071025e1bdc5ae8b3705ce13ac593412f84e609c413783c700e20bb4174812f0aab0a5482d421d88e2227c3c780710aaa0874379863112761f0436c86d304da09dc2478ac30d4a2254444463180e2223444386310f8209b444446318c1e181c2978780843b11c43c7821d0f1618c445f88c30c4a18a43c887c1129a25462498238929b13c46cb47918f9e01c436384710f1e09dc43086b1091e13c44d88ab50f2118c63c58071043a1b1c238889f0f1e24ec3e0875b0ece1b6413b8631091e20ec56186a4927711c467a8dc9091e124c1be822f1aa610c462c478b80e20874363878f0f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fc461840f0c521dfc063859f09ea1e3c6cb4085810200a444f807f04b60b7c17382eb05d209cc1378dc91fd62e2c3c780850a46149c28f85cd1ac6109469f883510fe23d406386010a1e167a042c6f70efe369c36380c5125e286203fc25b05be0b9c17582e9010200a413982710c7a0a6c14e86f7113e084c65f8b5f00fe1dfc6d386c7018a23d44498a1880ff37243c780850ade03040808d9b185a01fc1138bd08427221c574420f845a03e2042c0190a4e14a426584f50c461e3c26e8dda8103020412d808105ce0bac04280290f120a6c44f8dc9110e230c2fd88f68103021401480710f12020410782130c9219141dd82bd023a03e21ddc3bb05da0bbc66f8c12877732ec6048cb505e203e40618b2e842702041098084841f0204042802900e211cc095820f0427212c47b88910515083e239846d1036181c324863d0c8a190c12080f9057a083c491891d04262c3c60b8c15181e4d3c43185c71819084e15e841b170220d428d8cac841f03e459a8c1101863372040c08505c60b84040847308e20fdc040847108e600a404282e305c20b941078789039e084c42588f7110e13dc1dd891d1f6235b48868415044e31021ddc4731afe10542088c591aa6089c2a28e73124639f2109c2e505c601c4302863d0c8a143c2cd40818052021417182e105ca083c3c48c8316ba01f404082c1179a365c315821311ee19243228c2b0186368a109c60f0a1d083e3c4867d16ba084c1dd81cb041e212c47b8d611122472a107c6490c7a30ac1078dbe8777227c6e488870c5a230a109c67d19062f3480b87a51096084c1dd8d608f4b192431e8645185609040f391928cfb11cc238879f07ef084c324863d0481084e42588f7110e1022042c8cf00521e24109808505c60b8416f82e51c622e4c6538dcb01021e7c05940858426233c01480710f120fdc3d2867d010a02cc3cf84c9213e38341778d908cfb233c014878905d60b9c6e5825b88e20a6a042c67d00521e2403888cf0f4a222415e8eb305122254595870f010a0a5412d4895919e00a40388789010201fc6538bab05de2a243888ca308e224741f78caa9113319c0408b3c8f4b047417882bd19ed096e5cc8b3d16160af41f7825a8cfb084c467802900e21e2466c8e31057a0bbc17582f115123acc6ce8c9b16f638ac1448471123a01f471a83ef17d50fde10988cf005201c43c480190cfa0bbc17582f107ee1e9464d8e2b19b236745bd807d052a104c48e8beb1ae20fbc71a47a587ee13dc014471181d202045b043f780521e2403888cf042619f417882eb05de02cc3cf8d9d19820af438883f68f3f11cc23881ca8e2315dc27b80651d2a005c07b467d803233dc15e811d0ba3167c085859a842700a433e82bb057a084c038811d1d6615b491a4213805201c433e82bd023a0aec35f8a9309da233c3c486e90136144c2b8874f1cea383451988f10e22084c2e88e648e23440c44c8710842713b40388eb30d7e1ba446787890a261d3c51988f118f240945378a930ae239d45c984e10a4a213c792884d01e607cc0fd84730426249c5ff889f0c564b4233ec8cf005201c43c4867d19ee160c2b88bf1013519f6467802900e21e2417182e105ca2e4c6e584730cfa2a4c2b78e51045a030c62d467d919e00a43cf82e50cfa0b023cfc8cf00521e2417282e11b9639d448e84ed0dd2144c3aa8a3311e21c4635587108cfb1e2428d8e508cf7006433e85fb0cf51e466df855d0a96362c0858da08f173eac00c465f8a0618c22e2c5c5121a243c5ad45c5971224445ae45098b8a00620f1cf8f03c6371c4868dc083c724244838dbe8293452c4cd40bf817e32e448f8cba817f248c4908cec805309cc13790b51daa0a7c014879f05860a2c1468075017e224c0f187e10a120524241860d0efe1b1c47a887f0a2e18f46d2460d8c8a14ba0a4c50903c6052414f8ed500520b0c14583c70f3e42d40f3865302660bcc1f187330e6e1a443bf9083041a2c62284c02905863b540f18f21053e1e7c3f080bf051a009478483c7216a09bc12f834d0a12192432188eb0b1b0ddc0c145099daa0a2c449805f11ea1b1c3bf8513008600c452c8987130a280495f84eba442062a1a6c12b09060bca0f1c149053e3b5401482c3051602fc449828d00e6009c012879f216a0bd40f1834d09fe1424322857311ea3ad4275450985860a2c44983c704e609bc3bf86c711ea192432185091106427c26485b110aa37fa284c18b03224aec0f3839a869b078c14f8ed500520b0c05f828d00ea42d41e3879f069a14222c4c1e71c150d36207840d0efd078e14f8ed500520b0c14580bf11260a34039847100ea0f1c3cf90b50e6e1cd411986910bf618b4312877f021614bc2cf82ed025606ec0f381db1739052614f8ed500520b0c14580bf11260f1c3cf90b501fe040408182f30906052439a82330d22199c318877e82930a7c76a802905860f1c85a81010f3e03fc1798483020609bc13384ff030a06f495d81490e661acc44e8355065a2ee20a4c029078e42d408184ff02020a7c161879f01fe0bcc2418ed5051602fc449828d00e60bd4013872b118247d47da88f50ee6197c30640bf853e3b5401482c3051a01cc03a828b078e1e7c3be8781129e1b1c39a8733119a078c0a480be85ab3f8400c41e380523b543cf82c30efa) (q (ReplayFast.packedGroup 6 0x13c14d828b1e0602fc363877d05e20bbc05b8b6101bb11cc0c240bf805202143c7807f04de097c466837706b22d341788d54816f02140218517005e017c042810300521e3c03f808105861bdc027829b05163c0c09d80b714b203440698483083e10dc5b082f11b9502de04082c30dee0a6c1458f030486100a042c07f010200a43d380b7010a037405f8523023207041e3829b05861bdc757811d041a0a2c179854503ce06dc0808b0d07c60f843858ba0838302041e3808100fe02dc04280dd017e15bc0c284730f4e0704363810104260b8474d42138b8a2d820e0c07f017e02142b6827304de23340c5888310aa13247074119810201fc05b80bf0086021428984ed0f4e00a412f8471113e0b0c1e386f7043a017c3be869b0d761b1c08c81c1041f27bc4c681508383144c8b784c282a329640c24119805e06f40478977224625844e28bf7028e28da074c32526e60ce206ec7a705c615cc3c04085810201fc05b87a70052021417682e3024e04ac3c081e70dee083427b8118810b02043d380bf0c6202fc06e84710032020403f80b70086144c3d38029010a0a540a880e905c21bdc3be8b6d0d8d054600c807f010209cc13782e705be1bdc3be86c7119a048e44188551b9d037606e8081023b0a6c161860482333114620890f1849037600c8081017e148c03f80b70f4e00a40f386770c06189c31281db01ba04048b085450e122c7206ec2ad016502fe040807f0f4e09cc138826f04ce22a43c040b78f4e0b14293878080ff020406e80bf057602dc207807f0f4e096a03fc0b7023a103c08c8085017e0aec06e807f010200a43c7867b09ea048c178820f0052020403f80dd017e021408c80b7081e1e3c27a812305e2070208ec0b7081e046404280bf01ba01fc0408029023a1e3c27a812305e2054403781c18206084a0a8cc95164a152464b41239d7601bc64c411d8f4e048c75d811c816f046404280bf0576037403f8081005209bc12f86f705160a347598893003e00940a881c108e608943d381231d760bb436380b711ea024432486430b190896080865309ea41fa0e0c15100fe020437b80bf05760a347598119010a037401481c10f1e13d411282f10a2e3852112c0bf057601fc04086f701ba04640a881c100520a347598085020613d4109c51716e10706095812282a302fc15d807f01021bdc1458893051a3acc06e80190c7a19cc47a87a724c9048e3d3859a823300a4042850b01021e9c091811908e6021405f82bb01ba01fc014826f04be1bdc145828d0efe007c01286c711ea1924321818306ee3c0c0488491016d048e05f82bb00fe02040a84119817e0aec03f80810232048c0a8c6f311260a2a08cc085017e0aec06e807f010200a4178812b02323aec37b828d00ea103c2864123810a02fc15d807f010200a40a886291186048c272860482a3054404280bf057601fc040802903820bcc28587a68383021405f80dd00fe020401482ef0906227c14a82e9193a2ca43c780c513e1054604280bf0576037403f8029003e048c0a882f30906227c14a8c9d1652031407c822503822ea20a8c01f017e0aec03f80810eb60a32091c081005218a44619172817f02041e38029010201fc06e81510b8e0d3409182130c0a227c14a80bf18c9084e014808100fe03740a885c7069a142c091c12304261e3c31142138f4e04ac2cd86050426227c14a8c648247048c0594623878e1bdc1468eb3020613d466a82f116610d362e3815100fe0204014825f078e1bdc145828d1d660d3433e821d09060fbc311870f0e1633543d382f102062cc2311ccbf0c46335a1a6c6f7051a009c012801f051623f41e3862b26961e9c1a6889f052a4504632467d8b8e054406e807f18c631843118c5f05da0bbc11b8b1f0a82166a311c081005211c43cf84f50c0b1e9c1a645c781020b0a283c4ed0d5600cc25584af098a16a400c859c82a30204139827104de099c454847300fe0204014825f02a2317c10e851f0f4e0bcc08e81e70dee3abc604850703b5147e329867b1971054606e808105de0544207825b8dee1dfa0a8c08500520bbc0a882ed01ba0204114859b04b6147c287425b8c0a143a114c7270031075e28081d7016505463c786530cf633b206ec02900fe096c17680810eda19143bc8767051a037403a807302a208a4306812b0ae6079c0ed8c250e1a30aa114c64501021de403f876d051a01d412d822901b905461768151045311cc114425b81021db432287790ece01fc01482f304b6149c1e3828b051a017c44980730b8e19f41a684f70c4519f60f3810122c2076c2a2870d1619171e04083c700be0bcc01484ed0b8e188c1a683e303ce04040ed8b0d0e162c72311c38f01020f1c2368029113e0a542488185005e06f48e7808e8b8f00a42a2834d22760ba22a2c1e70202076c58d42e9913e0a54652425b81021d9c03f80290f1e096c1e384f519322ddc081806e84b700a4285808581020f1a03fc08100fe02141e340bf910e44ea03fc07f04b60b7c17382eb05d20204014827304ce32ec54c8cb9017e1e3c48c8cbd197e221c2a285c70b3618a4461829a8b8f148c42d88f51059151635c8800810b021414d451f8c1e1bd41fbc8f50d8e1dfa1ddc5270a5213d43c787eb1b2d021603f825b05be0b9c17582e9010200a437b8085110e) (ReplayFast.packedGroup 6 0x1d8c3c380c70d6608ac1118517098e49c46678f83018227d439084f30ac908ae36080430a2e191c29784990c223ed40ed83590f92382c7894223818e14c43b384c7187d084e30088f4826b233408fc7cf21a21a9436c87c08103181c307852e809f013c9968080817f00a403fc389091d013e03f8019009e19cc31280bf023e1e3c3c687370dd6097415b8731099a169c08184f30d5e37541118b72823f19ec11d80bf00fe19ec1438019009e19cc3128601023e04d411e8b5c826b245c4828b8f172623d441a8b4b083608b458d411f9c5e2e442a0840d1c9d02fe00c804f0ce6189403f80bf003204d476a811e826b227c2788e2e823f097444e85a71cc502fe00c804f0ce6189403f878f0f1a1bac39b825d1dea227427985a71c39013e00c863d0c76013a042cda10a7e3652040c02900fe020405f808500d23cf408f821301623fd409a81ca842706fc3c78b7e837f00e40348ed51cb60c541cb91650d4e0e3c2528944823f00a413a803501623fd408f879f092a145c6d040bf820602fc09880590a2e384c722854f1bcd0216040807f005211c40df8085026209d402c848f1b42362c29d8d94810b11c4040807f00d2084c3c7878d010a396c77a8721062a1a5c35986b50d5e1cdc44988c10c5a3fd400b803500723ac445485ad1a420e0c6d6421380fe02040df8471005225446df41bf817e040c112878f1c8a150471340bf97122df429f8b74810301fc040878f037e02fc10982259cb63bd418a86b30e6e02cc446862d1181084e05f81bf01021e3c03f82b7264a1cdc0598473020a0fe45ad41e9865a061205fc1bf01021e343c7810b017e153c0f48e090ef21c820f4c029121e241c4808d8b1c0a381c1c58495091e08bc1f18c39085e35a205fc10b00fe02fa0dfc07f0052040c2798b750262016405fc4c71bb1020608584c71c0501fe03f84e10c1a02fc996808100fe0b5428984ed1cea23343638e9b057606fc081805f0ace27d44c1812e837f02fc03f82d5265a138446682131a9a02043b8822504fa327c1b7852f0c0e182432382f518a2079c0f48423039636fc5fe83dd07c634a473982450c4206fc4ce89af26ba0a62112c029062a3f2c23883191b7d084e21a8c510c8e14ba05fd32d010201fc05f82130ef2233416a82250c8e190462b85891cd90896270852e842702fc466878f005201fc16a932d0e42084c08180a51719084e32288f50c023a120e0c8cd153e33cc32288f5111e221c42d8cf10d661abc48d8913197233bc1c5887e817f0204996807f05aa1384363852f0c8a190408e80bf0216131c569411d9ede46da05fc07f05aa4cb43c780810dd61b1c20684e10a5e181c322864721a204743208609017e0d5c21a842708363da46be8dc50d2a0bd40d7c3e3173d02fe3c7808121a21f1c03f86eb0d8e138429786450c8202fc35288431ed21abc4278363098e288c442818a817f01fc270852f0c8a4cb416a80bf035e24044898d51105e39e20d7cd4f1cf620bc4838e76817f01fc16a932d0f1e020437586c7081a138429786070c8a191c868811d00861df415d88c1035e35444178e7919c2215c6e280bf07c60c520d7c90f120e10bc0d7882f1b820f8c6bd41af9a6a0f8c69d411d98ae243c48389011852314c62a872b11820f8c3528c1f105e10a460e40bf86ae144c78089871f7a05b2040c53100ff01fc46480810f1a0af42638974810301fc04080bf0f1e1bac08e86c711ce1dfc28b81af265a35cc1098835038235242138c4884272b8c3ef8da51c8e244c724862911821cac1fa86a51dce347441e82f71a91070636386eb15c61f7c6b9882d106a1a946a4872d0e5610447248da1113a0e2c3ec822f16fa040c72e91a7064506be0d781e7023206bc0f3811d010201fc05f878f0dd61b1c28b88e715c61f7c0e082131b42369420d88351a91084e109862911820f8a0d7c38f010201fc05f811d0d8e3aec28b88c9044a2b8c0d742258abe249410ed25701a906be04080bf0f1e1bac08e86c700fe145c47587df0382239c62481af0c5e076c10983e30e564d446d242138f8e392448984c7144606120e0c78f1dce3dbc1b7872b26524cb4724891b113a0f746d0411d817e01fc040811d0a2e087447a8613110e07040ed82131232157c4928b83045e369a109ce49123608ac6d041c18f1e1bac0e0821d11ea221c447878f0dd6232402186c1042616bc2618f0f14b63f443598225123e24642ac8e5306f237b2112cae31ae61a94215877519b908763c786eb0c92190c0e0821383ce04647058e3c8383010c624855f0ab207547b98aec823b01fc040889311ea19243218517265a31242c48e3c823319340c840bf8102145c9968e44816f3dbc1b78147064501fe040807f010a145c7228e510c9a233448189090d8e393c72682db1f9e18a443186f311790216014878f05b61b1c36188cd0a2e392c48f8919124a395472b8da9071621fc24788b8810300643c58509009f18e4027807f919e1e3428c8e50809f145c02786c71f15013e46685b11c8500a604083c7005202143c7807f0102013c16286f71d660a348b982eb05ce11c444f878107763722027c085020600a427a807f01020b0c37b804f05360a2c78180bf0d8e1df417782f1016e0464598842116a90466042850b005102de040807f0dee0b0c04281030052))) (q (ReplayFast.packedGroup 6 0x16b44f1897302b5013e02780630321013e0428389009d02160148495009f021402780c12042026a060c65300c600642398abd0182021402780290ec61d9c3ae876b1b8a147c4668433086e047c69d8c2901ca2d6c1b781071fc6131c26940c1810a194c23980630032013c01488cf014e1efc04d8277092a371432290e4810b0304329847300c60064027802903aa12546df8abd0f1a084469d92fb1abe07040f18dc11b8a244c4498feb010a096c04d8da10a962d6c02c81371921096e295885b11ea20f2042cdbf0e56131c042810b1b15070601481d5092a11cc03180190ca6084469d80c11b7e1e34375804f038220e441a8fcf0efa371407387910b890706427865300c6006401481d5092a11cc6df878d009e070410886c116260aca0e0c02903aa125423980630032194c1088d3b1b7e1e34060804f06de23346e281731852096c2f9809b0ef20704295842b11ea224c6af425b8052075424a847300c6006432982111a7605cc1b788cd1b8a36fc3c68abd009e3c940608dc110a21acc3dc885b25e9084623980630032194c01481d5092a36fc3c6804f01820d5c108814704b60a1c00c88cd1b8a36fc6e08913103a21447f58db7114e16ec47a42879e4a00642f585f30306026c6c580e50aba2d6a12dc0190b7a3c7426385f31b1508463758019157a062c1ac92fb21a2357c1958d0706a20d4c1f283e90d6a1cca0eac063032906be0a393291e2e1a7c34a81ae8183194c2398063003200a43c793051b7d029604d8f6d1d660142031c04f014a144c03140a58996030442b80a5119a1b043e283fe814b00a405280c103aa132c26a86c710ae193414c804f013638141088e030f1e1bac12d88850db61a94416882f1c121df46a280f1086a30e212dc381071635146c5841d083238243bc8cc88423215c70286df0ece1dac4428e0919920e042198d4483ab215c265864d0f1a075470292f11c0507563c688570c9a07540538e708183193426580a5053200a40608211050e43443c687bf04b50a6626a8ad2850f1e3c3e0825b9c06031c72242118996193436085b110aa12ec7c18fda81830294265864d009e1ac406088610dbe1b8c46685b11c06026c5698e091bf61e3432285a310b50306265864d0182215472380c71c09030635884cb0c9a1f3c36284d501362b4c37286a513e61d72052c04f014a018c265804f00520b5431d80c70ce618042fe862504b61f3c13c82111bca0e3406042798f9e1ac44308f0a84b7233447a85b10b863802060c4cb05aa031c108863b0ce617fc29686250cf6220c868823515920304279810e84231e3c3e0894681831acc375930b0e621dac81440a5899602940ea80c10135075637181d4818318ec339862505aa19ec2d38df71baa226c44e84f3021e1cfa052c857099613542d38df480c7135404d404f8a2e030403180a5009e006442b84cb0aa613546f5404f814a018c0608517009e193442b84cb1c8e379c0eac88504ea137209ac4c71a463b0a027c029009e02943df821100c5029626380c1009e1b840c086df04ee018c28b80291bd6214442b80191bce24544918ded1b0e123c1f183f51a1e0cac05b40638182145c0278029014a018c03887c103aa1b8412d87690ebe131c56681351bdd096e28b84c71989018e05280c10a2e013c014825b0f7e029c031826504ee11c424782d91969096e35980a50182010c28b804f0dd6075413c88c90ed22a748688fb50d4a1b041ac87c9111e3c4c47a863d04b6337213cc04f0a2e030405281d500521e1413c811f15ce131c56684d50032218c571890915c909e606080430a2e23343608ae71f6a0d643e48d4b1e26094c2d8819506ed075636387650ec2233467140a584f20aec014804f03aa1f04052872084f30aec014804f03aa1f0439081030d660af437b80c10086145c53d90d1119a1b045c287611f6a3f4c1ac87c9111e3c4c47a863d16fa096e3298e0a83ab0af437b80c10a2e013c01482790d861b640ea8103026229ec08f8fb506b241445a441d5809e1b8413b82bd0182145c01484c7202611c42478d868183013c0148531081a020406082770dc21e640ea825b098e404c238889f1186462212dc531009e03043cc825b09e209e43ae87670ec600a4081863702622dec53c813484b70754298804f01821e6413c876b0ece020420687870052226c45e825b2026173c466882884b7040c27a863702622de20eac531009e03043cc86df0ed61d9c040840d03aa226c45e8cf919fa215c484801919e10756298804f01821b843b587670052075446684c7199d07563b5875d0ec6131c12d40c1809e14c43b5876300521f0406081d5018e1f3c985824484b72a6c08f42458e42195c38f84f3098e2b220eac0c10052013c3e0823d0a621dac3ae80810086145c0ea81e503ce1c84122829120f60bd40c284c71d850916298801f004a01d429785c1030606441bf818d0996114a11ec609261d0756014804f0f8214c43b5875d0086145c3c3823d0c9a132c390810303aa3dfc2b4423d8a620842117c38f072242aa108c0430a2e06440c584730ca60842060c5170086013c01487c1119a03043e286c110a2490c2d885310ece08ac11786470a5e184411dc1db032108be00c90d918ad08ae02187c50d82233442885892485088e0f38190818314c43b5875d0ece) (q (ReplayFast.packedGroup 6 0x1ee40a38019009e06440dc83d5137e271c4e48f83139626ac53b908f20c6249c07f80c50f0e12fc26184c50b5e16742fa8803012d070608988cd018221540e087b900861b041138357037e207482e9329028e227c192832304460e3c0c881b907aa26fc4e38f83139626ac261908f018a418a113c8550226088c0e087b902262334060821d044e32ca116c7b906660d7499442278382215402787b9109e051c060811313a24b2403489cd1382274c4d58a2b139e287c7b88a01031600cc02186ab043a1bdc11385af0456131426784d1095613b40c8819520c606e407f89d705263eb4146803b115108ae00c85f4844f03040a392c9113e062c360804f0d56006446684c3098220ac28984c50d163d7c07f90630249087646682bd03aa28f44ea8147211d084615e86bd0dd2434c0ea41c18f920d6442a8113119a03040e091a7043a084494689cf1f7a21040c5421da34e404c21d89cf1f7a0c4c1868139027648aa108c7c90d822334089804306b23c4c2d780c110aa07048d3884f0422088c21e42118d82010c00c89cf1ee212fc0ebc4c50be90706360851b1a59044e46680c1009e0194089838f1e4a07041ac92fb07221af479e82890576075451e89d50882079423e85131a590706089838f1e4a0194027846b119a03040e088510f8a226c35481d70fe21fcc19285ad00723dac0d5832082df226c42888cd0f1205bc0ea41d7941a29c40eb8f6d0f12249a0e0c11301821ee41c788cd009e00a40a3832306420d7419c92fb113e123c40d87891ba2372c4018a890dfa373c370885502f617d2089c065009e11ac46680c10226274451081c105763db40eac6bd1f8d07064e88a210d820752089cf25009e0304466846b00ca044c15d81d711e2087407b82110a4e3cf43558bf282270194027846b119a0304014843b087e044c1ab835903ca144c2938f25028e060c7e086bd10361ba4355810b0b5e28d451981c11ee2287c2618aa71fa2003426487b9259a3d3c2f5848f102e373a10ec2931e4a084602780c1119a11ac03282bb03ae270407b80f30a4e079475b843d0d3e1a84144835706b24ca47f181f31e060c940dc889f07a9075e3608a3303ab3c9407b8513191a149a08fc1e5200210ea089c4e3087d03060ea811f00ca013c235811301822334281802919223bd43908ed50592089474a87870f56006c01d803500724c9c0eb88510f8a227419686ad0da1075e3dc8eff2195075608f806502260304027850324760adc6488ed5264e459a08fc2ab023d05be8d78926823f030408f835706b205bc969869f202106fe1ac87b9259905be060816f1036047c1ac83571492044c4668029037e1ee49948333091e2b1466082d904aa195a0dfc0c10226292408f835706b205bc0df86bd119a013c28181d70a3607520ebc8cd13a2296c7568e0b1fa107565108e28837f233435386950d664ca442887c5113a0c943f98a471396146c115843e82df030408f835902262334027850300521bac3ce83150e4205bc72d9011075a075c28985230ef21acc09281db0456124c617411f809e140c0df81d50dd61e7408f81d7844a40420eac1bf022603044668a490876273c7de804f0a0600a440d80691dea1c8476a80b105b200e41308253088e35042479010837f044c524804f01fe04940f381d5009e03fc08980c1119a292421d89d1131204940f380d51066144c08f816f8dd603040278503062a3bd480883af1cb608cc3dd816e823f013c0eb83148227013c2398125023d030602780c11492044c07f812508e6079c15581d5062a06fc02781d78f3a140c0348ef51cb61cdc35386b3113222346e98039152e40c47fa41bf8182013c089812503ce11cc09080ff1492140c18a8ef50e423b5480883af075a0e3c0ea879d1cb608cc34b85fb03b606fa0eac8cf0a3608720dfced51ede013c01486c70f3a0b2c7e98b3b0e6e08cc35a827b0c5a0e6c70b41b19ede4ca2089c0c11492044c0f3804f0a064c9452482250f0e1e74467933512e9044e02781130f3a1bac363811f0a0606c44648fcf0a463bd4059865f0c4e042c00c8677099208dc1138c228363047c0ea80c10086013c089879d0a0627444e5898914de075c28980d9037e06c20ebc04f0f3a047c281859b1f0e00643258a5f10ae24a2089c11f0182013c2818029119e075c15e802d0036007401c81131dea003c05983150e423b540da838f05b210fc3658253139e1f7c4ca85ad14c2056a0ebc04f0a0628c20eac2ab087d044e15e80430a360aac93140c1809e11ac08f80c100ca140c089852502160c5477a87210592212c058803b006a07540dfc225037d0756467804f00521eac13d81c1832a0e242648d90823f013c281847308e24c92089c0c118fe233c032804f08d6140c014809b098a044c3c386e1023e079418a8ef50e423b54164838f016602c43cf803b006a00e40e0843f04f61a0434589cf14023ef476f8c750d660e5c5d88aea83831afc29c411f809e11ac28191d322ad044e02780651d56013c28181130182233c2358473044a0064235850324760adc2d481d701661cdc11483f91b69030602785030f3a149c089801908d6166402d84d90d8e149c3ce82db11ce140c089846b0b321bac03286dd0f5a1cc415b8625118208a411a822d08f902160388b212372164a031c0331642) (ReplayFast.packedGroup 6 0x27647698184854f049429185871f062a9c2d786f7214e263c00d89de85371324355889b0b4e215c7d289d908b63e0c52688d5097d0a1e0e5804f024a3cf405941d586de06c20a4c10b012e075400b804f0a4e052409281e701fe025c289901301aa261c7de85bd050e062a0eac5bd03a905260a481d50096075406086ab012e005c1158863113616b440c840083ab006404b80170d8e030423881d50dee062c2fa889f10de218c45f832d158634241a88355049e3b9a143c6c700d21bdc79e9011051a1c743bc890a83ab00a424981908293025c2de411391ce211200bc6bf0182044c15e8fc7146a3dc404b80170086146c55484c3098a16bc26480192529044e00b8149018e044a0a4c0c1009e052435580391e4a019423586bf01ee0aec0ea41138182013c0a486ab08d600e435f81bf022628ca0a4c6bf119e03040a482870a260a04646428782923c94032804f08d61afc06080f705763f1c140ca3504b7280411dc6ab1da5052611d8f2500ca013c23586bf002e025c060801910c616f411580c70b3603dc28382bb02922762111c863044508ee02786bf012e005c3e780c100521bf436988610dc206fc04d86ab006628d42928a01132a3b4c2de890b17ce24ac0c8884b06de2e9c7e542238d8a1ac433641d59eb2012e01c804a822723c4555804b9f023eea00bc6bf03aa28ec4c5804f0476005c28d8ea6802f088c06081130dd2075451988f100d231e427689c1009611c4354889b012e3d640598017003a00e40da8eb1186a0f547b783988477088c060811303aa28cc478806908e21e24467889b204a29bc493885718f213b451e89d5138228d47de804b0d52025c027846b15223d640598f6f002e006c00e803b007206d48368eb1029e3e841ea42238182044c0ea8a3311e201a463c84ed1382012c23886a91136013c15d82bd1d6e0a2423586a1071e2aac0598017036a3ac41ea41d58096044c23880c10d52226c3c488cf009e1afc7e381bf191a0aec15e84c50a2611ac03280f70512005c80b838f15563a540da8a29145e28ac2768a01139229d425383d50fde249a025c6bf022611c40608789119e226c354829317e628ac53a892710ae28940348a29140225848128097009e00a47e381bf191a0aec15e84c5099e1344289846b01ee2a4463a836d0096385c140863482273cf40894149a04a3f1a089c6bf0226030402781490a2607547e382bb057a11ac032923483ab03040278a3311e231e4276851b24cd052635f8113119e03040278c8d147628cc4c588f11d4e01a463c84ed0161044e060802d007216b405d84ed11361e2446780971e7a044c0ea89d913b640944b08a71124e213c42b814904231afc7e341d5807231d426286bf01821aa43748097037e28d497581c184864cda0a4cf3d00720aec75b82a70d321a7c0a441bf919e3f1c64682bd0bed044e02784730f3e46d205dc6a9243231e204bc0c1009e233404b846d08e611c43cf80bb0d7a206c3748113038207540df86ab0b5a21443e2889b20fa1fc45238a3f1e062ac20eac125214d06fe0df86e90d7a006c35592c91e7a090c3e4813b0d1e26e482241c1822602ec35e80970f3e11c423680c1082610440ea8a351f7a287c7ab81c100364b2479e87c9027641120e0c097009e11cc0928471214d044e027809708e604942388039214d02ee04b8473030a025c23880bb037e1e7c23988cd0182013c092871b08021bdc8538f3d20261f248d39065005a02cc35589b91e9213b422d89cd095e110c2d482228177025c2388d0d0182013c04b847308e2226c35481250802429c4a28038812f03040148113012e21443e2889b0d5202ec0e082bb20263bcc03486f7117e0e3c146829303d20cb41088493030908464668dd1125e37320f4c7f323ae3bea0e0c11303d2079c0c880c10226025c05d81c106b207a40f3818511362144014887d080222fc1968dcd24e634ba0f4c0c1119a025c42887c503820d5c1ac81e9028e1aa444d843f071e3c5c19287f3141a29c4494821110fa19440c2809710a2030408980bb08020e3c060889b117e37348cc9178842303040898097017621443e286a911360d640a383571e2e0c943f98a51139210048bc829307b606440dc818a83d3051c354889b139e272c5258a6f0fe624a41928f171e060cb40f48651031507060608113012e02ec354889b0f8a2144466816f14aa297450689d50fe232cc0f385ad030905be3e286c1225902ee15e816e812f044c06081c10176025c3dc88cd00520d5c0df9329028e08b444f848f0646089c6e787bd1b99025e04b81c10226084452d8f0f0b6208de02182358d82087626484c08423233410e40bb812e070408988cd01820d6405d8211043b16c44124211a34e0d6452a8a5d1e9227549818cb30276487a05dc7c906b2233415e86bd0a3a075204bc11301821aac04b82430f9202ec10891a68177044c04b8223162602ea04bc1130446025c3dc8113018200a410e8401045a123a04bc7b902260304111821d0802044c04b80c1044623340e0889f046a08dc3de8c2f1b9e200c685823b2282136c0a39176847717ec301823a846f05cc6164235913e23346a087bd1a7d025e0e08113119a03041ab8359037e41740a387b9113e0c8c18f8223071e010c3608096844f200c2e68dd0812f0c94014822d091e)))) (q (q (ReplayFast.packedGroup 6 0x27647c18983097e130428985af0f0a047415d8243245a0b0a10fc0170062017c021860f0c02013c35d86890d7e239c10f822703ce0ab427b850f04b604741598ec513b20b0e4af813b03090ace35f84b3099212dc00c8e1119a6389470f876b121a3882156c22703ce1afc47386f30d7619fc00b80310fae1804027802902261e7408582ad1ed20d8c14384710732123c15984c9096e00646de8db9121a36da159c793155d0ab62d785bd0992081c2d48184844f087c35f88e70de61aec00b805f00861f5c02782270226144c06c898713123dc44e882ad1ed216bc2f885bc855b1f5c1ab828708e20e6421c4287874222ac44b42278d7e239c37986850d7619fc02f80430c1e180427b850f04b63ebc08e82270966132425b80d90032218c71289851c3e226c478928e844f13dc35f86890d0a1aec018805f1d8a27644c1895f01b204ec28984b903023f3c71285750f0e089c70f425b8d7e239c37986850d761f5c2d785bd099248444ec8f83154e3f3c3c3910f1132227c9ac421f8d7e239c37986850d76005c02782bb1f521e143be810b0f0e1e742bd825b099216f410f425b89ee37846ec82279206443a10fc6bf1f5e005c02788e70d761bcc15d877d0f3a13dc7d484c9096e218c712889b085a388c4468d6a81cb005c02780290236039c072849303be06ec25141ff9d661bb41d08a1282271b1c08941cb813613147628a01145206b436388e722d506b635584f70dd21e2457d871507421be475992d482930c944a041138f3a239c16d40c183f62f5a055c5a90eed025e18f83e50645024e45f8f6b09b60cfc089816880cf21147ec8f68802f005c033818a802f019c00b86f7012e1b1c01480930156007401d80350182400a05ec5bd017a44f2060c0c10d5600ec00e889f08e2025c00b86c7005222fc2d688191dce1ae413b848f1b65044e316914081570304049889f08e2019c00c8149002e013c08986a9065a16b40d681b5039607fc14980ab07b6165c4e184c5140231d20ffc06922f202c41c784ed07aa00cc93689c28397013c08985ad0126030445f889f08e200a409284931b6506b604980c1022622fc44f847100d2013c01481ad0526070c0578125092606e45e841c38b5a0cb435484ed22fa252a089c0970226019c00b81c4835b044c03480170182013c7fa80ad0a02179c09241138182024c44f847100ce01a404b80170d8e013c8d3813b064e268c3e7886322960c2c4b089bf07aa0f4c0da81b92499024e03380170dee013c04b80c108023f2c8d380931346218c08983ef07ce1272089c8630dee3f2c1d08f3d1d5e006403485871fea2e1c2808fb68127005c37b8fcb074201a479e828d1d5e1004033804f0b0e025c36380c1003a00d435580930f9e218c7e991bf0682127445d85b9017b0dfc99f4093802e030444d85ad1031019e00b86f700d2052404b86c70182013c033871b08023cf47e5828d017a044c049846d07c20f741f181ad1f7602cc00e803509da202c3e78fd3237e219424e41ad809e03fc09281e7252102f601c8f81170e0602049c0c100d2019c00b871b08023cf435586f7051a090c04b804302921b1c027813b006616a4049812503963eec059801d006a13b440584af0f9e27647e9895f237e43fc2648b67017a378a049c0c10292005c033871b08023cf408985a9006604ec3558243008611cc0f38651012606d410f80ff016613b425789d912be02f46cf411384b6269a049c21b0a8e0552033c01700d20524027809308d6019a049c0c1113e005c04b804f0052024c0d681ff0cce16a40e1848f07060e2c1be81131186127442b8e668387030404981ad009e07fc333889f08e2005c04b85a9038507fe02780c1012606b40a4801703fe049428085970b3606343d084d883ff03042388093017e16a444f8017012e070e0e18db282271b1c3eb8112838722fc8a087cf0d8e02dc1cc8327155a33fc4028fd2835b227c238802903ce194424981b9035a370c5e58c290c5a28b20d6c1b90052124c0d6839b17f218fc14341ad92ca189c30486768127005c37b8149012e1b1c060804f03020614328809303a6070c0d682290ae906b6014849303ce227c2388dc31852230c30381da8127013c0608097002e052437b8471030200a40c28493035a00e444f80690d8e2e1c0578f190b22024c3bf88bf04fa1f3c24541ad913e1b1c28085810b06370c7e788e7118505260ff8185018206b444f84710292025c00b804f0a4e010c28986c700520ab435584c9047600cc2d4933b13b2081c34389610b5e2ec408e8f1d016e0dbc464872f044e06c2156c0c1035a052419685ad24120a9e526829b88b608ea0ffc1ad08e2042c0a48017009e148c06080290926194444f81ff0992362c143c6250ced07fe6e1856f233d06b606081ff0d52226c0a482870ca2005c027852708e6042c04b84c90b4e0a6c0d688191b1237dc7b78147127d06b60f38f3d035907fe00b804f0a4e025c14381e71e7a0524328847302160304264829b03fe06b601c804b1f023fd478c81ad187107fe26486ab0f9e149c80980430a261b1c11d80330b524cec96389d9040e1a1c8d3813b12c2272c2d781ff06250a6e0a482870ca2013c239810b005215bc9828d8a850f052404b8017009e149c021851301820a1c276850105361f3c26486ab054e) (q (ReplayFast.packedGroup 6 0x3c9415d805105ee218426c40ab802e00c414982e9119e0bb40558eb3242227648128c8d1f8e3c9428982bb1d6e03f434981fb0406045a174c03100de017c021895f04f327649084079802e13dc01887c70d0e1a2c3418243027601e4055806f05d2017c02185a9249502ae44c801709ee1e2493e910f144a131481281be80f304ec00b803105261f1c3e487c30d0e1a0c121827910c60ba41768eb306660bcc03c80ab146a3f1c6348eb6815713dc0188a01132a12bc84680aa8667006400b80410b7a0bdc51a8a010633075c76242f7919e32347e3851305763adc07e820312550bce00b80310d0e311c4af8a3b13b206fc178c4c51d890bb600b805f057a010c96b8fc685d31f243e38863003200c4121806f00be010c4af89d91d8a13140f64279802e13dc01882930b5212bc4f1827900de017c021897084f3005c01884f70b5212bc4ec9025009e233c6468fc7037e144c15d82bd1d6e3acc349805104f206843a541138c26044a171c89f13c20f5c0dd8304839f1b1c37b82bb08621dfc3be8291018e239c3178a8e835b23341ac88551045063627b84ae822f044c02781ad031a233c47b82e305d2045c289809b1d663aac23982eb039e372a175c04f00521b842c186fd25bd045e0c681ad022e0b0e3c381cf8f123b54893411782260ba402781ad031a23dc17182eb0a4244dc08b80c7119e073c23986511b962a246e241cf9d663c943e781f3023603cc17686a505860a1413f8615039e1022176d33515b10bae467804f1b5211cc3a541178d8a1b2c34c8f25119e09e4027802905e20bac15d8eb7073a3acc150878904f6372c08b847320510bae3628699119e00a417580f105da0aa413e87891b02316c20a8dca85e3013c01486fd0ae225f2176c699119e1f843c48c5b1b963a0420d89171aaa20e473f42eb873a1e2437e8cf685d30b8c089818d11ee233c0d687cf009e00a415e851b05d20bac17686a50d960b646718cfd1982247448d8cf30af633da176c51b0df60a1429b8ce285d7146c24c853715cd0ba628d82bd00861afc46792c70f9e005c01482e905b21b2c1ba8f690b5e130c4f78f71131a28d49168c8d05d60aa420442e98a36338c274853685c7044c0c688f7035a0b8c28d82bd119e1f3c17482a907e21ba44048acb0992218a174c7cf05d2203a175c05f048606d40e4802f0276257c4c88d9285d3146c15e801700be010c35f88cf258e090c3e7802906920fcc017813b257e150c4f385e509860b642d786cb06ea3da2171c7cf05c63c2a173ced526cd0b8e0278029035a09e424a818d05c63b5475982a912fa3aac2b8873285c72184431804f022623dc46780290f121bf47598eab018e1324706418d835a09e40898017009e00a40c68495038244dc89f886105c6149c743809a85c71f3c407805f00864b1c1218349005e04ec159c97113c60b7a13cc7cf10ca4bca0c6c6c7035a1f3c0898017009e00a40e082b308e60b1416186150cce3f4c27b82e3100e203c13c8865068e063489e42e395c2247456d42dfa4220642162c4990dea1a92161c7cf0b7e31ca159c04f0226070436381ad0f9e005c7e987cf0932126c30a84f7156a201c4078ab904b7218c2d48348835b1f3c0898017009e11c416281ad0d8e07041cc81ff852a227c6438d63158612820e0c6eb21a21e7424c849b216506b623887cf0226005c01488cf11ee2b146e8889f0732359417a865706de06c419f86cb0d8a3bfc0de8bd303b20632089c7d7038207fc30586070c1e005c089825b119e1afc0d691310d660b14238860100520e6415682b30cae1b1416a813d23a200dc01e827b06860b0a16ac8cf08e2005c0de81e117a6212c5de42c58052123c14382c390ca2022159c8cf155a212c56242ad9e4a1b2c1ba935a839706f469241ad839606b42898a25204a323212dc04f04b507fe089804f04b6233c08981ff002d03a6074834883ff183c30586010c0e3acc0ff92d1039606b43c482bb0a26289481287548383044c00b804f04b61afc3568265055a07fc0d686e9038228a2156c04f04b609943eb802908e222741cc8329055a123c249828704ea09dc0cf84d90992169c68842ad919e181c156884b110e358a156cdd1111a3592143c02924e5096e36388e70a4e45aa113c1891109087e12192bf0276261400a80d9137629a2089c01700be010c307860b0c02181c0278031043e089c15984ed0226233c15e85370a36096c3c388ff055a4964554801913de166c4c691b082270acc276821f044e1bb400b803100be010c3eb860f0c161804303804f0d8e239c089879d0efa144c08588ff0576496400c85bd0b3e3da408e80ff06ae034c4c382871f7a3c1a159c21f044e1bb400b803100861f5c307860b0c02181c02782b30d8e239c089879d058613242de8faf1ed20474485884f06ae1ab414385ef1e0d0b0e0858513097e279c4ed84ab0d4e1ab4352913111fe2b6456b856f1fd90ace00b8031009e233c15e851b055a2b2c554868113ce276c25542ad8c0e183c29b84c509920a5c132c3af016d096e28d82bd119e005c021875512ea28ec264898b14b20642113c60f0c02181c00b802909ee143c11382bd0a6e146c3c48cd11c2a0b6413286fc844f005c27b86c711ce089c26485bd12160474405818a844f239c37986c7002e00c402f80431d8a) (ReplayFast.packedGroup 6 0x1ab417c80051132129439984ed0d2a12bc22d8a4d0fee213c42b914c8107018404180050276039418680f1015241ec15d819b0309078e35688571f8a48820d6c4c50a2606020cdc01708e6079c9168fb9087102a602780790f3a005c014847106521acc0c28493037602a40cd864b0ca2233443181e281e3013c03c879d002e03c423883290d664c2c46681850337017c0dd810103ce428c4b140f1809e1e7415481850fc2005c08084730052061c0c4818b025a12542d38b5881cb04ec002804f00f21e7400b8391045e0aa415d87e1030a48b44c380c3940213aa041c01700be013c03c879d00c2090c1898391045e0aa415d87e11336492403fc185130e48b203cc08300f20184121801700fe03c44ec89e3005e04ec195896106220aa41c782e700862122041c0c30226087c030808317620612041c0c300f2044c10f889d06520e4423880171372258422d89bf0bda0f5404192210321030e03c83590d7a21447ab907d14aa0964078407980f2030c4e7819b06b2206c1c88abf057a3acc4678471087a079415d81ad1e4a180430980f301ca03f20cdc01700f2044c0cd821f1376162c14bc18504b704ec870421f872211c446780170052124c0dd821f11ee17ec30482f503be2ef210fc39108e2005c0148493037635948188bd2835b0e4423888cf002e013c0148abf087a0aec15e81e51d663c9414880fd01e640c4292811b11ee124c0dd8bd28337005c03080791762030c4c3819b057a146c888419b802e018403c8bb103160e443e780c3138611c410f819a8187018435f807908e2013c0148fbd1ee2287c5d880c30f9e044c0c584c91552096c06390ff0e96123c32881ad05b6438c5798abc84b72aa423888cf009e00a404d852511ee06142498d90843f13240898471119e013c014886110ca123c0d680c70a4a23dc6c841ad83020b6c02c84d883371acc6f2820511320c947cd83d4818701840d6818a80f322e435988cf002e013c03f80c313b201e47c182a90fc20bac554809a81e30aa407886b31172030c3f082eb030103c60c5804f119e01fc4ec8f8305523adc356845b149a276c50389cb204a01842d388570fe204f42648aa903360e747598f250a262a9c0788a150eaa16bc0c1891b2095066e0278aa90bbe1d2a03fc07f119e005c027802900621ab41548eb7052e066c28982e304b612bc179805f060e010c10f430780fe005c180c03109d50bce455889905521ab44678017009e14941ce8eb305ce039c26488f7142a0f8c3888d1708e6065a12ac25505b10b8e00b807f0d5a00c4171419b85521ab4018807918ea12ac256818109da169c26887ad05e60b9c0cd83e905ef1ad401e825085e7146c554804313de26348854297802e01fc35682a91d6e00c414b82e384b612b20cdc39d0592066a14bc0170d5a00c4467804f00f2144c12d84af09da0b743c38755146a28ec5198fbd13160a5c910805f00864afc885429780c23acc2648a150432062a12dc5a71ff101fe4678017009e1acc45c897d09da00c40618079095201fc40d825b0b0623cc28d8dee80ff1f3c03f40c391721acc4be804f0ae2096a03cc4c509920a5a030c0170d061f0c3e487c700f21acc03088b901862764171803100fe4a5c25742e380f23b52061c06100f21f1c02780c3056b1bac3ce825b85521f82061d02500f21f1c03088b90d661a1c34588cf1daa0b0c3a882a91d6d01fe785825b101d018603c8ed508e2005c027807f119e018426284c9052e144c0c5813b0186162c87040c38d0e1a2c4e38a3b03964b2c3ac406180fe233c23887c902261a2c0278029017a018404d852511ee3644247828706fa345417d8d4680c31a2c03f88cf017a005c01880791daa0e4423887c70d661f2408987cb0f9a1a1c341804f0052031c06182b509260b6c07f85910b0a1cc439a889905260f5c4df89c3138a271c7c18a01224626ac25684ab010e187c277800900c2130425f86330bf2280c2d9865104410b6e75988cf072211c479280f50c5e080c47b8d64856b013c3a540c3802e013c0dd874a817b0af428d8aca80ff005c01880791daa11c43e386b30f921a1c02786c70f3a01fc26280c705b61dfc46482bb1eda010c0618f9b017909a613e8732817b010c01883910f8e1acc3438683048602f418083070876273c4e68a0113820ad425540bd80be156c50b896713a2279c05e40c380be0e44121813b037a4afc4b389e7139a02f64bd84bf087e030c4b1407f80f21f243e38471005202f4264807f155d02f602780790f3a1f1c35987c90f8600a400c886310da27ac13a8269017901e6345801700f211c41c88295113e13dc7608a2f1392072c171407980f21f24343868b0d06090c00b803109ee0bcc90884c913b2278c5008f831396260451487150f0e1e2436382f700be010c045895f097e1bdc18383090a26030c8f742f7809e149c8b642f3802e13dc03c87c70f92218c1798a29140216f417642f38f921f1c43180190d161a0c38c87151226246448d8dc119420f7c1f88d7b05fe34aa176c01906310ba651480ab898a0ee203cc07903161f1c03c801709ee0a4c3e486870d161a0c121804f0156002c90884c913b23e0c4c184bf0982144c2d7818105d21bdc363806f1d5e4a143bf87850b06037c475916285d3005c90889d9204a3e0c5548fc71d66))) (q (q (ReplayFast.packedGroup 6 0x48c0ce41bf8f561b546e58dcf10aa247c00c8dc4817723340148061045a051c964848f002e06f423880ab1daa1ee402783ad075e02ec5628bd30cae07640f085fb0bfa17fc45b90b3202a1eac3d840bb80c20ebc1d68029045a051c964848f002e06f423880ab009e206c47a879d0bf6148c321863d03c22f245e68bcb178a16c448f84b1179e17cc5e040ab8176018405587b9002e00bc02784f7028e4b240de8295037e270c4e28a01224607a404741bf828e06f44eb40bb802e02ec17481bf002d02ee00b80bb037f13dc0ff40bb817601845129025037e1af405b41ff83fe1e2437486ab0e2907fe03080ab002e0a5450e40bb80c2005c1c78f0308e206f414a889f07ae27145158ba48157018400b86a901760e3c0558f03065a0a5477d91a115f502ae05d838f01561f143e180610d8e0dbc0d88f031136005c0148471052a22fc14381ff190e093c15c41e985e2017c05440bb80c202ac3e280b68157226c3548061002e013c01481e9098a02ac05d82a18b5a3f1463a40bb91361aa4017885710a20bc426884cf1ede28042d684f7145202ec8ed8325065a0c8418e802506be0b6c38c86e705420a3a16dc2930dee0a3a055c1e91136018400b838f1e0611c40de829507ae02ac4e141e985b6018400b802903d2213c42b885102263dbc1b785bd17ce1e8c20781911e060eb44608077092606ec5fc41e985b60e3c0308f0311361aa400b832d03d10b6e03082db149a296c0a380b704b20c9478b835702dd0b6e00b82b388b601e2078c191036e055a03cc6a9005e16b40c6406180c203c403c408389ee202a03cc07901060184078c01709ee202c018889b01e1096644d86a90ff21fcc2d5884f10a207b600c81ec83d30a540f44211949a1fe20cdcf6d01d31dfc3c086bb0d8e23241ac85b11f65020e027819b0106002c97d8211260603a2108c061009e066c293809b0106000426289b908b631d4275408383361bac030808312c226fc33592fb00c201bc2f6419b80860b6c4dc801700be116c0308243002e00c42ad813b09d503a67b68ea88153149c04d407f8d5626da030c243002e02a402f806100fe03a415e8211146a28ec12c8a01246103a6030807f0152005c074819b05260acc35584f7030a0ad6018805f0202022c4bb897b1306280452c81ad09550ace0cd829301d2005c054805f048600bc09d82b3036e040492d8086856704ec00b802f01d2018403f80a900be090c1594297889e296a0cdc0610dee0e3c14582bb01d201fc0548017033648c40c289d9130648b20cdc01700c201fc37b838f00620a2c15d80e90152017c121813b257e25c44c289e3245a0b7a074c043015101fe1c8804f05690186054819b1376010c030807900fd01860748061033626ec5d889c708e2005c14a889f1f360f5a0cdc0e9052e066c00b8e8f24610b6e021807e852f005c074858b015225fc3598ed50062013c03c879d052e078e02f81010376258a074c04f01d226e44dd845b03c60ad603c82b483c7005c0f180a884b300bc09d8015808600520f1c05f0486010c918802f02760052074c1e30dee09640f180a9008601fc030801700be090c074831305b600bc4b889e32422289a16dc0310f2a48c2074c1e304b21b1c054804300fe018407480170276061491f81e7002e0404239813b009e260c4e5922d14b20aec289877f0f0a060406f8583119210f427b82f9167d096605481e3008601fc1ac930302760614466801708e6079c21e89cf13a228044c48a590a260bc40c0407f8dd601fa0f1c07903c6144c05482bd119e005c02f86e9042228ec519898b1d46010c05e93530609078e05482bd119e005c03c86e9042228cc02f8043017a13149a981808153013c05481cf03c601e402780a9039e3c944b441e39e4a018412180170d56096404d84c513ba072e76289d90d5609a2054c0610486005c0f180a90d56096404d84c51d8a276413480170d560964792804f1eda3acc3a581cb14324bd437b80f703760e8410180df07ee1e02054c017009e01e429380a90e9606ec0e541e3802e078c0db81cb9e4a013c0e580790f3a149c3358f6d14324bd4923878083973acc79280610486005c35584f704b2026c2628ec513b2278c8128981039603dc07f808d00de09a63748ffa84b30184121804f0a26149c46786e90f121afc3ff41e39e4a0184121804f03e6046c759874b01e6149c35f80790d56072c37490d280f33b5403c41cf8ae6161404d41cb857608447b6419b80c2005c238829517623fbc0e540a98f3a3fda041c07f00f23db403c804f0a4e026c26292fb0f3a1dfc3c08ea90d7623241ac8fb30b620cea03fc01700be013c03c879d0486020c054807f05521f84018855b12be265c4ec9221031616b4776407f86b2005c02f804f0f3a0184121839117620c44194930b21a2062c2649249039e01fa054c35906ae013c03c879d0052001409d82f9060602a4238819b261643440c584c9039e096410f81e31572123c14390ff154909663598471005221942478aa3155a2a644018268843f11c40148ad5158243fc24741e38f9e1acc23886c7109e174c6f28be7108a081445b8643050e2af433b818483372274078c06101cb062c2d381e2815304ec02780790f3a0aa43f0853d009e01e43ce82a90fc204ec002835900c202a40f1818a8153) (ReplayFast.packedGroup 6 0x23441d1419da0ba169c3568181098a051c0ce86c10b621f1442982d10fee0c9418f86a30352010c7bc84c08353417442985b1238a3f8a0cec0bf032f1b1c37b927b005245d208bc8530f8a22744658d0108ea19448c540bf831602fc08b8bbe817f02fc35f851500e2062c265835706ce0dbc01485b111a212ec09189e71e1e3dc435988ad13b6296c51a83b71e62117208bc0bf0a2a045c792818b0996051c82e8185125a065c2d785b10306283c1a24197817e1afc28a818b099612ec4f389db0316045c0c2864f20ba02fc79284cb0d5a3a445638fe30a5a18ec14c40bf822e062c26580bf06ce38b40c2905d0b5e193c26a81810a26169c2ec8a0514163e0c22d84bd00024882091c35706de1b048f484ba817f062c0148113022e132c26a81810a2614ac0cb905d06de1b0425d89e713b602fc7f1849b0b862b4205fc4d50302484405f8122832f045c9838117031613540c0852b0a2600a408984cb0dee3acc7b6828d032e3f8c77a849b15a2170c0d441978b4e1ab40188f8d0d0a1b0490d866082df169c567414d8086145c2658ecb1e9a12f42d78113023a00a44764117831613540c085310086145c26581171d9612f48fb80290225045e0c584cb13ce27bc4ed898d022e05347489221074a3e940348ef51492000c276812f01fe02c20a6c9e713b6045c4f7898d031613540c0840d0a62145c3dc90c5029a00a452481239d0a178208bc18b09aa060420684cb028e403c6638fc9203a05dc82e41138b5e16c436388db0239037609b8184817f1ee419f90ae81771ee44398f9c81730a5497c407591320f52030cfbf095d013e3ee8a66805301d406e8075030a00a403080b903aa233403a80bb09b621440278dcf10fa062a05dc11300c23c0a027c02900c202e40ea8075009e206c05d80bf0a4608a40c481810316215432891431b8100a603a8029031212540c2411380ea00a45408075030a044c03080b903aa233403a8017031606ec5e988550ca2373c6e2887d0c4e1ee422a411380c202e40ea804f103602fc291864925ee01d405f86490c1202ec00b81850376079c8fd40bf80c202e40ea80751ed623d46428b088177018405c81d50bf6084a05cc06100ea3ddc19f828708e202e442880bb10fa195205dc075031502e6030836f022601d47bb8471050e0cfc7b580170176233c05f8f25017223dc3218649030502fe05d88cf00c201d47bb8f6f073211c400b805f00860af428d921f24c502ee03080751eee3dbc1cc8471067e22741928017006206140dd853d14e502e644e8dd1118218b45e98db50376169c0cb40ab87a20f5c19288991011025635685ad02b626444b9895f14a21a343fc4075815601840278029028e025405c88cd10a202ec05f881b022e1eac0b78ed51e0645941548eaf02460c8c78b807504c21a543ee87d510fe355c6c18411084e373c62e83f5092a07dc96f84ff0c2905be030816e822f02fc05d80ab00c2045c0b7c36b024701840148ed522ce0b647904117822e02ec030814701563b5478182a906461a543994117817202fc05d809510a2233403081470156005c01788990d7a1f1435685ad0fe2291c5268a5308b6208c76a8f03055212bc1ab84ed06461a5439a40bf8176025405c88510f8a01840a380ab002e00bc02786eb0f3a02fc192811711320ff41f486ad0b5a476c3fb84ed148e1cd45298695215a05ba08bc0bf064a013c055879d0dd602ec04a80b910a21f140308147002e00bc35685ad0fee291c5268a5308b605bc257835709da1cdc3988695012d02fe05d80b9012a01840a38017005e1ab42d680bf09da12bc4ec8a5302de03361ab906e817f013c05580bf0f3a02ec16e40bf809e02ac3ce80bb012a02e442887c500c2226405f81af06ae1ab42d691eb02dd02fe05c88cd012a02fc3ed80bb015622ac44c804f012a02e442887c511ea148c32186ad0b5a0a846cf84b11b5502fe05d80ab1156025405c88cd08e602fc47a86430322025405c88510b5621f42d88e58817f21440c885ab10fa39a205dc0950172005c238889d065a06f406680bf1a1211c446680bb1a15033600b81bd012a227423880b910a2233414380cd1b9a373c05dc887017503361c3835504da21fa05dc471119a23042fd862d11ea2f4a05cc09500c2051c00b802f02263dbc05b836f071e4ca44b580b90b5a02ec238889d037a29ca05dc06125d502e60308f03119e018400b8471113a06f414383ad017207842fd862d11ee374205cc89d08e2233c5e98bd111ee17ec460409580c2051c0558017009e00a43dc822d259211c40de848f012a044c05b839906de0eb405c88cf0176078416a8bd30b8219143248bc50306146c79240bb8d6617ec45b8116817306f435991f5038229f42fd81e0812b00a4030822d028e4b242478017037a11c405587b9005e013c05d832106460cf41ab81231036286402180950cae29f40ec80b9019a133c43a91a4819b1b042d885a9099247b426040b980c200a4409819d10aa220c264821e812b02ec091881b143201840a387b906420cf41918029045a4b242478017037a11c40558ed5009e1dcc20787750d860a441458813012a2f145d680cd018a2e7457c80b90251048e03081470f7202ec190833d06462334014822d2592123c00b81bd08e202ac0278ac517a6195c0ec81bf1026)) (q (ReplayFast.packedGroup 6 0x119208bc1b5036e121c08d8d66819b00bc0aa85d9036a06dc325848702363b42061c017007a144c01f91670b6200a404d84c5006616a435584ad13b6281c2ed884f10a6234a05dc84f10a61ee40b1403f807a144c04d8017098a44a4014803f18ea276435687c50d8213440a381910bd24c1c781916701761ba40b98a3f1e2e004c0a440bf9d9a0adc960403d807a4c1a049c017028e0d9c1c9820105ae44a478b805b08c20cbc0d08478807b00f48f392b6807f22c42e5403da2ce1ba40a392c90d521f1446886bd007e16c44298f99007a490a01fceb31e063c9400b81470322064c04980bb02e63c5c19183350d3e06ac01f901081773acc7928147030602fc19a80bb0a4a026c07a84cf223902fe7598f031e4a005c0a390cd06421a7c0d5828f049200fa05dc36b1d663c0c0148017028e0cd418b80bb0d321a4c37c88fb017e0a2416086cf099e1ecc8d440bf84fe3cf41f883fb036e128a05dc33500323acc781814705220a3c16083fd07e21b3c3d9887912b9024e00c8f030052051c2dd817b0bd63c5c191869f0fba0a3c47d83fd07e2255a01ec00d0d1e296a00bc0171eee07548b7809306ae005c7bb81d5007a1af444088d102fe144c05f80bb018628d450f882b0f86457a061c029089a2f6c34a915e81771af446880290a2602ec51a915f22ce3acc34f86e912621d6205dcf71143e2a9c41587c5099202ea049c0171eee051c837403d802e3ddc0a380cd002e3ddc0ea817f017e1b042898527008600f42618f0f14b6051c0c58f2b259100f600b88810052044c0c54017807a0d9c0c58093002e16bc2d88f6f0d8e26d200bc0bf031605fc264803d06ce41742d3801700621ab41034093807a024c77180c3031600f41b3905d002e024c05f8147218a0e8c8fb86950f863c5c19288530d7a3b5402f85a7030a04040dd811700621ab477487f723aa258a061c18b007a16c48fb403d8316005c018817f007a048c06180930052144c0368ed5017e1ee482e833f101a22b4404829f054a21c40c388128247005c01e802902fe144c08980430992083c25e40c38052005c049817f017e1a9c35980310b4e030c2648113040d030e04986b3002e00c401e817f0a2601b204cc04324b101b60218830807b005c049817f0a2602fc29386bf007a1a9c34b86b30062062c26485a71f1a16bc2d8834506de059c0d8403d813205fc05f809300523ba400b8147007a01b42b9811b0e6a1cc40dd846f052622644568031146e030c4e1409981263b5201ec17f017e024c0148ee90a26051c34d86a30f723dbc85a91d1021600dc01e8099024646a440940998352062a036c17f017e149c35f8029002e024c289814700da126c04c819d0992061c01890b523a200f40b785a70d5a3e342d7903a82df0cfc456932e80db05bc05f817f0a4a148404980291dd2051c0368731115a22cc30a8215075a0c8a10ac17f017e144c1b7810b0246084e00c859e80db05fc05f85250a42024c0a384ff0c2a0eb403681fb064205940d9416f82fe144c0a387dd075e099426d82130645005e049817f017e051c281816f0a4214947f1806508d61a8434b849b21fa0e9c00b88a5259d07a602682d304ad06fe3288df0833b126c8e3416f82de02fc049879d030e140c0a383c70e42396c16586950d661abc198887704520c7a0b7c093017e140c01c814700d2290477a8721005202c48bd8ee9009a396c34b901c8127067401c817f017e042c0f480b706de06c41c7905d064a22840c584c90b4e05bc7f181bf1bee024c44688c51e36044c332850103a6167c6f98aa71be237545ec81250e1a279c10a89c107a507a60f4818b0f8a1b0435584c90b4e214c2d882d1236508a60bf85130427062c091c4c90b62048a0f4c17f0216067405f818b0f7208b482e833f09b613242d88367154e3dc451a81e90152148c0c281e708de0eb41e381db233507a60bf8513017e051c468844d0a4a3f8c1d783c115b106760a3819d06ce0e8c82e8f17064a481c0c5419d852a05fc05f81e90dd2062c90d84c920ba06741b741e989ee1aac08580a903d206120cec6c1052a144c76289d91f062a9c25f80091df206ec705417f817e0604262819d06ae0dbc0bf821303163b144ec8f830d82051c2d882290982010c3a54213833a0d9c109833f05071ee40149216842706741ab836f042605fa114cec513b23e0c01886c10b6207fc26092c90012087e14a81bb1df1084e018818b03ff1b0492941e980860ad20bfc19d06ce00a405f81e91e360d741b78185078e1bdc200846f091a07fc34e877f1eda079c546817f22de2aea0ffc19d028e05dc80e41e9807206741b783670302131405f88d100d207a47f18aa90a3602f44f786e9131a3bd42818ea7016107a6034836706de23441b58023223e071e34b86a10a360af405e8975153a1ba43c38f33035f140c39a419d831641740c084c5017e169c87f909f033a06bc05b81b1066e0e3c19281bf030a07040188659037648844f189c91d66498476a802908de3ba41ea83d111320a4c399828d0d2e1abc14184d883834914246846f0b4e2ae47f141bf8d7e010c554851b13ce27bc92c89db131a000c01680311f4a01a427691f7057a3a9c06c80af03ce071a0d7c6bf20ba169c35681470b621f1442982d10fee0c9418f8f170d4606a4021851b2486) (ReplayFast.packedGroup 6 0x5c77a80710d7e3dbc01984c726621fb44f388ad0d66276c1e1873880c300f400b807900c201c476a8ef50125018603c88d1005200f400b814f01fe024428d806100323b94374844d017a28cc26288f10b3a1aac2cb87871ebe13b438a83bd0175024603c809106d60d5c01e817f002d024e049832d033905fe28988d10d7a0af4014804300c206a40bf872115421ba42268a3514663dc49bb86ab098621cc843881519f505fe00c88d10d7a00a416c809705c23e244ad8899109e21cc19687c50b5a208c8ee87f4829f01e4048836b11a20af4014803d002e05fc0928671034a01840d48b3d05b23ccc04b82e104ce2cac4ad8b61077e21cc0a78b44835319142aa88fa834b00a40bf867100f20494048836b11a23b9437482bd0052146c05e8b33098a487416c417f81220d5c46882bd007a005c23781e702fd01e6048835711a20af401e801700f211bc0f3810102ff11044e989ab20c5025e17282d88123234401e8017028e024404b817f0352097c13181a5025a01e20d2c147002e00f44688091012e05fc0d4826104be01e424681a480c3146c03041a9837a00a416c8f3322f6099c13782e105ca06940d48bab16162f4c14a83bf02063b544068355177506a60d486690c5a3e220d4c1e125760eb453241a5837a11bc08081d915f105fe00b803d012e06f40488147009e23ec2fd86090c9218f4322864303c2060c02682d922f6146c1708aff0202090204bc091028e013c01e8017012e23ec2fd86090c92190c0c1804d1e6645ec28d901703ba01840c84097807a005c0bf832d012e3bd40cec7c50d7a00a401986ad0b5a010c28d80991d9200642638ee90a064b0447488991d4e3f343fc4097802e00f419688d10d7a1ba435485ad15de025a0bfc091028e1ee4191838f04fa0a1405d809282cf06442d481568177234435e82bd007a005c021851b089a28f44ea86ab26763ab40c8409380521acc456880d0a320edc7f28a348123234415e803d002e051c048809303ee016c67485a90321025e3e288a10b5a1a3c108405ba132016a049c8d1057a06e404986090c26069447d8bae812706e40ed85fb0c9207745d7409191a21af415e8029007a005c0a38079037211bc0f38c0518322e6c5458c0912720764499893d182a1c8460b8c13102e1ba445087070d1e1ee44e8908e80f3146c0c8801700c31af402185b10986279c7b889db146a3cdc769405b86461f7447d403da5d6018400b805b00f202444bb803d00e2100402f802f09ea024a048c0790cb600f203cc05b007a01e44ec90250122025c28d844c812f00f402d807913c626040308017080213dc0b3409180f2116c52689d900b6024435487c5002e051c1b38f29012e02ec2d69238812f4adc34f805b0d82051401e804306ce3c0c4c190250dd2146c7e08e8908f6119481588c921dd01e604b92b70d3e024402d801700f2051205dc36708f6238c23140978122005c2d6809100b6005c04b80ba82cf06440b1c1011021048e07f80d501a6079c02f8124817701e4200409780b6024435487c50d8200f400b814711a20af4374803300f212bc276851b0eb228d451d90cd1e7a2654843898b064a004c753914f02b50246030814706724a9c014887311621272030cf030d8201840148091002e00f402d8147254a214c2d486a9012e16c405d81231e3600bc02f87c5242a1a7c02181630982130c289877b1d7623247cc8a5b14aa2624506922d1d9e1fdc2438671064a101c0da816682c71f144f38f0f141a296c3fb8827064a484a091c6bd269a0acc52d40bb828e005c2d492a500b61aa42d88fcb08021a7c35e92148123016c03880910801025e34d86bb0b624852048c03d00b6005c01780710dee040c27a805f0b62025c4bd808b01220aec912409780b600f40388f71029901860a392a7002e16ac42987c500b61aa41b38f290fee293422d92b70d3e01e4808405b802e051c02d80bb006616a404b87c30f7216c403083671e52030e2648a1080c302ec34f86950f720aa40148ecd0d5a3a3439c86bd269a13b4030409780b6005c2d480330176051c95b80291daa030c2768123012e1e6c1548e8d0fc21a9c3e284af08b629343fb832514d9052650084a8824716c402d40c380b6005c2d48147018616c404b40c3a56e00a4766879b05b9025e35e8bec80b7005c0a3805b0d8200f4541804301863b340a48ee9017e048c34886950d5e1ad495b809702c6144c75d816fa45a06420b3c513098a12c42ca8783104213b407f8edd14b5058e01e8a830d82010c0618ecd002e051c02d81491dd202fc09186950d5e1ad404b92b70f8a006452c848712b22574464884f1c16490a04bc14700b61ab400b85ad006600644c38985140225e425784ed0e6e23a414982af012e03fc0438813036e04a20a4c0430066131c28b81d082472f6c061c14700b61ab400b85ad00661f1401e802910a20d9c1c98f29256e3c5c6a187f70d3e1a545238a4d204a116c25784ed25be0ff439a87870f3a146c46592510ea9016e45c92a70d6600a402d40778ca6041428b81b702662df4581823d081a01da049d0370321016e3dc833910e6202201fcecd0f36254a01ed167007a01c4983403d802e051c01e85130136131401f80c306ce0e4c9538f291c5a0804049831b0b56016c2d7832f1ef6068446488cb090e))))) (q (q (q (ReplayFast.packedGroup 6 0xa435f8013007a005c0a38325065a45dc0ea87b910e60c7c1ab814f032205340bf849d0b5e1ba408888d1071e00a4439801911320524237809b098a00cc35589e1095a019423589d909c642820bfc4c30de213020a7c6b31fbd053601e846f002e06e4000800b064a051c19687b9063e0754468802910e600640098f2502f605cc0aa8991139641b475982bb01fa052606385f48257191484c404f8fc6004e0278013266504a635f8c7a823b13b404784c9029225ea089c1e503ea041406841098d9207a205bd31b0079024615d828a8027013c00987c32189004e0278091016e004c1d1831a816f024435680170b5a00cc02185170d822eca048c04f1ede4312009c09100be005c2d68033007a0cb40098147009e0e9c02180b70a3607448628ed5098a1a54003873d070a0d5415281131dd215c44608738816f005c2d68033007a0cb4009804f0dd61e740898355016e0a4c08486952189044e35a824702131ccc39a889909da476a05bc017007a02440de8033065a04246389335033e214c50840918026013c5204061898a13241094013809e00f400b814700c21ba404883a3218a02dc8bb87c30f721af445086a9006616b451f87f900261682048c03d002e291c04887b91ede028635481128123013c8624061809e00f400b83a31e8a1bdc16790c506360a2c3dc8247057209bc1aa404f802e00f4050832d009e06f401786ad0b5a042403084ed095e058c4f1897302cd018600b803d009e06f405085ad065a4c4c0148061002e013c017803d037a028419685ad0cb21ab406281090f361bac02f8c75098a010c9108019230e167c28980ff12c6021c34a86af0d6a480414986c10f8a1cdc44c8091032a261c1aa8a59265204ac09488128213005c2d6803d065a4a8c4bd40c580be040c27983cd01110286027805f002e00bc01e81bd014213cc081808912ee3e0c3dc8061005203140a681c481431ee400b803d009e06f4017805f00c200a478d80a10dd622b4359825d101a1c8c2768293011e25ec50084a9099221cc6f240a180be0a5427b8ef9011e448c4d484c9032211bc0f38101042d01e62cf80c70b35013e0308029002e01e402780a10f72031601984c724e2279c4ed92b10dd61e6c45686b307860972050c079002e013c93880ef13cd024600c8f711496130c99087f2809f01e401e80170122013c26286ab0142044c7e18c74814300f4084804f0216006403080291e3602842cd8125024e133c26885870f7208b4439884d091a25744ad88a3115e238430a8147075a0c8c8bc82a3102502860488109009e1aac00b8033098a018402180790d8200640148f1b007a051c27684ab13b2278c22d8f83139626b452684bf02260f1c3dc822d10e606440dc846f03ce12344ad821711920314847404f812201e401e8017009e0cb43e285ad11420284276803323b50286030809100f2013c08486ab002e00f40898a47078e1bdc4c18043003200a478d81950141013e08e80610212010c03c86c1003200a478d8873009e165428991470985013e2808109109a00a443987b900c2161c00c8147009d047608480910d56018402180190b0e00a478d8079007a005c0a389e713de28344c686f7078e044c3dc822d10e621340508501009f17d40bd85bb0646013c88d40a18b2a167c2898125024606e423781e7091a0aec81c820d01422e72089c32d0f8a16b48404109812201e40308029002e1aac36080431da61324089906881871b0402184c081770a8c128409180f20184014803d002e140c2f0832d0f8a0244049c8530185024600b803d00c201e401485030bc20cb42d6809100661ad435786950d4e3c6c0a380190d82010c47481250242049c0dc846f10260c8c18f838f06aa29cc43d838322b9024601485031e36396a03cc061005200f400b8f6f06de06c436388db064a35bc422811d109e21ac29a85c106aa093c12382c50122465c3cd852f00f102462d588a10d520a9c3fd40798dd606ba030c029002e01847b7836f0d7e146c03c809101263b542818ee91dea203472d8691006602642de92768127018428d86bf00860dbc15e80290dd2024c4f38a3309862aa43ac85af11921e8c26485348127024c001800f0dd201841b781b1064a00a400b89db1326042405d815b017a16b4464885f0f4608ec2de4109807a053c00b4093807a005c08489db0126053e0dc823b0321042628d8043057a279c4c28aa901b2079c99a409381261ba4030836f03620c9428d86bf007a3dbc1cc8043057a00a44e080bb155202f44f78f71131a28d406c875308461c2c1ea40bb93260dbc0d88325002e02ec2d681568177131442f84c903d9024e374809100f201841b781b1064a146c35f803d1ede0e6402180170176042426284c30b5e024c4c989c107a211bc0b340938dd2010c15e8029146626143ac87531d4e0364464878703ce1e8c338885f0386167a048c06106de00f47b78399057a005c0de80910125042615e89e713de3dc44e0898d146a042205dc51b057a2aa405e89e713de27044c683d108460362048c29500be024477c4093802e00bc03c80610a361afc01e8f6f07320dbc15e80291daa3ba40488aa91786279c45686b3176a0972048c05f008600a426485bd0a6a06443d1846f03ce04044648bfa80f30af444580711daa018428d80430052) (q (ReplayFast.packedGroup 6 0x1d62052c075021600f402884c9009e11bc049801703420e141c4822d065a340a049c01300a2018c26480170b52051c01a88c680eb004c0288063002e026c1e290ff03e1018e03a87b900c6005c01e81bd00a202ac0098f25028e16a427984cd095227644f189cb1302024c192917703aa0c7c1ab8367014a023c046858f00ba03fc0f980f501e6031c7b6827d11a204ac64940a5852601bc14a83bf1d663b548a4409380a2005c2d48063099a02ac27984a913c625cc05b407580c6005c01e81bd00a20cb42d593131d21018e03a8063001e005c01e81bd00a202ac2d480930f72029407786990d423b5476c818c81df005c01e81bd00ea018c007800900a216a405280130156024c778802901de26447c180f90136131476284a91dd222b4276825c81f3144c29384c91ee903be00b80ab1dc20142052c0ab262a005a049d301126e488203ac017007a06f402880ab00260a4c14a90a51daa00a4406832d0b564c4c9104063809e005c0098051007a06f4031832503aa01d43558ef9081619e203ac063064a005c01e832d0505018e00b8051002601d403185130a4e1afc04984c91785024e01e80751ede005c0de80510126132477c40938052217c74c406380ea00a400b803d037a01440558013013602940318ee90b52047404940a5807a0dbc0d8801700a243fc1aa826b1a61024e014910880eb1b040148017007a06f402880ab002601d429385b111a202947748ed501de11bc0498f71132a1edc0bf4093837a25ec4e1808f07b613b444c825d0f8a024a077cee90026014400b803d037a02ac08d867101d625ec04784ed0c6103ae2d88f710be1029600985130a4e00f4759801700a202ac79286e9014a07cc08d80f305760a043ac40a58dd206f423780eb02fe002c0a98991132e2654812912313860292075c6e913ce3dc44bc89c1146a029604783db0e121d3a03ac017007a06f4009809b098a3be400b803d0026014401485a91dd2026c26281bd015616c408e807512f6269c04380ff1d661d2c271859b08de192c10d40759ee22654260800b02b5018e009809b098a005c01e805b837a3be2028c0ab002600f400b805b00a20cb403a802900c601bc0de80a50a4e02a426285ad0d5a4c8c63a919713c61b044b993010016003c57840a580a2004c01e80ab002e0cb403a805b25f6018c03781bd01d603bc792805d261202947b689dd0dee424a075c017007a018c0de801300b601bc028851301d503be0c8846f020e4732075c6ad026a131c0048ef680c7064400b8051002616b401e805b015601d497d8029065a00640a381b908de29cc44c88a101d6131c0318b210016003c4f181d11392144c17e809b1e4e1a5c357913481d7149c2358ee4815700cc00b4075802644a404d85131c5a16f402d80a90b5e01d44f384c722a901d600b801300b644a405480ef00a34ccc02d81c50d821ee4009803d002e00a497d887300ea3d9c075809b022203e40a6846f0d564ac479a89e300ca27247b680ab00a21ac426b414d80264c2207cc0eb0222004c04d84c5007a016c03a8f67005221cc97d87b90032005c78d80330d563a9425589e313923db407c80ab08de07cc0f54111802600f40be801681f31a44349877e81d700a44398019018e17d401e801700b601d428980130a4e064423781b91ece4bec3dc814702f60c7c19283d1137e3e0c23340758052408a02dc03d002e446400b805b01d6279c2d6803d065a264c0ab405ba66600a443987b901d6279c4e089db00323a6402d85f5098a031c0c886e9007a04440148873109a08b400c80131e4a005c01986ab05da053c256819f02e64ae40d4814880b700f40c8846f002e06e40148873045a1ee400c81470b7a16ec0bd831f0646016c192838f00ea0522075c19101d6005c2d687b9266600a44398e990dd200f4088884d045a00640098193029a17d426280c7099e067c95c849d067a05240d48173223a204c16080f8835300a40098f25028e060c30b820300b505260148148833f00a40098f25007a226445188af13c201940a7820303f6185427d9356829f019423e414d802e03ac2d686bf00664ccc0148873007a11bc0dc822d0f72006400981470b5e16f42dd817b02fe016c18f832300160c941c78153132a270c1ea88990293255c4a982ef091903ae0c88149009e1afc009803d002e06e40a6851301d608b4063803302ae26444cb90251306116c0a7819f034b13b425484af098e1aac281419f805221cc116803d08de0064009819d02221ba423583b300f21d3c42c87b511922344246836f0b7a34e20cec6b3115a3b542bf414f806600a443981b9003207640a78be309e613dc35988ad1daa4b3a0a7c02909da036c25785710d5622b485a814e81d70534027802900263c9401e8017028e06747b7836f036216f429a8be70306065434e80eb06aa0934015419d8d5a005c01e81b90292013c3e2819d109e1fdc527858b02ad067600b803d037200640098157032a1ab4014899712e6116c5288b210ff2226445090b51dd2053e246895c829b00f400b81b90292004c04d84c5029a4c4c63a414d8026026c262803d009e11bc00b81b900523c94116814d113222b445781110dd22784032846b018203dc0ee91bd178d0536027802910e61ee46f284c5007a005c0dc814900661aac98b4149809e) (ReplayFast.packedGroup 6 0xd643e48029064a0d241c8830d13723c3c26485b10976030c7d98513119206047b6878109aa3c6a05bc0b706b21f2426485b1252603344138691250d033602780b706b21f244cc8827109e20ac4648029099203344f384bb0186144c8b540cd8d56276c7a48f4b0dee12ac2788f1b040a1df435b86b10312061c45440b786b21f2402786a30b6203bc05b884f0d82033441340efa60626e4360845b0b62013c9088f0f0d463f8c021821c816f16c41ac87c9001602dc18689b91e1e08d205bc3250d82013c355800b000a16c405b87d10d4604f41ac87c9048600a426484c113ce276c7a792110956407401c84f10e0241840b48f1b206205dc69b40cd94b6116c7879211046e3f8a05bc3590f92090c02786e911a21af4055c82b014b296c04fc6ab0d1d013e01488ad014a26e40778111009e027c3e483590199013e088804f0d6600a41c78391055602dc0558ed517b622d41738a15045e1ebc081802704aa0b643ef826304a623441ac8131169229145a6411181de00a480540ef809e029452d8029109e217c46886bd00261f247f440cd97de0c32055c3910551013e014804f002600a43cd88ad0d663c9c0528a5b13721f243608359015620ac41388c9109e255424e832507e20e4418640ab802616c400c887312ba12741c183f12202062a052c029115a1acc052887321ee00a405288730032033405585e10e9a19ac6488a1911b20bd431786031e4a4bd47428526815700a40528873115a1acc89f80cd216a00a40528873003222b435980ab0a2614547748bdb0e9625742468383093902ae1ac87c9019a3c3c4688eb3142a00a40528873144222b435983b7015612740778325098a0c3457689bb0016162c870818a81df00a44398019115a1acc785849d0bea1f441c281910b7623ec0a440cd814a00a4066887300323c3c021851b15521afc26184c5228d033676a8029014a448c45686b31e4e1e6c1548ef50062078c0c840c183c6061205dc13b05523bd41938bf7037a3ffa05bc029071e0e445ed82a90a320b9a055ced5005222d415487871d6e1d52052cf0f0d660294009809f0b6202ac264915481571afc78780290a3614540bf84b523b22f6a052c0290f361bac264809f00261b042d88f0f0976030c28992fb0335027e014804e81270a6c4cb4075837a045a02dc1b7010d01560e780f2807b1f3c2d7885f014a005c01187cf10be029435f84c9009e01c490889d913c6276c7c18973140e1304553800b001201542d4803c80ab026c2648f25027a061410f899f0d2e1ac430c805509b100f6066829500b5008e35f885f0f9e16bc00980430a36017c261803113ce4afc4ed92311d31005e3e7885f014a005c01e802300e20672011c7cf10be029400b85c100ea008c29b849902f241aa03cc039069602ea03ac4c91552279c4ed823b244d008e26487cf10be02940c0802320d61a743ab8845251623240e3402389921f3c42f80a50046011c26c86d721c6211494586e7119202f201ec4c91552279c4ed851b10be17043e784ed003a00f428186ab0476129c09e81810b0245c457185d315c900f60388e98805b13ec03884fc803b138429b40178992005c3e7885f014a16fc2e085af1e4a00f400e802d027a061494e88452516235c031901d0d2e267c2378a811566031c55b40639e4a144c28a814f09f614040fd8614805b3c9426486bf0b5e00cc2d481a513b23e0c25d85130a2a05d40a7401d89921afc016801d007200d404f85a9034a27647c184bb0a26145404d80c109f6140426c86150df2438a01ecf2509921f3c42f80a50d7e004c01e802d003a00e401a85a900ea018c28985150136053c23584d903f61b8487180790df21bec332861480c716a409d84c900c501d6009813b078a043c28984bb1f1a279c34186ab1e924354992403d80ca13243e7885f014a1afc0098075027600cc2d4803d078a42742898327268a12ec7fe815a80eb3c943e7885f014a04f494e884511ae01d2024c13d00ca11ac87e8499009101d6032819d203a01c424c846b21f900f62648013027600cc2d4803d0136144c031c4bb1f1a279c7c186830d563d2450290d5174602fa01ec5a90066004c09d8065018e1354922846b1d2a02bc14981b502aa265c4ca845b138608ec69e82a8802f1f3c42f80a50d7e17042d780170086146c26189e7007a01464ed909f00a200cc2d4823b034a0672028c039030214c429b812709c201ac14e80b0807b1afc28d85af0086130c4f389db0b82004c02f93530992427c7628181115a1ebc298853709f20a7c39b40178f9e217c052803d002d013e42f87cf1d3100f635f84c9213e026c28984bb13ce276c76290b4802f1f3c42f80a50d7e132484f809b0a2612ec4f389db216a03bc11d86a11fc5004e009806300ea02ac02880170b521324027909f0136144c01e80931ede0dbc137826703620d5405b869901df09cc138826f04be0b0431a40b78052217c05286bf108a185c46485af09763e347b886810d5628d484540a58d8e236c4224093a13e026c28984c90b521b042d88f8d0d5642d203ac01300c602940878f2500ca07cc07982bb00ea042c049851300a213240278029002e16a405581471eda0b2435f80b706de06c40c185af1f1a1aac5e1885f1dfe1ac4362919c816f1afc2d888d122aa3e347b88681146a))) (q (ReplayFast.packedGroup 6 0x53679286bf00260ca41c887c7048604f43568031099248844ec8f8312c2272c7fd830d06220d5c005818524b2130423787490b5e10fc0f281828263236c02188df057a0184941818b130e3dc4098414980c2062c01881350d5a018446d88df1192052412187c7029e053435f84c9244221ac4338935136e276445a8f830d6a2aa485a82ad2479053e2d7813502921f1c12185a700621ab446d86bf099226dc7c68ecd1daa0aa4289851b0a2a3abc4a18ee905ba16fc27f92ee829b1f1c12180310d5a1afc2649221136e276476a82a91f06409475b8aa90e7642d409e82ad116a1a4434a86970d5e2f9c8e88363006e1ad413d414980c2482a09ac04911bd047e72f921080f7154429a822a80c3236c35f88df1192004c12180090f8e018403d86e90d523d3c7fd8557146627644de899b043210943ac84b518e901ee030800111be047c0098009065604ec3e390a9062226ec2c592aa80c3004c46f8009065604ec121811f11b604d434086e91d6604744dc89bb0b16116c01985ad095e113c63a8b2102b613b403d8ee908d6018209ac8df002600243e38243023e236c35f88c9026a1aa47a78ffb0aae279c51989d9137a05fc4cd8219084a1d640a3c4b118e904d600980090d7e1f1c121832b027642a418889b90d5a1a3a093c01300121f1c12186a91ff6276411d411f91b6237c4648043023e004c093813189922aa2093c0090f8e1afc4f38f711e924d5451a82191762045c37391ca823f16f429a88db0a36010c46f82bd0d7e235c4648013023e28844c481170dd2064491680d7062a3bd409180bf0a0640c4059411f802600644dc81d700121f1c5d88219155202f44f386e726aa472a08ec04f0f8e285410c4117857a044628d875881ef006429a8952819f0b5c293846b01ed032e7c080391fe90296195836902b9024e01790f104b50146009805106e613240c885bd034622740c580778d5a0ca43e3813b0b5a00cc0dc87f923464c02028c0130086131426480190b7a01440c585ad263e0cac09d87c704861ab401987f7148e25844af936d00ba0e3c8ef8269062901461b985bd0346010c02f80510316004c3e3824302760cac0178c4f04b101461b985bd0346064400c80130086024c476805103161bac080805f048604ec01781b700ee03243ce897b12c5024e0c8810100be004c12180430a36062c09d802f23f2150a03cc01300c7279c9aa818a80a31a4430d40498026002600481950052029403c8093009e286c03880090326032c00c885f00a222c4031804904f5014601480a510be014403c804f001206440c5813b0f9e0e4419381b908de03bc4c88997132a258422d89c306160f548a588990d22033a077c033174d018e42f87cf1162018a067ca1b00e2217c3e7872310121aac01984af05da13b42358be881971ecc11140938d960dd430b40638d6e0d1c4044049890a1ed44ae4009814a00a442f809320c201e40498051030a11bc1c880ef1e4a1324052802914361afc02786e910be1f3c12186ab00922734031921109ee01fc10f82950376278c50080091302272451484bf011a0f4438a80ff05f61d0402e80ca80c704f4792804f0052286c038803900ca11ac94e86171db6033a024c6ab027a1afc038802913b6484401c8fe3253a126c42188dd11ae012427680631d7a12aa077c079012601440c2813d1e4a013c0528029143601c442f89e713de276c4ea921100720194235929d0c2e3b6c830839108de033e1ab80cb823e10f2049c13b014a013c04980330b523ce4014885f11622fbc0ac40ab93ce276c11d4079814a16f401480a500f10146052802900a216f403cc17b00790146052802914361afc0558f71146a146c02786e9057a1d6446487530f0e27bc4ea89e713b6014411d80ca80a302940148a1b0d7e02ac7b88a350a36013c37482bd0eb23b6c36586c510be232442393690f461d4c3c3807113ce276c0c5921100f2217c0c383630c6a09ec02882e10cba256a055c0a5008600a442f80ab0d7e146c55484c3098a16bc264822a819700a4052885f0f460d5c00c895b12a6064423688b103ce0e4421c40c9805e017c4b340b7898206b426140ab8052029450d85af008616f494085f124fd029605b80a5009e02ac2d8823b099227647c180c281570294019804f0d5602dc02186c1015604ec1218029003221cc064805f09ee4924730801512f63c6c4dd816317ee40ca064c02910e600640528033016e010c055804f02761bdc1ac87c90486469c83289b9137a3d2422d8f0f0ab629744e692b11e3603bc2d780cd098a2bb406580c9019e110a077c0430d820d643e48029098620ac06580c9019f2324796846d12b502de05580a50276013c97d93031372116c95880b6819b006497040b7809e00a478d8527015213143558033095612b475285a9003102ae1ac87c90486013c37488d10d7a02ac468804f0dd200a42d785b1003221cc05b81d7017902de01485b110e600642d785f51e4a16c400c86bd009e01c437480a50f92090c26280c703961aac019806508d63d3c66d80f71466276415d836509561e1c75240a5814a02dc0c540a586b21f24121804f0dd2234435e80a522de20aa05bc6c106b21f2401480cd016e0e3c8d392fb0722017c24b81e7020213242d880c3008627bc787898d14b6033c216882a819b) (q (ReplayFast.packedGroup 6 0x11a40c48d1a804704442648aa913ce276c7a48123026a025442f802303dd048e28d86bf0246026400441cb801208220e3c5a720ed07162d38eea80cf003403341c38d560ed2089c113040107063609242837f1aa48ac41b19cc23cd20d7c043238506b6019930082cf059c0c240c5806203120d4cfc10895069e02f851081470cb405141a582764aba0d1c6bd1a010686038912080d716a4035403d807a16f20afc8b102bd067e38e80088337144c9024195803243720c9c6a922a5050e0a189de81ef003407b412b825600320c6c7e5003105fe375866082fb0034485417b9daa0e720bcced520f505de1c891ca82eb3cfc1cf4173a5ba00620aec29511f1055e3748702827f069c00441399e0e0022098c00d1ed1048e7cf800882130dc408441198a42250a08bc00d0f45044676a800d0d8e065c3ce85130a4e2b7c3be804f057603c44c3911081e3280409a4095830a06ec08084750129029e1b98043001a16f403c87a3155201444314095831613243288aa9044226b44f74061913a0252013c8b909ee1aac93e40218062257a00ec55b2229006e0de8e1b26d9003600680290042007402880210992062c00e85ad001a00a405286ad0042132447686bf0036004c0c887c7036e03c461a89730dce29443cb889d0ff10076006802911da008426280070a26132400d801d0d7e2324013852100c2029c056c3a91471029e35988630032003401488ef226e17d42da913080c300a4374878909ee1aac6468a3311e21c5416684de804f00842648863001a00a447684c5000e144c35f801b1192010c0138c8d146a28047b8927905d9009e01084c9001a00a447684c5000e23bc29b84e70932218c00c86b300c217d2010c01b0062003401488ed0d7e029c0108aa90a3602644f389db2422003401488ed1552279c021801b00be004c95f813d13de263428d8e890d6625e44648ed5015a009c08b845702220a3208bc01b051e044614983c8804f00340148373003e009c0308182815b3b5435988b905520b0c92889748043029c00e801b001a00a41008f25004216bc41f883b059a4984759810b154e03cc4f38af30236276c3288d2724222b4c32b4021801a00a4053801d14d604f42d4802904020b34930802102162bcc0df811a814f003401480190b7a0444056818b02724984053810b252904460068029003623b402180791551029e0528940803b006c006802911de23b400e852d0bfe138404e80a7020e13cc263810b02323762053c00d014e436426380a7003a003401488ed0a6223bc29680710dde14543c686bf003615a44fa89f91f06265425f800b0026062c8708796814f003401488ed0a2a1e3400d864d099615a44fa90251e7620da00ec00d005223b400385150f1a43cc26a80a700324364722401b801a00a4476801b00e202ba00dc01b001a00a4476801d0b0a15cc00340498ae2160c003401d803a003401488ed000e131400d85030f1223bc4649245009225d200ec00d005223b400d85030d561e2437484ed1192144c00e80650d7e323451a8a33132a23c463c8d190e2a226444f82930026080479280f308ae11442028409064a0d240da813b0066054a00ec00d005223b400d88ef0039006e0068029003602ba086c78d0a321d5205ec6bf022102be39084570629018641f883b0d4900b637381448037003401488ed00c21e24464801b12ea132400c84c50a361afc3748751146a3dc402184c30b5e4a54006802911da006c0308789119201444ba401b801a00a447686bf0dd223243c480610ea228cc47886ab00362fcc954401b805a003401488ed0d7e1ba4464878900c21d4451a8a01047601c42358065052602c400d80ad8b7a29aa035c0190b5a4a52030c00d005223b403888c911de0124235806505763c9410080f280930aec35f87890dd200a428d9275191a227c0348a3514663dc44788aa9098a001c29b84e7051a0a4c38b849f0e2500b601c800d005223b40388065220e11ac91d80af08ea3eb45ef400d91be237446b88db00c204c401c8049030201ac032800d005a3a5405781d31dea01c429090fd027e126c8e8402d80ca060423580e701c201c463f8a97055614b426384990c2232c417a8c76801b01ac0308049030204c446d88dd005a0034296846a801b236c098806b00c201240c088d711ba237c464800d057631fc038850100ca3f8c792849b01e607ec543400d80ca00e408680ad052600b427681810a261afc296850315261ba43558759146a28cc5008f7111e21c6405e8001001a069484380130fd20022086c02d2086126c7f140bd830205fc07c85af25b101ae0308049030204c446d88dd11be232400e8181017a043454b80bf00d614ca086c0430302144c01c85311dd2043433881250b3d043615582bd1d5a3bd403489d10162262409140bd8dd2010c35f80bd022e132451a80190a6a3dc48a380b68093237c02484c500c204c446d88df1192055c086814f02b9043601c8f8100ca05cc03891391d9a0adc056810d09ae09b436e932a82e711ac025415d817e1ba405e4157898a04c403088db11be004c0c5815700861afc554851b13ce49647a48f9e82af135408590ff213e07041e2414f80e244cc87982d90e41011601b804482933ba445984ff0e6104d601892208263052409a806111b6237c46481310316) (ReplayFast.packedGroup 6 0xdec3cb9251028a05d4010801280771acc45c87e100921ce2010c13b0062090c35f80430a3603249aa80210a86261c4f3899101fe040406c8aa9098611e40f284c5099216bc705801900d6298c120403580aa004c1218ed5009a04ec0198327006a06f401d879d0186010c02f80c900c200844bd86b31322078c0b3403b806a01340098023007601dc51c838f012a008c51c83ab059a02b408c8eb31daa213493082011e4a14940798f5d216501de0268035002604ec121805f00e7010c049403b809a00d40de8013064e00cc09d80230b52056c4c889971f06258422d8327027613247698aa910d100d602680230a061c8418a8ef500d219bc16382bf075201cc3d58089016602c401a803b04f601dc0ee818e80ef3bd428180230cde01cc04480b3009a015400981cd0a0a227403b40899eba1644003407380460c541d58ef50a06013402a80131daa089439b8233024a226403b88b6809b01540118ed5009a140c18a8ef500d200e41d58ff50162074c06f823280af008c053879d15bd0136018804d00aa227400987c701c9015600980231daa022401880730f2e28e41c78099009a1f1c1948055244227647c189610622498400580f880ab3b54011808900e61e5c04c8ee90032015c02a85d08133008c044807314720e3c76a87971dd2004c19381bd01ee025402a825c812b0c9c2d6801a8113004c2818ef5033a4b0415586ad1132251477485031cb61abc35a8ef5033a02fc00980230e420c5422282bf058e02bc034803901623c64090895b04f621ec2d384c9013101ce009802300e60224192808f06520132047c2a9072a4652044c07300460224154839508f63b34202816508110226039804d011e022400c8f190ce2169c0808b4102ca2c02044cee900e6008c02b85d109da023c02686ad00be00c40c28101011225ec50084ab012a12bc2ea818a812b013402f818b00261f1c01885a7079613b42cf84c50129023e7cd80738026023c19381bd00e5023e774801300463b54154839517b611ec766837b101a1cdc20286b518160d4c1c3895c80e7004c09d805f1dd2090c76a80f7011e01cc12e81ad1322010c01040739dd2004c01184ed00e6257423f816301d703ac4bd408f81ee04ec0188ee9109e0444406825d10e60a4c27685a9011e47cc0ad411182761f1c2d686ad035a25cc52887f681ef04ec44c88ad0f8e16b435681ad23461fe2075c99504b5030e01180c18a4e4982015ced5053e0afc145402380523ba402786ad0182276422d8f8312c2293406184c900261f1c01188b505523b340e286970d6a1abc0758aa91d6642d40bd8f2505920b9c549811d027a00ac01b84d904f60604240812b1f1103ae01480c113b225847c180c30992004c01180bf009e3b5433580430cc63b1c08840c3802603044ec896100523ba40118ecd018603da011c04f0f8e2ec401140c381860aec00c80c113b225840148ee9009e04fc1ac88b5017e3b344cd86b50d5e03ac85a819905924952075c9d91306010c0b740c3818227644b0804f1daa004c117936d03150306014804f018203ac0618ee9017e3b3409a80f681d7030402786ad00523ba476985ad01ee226476680130722345a060c013018200a4774818b01770d6402787c50d5a00cc2d6899b065612bc05d896109da456a061c02300250306360804f0f8a1ab401485a70992214c09a85b105a23bd486392c08047062c014804d0b4e132404c803124d6008a04ccef5245e226496040238722013419487c704861ab40188135004604444ec86bf12c23fec188814d00161d1c92c405780ae226407f804d1daa00c404c8ef102ba28e408d87c706520e3c0dd83d9137e27144b0912325ca0c4204cc03100ae226402680990216004c19487c70182030c52680e188b60c02061c6ad0fe61fe442785a70455030600983290f8e1ab428980c1149a14f43fc40c18b5e010c22d8f0f026a105c26186c100a1026693786bf0a3602640c540579dd2013406081810ae61cdc77a829f01c2015c06140e180ae213c77485730e6e3bd414f8ed50e621abc1258691009a048c0a4887b04f603ac070872504ad05261ad803109920252091c0e701d704b40c240c19dd23b5426280590b0a1cc439b824b0dba3bd414f835b0062030c42780c1012a0b1c64740c392a6257423f8449025a28e2060ced51dd21cdc77a8031053e1cc436e824b0d221314427809510f609ec3929112812b1ab42d381c71f8612b2026ced5009e025477488ad04ba01cc02685730edd01ce605856f059e4602026ced50d66013c0918095101a0a4c77488ad04ba13b40188055029213e4061829f018206140dd810118e225ec5008187031201cc0ef8b051606065457b81a3160e21c442f872504f6013484d874501d62bfa0d1c5d70ba612a20cac8ad009e0b1c13d887121ae11444ae40738312061c09e807303fa0ea459c81b3058e059413d88710939015675982cd04023c9402a40c3915a013c76a8019032a21cc4ae88e51d32114459c901a812b02540c540c1854a0d2c17b4095809e05043598123099202543e485b1039e030c0608f0f03461e720e7c5b124c22a9c2938f0f0347296c0d140c18d66048c04a84c90b623b5406189e712f200c406041238a0600e477a80691cb6037c0584095809e050401190a5059a00341008373030a)))) (q (q (ReplayFast.packedGroup 6 0x1114057800b020a2a5426a88ad10e600644ab400b88ee007a000c01b030a002c000866f19221c8415d8023003e145c85880d68003002c011801f1daa1ab40008519001e00a40d488511482051451a8a4b1e3d000600d818b0046002c88288d10d5a1af43e2801f10a613342d385b10a2a07040008f8c801f006c00f800f0a622efa007c01f0a32002c00d8315071e1c8415d80230f8a010c938853113ce27bc0c08f49131a053c60080d31482013400783108037002c18a838f1dea007c76a801b1482051409d832b26da40bc4dc89bb08b6162c35685ad006631d425781ad1a2e13342a683cf003231b200dc0130052002c39082bb00d2008c76a81a51372116c510801b0f0e1e6c35e88d101da051c3aa401b8046002c76a81a51372116c05d400b8026002c195802f00423acc00f86ad09e616b400d84af1fae0472005c0210026008c3e2801f00160d6401f81390cd623440c586bd10a64834748403f8d5a007c4dc845b23c5002e00580130046007c026818b0d5a1f144298e910b4e3f52010c021003e008c02192710b6201e2015c4f3034d008601186c1003e011c009800b003e008c010803f13ce3d240c5936d071e00aa023c0430a2e130a01fc0190f8a0d6402388271056213c46488d1007e010c09c8517231e26e2023ca551e9205b2010c0130046007c0108359008e3caa010c0230f8a214c02488211192007c08180130086145c01084588093007c023c04914b5002e00f8029001603fc0818025820e3c940fc400b802600a401280410652008c42887c5003e011c51c9261071e144c02a89610622002c7c186c10e5101565238054808f00a40128041113a004c194802310a21f1400f86c10086011c0319270808f31ec4f38a0d0b4e1fd2020ced50552493a012c02310a200a400987c5003e0aec16682cf0a321af4465810d146a28ec50f89951316208c4108f0101aa0d5c2d7804103ca060c012813d04b647c201dc8e30c3900ae01780230f8a007c35685ad09e6031425781b5036e06f422d84790552293420480a31485008609d8243005e017c00a80c90a8626ec4c382bb26da266c068838f0041008e009802b0046007c3e3832b1a8500ae015801f008e015c337803b0315015e02b802b003e040c023804300a2145c02c8adf0f0e1e6403084bd0b5e377c113818a80c33e0c4fa85690c9a062a02cc51702061e3455480a71f0619348764057803e00ac0238057129200ee298803a80af0b3c0bf404d864a0ca404740478052004c015800d003e013439083151dea015c36392a1010208f417a8e8d0d2e1ad4357813d0312407402388a880af0134015801f0a62053c0c0404d8056007c01ac88b00520aec15e817e805700d4026802b065605c2026ceb31daa47c41948ef08057004c014803506523acc0bc82a90056007c0c584d50136039c02b4035806a01340c540558d5a3c7a026c023003e132c7598ed500261f1c35685a70fee291c526896108b604d47d284ad1dea44140bb84ed1e5e02d200dceb323e2006c8824035803e3b540268ef1005200ac0cd8034809b008c00f87c71a85012622d8e90803728e41c7801a806b1afc3f6402b9eda05fa011c02b1d66213c006801f0026008c01a837323e2441405690a5059a4984100811706520a9423485c10b7a14b442b85ff06c211fc0c6834f03be06ec3278bb6806b007c011802b1d6600d402482a900aa026c073804d00af026c02584c701b613cc6458b6300fa041c0e48bd480ab00ac759801f0296013602680128093008c015804900aa042c009801f0d7e3acc02686ad098e061423781b115663f8a02ac02b002642d47598a81009b007c1f5811c8093004c01590a90052007c01185151e4a42d4759884f001a026c02488a500aa013424681f3047203d202ac09b00ae44e402a4057802607cc317846f1ab5015604d801306523c9475980f500b23f7468f8d050846306a024c02b013600a400f884f001a01244ab84d500310126015809b0052007c85a884f001a0124246804d84ea09dc1be84dd0b7a045a024c09b1e4a3acc00f81f301ea045411f89530f52135a01ac029004600ac79280131d66213c006801f1daa05ec14880350092181c300860f111a14b44ab86750af1012617a862f0c12184429680fc806b00ac7598ed5051a0a94009817b06521c840148023055a42d4427800d003e01240268579006a1abc362810b0dc90136083848d04ea0e0c09b8b43165a1d0c5a2404980521ea479180359e4a07cc24486cd01e5008e0158f6d004600a40bf402b909e003400f801300560c5401a86c7004600a43cd92a1010208f420682f5007e3b340c6848712a900d63908013001a00d40148049003216f408b837505b2025c8384049803e14c4034812913ce3d2408e8bbe806b007c2988373000e045c26a85bc8057007c0158531006a0af4053803b89aa001a01ac5170026010c7808987130a3dc49aa8129031500ae00f8023005205fc15d888a8047213c1678ddf02fe215c2de402183ca0d5c1d8401f803e3b54011803505520dec01d814500621e5c02b851b00d9007e011801300aa3b5401a8797028a0e5401582a9051647c400f802506f600ec01086bd11961f1c02480e114b501264288821104616bc1ab818b030a060c43e8101030e117c0968b9680433b5401180350552) (q (ReplayFast.packedGroup 6 0x16c42618add13cd006600a8009000e144c00982430d7e010c00086e9006e1f2401480190d563c342ab90870b1627b44de8a35098600ac0718753017a1e1c40f899b02bd006600480070a261afc00086e9003200de021800906e6008c355933b006b16f443181168057004c07781908033005400080290dd21af400987c90012090c2d48033013e265c00c8325064e11ec79e8395080a0cac45840298d7a002400385131a5a004a00ac015004a062a005c0090015009600084c916ca4842011c0430012004c12180510f8e1aa44b74015805e004c09d8009000e144c12186bf008600549aa8a3b13ce261425f84c31d1216bc01180a70f9200043748fc112da1aa406640238026090c09d802f00be010c2ad89970012096c2e485b1072a05540068373036e4d22010c6a90b5a009200ec02f003300ac00940118d5616a401240098042006400880090e35004600e801900720044034802300123cf47c0804b170e4bb40c24023804200641e38069002200740008039027a06040048f3d0096032c2b984cb081a331c934934a80130004009802100320044004801f8b4e06fc76b8192803300740c28019003e010c00880130012144c52c80f1130d006601080130022007400f80430032008c0cb40198d8216c400c8f11016d008e00f805f00860044009803f0996145c081802906b21b042d88023268e10bc0d74029803e00d401086c7001a004400e801f0206145c265804309ea00a415d86f70efa1e1c2b289f513060542014c011003a007c08185170996010c780898313ea4a6c2b1401f8022004c004801f0652169c32c8000804700fc1ac86c10b624a4c00c401f803a004401085e300264bec004802900021bdc7598f6d14324af41ef801f1e36149c074401f89ee00c426a850b1b0a330c21084191bc207fc006401d8042007c0088013007e002401485ab000200dc00e8eb325f63db450c92bd00464db44d083df07da213c42989b9001a03ec4fd895512ae066c26584f50f0e192c2b0401d805e00242d5832b0276090c021805f003900de0cf89b908b63b4a015c13b02b10086000801100421ba409340218d7e0044009803f0012090c2d384c90002008428d81c280470cac2d5934326d9007e0098023001100660048359241d00460c58013001200ac1ac899b1372116c014803f00320cac4b08a470046090c360868f00222c8400086e90dce008c2d68f1b01421fdc3fc8f3d1f96213c44c87050dfe25741ee8c6e80230004009803f0012008c121818b00560d644cd89b90d821a3c37489bb0276007c01780151eda00442a880a88023004c121813b00120d644cd89bb005e005479289b92246000400881a121f500ae009818b0b7a00aa00ac05f002900ae00480290a6a045c1ab807a804b00c427b896d1d1e12ba010c0090046000401f824304d201c44db8a4708d6064c025401f831601a4759802f00260024195813b007e06440f38101036e054c4c8899312c2269418783110822085a00dc85f002600240f7400f80e20002005c6ab0dd21af4007921b001609e2007c4f700621aac37486bd001e169c25789d919b6004a007c6ab0d7a3d8412187c9099226da005ccdb028100060008049003e002c01090b500361a8c1668eb304023c9409e91d1008a03ca000c00100920084930400180423c9400f80010092002c00d84f3018e003c01280db159200840568ed50f2e42d40c281bb00562f5401b81df0c320584857402b820e04dc5b1400f8092007c005801b001d009600f84c700560094024800b0036008476a8797216a3acc00f84f3027a3afc0208ac923a2011602980dc80833acc75f813d0c5606140dd813714fe0112015c02100990096024802114720eac056801f0002002c00d84f303023a14294852b0bc2185480d809d0286376432685b68043007c00080490016006c2798103004200ac0c084c7081a3a142f08ac9004a4342015c04900420b3c00f800b0206000400d84f31daa131406391811e82009628b804315da3e0c4fa85631f2e1692010c01f0092002c081805f0002006c27980471daa146429880430302131496189e713de3e0c4bc898d13ea03442b1856503ca192c3c3878d115a1ccc149829f011a06d4105847f0fce0902005c00b2209006e000801f00923b5401282cf00362b7c7a087cf0d8e4c2c06382448037012401282cf008206f400f8ed500363acc778815d25f604ec19387c9062226e48918ebf01fe013a00dc049004a0b3c0208ed500560a2c010801b12f500ae0248025059e010400f838f074604ec19387c9062226e4891802a809b0004063804924c1009600f8049009a3b543cb8ef101d6015407f802480ab007c024804d1daa1e5c0de815d009f13cc046404d805e007c0248ed500be040c0218531000e131455489e713de25e495f898d00420e8c048812e80930004027404780021aca01fc7c70011008e35480008043002c017805f003e040c14990948037265412d8012801f13340c5400b803628d4007801f0002013c33785190e420aec35f800b0ea5006e000804f0cde007c7b884c71551002e3458685003e0004027866f0a323b540a28a410086131c00584bf1e0a1ff2007c001009e19bc77a86b3003e3b543c3878d200d002e00f8001009e19bc28c86bf098e010c25f8f8313ea14c400383150e42) (ReplayFast.packedGroup 5 0x642b14017830a001c0048011256a00240088201000e0b5c00b800d06e60ec41c7846908da0004037800f00260c9c0de83d113fa270a00bc0070022002400b92b4803315ac28991fe802f004400385b100261f2409d800f0996002419392fb06223acc4dc8f0f1ec500460078001002e00540084017802e003c081800109ea061426a8133172a06ec0c0863b046205cc57e40118206017c2668010802f00bc007810300be000427a8017002a022c4fe897a802b001c0048014802f004c000800f09ea03ac0d3400f800e002400780c0802300c427b90b91d89003e007818502020044264800700122b7c0cb857b1eba3c6c2bb865116d1004600780010d8216c4021811f016d003e00380090026090c09d802f0032017c00b800d06e6010c064897b001e004400982430032017c09d80728033001c00480c0802f017c00987c9005e04ec003800904861b042d8804326aa03244af829713ce25ec4c884c304b6144c00791c110aa208441388c906ae00460088101036e021c00ac29306f5004600481f508f211a2007c00700120b3a005c5630bba27e2003c0090026090c35f800b00021ba400383730b7a062c4a4811710c617cc35580a50f8e4ce412c40078016062c0008071000e3c940048201001e019400c400f80261f2400086e90d7e090c010802f002604ec3e4800100e21ba400586bf000e090c355807f013e3bf47a784c5132e2894519809b0a263f0403a887304b6054c0138bee80171afc0038f250012004c121800f027a00440058065007206ac94e801500021ba400d8373030a132425d89e71f0628140338651002e1f1c7a8401b801600043748015002613243558f84802b001c00490568023003c09e8007001216bc2d88a6a80170024007813d000e002c53585af000201c42649211002a276404d8f83154d002e000800b001f003c003801100ca3c940048201003311ac74e401780120dcc01b401180220056003800902164982008c0010dd21afc0048013048616a4264801124221f244f1837312e6007419382ff05f60e546994007801e005c0c58017000e1314004801300021ba435f80430a362aa44f38f7111e228d4012802906e6008c06386ab002a00e437487890ea6038c55581251e3202243288e44802f001c26280090026005c55489e713da276c0008c750dd21aac78683730069005e00384c5000202ac5544015802e006a003c00f000e00640c5400780021ba402186bf002a00640c380390012001c289801300520dcc01184c90d562aa44f38f7111e228d40158037807a006a015c6e90a261e243a980e3155604942be8e930ca2380a014c2430f92))) (q (q (ReplayFast.packedGroup 4 0x4c00180070d8e00241b9800f000216a435580330992007c11d87cf13b204c47c185af24f64a0410340038022062c0018005801e001c004904e8007001c009800f1886004401c813d0f92000400486ab002a13c426680430a2e49c44f389ef1f06276c7a4898d135a27d416784ab1f2200140018f4b11c60c440898357064a11a40b5816908da193c08281b504410056003800f0022002408480430d8216c426480b71f06281416786f7030a3e9c78d803b0d86061c92f4011800e010c009813b001e000400482430d5600446018c47005a3c32008c03300021aac00380110d82010c009813b0f92003c0048243064e310c42e89b91376258422d844f0d1e162c4df8a472562017437380a103960a4c0c881b902b60f441ec847511323c6c95c803a8023004c09d800f000e00241218033002227644b088411806010c4af401184760002007c00f031600240078001000e004c00886c70b7a2524041817c8023005c0088107000e004c3e4801500124ad4009813b002a005c0008007064e06f497d80b9224a0c4200bc0070012030400ac00f0316003c02180150026090c09d80c912f60644017805f0202016a00ac001052a0052008c191001f001c0088009256a001c007801109960004037800905ae13d400b864f020e06ec046898113fe) (ReplayFast.packedGroup 3 0x1940678ebf021e193c26587d30a2603fc00080111f0627d400b4005801e001c00480031e4a01940678ebf021e193c26587d30a2603fc16b82010002004c0028011001a0dcc36383b1071e005400bc4f10ac500564fa89f912c228249b687cf00cd00460018007001e00247928065019e132c2d88f62800b003c0018009000e019479280cf0002279c4ed82b08007001400380030d8e00241b9800f0002004c6218011032216f44a48475022e05f4098889f109e1f1c35483290d3e1fcc52889c907a60b3c0348e9e8023004400380030012003c0008013003e1f3c8a2886110ca003c00480070212061c167905a8023)) (q (ReplayFast.packedGroup 2 0x1b1c2de8949031602140be400b800a062c0018f25001e001c0048065019e000427886ab00261f243e9851304864ac426389d92452258442e8156800b000c0038009001e01943e985131d7e043c07f8f25019e0004265864f000a04f401c81ab001a29ac8a285af109e13c4005400d801e001c00480031e4a) (ReplayFast.packedGroup 0 0x9000e000400780031e4a019406780050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok486340 : (runProg 6 (evenMask 217) (s486340,get4 s486340 0) p486340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u85 := (R Z5878 u21 21)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s486340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u75 Z767 75),Z3716,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1546,Z5197,Z1546,Z1546⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z263,Z3101,Z263,Z263⟩,⟨(R u85 Z1058 85),Z4156,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1645,Z5368,Z1645,Z1645⟩,⟨(R u49 Z2491 49),Z5871,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z355,Z3266,Z355,Z355⟩,⟨Z1245,(R Z4761 u106 106),Z1245,Z1245⟩,⟨Z1965,Z5522,Z1965,Z1965⟩,Z2737⟩,⟨⟨(R u75 Z558 75),Z3380,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u84 Z1429 84),Z4880,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2067,Z5704,Z2067,Z2067⟩,Z2837⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3020,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z803 u12 12),Z3773,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1562,Z5256,Z1562,Z1562⟩,⟨(R u45 Z2339 45),Z5803,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z287,Z3176,Z287,Z287⟩,⟨(R u85 Z1107 85),Z4365,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u34 Z1726 34),Z5409,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u113 Z2516 113)⟩,⟨⟨Z392,Z3282,Z392,Z392⟩,⟨(R Z1286 u81 81),Z4787,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2007,(R Z5567 u106 106),Z2007,Z2007⟩,Z2768⟩,⟨⟨(R u76 Z617 76),Z3460,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u85 Z1482 85),Z5071,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u45 Z2084 45),Z5727,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2872⟩⟩,⟨⟨⟨Z88,Z3044,Z88,Z88⟩,⟨Z827,Z3829,Z827,Z827⟩,⟨Z1578,Z5281,Z1578,Z1578⟩,⟨(R u109 Z2419 109),Z5825,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z308,Z3207,Z308,Z308⟩,⟨(R u85 Z1158 85),Z4544,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5463,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨(R u65 Z440 65),Z3301,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z4819 u106 106),Z1327,Z1327⟩,⟨Z2034,Z5607,Z2034,Z2034⟩,Z2795⟩,⟨⟨Z699,Z3599,Z699,Z699⟩,⟨Z1512,Z5138,Z1512,Z1512⟩,⟨(R u75 Z2234 75),Z5744,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z2892⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3080,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1009 84),Z3860,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1600,Z5318,Z1600,Z1600⟩,⟨Z2472,(R Z5847 u106 106),Z2472,Z2472⟩⟩,⟨⟨Z333,Z3245,Z333,Z333⟩,⟨(R u84 Z1213 84),Z4616,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1899 109),Z5485,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u84 Z2673 84)⟩,⟨⟨Z491,Z3318,Z491,Z491⟩,⟨(R u75 Z1373 75),Z4858,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2051,Z5659,Z2051,Z2051⟩,Z2818⟩,⟨⟨Z722,Z3639,Z722,Z722⟩,⟨Z1529,Z5156,Z1529,Z1529⟩,⟨Z2273,Z5760,Z2273,Z2273⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2994,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z780,Z3727,Z780,Z780⟩,⟨Z1550,Z5211,Z1550,Z1550⟩,⟨(R u109 Z2321 109),Z5782,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z269,(R u109 Z3137 109),Z269,Z269⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4176,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1651,Z5372,Z1651,Z1651⟩,⟨(R u49 Z2498 49),Z5875,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z377,Z3270,Z377,Z377⟩,⟨Z1254,Z4766,Z1254,Z1254⟩,⟨(R Z1972 u98 98),Z5540,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2748⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3386,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4894,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2071,(R Z5710 u106 106),Z2071,Z2071⟩,Z2842⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3024,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z808 76),Z3813,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1566,Z5263,Z1566,Z1566⟩,⟨(R u109 Z2363 109),Z5808,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z292,Z3191,Z292,Z292⟩,⟨(R u85 Z1111 85),(R Z4396 u106 106),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5416,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u49 Z2527 49)⟩,⟨⟨Z397,Z3287,Z397,Z397⟩,⟨Z1295,Z4797,Z1295,Z1295⟩,⟨Z2019,Z5577,Z2019,Z2019⟩,Z2776⟩,⟨⟨(R u109 Z653 109),Z3472,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u85 Z1487 85),Z5086,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u34 Z2151 34),Z5731,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2877⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3049,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u84 Z921 84),Z3843,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1583,Z5287,Z1583,Z1583⟩,⟨(R u109 Z2424 109),Z5830,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z315,Z3211,Z315,Z315⟩,⟨(R u85 Z1167 85),Z4556,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u35 (R u34 Z1820 34) 35),Z5468,(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3306,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1333,Z4830,Z1333,Z1333⟩,⟨Z2039,Z5627,Z2039,Z2039⟩,Z2803⟩,⟨⟨Z709,Z3604,Z709,Z709⟩,⟨Z1516,Z5142,Z1516,Z1516⟩,⟨Z2244,Z5748,Z2244,Z2244⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3084,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1013 84),Z3875,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1604,Z5329,Z1604,Z1604⟩,⟨Z2477,(R Z5851 u106 106),Z2477,Z2477⟩⟩,⟨⟨Z340,Z3250,Z340,Z340⟩,⟨(R u84 Z1220 84),(R Z4656 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u109 Z1912 109),(R Z5493 u106 106),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z510 u106 106),Z3323,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,Z4863,Z1380,Z1380⟩,⟨Z2055,Z5667,Z2055,Z2055⟩,Z2822⟩,⟨⟨Z738,Z3645,Z738,Z738⟩,⟨Z1533,Z5163,Z1533,Z1533⟩,⟨(R u76 Z2277 76),Z5764,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z2952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z2998 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,Z3758,Z791,Z791⟩,⟨Z1554,Z5217,Z1554,Z1554⟩,⟨(R u109 Z2326 109),Z5790,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z273,(R u109 Z3145 109),Z273,Z273⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4220,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1655,Z5380,Z1655,Z1655⟩,⟨(R u113 Z2506 113),Z5881,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z382,Z3274,Z382,Z382⟩,⟨Z1260,Z4773,Z1260,Z1260⟩,⟨(R Z1976 u98 98),(R Z5544 u106 106),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2755⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3412,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,⟨Z1448,Z4899,Z1448,Z1448⟩,⟨Z2075,Z5716,Z2075,Z2075⟩,Z2861⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3030,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u76 Z814 76),Z3818,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1570,Z5268,Z1570,Z1570⟩,⟨(R u45 Z2384 45),Z5813,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z296,Z3197,Z296,Z296⟩,⟨Z1118,Z4509,Z1118,Z1118⟩,⟨(R u35 Z1770 35),Z5444,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u113 Z2550 113)⟩,⟨⟨Z402,Z3293,Z402,Z402⟩,⟨Z1317,Z4804,Z1317,Z1317⟩,⟨(R Z2026 u99 99),Z5585,(R Z2026 u99 99),(R Z2026 u99 99)⟩,Z2781⟩,⟨⟨(R u109 Z663 109),Z3533,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1496,Z5102,Z1496,Z1496⟩,⟨(R u35 Z2197 35),(R Z5735 u106 106),(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2882⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3053,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z934 u81 81),Z3849,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1588,Z5303,Z1588,Z1588⟩,⟨Z2454,Z5834,Z2454,Z2454⟩⟩,⟨⟨Z322,Z3229,Z322,Z322⟩,⟨(R u85 Z1171 85),Z4568,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1862,Z5473,Z1862,Z1862⟩,(R u20 Z2648 20)⟩,⟨⟨Z478,Z3310,Z478,Z478⟩,⟨Z1337,Z4841,Z1337,Z1337⟩,⟨Z2043,Z5646,Z2043,Z2043⟩,Z2809⟩,⟨⟨Z714,Z3610,Z714,Z714⟩,⟨Z1521,Z5146,Z1521,Z1521⟩,⟨Z2253,Z5752,Z2253,Z2253⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3089,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1017 84),Z3888,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1610,Z5341,Z1610,Z1610⟩,⟨Z2481,Z5863,Z2481,Z2481⟩⟩,⟨⟨Z346,Z3258,Z346,Z346⟩,⟨(R u84 Z1227 84),Z4717,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u34 Z1936 34),Z5501,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z3327,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,⟨(R u75 Z1384 75),Z4868,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2059,Z5679,Z2059,Z2059⟩,Z2829⟩,⟨⟨Z753,Z3680,Z753,Z753⟩,⟨Z1537,Z5170,Z1537,Z1537⟩,⟨(R u76 Z2287 76),(R Z5769 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z2967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3005,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z799 u12 12),Z3765,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1558,Z5221,Z1558,Z1558⟩,⟨(R u45 Z2331 45),(R Z5798 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z283,Z3158,Z283,Z283⟩,⟨(R Z1101 u21 21),Z4328,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5386,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z5887,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z387,Z3278,Z387,Z387⟩,⟨Z1274,Z4779,Z1274,Z1274⟩,⟨Z1987,Z5555,Z1987,Z1987⟩,Z2759⟩,⟨⟨(R u76 Z606 76),Z3418,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u85 Z1478 85),Z4903,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2079,Z5722,Z2079,Z2079⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z820 76),Z3823,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1574,Z5272,Z1574,Z1574⟩,⟨(R u109 Z2409 109),(R Z5819 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z300,Z3202,Z300,Z300⟩,⟨Z1128,(R Z4528 u106 106),Z1128,Z1128⟩,⟨(R u35 Z1782 35),Z5459,(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R Z2574 u98 98)⟩,⟨⟨Z406,Z3297,Z406,Z406⟩,⟨Z1321,Z4810,Z1321,Z1321⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,Z2785⟩,⟨⟨Z683,Z3559,Z683,Z683⟩,⟨Z1506,Z5113,Z1506,Z1506⟩,⟨Z2221,Z5739,Z2221,Z2221⟩,Z2888⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3073,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u20 Z1000 20),Z3854,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1596,Z5308,Z1596,Z1596⟩,⟨Z2466,(R Z5840 u106 106),Z2466,Z2466⟩⟩,⟨⟨Z326,Z3239,Z326,Z326⟩,⟨Z1180,Z4588,Z1180,Z1180⟩,⟨(R (R Z1868 u98 98) u99 99),Z5480,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z483 u12 12),Z3314,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1354,(R Z4852 u106 106),Z1354,Z1354⟩,⟨Z2047,Z5653,Z2047,Z2047⟩,Z2813⟩,⟨⟨Z718,Z3632,Z718,Z718⟩,⟨Z1525,(R Z5150 u106 106),Z1525,Z1525⟩,⟨(R Z2264 u12 12),Z5756,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨Z255,Z3095,Z255,Z255⟩,⟨(R u84 Z1021 84),Z4016,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1635,Z5364,Z1635,Z1635⟩,⟨Z2485,Z5867,Z2485,Z2485⟩⟩,⟨⟨Z350,Z3262,Z350,Z350⟩,⟨Z1238,Z4757,Z1238,Z1238⟩,⟨Z1953,Z5506,Z1953,Z1953⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z3373,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,⟨(R u20 Z1403 20),Z4874,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2063,(R Z5690 u106 106),Z2063,Z2063⟩,Z2833⟩,⟨⟨Z758,Z3691,Z758,Z758⟩,⟨Z1542,(R Z5177 u106 106),Z1542,Z1542⟩,⟨(R u45 Z2312 45),(R Z5773 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2985,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u75 Z768 75),Z3718,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1547,Z5206,Z1547,Z1547⟩,⟨(R u109 Z2317 109),Z5779,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z264,Z3103,Z264,Z264⟩,⟨(R u85 Z1063 85),Z4157,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1646,Z5369,Z1646,Z1646⟩,⟨(R u49 Z2492 49),Z5872,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z357,Z3267,Z357,Z357⟩,⟨Z1247,Z4763,Z1247,Z1247⟩,⟨Z1966,Z5532,Z1966,Z1966⟩,Z2742⟩,⟨⟨(R u75 Z564 75),Z3382,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u84 Z1431 84),Z4881,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2068,Z5706,Z2068,Z2068⟩,Z2838⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3021,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z804 76),Z3774,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1563,Z5258,Z1563,Z1563⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z288,Z3185,Z288,Z288⟩,⟨(R u85 Z1108 85),Z4380,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u34 Z1729 34),Z5411,(R u34 Z1729 34),(R u34 Z1729 34)⟩,(R u113 Z2518 113)⟩,⟨⟨Z393,Z3283,Z393,Z393⟩,⟨(R Z1287 u81 81),Z4788,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2011,(R Z5568 u106 106),Z2011,Z2011⟩,Z2769⟩,⟨⟨(R u45 Z634 45),Z3469,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u85 Z1484 85),Z5072,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u109 Z2121 109),Z5728,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2874⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3046,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3830,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,Z5282,Z1579,Z1579⟩,⟨(R u109 Z2420 109),Z5827,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z309,Z3208,Z309,Z309⟩,⟨(R u85 Z1159 85),Z4548,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5464,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z441 65),Z3302,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z4822,Z1330,Z1330⟩,⟨Z2035,Z5609,Z2035,Z2035⟩,Z2796⟩,⟨⟨Z702,Z3601,Z702,Z702⟩,⟨Z1513,Z5139,Z1513,Z1513⟩,⟨(R Z2236 u99 99),Z5745,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3081,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1010 84),Z3861,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1601,Z5319,Z1601,Z1601⟩,⟨Z2473,(R Z5848 u106 106),Z2473,Z2473⟩⟩,⟨⟨Z334,Z3246,Z334,Z334⟩,⟨(R u84 Z1214 84),Z4632,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u109 Z1905 109),Z5487,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 Z496 76),Z3319,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u75 Z1377 75),Z4859,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2052,Z5661,Z2052,Z2052⟩,Z2819⟩,⟨⟨Z723,Z3641,Z723,Z723⟩,⟨Z1530,(R Z5158 u106 106),Z1530,Z1530⟩,⟨Z2274,(R Z5761 u106 106),Z2274,Z2274⟩,Z2947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2995 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,Z3729,Z781,Z781⟩,⟨Z1551,Z5214,Z1551,Z1551⟩,⟨(R u109 Z2323 109),Z5784,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,(R u109 Z3139 109),Z270,Z270⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4193,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1652,Z5373,Z1652,Z1652⟩,⟨(R u49 Z2499 49),Z5877,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z378,Z3271,Z378,Z378⟩,⟨Z1256,Z4767,Z1256,Z1256⟩,⟨(R Z1973 u98 98),Z5541,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2749⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3388,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨(R u84 Z1438 84),Z4896,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2072,Z5712,Z2072,Z2072⟩,Z2843⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3025,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u76 Z809 76),Z3814,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1567,Z5264,Z1567,Z1567⟩,⟨(R u109 Z2364 109),Z5810,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z293,Z3193,Z293,Z293⟩,⟨(R u85 Z1112 85),Z4432,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5417,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z399,Z3288,Z399,Z399⟩,⟨Z1298,Z4798,Z1298,Z1298⟩,⟨Z2023,Z5578,Z2023,Z2023⟩,Z2777⟩,⟨⟨(R u109 Z654 109),Z3473,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u85 Z1488 85),Z5087,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2152,(R Z5732 u106 106),Z2152,Z2152⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3050,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z922 84),Z3845,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1584,Z5288,Z1584,Z1584⟩,⟨Z2435,Z5831,Z2435,Z2435⟩⟩,⟨⟨Z316,Z3216,Z316,Z316⟩,⟨(R u85 Z1168 85),Z4557,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u35 Z1823 35),Z5469,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z449 65),Z3307,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1334,Z4834,Z1334,Z1334⟩,⟨Z2040,Z5631,Z2040,Z2040⟩,Z2804⟩,⟨⟨Z711,Z3606,Z711,Z711⟩,⟨Z1518,Z5143,Z1518,Z1518⟩,⟨Z2245,Z5749,Z2245,Z2245⟩,(R u49 Z2911 49)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3085,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1014 84),Z3880,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1605,Z5330,Z1605,Z1605⟩,⟨Z2478,(R Z5852 u106 106),Z2478,Z2478⟩⟩,⟨⟨Z341,Z3254,Z341,Z341⟩,⟨(R u84 Z1221 84),(R Z4660 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1920,Z5498,Z1920,Z1920⟩,(R u113 Z2708 113)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3324,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨(R u75 Z1381 75),Z4864,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2056,Z5674,Z2056,Z2056⟩,Z2823⟩,⟨⟨Z748,Z3647,Z748,Z748⟩,⟨Z1534,Z5164,Z1534,Z1534⟩,⟨(R u76 Z2278 76),Z5765,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z2958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2999,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3760,Z792,Z792⟩,⟨Z1555,Z5218,Z1555,Z1555⟩,⟨(R u109 Z2327 109),Z5791,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z276,(R u109 Z3147 109),Z276,Z276⟩,⟨Z1076,(R Z4228 u106 106),Z1076,Z1076⟩,⟨Z1656,Z5381,Z1656,Z1656⟩,⟨(R u113 Z2507 113),Z5884,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3275,Z383,Z383⟩,⟨Z1261,Z4774,Z1261,Z1261⟩,⟨Z1977,Z5549,Z1977,Z1977⟩,Z2756⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3413,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1474,Z4900,Z1474,Z1474⟩,⟨Z2076,Z5717,Z2076,Z2076⟩,Z2864⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3031,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u76 Z816 76),Z3820,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1571,Z5269,Z1571,Z1571⟩,⟨(R u45 Z2393 45),Z5815,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z297,Z3198,Z297,Z297⟩,⟨Z1119,Z4516,Z1119,Z1119⟩,⟨(R u35 Z1771 35),Z5454,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u113 Z2553 113)⟩,⟨⟨Z403,Z3294,Z403,Z403⟩,⟨Z1318,Z4805,Z1318,Z1318⟩,⟨Z2027,Z5588,Z2027,Z2027⟩,Z2782⟩,⟨⟨Z665,Z3553,Z665,Z665⟩,⟨Z1500,Z5104,Z1500,Z1500⟩,⟨(R Z2212 u11 11),(R Z5736 u106 106),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z2883⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3055,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z967 84),Z3850,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1589,Z5304,Z1589,Z1589⟩,⟨Z2455,Z5835,Z2455,Z2455⟩⟩,⟨⟨Z323,Z3234,Z323,Z323⟩,⟨Z1173,Z4572,Z1173,Z1173⟩,⟨(R (R Z1865 u98 98) u99 99),Z5475,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z480 u12 12),Z3311,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1338,Z4849,Z1338,Z1338⟩,⟨Z2044,Z5648,Z2044,Z2044⟩,Z2810⟩,⟨⟨Z715,Z3611,Z715,Z715⟩,⟨Z1522,Z5147,Z1522,Z1522⟩,⟨Z2254,Z5753,Z2254,Z2254⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3090,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z1018 84),Z3889,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1616,Z5350,Z1616,Z1616⟩,⟨Z2482,Z5864,Z2482,Z2482⟩⟩,⟨⟨Z347,Z3259,Z347,Z347⟩,⟨Z1232,Z4751,Z1232,Z1232⟩,⟨(R u34 Z1937 34),Z5502,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3328,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R u75 Z1386 75),(R Z4869 u106 106),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2060,Z5682,Z2060,Z2060⟩,Z2830⟩,⟨⟨(R u75 Z755 75),Z3686,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1538,(R Z5173 u106 106),Z1538,Z1538⟩,⟨(R u76 Z2288 76),(R Z5770 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z2968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z800 u12 12),Z3767,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1559,Z5227,Z1559,Z1559⟩,⟨(R u45 Z2332 45),(R Z5799 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z284,Z3169,Z284,Z284⟩,⟨(R u85 Z1104 85),Z4332,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5389,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z5888,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z388,Z3279,Z388,Z388⟩,⟨(R Z1282 u81 81),Z4780,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u35 Z1996 35),Z5558,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2760⟩,⟨⟨(R u76 Z607 76),Z3420,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1479,Z5058,Z1479,Z1479⟩,⟨Z2080,Z5723,Z2080,Z2080⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3037,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z821 76),Z3824,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1575,Z5273,Z1575,Z1575⟩,⟨(R u109 Z2410 109),(R Z5820 u106 106),(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z303,Z3203,Z303,Z303⟩,⟨Z1129,Z4532,Z1129,Z1129⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5460,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,Z2575⟩,⟨⟨(R u1 Z414 1),Z3298,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z4811,Z1322,Z1322⟩,⟨Z2031,Z5603,Z2031,Z2031⟩,Z2786⟩,⟨⟨Z685,Z3560,Z685,Z685⟩,⟨Z1508,Z5114,Z1508,Z1508⟩,⟨(R u75 Z2222 75),Z5741,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z2889⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3077,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u20 Z1002 20),Z3855,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1597,Z5309,Z1597,Z1597⟩,⟨Z2467,(R Z5843 u106 106),Z2467,Z2467⟩⟩,⟨⟨Z329,Z3242,Z329,Z329⟩,⟨(R u20 Z1193 20),Z4604,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z1869 u99 99),(R Z5481 u106 106),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u84 Z2669 84)⟩,⟨⟨Z484,Z3315,Z484,Z484⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨Z2048,Z5655,Z2048,Z2048⟩,Z2815⟩,⟨⟨Z719,Z3633,Z719,Z719⟩,⟨Z1526,Z5151,Z1526,Z1526⟩,⟨(R Z2266 u12 12),Z5757,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z256,Z3097,Z256,Z256⟩,⟨(R u84 Z1022 84),Z4020,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1636,Z5365,Z1636,Z1636⟩,⟨Z2486,Z5868,Z2486,Z2486⟩⟩,⟨⟨Z351,Z3263,Z351,Z351⟩,⟨Z1239,Z4758,Z1239,Z1239⟩,⟨Z1954,Z5507,Z1954,Z1954⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3375,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u84 Z1422 84),Z4875,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2064,Z5699,Z2064,Z2064⟩,Z2834⟩,⟨⟨(R u75 Z761 75),Z3692,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1543,Z5181,Z1543,Z1543⟩,⟨(R u109 Z2313 109),Z5774,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z3725,Z774,Z774⟩,⟨Z1548,Z5209,Z1548,Z1548⟩,⟨(R u109 Z2319 109),Z5780,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z267,Z3104,Z267,Z267⟩,⟨(R u85 Z1064 85),Z4160,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1647,Z5370,Z1647,Z1647⟩,⟨(R u49 Z2495 49),Z5873,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z362,Z3268,Z362,Z362⟩,⟨Z1248,Z4764,Z1248,Z1248⟩,⟨Z1970,Z5534,Z1970,Z1970⟩,Z2743⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3384,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4882,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2069,Z5708,Z2069,Z2069⟩,Z2839⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,Z3810,Z806,Z806⟩,⟨Z1564,Z5259,Z1564,Z1564⟩,⟨(R u109 Z2358 109),Z5806,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z289,Z3186,Z289,Z289⟩,⟨(R u85 Z1109 85),Z4384,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u34 Z1730 34),Z5413,(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z394,Z3284,Z394,Z394⟩,⟨Z1288,Z4790,Z1288,Z1288⟩,⟨Z2012,(R Z5569 u106 106),Z2012,Z2012⟩,Z2772⟩,⟨⟨(R u109 Z648 109),Z3470,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1485,Z5077,Z1485,Z1485⟩,⟨(R Z2133 u106 106),Z5729,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3047,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z894 20),Z3831,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1581,Z5284,Z1581,Z1581⟩,⟨(R u109 Z2422 109),Z5828,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z310,Z3209,Z310,Z310⟩,⟨Z1165,Z4552,Z1165,Z1165⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,(R u113 Z2603 113)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3304,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1331,Z4825,Z1331,Z1331⟩,⟨Z2037,Z5612,Z2037,Z2037⟩,Z2797⟩,⟨⟨Z705,Z3602,Z705,Z705⟩,⟨Z1514,Z5140,Z1514,Z1514⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1011 84),Z3866,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1602,Z5325,Z1602,Z1602⟩,⟨Z2475,(R Z5849 u106 106),Z2475,Z2475⟩⟩,⟨⟨Z335,Z3247,Z335,Z335⟩,⟨(R u84 Z1215 84),Z4640,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u109 Z1906 109),(R Z5490 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2675⟩,⟨⟨(R u76 Z497 76),Z3320,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1378,Z4860,Z1378,Z1378⟩,⟨Z2053,Z5662,Z2053,Z2053⟩,Z2820⟩,⟨⟨Z724,Z3642,Z724,Z724⟩,⟨Z1531,Z5161,Z1531,Z1531⟩,⟨(R u76 Z2275 76),Z5762,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z2949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2996 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z785,Z3735,Z785,Z785⟩,⟨Z1552,(R Z5215 u106 106),Z1552,Z1552⟩,⟨(R u109 Z2324 109),Z5785,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z271,(R u109 Z3141 109),Z271,Z271⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4212,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1653,Z5374,Z1653,Z1653⟩,⟨(R u49 Z2503 49),Z5879,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z380,Z3272,Z380,Z380⟩,⟨Z1257,Z4768,Z1257,Z1257⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,Z2750⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z3390,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4897,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2073,Z5713,Z2073,Z2073⟩,Z2848⟩⟩,⟨⟨⟨Z35,Z3026,Z35,Z35⟩,⟨(R u76 Z810 76),Z3816,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨(R u109 Z2365 109),Z5811,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z294,Z3195,Z294,Z294⟩,⟨Z1116,Z4472,Z1116,Z1116⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5435,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z400,Z3291,Z400,Z400⟩,⟨Z1307,Z4799,Z1307,Z1307⟩,⟨(R Z2024 u99 99),Z5580,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2779⟩,⟨⟨(R u109 Z659 109),Z3475,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1490 85),Z5091,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u34 Z2156 34),(R Z5733 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2880⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3051,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u84 Z923 84),Z3847,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1585,(R Z5294 u106 106),Z1585,Z1585⟩,⟨Z2452,Z5832,Z2452,Z2452⟩⟩,⟨⟨Z320,Z3218,Z320,Z320⟩,⟨(R u85 Z1169 85),Z4560,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u34 Z1829 34),Z5470,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R Z2626 u99 99)⟩,⟨⟨(R u65 Z452 65),Z3308,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z4837,Z1335,Z1335⟩,⟨Z2041,Z5643,Z2041,Z2041⟩,Z2807⟩,⟨⟨Z712,Z3608,Z712,Z712⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨Z2247,Z5750,Z2247,Z2247⟩,(R u49 Z2913 49)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3086,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1015 84),Z3881,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨Z2479,Z5856,Z2479,Z2479⟩⟩,⟨⟨Z343,Z3255,Z343,Z343⟩,⟨(R u84 Z1225 84),(R Z4664 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,(R u113 Z2712 113)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3325,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨Z1382,Z4865,Z1382,Z1382⟩,⟨Z2057,Z5676,Z2057,Z2057⟩,Z2827⟩,⟨⟨(R Z750 u11 11),Z3649,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1535,(R Z5165 u106 106),Z1535,Z1535⟩,⟨Z2285,Z5766,Z2285,Z2285⟩,Z2959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3002,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z793,Z3761,Z793,Z793⟩,⟨Z1556,Z5219,Z1556,Z1556⟩,⟨(R u109 Z2328 109),Z5792,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z281,(R u109 Z3150 109),Z281,Z281⟩,⟨Z1096,Z4269,Z1096,Z1096⟩,⟨Z1657,Z5382,Z1657,Z1657⟩,⟨(R u113 Z2508 113),Z5885,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z384,Z3276,Z384,Z384⟩,⟨Z1262,Z4775,Z1262,Z1262⟩,⟨(R u35 Z1983 35),Z5550,(R u35 Z1983 35),(R u35 Z1983 35)⟩,Z2757⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z3415,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨(R u85 Z1475 85),Z4901,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2077,Z5720,Z2077,Z2077⟩,Z2865⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z817,Z3821,Z817,Z817⟩,⟨Z1572,(R Z5270 u106 106),Z1572,Z1572⟩,⟨(R u45 Z2395 45),Z5816,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z298,Z3199,Z298,Z298⟩,⟨Z1121,Z4520,Z1121,Z1121⟩,⟨(R u35 Z1772 35),Z5456,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u113 Z2555 113)⟩,⟨⟨Z404,Z3295,Z404,Z404⟩,⟨Z1319,Z4808,Z1319,Z1319⟩,⟨(R Z2028 u99 99),Z5593,(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2783⟩,⟨⟨Z671,Z3555,Z671,Z671⟩,⟨Z1503,Z5107,Z1503,Z1503⟩,⟨Z2218,(R Z5737 u106 106),Z2218,Z2218⟩,Z2886⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3058,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z969 84),Z3852,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1592,Z5305,Z1592,Z1592⟩,⟨Z2456,Z5836,Z2456,Z2456⟩⟩,⟨⟨Z324,Z3236,Z324,Z324⟩,⟨Z1174,Z4580,Z1174,Z1174⟩,⟨(R (R Z1866 u98 98) u99 99),Z5477,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z481 u12 12),Z3312,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1340,Z4850,Z1340,Z1340⟩,⟨Z2045,Z5649,Z2045,Z2045⟩,Z2811⟩,⟨⟨Z716,Z3612,Z716,Z716⟩,⟨Z1523,Z5148,Z1523,Z1523⟩,⟨Z2256,(R Z5754 u106 106),Z2256,Z2256⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3092,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u84 Z1019 84),Z3890,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1622,Z5352,Z1622,Z1622⟩,⟨Z2483,Z5865,Z2483,Z2483⟩⟩,⟨⟨Z348,Z3260,Z348,Z348⟩,⟨Z1235,Z4752,Z1235,Z1235⟩,⟨Z1940,Z5504,Z1940,Z1940⟩,(R u113 Z2719 113)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3337,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R u75 Z1387 75),Z4871,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2061,Z5683,Z2061,Z2061⟩,Z2831⟩,⟨⟨(R u75 Z756 75),Z3689,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1539,(R Z5174 u106 106),Z1539,Z1539⟩,⟨(R Z2289 u106 106),(R Z5771 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z2969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3009,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,Z3769,Z801,Z801⟩,⟨Z1560,Z5242,Z1560,Z1560⟩,⟨(R u45 Z2333 45),(R Z5800 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z285,Z3171,Z285,Z285⟩,⟨(R u85 Z1105 85),Z4340,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u34 Z1723 34),Z5395,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2513 113),Z5889,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z389,Z3280,Z389,Z389⟩,⟨(R Z1283 u81 81),Z4782,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2001,Z5561,Z2001,Z2001⟩,Z2762⟩,⟨⟨(R u76 Z609 76),Z3455,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1480,Z5062,Z1480,Z1480⟩,⟨Z2081,Z5724,Z2081,Z2081⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3038,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z822 76),Z3825,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1576,Z5274,Z1576,Z1576⟩,⟨(R u109 Z2411 109),Z5823,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z304,Z3205,Z304,Z304⟩,⟨Z1149,Z4536,Z1149,Z1149⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5461,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3299,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1323,Z4812,Z1323,Z1323⟩,⟨Z2032,Z5605,Z2032,Z2032⟩,Z2787⟩,⟨⟨Z688,Z3561,Z688,Z688⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨(R u75 Z2225 75),Z5742,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z2890⟩⟩,⟨⟨⟨Z194,Z3078,Z194,Z194⟩,⟨(R u20 Z1004 20),Z3857,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1598,Z5311,Z1598,Z1598⟩,⟨Z2469,(R Z5844 u106 106),Z2469,Z2469⟩⟩,⟨⟨Z330,Z3243,Z330,Z330⟩,⟨(R u20 Z1201 20),Z4605,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1870 u98 98),Z5483,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z485 u12 12),Z3316,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u75 Z1370 75),Z4855,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2049,(R Z5656 u106 106),Z2049,Z2049⟩,Z2816⟩,⟨⟨Z720,Z3635,Z720,Z720⟩,⟨Z1527,Z5154,Z1527,Z1527⟩,⟨(R Z2267 u12 12),Z5758,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨Z261,Z3099,Z261,Z261⟩,⟨(R u85 Z1051 85),Z4148,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1639,(R Z5366 u106 106),Z1639,Z1639⟩,⟨Z2487,Z5869,Z2487,Z2487⟩⟩,⟨⟨Z352,Z3264,Z352,Z352⟩,⟨Z1241,Z4759,Z1241,Z1241⟩,⟨Z1960,Z5508,Z1960,Z1960⟩,Z2734⟩,⟨⟨(R u75 Z550 75),Z3376,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u84 Z1425 84),Z4878,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2065,Z5701,Z2065,Z2065⟩,Z2835⟩,⟨⟨(R u75 Z762 75),Z3694,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1544,Z5183,Z1544,Z1544⟩,⟨(R u109 Z2314 109),Z5775,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2993 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z3726,Z777,Z777⟩,⟨Z1549,Z5210,Z1549,Z1549⟩,⟨(R u109 Z2320 109),Z5781,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z268,(R u109 Z3134 109),Z268,Z268⟩,⟨(R u85 Z1069 85),(R Z4164 u106 106),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1648,Z5371,Z1648,Z1648⟩,⟨(R u49 Z2496 49),Z5874,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z368,Z3269,Z368,Z368⟩,⟨Z1251,Z4765,Z1251,Z1251⟩,⟨(R Z1971 u98 98),Z5537,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2745⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3385,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨(R u84 Z1435 84),(R Z4885 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2070,Z5709,Z2070,Z2070⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3023,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z807,Z3811,Z807,Z807⟩,⟨Z1565,Z5260,Z1565,Z1565⟩,⟨(R u109 Z2359 109),Z5807,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3189,Z290,Z290⟩,⟨(R u85 Z1110 85),Z4388,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5414,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2522⟩,⟨⟨Z395,Z3286,Z395,Z395⟩,⟨Z1294,Z4795,Z1294,Z1294⟩,⟨Z2013,(R Z5571 u106 106),Z2013,Z2013⟩,Z2775⟩,⟨⟨(R u109 Z651 109),Z3471,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1486,Z5079,Z1486,Z1486⟩,⟨(R u34 Z2150 34),Z5730,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2876⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3048,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u84 Z920 84),Z3842,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1582,(R Z5285 u106 106),Z1582,Z1582⟩,⟨(R u109 Z2423 109),Z5829,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z314,Z3210,Z314,Z314⟩,⟨(R u85 Z1166 85),Z4553,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u35 (R u34 Z1819 34) 35),(R Z5466 u106 106),(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3305,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1332,Z4829,Z1332,Z1332⟩,⟨Z2038,Z5616,Z2038,Z2038⟩,Z2801⟩,⟨⟨Z708,Z3603,Z708,Z708⟩,⟨Z1515,(R Z5141 u106 106),Z1515,Z1515⟩,⟨Z2243,Z5747,Z2243,Z2243⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3083,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1012 84),Z3868,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1603,Z5326,Z1603,Z1603⟩,⟨Z2476,(R Z5850 u106 106),Z2476,Z2476⟩⟩,⟨⟨Z336,Z3248,Z336,Z336⟩,⟨(R u84 Z1219 84),Z4648,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1911 109),(R Z5492 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2681⟩,⟨⟨(R u76 Z499 76),Z3321,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u75 Z1379 75),(R Z4861 u106 106),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2054,Z5664,Z2054,Z2054⟩,Z2821⟩,⟨⟨Z732,Z3644,Z732,Z732⟩,⟨Z1532,Z5162,Z1532,Z1532⟩,⟨Z2276,Z5763,Z2276,Z2276⟩,Z2950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2997 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z786,Z3756,Z786,Z786⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z5787,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z272,(R u109 Z3143 109),Z272,Z272⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4216,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1654,Z5378,Z1654,Z1654⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5880,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z381,Z3273,Z381,Z381⟩,⟨Z1259,Z4769,Z1259,Z1259⟩,⟨(R Z1975 u98 98),Z5543,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2754⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z3395,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨Z2074,Z5715,Z2074,Z2074⟩,Z2854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3029,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z3817,Z811,Z811⟩,⟨Z1569,Z5267,Z1569,Z1569⟩,⟨(R u45 Z2383 45),Z5812,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z295,Z3196,Z295,Z295⟩,⟨Z1117,Z4476,Z1117,Z1117⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5442,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2549 113)⟩,⟨⟨Z401,Z3292,Z401,Z401⟩,⟨Z1315,Z4802,Z1315,Z1315⟩,⟨(R Z2025 u99 99),Z5584,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2780⟩,⟨⟨(R u109 Z660 109),Z3531,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1491 85),Z5101,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2189,(R Z5734 u106 106),Z2189,Z2189⟩,Z2881⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3052,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z924 84),Z3848,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1587,(R Z5295 u106 106),Z1587,Z1587⟩,⟨Z2453,Z5833,Z2453,Z2453⟩⟩,⟨⟨Z321,Z3220,Z321,Z321⟩,⟨(R u85 Z1170 85),(R Z4564 u106 106),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1861,Z5472,Z1861,Z1861⟩,(R u20 Z2646 20)⟩,⟨⟨Z459,Z3309,Z459,Z459⟩,⟨Z1336,Z4840,Z1336,Z1336⟩,⟨Z2042,Z5645,Z2042,Z2042⟩,Z2808⟩,⟨⟨Z713,Z3609,Z713,Z713⟩,⟨Z1520,Z5145,Z1520,Z1520⟩,⟨Z2248,Z5751,Z2248,Z2248⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3088,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z1016 84),Z3887,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1609,Z5336,Z1609,Z1609⟩,⟨Z2480,Z5859,Z2480,Z2480⟩⟩,⟨⟨Z345,Z3256,Z345,Z345⟩,⟨(R u84 Z1226 84),(R Z4669 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u34 Z1931 34),Z5500,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3326,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R u75 Z1383 75),Z4867,(R u75 Z1383 75),(R u75 Z1383 75)⟩,⟨Z2058,Z5677,Z2058,Z2058⟩,Z2828⟩,⟨⟨Z752,Z3651,Z752,Z752⟩,⟨Z1536,Z5168,Z1536,Z1536⟩,⟨(R u76 Z2286 76),Z5767,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z2962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3003,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z798 u12 12),Z3763,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1557,Z5220,Z1557,Z1557⟩,⟨(R u45 Z2330 45),(R Z5797 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z282,Z3153,Z282,Z282⟩,⟨(R Z1100 u21 21),Z4272,(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z1658,Z5385,Z1658,Z1658⟩,⟨(R u113 Z2509 113),Z5886,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3277,Z386,Z386⟩,⟨Z1265,Z4776,Z1265,Z1265⟩,⟨(R u35 Z1984 35),(R Z5552 u106 106),(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z2758⟩,⟨⟨(R u76 Z604 76),Z3417,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1476,Z4902,Z1476,Z1476⟩,⟨Z2078,Z5721,Z2078,Z2078⟩,Z2866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3033,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z819,Z3822,Z819,Z819⟩,⟨Z1573,Z5271,Z1573,Z1573⟩,⟨(R u45 Z2396 45),(R Z5817 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z299,Z3201,Z299,Z299⟩,⟨Z1122,Z4524,Z1122,Z1122⟩,⟨(R u35 Z1773 35),(R Z5457 u106 106),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u113 Z2557 113)⟩,⟨⟨Z405,Z3296,Z405,Z405⟩,⟨Z1320,Z4809,Z1320,Z1320⟩,⟨(R Z2029 u99 99),Z5594,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2784⟩,⟨⟨Z682,Z3557,Z682,Z682⟩,⟨Z1504,Z5110,Z1504,Z1504⟩,⟨(R u75 Z2219 75),Z5738,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z2887⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3064,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z988 u81 81),Z3853,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1594,Z5306,Z1594,Z1594⟩,⟨Z2459,Z5837,Z2459,Z2459⟩⟩,⟨⟨Z325,Z3238,Z325,Z325⟩,⟨Z1175,Z4584,Z1175,Z1175⟩,⟨(R (R Z1867 u98 98) u99 99),Z5479,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z482 u12 12),Z3313,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1341,Z4851,Z1341,Z1341⟩,⟨Z2046,Z5651,Z2046,Z2046⟩,Z2812⟩,⟨⟨Z717,Z3613,Z717,Z717⟩,⟨Z1524,Z5149,Z1524,Z1524⟩,⟨Z2259,Z5755,Z2259,Z2259⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨Z247,Z3094,Z247,Z247⟩,⟨(R u84 Z1020 84),Z3892,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1633,Z5363,Z1633,Z1633⟩,⟨Z2484,Z5866,Z2484,Z2484⟩⟩,⟨⟨Z349,Z3261,Z349,Z349⟩,⟨Z1236,Z4753,Z1236,Z1236⟩,⟨(R u34 Z1943 34),Z5505,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z3372,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,⟨Z1389,Z4872,Z1389,Z1389⟩,⟨Z2062,(R Z5689 u106 106),Z2062,Z2062⟩,Z2832⟩,⟨⟨(R u75 Z757 75),Z3690,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1541,(R Z5175 u106 106),Z1541,Z1541⟩,⟨(R u45 Z2311 45),(R Z5772 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3018,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z802 u12 12),Z3771,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1561,Z5253,Z1561,Z1561⟩,⟨(R u45 Z2334 45),Z5802,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z286,Z3173,Z286,Z286⟩,⟨(R u85 Z1106 85),Z4352,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u34 Z1724 34),Z5408,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u113 Z2515 113),Z5890,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z390,Z3281,Z390,Z390⟩,⟨(R Z1285 u81 81),Z4784,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2006,Z5565,Z2006,Z2006⟩,Z2763⟩,⟨⟨(R u76 Z610 76),Z3456,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u85 Z1481 85),Z5064,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2082,(R Z5725 u106 106),Z2082,Z2082⟩,Z2870⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3042,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z823,Z3826,Z823,Z823⟩,⟨Z1577,Z5276,Z1577,Z1577⟩,⟨(R u109 Z2412 109),Z5824,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z305,Z3206,Z305,Z305⟩,⟨(R u85 Z1157 85),Z4540,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5462,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨(R u65 Z437 65),Z3300,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,Z4817,Z1324,Z1324⟩,⟨Z2033,Z5606,Z2033,Z2033⟩,Z2790⟩,⟨⟨Z695,Z3598,Z695,Z695⟩,⟨Z1511,Z5129,Z1511,Z1511⟩,⟨(R u75 Z2231 75),Z5743,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z2891⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3079,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1008 84),Z3858,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1599,Z5316,Z1599,Z1599⟩,⟨Z2470,(R Z5846 u106 106),Z2470,Z2470⟩⟩,⟨⟨Z332,Z3244,Z332,Z332⟩,⟨(R u84 Z1209 84),Z4608,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u45 Z1873 45),Z5484,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z486 76),Z3317,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1371,Z4857,Z1371,Z1371⟩,⟨Z2050,Z5658,Z2050,Z2050⟩,Z2817⟩,⟨⟨Z721,Z3637,Z721,Z721⟩,⟨Z1528,Z5155,Z1528,Z1528⟩,⟨(R Z2268 u12 12),Z5759,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨Z262,Z3100,Z262,Z262⟩,⟨(R u85 Z1053 85),Z4152,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1642,Z5367,Z1642,Z1642⟩,⟨(R u49 Z2490 49),Z5870,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3265,Z353,Z353⟩,⟨Z1242,Z4760,Z1242,Z1242⟩,⟨Z1964,Z5521,Z1964,Z1964⟩,Z2736⟩,⟨⟨(R u75 Z557 75),Z3378,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4879,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2066,Z5703,Z2066,Z2066⟩,Z2836⟩,⟨⟨Z764,Z3696,Z764,Z764⟩,⟨Z1545,Z5189,Z1545,Z1545⟩,⟨(R u109 Z2315 109),Z5776,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486340 ok486340)
