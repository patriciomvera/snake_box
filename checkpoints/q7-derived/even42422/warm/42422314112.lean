import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s496888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 117653516083224) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96718788228421268288176160) (lf 7896125284738862252062) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980386013) (lf 9372081014206750490710) (lf 16980386013) (lf 16980386013))) (node (node (lf 112709673787531) (lf 70926889590897) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 7379481334988652527632) (lf 15906218149) (lf 15906218149)) (node (lf 15638143177) (lf 7600959373956556062766) (lf 15638143177) (lf 15638143177)) (lf 1990887)) (node (node (lf 114910844559503) (lf 3178773) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 9372062961325334003728) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 9371864823832450269238) (lf 53331750412361) (lf 53331750412361)) (lf 132507057823949)) (node (node (lf 12550660251) (lf 3293529) (lf 12550660251) (lf 12550660251)) (node (lf 103915996946589) (lf 1080987063388209176) (lf 103915996946589) (lf 103915996946589)) (node (lf 14967054551) (lf 918844280784126024) (lf 14967054551) (lf 14967054551)) (lf 9445818464107210014896))) (node (node (node (lf 4630618117) (lf 114852675792889672658419804) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 1080981565829988419) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 9372062969021915398174) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321375) (lf 1704016) (lf 15101321375) (lf 15101321375))) (node (node (lf 17043571204107) (lf 141304359002305) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040468655) (lf 819734302656217104) (lf 16040468655) (lf 16040468655)) (node (lf 51132458639373) (lf 8855446057362144362542) (lf 51132458639373) (lf 51132458639373)) (lf 15369543845)) (node (node (lf 115459056910483) (lf 3277089) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639157) (lf 1008893184392282136) (lf 12416639157) (lf 12416639157)) (node (lf 101553901350691461298487368) (lf 9298167919530025418806) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 62129856700463)) (node (node (lf 990879889489084556) (lf 3195245) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823350956087) (lf 9371729701549977747484) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287332425) (lf 9298239987019668127816) (lf 53332287332425) (lf 53332287332425)) (lf 13724936103172250566708))) (node (node (node (lf 1368199) (lf 9445872513900345000124) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 1134986279256260624) (lf 1450151) (lf 1450151)) (node (lf 125358017413317) (lf 7896026213243641315372) (lf 125358017413317) (lf 125358017413317)) (lf 106390194929471083827036192)) (node (node (lf 87420906365067) (lf 9482770506747171700960) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 7600959357463881646096) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629901) (lf 918833285667848244) (lf 130306960629901) (lf 130306960629901)) (lf 16175145161)) (node (node (lf 47830836387863) (lf 3309885) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 1008906378532012056) (lf 16845889723) (lf 16845889723)) (node (lf 123709085556937) (lf 9150593969139103825978) (lf 123709085556937) (lf 123709085556937)) (lf 140203773485263)) (node (node (lf 105014166282383) (lf 3195253) (lf 105014166282383) (lf 105014166282383)) (node (lf 96114251522628260181950494) (lf 8855401011470265925660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930391) (lf 9150593979034708475980) (lf 136904298930391) (lf 136904298930391)) (lf 1135043461982748852))) (node (node (node (lf 1171595) (lf 1153061709118554334) (lf 1171595) (lf 1171595)) (node (lf 15772115117) (lf 6420178585559972954128) (lf 15772115117) (lf 15772115117)) (node (lf 126457663258758) (lf 8855364991469339918380) (lf 126457663258758) (lf 126457663258758)) (lf 8302034753247350751392)) (node (node (lf 7600842271574581174410) (lf 3326211) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 20535754804) (lf 9371873810140984098832) (lf 20535754804) (lf 20535754804)) (node (lf 16040730831) (lf 8264979114614571089974) (lf 16040730831) (lf 16040730831)) (lf 62129722662989)) (node (node (lf 963870386419851410) (lf 3375433) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95507501207548606221221916) (lf 113255335444504) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 5839167571) (lf 9371873836529263165504) (lf 5839167571) (lf 5839167571)) (lf 111225898279995991999184976)) (node (node (lf 18144022470681) (lf 3187075) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015642808479) (lf 9371729702649489375262) (lf 105015642808479) (lf 105015642808479)) (node (lf 1827027) (lf 9150666037728258162766) (lf 1827027) (lf 1827027)) (lf 70926621122649)))) (node (node (node (node (lf 548871) (lf 16980598971) (lf 548871) (lf 548871)) (node (lf 123705863954589) (lf 783720897659125804) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421857) (lf 8265069173412979130398) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980353181) (lf 9298276029010826690656) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293082253) (lf 70926621089889) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812916909) (lf 8855220860888101011472) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 9371864819434403758126) (lf 5302231115) (lf 5302231115)) (lf 7047258181)) (node (node (lf 114909770817677) (lf 3293461) (lf 114909770817677) (lf 114909770817677)) (node (lf 450583) (lf 810733698323546136) (lf 450583) (lf 450583)) (node (lf 53331750412305) (lf 8855364996966898057270) (lf 53331750412305) (lf 53331750412305)) (lf 139104127590605)) (node (node (lf 2214830093) (lf 3375457) (lf 2214830093) (lf 2214830093)) (node (lf 9298023808194401697964) (lf 1135039055815114776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 999917878962176150) (lf 9150503904843137646664) (lf 999917878962176150) (lf 999917878962176150)) (lf 9445818463007429755056))) (node (node (node (lf 11074117765) (lf 139105067245805) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 1135043453861691459) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 1998964) (lf 17114587343) (lf 17114587343))) (node (node (lf 43431850270727) (lf 141304358904033) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819226791) (lf 7527109330774125920272) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 9372062977818008420398) (lf 130305886871749) (lf 130305886871749)) (lf 1908967)) (node (node (lf 3556974597) (lf 3457321) (lf 3556974597) (lf 3556974597)) (node (lf 16711622837) (lf 963864884028997656) (lf 16711622837) (lf 16711622837)) (node (lf 101553901350691461298454544) (lf 9372026953419035902006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 110621361578709332567834702)) (node (node (lf 990895282853224588) (lf 3342701) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 34638576148527) (lf 8855256896282189807644) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865689) (lf 8855365009061525962828) (lf 66526426865689) (lf 66526426865689)) (lf 112434676557187076642734132))) (node (node (node (lf 9731907719) (lf 2089087) (lf 9731907719) (lf 9731907719)) (node (lf 1450149) (lf 6420169578360718196752) (lf 1450149) (lf 1450149)) (node (lf 125358017388676) (lf 7379562415175108132908) (lf 125358017388676) (lf 125358017388676)) (lf 123710025179297)) (node (node (lf 113809185431687) (lf 9482770504547611443392) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 7600977371862391160848) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 8855364995867386429492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040960235)) (node (node (lf 10256777031044749778950) (lf 3277119) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 68723839311931) (lf 963875879145439256) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709085556881) (lf 8855337980866691924032) (lf 123709085556881) (lf 123709085556881)) (lf 9372026984762366017742)) (node (node (lf 105014032031895) (lf 3342709) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200686117051) (lf 9372026939125384740892) (lf 140200686117051) (lf 140200686117051)) (node (lf 136354476007638) (lf 9372026965513663807564) (lf 136354476007638) (lf 136354476007638)) (lf 8120885303))) (node (node (node (lf 1155085) (lf 1153061708313116862) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 8855148803294062952464) (lf 128655344124076) (lf 128655344124076)) (node (lf 48933703852101) (lf 9372062976718496792620) (lf 48933703852101) (lf 48933703852101)) (lf 9445746396616225063072)) (node (node (lf 18143082831885) (lf 3244301) (lf 18143082831885) (lf 18143082831885)) (node (lf 4094074917) (lf 1143993478645710864) (lf 4094074917) (lf 4094074917)) (node (lf 16040714443) (lf 7896071254737473241142) (lf 16040714443) (lf 16040714443)) (lf 62129722466349)) (node (node (lf 2214797335) (lf 3539279) (lf 2214797335) (lf 2214797335)) (node (lf 95509714816837451367415836) (lf 1144027563506122776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 133055269986450) (lf 8855401031261475225664) (lf 133055269986450) (lf 133055269986450)) (lf 141303419363565)) (node (node (lf 53328528793625) (lf 3441021) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084410014100092207262) (lf 8264961087021922041886) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1728715) (lf 1008923970718318676) (lf 1728715) (lf 1728715)) (lf 141303956283577)))) (node (node (node (node (lf 1138821) (lf 16846315707) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 1080963973643788342) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 8265105202209998159902) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523620447) (lf 9372081032898448162936) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552966797) (lf 116061638510497148659695712) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 7600869285471334072336) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 8855364992568851546158) (lf 15772278987) (lf 15772278987)) (lf 6778560549)) (node (node (lf 6493974569610265067656) (lf 3227927) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 855785096552431766) (lf 1008892084880637976) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 44535388905489) (lf 1080963973643927606) (lf 44535388905489) (lf 44535388905489)) (lf 8855504637150434525356)) (node (node (lf 88521223397517) (lf 3539297) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808193998979228) (lf 9371657643955939688476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66526426882133) (lf 8265069196502723313736) (lf 66526426882133) (lf 66526426882133)) (lf 2007157))) (node (node (node (lf 1105927) (lf 141304224719037) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 819734300642705424) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 9297942734051098345516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 70925010280529)) (node (node (lf 43432789794827) (lf 141304224751841) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583343) (lf 7600923328666862616592) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 819754093865517108) (lf 130306155323589) (lf 130306155323589)) (lf 8121098345)) (node (node (lf 5704687621) (lf 3227955) (lf 5704687621) (lf 5704687621)) (node (lf 4094124059) (lf 1080959575597105176) (lf 4094124059) (lf 4094124059)) (node (lf 132505178595533) (lf 8265006138411358617658) (lf 132505178595533) (lf 132505178595533)) (lf 110621361578709332299202606)) (node (node (lf 34636831121423) (lf 3260783) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638307647519) (lf 9298023790048298139676) (lf 34638307647519) (lf 34638307647519)) (node (lf 66526426767385) (lf 1008918473160163404) (lf 66526426767385) (lf 66526426767385)) (lf 139104933028069))) (node (node (node (lf 13490069641) (lf 8523735103) (lf 13490069641) (lf 13490069641)) (node (lf 1515697) (lf 7600761199080276983824) (lf 1515697) (lf 1515697)) (node (lf 15503909065) (lf 7896071249239915102252) (lf 15503909065) (lf 15503909065)) (lf 123709890961569)) (node (node (lf 96217938911371) (lf 3195139) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 9150503874056812068880) (lf 16174686381) (lf 16174686381)) (node (lf 61029271347279) (lf 1080962874132299828) (lf 61029271347279) (lf 61029271347279)) (lf 16846282987)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738221977645) (lf 918844280247222296) (lf 35738221977645) (lf 35738221977645)) (node (lf 132505178546321) (lf 8855355995265201438784) (lf 132505178546321) (lf 132505178546321)) (lf 9372026984762097385646)) (node (node (lf 122608365592719) (lf 3252619) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200686117039) (lf 7084324430306089467934) (lf 140200686117039) (lf 140200686117039)) (node (lf 778333) (lf 1080977167783460942) (lf 778333) (lf 778333)) (lf 1684415537922883638))) (node (node (node (lf 42334217707533) (lf 70927023841393) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 7084324422609508073488) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 8264979110216524578862) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 876647)) (node (node (lf 82208726765350394861289480) (lf 3162383) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852236853) (lf 9371909838938003128336) (lf 7852236853) (lf 7852236853)) (node (lf 14966972559) (lf 9371810780636921724982) (lf 14966972559) (lf 14966972559)) (lf 110016824881924623630630988)) (node (node (lf 84628054252200188107210760) (lf 3260753) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 136347495596056) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852433477) (lf 9298167925027583557696) (lf 7852433477) (lf 7852433477)) (lf 141303419363537)) (node (node (lf 53328528777233) (lf 3506559) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588483047582) (lf 8265006123018195828766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1663131) (lf 1135039055815114836) (lf 1663131) (lf 1663131)) (lf 141303956054201)))) (node (node (node (node (lf 1204363) (lf 70926889558125) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 1117004865827602499) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 9371954882630858309662) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523603999) (lf 1310752) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980976582794) (lf 116061638510494949099438144) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026184060943) (lf 9297969740255699828752) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 1144009971320127534) (lf 42336231399437) (lf 42336231399437)) (lf 15906676933)) (node (node (lf 7674638256168252850312) (lf 3522841) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104465886920854) (lf 864777994168942616) (lf 104465886920854) (lf 104465886920854)) (node (lf 62128917192777) (lf 9298122883533751631926) (lf 62128917192777) (lf 62128917192777)) (lf 1957999)) (node (node (lf 121506840682637) (lf 3260771) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244511) (lf 7084333436405832597532) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287348761) (lf 8855446071655795523656) (lf 53332287348761) (lf 53332287348761)) (lf 68727329300565))) (node (node (node (lf 1122439) (lf 139104664395965) (lf 1122439) (lf 1122439)) (node (lf 466993) (lf 963849490866044944) (lf 466993) (lf 466993)) (node (lf 97926681115943860034904068) (lf 8264952087519248678956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 106390194929471084095537232)) (node (node (lf 81605370723237347941498886) (lf 141303956250849) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 8855301925681393827856) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 9371765743541136310324) (lf 130306155323533) (lf 130306155323533)) (lf 16175145189)) (node (node (lf 1243039680132481028) (lf 3178813) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 138001528627387) (lf 963869282075574296) (lf 138001528627387) (lf 138001528627387)) (node (lf 114912858284177) (lf 8855355991966666555450) (lf 114912858284177) (lf 114912858284177)) (lf 140203907735783)) (node (node (lf 88521357615247) (lf 3375473) (lf 88521357615247) (lf 88521357615247)) (node (lf 96111964126363120197550110) (lf 9371864809538799108124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 103972048106303450790821912) (lf 1144026463994544204) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 9298276040563618513076))) (node (node (node (lf 10403029131) (lf 141304358887647) (lf 10403029131) (lf 10403029131)) (node (lf 1908921) (lf 8855139796094808195088) (lf 1908921) (lf 1908921)) (node (lf 14430101639) (lf 9298023798844391161900) (lf 14430101639) (lf 14430101639)) (lf 123709622460577)) (node (node (lf 113811198828687) (lf 3260675) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497320592) (lf 8265069165716397735952) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100949364644900102929465358) (lf 8855446060660679245876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1925323)) (node (node (lf 118208171532423) (lf 3227973) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723839311901) (lf 963882476215304216) (lf 68723839311901) (lf 68723839311901)) (node (lf 8855378520966094717072) (lf 8265069192104676802624) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129856946257)) (node (node (lf 8191210140627843104910) (lf 3375481) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866551) (lf 7600842271570151194654) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 9298122896727891165262) (lf 1810643) (lf 1810643)) (lf 2039929))) (node (node (node (lf 81000834017446539126980612) (lf 70927023808577) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 8855211853688846254096) (lf 11879686285) (lf 11879686285)) (node (lf 14564270277) (lf 8265006131814288850990) (lf 14564270277) (lf 14564270277)) (lf 1892581)) (node (node (lf 97316511015053) (lf 3293455) (lf 97316511015053) (lf 97316511015053)) (node (lf 134153036562613) (lf 9150666003643397701648) (lf 134153036562613) (lf 134153036562613)) (node (lf 44535523156041) (lf 7896125297933001785398) (lf 44535523156041) (lf 44535523156041)) (lf 110016824868412175078228012)) (node (node (lf 10537361547) (lf 3178841) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 1080981565829988376) (lf 139100906021021) (lf 139100906021021)) (node (lf 6376071255) (lf 9372026958916594040896) (lf 6376071255) (lf 6376071255)) (lf 141303419347121)) (node (node (lf 53330676293657) (lf 3277185) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862583869) (lf 8265042151815214858270) (lf 70922862583869) (lf 70922862583869)) (node (lf 6510321741) (lf 9371954913417183887446) (lf 6510321741) (lf 6510321741)) (lf 1121530463204868280))))) (node (node (node (node (node (lf 90117) (lf 17114833147) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 131948912074776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96718788228421268019740704) (lf 8265060166213724373022) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101304989) (lf 9150666047623862812768) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093899) (lf 70926889590881) (lf 112710479093899) (lf 112710479093899)) (node (lf 12684992653) (lf 7527055287578597376016) (lf 12684992653) (lf 12684992653)) (node (lf 14564270217) (lf 9371846805035894243374) (lf 14564270217) (lf 14564270217)) (lf 1990891)) (node (node (lf 88520417976457) (lf 3195157) (lf 88520417976457) (lf 88520417976457)) (node (lf 466999) (lf 9372080975723843518480) (lf 466999) (lf 466999)) (node (lf 62127843434569) (lf 927841584434233398) (lf 62127843434569) (lf 62127843434569)) (lf 132507057823917)) (node (node (lf 12550627475) (lf 3342681) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971869) (lf 1117015860944044056) (lf 139100905971869) (lf 139100905971869)) (node (lf 14564384919) (lf 7896125307828606435400) (lf 14564384919) (lf 14564384919)) (lf 8892402629997261095088))) (node (node (node (lf 565253) (lf 114852675792889672658288700) (lf 565253) (lf 565253)) (node (lf 1008911880453062800) (lf 1144037459110920259) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933327044768) (lf 6715398563727063498796) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14967038159) (lf 1769560) (lf 14967038159) (lf 14967038159))) (node (node (lf 43431850270731) (lf 141304358969585) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015240155279) (lf 7896026197850478526480) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 9371954891426951331886) (lf 59928551661581) (lf 59928551661581)) (lf 1892455)) (node (node (lf 1946361861) (lf 3293473) (lf 1946361861) (lf 1946361861)) (node (lf 12953526455) (lf 1080950779503951896) (lf 12953526455) (lf 12953526455)) (node (lf 101553310987325458780586000) (lf 9371954895824997842998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826438324303)) (node (node (lf 990895282853224602) (lf 3244397) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356146207) (lf 7527082315773431414812) (lf 35738356146207) (lf 35738356146207)) (node (lf 66526963769429) (lf 9372026963314640552008) (lf 66526963769429) (lf 66526963769429)) (lf 13724936103172250435636))) (node (node (node (lf 1677860873) (lf 9445872513899808129212) (lf 1677860873) (lf 1677860873)) (node (lf 1515687) (lf 1143993478645219344) (lf 1515687) (lf 1515687)) (node (lf 112163609419908) (lf 8264961094718503436332) (lf 112163609419908) (lf 112163609419908)) (lf 106390194929469984315408416)) (node (node (lf 113809185431691) (lf 9482770506747171700928) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 8265042144118633463824) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 9150503893848021368884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712016073)) (node (node (lf 47832447000599) (lf 3326269) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 1080963973643681816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 132505178579145) (lf 9372026955618059157562) (lf 132505178579145) (lf 132505178579145)) (lf 131407411798191)) (node (node (lf 122606352326799) (lf 3228021) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691405495) (lf 9371909845535072895004) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762043081) (lf 9371954907919625748556) (lf 136903762043081) (lf 136903762043081)) (lf 8523817047))) (node (node (node (lf 13624270987) (lf 1153061709118554302) (lf 13624270987) (lf 13624270987)) (node (lf 12550791307) (lf 6715326490739862650896) (lf 12550791307) (lf 12550791307)) (node (lf 126458200129670) (lf 8855401020266358947884) (lf 126458200129670) (lf 126458200129670)) (lf 9445746397716005191840)) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 20535787572) (lf 963849490866536464) (lf 20535787572) (lf 20535787572)) (node (lf 14027448463) (lf 9150422830154240180278) (lf 14027448463) (lf 14027448463)) (lf 62129722662957)) (node (node (lf 963870385950048390) (lf 3424585) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919687724) (lf 963883575726948376) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16309215443) (lf 1008911876090396736) (lf 16309215443) (lf 16309215443)) (lf 111225898279995991998988336)) (node (node (lf 35736342749213) (lf 3219847) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833775) (lf 7527091324072197799966) (lf 140200551833775) (lf 140200551833775)) (node (lf 1827019) (lf 9298239990318203011150) (lf 1827019) (lf 1827019)) (lf 113643749955257345633878072)))) (node (node (node (node (lf 548875) (lf 17114816755) (lf 548875) (lf 548875)) (node (lf 106113677910161) (lf 864785690951942188) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197744829) (lf 8855364983772758523934) (lf 141300197744829) (lf 141300197744829)) (node (lf 1135030266232406172) (lf 9372063005305799114848) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 112710479126669) (lf 70926621089857) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 9150368766067990708240) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 927837186387722286) (lf 13893214411) (lf 13893214411)) (lf 7852630117)) (node (node (lf 114910844559501) (lf 3326229) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309015) (lf 864776894657298456) (lf 4228309015) (lf 4228309015)) (node (lf 62127843434513) (lf 9371873831031705026614) (lf 62127843434513) (lf 62127843434513)) (lf 130307497500845)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401697948) (lf 1144046255204073496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1777753) (lf 9298077857433082495048) (lf 1777753) (lf 1777753)) (lf 16846332147))) (node (node (node (lf 13221601413) (lf 139105067180221) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 702640708586242064) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 7600842279266732589100) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 2097280) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 141304358904001) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 8264979093723850162192) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 9372080992216517935150) (lf 112713566560397) (lf 112713566560397)) (lf 1958119)) (node (node (lf 5704458245) (lf 3391789) (lf 5704458245) (lf 5704458245)) (node (lf 16711688377) (lf 819750793317302296) (lf 16711688377) (lf 16711688377)) (node (lf 101553901350691461164236816) (lf 9298276005921082507318) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 110621361578709332567834670)) (node (node (lf 1302559) (lf 3162479) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 9371765730346996776988) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526963769417) (lf 9150512914241415659596) (lf 66526963769417) (lf 66526963769417)) (lf 139104933028083))) (node (node (node (lf 13490004103) (lf 8658083951) (lf 13490004103) (lf 13490004103)) (node (lf 1515685) (lf 6862891436130552741904) (lf 1515685) (lf 1515685)) (node (lf 14430101705) (lf 7527136367765052981292) (lf 14430101705) (lf 14430101705)) (lf 141302345490641)) (node (node (lf 96217938927759) (lf 9482761497348356702400) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 918813494458548240) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 9150512901047276126260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846266603)) (node (node (lf 10256777044239291973655) (lf 3326271) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 68723570860085) (lf 1008911876090232856) (lf 68723570860085) (lf 68723570860085)) (node (lf 132505178579089) (lf 9371846814931498893376) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762366017710)) (node (node (lf 105014032031887) (lf 3162487) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 9372062967922403770396) (lf 106115691372719) (lf 106115691372719)) (node (lf 136354006221000) (lf 9372062994310682837068) (lf 136354006221000) (lf 136354006221000)) (lf 8523538487))) (node (node (node (lf 24740152582149) (lf 1148555359906676926) (lf 24740152582149) (lf 24740152582149)) (node (lf 128654538801290) (lf 9150296708473952649232) (lf 128654538801290) (lf 128654538801290)) (node (lf 44535120437257) (lf 9372080991117006307372) (lf 44535120437257) (lf 44535120437257)) (lf 843877)) (node (node (lf 44531361898509) (lf 3260685) (lf 44531361898509) (lf 44531361898509)) (node (lf 499765) (lf 8265105194513416765456) (lf 499765) (lf 499765)) (node (lf 13893197967) (lf 8265006136212335362102) (lf 13893197967) (lf 13893197967)) (lf 68726792429645)) (node (node (lf 5972893719) (lf 3178833) (lf 5972893719) (lf 5972893719)) (node (lf 95509714830349899516968988) (lf 117653516222488) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64327403610181) (lf 9371909865326282195008) (lf 64327403610181) (lf 64327403610181)) (lf 132507192107217)) (node (node (lf 35736342749201) (lf 3539325) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751548590) (lf 8855256897381701435422) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2056403) (lf 1080981565829988436) (lf 2056403) (lf 2056403)) (lf 136905641238745)))) (node (node (node (node (lf 1204357) (lf 16846250171) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 918844280247222339) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171361) (lf 8855401012569777553438) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338079) (lf 1146892) (lf 6510338079) (lf 6510338079))) (node (node (lf 6346382602072256233604) (lf 116061638510497148659695680) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 7896017190651223769104) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 9150512897748741242926) (lf 13893197963) (lf 13893197963)) (lf 15906709733)) (node (node (lf 7674566190327676371080) (lf 3277079) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 104465954168998) (lf 1080949679992307736) (lf 104465954168998) (lf 104465954168998)) (node (lf 62128917192781) (lf 1144014369366638646) (lf 62128917192781) (lf 62128917192781)) (lf 9298240007368015970476)) (node (node (lf 103914654638235) (lf 3162467) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 7084324429206577840156) (lf 1564735) (lf 1564735)) (node (lf 48934106603545) (lf 8855365006862502707272) (lf 48934106603545) (lf 48934106603545)) (lf 68727597867093))) (node (node (node (lf 1006706695) (lf 141304224653501) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 918813493921251344) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 9371729710346070769708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332287299617)) (node (node (lf 43433863667727) (lf 141304224751809) (lf 43433863667727) (lf 43433863667727)) (node (lf 16040452239) (lf 864770298930003984) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 7896026217641687826484) (lf 114912724033677) (lf 114912724033677)) (lf 7584161865)) (node (node (lf 1243022086335823876) (lf 3277107) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 8254890043) (lf 1135002771930857496) (lf 8254890043) (lf 8254890043)) (node (lf 114912858316945) (lf 9298023806540972556346) (lf 114912858316945) (lf 114912858316945)) (lf 110621361574202983892762670)) (node (node (lf 34636696838159) (lf 3285391) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672815) (lf 9371810766343270563868) (lf 69823216672815) (lf 69823216672815)) (node (lf 103972048137830297584173128) (lf 1080976068271833164) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 139104933028021))) (node (node (node (lf 1138699) (lf 115457138711704186097745982) (lf 1138699) (lf 1138699)) (node (lf 1450121) (lf 702640712344371216) (lf 1450121) (lf 1450121)) (node (lf 14430052487) (lf 8265006130714777223212) (lf 14430052487) (lf 14430052487)) (lf 123709890896033)) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 9371864802941729341456) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 1116991671688134708) (lf 61028331806735) (lf 61028331806735)) (lf 16040943819)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723839311925) (lf 1080973869248479256) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506252353681) (lf 9298077853035035983936) (lf 132506252353681) (lf 132506252353681)) (lf 9372022478413690945710)) (node (node (lf 7010483411371519295630) (lf 3277175) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117023) (lf 7527046288075924013086) (lf 140200686117023) (lf 140200686117023)) (node (lf 761931) (lf 1117005965339295822) (lf 761931) (lf 761931)) (lf 1684412238180040758))) (node (node (node (lf 42334217805837) (lf 70927023841377) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723149) (lf 7379472327789397770256) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101532535098593320968) (lf 8855274920576303972398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 843843)) (node (node (lf 82209907429036952849055752) (lf 3211535) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702859493557) (lf 8855446040869469945872) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040714383) (lf 7600959378354602573878) (lf 16040714383) (lf 16040714383)) (lf 110016824881924623630630956)) (node (node (lf 2080612379) (lf 3293521) (lf 2080612379) (lf 2080612379)) (node (lf 103916399665309) (lf 138546787287064) (lf 103916399665309) (lf 103916399665309)) (node (lf 102762974726248130400632900) (lf 9371954901322555981888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363505)) (node (node (lf 53330676293661) (lf 3178881) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 9298023791147809767454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2056347) (lf 1144046255204073556) (lf 2056347) (lf 2056347)) (lf 1153058410180968664)))) (node (node (node (node (lf 80273610948740) (lf 70926889558077) (lf 80273610948740) (lf 80273610948740)) (node (lf 1008894837821505680) (lf 1080977167783411779) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7121298999747529801888) (lf 9150666011339979096094) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321431) (lf 1540156) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 141304359002361) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61027123585039) (lf 9371756716550672252944) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 8265105211006091182126) (lf 59928820162629) (lf 59928820162629)) (lf 15906676901)) (node (node (lf 7674638256168252833928) (lf 3522847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 918821190502694936) (lf 3825655833) (lf 3825655833)) (node (lf 53331750363153) (lf 9371909859828724056118) (lf 53331750363153) (lf 53331750363153)) (lf 62129856929871)) (node (node (lf 121508719763613) (lf 3309923) (lf 121508719763613) (lf 121508719763613)) (node (lf 69823350956091) (lf 7600842270470639566876) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882121) (lf 9150593976835685220424) (lf 66526426882121) (lf 66526426882121)) (lf 68727329300533))) (node (node (node (lf 10134610055) (lf 139104127525053) (lf 10134610055) (lf 10134610055)) (node (lf 860209) (lf 1008885487810838544) (lf 860209) (lf 860209)) (node (lf 125907840344261) (lf 7084369473998944649260) (lf 125907840344261) (lf 125907840344261)) (lf 106389051217826615441096736)) (node (node (lf 81605370723245044590043146) (lf 141303956250817) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 8781505959783715618958) (lf 9298023783451228373008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 837768492375031860) (lf 130306960629957) (lf 130306960629957)) (lf 16712016101)) (node (node (lf 1243039680132513796) (lf 3195197) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 12685107355) (lf 927841584031383576) (lf 12685107355) (lf 12685107355)) (node (lf 132506252353743) (lf 8265069188806141919290) (lf 132506252353743) (lf 132506252353743)) (lf 140203907735759)) (node (node (lf 105014166282395) (lf 3457393) (lf 105014166282395) (lf 105014166282395)) (node (lf 96114251527134608856891438) (lf 927827290783072284) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 103972048137830297584074776) (lf 8265105227498765598796) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1135043461982863540))) (node (node (node (lf 1155211) (lf 141304358887615) (lf 1155211) (lf 1155211)) (node (lf 1908873) (lf 9150287701274697891856) (lf 1908873) (lf 1908873)) (node (lf 15503908999) (lf 9371810775139363586092) (lf 15503908999) (lf 15503908999)) (lf 141302345441441)) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873589) (lf 8855364976076177129488) (lf 3959873589) (lf 3959873589)) (node (lf 12322920488879339945998) (lf 9372026952319524274228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1941613)) (node (node (lf 118209782210711) (lf 3260741) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570810925) (lf 1008918473160097816) (lf 68723570810925) (lf 68723570810925)) (node (lf 8855446076609906966672) (lf 8855365002464456196160) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 70926084202577)) (node (node (lf 8191210140627843072142) (lf 3424633) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911243935) (lf 8264925058224903012382) (lf 105015911243935) (lf 105015911243935)) (node (lf 1810635) (lf 9371909873022863589454) (lf 1810635) (lf 1810635)) (lf 8658034805))) (node (node (node (lf 81000834017453136398098442) (lf 70927023743073) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15906250925) (lf 9371720687753653223440) (lf 15906250925) (lf 15906250925)) (node (lf 15638012101) (lf 9298023799943902789678) (lf 15638012101) (lf 15638012101)) (lf 1925349)) (node (node (lf 114908697059469) (lf 3326223) (lf 114908697059469) (lf 114908697059469)) (node (lf 134152768102564) (lf 9298239956233342550032) (lf 134152768102564) (lf 134152768102564)) (node (lf 53331750412365) (lf 8265060179407863906358) (lf 53331750412365) (lf 53331750412365)) (lf 110016824881924623227781164)) (node (node (lf 12550643867) (lf 3211609) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 1117010363385823256) (lf 106115557073053) (lf 106115557073053)) (node (lf 5973401623) (lf 9298276011418640646208) (lf 5973401623) (lf 5973401623)) (lf 132507057660081)) (node (node (lf 87045020344130017658339344) (lf 3342721) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 70922862583841) (lf 8855337962174994251806) (lf 70922862583841) (lf 70922862583841)) (node (lf 8389402717) (lf 9150666042126304673878) (lf 8389402717) (lf 8389402717)) (lf 1153058409375531192))))) (node (node (node (node (node (lf 548869) (lf 16980599027) (lf 548869) (lf 548869)) (node (lf 87046201075363972785569808) (lf 136347495456792) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96718788228420168508112928) (lf 8855355976573503766558) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16980353229) (lf 9298240000213807661152) (lf 16980353229) (lf 16980353229))) (node (node (lf 86321394720901) (lf 70926889525345) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 7600842263873569800208) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013061) (lf 8855355985369596788782) (lf 119311039013061) (lf 119311039013061)) (lf 133056612319460)) (node (node (lf 114908697043081) (lf 3227925) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309015) (lf 711654505045000216) (lf 4228309015) (lf 4228309015)) (node (lf 44535523123217) (lf 7896134305132256542774) (lf 44535523123217) (lf 44535523123217)) (lf 139104396091597)) (node (node (lf 6862900449933387776138) (lf 3473755) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905906333) (lf 1144037459110920216) (lf 139100905906333) (lf 139100905906333)) (node (lf 14430134423) (lf 8265060189303468556360) (lf 14430134423) (lf 14430134423)) (lf 9445818464107209818288))) (node (node (node (lf 9463472261) (lf 141304224768245) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599370608644) (lf 1135039055815114819) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 9445602263833815416992) (lf 7084333445201925619756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114587351) (lf 1933420) (lf 17114587351) (lf 17114587351))) (node (node (lf 17043571204103) (lf 141304358969569) (lf 17043571204103) (lf 17043571204103)) (node (lf 131404458762415) (lf 8264961079325340647440) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (lf 909415)) (node (node (lf 3557007385) (lf 3326241) (lf 3557007385) (lf 3557007385)) (node (lf 16711622839) (lf 783720896249823256) (lf 16711622839) (lf 16711622839)) (node (lf 101553901283135817486237712) (lf 9150666024534118629430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826438291503)) (node (node (lf 8117414157133615939724) (lf 3260781) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956079) (lf 7600878299267658596380) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287332377) (lf 9372062992111659581512) (lf 53332287332377) (lf 53332287332377)) (lf 13724918087123332661300))) (node (node (node (lf 4899086345) (lf 9335178535360133824700) (lf 4899086345) (lf 4899086345)) (node (lf 1368201) (lf 5829873768000938803216) (lf 1368201) (lf 1368201)) (node (lf 1026932878649892996) (lf 8855256905078282829868) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 123710025179345)) (node (node (lf 87420906365063) (lf 9482770506747171569856) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 8855337954478412857360) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 927840484922605620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1925227)) (node (node (lf 47832447049751) (lf 3211583) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 1144014369366392856) (lf 1548349) (lf 1548349)) (node (lf 114912724066449) (lf 7527172407557188288576) (lf 114912724066449) (lf 114912724066449)) (lf 140203773452495)) (node (node (lf 122608365609119) (lf 3277173) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691405487) (lf 8855446047466539712540) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 9150666036628746534988) (lf 136904298930377) (lf 136904298930377)) (lf 8523817015))) (node (node (node (lf 1269899) (lf 1153061709118423230) (lf 1269899) (lf 1269899)) (node (lf 15772115119) (lf 7526983229984559317008) (lf 15772115119) (lf 15772115119)) (node (lf 126458200178822) (lf 9371954890327439704108) (lf 126458200178822) (lf 126458200178822)) (lf 9445746397716005126304)) (node (node (lf 7600842271574514024582) (lf 3178765) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 20535787574) (lf 1080943082922999824) (lf 20535787574) (lf 20535787574)) (node (lf 122609573945487) (lf 9371783759039157452854) (lf 122609573945487) (lf 122609573945487)) (lf 68727060930637)) (node (node (lf 963870386419851398) (lf 3359055) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95509714830349899919687708) (lf 1008919572671741976) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 14430134419) (lf 1080969471202066496) (lf 14430134419) (lf 14430134419)) (lf 111225898279995991730552880)) (node (node (lf 18144022437905) (lf 3391869) (lf 18144022437905) (lf 18144022437905)) (node (lf 140200551833759) (lf 7600878300367170224158) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 9372026966613175435342) (lf 2056415) (lf 2056415)) (lf 141303956283625)))) (node (node (node (node (lf 1161964988416442372) (lf 17114816747) (lf 1161964988416442372) (lf 1161964988416442372)) (node (lf 123705863954577) (lf 819750794189783086) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744825) (lf 9150512888952648220702) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338135) (lf 9372063014101892137072) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 70926620958785) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 9297942718657935556624) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 7896134300734210031662) (lf 15772262603) (lf 15772262603)) (lf 7315693637)) (node (node (lf 114909770817673) (lf 3162391) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015777091735) (lf 918820090991050776) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395977) (lf 963870381587464246) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368016167116)) (node (node (lf 33537319477261) (lf 3473761) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 6420178592157042720796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332287348821) (lf 9371864833728054919240) (lf 53332287348821) (lf 53332287348821)) (lf 16443662547))) (node (node (node (lf 13221798021) (lf 141304224719085) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049348) (lf 711647907975200784) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55530505183301) (lf 8264925065921484406828) (lf 55530505183301) (lf 55530505183301)) (lf 17114587295)) (node (node (lf 43432789811215) (lf 141304358772929) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040452263) (lf 7379562399781945344016) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 6863008549512073887796) (lf 130305886871693) (lf 130305886871693)) (lf 16040911015)) (node (node (lf 5704687641) (lf 3162419) (lf 5704687641) (lf 5704687641)) (node (lf 1531963) (lf 927837185984806936) (lf 1531963) (lf 1531963)) (node (lf 114912858317001) (lf 9372062982216054931510) (lf 114912858317001) (lf 114912858317001)) (lf 110620845065368920025317422)) (node (node (lf 18144022421519) (lf 3211631) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576082975) (lf 7600923335263932383260) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332287234073) (lf 9298086866831360507980) (lf 53332287234073) (lf 53332287234073)) (lf 136905641320629))) (node (node (node (lf 9731907717) (lf 8658083903) (lf 9731907717) (lf 9731907717)) (node (lf 1351817) (lf 7084252365015470014480) (lf 1351817) (lf 1351817)) (node (lf 15503843529) (lf 7600923344060025405484) (lf 15503843529) (lf 15503843529)) (lf 123709890961617)) (node (node (lf 113810124972175) (lf 3162371) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 8265060158517142978576) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 9298086853637220974644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726091)) (node (node (lf 10256777044238889312262) (lf 3350935) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 68723570860077) (lf 1135012667535654936) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506252353737) (lf 7600977398250670227520) (lf 132506252353737) (lf 132506252353737)) (lf 8855513644349823500462)) (node (node (lf 105014031999119) (lf 3211639) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117047) (lf 6420241643651337650206) (lf 140200686117047) (lf 140200686117047)) (node (lf 1117015867454570696) (lf 9372081008709192351820) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1684415537923014742))) (node (node (node (lf 24740957921293) (lf 2105473) (lf 24740957921293) (lf 24740957921293)) (node (lf 128655344107658) (lf 6420241635954756255760) (lf 128655344107658) (lf 128655344107658)) (node (lf 57730333745221) (lf 9371756733043346669614) (lf 57730333745221) (lf 57730333745221)) (lf 876645)) (node (node (lf 44532435656719) (lf 3293453) (lf 44532435656719) (lf 44532435656719)) (node (lf 7852236853) (lf 8855401004873196158992) (lf 7852236853) (lf 7852236853)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (lf 68726792429613)) (node (node (lf 48930482233367) (lf 3211601) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557187757) (lf 123151745450008) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385285) (lf 8855446067257749012544) (lf 5973385285) (lf 5973385285)) (lf 132507192107185)) (node (node (lf 18143888220177) (lf 3359103) (lf 18143888220177) (lf 18143888220177)) (node (lf 9371810785588751548574) (lf 9371765731446508404766) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728667) (lf 1144031961552699476) (lf 1728667) (lf 1728667)) (lf 136905641107641)))) (node (node (node (node (lf 1138823) (lf 9372081034555501134010) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1080973869248479299) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 9371909846634584522782) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523604047) (lf 1163278) (lf 8523604047) (lf 8523604047))) (node (node (lf 7526974222789667537028) (lf 116061638510497148659564608) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 8855247882485865283600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053955576194228362) (lf 9371873826633658515502) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15638241477)) (node (node (lf 7674638247921714299016) (lf 3293463) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 104465954168982) (lf 783713199668314136) (lf 104465954168982) (lf 104465954168982)) (node (lf 53331750395921) (lf 8265105215404137693238) (lf 53331750395921) (lf 53331750395921)) (lf 9298226494919463764140)) (node (node (lf 103914386186381) (lf 3195235) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 9371720694350722990108) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 1080973869248577608) (lf 53332287348809) (lf 53332287348809)) (lf 68727597867061))) (node (node (node (lf 1543626759) (lf 139104664527069) (lf 1543626759) (lf 1543626759)) (node (lf 15503646887) (lf 927820693310210064) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 70925010280481)) (node (node (lf 81604190059559036492267526) (lf 141304224686305) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7896071233846752313360) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 8264961099116549947444) (lf 130306960662733) (lf 130306960662733)) (lf 8121032777)) (node (node (lf 1243039678521868292) (lf 3309875) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 12819341499) (lf 1144009971319816216) (lf 12819341499) (lf 12819341499)) (node (lf 123709085573321) (lf 8265042167208377647162) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735787)) (node (node (lf 86441664234464075638292494) (lf 3309935) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 69823216672799) (lf 918820091528314908) (lf 69823216672799) (lf 69823216672799)) (node (lf 103971162662587912732344344) (lf 1117004865827668044) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905641205941))) (node (node (node (lf 1006739467) (lf 141304358985967) (lf 1006739467) (lf 1006739467)) (node (lf 1908913) (lf 7895909104260166680592) (lf 1908913) (lf 1908913)) (node (lf 15503794311) (lf 8855301941074556616748) (lf 15503794311) (lf 15503794311)) (lf 141302345474209)) (node (node (lf 96217938911367) (lf 3227907) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817457) (lf 927820693713305616) (lf 16174817457) (lf 16174817457)) (node (lf 61029271330831) (lf 1144013269855010868) (lf 61029271330831) (lf 61029271330831)) (lf 1958123)) (node (node (lf 118209782145171) (lf 3178821) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221912093) (lf 927853678659469336) (lf 35738221912093) (lf 35738221912093)) (node (lf 8855446076609906966728) (lf 9371864829330008408128) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1974385)) (node (node (lf 8191075032088930599054) (lf 3309943) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309487) (lf 6862972508620426952734) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584825608356753915930) (lf 8265105228598277226574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13798732086665336766518))) (node (node (node (lf 80999653353768227677749252) (lf 70927023808625) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 7527046280379342618640) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99135754527527676485861384) (lf 9297996778346138517550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 876611)) (node (node (lf 79724190736521) (lf 3244303) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 9150593946049359642640) (lf 134702859460773) (lf 134702859460773)) (node (lf 8781650092566125297806) (lf 9371846809433940754486) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 110016382146554406048989228)) (node (node (lf 10671595675) (lf 3342673) (lf 10671595675) (lf 10671595675)) (node (lf 139100906021045) (lf 139646433132568) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (lf 132507191877809)) (node (node (lf 35736342700049) (lf 3211649) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 8855446079352376918102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153058410180968632)))) (node (node (node (node (lf 1089541) (lf 70926889492541) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079196) (lf 131948912214083) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 9298239963929923944478) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321423) (lf 1556542) (lf 15101321423) (lf 15101321423))) (node (node (lf 7527046286980976582788) (lf 141304359002353) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819243183) (lf 7527091316375616405520) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 8855401021365870575662) (lf 44535388872717) (lf 44535388872717)) (lf 16443547845)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 927828389891653656) (lf 4362543129) (lf 4362543129)) (node (lf 62127843385361) (lf 8855446061760190873654) (lf 62127843385361) (lf 62127843385361)) (lf 69826572574799)) (node (node (lf 121508719730829) (lf 3342691) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738356211759) (lf 8264925057125391384604) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106505241) (lf 9298167929425630068808) (lf 48934106505241) (lf 48934106505241)) (lf 68727329169461))) (node (node (node (lf 1171591) (lf 9445872513900345131228) (lf 1171591) (lf 1171591)) (node (lf 89464347826477860477239304) (lf 1080943082922508304) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (lf 106390194929471084095537184)) (node (node (lf 81605370723245044590043142) (lf 141303956119745) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4362477613) (lf 9371810759746200797200) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 8264979113515059462196) (lf 121509793800333) (lf 121509793800333)) (lf 15638241481)) (node (node (lf 1237015) (lf 3244349) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 100061195714584) (lf 16845873339) (lf 16845873339)) (node (lf 123709085573265) (lf 8855364999165921312826) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735727)) (node (node (lf 88521357582479) (lf 3482023) (lf 88521357582479) (lf 88521357582479)) (node (lf 96114251527134608856891422) (lf 8855364982673246896156) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 103972048137830297449857048) (lf 8855401037858544992332) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1117027414004498612))) (node (node (node (lf 13624254603) (lf 141304358756543) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009300832780424) (lf 9297861653864642740240) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 126458200178888) (lf 8855355984270085161004) (lf 126458200178888) (lf 126458200178888)) (lf 141302345375905)) (node (node (lf 7600770206283894702214) (lf 3293443) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 168229171806260) (lf 9150512881256066826256) (lf 168229171806260) (lf 168229171806260)) (node (lf 14027448523) (lf 9372062981116543303732) (lf 14027448523) (lf 14027448523)) (lf 68727060930667)) (node (node (lf 819742003734659206) (lf 3293509) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723570810909) (lf 1080976068271767576) (lf 68723570810909) (lf 68723570810909)) (node (lf 8855446076609906933904) (lf 9150512907644345892928) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 70926084202545)) (node (node (lf 8191210140077751713934) (lf 3449251) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866543) (lf 8855220868584682405918) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056413) (lf 8855446074954330406990) (lf 2056413) (lf 2056413)) (lf 8121131097))) (node (node (node (lf 81000834017453136196747268) (lf 70927023743041) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992677) (lf 6862972500923845558288) (lf 12684992677) (lf 12684992677)) (node (lf 13490495625) (lf 9371810776238875213870) (lf 13490495625) (lf 13490495625)) (lf 1990885)) (node (node (lf 97317584773263) (lf 3408145) (lf 97317584773263) (lf 97317584773263)) (node (lf 134153036538020) (lf 9372026932528314974224) (lf 134153036538020) (lf 134153036538020)) (node (lf 62127843434573) (lf 8855355989767643299894) (lf 62127843434573) (lf 62127843434573)) (lf 132507057873101)) (node (node (lf 10671579283) (lf 3227993) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 1135024762163740696) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564384979) (lf 9372062987713613070400) (lf 14564384979) (lf 14564384979)) (lf 141303419117745)) (node (node (lf 87046200935750735069642768) (lf 927820693310562320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 70922862567457) (lf 9298059819944828796958) (lf 70922862567457) (lf 70922862567457)) (node (lf 8389369941) (lf 9298239994716249522262) (lf 8389369941) (lf 8389369941)) (lf 9445854496202495295672))))) (node (node (node (node (node (lf 90119) (lf 16980599019) (lf 90119) (lf 90119)) (node (lf 88521357631633) (lf 819741998096760862) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691421881) (lf 927828390294700062) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832738461) (lf 9372026976508780085344) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787525) (lf 70926889394241) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 8264925050528321617936) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 9298077843139431333934) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1876069)) (node (node (lf 97317584773261) (lf 3277077) (lf 97317584773261) (lf 97317584773261)) (node (lf 516151) (lf 774704900767711256) (lf 516151) (lf 516151)) (node (lf 62128917192783) (lf 8265069186607118663734) (lf 62128917192783) (lf 62128917192783)) (lf 132507057627309)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 1117024657037197336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14967038103) (lf 8855355999663247949896) (lf 14967038103) (lf 14967038103)) (lf 9445818464106941382832))) (node (node (node (lf 13221568645) (lf 141304224768189) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1144046255204073539) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 7379481350381815316524) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1949806) (lf 14967038111) (lf 14967038111))) (node (node (lf 25839664226311) (lf 141304358969537) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403519221903) (lf 9371765723749927010320) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 9372026949020989390894) (lf 130306155323595) (lf 130306155323595)) (lf 16040927463)) (node (node (lf 5704491033) (lf 3309861) (lf 5704491033) (lf 5704491033)) (node (lf 12953526453) (lf 864785690750451736) (lf 12953526453) (lf 12953526453)) (node (lf 101553901350691461298487312) (lf 9298239977124063477814) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 69826438094895)) (node (node (lf 990895282651873420) (lf 3309933) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 69823350956063) (lf 8264961085922410414108) (lf 69823350956063) (lf 69823350956063)) (node (lf 48933972287513) (lf 8265069198701746569292) (lf 48933972287513) (lf 48933972287513)) (lf 13724936101521842143284))) (node (node (node (lf 4899151881) (lf 9445872510601273245884) (lf 4899151881) (lf 4899151881)) (node (lf 1908903) (lf 6346382602065745772560) (lf 1908903) (lf 1908903)) (node (lf 125357748953220) (lf 7084387488397454164012) (lf 125357748953220) (lf 125357748953220)) (lf 141302345490649)) (node (node (lf 96216999387271) (lf 9482770506746634698944) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460911) (lf 9371846788543219826704) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 7896134304032744914996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449976939)) (node (node (lf 10256632915856673923078) (lf 3244351) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738222026797) (lf 1080966172666970136) (lf 35738222026797) (lf 35738222026797)) (node (lf 132506252353741) (lf 8265042170506912530496) (lf 132506252353741) (lf 132506252353741)) (lf 140203773255855)) (node (node (lf 87421577519247) (lf 3309941) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691405471) (lf 9150666010240467468316) (lf 106115691405471) (lf 106115691405471)) (node (lf 123159866687688) (lf 9298239989218691383372) (lf 123159866687688) (lf 123159866687688)) (lf 8121016407))) (node (node (node (lf 1663115) (lf 9445881521099197104318) (lf 1663115) (lf 1663115)) (node (lf 102266259734666) (lf 8264852992934283558928) (lf 102266259734666) (lf 102266259734666)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (lf 9445746397715736690848)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1116971880478834704) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 7600923349557583544374) (lf 131405666967695) (lf 131405666967695)) (lf 68727060930605)) (node (node (lf 7896026205551422750854) (lf 3490127) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919622172) (lf 1080977167783411736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16309182611) (lf 1144019866924777536) (lf 16309182611) (lf 16309182611)) (lf 111225898279994892218925104)) (node (node (lf 35736342749209) (lf 3416479) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551768223) (lf 7896026205547059920926) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826971) (lf 9372062995410194464846) (lf 1826971) (lf 1826971)) (lf 141303956283609)))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 963870381587324982) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 9298086841542593069086) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338127) (lf 9372081028500401651824) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479093893) (lf 70926084087873) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 9371729694952907980816) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8265069182209072152622) (lf 13758980235) (lf 13758980235)) (lf 7852564549)) (node (node (lf 114910844690577) (lf 3211543) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015642742935) (lf 963856087935844376) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 1008906378532257846) (lf 62127843418185) (lf 62127843418185)) (lf 9298240007368016167084)) (node (node (lf 4093878285) (lf 3514795) (lf 4093878285) (lf 4093878285)) (node (lf 9298010295745849426076) (lf 7084261378811794538524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 48934106603593) (lf 927851480038883400) (lf 48934106603593) (lf 48934106603593)) (lf 137455330025682))) (node (node (node (lf 882795696314450053) (lf 141304224719069) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12282355879) (lf 810727101253746704) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943860034904130) (lf 8855220876281263800364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1843297)) (node (node (lf 43433863553039) (lf 141304224751857) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226767) (lf 7527136352371890192400) (lf 12819226767) (lf 12819226767)) (node (lf 121510062301381) (lf 7600878312461798129716) (lf 121510062301381) (lf 121510062301381)) (lf 1892519)) (node (node (lf 5704687645) (lf 3195187) (lf 5704687645) (lf 5704687645)) (node (lf 4228358203) (lf 1008901980485435416) (lf 4228358203) (lf 4228358203)) (node (lf 123709085573325) (lf 9372080996614564446262) (lf 123709085573325) (lf 123709085573325)) (lf 110621361578709332567638062)) (node (node (lf 34636831121431) (lf 3244399) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705567) (lf 8265006121918684200988) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769369) (lf 963882476215369804) (lf 66526963769369) (lf 66526963769369)) (lf 139104664576181))) (node (node (node (lf 13490004101) (lf 70927023726655) (lf 13490004101) (lf 13490004101)) (node (lf 1908901) (lf 7526974222785304559632) (lf 1908901) (lf 1908901)) (node (lf 13893181575) (lf 864785692092792876) (lf 13893181575) (lf 13893181575)) (lf 141302345474265)) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 8855355968876922372112) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1008905279020630068) (lf 1695823) (lf 1695823)) (lf 1941739)) (node (node (lf 10256777044239291965446) (lf 3408193) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 68723570860061) (lf 1144019866924613656) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (lf 9372026984762365821102)) (node (node (lf 122606218043535) (lf 3228023) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691307167) (lf 6715389548831227346974) (lf 106115691307167) (lf 106115691307167)) (node (lf 136354476007624) (lf 963883575726997582) (lf 136354476007624) (lf 136354476007624)) (lf 1684415537923014710))) (node (node (node (lf 42333143965709) (lf 70927023841401) (lf 42333143965709) (lf 42333143965709)) (node (lf 128655344124042) (lf 6862963493724590800912) (lf 128655344124042) (lf 128655344124042)) (node (lf 12101532535098593321028) (lf 9371765740242601426990) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 827459)) (node (node (lf 44532435656717) (lf 3326221) (lf 44532435656717) (lf 44532435656717)) (node (lf 958517) (lf 9298122862643030704144) (lf 958517) (lf 958517)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (lf 68726792233005)) (node (node (lf 5972959257) (lf 3244369) (lf 5972959257) (lf 5972959257)) (node (lf 106115557187741) (lf 131948912214040) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852466261) (lf 9150593972437638709312) (lf 7852466261) (lf 7852466261)) (lf 141303419363561)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751483038) (lf 7600923336363444011038) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2056395) (lf 1080987063388209236) (lf 2056395) (lf 2056395)) (lf 141303956185305)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 1080976068271767619) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728417) (lf 8855446048566051340318) (lf 141300197728417) (lf 141300197728417)) (node (lf 6375989279) (lf 1228822) (lf 6375989279) (lf 6375989279))) (node (node (lf 7527046280383705464964) (lf 116061638510497148122693696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 9150395787665754980368) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1135002771931168814) (lf 1679437) (lf 1679437)) (lf 16443613413)) (node (node (lf 7674638256168252850316) (lf 3326231) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101167352037526) (lf 819741997224149016) (lf 101167352037526) (lf 101167352037526)) (node (lf 62127843418129) (lf 8855401025763917086774) (lf 62127843418129) (lf 62127843418129)) (lf 9298240007367613317292)) (node (node (lf 103914654638221) (lf 3228003) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244527) (lf 6862972507520915324956) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769431) (lf 8855401035659521736776) (lf 66526963769431) (lf 66526963769431)) (lf 66528306045013))) (node (node (node (lf 2617368583) (lf 139104664527037) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 79170474541072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 70925010214945)) (node (node (lf 81605370651179753903570950) (lf 141304224555201) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403384938639) (lf 8265006115321614434320) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 8855256909476329340980) (lf 121510062301325) (lf 121510062301325)) (lf 16175145191)) (node (node (lf 1243039680132513816) (lf 3326259) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 105016045559963) (lf 837768490630152216) (lf 105016045559963) (lf 105016045559963)) (node (lf 132505178595529) (lf 8265060181606887161914) (lf 132505178595529) (lf 132505178595529)) (lf 132507192090831)) (node (node (lf 88521357615255) (lf 3342703) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216607263) (lf 8855355975473992138780) (lf 69823216607263) (lf 69823216607263)) (node (lf 103972048137830297584173080) (lf 1135019264605585484) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 1135043461982863588))) (node (node (node (lf 9597722763) (lf 141304358985919) (lf 9597722763) (lf 9597722763)) (node (lf 1515657) (lf 8264843985735028801552) (lf 1515657) (lf 1515657)) (node (lf 15503909071) (lf 9150449846254446313516) (lf 15503909071) (lf 15503909071)) (lf 141302345441489)) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 7896134284241535614992) (lf 16174686353) (lf 16174686353)) (node (lf 12322920488879407095882) (lf 8855401024664405458996) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 2056427)) (node (node (lf 100615985488007) (lf 3195205) (lf 100615985488007) (lf 100615985488007)) (node (lf 68723839311917) (lf 112155823800344) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265082710607389065360) (lf 7896134310629814681664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 70926084202605)) (node (node (lf 8191210140627843104918) (lf 3342711) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 7084333437505344225310) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 8855401038958056620110) (lf 1827037) (lf 1827037)) (lf 1684415536714924086))) (node (node (node (lf 81000833945388945089052676) (lf 70927023808609) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685025453) (lf 7600833256674315042832) (lf 12685025453) (lf 12685025453)) (node (lf 14027399365) (lf 9371783754641110941742) (lf 14027399365) (lf 14027399365)) (lf 1594332549051351106)) (node (node (lf 88520417992845) (lf 3260687) (lf 88520417992845) (lf 88520417992845)) (node (lf 103366442524836) (lf 9371954874934276915216) (lf 103366442524836) (lf 103366442524836)) (node (lf 1712209) (lf 7600977392753112088630) (lf 1712209) (lf 1712209)) (lf 110016824881924623630434348)) (node (node (lf 10537361555) (lf 3490133) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 1008923970718318616) (lf 103916399599773) (lf 103916399599773)) (node (lf 5973401683) (lf 9298239982621621616704) (lf 5973401683) (lf 5973401683)) (lf 141303419347153)) (node (node (lf 53328528744465) (lf 3244417) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356260897) (lf 7527172388865490616350) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (lf 1153058410180837560)))) (node (node (node (node (lf 106501) (lf 68727329366077) (lf 106501) (lf 106501)) (node (lf 8265006124671624773776) (lf 1008923970718318659) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545760) (lf 9372026940224896368670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114603743) (lf 1605700) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 141304359002337) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 7600878292670588829712) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162573) (lf 9371909855430677545006) (lf 59928820162573) (lf 59928820162573)) (lf 16443547813)) (node (node (lf 14161207443) (lf 3244321) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 963857187447488536) (lf 8120639513) (lf 8120639513)) (node (lf 62128917192721) (lf 9150593966940080570422) (lf 62128917192721) (lf 62128917192721)) (lf 69826572574767)) (node (node (lf 846764701413228684) (lf 3178861) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 9297942725255005323292) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882073) (lf 9371954905720602493000) (lf 66526426882073) (lf 66526426882073)) (lf 13724936103172250566740))) (node (node (node (lf 1237127) (lf 9445872513900345131196) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 1116971880478343184) (lf 1368229) (lf 1368229)) (node (lf 125907840311429) (lf 7600878308063751618604) (lf 125907840311429) (lf 125907840311429)) (lf 106390194929471084095471648)) (node (node (lf 81605370723245044522893318) (lf 141303419248833) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288702993) (lf 7527172381168909221904) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 9298059832039456702516) (lf 130305886822541) (lf 130305886822541)) (lf 16712081641)) (node (node (lf 30238650343447) (lf 3277117) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325083) (lf 963870381587218456) (lf 12819325083) (lf 12819325083)) (node (lf 132505178595473) (lf 8855446063959214129210) (lf 132505178595473) (lf 132505178595473)) (lf 132507191861423)) (node (node (lf 105014166282391) (lf 3178869) (lf 105014166282391) (lf 105014166282391)) (node (lf 96114251527134608588390430) (lf 8265105201110486532124) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622509769) (lf 8855446073854818779212) (lf 123709622509769) (lf 123709622509769)) (lf 1135041812513980596))) (node (node (node (lf 10403045515) (lf 140203773386943) (lf 10403045515) (lf 10403045515)) (node (lf 12550791341) (lf 9371648630159615164432) (lf 12550791341) (lf 12550791341)) (node (lf 117661570236550) (lf 9371864818334892130348) (lf 117661570236550) (lf 117661570236550)) (lf 9445746397716005191888)) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 168229171806260) (lf 9298086833846011674640) (lf 168229171806260) (lf 168229171806260)) (node (lf 14966989007) (lf 7896044233139708969014) (lf 14966989007) (lf 14966989007)) (lf 68727060930661)) (node (node (lf 963857191810515078) (lf 3342661) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570745373) (lf 1117004865827602456) (lf 68723570745373) (lf 68723570745373)) (node (lf 8855446076609772716176) (lf 9298086860234290741312) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 70926084186193)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 9297942726354516951070) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810587) (lf 9150593980134220103758) (lf 1810587) (lf 1810587)) (lf 8658034777))) (node (node (node (lf 81000834017453136398098436) (lf 70927023611969) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611185293) (lf 7084333429808762830864) (lf 11611185293) (lf 11611185293)) (node (lf 14564335817) (lf 7527172397661583638574) (lf 14564335817) (lf 14564335817)) (lf 1925351)) (node (node (lf 114909770817679) (lf 3457297) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098981675520925860) (lf 9298275985030361579536) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 44535523155985) (lf 9150503894947532996662) (lf 44535523155985) (lf 44535523155985)) (lf 130307900154029)) (node (node (lf 10671579275) (lf 3277145) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472861) (lf 1144031961552699416) (lf 139101174472861) (lf 139101174472861)) (node (lf 119311441748119) (lf 9372081002112122585152) (lf 119311441748119) (lf 119311441748119)) (lf 9445818464107210014928)) (node (node (lf 87046201075363972919820312) (lf 1080943082922860560) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268288241696) (lf 9371846796239801221150) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15101305037) (lf 9372026971011221946454) (lf 15101305037) (lf 15101305037)) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def fstP : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d4e49689e112713c5601a8f14855f0abc70a4f519c22382c4428e0c9dc319ac3ec87e71dc21f3a7a7c3070f9d15fe2bf878d0ad13d361668424878f0f1c70e4e759cea38527a5c82d0fce3a5e74b870c9e2700141778f128f6f1edc3df83290ff53d26471893686970b841a582e49e8f16cc7a2c9571e87278c4bd440b8816387242dc85b1c4d3d06467895481ef03dc70a4f3f9346270e4e889c291f7238c47d476f8ede389a79ecf2d0f49236e46d88f6867b0cf419d85f4895712ac70948d7922207f446b891e9e771d247134ec99d9224b279cc61f1e153cde16887829e6b278c4d64f339096381a798c6ab1c4d1fde3c687be8fe71fcc12c87f69e4f25ac1738f2681bb037470a4f2f8f3e3cb64ad89b313893cae1228233090e118a794c605099217bc41e47858f0a09543bf4f2785c2233e467892c837706ec70c4f258d561da4364874a9e4727844aa4f2193a224c278fc9b312913bfe77f890c9e3b1bec4d2c8db13493c6e75a89cc9e2719dc78982e09e3326cc49946cf8d9e0e2a78bc7550c5e14aa367c389030e09c403d4287865a016c367828704d93c560d681469e2724cc4d9899881ef015c07b803d09e60372141c2831c353c464f0890c9e1f00f427984649e1b03dc70a4f0b8bfe197a784c16d0c6a16ea783c56b0d1e10ba77dc7dd0f99018613880611df53c163ac86c70e510ed60008149076a0532419c6cf10660a1438740e38e0e1bf413540e181c200540714f0380f63c064d388ed930e23b2463c833082e231a77fc9e1133d3bf6159827104e6384c02b8efb8daa09aa77cc2970daa1d3277bced5016d3bd63188ef38ebe148246fc8df13013bc627e8b649d033a044c94eef918e38aa464c8c91c553bb6101890d13c22472775c9b312e11dae3b58e249dd30cb41598ebc9d873b0c33c8edc9dcf25ac772c9e111e13b8e02d801a9dc32134715485b90b6387276dc6991c4911e623c858308c500fe01f8eda9dbf12ac02e84948a7f14fc08c48f991f2261c4da4edd899e134c7108edb88ee118276cc7711c413b5e37a86f104e2205c1c84ed591ea3b4e4e889109da3275c0a68ecf91c6245a766c10705a2024a765c6950d420972764c9e1137d3b1e4e789d1135d39ce02d82831ce53b1649a891502993b0e2698e21096611dc2224ec1892e1bc275fc53f1c413af602d86d504dd3aee02d826e932b1a2c469c8d3132a19da75cc1090966025275bc90f1d6b278c4974eb38aea15ec711847908b9245646f89149d6324d405c8eaf91be23e2756c0551d570a1c7094ea985d605ac09c4ea78cda19ac428829b0e653a9619782de9d470bb41714ea1859e045274fc9e311e53a763ee87d29d3700fc70b4e899d12385a74cc6310fbe16ca74bc6830f6d3a5617782e29d270ce4415838c9d2303dc0e082209d1f1b3c143826a9d1b0cb4137441188223862745c6c90ed21c3a744c03b1c293a1e0c482049d0b050c09c48e191c62382741c2d702293a064f0896a9abb3a046ae8ddf111635626aec889111e3572740cde11bba22346ad4e7f9cfe389a1f8c3f11c3939fe36487690e9d39f63db8e288cb7196c70c40c78592031a560cac10a3a147c6c840c78092031c08a4ac195b214645604e7b918e17144614e7981d602e225fc4bf1c2539de1fc881b06c539d623384cf0aea00f422f48ef91c623ba3bbc6970eee20b43874e73866a099a738c7771c4939be42783f9077d39ae0b580230ada04d259dc427003a2cea734c6870d1a399e3428b2b8d9e389207dcb2b01f5396e0118b3b8ada10d2595c3091c2d03ee70b803d09c62cac07d867f1cd2118207dce17165603ec0b48e1881f700f42718e17165603ec59d82971cd2018470e8e5b1c72398c71380ff1cd619647334e6b90a21a942ae85571cde09b419683c11cd6251a737c7550d4a1c1c71286c70e5639b64d78e6b91ae273c3eb4e6988fe399e0b58e229ccb001c0a74b3b89c600f40308e171c6e039413780ff030238640eb816d0c4e2cea731c4e300c2393c35582b30daa38dc2a8874c9657018470b80fb1c3a396c7318e2705661b54595826e9cc7385c01e84e31c72052c48a88df13aa387435288510fad38e62ba857b1677117c23f8e2296573874271803d1c2e38dc07280ff0302075c313862d08be119423f86ab1c46389c2bd885116fd03ee271803d00c20abc71b80e501fe03ec0d58e191c262cec71c84610aea119c2a8847708fe387c711816d0296243446789551c963894367874d04de389c1ef83d716552cee33f826f065a0cd470d82e5125a233c4808e6096572d145958727167539860c6801f02d2397e17581329cbb0bac1704e5b89c600f40d581af01ba03fc70c4e598056062470948458886111c30286991089395e40b856f0f3e1e8c34582f11cab38944198e1a9ca703ac728c49f00fd393e01e84f30d561182726c6a30d4a389c279803d08c1392e010842709461a342194e4988f2388a723c2ef060e0b82722c4270d1e15ac24e842e9c5b1b1c3ac8e2c9c870a5c14d8e4184d638fe0308e149c7b0cec032826c9c77119c23b847f1c3e388c2b584349c73119429c84629c6f00f427180de9c6b109c2b6842e9c6700ec07f81bd01b901fe139818f00f701ec001807e817b06c405dc0bb000e02f2718c4970946156c717c0fb1c2538b6346849b0de1) (ReplayFast.packedGroup 6 0x388a1f6c3ed1c390fce1f98e1c834b01a41a281df0349069e0348345034d068e1a281df03451e3e3c8878e86870e4c1a283428e8b1d14713473b8e76389a276ce2709da3852274c4e91c4d1d1e3a38e2681b3036470a473f8e7e389a277c4ef1c4d13d604f871909ee13d206bc0d71c2903360668e148193032470a40d381a63852067c0cf1c29138671384e11c4113ce71384f31c29137626e8e2089c738842718e1489bf137c71044f189e23852272ce2109ca385206fc0df1c290fbe1f78e1c9cff38ac73f8e248e971d2c713474f8e9e389a3a9c7531c4d1d463a88e2681c3038470a4315827a0e4c18a43e587ca38720abc1571c2d0c4e1c98312862f04f418b4319827a0e4c18c43c3878638721ecc3d91c390c3670e830d1c2d0f5e1eb8e1c87c30f8470e43d587aa38721f1c3e31c3905560aa8e1687970f2c70e48c3918638aa72bce571c55393e7138e4f1c2903d670a80f51c253a4670c8e151c3a3a4470941c19c3a38640e08e1489d713ac70a42b99c3a389c15c8e1489cf389c70a84e71c4100f601e8e14862304f41c9831085ef0d1417b42fb8f220bea17cc3450f220be2017c42900d200ba20cce2b08323862207ce2b081e38723bece2b0efa38823bcce2b0ef2389220ace1b082a3862153ce27054e385207ece1901fa3852152ce1d054a389a14ec29d1c391dd671387751c411dee712877b1c41041e70c81071c25043e70c810f1c41040671081011c2903e670980f91c29042e709810b1c410a8e70e82a31c290a7e14f8e14918b231471547b98f7238a23dfc7bf1c511f063e08e288f771eec7144e8b9c56389c7458e24871b0e3470d438b8716386a1c4c3891c351c3e3878e248e2b1c5471247078e0e3892750c09f09ee01a475040898112384a13ec27d1c350a061408e2484f709ec712427784ee386a147ce1b051e3892144ce250512386a13cc2791c250a2e712828b1c250a3670d828d1c2509fe13f8e128523384c1488e2485270a4c71247af8f5e38a217ec3450f220bf21bac3751c350e0e1c18e1a85ff0d143c882fe86e70dcc70d43818702386a0e2ce1d038a38620ddc1bb1c39104e70c84131c353c3670c8f0d1c25081e1038e18832f386c70981971c31194e71086531c3119767158e190cba388232cce191c42196471140ff9c32385407f8e209c67386470b8e151c6638822e4c5c91c4505760ae8e1682bf057c70b416582ca385a3fcc58b0f221fe2243c58b085213dc24345c78b8e388a422c3451c3e1e44422455d8aba38822e7c5cf1c45172e2e58e22888b111470f44438886387a223c4471c3d1ab63568e268e9b1d34713470d8e1a3892200c4011c491c463888e248ab7156c7104e319c2a38c471045598ab2388237ec6fd1c491bfe37f8e248a6314c4710452f8a5e3882299c5331c4114b62968e208a93152471045478a8e38822a5c54b1c4112f670f84bd1c2512ee70f84bb1c4912be70f84af1c4112ae2558e1e8953387c2548e24894b38842528e1e8963387c71084b11c491c063808e248983384c2608e24896b389425a8e20894f38842538e2481230244709470b8e163892384c7091c4915162a28e20899301a436d84f70991133621480690db613dc2664087810e384a256ce25095a384a261c6db085213dc26144b99c4a384c25c8e20897f387c25f8e24887710ec70f44b39c3e38842598e128a87150c71045418a82388214ac6db00d20d1414a486990da1c641c988689c7b38f470d42859c4a0a1470d43359c360cd470e42af855e3872141c2831c253aae7558e24856338741588e268dab1b5471340fb827a385407d8e209db73b6c70f4027804e387a21ec43d1c3d396672c8e1e8d3b38a434e8e1e9f2b21447b68e251d1f00447474f2386460882486cf2312193e0600886d51f013e4e00786a908c53e460b48f8b1eea04e27c7c1af02d2051a7c6c00f0d521182355c00f0d5611927c5c1691e293e2635288510e55036e06d8e149f0f0bbc4858f859ef604ea7c1cec90f4d3e06150826a92170bbc17048e391c6242a7bfc169162d3d5e1968f5682cf059c70b48c1918238aa7b9cf7302713df640f8f629ef7233c48045cd8b9a388a7bcc011052e09aa7bbc135029a3dd678889009ee70d743794f7185d632e27b7c03502d206b40a44f6d8d4a3c12779c49b1de53dae38087889ed30044156826a87230e4470d4f67861e0c3412e4f658d8e1d5c3784f6385de1e9c76482e29ec3278446643c9879238727afc50709f6361a7aec3071a593d6e17582dc9eb31b1c3ab881d0de53cde29b8f369eaf0bac1714b9982de16d23a4ce270e9238aa1edc3db1c39058e0b18e16878b0f1470e438f871e386a3b8c03500191af635e86c10e211c5e314862508b91a66015869908891c4e015869908910a4e70d82931c2511062208e1e80c30acc0304117822e094c08941a980ca05ec136419f8352177c0cf44018e2e19ec38943ff80260064049423987fe08e420040d581aa034400d403b8076015c00d47498ee21d225c8c5dd0bae21925c6cb99171a2e841d18b90971b0e941d38b8c97332ecc5cc83b7171d05e60bc817b04dd3d560158091089105860b08e169117222c6e2888d1b7d222e445888f1b8121e643c8e0d10fe380a43cc88d10f2381a5e3cbc910f22f1a0b0c161002e059204dc09b1c25)) (q (ReplayFast.packedGroup 6 0x77c09e809f03a9076e0ef813d0726027c0ed46559c56195470c46519c46194470c464f9c46193c715464d9c461934710421984323862454c8a91c55227e44f8e2a90c721b438c839310c521ae38c839310d5219e43687190726219a430c86d0e3221821efc3df1c39071e70b81c71c29072670e81c91c2d072e70e81cb1c2906de70c81b71c2d06e670c81b91c29215e71588571c39215671588551c4d3a4e7128e1d1d26386a02cc0591c25018e0318e1480bf017c70a405d80ba384a19dc33b1c350d061a08e1c867f0cfc70e43379c3a0cdc70d43399c3a0ce470d473d8e7a389a1f3c3e71c390f761ee8e1c81a3034470a415b82b6385a2e0c5c11c4516fe2df8e228b0b161470b415982b2385a2c4c58b027a16222bec57d1c450fae1f58e1c8ffb162c3c8886d0ff91fd643687910fe91fee436858b0ff522964528e2a916322c471548b9917238aa3f9c58b0f2221b43f945c58b8a388a2e1c5c31c451e2e3c58e288f1b1e3471447b38f6638a23d6c7ad1c511fc671587f11c450bce70d82f31c511fa671487e91c551fb671487ed1c450bd671482f51c3500a60148e12805b00b470f478790da1c6427b878685771c6404f83930575064670c81911c25064e70d81931c310dde1bb8e1a8337386c0cd8e18833338640cc8e12833b386c0ce8e12832b386c0ca8e128107020c709489b913638aa45ac8b51c55227644e8e2a904f386c4138e2a908321b43c883451081209671588251c5120a671488291c4920d671288351c511eae3d58e2886f30de470d48319c3638ac4188e28907338a441c8e1a9077386c41d8e24870b0e1470d48379c36389441b8e289057386c4158e24813b027470940998132384a049c0931c25025e04b8e128eef38a47158e250eee38820a9c1531c2d047e08f8e16823b047470b4387870e386a3dec7bd1c5107660ef809f072607620e9c1df027a027c1c981d2834301a40ef81a0833f01a41a281df033d0ab61568e2685570aac70a430f9c3a0c3c70b42b79c4e0adc70a47e59c561f9471447eb9c461fac7144025804a384a23dc47b1c3d14d629a8e208a9f153c71044818902388a2a6c54d1c411ce639c8e268e0b1c14712478190da1c6436d87808f0b21b436d84f70e321e123c4c86d09ee1b6c3c445378a6e388229dc53b1c4110fe21f8e1e8f631ec471447b58f6a38a234fc69f1c511a5e71486971c491c0e3818e248d271a4c712469b8d363892350c6a11c3d1a5634a8e1e812b025470944498892387a045c08b1c2512de71084b71c2502160428e12811f023c709405b80b6384a015ce1f0056384a02bce1500ae384a353c6a71c4d1dce71387731c551db6713876d1c490a861508e268567389c1598e1490b7216c71547378e6e389a39ac7351c4d1dae713876b1c41160e70b85831c4511f623e8e1e8907120c7114e3b9c763882724ce491c3d11de70f84771c4111fe711847f1c41398e7138e151cc63882726ce4d1c290aa61548e1c856b387415a8e14824304f409044859c4638842428e1e9c6f385471b8e209c7338e4710477f90da1b6c38c84f70efd1e0e36d871909ee1e0a41ec86d0db61e4441e483f90da0d143c886db107d1d0e3a18e268e831d0471346d38da6389a366c6cd1c491b2e3658e248da31b4471346c99c4e1b24712442590da0d140ef842486f70dec70d437d86fa386a1b6c36d1c35108e43681df0726108a45dc8bb1c5522f645e8e2a87a70f4c70e441d90da0e4c1a2841c841f083c70c43cd879a3872206ce1d081a38aa203ce1b080e3872456c8ad1c55229e4538e2a86e30dc470d441b83be0e4c1a2841a883f21b40ef8393068a107a210c86d07260d140ef842086ff0dfc70d4215842a3862204ce1b1c32102470e4217842e38621b7c36f1c3522ae4558e2a879f0f3c70e48a1914238aa45fc8bf1c5522de45b8e2a916722cc71543d187a2387210ec21d1c3108861108e18843f087c70c42238446386210dc21b1c31157e2af8e208aab155471045578aae3882465c8cb1c551dbe3b78e2a9147228c715465b9c56196c71148af915e38aa20bce2b1c32105c70d482d9c5638944168e288fcf38ac71187e71c5120be715882f1c511fbe71587ef1c451da67158e270ed23892208ce2b08223872205ce2b0816386a72ace551c5539c67158e711c413b667158ed91c4d195e7158e230cae38821f4c3e91c3903960728e1490b338ac42c8e268b0f161c70b41cf9c2e073c70a485f9c4e217c70e41d19c3a074470a485d9c3a217471546499c46192470c41c39c32070c70a45818b02388a325ce2b0c963882323ce2b0c8e388a322ce230c8a3882263c42900d213dc36d84c6908f21b43c883450db6211a421c86d0db60d1442144cb885201a436d84ca898b10a403484f7098908461088e188427084c70c40cb81963852062c0c51c29082e1058e188223027c03481df022104660ef84f7013e046208dc06909ee077c08d411783be01a427b809f022d044e04f84f700d2077c0894115813e13dc03481149d07027c03484f71d0514f629e8e20818f01a427b80c6820738640818e12821b38840868e188a7314e4710408d811a384a2a9c5531c4103060608e148aa3154471041099c3238840848e129c5f38547178e20820b384c0828e208103020470940c38186385273dce2b1cf6) (ReplayFast.packedGroup 6 0x35c62981f714e2003c7918c4d0a723d527b3cc551896316437284009e47035c62981e917a207bc5c9817503ee29c406284cf08fe155474d84d503aa189c22e48dd930e237400640d7801e035c791854f0a923d52791cf6701ae0124791811702320b5c1648c55184a3da43108f4b0c06022c3308c4b0256143c6244f6997a206c40f080b317263134301861d0cca38827b3c0d71ece314474480c502822f4206bcf2314e207b40f28b9317a2180c3108f6901da198406b812b189a14146244f699e4629c40f68b9303ca2f440ba8f6718a200540078f69012e03a401e4f698c4215042978c49189a39d40ea8e9a9ecf3c8c0b4800f13be16fc7aa8f4b1e463a240ac8bd103ca29c42a4811701153d566248c4f189610ac2214f239e9a3c8c01e4f4d84263d2e5c98f39824e313a795c5bf088d3c8e5388f2b1e462f440568c4d1d3611640a08c509e6f169c6274f2b93be1962791c015001e08241068a7101d6024a74bcc5108b231324efce9b02d62c9a4bbc52f18a51f1e612829b0cfe09a41358019002a1c7c3908c5b189a0f7c1ec8c3b08ae0c240b345538aa6315433f867912ee313422b844d0a7a14cc6288c4918a6312c38886b30c1a16542fc87570f8d25de33f871d18b60f9c1ee83e304da30ec00a8019061205722a9cebf189a13563578f31099e134c26a873914e215442a98c5312ee316444e880310c62184316862517a2314422f80b31d3630940a283e31875135679884d509a619fc62d88510e4e30944ef8a71015a2f441ed83e104da30ec02d80e9061206fa4efcf3118b6212c738877d10a21abc35b867f0a9615442a98c4b1892314c2fc89df18b222bc62b85ab0d6a1f1431c8c3b13160f544ee826d12c6016c251846e93bf31246258817118a277c747c42b189d277e33f8679088a0044016802704da097419a881f0fd125de2fd88171e62135435786b70cfe19e439c8a710a960b5c2a887150f0231244518c570b561ad43e3c639131627744b18473008e2c9a39cc0af015a30945e882cb05760f9a36fced90e7221cc62d46dd85ae046a30cc03d08c515ce16b809e825716fc2e28c4f164e04ac30c8e970c3e19943018561824e2e4a095c5c518ae2c9c23385bf18aa04ac3af88751e46316c300861f0cc904ae62b8c550d620c7c6288c4f0ac2282c74787e313be263c4bb8e97113e316479187c70bfa1b7437286df0ae619dc0958f29933610cc792c98712b93a3e62b8c510f26316444f8e8e9e47315c6278c590f261a5c3878ee18d0639f230ccc5718a222a4747408597a218740f281e11c4229c45c98c550c0622d445488b90cc2316462d8c570c321ffc18f8ee1189e1e4c2fe80850b7e3122042c4670d6a02143f1882113b627744f44f0f88ce125c21589d99db61102042c2d70f06096c35c811b010a022c222849b1895186645c8c57063e2f444548c5b0c3222d462c87ff0e7e1da442983ef13da27bc4ec8f0f18921ad43f18795103e0dcc61a4f0f8b7e3b863e18c509c4318745938bd103c22e4c301866103ca1d54710885b18b63b842878c490b7e171462887c318ad3b8642d8b9314e2312c045848b0992045c03d84c50d92033c4758edb0e1e0fbc4d988171caa0cb449f83669c4318745938bd103c22e4c301866103ca29c43ac8ee11892143c625808b0916045c26280cf1db6309438f8c5b1c423c2e01384469dc32c9c5e881e514e2187402885bf0b8a388474bcc5118ae3a3e3e18c5a9c571464624844b1c9238a62cc8c509c4f127462584c50bfe181c10e4e25893a3b6a711c29709ea2cac249826a9c431d540f081e91726314c301889f0a7a1d6433084010116122c08984c501923b6c387867f02d211e270fce9b0b06058a709cf951c2538767128e8f1c2538667918e189c2f3e0471346ab8d56389a5c8cf691c4d21b67098f551c3d15fe7148e230afe385a1c9c86d07262e42389ce291d2e389235ec6bd1c490d1670f8e250e26384a0efc86d03be0d147a646999c3e384c34c8e249c2b38747b38e1689ef21b427b8f6a8e3338ac7148e251e96388a36dc6db0e323cda06ac0d51c2900ee70b8e150076384a1ffc3ff1c25018671380611c29386e7118ee11c511d263a48e208d9f1b3c70d48339c4e38947928e2a81c7038c71247b79c56386c4198e248f23389c7878e1481ef389c70980f71c31162e4368e290b161eda034c06909ee1b6c3c8886d1e513bf6436858b09ee3ce2774c58b10da13dc78547f78fee38a2214c4f70b1610a479542879c260a1c712433d867a386a756ce131c4e3ba470a453f9d5a389223cce171c4611e470f409f83be027c29f4edf9c3e3b7c7094ec39c3e3b0c70948c79c56386c71288c71c313b3670c8ecd1c253b7676e8e1e9d73388470c8e1f1d72384a771cee31c253b2e7658e1e9df3385477e8e269daf3be47134eb39d66387a75ece271d7a384a75dcebb1c2539ce70d8e131ce63872432ced71c3500fe70b8e21007e387a334c58b03be21b427b86688413082470c420d841a38620dfce191c3a06fc70b41cd9c2e38740e68e1482a3054470b41bd9c32385c0de8e148ccb21b427b81df0cc9197e2c5886d09ee197a331c86d03be162c331466783be162c43684f70ccd075e436839310c904f60ef813d0726075a330c58b03be13dc33041dd827a0e4c04f81dc83ab))) (q (q (ReplayFast.packedGroup 6 0x131438086fd011e020c00d8c4f0ae21a142b380f58f1617d2042c533010a14640f08c4e810b14cc24584cf0c5e315404280f5076613d4624873f0e6e01447418158810b14cc04280e7091618bc24b80c90bae188c315862918a22f4410e8c5b0b3205040c3808b02ca132403d83010e0a239462c89e110e624b4462890b0fcd0786317848b01ae1d542b085d70bce18ac314821d18b6022c43d84c903c115863aa862f099e039c2458a0b076613d471586df0116158236fc497098a131c01080550c0a1b2403c870f11d21a1c36f44d59892314c2a2854314e207dc26a89608dbf27444ac84328c77313c3a88c530bee04b461a8127172631242e380470ec218ec3f386430ae2262c4ee896308e118ee62986070c76315443d888518b631643d983831006210231dcc530bee152c2988a7104423134313860f0c76262c4ee896308e215c43d687b50f6631644398c5b0dbe21a40e083e7015e309236fc6df0e6a1a123b0cc530a02146c6268a710c4603d23a8cc4f025a30d419481271726032432c865b0b82084c10485c518a229c45e88c490a0a050428e8c4d02be315424580130d7e1d44223869d0d420bea3a8c0c9025a30d40938b931c4e118c0cb8f3105ee09243c344d589aa184e628860d8b26313a26acc55189e16942d385a90ade049c0968c531892315c5c98c3504261ecc5388f670a82142c2258c4c84771d8411d876288b316a462743ad98a6141c62a84cf1892125c06b80c9043a061c03d88e511d227844e889ab12b211641d68c490d82018c07284d50f060aca26acc5b18921b0424b8c53141612a4382848700423164219843110e61e643f388c488b331242838c550d82133c24b80c91416212422c806301ca0a5c39e878309520084219866b0cda1caa22cc0d707590ece06b8f0d01ea31246298c4d091603341d6ce270637313c2d28e4883c3069c46340f598a6035c2808519189a315424580f51e1a033406180cf043a181c26480e282e30cb41f740f598a6146462a82d70a02313424585ad08ce035c06484f51e621cec39b873f08c6160c07a811502b302041354157816e23d44e8891102470c240a740f5984a316c24b824504ae03d45e883b7062e0fc207ac10300aa00d407381ab040e02dc5c988f113c22394091807881af05c4538808581ae0144624808518a607a4286850117a2312c62680cd0c560782042c17114e2035c0288c49010a31540ab81590a06313430e81e0810b05c453880d700a231240648085189a13e462585ff063639d462880f50c36199207ac0c902e229c406b80511892021462684f9189617fc0b7831b1cea314462780f5009a22a445c88b518b6315c62c831f0d6a1ffc2fe87930fc6276c4ee89e91042133434e8f2a8637313426a8460810b05c453880d700a2013430e80851eaa07860b88a71022e035c028804d0192022c2458081172613d400d81e11e622f44231817d03aa054a0b8c0c903da07940fb80ed01de2e4c5e88c5300ae180c310816f0cca04ac62485110a3a14146258c55189a023c45480d90036316c6128169039a05441d98c3a81af035c0b88c5303d207bc5e88b93019a313427d85071896315436e808a82e3035c0ac82d7023605c46258085189a13e4624816f025502160ac861d019a033c5e88c2503c22e4c3018665010a22a41db8c5a82e3015c0648087011605bc00d8b93025607846248bd1019a313473a8c5102d2054a0accc5502ae17fc0b7812b1892140c626861d019a033c3328bd1184a38840f083ad1726311c045817b0341055e62a8c4b1ece13f42878601189a312430e815881af032408b811905ae0b2462a8c2501ae314c7b4862102ae312c7b3850f0c0231240acc6610255055e31081170bfe021c0408661003604ac0be8c4903aa140c0a98c4d091613d4798846281af07bc2898b930116312a064c0d718a6055c0648c49009605640fb81e903de29c45e88b93018a044c08c808b05ae312c2898c5482b33a6c0648c4902b22f440a0845318a105660648c4902ae035c629844f189a142448c40c982ae035c629851b0a1a140428c8a711896313462a804901923a0c0458f4a82af184c22c815718760c6c0ac8c511ed61d4406b8c530c1a05c4021891994e2081c7a5460d8c1a24644a989911f2d11667b5845912c311fc62445d391a2003222dced90ab9116602384670c263dac3a880d718a63a5c22d8c570b9a1ad47c0862708b211cc62d8c4d12c2258c4f789dd12ca262c320863b1106174c62c84d71f33200c4304e978c1e183474b445b9ed61d4406b8c5308b63e5e31d87398bee313a22dc041008e184c7b580d718a6262c4ee896308e611c43598c5513da3e5c62c887318b6116c628814318760c9418883e488b700f402086130ea2116422d8c4d189e3d2c0968571040e30d43d687b514e21a1439c87349f2f313c09685711f2b1ecc61a49ed8fce26262b88c4e8c273dac3a880d718a6003c5e882210c2603fc74d8141027e06cc6288c3b08b2114c62680b3184a0f8c1ea8c5b188e20046278f550bee152c31d8c55131221ec38e89ef13da214a7c0c6b510ee11cc320896313ba262a7b5c0d718a63c8e2d28c4e8ea3035c62981e917a21d440b6859902b231423a8c0d718a607a45e881ef172605d40fb8a711e46181c0d0808a8e9f1d4433f874e9e47) (ReplayFast.packedGroup 6 0x222462b88030c521ec43d588610ac31d143a086848a73312c6278c4908561102238cc4f0086020c2978535189631242158f0f088220f434e409d972601bc04cc09900220272079c99d0ced010e593847118ae159c04186570b9e020c593847118ae159c32b8c53008a3154358852d0a7212146258a71058607dc0218561131a26f447f89bb01e6128c3b34567810616bc2d88c530a6a3122238c045010611c423a8c530a5e22c47b344759e462c9a238c0830fce11c46248989090911c6041865718a62c9c0228c55008e11c42998a7103ee11d42b0c6430ba2190223ac6b30ac111c662a86b30106195c6298c4b1ece17e444d8c5b0c22159a022c0831d7e14c429b853b14e2312c6248c53008a17e423a86131ce2228c4578c5b18b2184459381f70b5a18fc11187e71316207c4ee819712c6128c2384613810614ec75f86a10c2618a46298a71164e07dc110886910c20f7c1f3880d04d11bae43483e48c27020c29b853b08ea1a8475f853118a629c459381f718b6213c11081c118921afc6258c4f1e1e1e0416586128d43020c29d85370a623afc273873f0e76184e6298c5b10e631645388c2501562f446248c4b189e3d54593842b005607dc0968223186a05d430481a7070518362ba85c68bc307dc5934475810614ec6298c5708ea1cdc76c45678c7215864c589dd12c611ca2a9c7c5187511d604185371892315c35a853b18a616ac2988c4b0bf23afc53880450aa6188c2b085670c2218e44c589dd12c63a3c23a45678d4a020c73886c70a62312c3aa84cf1416316c394889d135e31644e886eb132e19da2b0c8771106316c7cc8c588aa7020c29d8c530a6e312462b85ab0b990ece2f085e702410c6e24584c4845718142644159887a08ac017412b8f1a03d206bc02b0075023e0078015012502163408e7c81072c9c06480d702b20214629812b0bfe0c6c1d987010c3a122c62884c50986184c2e28c4f024e15c45c9869704120644047808317a2006c0a0811f0a8b17d441488c6876702146298545189a0c6c0428c530256056459380d714e2142c62a85530c260eca2a9c5bf0ada313a18dcb2701ae31242a98c4d063614145384553810a314c59380d702b2312423486490cb604ac2ff80c90e02122c23184c50d523cc43ad84f510963154786805718b61e1c43482cb075b070406d412b82b2312c0958e8f189104ae625886f02b2312c24e808518a62c9c06b80c90e0204ac6288c4f024e2e4c1048bd10282057c0098019012d021659383ad14e2154c593856718a216641d68a7102b2035c0428c4d0636141c62a83b38d8215820accb2702b20ecc62985671c510ece59380d702b21f1c1d98c4b09fe1d8c62643b38c1a3144380861b189a3ba428583b318a9154e625886f0a1a04ac62443ad8a2a14246258085189905660ac802b164e035c2a98c510e0231342b38c530b7e31247aa85050759159e3808c4d164e035c27d8509075a312a2a9c57502b200ac59380d71c921ed47aa4545964e035c2a24159964e035c4888c4b02b2154c6294159964e035c2a2815918a21e6459380d7019229c40758c4f024e2e4c1048bd101ba05042b341599222312c3cc8c4d164e035c0ac861b14e214142858c4918aa1a842df49118f3221be59380d7189a13ec62984ff0f8f15145384799964e035c064870118a21e64625849f1db621bc0958a710a2a01bc6298b93041211245e880130f8d21be6258c51164e035c0648c49088a1444286801314e2314c1068bd10f8f05040af47998e022c9c06b87990f6b2c9c6288c490b3a18ec2e547998e02314462785931c911a8677483b282572c9c06b8c4b0ec604ac62a86c10a8a0b5c59380d701921c046288c4f0b9211641038bd1028205940af8325002604b461a87990ae20bec35084488f331f9c3d987b50f121e1c36487148257144c28b8c5314e204ac2a247638e0231443068b268ec33b6c22347018ec629c43808c4b0a221d82380c7610e02188c3b18a710a3614746298c551dd222e462b85b1164d1d862258c488e03188c3b1879914e21d8462985bf0cb619442e08c49164e313c28e851101923154625848b08b21f1c04781910106065c00d85650bea21bc26185710e021c14463c78b1cf921be25f8f2b103a1a744238c588f8f188c3b187990ec2314c3288a710b7e31242888c4b09161164104851d18aa2c9c06485c118ae313c32d80eb1c4e13243808705088e3164008886f0f26036c62d8e7d0e7e1e2c43047618ec629c428a87608ec71d8c3ccc0d7164d1d8e2258c490a8a314c286876198960214593475198923cdc593473790ee1cec62d46df837a036c2b3c01902bd1586064855318a617fc2df865b0c9217146278c570ac2159c23286790d023cc43ed87850e0a39f22b3c48b089a130c38087050dfa1db462c86850f2621bc3c5886118b515863c387891e621c142328c590e7621bc62d4553810a313428483ad94e205665938159063601442338c4d01ce1514629850718aa0b5c62781271726022c103811507591516109845889ef20b4387445997263ce459343b39172116462b431b989a31242808f4d18a5078635c84f682b32c9c2a58c55021e03fc2a280c908c23cc435787c70576154a042c62f010a29c40fb8223044218ac0ba848b0a36147c6248c55089a0c6c30380c90986)) (q (ReplayFast.packedGroup 6 0x1d2a73dcf4d0896119c4c784670c220c2473d8f6b8fba3da617788009cf71a3c2138467004615c417784351002256c3ed89b302c2216c3b48907037e39ec7b3c18b02753d8615888329eab1b0c3fc8257090d39ee2058e551cf53d362338f4b860e152a7a1c25106253cf6418841711953ce60bd834288e711cc3c34f3785ce1efa734c49d1cd2190471f85390d8e1d644aa895913c227444d5892d134619c437a829704e2099c19682e49e6b27844d54f2b8d821e0c12984869e473ba42244f19804610ca77bc28304d53b9e141826c9d4b05ac5c04e9f9e6a24ba74bc6711c521482747c2cb0f0d399e34e84489c5718747744e29936a389e4c389729c431b543424cd38d3a316e015844898b320dc2004c57858a0aea62ac2ed1d49314e1428401102e39543f0879e98a306c4627c0e90175312e01a81b3028d26ee0c3856f1375312615780da8b5f16bc4744c47897e0d1261dcee7016d30d6208822297a309441884b93947603345904b27806a015477b8f1494173b5405d49f1899e148c29080ed0eb213ca4f7c0e701da015c04b49ed9caa3a2a4f4c01f13d10a3e144828f04b927a60c78f8693bf1db438849dd80563b8a4edc68b065e207c7c182de9377065c00f8f86937317fc330499d844218cc0b681eb96422d2c0f58a3a931f0c042a5474581d6255c3a28524931b2cac7558e428e6320647b2472f85361d6c42786718e5e19c43984771884e008c3b8498b892e026a4c4ce3f003525de74f892e8c7f016c13582790c7d259e1588ebc8d6b109c01085390d6a2582145c28b052209724b2c75b0c6e14a24b1c1c10441258602a877092a32cac437491988ce200401682fb19a524463ec88ff85de1e92463c95312a1227625f844890e705bc31981390b7a3d0c481486f865a0cbc429c28504d92006213857100461a3c79e84348fc712ec22447c793a225623dac60708911ec63458f7c8f33113c22581628ecf000409c47658c56034c0bf81d88ec7148c3a289568ba318ac24985d08ea31d144d047398a72127439c89568e8b278c4b6473993c625b429047378c3a1982380c00d0d6b3d844aa46b39d5609aa358c4c1012914e6213849d0a711a864e089e313e9190e16a87868c831a5c73345358cce14d231fc27f04b918ee0c083428c730ac43a54615882218cc0b681ad1641184e0df81648c23119c2a5460f89361d6467e45fb926a04e42fcc9871211178646c800c8ba313d406945b185ca3c6446c45af9e420b822b3c49309e2017c2fa455385ae1e1a2a5c68f084e15c4011890b1e8210d229cc021086513661778cb089af26cc4ad44d5832e026223ac2930e2911ce16b82cb01b511c634b870c88df07340b2438388220fc218fc69d0f790b0e0de8220819320344304047813a011c44f889b18a6315c06485af164d032604e80471136315c44e8c550d622c9c18f80c9131627744ed87e3189e020c44f8043058615542b8848485870274023889b164e227c04184d508ce173a064c043189a0274023889f18a6183c04187390c71011e59380830586195c6298043189a183c62c85fb0c72262c4ee89630192315c1c186b5008e11ca1c1c08312c10b0e0648c5701062c9c2d885af1892314c2a0854d1ecd032604e8083114622947b3838318b2313c04e88a318aa010c62686b3114a314c2fd860f010616843f38639131627744b1857108dd02760218c4d0106316c1618c53013a312459380c90b5a118433c8f310e3a173c29c8c550a9629c40fb863a847727844c98676813b020c0218c4d18b6027438e8c550586314c2a88a71164e07dc1108851037e05ac23f409d8586314c62d8083047621ec439887718aa316462b85430aa21dac6258a71013a17845938f230c12020c2428c4f0946065c423812d1f2908ee23382c3010608ec1c1c4d5164d08ee04180431db20b0c2ad83830212312c62a8c53189a316c30a85f90c7e26344de89bb0476128c23a848487070b0c62984d717260e0c0ba847089af0b0c62981ef164d0e0e1618c53070611c65e881e9164d0e0e02180831db20b0c2ad874f189623246268c5b0c2a032c1c1898f13e211c40ec862709ae277c798846489af020c4f6848488e3010c626861507b6214c4008c46870712244b384d68587010c6268c5b0c2a020c1c1865d0c9611c42a0854d0a9e312c7b38c5514e2027424488b10e3a0b0c62b874f0d621d944dc89ef12ca13640568bd102ea07641f0855288e3020c1c187510cad0e0e62d8083070631542a3854d189631242b3884b08e2170462b8c4f0a721f6c215869c813b29c404e8c4a8acf020c1c18c550a9a1d421c1cc5b00863134041871d10ea315c1c1854108e21d442e0447180861166798845c8707316c4388c5910ea315c1c187b3189e30d40968b268707010c3aa8c4d18b61c74022887518ae14e43f985c4808b19e433d8f3a8087020c0228c550086313c1c18c5b10f6314c297853d0a6a312c5388c490a723d542158f0f0d3a00ac3ab856f09ce03a432c438388b2010c0228c55010618a4401838308e2314c444856718ae0c9443081d70fea139c3a383e50d861aec6128bd10a7202ac2998a7088b3010c0228c55010631647b3888512ed0e0e1c1845888e318042384383900630ec021860908e2314c2b3884106f20e0c62382db1869159e021804518aa) (ReplayFast.packedGroup 6 0x2f607680bc93bf0b443c449bb987614923b2c3090a9514d60768439835a02da18cc4670896044c724868d0936008c2b8843912aa256c4f089b3125a2714723854b11fe1f6c3e487c510b637b2089c44b089a1e440898319003e14d401a83090af605ac0a689131366236450089608a6b112c2268791063203ac08989bb089e133c233876502ca0c0429a824504ae11f41898ae88a6b112c227844d09de13a436489bb02260c643c880eb0eca059418084cf08ce277c29a8ae9803e109c2b6849d086225544ab895913c2278c4e8892d12da23a417082e50a460b9c175832d0c6620dc20486ce93bf112c227844d09de13a436489bb02261d940b28917090e14d60af86970a69245e123825906251f8e34b87e28ecb0c6408989bb089a112c3c884cf08ce277c48b8765048a386a3b2c44d0d9226ec34b8467099e112c3c881130632277c48b8fad01d613a427784870d0a1d943c5878d036e17d441a84bb08e21cec3b48e83109a2bc457485931485277e0d5801f00aa03ac36481bf13be18cc0b78189092e07f448f892113a226cc482897111d604cc294807505d61d541388c58922f112c2268791063203ac0898307122e014423e856d1541245e4dd86c9089a1a5c183844b0f220c6408984e909de113c21481630a6b004c3f180f4885303ac2b6848704aa04545504319822626ec226869708961e442338319006a0c242bd816b029a245c487894d13c6260c49782e105ca0b9c175832d106e0a4c1c78e8b032e1f7c7844319822626ec364844d0d2e13a4277844f08960c64214830d0a6a3ec4126804f00a211f40af856d003203d42608fa51f7e02543b482930c0618c417582f7199d3ec629a811313761b2422684e909de113c2258c471eff1a5c24386c11f4a3f02793c83708e114d62148319022626ec364844d0d2e13bc2258791099e119c7d683e507c206fc79388330c6603b40b7853500a228ea214c9bb0d92113427484ef0896113c7da815f089a112c364831902263eb462384870852386e12b8312863326ec364844d09d213bc225844f06311dc67558fbe8b63014451b43199f6a058a089c9bb0d92113434b84e909de112c3c8844f099e119c72484830902109c0118319093a03ac02a88d10ee20c04089830d061e277c2d8815f01ea20d452582e105ca0bac1968409051e066c7cc4a4b925e24cc4f189b312da23ac29280790eaa09c438745b1831201dc47288e713c2278c496896d05c20b9429182e705d60cb431b883708160a3c1c441138602133c34b8427093a008c07588d11496044c0af801901ea25442d8411381d612740d881130312299452286070635292e07586970d0a1e2c3c68765036e17d432885c9064a1f9c3d68313109a075c120811515362ba40968a428ecb03ac089818903b21d940c0817512a2292a3b8c7910d923924213849d004603ac46884670ee205944efc05501d606ac0df818900ee239447389e113c623c44b680bb0a4a148c14b87550c6e216c3a5477182c21a5c1838e1f0032047407a895103b216c61728651125e24cc2e489e3136627344ad8e1b0a710c662418e4913761b24226869709d213bc2258791089e3edc7bf83190d0a1b2418485b11f7e0c5434b878b0f1a17d47e280590b621b247e1801b01da06b40b48a2d0232021c4ef45b18a7e1dc414385b086333ec418ac31504860c627bfc9bb089a3edc1848481090613a4277844b0f22113c7de8fb10d921a5c7bf86851f723f0c7e2c18312cd3f0e02c8191067e06127bfc1ad1efd3ee63c6878b0d2e1b242fa8fb9106a3e943f687c10e761cfc19383f09f631a5c36486851f6206044b34fb18f1a1e2c0ea8fb09f7b1b2434b830903661904755805b04da09ac3c5878d1f7e0cf43a3873f0c762fb4387884d10593ede240848313761b24226869709d213bc2258791089e133c2338fb71f7a0c34187828b1e4e3efc7e0c15f01eb047408f80f50d093efe34b883509821c52793c30d061e0a2c18086c907ca0f840df8f4d106603b43aa876d0c6e385429480291e4e08b27dec6c91f7a057c7dac6971f693ef618086c90d2e1a143c5878d1f7a06dc7d84fbd8356133c07681d90eca06044a882e5125e278c47980bb052e3aea7dbc9bb089a3eda7ddc6970d093ee634b86c90f1617d441a84c11f4a1c5439f823705153ede364869709d213bc70f8fb5823a047c342878b0bea20d42608fb39d561c527d8c5f5106a13040cc86510c153ebe09586849f5b091c12c86c106263d327d5c8370e1d234602a80350612258446888cd11b2278c4f089b311e6239449980b900f20b9414b8271065a09a27d4cfa7090e10a412b83169f4f091c12c83169f4b20d426084709f330b9c1c34e7b865a259a4ddc44b089a1e442278e7b1c9211f423d8f990ade1f7476d86c908ce0bbc623801f10e63e94180890b13d224d449b89bb0812261c4a68909139204e43d1816b102e0c3c18681bf051e0864741870e9f4b184c1848fa38af63e860b58b3e9f3339ec72487dd1db63e642b7830705de27a44858285125e24dc4f1894d139a272447f87a30cd6205c3e7884d1d153e7e0db85f49f3b125c7cdc18700ed3b561838035036615ec05b8ed5029d3e6673d8c469f2f104432d88ca9f2b216c1f74f878d860c943fc4f83852e016c1354f81831201da7a6c3e507c2)))) (q (q (q (ReplayFast.packedGroup 6 0xf8400980191d021204227844b099e03b46dc86971c2613d43148eab02ca18746e087e7105a31dc46086fd0ef2046404b4c778fce31da709c4910916384a740c4cf0c5606fc27a80ed0922122c6dc86971c273aac04b871105ae04621f0c03b0226113c22583e1093a057c075862b039206fc27a8189022e176c24581a1149d0f86227844b07c2057a6e0c75b0c6e212c703855315ed36e621386a50d8e1d6424d868d0a4a3a0433b4c77905a23141e183cb1d750f8601d8113089e112c31584f50922058c1eb83e11d7521be17b82928077008c21381130d4a133c2338851060e265c437856d007600644a882e5125e24cc4f189b3135a256c21a84310cda12744c68732807731dc18c8113089a113c22584670076091412b831302c531de437856d099e044c4288997060e008c213844f0896119c63b815f00322544172892f1266278c4d989ad12b63a9c21a4c778ada21443158c7709ea12742f7848b10d636e263bc56d099e21444cb83070c56174427a85ef092221ac68988f10d6521be267811310a2265c18383190d4a1134227844b08ce120c43784eb09e200ec00c811d12a20b94497893313c626cc4d689cd12b61f3c32087d90f1604ac43588350ee214e433687290eaa1d6c32788c08ee32cac3b84997884e1a94363868d1eda246633b88d9935e08a64e889968077057c1838851099e174406c801b007600bc73482290d0609aa01dc3070076384c4d789d112620b94196832f0506099a437c8510536246400c811d10de175c2f185e50c5618a40b088f11b82254463b834311b1370624d84c3191121be14d830710a213d42f78491091621ac43788f11912126c135849d1d5521be0b28d010356126c43783c105ca24de790894692330a6c428815f1c3e18ac2e884f50bde122c43588f11912006c24d849d1c3923c61178f43057521ce2ff831a8f4703b431984f50bb61244245866115e61d643ad85bd905a11c2237c11715990c6608986a5099e119c18c8e490fba15bc1778a0108de0c341808f871232242c497893713c625344b689cd12f627243e785bd11fe1e8c424884b0d0e205c20888c5118618bc3aa85210c27125c224446f82260c6472487dd1402113c225861308dd1e664e189ae8c27044c18c8e490fba2804227844b099e119c3cc80190c260bbc2b7863302de16f4076887312f225fc4bd80010006007c4f089b313c624b447889711206270417180b90a5204dc3d1832d069e0a5c3ac829304cd28063528851060e263e3e789619e36242a18cc467131e0c6246ccb2b08530a1413543198226112c26784671ed61a3c21386a50ae20bbc011854b086a2004183895512b61f1478489e11366387c4d5892d120e006478282e302760cb4595818903163b9a089c113063205ac2bd844b089a1e4401a8309029a244c48789b313c6236449782e5065a3e8c18a8a0112ce007c4b0438f832617d2089cfc10632044c27484ef089611343c8844f099e119c21483011f8611f434e8fcb1f8a127c07580551f9e06fc36a82b11c423f6c2d78fdd071e20bc30086051b813f7677a852510b61d543a54fdb9c420ac436a8fc702560cfc0328fd982f206127e2c44f09de13a47e08467089611343c88113063210a41808fc31f893f5e095805900353f2e3c883011f861a7427484ef099e38847e280eb00aa3f3c7eb8fc71f9604aa7ebc05501d6127c36a869d060216bc7eb85ff0c0a0e3c77a85250eaa3f643e08f3d06420bdc11f83129fb30c941898241045e04543a588a704450e3e00f896b12da27844f1892d11ce0b94170807900fe0cb41738271071d3f5e075849f0f163f5c32a875f03ae21346e48e8315a53f5e305882f1b831f7c6e045af803e061c0cd807705d616ba6e0c7ab105e18c46e04fcb836e057a7e1c4cf084e15b424d868d004610d44aa895712b227844f189d1125a25b447482e505c227c477a832d05ce0bac41884170716061c0cb80eb167b015403b44299f820c6408984e909de112c2268791089e133c23384290d3a3f2c24f80eb00aa2cf47e781bf02ce004c7e387b5089218147ea88e713c625b477a8fc29fab007c03c807f04e20cd4204838c9fa71f643ef885b1fa310444624fcf803e127c0c489f100ee3f364b68ba793c6239a59ec69d060e1b540b1801301ea1ed422485ff174e343c68685991679343e2c685a5167d2e9e5d38d0f024e2d027e5c69d1f6e3f1c0b14fc985d620c27e3c11d023e03d436885f49f8b3edc34e86d501ea27727dbc02b0d3a12f422444298632044c274844b089a1e442678467084e15b424d868d004610d44aa895713c2278c496896d13e23bd47e183071f6e03ac21484c700a22a727e1c1bf05620e0a7dbc3071f6d3f0618c81130896113c233868b0ade1f7447f89bf138227844f1892d12f6242c1808309060e184c2dec63302de16f27dec60709913d5e319816d0cc22dda4f8c63313e10e0e42d83828633044c225844d0f22133c2338e49084e126c3468319004610cc4ab895913c627444b688e91eae03ac02a807700fe149429181890eaa1d7c3178fb98fce3cf27dbc6d51f593ed636a8fb186123eb27abc4670226392424d868d084e008c219895513c224b436a8fad060e0ac44b38f571ce53eb602d82e105ca0bac1968ee69e1306fc0b04c3b831607ea574c67d0f81) (ReplayFast.packedGroup 6 0x26d44e88987139e25cc3eb87cf0b2e14821ffc24d068a127c0898759013e13ac18c803b0d3a11f472486a5089e112c26784670c6603bc4f8896b13c226ac7828851039a0ffc264843d0f6a17fc0c48a570dba2f121a2c113049a1d64363809f00763924352844f099e119c02b8345037a3c3406d82970e5a26bc4da89d1130e273c4988973055e00ac3528851060e1f5c3e785970a42125c04a8e5d032d0d1618c803b1f6e027c02b8113049a1d64278847b1c92113c3198661068a07340b786df01b60a8c36d46df8eb203e436dc78317010d1601d8e49013e13c418c8fb70cc218cc0158113049a1d6423d86a5099e119c42883071eda26bc4da89d1130e273c4b987d70f9e27c4294859f092e27bc36d8b80849b027c27884eb063200ec7248113089a113c225824d02ca0d142ccc1bd02bd159e09585690d0a1b2c2b34545837a00440168e1501fa0a8c06d4345868a07340af41658d3a004c08f87e302c90d1618388510d4a007c0b781891c7e2544172892f126a278c4c389cd12121f5c3e785910269093634e802b1139059608e8ea701e9027e01d831902261a94227844b099e119c0b2861d0c5618a404f83450eb209340758055093e14944b5896d003e27844f189ab11ce3c1403b807f109621440c388311fa9093608984cf0896113c18c803b02ca18743158629013e0d143ac847b1c9209342a286bd08223bbc46488310f660bac6688cd90b1a335a2a2c77f0f06104463b434588fa39242338c4701d60154126801f05161d5474183ff092e14944b689e311ce01dc0c3818f0812087a145c6bd105a1044777409f82ca18742f385e30bae00ec72481130d4a112c26784670c6603b404f86c70eb214a44b589e1135624b4782872d10a20a5c1458117093e1324566428b9ce60bac0c581a305c21f2c5df409f8076059430e8e490c66179c2eb828b022600ec23d81650c3a03b43148dc1063220b4724863308fa12fc0b78eab08021de404f8a3a82cb044c01d8e4906321a7427a848b068a0594227844b037e0ffe34e815f002611221a2c4f50916176c2f886330cc2316c145c0ed0312045c0d08a5682cb00ec08984f5092217bc72486a5099e119c428830710d605947b689af136a27444c389cf126225cc3e787d71f5a165c075849f0a4505962458491063200ec34e847d02260594075828b1d063a84388428b85360c1c4288aa711e22a3a126c29b10a205844788ca3166a166464f416589160d1401dc31902261134227844b099e119c011803b02ca13ac2788e810516151412683ff090e014415786de87ff15b4011842708ce1274218895713c625b434b8113099e1b0c360886f0c5e14843ad882d0caa0c6c389424d899e112c227844d063200ec0b284eb09e2119c08980231d020a2c2a2856d039a015c78680db0dfe093412b815f02c20ffc1ea819705d60a1c52546ff889a113c225895887ff1a5c00983ff012a130437f80f492b3057c0b0811d023e0f2c7bf82190d9606642fa486f8d62104441688ca8d631d6c3ef86311c0515162b68023084e119c3198545093a03bc3b184308a8b05bc31981cd00ae1514027805101b605841e581eb0cc2180c35845458d2e121c12782590d861b040af811d023e3dfc34186cb0bea20d426087b910de1002145c46700463a0434b81cd090612044ac849d05163c24186830f02be047408f89970b8a19442a24997932e16c2753c6cb0be9265e0af811f023a00643ad884b08e6265c36588610bea2e2c6e486071be6049c5e4499790961a5c34285c90f163a9c3d688610e1e265c66d428b81de0a2c02982af1656036c13582cf023525660e6805712b23c2478686df07960f541f18e910cb60a1c3ad884b08e6350a740c4270d4a1b1c24d868d1e5219da4acc1cd0d2e25642e2815f023a3374416864f1b7304ac73e4cdd8d2e015c3328473106a130438949598d2e015c0e683e10b631f9c2e443e18eb618dc42584731c0e2184365880b0d09059601d8023084e0c6408984cf08ce05942b683e10b6212740758055086236e44ab895913c627444b688e90a4a01dc03c875b030e063c1388411105a2e8e19a838c8b6300ec089831902ca0f840df844f0896119c2d88487009e01440af816100320c047e18ba309ea187431482210822190c35e4ba39d561bf2525c2f7197516c608983e10d861b042d8861d0c521af43d1c41111911af63ad86311e6516c6360856d0226113427a85ef0922122c2d88759093636ca2d8c6c10d863eec35e8471052620b43d782eb0fbe212c4308cdc87c315b40b780ed0b6203b40b78633090e095436081190f46187451d41658076008c18c8113089a112c2678467090612041f0811d02ca127407580551b720a2c7848301061a0c3c5d184f50bae187418d8b2b0d2e1a147538a4a97471a5c26785db0922122c3428a4b106e1ebc17581a7031e2e8a525ca4b0e2a0b844cbc2eb051d0a2e24e8023031201dc47389e312da259429187e70c5e17220b2c3e10032004c240848300760c64089844d0896133c2338e8102ca3c24186830f0516265c6dc884b01ce196c7a1c41104410a2e14586fd09ea384e30e862916561a5c3428ea70e1e384c3f38fd09d4f1eac2e44e138c861e1c63bc10704411bf634b84910916025c3888715020e1e1c416416588ce044c18c803b0906)) (q (ReplayFast.packedGroup 6 0x3db2496c2eb031e04ea484c75b0c6237d2437c849118920be43787ce8a6f20b43f388c0889b20b4460402f805e14b429b84e1089a11dc347847f0ad61f7421386a5105e1b1c33b899313c226fc47f482f88ee1a3c23f856b0fba109c48489c51366256c41749098f4a0bb4629482f804638ea226c02f08ee138423f84df0a6e14b42268467084e1a9441786c711ef1a3433b899b130e257472d482f8ada2cac32084710f1620b441b87af109621841758cd4902b00ac00d47458bae13d236dc49b0e8a392a227c2c90229112e4e889cf0f9d0d2e71f8b2b053e09ec135428b90ae20520b8c56f02d616e2089c9e1139500ee78f89b0805f044c35284cf08ce00ec184802f0d8e1d640c18e49051600d41a5849f01d6015436d88d10a4a26ec4b581ab13c226ac4968f050dbe1cb4172884908220a5c0b8434b851600ec2338113005e113c1a584f503060ecc4ee434b822600ec233802f030600ac22785f10bd2124c090801a851700ec2338113061200bc0c18e490af611ec36386a5089e112c267828b093e1b6c157834b1d3a274c4e689b313c626c44b8892f1e0a1b7c4f882e5109210440e081708697133c3528759093e1b6c15784f109d615ec184882f03820d2c20488f70992181c2ff821f01ce03f4292878312d637ac6fa89e10b46272c3e948f782d62d621a5c49f0eb238fc06d80e701fa14943c1896b1b7a27842648605125a0d2c6fe482f8612060c34e857b0d8e1a942678f5713e225ac4f089ab139624b436f87d305c220bc3ec83ad85ce1f02145c03b08ce044c184802f030639242bd87590d8e1a9422784cf00ae0a2c3ee8e9d13a627544d9898713622604782872d0676214414b8f0d07590a2e2338113007600bc0c1802b00ae13c4724857b089e112c7db8f571e1a0a2c0cb88f18506024a473c40904310a2e18481cb10a20c541978d1b013e337a0c1c0231d0100be01d830902261a94226844b099e060c017803501d601542b38e4908fa11ec2bd828b1d3a274c4e689b313c623dc49780b905c20b9414b82ed065a16665958353850a09a2145c4cf061203ac46880551daa15ec1a988370812166427a861d0c5618a41458e830441166634b80eb0922122c38a816b1d4228e21a9c0eb0c82166430e862905163a0c5758631105a10444628aef156a1eb41a98a928b3303ac27a85f10bb616640c781a71d422952468c1ad02da2c9a2b3c0eb084e12740108b2b11a1056671f8950805f00ec1848159005e39242bd81130d4a0ffe4b08e9c867718cc0b685ba82b300ec0178e490af613c41848113089a112c0ac8851062a346c320878b10d50566225844d005e159c01d830909e239242bd81591db611ec275818302261a9422781c107fe20dc19d84bb0336227430586830caa11cc238433b807600bc724818309d613c42258309089a044c1ff85670d4a20dc2bd8edb06122274341812b06761f8e157826e8acf3b6c27884eb0032004402f87e30acd23262048193066e0e2a2fdc5fb05c1227673e87bf0fb20b9c3e9886f9e360b821ffcb2b0c8238fc157826f065a0cfc172812b126a1f8c4c3801d121205ac1a2c2eb031e04ca0acc63302da3d5c5bb87e30c063964587402f830600ec184844d08961274017857b1f5233e418d85ff1a1a343c68a402f83061274278803b0612044c226844f099e119c2418345005e214418a8e690f161e344358d010636181c2ef8d1317560484097898902b232e2017c44d0076060c1a28483089e00ba1f0c7e71cf90c663aa8f9685031fb417987c0805f2cac3208e3f049a0abc3c6828104de00bc19f8121131109361578b2b1c81060e623803b0612113422583ff0632015c089803b049a113c0c18f0d03970704624418389020c6427884eb022600ec1268309089a133c233854b0d2e008c0b486ff106e0a4c0c1801307c21f9c0e5886f1f7e3eba437c6971dc1072e02b81cb032a1dfe19b818487c30a4c3ad863710960f8424b8e97052e38721f0c84b106e05a434b830918b21c543c386cb0482094443083171689060e01d830908ce113c089824d063213ac278802302d21bfc149854b106e1a5c1f087e708161dfc2608e7d02563f5c0c1819507191dfe14988370d2e3b8438a43e18d2e120402b84f109d6044c226844f0efe0f842e28cdc8eff0a4c02b81cb019a024c0ce812b0c811bfe175818b05c21bf67bd81328dbf1a943ad86dd90961ca218cc03b06121134225831907ff15ec7d48fa08633044c01d8eab049a1134225848309020c641a283ff1c26166634b84f51c4617bc248848b0e221c54342882d106e1ebc425878710c20bac1658c6c87ff1a5c184862b0ba213d42f7849109163aac38887150dfa20b47bc884b0f0e2184120825105960c5c63743458612184218cc309035a03b45958eab00b609b413583db07aa0a7408c8a62849b0c2435284cf10a226345958eab00b6254413682e5125e278c4d689cd128a19c43eb87cf07820eec3aa875b0af61f640d981af07ea196c27888c9013f203c435403b82261a94227844b099e119c18c803b1c9211f423d809f09d609343ac8345093e0ffc0de86db055e1b7473384c90c0a17fc2cc801901b6039c07e85250f0625ac4b689e113c626ac4738f0500fe212442584091ddd1b760de80130a8a059a36dc7590d4a21441838f6d135e) (ReplayFast.packedGroup 6 0xd48304e2980aa0634714500b8fbe402a3f1ce3f066a1f8a845c7570e55422640b8f651061238601a88e0a10f12742185085852e0fba841c32d0715420601e8460930f207c1768e3f056641947448ef9065e03940de83f706c624e44678986a0ff1fc412e4f1d9e3a24ca83ec9a513a541ee4048844a07f0154074903e9f871b5413b8fc2a0f3109c36a907720ce244c4878eb505ca0cb4136828300aa00842f05077866a403a83ac5750b9941ce19a840b07d941c633d826c80d3127c3ac88190f0a378c0348da8a0df178c2644fdb89723f6a836c2b11fed41ae19a82b104d1416e0d9905aa0d315d44cc506783660c140a74ed5909e3b52832ce891c7e0abc831c1cd01c941867cb905f91ba24d282ec8cd11c9416e0a78eb705c9416614b829b104f0cd4134428b904e0a2a7ccc2e505c20cb47cc50578fc2270282ac67b088d06160dd8184a0a712cc222428b86720a2a828c8e112be10da827c16d0291413621380210019412e15c80e49fc719e47f1504990b61d3a823c7550de541162ba8162a087039c08481ad016941062ba85caa07f06c405a503d8eaa406281dc57512b11dfe0e4877ea033039c07490189a1f1f6c6875039853e039281bc65d0ab91df6087865d0efa157281ac2d104d540ce47789d6a063104410f502f9dca2392816c945078140ae0d680e9016940a624b8442a04f1a2c40c87570de5409614b826ea04706ac10e50219e761d3442482970781407e73887b6a03b06bc1fd83bea0370acc3a950198cb2157280bcb2b00ce40562538494a02717cc420501191de257a1aec68f004210dc4af84d711de27143d2879f06b60d7403e500f8daa0ac4137500d92a62732796c68f086e3cb43d3500b90961f32804c9431391401e7448988928309c403a436786ce23b44a050058cae400e738855ca003390c136832d07753ffe76d84b108893ff67a285b89ff70acc3a64ff9939a1f327fbc85b1db21d3a7facf25134d3fce40f879e9fe326144fc41db821219642ab41d383b6179c0e94fef8daa3b9e02d8ee69fdb08a44d14feb93461bd27f4c4d7138a3d7a7f3c4d308d2363a22dc65d08b53f9674d858308bd3f8e33d87529fc31b243b4885b1e753f7e02b80dc9fbb125c5314fdb9ce23f5632b85549fa30ae407048478cae173a41fc8470bba20fa73fc85b1cfd3f3e2558edf0cf611127e5c2c905753f162ba857b1d36117a7e1c2a104d51a6625f86989f830acc3aa874c9f0303bc7c04fbf965609b27d7c1bd02c126c602a80e9136110e602a80e908713ea607481d9036229924e0c2ed13813e8e5958e3f0fc53e8679288d49f2f0c241704f7f85de23fc2cf81389efb39747be4f5f903e1e9a751c9bf13361002742c2871d45279e363873293cb061c0cb89e382d204d24f0c68f004615c421a895f11c60bbc742854a93a30a5c35949cf830204f24e0c81b0f4126f64d286f4936719dc499499990a226624d8c1b1016d266e40b87a693330c2c3eb4987860e31524a6c07500ee09c424b8710929725344a54943929a250a492c94d1249248e4c389228cef26cc33b45e1936617824c2c9b3136100364e8800c92fb27444be490593a224124abc9d1139d174e4f185d292a7278c4e0493b93c6255a495c9e31275240e4f18902919b2784466491b92a6246a11ec9bd047924a64f389e4924f279c4954677933219da46ac99b0ced17564c285d4847b24a411e4225924e0892006c8d500192336466800c8d67016c59586b29eaf3a6c799c463005e11925ccc67d17311516007854498ef018c63b48d181d223426bdcd7b11951f5635287d483d707ac1104e31893638c223ac69708e91b7635286dc94c709cc531472f89a61cba398c68b0e613ae60158eb88dd718b43754f078a023d7a76bc4271e0d3b0e0158ec29c8b0a6c76b4b3b967600aa21ac427086910c621384308867109c2194437884e10da217c427085d31362348e4488f33a6c23c4b918daa2e42021c04318991e4679887909e5320c43dd4f27855a0a8412e4f1f8bae13222dec7690b7911d641b8474889b1da422645bd8d9216f272dc2eb1cb60b8278cc06504dd3b86152825c9af735dc6b888891af53b561fc83ba9d531b043c44ea78d923c9a74bc6c30ff53a36424887d10f139a61838fac9cbb0cbc73d4e5b85c60c1c73d4e418d1a126c78c4e2981d201d2711c28705c5387602d826c9c27207437d4dc18032057268ac80910850b7617382dc9a2718144214d0f909a1f3a66fc81d0ebe1bda66ec829106a17d266ac7d70fa6212442687d90ed2196c2264c538daa314a668ce1502b932e671f82b3085131de02f8fae98db24cc475c9b311d5316e077807a98a70acc1374c498fce20c473e4bab8daa0acc77b4b998d023f1c7eb4b458d5a08da593c63317311b7636387570db91f563ef884b0fa92bbe41887b894c709c402d809694ab1d5c3944a4b96563aac38849f1830e0252470c8e1001926864f189a0845308a433b47138d2e20b4386868308021c4c3df87e9135527be155825c93973aac12649bb837a108c0e649ab844e0bda4cbc56d00463aa24c9cb2b1c7e0abc7464981865e0c1416e49738316397a38cc6970e3125c6117831291b3212c363868d0eae19dc46c872892bb176c32f495b844618cc0b780ef1475256618087d292631f643e7492f9c52))) (q (q (ReplayFast.packedGroup 6 0x41fe34c8edb220e440c2b784470882003c013802d092e3f941a58b2b20fe31b2890c1332242240283fc56f1c7e0a240c78e5705e2456c83f881b0f26196c2e78e4d10a20c2c3f787f10f9e09744e982ab11d6037c073807aa0ff38fc1b4836b065a0fe4137865b0556173c3f7907ea2b724e4834c113007a117c7269068a20f31b41388e3f1656441a8acc1a9034d44864678980a2070a2434c8e3f031e007c8908c6d9cae0704881828922aa063c72b81c105e20abc7d180e121c20cb40738e2518da0b8a8abc2af21c14556138824c8f6344b43d851538c06068a8a8c95f11c604ea8a7c273005638bc2598a62a297037c013811aa1d3203c31d4e57a2963a24144818b05e2393c840845f1fca39342ba856f0fba05bc09b8901120617e4089897b138e402c2db87a51cae18cc345868f21d145363aa875f2091452e14482f1007a117c2ba914982d23e5c18489350dfe2454000814ca1171b1c427908a9d8315742ab87551d81451e3ec85cca023404421b51458bd6075a80ac6cd00c64052434c8690bca218a80eced3128e4072146c28d04b92eae02b8baaa1e306ac0d78e8901b9400614f827704d500ee721900100761caa85dc61f10cd427601190f0851342ec1838e4d0512109c727803d08be21442ba87d713a6273475a912f1c7e42744a85143919e0b8a8a0c2ef0ae21a3c011813b120e135c21b84a31c7e448289fc84d227b1f7c3e8513b822625e289cce89037a42ca89bc8310f8144d601584bd088544ce0c4801f02de15bc09a5131892e1102897c30705c9316e0c48061093e316a896c32d18a738fc629503b82be40ec0ae512b92f6240c09a51299c7e0acc0725127860a3e3c892ceb71215448e128811aa2430bbc4a88f7b82763dec171511f8eaa1d5c81b511d860e446e848890aa22f1a74220507da19641f43985113826a0c1c889510f850a2cac38a51018c06198285ac02b2201414e01590529cdb17d419e86d704dd141676d90be85130a242828e6d214f38fc7194e6d851200f428281bd08be16142c38fe50aea420435486810cfe19e472790bb10a2393485386c70eb238fc0728307052e39b47c450a7a14e395471f82850e2a09b425d84a90679429e85e90a698931e1c12887fa8a0b03ec8878289007a117c2ba90810d0219fc33c8e4d1c9e42ec3ac8505216a446488b8c48a233125c24f802b0889445e363868b1332274c4c289a51f121bd41388e42a16b05ac3ac86c71c7e266418589d313aa261448a8f8902960a5c5e3c1ab01c91416727875921760c2c01e845f0aea420435486af0d0219e44288785216a16044348bc71bca368c2828afca21f420433f8e4f217638fc142910784da0cb484f50bd8fb6280285bce3f01b92f1e3ad90bb0616214407e87871a5237946d183110a02104c19083251c0e35e466d8b8b042604945e350b58eb605ac31890b50fa90a2601e845f0aea420435486810cf2393c85d88511c9a441c7f2816f051242f485b910f222b015c06b815301b942f633c86810aea441c7f2816f0d52214434c90ad003e062472a90e90c6642f488a4289a176393c72690810cf21a0401e845f0aea441c7f2816f0d52214414490b7222e035c71780f902aa1d643c183071685445e0b78575221f007c0c48851221e443488ac3071e6e444e3eb911182262402887c831221b1f745005109920a3cda85ec7dd217942de0b786350eae42da144c03d08be42ec7278e4d210219e43408575220e1aa433f8699215a39548749109221a054c060801b004e0a22886c03d221738fc07251098d320b2408d804d0ec1441e0d781690616052c48a89d5133144160e09103807a42ca880c4b3088543fe2b28120a1fb1f7472b50fb8d0219fc14550f98056111a79fc38d070e205c41882e70d161e9c79f86f0a1ef12e47388400a1eb0c2444e50f38eb203bc78150f1893a3e02877c27100f943b634086790ada15c41f050eb919a239403c50038cba03fc80150db803e436c03b428982360a2416b870ea1d319fc33c8e7109621c32873c5f5095e1112872ce3f20ed438e34e8446a1c3003c00880e4a1bf0abc73950dd8d161bc2781c68d09463c0c37a50db826a436648288e8a1af1a1c3468446a1ab1a1c22350d3801e004406e50d1850a0932867c3091f31389671290cd892e127422250cb8fb61f32864c30105ce0b82863c3011e11431671980111ffd430e1d68132a1831a5c73e4f379e6e04ca85fc4b1088142f677d856f13aa237c2db50bba10219fc3f150b98022111a85bd00b216b1f7c4ea811311be27cc2db88910ade205c2c550b380ae3c3406e5083830e420a858c7550e1d42be0098446a15b15d442586a521523f9418487d7139a3ad448590ab906e2272854c6a50c6a1f7c0b7900b13aa237c2db856f214f20dc2c54fd183823f4277fceff0de94106820814ea14b1804421441f883e094421050a38d8e1a3424d87591c5a0d7c37a50a18dae17d284fc851060e3934172803d1d6a117c4e685750fad427634686c70ced416e01a905aa0371b5480d509b8d921da479d50999d36425e79884609fb3104410e41c980ca072419f8fd8a12b070407050939c7e0abc072826f04d6037c0e0832d04e2039c0c682e518db31b403d48478fce211a848cf1b0fad198e30f8662a09f06ac82781c0a11f1fec192815ca11b) (ReplayFast.packedGroup 6 0x33dc679850d1a0d2e961848ba49e1705a40d68b1c9d27039c0118427006a0154560c49d031e250e82e807683770a2401184270076134c01a8fbf128627441498f0b01da10240cb8e93013212b4260808f037507160298ac0837700ec22f8219038a06ec2fa857d200715b47f34fbf8512008c213803b09a600d4073894313a20a4c785cac100a61ec2560c3351f7d250e144803b09a6159a2cccb2b20b10a2601d84d3006a1a6400f805501d60a240c7859913fa003447488f500ee01d405c8e2504e22cac7bc45998d32063c00f8edb007600d44a190b90b31250e01d8f0b1d41166634c80eb00aa134c2cc88e51dca02e414b8b2b04d5166634c80eb00aa3b6c03b84971c4a009c5958e830e210a2601d869901d6015400f84d3006a0a244fe800d11ea02e419a82970b310a2601d8699022e10241448187050a3b6c85c803b01d601542698035038e02e447a8f21219d0a2601d803505111ec605c800d11e90a2601d8699003e03ac142805509a60a2400a801108c2389433f807711ca3b9482c80b8851300ec34c80eb00aa007c76d84d3038e02e44798ba700ee125c712800f004e1184741867f0e21071e14b833504cd00ee7278289038e063c0c5913901f61ec414481c7031e062c786913900ae00ea3d8c289038e063c0c5910483f73a2415c9062838f393c0fd87b1038e0dac80a8023200644e45608fe510a23f144a141c78f6207ec89c90031d12015c1b581c701be0a5c83f8ffe838f0dac3d881fb227203e47ff81c70eb242047f286a908d205bc3c18b52a0ff071c3ac86c71fca3f147c484690ada26bc4be8b26a00707ec83243498f8e39020fdc1fb01f50d1e175912083f7400c3d8805703f600ee1b581c71f821d6456086c70512420401e8851061619fc06f80dd052e06ac1a48f8904e226dc01d894b068e0f027e0c49b0d3a44620fdd0030f620a247868fc107ee07ea801c7b120fe400c0e3849b1f81400e3d8900320ff38bc02b8289007a38e406e81c120d30bac8a450158d3a414a801c1c70d8e1ec402b82890eb23f0434690030dea268c482803d202a0abc06f50158046261c786500384e20abc135867f21013ffe34e90f89fa3189c2c44fc186d61a743d890f89c6715b421b47b19fa20a243d88fc11c7e38cc0e38fff119e3f4473082889fff0fdc13989391fd30bac19783609fa33f04832498185d626027e0c7b101f53be616782948f631ec47274c6d8c0e069a1a4c6c710a23e2418589ad136e26844a586f7077e0d241e047b18f62071c24f8289055e419422d807f11ca233c325c2eb1f2d116e07380ef2129071e727845b0512071c0c3818f1c5e12e472b41c788b60a246368e890c96015c71784b9227203742ab81c722a6395e75580988c9731b4744845b202a0dac34b8289003e38fc8328b2b1c660fdc72b8e71105a1ddc2388271092e12d477c90050aba0374878816f0c5e192c0e381ff0256442448f4ef981ce01ec47288cf20ca3986197912e9caf0a2422d8c6d1c7e38cc0cf9065069621441fb842110d22eca636c45b01f52c2e1758305130224dc76a445b88b6393a1f0c56d07c12b06351908083f7008c14480e71e1a05a40d781fb123e24144c34a63823601344c4445b8f62116a4a1c16f0ada444a22dd06508b60a241268fa3055e09c4755832d093a063c4a188e5120201ec73080e72129261e0b4897292870a2417591428837063c0cf80ef0236106c526445b8f62116a49fc02704b91ec6144832f213d116e34c836b0d2e38fc1a582af08b607048ab844688b7111c007914a86d7395c14482f116160dac011857108b644e43d880fa88b71a2c251845a8f630dac2b8802316161a2c14482f10936116e7f4843686d70a2472b87b101fe0dac7e8912d1616453c178845b1cee24e44678981130d0dae72b87b101fe2c2c1b580570056414c25986950ab2155c04b82d1127b1e0432e436b85122c2c40f86c70d161ec48a78e5701fe447c37989a91286267c79a82f1031e0dac14489a711da395c3d880ff16160704869902918d91ec65858289103e395c178893d00563c348828a631df244b449f83691cee0d8c0c383f50f6215bc56047b1927a0a24585802b14c61ec2560c65b044524fe1448b0b127a00ac5318ef90d16207c49f89a50886111c24b86790cf63f0437d4a638512395c585881f0d1624f488291390d8e1d645318ac10de5298e58587590d8e0a2472b881f0d1624f488291391e1a298c24b86f1158341a44cf493d96161a2c144881f1cae0bc400f818f093e09cc7ff912d06d224f449f890511d6269409d807f0df615bc073875f0a16196c5604fff8512395c585881f0d163ffc139849f031e0bc436387590df2267c4d48f3512860dae1b4836b072e3e227ffc273093e070463688ed134e1bec1578759229931b603f80e71ffd2c2e72b828905e231b407f900310362c2c011868f0ae241fc89c84b90aae19643f0816b0f5204e4862c8e3139141fe72b8c6d16160a240c780ff228207047ffc2af01c12c2e80180ff05121a6486284b11ffe063c2ab90d30cb2083c10481c102d60fe45854c6d9c9e41fc2b8868f004631b472b828905e2454478691391d56441c09d81870132125c21b906912a945462b8868f00460a24178849d031e454421b5107a0d2240283fd07f1c9d440e74481bd2251)) (q (ReplayFast.packedGroup 6 0x51c41d84a30d1a1b1c0dd855519e6196401d805500464064138807d11d223b43e389a7086e1bd42b887550eae3ee280cc03b0aaa20ec19a8147094633cc2048055004606ec01a8fbf00ee039c80c911f20ba118400a826d0db2132c838c6070c0a0e3282ec33509461b1c33f86a904da09a4033829d09961e04303860521da3cfa7dfc023084e417241dccf3081200ec2aa8055028e008c21381bb066a2cac80b828504da38f400a882b88c2117c33c85810afa20ac2fa883b096a1c52415c82b07123c0e173908c9da3008c03b8187071a0e1c40b883705ce15c47964cf38076051c0c480e919e61b1c25190550e422b041388f0299e700ec02a8147006a0a14560902b199b413447a4555807601540a38023006a05ac2b68fc5066a214c34684a3086e15544aa895f08123c4447788e3029239ac09c80ad030e0b9c03c8271070d214e7e2816b037600ec01a8b2b066a0a14136801508c219e480f83091da21f522aac055031203a486d4147837642d40a3849708861104007867908c1051e0a381bb0aaa214c00f818f04e600ec02a86c7006a3f5403e88e5174e23b479a89a71cbe111c016800f0076015423086a50dba19fc13f877d052a3de2429c03b10a6125c86948538076051c0c7855504e6015400f86c7037600d403e88e511d223b47888113120a269c4298ccd0cb2397c223800f1c720c240a780ad0b9e33cc3ec871d0fa1397e343869d103e1be2666c01f031e09cc02a807d11ca3b94363803501d240ac3908cf290a7063c00f816b1cbd051e0dd8335028e414c02d828320e10a2e33c867f088a0044137427f91e626b436388530075051e66681470076015400f83350aaa1b1c0dd803505163bfc2308eb3001e005421f84450cb219ec13f428b999a1a940a383350aaa06ec01d8497095e12947ea8fbf08ba0a2c2304fd580aa007c01a818901d23f5421c427f84de0a5c13f4ccd82d6051c6668461001e42e2666c16b028e00ec02a801f066a155436381bb006a19e433f86a30d5e1aa47e2843f088e0044013802d061209bc0a68297053a244c48a825d130a41fc4ea86dd0eaa3a7432e87e91e7910fe01a8ccd0871051e01d90d3007610fc02a801f006a125c875818902d206b4074807711ca3c441848146a1d706ec25284af092e00ec35283350aaa3efc76e845d05173acc0078015002e16042be81850bea1b5c223867d0d3a41f41454fbf8376196424b86a5066a155433f86af0d523efc0078011004e00b471c826f053a09742e787ed0fe241f6425907c887f00ec02a801f006a05ac8758497087e2b0405980af04e201e44728f111f8a0522875c03b21a7110c0078edd1dff19e4220443f82d600ec01a849720aa3bfc007843f1dba15ec34086a30612053448a89d51d3a1f54418889c9dff125c0b5803b00aa007c19a85550d8e06ec01a90cf088e1a1c33c867b0d3a3b7422e80150aea09b413890d300f2039c056911f1dfe0522869c16b11d22414850c2ef027106160c98184a0c74284342505580aa007c01a818901d240ac7ead02f00ed3c2e3aa87571fa9214e05c88530e59333647a8ed31edd214e073911e8aab06ec282428996560cd4429427f8076155c2aa80e70eaa0a220ddc1bb04fe1b1c666868d084e3c0617589b38d4a26cc7cb4e93806a01540758cf2999b06ec13f8ccd007630fc34684270eb21b1c26986a512321cb26c7c4690ada363a666c1bb04fe126c34680230eb21b1c01d84d3006a0154075828915822e96138884580f23c0437a427f83762e9474990631e160a5c82a827f005600ec269834105d63ffc40f884505fa333282ac02b20aa3aea867c56f21c542e6871856f16c1427e0158442a12b00ec138827900561d6436384d30cf21a8c3549119088a1cb43c18091135a2ef469e89a1069e1bda831cba50056016c785829720c542062be85f49e273dd40a44f0b9e26002c0dd8ba50076134c7854f1383762e940158e930076134c3ac86c705d6420422386a506121a1c789869ca10300ec01a907f12663e5a83fc9850bc219cc3965063a0aa09aa785c7590d8e1a9439689ad132a3ffa749cba5050600ec26980351d26000c5d28c3f1e1614d405c80e7032e00ac04784611f7f19e42234f0b83761d64363803b09a63abc4da86a50e593a4e5d28c3f005606ec7498053066a0a0c82a826c9d271d64363803b09a600d414480e701da341e0cb88f180b623c261fc2971ce52e960dd87590d8e00ec2698035003e0154075849f051233cc5d28c3f04e227f48754cf3803e09cc03f88e511da269c37a8ce78cde233261fc03b006a134c0dd86c70eb2007c02a80eb0512127c5d282711d4209dc03c825b11ca1e0c50d88cc974b071c82c801120a90a2605c87b11d5e19cc1444ac18076071c82c80150cfe1182144c9b50e5906ee01d828903762b04755803b09a60a240dd8ba51582274461f8ce700a6028459586b304da0f6c1ea830917c9339e01d828903762b040118427006a237449a8b2b1f6130fe0118427007600d454287b100a62cac13683d506122a7a560c023084e00d402a80eb15812e960dd82890046109c01d84d3006a039c74989d1174a14fc3d84ba58076134c14481bb1d2627440738023084e00d43d8805316561acc13683c507b60f547858cf3174a0c246738355187d33ce04582130612) (ReplayFast.packedGroup 6 0xbac143900b04ff3c6c17141ff9d563872085c4b90ada3f140738109031605bc0858e71149506ee0a38fe501e615b40118105014a3a6c230867f0cf23f14352803b031e06ec07380e90efe0bac09d9111201506ee0c780550d4a0bac09d8901120e044c475900b1ce22532085c7df0c6a0ff42db8205124a260a079c105014a051c74d84610cf23f947e2803b20a6007c02a818f217e09cc079807500fa38a40738497223e155c668865c81e704140a38e9b08c219e4829801f014a3f9447480f3120a06fc0b78972820b051c7f2803b200602940a38e9b08c219fc33c845f0b0e1614082810b00563f3c02d89dd088a047425e85f506823aec13682972129042e01d80eb028e3a6c2308679020a446401d84d3014a117c2c38fe5037601fc0df80f2820b00ec26980a5028e3a6c230867908be161c7f28699003e015407581bb031e06fc4f280f3814a063c00f81471d361a947f288e511d2044c48282eb026604ec86785a9002640ea052c1471d36118435486af0d0219e47f28fc50d4a07fc21380230ada0e3c05286c70d1a03cc46a867711c63c944e984372016125c251840b020a15642ab865d116a22e40b790a11cf904160848105021605bc09a8139030e0b9c17788310f720e443f4828c814b051c7f28e9b08c207fc1c786a904fe1ea43bf80a5097224f614984d48eff39c481b40a58efe00ec02a81471fca3a6c23086a903fe008c1c787a9037e109c33f8fc50d4a402c3ef89d30bc20cd405480a5050a30341368019211d1dfe0a38fe51d36118435481ff071e09fc3d481bf0ada19fc3bf87df066a0a141368019211e2b9a3d4c6810cf23f14854877e84ff051c7f28e9b08c2117c34081ff071e15b4354867f0cf23f14352803b01ce1dfc856900b0fbe1024084810d13a6273402a88eb12a60cd4142826d1da20064008849704fe1c541168817106e0b9c34787a88eff19e480f438f8ada3f9c01d41ff828e3a6c230845f0b0e16147f28fc50d4a00ec0ff877f19e62b040df911f071e402c668811312790e3e204865d21f6155c10f84af094a0e3a668c6c70d4a402c42589d3130a1cac05786dc927b051c56081bf081233cc01d8e9b08c219e43bf905300aa07fc354833519a2125c14585590aae0a7449e4cd191ca007c03b818704312b0601d81471d36118433c877f20a601543408fe51f8a1a940c480e902de2b04089900b22623342679c1471d36118433c877f0d5233cc223810d002600b413f4cf381ce00ec0a38e9b08c219e43bf905300aa1a047f28fc50d4a06240b78ac102260cd48058cd1092e11141458027053a0442668c01f00ee436c474856f120a20c479b4ac18312007c47289e5a26201da3bfc1ff0d8e051c74d84610cf2117c2c385851fca3f14352803b09a644643ac898b00563f3c61f84450e5a12f44d78957201643ec2fa811d00b206543bf498b81d61d6426986c70d4a007c02a81bb081206fc19a88471e6a3c1439688492109211e472896b00f201dc293852504e2061c31885a11e7d09fe0df810f19a107fe14281471d36118433f833504da00443b041bb81d6062408b863314a2440456c41479316051c0ff868d0d8e09fc21381bb13ca1a9456081090cb208ec2ab84970d1a008c4aa899f086e3b042b8881d108d2b06352898b028e07fc34686c70046109c11d8901130d27964c581ff0d8e09fc0a381bb007600d40b5856d1f8a2794084911f15823c440a48cf30162028456a4cf38d8e00ec4f28109223e33ca560c68d158209c472b4cf38d1a008c213803519e609c44668e578ada05ac34680231202267c7b98e6a99e7008c2138035119a2b062b68023120225547358437030e125c04c49e583163dbc7ba8e6a931706ec0a3827f03fe1a34560805300760a0c19a826d0cfe262c3638427006a117435285750612234c4878f6f029e10240cb86592045262e2b6803b1f8a1184007898b1ede065c084808e9317008c489890f09ae240c21b89e513152b0601d814703fe1a343638023084e00d446e86a511a907fe13f8147004606ec01d84b9158207fc029853f165609b419682eb228624044cb898703b52e9601d803502d63f14789899683ff12e401d89d10046109c01a88cd001a240448e88f5208615642ab8e710c5e2e9432c818b02d206b41fe81fe974b39ac0c38e56958309fc14981c504fe0a4c0dd84b9007627440a38023084e00d4466800d1202247447a9043066a155c04c862f030e065c4f28169035a15c409981ff106e0b9c1fa838884ff00ec0a38427004609fc02a885385d64232415c8cd12011556466891c84ff06ec01d81471056128c01a805510a61a343638023084e23342aa827104fd15564cf88e50076015403c903d0de909fe01d8035028e01542aa882b094606ec7ea86a50046109c56085d304fd214e3468023084e15b4828482b807601540a38023084e06ec5d2840910a60cd45959017050a09b471e8015105533360738220905720ac01d4ba58aaa00ec02a8147006a20ee66684388aab00ec02a8147004606ec2aa8cf30812196441d86c70d1a128c19a8fb91e16155c0738ba51e07128c02a8023084e00d47df8077030e3c0c1c34fb98076155441d8335028e128c0dd8cf30cb2102402a8023006a3ee40c3901904e23efc03c80e7044540661c6860509961234247826c9f73))))) (q (q (q (ReplayFast.packedGroup 6 0x154c57846eb8dd621a485983d91c963e8a816cdd71bb61e1c37582d70441405e3668041062e3a6a659c507111e355a321c02f0b861b0c24186428d3f15c46e74643a05a18dc34f87910c86212c3ad8b791bfe21a480b83cd1a2d1a7e34f864309a61d6c6eb469f86561fd431b86cd1e6200540208e9b206e0b5412e87890d3e1b24342831706121eb48258cb305d6102281bd03d206e0c2c1888d050a0e345a825cd0d167e097420e82f5025a32ca81bc3c9201d40b619587e7114e22cc45d902d206e410e798903d8daa3cea81bc4d31bae376c28f885115ae103c08c8410a05b00f43c88f330cf219fc357902d1b9e375c6ed8dd90eb221443ce870f081e331c113825ca05b14242838aed1bd637f46ff82d30f3a214412e8cd70816089c40f870ea0470c040d5813f02c12ad655a850903ee2d8a55ac63715ae28e428381f915da22ec55a5019823603bc51c8aeb03f22ad280bc30103823c2409f8c12a00b3b6c34250038eb21e0c6eb4fef9dc6006c24784c89fcf1a8c3528e209fb71f643e08fcf8fbe20c27dfc5750d993ee602b8b9a9efb276c4ee4b9b8056006c4edc0170056112433c909f005e11942b28e490d3a2e6c7bd8305188e00641778b0b0242276c0bb828301353dee01584490d3a19e43438b9b05de11e45858e470fba3dd646789bf0f493dce196832f1fdd3cfe51c8b6309fe2d62789c8510d4a0c1c3eb877f13a626147b64f0b9f6e3ae400b8f311f8e3b7e2c386cc8757242c17783ab05c53b7614d80ba9da300d48334ec3982e30142868bfa9d830cb47734c3b87ee30ea75cc6d31dbd217e42f85889c3b006400b904a973700ac70e800317353ac63458f7c8007000c6234e799caa399e20583889caf0c243e94e2388ee0292001c00308ee427a001c02b0006387672484428007000c00c8ba5005605ac5858e1c974b00ac2068ba50d2a111270ec75916dd363e0178fc099a32d745c0850d16a530360b58b66974b1b042064b5b8822085c3188ddc881b1e0c16882d7012d000e01580031ccd0c36186840d07e12bbe1758e2284cb0b9c5774003a13e3924001801704ca1b367988f3284cb000c3ee802b0d4a09940b78f090fba2c2c180890b119e26fc5d288fe84cb00ac5858c4705de1b1c34588ff137e271c11d85f9000a04e2001d09f00563924585800312f225ec467895304ca0bbc3ee88ff05c61a2c1434265981a427c72486a50aea00ac585800312f2044c80588cf1e6a11442c3802f08f611dc0aa81530032005c7db826502de18cc3308b6516b63b7427e80dd170203e43c186cd02c9099608e811f002e42cc2088ec319a20992001c587213e00bc7248477181a1a940aa81530aea119c08e811f002e3a6459390b308223b0c00189af1e42255c132884910ae3bec7db85f50db23b7a132c3ed07e20cb413282e305de3eda001ce99164e1044001865519a20fb41f88265868217d41328ede8007104410e8221030e06640cb80e705d633441f6800319e70cb47bd4cd19092215c7b685f50d9b1b3476f4003800600041f683f1065a0a5c75882e299170a5c3994c0d8b062e6e5cd89bf00561124343869d0ade1f7447f4bbb832e3ae25d2c68708912e6e00c88cf1cb641da585c56f1ccd29563638a5495cf12f425585f4958300f47994a5391163542498c6a52015156619087bc88bf1b2479d410b80aa39e2047c03b014a0a6c0ed808f1d363f9423086790d5e24c4560845f0d3212e4085856d0ab2322c3bd82ba88bf2b04498808f1d361184357867f08be161c7f281db0076029414d818f14a60aec62b8fcb0ef615742ac85ff096245642b68bba958324c40478e9b08c21abc33f867908be161c7f281db007602945608d8f0d312b0614d818f01d6294c15d8c571f960b2c528870f0c124562529c18f10a232545cd886b02f217740d349819cc20c1c8484931811e3a6c230867f0cf23f947e280a503b600ec42886a505360c1c88e82850fae20dc4e9870f130a1d54338408f814a00ec14d81b3011e21441858981065e238675a902c85bb243c75a8980811f00ec05281b3006a076c14d808f12260b7446d80bf00aa12e41828930811f00ec05281b3006a076c14d830b029e3e2c2ba845f002a238405f80bb00aa14fc0738197011d238642888db129225441e042dd836600d414d8913121e261446d8eb50e5e02fc05e8e55082e014c02a853f032e0e444a8830505b91ea60c780e9033e294a0edc0a50d4a076c3d48fe510a20c1c7308fc521211ea605286a503b60cbc3d4803b09a60a6c0d988e116162e947ed41db814a076c74d8fe510a20c1c2308fc5223a19e434090aa92e70a1438a41db8076134c052830511c212e44988c4b1f1605ac0ed4931921e3ad44858b2b08e923860528305007606cc01a87a90046109c269829b00aa413447085d311ea275c487903f016a312c0a780e702d615d480286590b9a213c49847a98076134c282477f92a20c1c848912e8b6f2cac14290588aaf2694483428d803e174a0ddc409037e051e0cb821881e7212439440a5828e3f94052810501e6109c011856d03761a341c7890112aa27cc21b849709460a34084911f0aae18bc32e881d10961f7c448428d82de0a321c7c6c70d4a08ea146c18b026906ee0a38fe501e604140528e9b08c219e47e286a5037612e408585591ce2) (ReplayFast.packedGroup 6 0x23ac4eb87d30d4a3f847288ee28d3f11f42c38451037e1b0c08e81550d3e069c832811504a20b241698e9707e2229410e469f823a1a740df91391ef63c2c34f8107097e12ac57387590f06134c07a880d16b60fb2321c2eb037e1f642fe863d0822229445c86550432190c180815d07da04740d3869f9ef6047434e84ab15ce204c07a464385c23d244eb87d30d4a40f231ec69d1e4517f60df84cd04420cac3fd45f78b0a079a266c1bf1e85131e2f185e90b11131626685db098d10162eb85e30985100e2d98f4508610c7614d84d317b1098e131801a85831a2c7f942bd80ce1252147c6f31fba1bc211cc6871db615ac3d242278ad63d1c76b41f9a20208220f3c02f03f200a4361822700a2121c0f386cd0f223cc474d8239114a22e481e423982d608e416b8e830f12311a11cc2390ebe2de211cc6c91e761d3430f80c70fe63e9432f41e78d8600a41138051090e07e411c81e70eb63a5c42582510f0e37fc30f88610bba197a0f3c0290d860144269803d1e661abc33f867903f222c445e88a51172079c6b58dff16fe38043ac87210e1e327c065816f182a084c8118bc31a360d64192828e83cf22e445e88b100a21b0c38e872710a237f46b48b79193a0a8c0658c132046079c68b8213064a3e1c1ea8bc104ba0d6417a838a84732d8c31e88b1114a22e46ed8dd70e3e1d6464682bd05923b6c799867f10a21c3425f8115055d089e0fc80290d86089c243825304ae00e43668f330cf219fc7aa87fb116222f445288b904722b5c5b18dd91aae376c18e81f5058210142fe8dce8473134c3cd85ff047235a46ff8aed16f207d442881c101ba42cc03184c4844f07e401486c308061bac11386cd1d361c8c321850b0bed190e38d80288bef1b3474d80150d561e4427f80ad01d603b42fb869f0c862de425f8ecd0f111c8e20186eb044e1b3474d81f9005222e439185f716f11c8e285871a844f1a7423e81f900521b0c26987231d2e22c445e88a51172089c11cc50b0e3a2bc2113c03d1e661a043df86af15da35a45bc8dfd1bfe37ac0fa85fd0e4e214411c8c9d05460d5c12e822718c51e6e386875915da13fc6de472384a21fa43c3875b10962bb46ff84ff1dfa36f2375c40303f218bc01486c30fb2119c37587f90fe60ca445888b90e4615bc2d947238d4a25e44bf81130f9a1c743918cd71bfa28843cd86768dd700a436686eb1d351c6e0b58a388dd705ac2b78b6a8d3f08240b58b1e8c8702541048c00880700a456b8b63080617dc0fc80290d8618f44588dd91b9e1e7466383290ff1100e5b181f900521b0c2fb863d116222f445288b91bb2355c6ed8dd710a21ffc18e81f505821d64201894f1252373c2fe88208c7b1d6c6248dd68bef0af436644058ffe400c4288821080a100a11cc7ff104627ac463823910a20e841cd86cd0f22416c74d4405918e27aa0fcc405005e00a40fc8b630b4a373a2a9c051090d10160fc80290a0e10145bc85a51bd5101601481f90a1213ec2fb84050c6218f445d88af05ae1b0c01486cd0f22010474d8e8302d62d645be8b49011a022c5b58b29161e15bc2a9835504ba0bd41c8463d805207e427d86c30c62228c31e8509080a0b5c269878310a2190c5ac85a51b5d190e383824c8c7b2dfc2d28dec8bef07e42838509005218c4319803900a21b3457684d3114622ec4b1885115e1154e19487e90f3a2ce2202ca390b4a2b8a0fccb7700521b0c3ec802f1baa07e46fa850b09fa2bac6dd8051090e10ec20286cd1e66242426987590e3a1c8433f8c471bf2326c453889b0592032c3879019182208741389023030e01ec81987d0880b0af45bb41f996ee00a40fc82bd82d63a6a0fcc02f1baa00a436186cd1892134c4518df910a21c9c1578c9a80531b0c2e185c500522ddc6f48e49090600bc6ea82bd080a134c0fc8c9b0e7a37e42b887e7109a0ac20fccde9016602bc6088aeb05ae046410381f8880b00f43c884050f0e212c16b82cb1bf22bac06f886908b6015a202c5710fcd0af66ea8a1f0fb237d415e87910d4a1c743ad871b0fce1a3c4698ff8857b37546fa84fd1b76142c5758b7709a61b3479882bd018e326c3a68e45229a1b2215ecde9011607e2148d02305c107e60938bbe8053190c01785c30d861f642338e490906154c15e8637156a3a443f387f10a0e101401e87911e6619e435781f905ae097408d878300520a4411682e71001134678d8f9683f335a40fc8b78880b141c55a86370232134c3b986cd206e345c74d830b10b50af63ec82bd0d3e3da43f642bd8f220af41848fae857b33a46828b3f1a1a1344284850709f60c742fb8aa31a2e33e416b87830e0e1e1c3828c410c7a346415e899106ae231c202469f8d3e1fd465986eb2096142426984fb0d9a1aac020830919d2345c5518cf9110e3a0c16b81e1011a346412e87b30459412e6e78b631aae221c0968dd90f66331a375ce9b1c3e3c243668019109e060c352877e8d3f1f9c34f86cd0eca3a6a2a9ce490c8600bc2e285c30d861f6423383250aa61f9c3759016a06f2ad408c877305921d3a375c68f06021a943e989d309ae14e43758e9109f640b601184329d232d8c0fc8d568dd71bac34fc4d30d3d1bae01e91391d223ccc35783108aa70c9418087d90c6e32cc80b884b0fa2274c26b902d0a12134c01e86eb1bfe)) (q (ReplayFast.packedGroup 6 0xe8400343a78cbe17642c443a192f21f641d0433b85ce3e5a003c16b0fb205c42dd863102d61f6400380e503820ce41858ecf13ae0cea003c62f1e1a039c3ec80cb045a0e8447282af0fb20c2c1d38007029a0acc767885113ae1f421d3c01f00ee125c24f84fb1e2616f21d0c113055e0c2c19dc7d11092214480d433983560704185814a845b061c0c78417043907ee0e7802902d61b0c0f38453005e1f642338633067625e44bf897b13063c4477588eb120624947b781fb01ce0144243822d003e062408d913303fa0b2434e81ab21c203942248053092e3e02116c6c300a2121c073863302d6114c233805700562e6c24b84bf0a561d6400d85650b12189c30d8b21035e38720fdc1cf00521f64233833b12f23c447b7816b0d86079c229802f09823f7c02b81ab0c4e037c0a4800103f600ac06a85650b1107ee4bd890312fe135c23384870ada10c4735804f092e27c20e7c02903ce114c01787d908ce08b4319816f0b7625fc26b88eb03f60ce426081cf08a20e820e7cfdf039e18cc1d386670a8913060b78633031203bc51d8a2b0c3644021d3c6331fbe015c0e781cd01be199c1fd82cb16960cac4dd43a182de18cc1d38517074228f450184c101de390488a43a1917622e445181eb16962e140ad81cd07422d02260c633147a2e045b380ef09fe186c33084c116b9145e319848d0c36198445285ff0b5e2d5428b8a348b5f142c38e8a42874f0e9c84d8769114a15165c0848d9476142c5b243a798b6015c15980de8707109c720433983f600a4116816f0c6600bc0f380ed146a28ec228858709a6198433388a5116222e484d85ff148228f43728a3283f700a4116816f0c6600bc0f386c300a2121c228858703f6045c08c825105920b5c3fc8e971f6e19845c08b65165e134c722914d1fc107ee0f380290d8601442c2858708a2121c073822d02de119c3ec86330b7625fc7758453005e07ec00c811d02a60394164811b1ef6125c25f8ae70a561d543af875910aa1b4479d41fb80521b0c0288487045a07ec128811b01ad07ee01486c300a2079c228848701ce08b40b784670fb218cc2dd8983124a25fc47589790226114c0178e9703f6035c0c4820503fa0e7c1d387d083f7073481d86a51fc207ec62d8056810304540158f7d0102006a15ec417043d09fe196833505d609fc3e642a580360194033812b20c5098e13183ec845b00a4361822d090e095c0288245004615b4152802f0fb2119c18383131542340c27f8509080508b619c869d054a08b43d687b305790dde00f818f01d601da15ec3071fce2272116c339054a00a40f3802f0fb2119c2468e970a8a1a043418307045a18bc45288b91e761a943e989d5139a237c75a83830b6508b601482a50672123474b81e7005e1b0c22985450d021a0c3c585af082e1eac34e85f70442087402881970336064c2c3812b045a0e2475082cf00c6039413e89ee845b01441bb82bd00ce09ac21e82c9045a04544f745f780520a9419c848d1d2e079c01786c30a8a1a04341878b0b5e105c18387ab0d3a1f640de815b08fa17dc196912f1e92275c3e8884910a21d4c12f8f270bfb00b411645f787120e2c436820701d62a9451885a5154116be18387d91cc20bac1978f4913ae1f4442488511e7622ec45c85af043a056c31d8cac8a8b1a743df8831116222cc45788250a8a056c10e85af85d60cbc79c8b371976169465e4545860e0bac65b8caf0a0e32d2246c0290fb2119c3f48631060e44fc4ea89cd11be3ad474c83838b7604b41704339854a00a436187f906523e1c2b782ef060e32c2152c6c3005200bc23381bf054a0bbc2b787f30ff23e1c208825104ae0ca419c8221043a331466784fb1982022c08a906486731f6431788a50b660fb44bc832d22850a963618029037e1f6423382a5090e15b4011825700a23a5c2fe84110c5e22e410c8403092e127424d8713032d0a96361802903ce114c0df802f08ce1a742fb84510b0e11f41528013003204740aa864308120ce4341878b0892125c573848d025612a41c185fd01ba18f445288b913163cea1c1c497037e1514832811513160b241c1454581ce18c43fd875f0a5609444b58115022624c470e448d8f6a17fc10e433988120474009869d037e1a1424683390db217d42c5869e86730ce440683ec891b1a7441c8807089212342fa42a58052079c3618453037e1a7423e8587005e05748478301064a0c3c20886eb002210f4015802d0a8a09742d782a5105a1ecc41888b1093e09cc17584cd1d4230da152c89d0f7e1a9417b885b054a0cd41f745af81d6015434187ab092a1bcc09586550c1613342d78ea11d06127c38746f3853a0722375c0290d8606fc0f38453211e10440ae830f064a0c0434e847d0b0e00bc32188310d3e1bac45288b908921c6c3d688c90de51c6e44e87bf0d4a0bd4770874e8dd706fc34e80290d86079c229908f08221a7c321883102ba0c042c387d908ce133410e80e7030e065c0c9801f0dd60b9c22486f38d3a1efc095848f00351bae1708933126a3d2477585f913ae04ec09987d11616169442484970a561d54777469f8f6a195410e46438d3a06fc01486c303ce114c01785f708a2161c23e86430dd61a7c7db87b5089217fc832821d05a60452375c0e705d606fc3ec815d211e0c0417089331e92) (ReplayFast.packedGroup 6 0x127c07783f707ea0e841d383b50736033406780c3171a0de41c282668737127c5678a4f15a61d641bc83850736018453743b581de06c408b8a651f5205d452743a781de00ec08b8ac8874303bc26485f10916068401d811714a10dce0c4865a86d70cb4171426384c6196c32b862f1e6202040b880ed0362059401a836b0872045c772891d06e60624522436b84c6020479881650cb606c432b80ed07ee0fd43178347017a3b9448e836b05ce0dcc141839086e7061c0b481fc86d7195c32d826301020fdc1a380bd11ea3c847988f9702c9016600a805d00b242043664347852e1b5402d8ef684c7196c1fb81b70c8e195c327862f04c60dcc3528851068e3c144d78f2112ae0e0430c867f1d820c1c17782de868f0dac2758347135e3c845958e6886e70fdc077836b09d6214419c8347135e26d44ab8e270702186433c867f06e61d54293849712e50e0635285751332160a1b9c6790f6d0d1e4288e3f16560a14721826d0ce20cf43aa857d0e1e19e430c43398eb2127c497852684c7196c1fb86470cae18bc076829b017a3b944b5826306721d6424f85268673045c04784f5091617c42488fa9093a3b6c4b942638cae196c14d80bd11f626dc13187590d8e3e22131c6470cae023c131831d891613d218bc75905bb126c29342638cae196c14d80bd11f626dc1fb829308021d54428867083f73b6c38641cf9c7e09b20dbc4671e9639220d3c3f703163fa20c9c68f0a71021633c808482e33cc404081d302cb160c7ab40819c9e16fc3c8405f80be2e0427d8b6680bf144c778404f8052013c79f81710c36145c2b78b0b0d3a0044015802d0982195402f88b5105a127c5198b550a162d7202fce7d0f821a0c2b184950b120bdc0c9404f8c5e119c24b804f0ada008c2188f450b69013e014804f0ade1f745b8404f80be10f421d85ff00520204229861b0cc211442c281650956064c07a87bd1cfa209402740f58d0603d47eb4193882e20c40c98db882cb059420b88311cfa1f0434181930256123c00d815304320e041b9826c832706dc0c9821882cb069c25481650549069e0c784c904e617c40d38b0705d626ac584408180522d8c51c850b16f222d473e86811ead017e21d802900be2dec5b18a3916d6142c2b78b79115222d45bf8e7d0d021f1459f831704663cca02fc43d087617fc317802908ce114c30d866100be15bc51b8b6116e216d4285897912f62dbc7888903117e22a445a808116ea2dcc3ca81390002007c1da904f2165017e2ff861b0b12158c2b28e7d1fde20b2027cae7032201644d580928053017c0038029039e05ac01787d908ce013c24b847d03cf15b40118ffd0861013e0b5804f02e315b428b404f809e05ac585851680bf001c0fd81cf005205ac0f386c3090e05c4131805f05ba1a74224801d00560c744ce82230c4e061c0ba85890bb2158c0d388310fee3cdc1738901119e3e5a18ec01d082e10440c7834685bb017c014802f039e001c0b5856f0a2d017e01481e7005e073c0fd80070d86121c0b8826308a205ac2298467087a10ec18e805f0ade28dc2848b6080bf05ac3ec83a70742017c4ce89630c4e0ce418585891d9e15944eb87d11092214406a874e80bf105c20882dd067242cc06e821b00be1ed40d343a182d600d41d08417082206cc16e8148874300d40b5899d044606ac31381750292077448783a11d6a0f9c7778fc91f2d0e9e0b588af117626740d586270b121fdc1738545006a0e9c0a4454586720e9e4878eb51f2d0c760b587d90b7612344bc8b811e2222ec451899d01020ce2131c16b0d8618c43fd832506122d020b8c029039e1b0c243800703f605ac0f387d908ce18bc30d85bb12f225ec788890302e2007c13183a70639145e51b8b6109fe2d5a18ec16b117a08640d58149006a0ce2131c61b02d6061c30181350266197c2b782e711621a743fb858882e300a40e7816b08ce1f6431785bb12f23c440f3861b0d86121c00381fb08a600ac0b88fb9006a05240d582630432180c32f88a50101098e45e832b0ffa18f20b8c6c30052121c01581cf02d6119c3ec862f0b7625e478881e70c36001c0fd8453005e3ba445288bd01020ce485940819e2200d40a68149060206ac0d983ed04320fc40bd90ff04c5001e0fd81cf005205ac36181e708a600bc3ec846701ce01442438451000e020414b82c9022a3df40458497097e05c431785bb12f225fc7888eeb1da2148c26982b082e300d40b58171063a0524489890f11b63ad405d84d31f690c760d581b31fb105c631887890ebe2e02040c03502d61f6404086310b7625e4788814d02920c040d581b302e22cbc0598b6482e3186c10b865f07e217742ec886110bd0206073816b0fb202040b8862f114a22e42dd874f12fe134c7758529165a1c7c5b4417182d605c40d98b1d162a2c8418e84fb1c8a2c6c74186d5011a3e0a0b8c16b0fb2104410e81870a8a007c74183a10ade44ac0b843a182d60e8428b454581163df228bceef0e9e20b4269875916cd0e860b586251146216c2c484d30ac62d9c5b087590ade1902040c03501ce05ac0d586270292244c46d85890bda15940ee8081020e0b5c02a80b709a64122003c029039e079c22881fb02d6114c01784671c7e001c4bc8f1107420ce407243a188ce00a40f3802f08a6073c0fd84511c7e))) (q (ReplayFast.packedGroup 6 0x448c17f443f82e2017472480a50cae191c0ea84f5039a0dcc30c8679007a057e857815e83ab196c327864702e201741b5818b1c9202942f884eb0916068c0ea8eff02c907560b481d5035a2c121b9c57506d6196c834858286d7195c3238171020a017472480a50cb60dcc33f86c50922059427a816906d618621b9c6570c8e05c402e8e49014a12540b8805d1c92029421f867906e510fe32b864702e2017472480a5087e186479984f5001e122c221443f8cb6195c323817100ba059472480a5099e15d425484eb091610fc84f44a99c92029424ac4f50fc50dae352857505de0c247cb89351e9224544eb814d1cae000400485fb0f2e26ca18bc67d1c92110202ec1050cae196c2b8802300ba1b1c0db895512be238c24a868f084e0594351823a80bb008c08285710d1e05c432386570cb6193c18b836b1202255421a843708ce127405284f509220174755826d05de3d9c19a436b86d6102c72a8335050a2cac1c68ee71c7a06821b5c8cf062e15c474281170f510c5e18b8901119e43447d182f106d50c5e0118571062e434224ac16921410c5e1788f66836f1a3424d8436820b06dc3f381710cae196c32781050d3a392422080a50312007c24584c9105a02143e0816505ce3e5c0b489350bf2430a082c6570cb606dc07787e702e2193c317849d062e1a5c41687c1010a0b9c0b281050ace3e5c01e89331e663bac2df8527014a1d5418d8718862f008421387e70d1a1b1c24a8831010a0c5c0b244958d8e063413990f2836f1f9c32b83ab084e06dc0b286a3010a205c4168e2d0d1a10ee3638fec836f0eac3f381710cb606dc01a89cb0002109c34686c7062d106e4168084836f06dc32d868d084e1b1c3f38023062f0c5c0b4830913661bfc1738f28862f05a433e830913661bfc173913684c7098c290410582e2195c26784d3020a00f42df8f3284c725bc3e38382836f1f9c32b865b0c5e1a5c41680850f820b9c1848f97126624d47758915036e0c5c233802f0b7e098c23284d300790c5e32d9041035a18642ba81690299098e29485230eaa125c38c41b781da00f47998575029e07940a641718cb606dc3f382630d3a05c441880850f820c1c17382e1126a17e418b83ab9c923ffa18bc189003e430c0b4816482e30c5c13181b70cae196c724808102e23ffc07681b10316067c08b8a44862f06dc13186470cae196c317831686e7122c220431790a20fdc34e87e71c923ffc2238441031603bc0cf800f0026009c24b8317099e122c19c84f5105a0d2c53187c108360c9c526431780763f9414d905484c706dc3f386570cb6098c267831709a600ec01e85bf10a23ccc0428831116a20b444f88b707ee1d646bc43178cae196c3178081074e03b40d8830b02d23e2c4878f111d6a24740fe81891f69098e32d826308ce195c18b8e4f036203b41d3837309360c2c0b48f8b1faa244c78888db123a30ec21d43178cae0dcc13184670cb618bc24d868d00460eac21b88511eda26bc4da89ad1da6389c4d083171c5a03b440b90ed02ca18640d78169061615d40a543ab92aa3cd428b43738cae098c23381b70fce191c32d864f0d2e20b41d580851cfa0dcc3418c770c3215d478944799d6a25141de43ab905a1a5c3f38e8b1c9e0e9c0d883b90a7e0c1429a88f507373b4c82042638cae196c317826301da0e6c24d876307050e6e32d8263036e1f9c34b882d06e702143e082e7060e0b8449a89151f160592131c1b70fce195c32d862f04c61a5c41680810f820b9c18382e1126626147758373070b2634428867116563aac85842638cae18bc24d8383127625b42908759010106de0db838504c6393a1b9c0ef093a148a131c1b7070a0dcc13186570cb618bc177839b075624cc49a89850a2e11e21d5c2ef0756398448582e3060a0ea424a80ef095111e649185f908f21a642b88023027111e60778e8687370bbc0b4839b052e38fc23c82e31266233c4c289390a2e2cac721842904e2069a28bc8511ed911e6196847904dd0e6e0b482ef0a2e0e6c254832f01de125228bc3ab12663ad44c289450a2e0c1c42883ba8a2f0ebc3388e3f0eb22542254c2ef07360cbc24a8e3f03122544100849f0eb22484775852687370e6c49b82e2870b0dcc13186570cb618bc07681b1070a0a6c05e8ee511b624744a4820104060e6c197818902d2125676084798cfe05921c2c3850cb5114646d8920877300d41d3cf3102c90e6e18383b8870b3cc41d3816486e7098c0db86570cb6133c01d80ed09a606c4798817108c2426401c8169145a2c64169811884c706dc32b865b04c6133c01d80ed09a606c4798817108c2426401c804102d20c2c5168b1717a20462131c65b07ee06dc32b8263102e39543458373070a0e6c24d8571004610dc4aa87c71dca268c7168e4f087703b40d8834701750e6e0db909e870b0dcc32d83f704c639540db86470cae193c1cd802b07090e6e26185710be2122c01d81b103b2301a1c2c49706e6196c1fb82631caa1a2c44f88b5102e06dc32b862f09560e1401d80ed07360114223439b8eb21b1c37887510a4d0e1634586470cae0e6c1c283b589ea3cc423c439b8cb60e6c1d3c035224d0e6e3458657070b0e143ac86c70de2267c35288511e6a1ca21c2c1b71c9d0dce32d83f704c6395444f88b5036e191c32b864f06e6) (ReplayFast.packedGroup 1 0x20b020402ec05d020a05c432386570cb63924052836b06e6075427a86190cf210fc0b4844703160bc4013802b005a03bc0cf8b091456))))
set_option maxRecDepth 524288 in
private def cutA : List (Nat × Nat) := [(1,0x198093037811007c00c),(3,0xf906482440ac051),(6,0x18d021002800c004),(18,9195003916),(19,9195003972),(20,0x7c83240ac051),(21,8926035980),(22,11074052164),(23,1695945),(29,13826064398),(30,1105934),(31,0xe60670140088016),(33,0xc0056013808002c),(34,0xfe078039419c06e),(35,0xc0056020008002c),(39,0x1c20ce06482e012008002c81580a2018),(43,9328246796),(44,0x3e81bc0dc04581b80b000c),(45,1138700),(46,0x7082000de058),(47,0x1e00e0067014409a018),(48,7382343694),(49,13624238094),(52,0x6702040ea06f036814409c00d),(61,0x21804c016007002000d),(63,0x21806d02600f402000d),(64,0x7081b80b000e),(65,0xc0056014408002c),(66,0x7e03e01ce074),(67,0x66824410a00c),(68,95118293082124),(69,0x66827412200c),(70,0x6682b412200c),(71,0x6703200de06c),(72,0x6682b413a00c),(73,0x15809c048022810800c),(74,0x19809c048022810800c),(75,0x1980ac048022810800c),(76,0xcc056027012000c),(77,0x1980ac04e022810800c),(78,0xfe06002b008002c),(79,0xff06f02ec0de03f),(82,0x6703200de03e),(93,0x21c04e017007802000f),(94,0x4380a204e01f80b804200f),(96,87420906332174),(97,0x67824411600e),(98,87420906299406),(99,0xaf048821c0a200d),(100,0xff075837810206f),(101,96217938927630),(102,0x67827c12200e),(103,0x6782bc12200e),(104,96217938878478),(105,0x67827c11600e),(106,0xaf04f824810800e),(107,0x92022005801c00c),(108,0x6782bc13e00e),(109,0x15c09e048022810c00e),(110,0x19c09e048022810c00e),(111,0x19c0ae048022810c00e),(112,0xce057027812000e),(113,0xf106682b811406c),(114,0x19c0ae04f022810c00e),(121,0x5b81fe07003781a80cc04e),(122,0x3cc1cc0e406f037019408604201d002c00c),(123,0x9e037008001c00c),(124,97316509958156),(125,5368897550),(126,97316510105614),(127,79719961985038),(128,97316510498830),(129,79723787190284),(130,0x7082000b000e),(131,97316510105612),(132,79719961985036),(133,0x4380a204e017003c01a006),(134,79723787583520),(135,97316510498848),(136,0x160091044008401e00d),(137,3187063),(138,0x160091044014401e00d),(139,0x91028808401e00d),(140,0x160091044014404200f),(141,0x160091044014404200d),(142,10403078166),(143,14161174550),(144,0x690268126017),(145,0x11602b007802e006),(149,0x1e60de06e0328134074),(158,0x1bc09f04d00fc042017),(163,0x18009e04800f004000c),(168,0x5b827c126016),(169,0x6b827c126016),(170,0x6b82dc126016),(171,0x2b013803c017008003c014006),(172,59377856241678),(173,0x6b82dc13e016),(174,0xb604f024810c016),(175,0x3901ac0c804f0218088016),(176,0x6b02d813c016),(177,0xd605b024810c016),(178,15435759638),(179,0x1ac0b604f024810c016),(184,0x7082000b003f),(188,0x7502b813a09b),(193,0x6f0368144090045),(194,0x2e813609204500f8078020),(200,86322064916492),(201,0x288075028812008a00d),(202,86322065145868),(203,86315689574412),(204,0x6e827404000c),(205,0x6e8274078020),(206,0x6e827407800c),(207,86315756691469),(208,0xdc04e826804200d),(209,0xdc04e826807a021),(210,0x1b809d04d00f404200d),(211,0x13c01f80f4058021),(212,0x7502b013a09b),(219,0x28806d02a014408a004),(220,87421576544270),(221,0x12003e01e008002c00c),(222,87413322072078),(223,87415335419926),(224,87415335419918),(225,0x6f827c04000e),(226,0xac03600f807800b),(227,0xac04500f807802f),(228,0x1d40ae04d824807c016),(229,0x12008a04300f804000e),(230,87415335337998),(231,0x7502e815800e),(232,0x6f827c07c00e),(233,0x9f01f808402e00f),(235,0xff07d037810203f),(236,0x1bc09f04d00fc04200f),(237,0xce06401bc0d804f),(238,0x1bc09f04d00fc02e00f),(239,0x1820b8056820407a021),(240,0x1e20e506682c0102051),(243,0x1e00b2056026012008a018),(245,0x1c00c004f02400c0018),(252,0x1c20de04f82740b2051),(253,0x1f80f007503300d8044),(255,0x7502e80d800c),(259,87421711687712),(260,0x70827c13a020),(261,0x60827c122020),(262,0x70827c122020),(263,0x70830413e020),(264,0x608274122020),(265,0x708274122020),(266,0x70830413a020),(267,0x708304122020),(268,0xc004f0270120020),(269,0xe004f0270120020),(270,0xe00600278138020),(271,0x1c00c004f0270120020),(272,0xe00600278120020),(273,0xe00600270120020),(274,0x32806401a00b004a004),(275,0x3c01d40c005902b0130090045),(276,0x18d03501980c8042),(277,0x1fa0cd06501b40a200d),(278,0x1c009e040008003a00d),(284,0x5d01ca07803a81b00b2034),(285,0x18503501980c8042),(286,0x6a40d00380180098048008),(294,94565248253966),(305,0x3801b40c00510270130090045),(306,0x3e01e40e404001d0078035),(315,11879686204),(316,11879686156),(317,11879686252),(318,11611185212),(319,0x17607e03c01980ac03e),(320,0x1f80e405c81d00b003c),(321,11610325004),(322,11610718268),(323,7248240652),(324,75873550581820),(325,0x1ce0cc06402e815c044),(326,0x1890210034014006),(327,0x16c04802100f807003681a80c803d),(328,0x13206b00d003e019),(329,95115004051468),(330,0x1600ad05201b407a00d),(334,11879702590),(335,11879702542),(336,11879702638),(337,97318523617294),(338,0xe607203781b80d20490218108074),(339,97318524010510),(340,11745419326),(341,11745419278),(342,11745419374),(343,11744559118),(344,11744952382),(345,11744952334),(346,96218475118606),(347,96218475511822),(348,96214649913358),(349,0x1600af05301bc07e00f),(350,0x38013c09c0480200078020),(352,0x2e807803a81b40a803d),(353,0x1c00c0048008002c00e),(366,0xa801c00da060028813808a010),(377,0x5c82d40e803c),(378,99516876226620),(379,0x5c02d414803d),(380,0x5c02d40ea03d),(381,0x5c02d4148075),(382,99516809125949),(383,0xb805a82900ea03d),(390,0x3f81720ae04f020007c016),(391,0x5b829c07c016),(392,0xb805b829807e017),(393,0x5c02dc14c03f),(394,12281438231),(395,0x7983300b0044),(396,0x3f01f0080038816007c020),(397,0x1b80cf066814408a00d),(398,0x1bc0cf06681bc0a200f),(399,0xf807902d00e8044),(410,12549865532),(411,0x5d826c07c03c),(412,0x3f01bc0da060028813802000d),(413,20536795159),(414,0x1bc0dc069032817603c),(415,12550627390),(416,16845856830),(417,0xfa05d826807e03d),(418,0x11401e806001a004),(419,60477166444556),(420,0x31a06d028812008a042),(421,11879153678),(425,0xea05d02b80d803c),(430,0x3c01d40a804c02280f401a00a),(435,0x4340f804001e80e805801c),(438,0x6082ec15a03c),(439,0x6082ec13a03c),(440,0x7e830417603c),(442,0x7e82ec16a03c),(443,0x4300a204c01e803c01a00a),(444,0x7e82ec13a03c),(445,0x6082b413a03c),(446,0x7e830415a03c),(447,0x7e830413a03c),(448,0x17606b81bc0b003f),(449,0x1440368144090045),(450,0xb703f01c806f036013807e00c),(451,0x1800ba05a02b013803c),(452,0x1f80c005d02d015803c),(453,0x1f80c005d02d013803c),(454,0x1f80c005d02b013803c),(455,0x18503781b40c8042),(456,0x1f80c005a02b013803c),(457,0x7f837410203f),(461,0xc683e019005801b007802e006),(464,0xdc06683200da051027008403800d),(467,7382695958),(469,63777580548108),(470,0xfc07c03900e8035),(473,14966480919),(474,0x6f033c194058028811002c00f),(476,60479045230599),(481,0x6082ec16e03e),(482,0x6082ec15e03e),(483,0x6082ec13e03e),(484,0x7f830417603e),(485,0x6082dc15e03e),(486,0x7f830416e03e),(487,0x6082bc13e03e),(488,0x7f830415e03e),(489,0x7f830413e03e),(490,0x5d82dc15e03e),(491,0x5d82dc13e03e),(492,0x7f82ec16e03e),(493,0x5d82bc13e03e),(494,0x7f82ec15e03e),(495,0x7f82ec13e03e),(496,0x3f01e40e404001d00aa045),(497,0x7f82dc15e03e),(498,0x7f82dc13e03e),(499,0x7f82bc13e03e),(500,0x1800ba05b02b813c03e),(501,0x1fc0c005d02d815c03e),(502,0x1fc0c005d02d813c03e),(503,0x1fc0c005d02b813c03e),(504,0x1fc0c005b02b813c03e),(505,0x1fc0ba05b02b813c03e),(511,0x7503301640ac036),(512,0xfc078033015806c),(513,0x7803001640ac054026012008a004),(514,0xdf06681b40a2045),(515,0x6082e407c03c),(516,0x6080f8078020),(517,0x60820007c03c),(518,0xf1074033011408403781b40a200c),(519,0x6082c410003e),(520,0x60820007c020),(521,0x6082e4078020),(522,0x6082c4078020),(523,0x608200078020),(524,0x6082c4100020),(525,0xf807382000e806c),(526,0x1820b8058020407e03d),(527,0xc104080fc07a021),(528,0x1820b004080fc07a021),(529,0x1820b8058020407e021),(530,0x1820b8058020407a021),(532,0xea05702280d803c),(535,0x28806402a0130090045),(536,0x288054026012008a004),(537,0x288064026012008a004),(538,0x28806402a012008a004),(539,0x28806402a013008a004),(540,0x43809c02100b803c01a006),(541,0x2da06f03681980c8042),(542,0x66832410a044),(544,0x720330190044),(545,0x660320108044),(546,0xe40660320108044),(547,0x720320108044),(548,0x720330108044),(549,0x18d03f01e00cc036),(550,0x3f81f00e004001d00dc06c),(551,0x15e091044014401e00d),(552,2367759),(556,0x6b033819006e),(557,0x33815c05101f004401c00d),(559,0x1fc0f007303380dc06c),(567,0xe006601800a204c010804001e00d),(568,0x1f80f007503300e806c),(569,0xf1074027811408604081bc0a200e),(570,0x1d40cc03a01b007800c),(571,13489537092),(572,0x4cc0fc04001f80e806c01e),(573,15638011972),(574,13490004036),(575,13489602640),(576,15638011992),(577,13490004056),(578,0x6481600a0044),(579,0x1d00c904401640a2045),(582,0x38019c09003881800a2018),(594,0x66832c0a0044),(595,0x66832c0d8050),(597,0x66832c08800c),(598,0x66832c0d800c),(599,0x6e83340a0044),(600,0x6681b00a0044),(601,0x66814008800c),(602,0x6e83340d8050),(603,0x6e83340a000c),(604,0x6681b00a000c),(605,0x6e83340d8044),(606,0x6e833408800c),(607,0x6681b008800c),(608,0x1ae09002c814404200d),(609,0x1b80cd06501b40a2045),(610,0xcd036814408a00d),(611,0x6b832c0b2017),(612,0x1b80cd06501b40a200d),(613,0x1b80cd06501b408a00d),(614,0x1c009004000f8040016),(616,25166250007),(618,0x1980ac04800f004000c),(619,3285317),(620,0xb605a01d40a8036),(622,13893197904),(623,14966972496),(624,13892436048),(625,13892190222),(626,0x6f833c0a000e),(627,0x6781b80a000e),(628,13893197934),(629,13893197838),(630,0x67832c0dc00e),(631,14966972526),(632,14966972430),(633,13892435982),(634,0x1bc0cf06501bc0a200f),(635,0x3c01d40e405602000e806c),(642,0x6401b00a0044),(651,0x2dc06f036814409c03f),(662,0x678334192050),(663,0x70833c19a050),(664,0x78833c19a050),(665,0x678334122050),(666,0x87014409c02100b803c014006),(667,0x3f81e00e004001d00d8058),(668,0x288064028812008a00d),(669,0x78838419e050),(670,0x70833c122050),(671,95115003682827),(672,0x708334192050),(673,0x788334192050),(675,0x78838419a050),(676,0x708334122050),(677,64326262628406),(678,0x788384192050),(679,0x708324122050),(680,0x788324122050),(681,0x1d00c904881640a2045),(682,0x121021002800c004),(683,2990357),(684,0x1f00f207202e416e074),(685,0x1e00e00670330120050),(686,0x1e00e00670320120050),(687,0x1e00e00660320120050),(688,0xff079039019e06e),(697,0x1e20cf048822004200f),(702,14430134360),(703,0xd304901d00b0016),(704,14967038040),(705,14429126678),(706,14430134294),(707,14967037974),(708,0xde06b83480b2017),(709,0x3f01e40e807202040e8059),(716,0x15806f03600f005e00f),(728,0xe006b02000e8058),(731,0x6f03600f005e00f),(734,0xcc04001d00dc06c),(735,0x70835c192058),(736,0x7c83841ae058),(737,0x7c835c192058),(738,0x7c8384192058),(739,0x700358190058),(740,0x7c03801ac058),(741,0x7c0358190058),(742,0xf80700358190058),(743,0x7c0380190058),(744,0xcf04f822c0de051),(745,0x189021002800c004),(746,0x6a00f405e02e014809401a),(752,0x191021002800c004),(764,3318037),(765,0x5401b00d0030004),(766,0xe405a02b014a044),(774,0x7003200b0057),(775,0x78033016c06f036814408a036),(776,0x6481d408a036),(777,0x72021009a044),(778,0xe0060827810005902880f802e00f),(780,0x73035819000e),(796,0x1fc0f007503980dc03e),(797,0xfa05d827c07e03d),(799,0x3a81d00b8057029811000c),(800,0x7903980e806c),(802,0x70837c0b0050),(803,0x70837c100058),(804,0x70837c0b0020),(805,20535812119),(806,0x7083740b0050),(808,0x7083740b0020),(809,0x7083740a0020),(810,0x708374100020),(811,0x7082000b0050),(812,0x7081600a0020),(813,0x7082000b0020),(814,0x7082000a0020),(815,0x1c20de06e02040b2051),(816,0x1c20de06e01640a2021),(817,0x1fe0e106e02040b2021),(818,0x1c20de06e02040a2021),(819,0x1c20de04081640a2021),(820,0x1c20dc04081640a2021),(824,0x2dc07e03801bc09c02e),(827,0x19103501980c8042),(841,15638241388),(842,15638241348),(843,15368880236),(844,0x6401b008800c),(845,15369281644),(846,15368880196),(848,3154293),(851,15638257774),(853,0x6b033810a06e),(854,15503515758),(856,0x3e01e00e004081bc0b2051),(857,11677827084),(858,0x1900a2048022805c01e00d),(862,0x3f81e00e004081bc0b2051),(868,15771484268),(869,16846250092),(870,14362394734),(871,0x10c07e03001740b402600f002000d),(872,16846250094),(873,15772246126),(874,1925230),(877,0x3801b40a204e024011401e00d),(878,0x16e04081bc0da04e),(879,0x2dc08103781a80a204e),(894,0x13301a0070030004),(896,0x145021002800c004),(897,0x78839415a06c),(898,0x7e83c419a06c),(899,0x78833415a06c),(900,0x7e839419a06c),(901,0x72833415a06c),(902,0x1f80f0075039019806c),(903,0x1f80f0075039015806c),(904,0x1e00ea072033015806c),(906,0x1f80ea072033015806c),(907,0x7f83981be0c8),(919,0x2dc081037814407e00f),(920,0x2d808103a81bc0da04c),(922,0x7f83c41d606e),(923,0x1c20dc06781640a2021),(924,0x3801900c0051027012008a00d),(925,0x7f83c419e06e),(926,0x7f83c415e06e),(927,0x78833c15e06e),(928,0x7f83ac19e06e),(929,0x75833c15e06e),(930,0x1ba0cf06501bc0a200f),(931,0x7f833c15e06e),(932,0x3f81d40e606702000dc050),(933,0x1fc0f0075039815c06e),(934,0x1e00ea073033815c06e),(935,0xfe078033815c06e),(936,2990417),(937,0x1fc0ea073033815c06e),(944,0x6402100d8044),(946,64326262628375),(947,0x11402a00d0030007),(948,0x7882000dc06c),(949,0x7881b80d8050),(950,0x7882c40dc06c),(951,0x7883a410006e),(952,0x6e81d00d800c),(953,0x7882c410006e),(954,0x7882c40dc050),(955,0x1d40ac04001d00d8050),(956,0x7882c410006c),(957,0x7882c40d8050),(958,0x19c0c805882000a0020),(959,0x11407e03601980ac03f),(960,0x1e20e805802040de06d),(961,0x1e20e805801bc0da051),(962,0xf104081bc0da051),(963,0x1e20e805802040de051),(964,0x1e20e805802040da051),(965,16846315636),(966,16309182580),(967,0x7d03cc1a4075),(968,14362198030),(972,3055983),(977,0x3f81f00f0070020007c020),(981,0x7e83e41e6074),(982,0x7c83cc16a074),(983,0x7e83cc16a074),(984,0x27010805c010007802800c004),(985,0x7e83e416a074),(987,0xf007202000d803c),(988,0x1f80f80790390168074),(989,0xfc07c03c8168074),(990,0xf80790390168074),(991,0xfc0790390168074),(992,0xfc07c0390168074),(995,3252549),(1002,0x2ec08103781640ac036),(1009,0x7500f807800e),(1010,0x7c83a4100074),(1011,0x7c82000e8058),(1012,0x7c82e4100074),(1013,0x7c83a40e8058),(1014,0x7c82e40e8058),(1015,0x7c83a4100058),(1017,0x7c82040ea059),(1018,0xf907402e0102075),(1019,0xfc072034c168074),(1020,0xf907402e00ea059),(1021,0xf907402e0102059),(1022,0x1f20e805c02040ea059),(1034,0x92045021808800c),(1042,0x7e83ec100074),(1043,0xea05702b007c03c),(1044,0x7e83ec0e806c),(1045,0x115021002800c004),(1046,0x7e82000e806c),(1047,0x7e03c019806c034),(1048,0x7e82000e803c),(1049,0xfe05702000dc06c),(1050,0x7e83740e806c),(1051,0x7e81d00d803c),(1053,0x2701140420170078034014006),(1054,0x1fa0fa06e02040ea06d),(1055,0xfd04081d40da03d),(1056,0x1fa0fa06e02040ea03d),(1057,0x1fa0fa06e02040da03d),(1058,0xe006d035019009802c0080034014004),(1059,0x6101800ba03801b40d4059028813809803c0080034014004),(1065,0x8403d00b803c014004),(1066,0x7f83ec10006e),(1067,0x7f83ec10003e),(1068,0x7f837c10006e),(1069,0x7f82000dc03e),(1070,0x7f837c10003e),(1072,0xff07d037810206f),(1073,0xff07d02040de03f),(1074,0x2d80c005a02700e006d035019009803c),(1075,0x1fe0fa06f02040de03f),(1076,0x7f82040de03f),(1077,0xff07d03780de03f),(1079,0x1f80f8070030010007f),(1081,0x1c20cf066814408a00d),(1084,0x3f81f00f007002040e0041),(1093,0x3e01e00e00660204098041),(1102,0x3f01e40e403a01980ac036),(1104,0x7f83f4182080),(1105,0x7f83e41e2080),(1108,0x7f83c41c2080),(1109,0x7f83c4182080),(1110,0x7f8384182080),(1111,0x7e83e41e2080),(1114,0x7e83c41c2080),(1116,0x7c83c41c2080),(1118,0x7c8384182080),(1119,0x788384182080),(1120,0x1fc0fc07c03c01c0080),(1121,0x1fc0fc07c03c0180080),(1122,0x1fc0fc07c0380180080),(1125,0x1f80f80780380180080),(1126,0x185021002800c004),(1127,3186995),(1128,0x16409c036010805c01e00d),(1129,0x18903501980c8042),(1130,0x19403501980c8042),(1131,0x45c0c002100f0070030010),(1132,0x2040de06d033013808a042),(1133,3285263),(1134,0x195021002800c004),(1136,0x4cc0fc03f01d00d805c01e),(1137,3350805),(1139,0x13c09c04800f8078020),(1141,3285261),(1142,3318029),(1143,3350797),(1144,0x9c048021007800c),(1147,0x1b40d406602c812008a042),(1148,3006735),(1151,0x17403c01d40c8054),(1154,3252501),(1157,20536270902),(1158,2662679),(1160,0x17407c81d40c8054),(1162,3318039),(1163,15637864511),(1164,0x16f03501980c8042),(1165,3547423),(1170,3350817),(1171,3416365),(1173,3219773),(1174,0x11402a00f401a004),(1176,0x17604081bc0b2056),(1181,3219781),(1182,0x19809003600f004000c),(1183,0x3a01700b0053029010a044),(1184,0x43015a01c0080034014004),(1185,0x260108038010006802800c004),(1189,3350847),(1190,0x2180f007503900d801c0080034014004),(1192,75873550590011),(1193,3219829),(1195,3252599),(1196,0x17605b81e00cc056),(1197,0x38018009c04801640a200d),(1198,0x1c20de06582040b2051),(1200,25166782518),(1202,0xa802040de0510270120042010),(1203,0x5d01b807c00c),(1208,0x5c02dc15e03f),(1209,0x1f80ea07203300d803c),(1211,2515215),(1214,3252569),(1216,0x7e033015807e03d),(1218,3285359),(1219,0x11401e808402e004),(1220,80273342496782),(1222,0x6f03600fc05e00c),(1223,0x7e03c01d40cc036),(1225,59377789132814),(1226,0x31207503681a80cc042),(1227,0x11402c811407a017),(1228,0x2ec06f033015807e017),(1229,0x2e80fd03a81900a8034),(1230,0x38018009e04801640a2017),(1232,3219821),(1234,3285357),(1237,0x5c02d415a03d),(1240,0x43809c03f010803c01a006),(1241,0xde06a0320108068017),(1244,0x1c20de06681640a2021),(1246,0x6440e006d035019009802c),(1248,0x2e808103c01d40c803d),(1249,3252597),(1253,59377788764172),(1255,0x1bc0bb04f80fc042017),(1256,7248142348),(1260,0x6603200d8044),(1261,0x66024c08800c),(1262,80273341972492),(1263,0x1e20e805682040da051),(1264,0x7502b812008a017),(1265,0x228054010807002e004),(1266,0x10c072032008801c0080034014004),(1267,0x5b80fc06f036819809c02e),(1268,0x7502a00f406c00d),(1270,0x1c80ac04001b80d803c),(1280,65978550313023),(1285,0x22e04e017007802000f),(1317,0xf007203300d800c),(1321,0x7c03c01c00cc06002040e004c),(1322,0x5b810207e03781b40cc04e),(1376,15436791822),(1395,0x3e81bc0d2066826808800c),(1396,0xfc07c03cc168074),(1399,0x9901b007a00c),(1413,0xcc04201640aa044),(1427,0x5600b205602a0144090021),(1429,1925228),(1437,0x288085032016409000c),(1438,0x43009801c008003c01a004),(1442,0xb6057029c10c06e),(1478,0x3f81800ae04f027007e01c),(1480,94569208258670),(1481,0x38019e06000f006002000e),(1484,0x1e60de06e032810c08403a01b802c00c),(1485,0xcc045021808800c),(1489,0x1f80c0056027007c03c),(1490,0x78833011406f036814408800c),(1491,3219725),(1493,60477166174220),(1501,0x11405002200f004000c),(1507,0x19c0ae045021803e00e),(1542,0x1e00ce038016409c017),(1562,0x1c009c048020007c020),(1567,34088887377932),(1571,7248314380),(1573,0x22c03f01b006002e00f),(1574,0x28807502c814408a00d),(1575,0x43809c02e010807801e00d),(1576,0x43809c03f017008401e00d),(1577,12483149838),(1578,0x13203a80fc07a036),(1579,0x15e0ad05301bc07e00f),(1580,0x1e00cc05601d00d803c),(1581,0x4300dc06d028808401c00d),(1590,0xcd04e826807a00d),(1605,0x5b815e07e03781a80cc04e),(1628,0xea03701b007800e),(1638,0xe00600278040011),(1640,0x3c01c00cc06401c00a2018),(1641,0x6601d008800c),(1642,0x2ec07403701b00cc05802b00fc06c020),(1646,0x3f41bc0d206502680e806c),(1647,0xb602040da06a028813007a02c),(1651,0x185032802800c004),(1657,0xbb02a00d0038004),(1667,0x9004200f004000c),(1671,0x2ec08103a819807e036),(1673,0x1fa0fa06682040da03d),(1674,0x1fa0dc05d82040da03d),(1710,0x3e01e00e0067030010204e),(1725,0x3f01f00f007003000f8040),(1735,0xcf03a01b40a204d),(1756,0x7e03e01c80de06e0328134074),(1760,0xb604f022c10c016),(1801,0xb602040e006d032013007a02c),(1802,0x3a016e0b0052022007c016),(1803,97318322872430),(1804,0x1c00b905b8278120020),(1805,0x5b829811203f),(1807,0x5b02480b0016),(1808,0x7903981c806e),(1809,0xce037814008803e),(1810,0x190084036014409a00d),(1811,3318097),(1812,0x43007a02c010803c01a004),(1813,0x1c20cf06682040b2051),(1814,0x2d807c03781b40a2045),(1815,79719961837580),(1816,0x3c01c00ce036813408a00e),(1817,0x28806402c813008a004),(1818,0x28806402c8130090045),(1819,0xae04802280a000e),(1820,0xce043015c0a0017),(1821,0x5101920750320140084004),(1822,0x7502b013603c),(1823,1138702),(1824,0x28806d028812008a042),(1825,0xea05601bc07e02f),(1826,0x1e00e606700fc05e00f),(1827,20536270911),(1828,13489602628),(1829,0x144036812008a00d),(1830,13422616590),(1831,13422673934),(1833,0x21806d02880f401e00d),(1834,0x7e82000d803c),(1835,0x17603c01980ac017),(1836,73122086920221),(1837,0x9901b807a00c),(1838,60477233651724),(1839,0xb603940da06a026011007a02c),(1840,20535828541),(1841,7382630414),(1842,0x22c05601b007802e00b),(1843,0x3f01740b4056020007c03c),(1844,0x9903a807e00c),(1845,0x11402c8114038017),(1846,0x6f03701a40ca057026811403c),(1847,0x9f02040de03f01e80d805c01e),(1848,0x7882000d8050),(1849,95661672857612),(1850,47834058006542),(1851,0x9e02040ea03f01e80e806802c),(1852,0x2e81680ac04001b007c03c),(1853,60477300760588),(1854,0xfc07c03c81c8074),(1855,0x19c0ae04001b80d803e),(1856,0xde06d028812008a004),(1857,0x1e2091044014401e00d),(1860,9059876878),(1861,0x1f80e405602000dc06c),(1862,0x1f00f007002040fe041),(1863,0x1e20e805782040de051),(1865,0x7003681a80a204c01e805c01e00d),(1866,20536270906),(1867,0xf906482e0102059),(1868,0x56010205902b01500a2048),(1869,1105942),(1870,0x2ec07503301640ac036),(1871,3006771),(1872,0x15a091044014401e00d),(1873,0x184078033015807503601900a8034),(1874,0x1e00e003801800b2017),(1875,0x1e00cc03a01b80d803c),(1876,0x1e20c905802040da051),(1877,11610718220),(1878,60477099065356),(1879,3318031),(1880,0xea06e036815007a00c),(1881,0xe6067015c088017),(1882,3219763),(1883,2515223),(1884,0xce06581b808800c),(1885,0x7502e815c00c),(1886,0x5d02b80dc00c),(1887,0x78833c122050),(1888,0x7500f007600c),(1889,0x7803801980c804f01c00a201e),(1890,0x26605601b006002e006),(1891,3072367),(1892,3055923),(1893,0x1ca0b80580298110044),(1894,0x3c416209c045021004000c),(1895,3350807),(1896,0x11602b00fc02e00f),(1897,3252503),(1898,0x9f02040de03f01e80e806c02e),(1900,0x7882000dc050),(1901,15368814660),(1902,0x4380de04e01f807802000f),(1903,0x6f82180dc016),(1905,80273342496780),(1906,3186959),(1907,0x7502e807800c),(1908,0x1c20de06682040b2051),(1909,3285329),(1910,0x45c0c00400108078030010),(1911,0x1fc0fc0780380180080),(1913,0xa802040da0600288138090045),(1914,0xa802040da0590288138098048),(1916,0x15a0a404881b407a00d),(1917,0x2ec07e03a81980b2056),(1918,0x1fe0e106682040b2051),(1920,0xde06a032010807a017),(1921,0x1800ba05601b408a03c00b804001e00d),(1922,0x5b80fc06f03681980a204e),(1923,0x1e00cc06401840a204f),(1924,0xd605b00f8040016),(1926,79716740612108),(1927,59379332784201),(1928,3186967),(1929,0x11406f02b014409c03f),(1930,0x22c036010806002e00f),(1931,0x5401e20e10288130090010),(1932,0x7502e815c09b),(1933,3072307),(1934,0x4cc0f8070036819009802c),(1935,0x1be0cd06501b40a200d),(1936,3252531),(1938,3318085),(1939,0x1d00b8057829011006e),(1941,0x3c419206f03681640a2045),(1942,0x1f00ea0540260114068004),(1943,0x28a07c03c01d40c8054),(1944,1892462),(1945,15436791942),(1946,3187055),(1947,0x8a03f01e40e403a0070030004),(1948,0xfa05d827407e03d),(1950,0x3e01e00e004001d0078020),(1952,2662707),(1956,3350835),(1957,64326262628415),(1958,0x3c01d40e605b827c0dc03e),(1959,0x17603f01e00cc03f),(1960,0x7f03f01f00f007002040fc078),(1961,2597171),(1963,15436791830),(1964,0x5b010206f036819007a02c),(1965,0x9900f4074036),(1966,0x1fc0f805b01f80f003f),(1967,0x5d00ea06d032015007a034),(1968,0xfe04001b80d803e),(1969,0x7c03a81900a803a),(1970,0x5b010207c03781b40c804c),(1973,64327403503685),(1974,0x2dc07e03781b40a204e),(1975,0x11602b008402e00f),(1976,0x1fc0b605a01f807a036),(1977,60477367869452),(1978,0x26607803a81900a8034),(1979,0x2b015006c01c00c005c00c004),(1980,0x7502b010a02f),(1982,0x66021808800c),(1983,0xba04500ea06402c815c0a8004),(1984,0x4300a204c0108034014004),(1985,0x7502b005e00c),(1986,0x13302a00d0038004),(1988,0x2dc07003781a807e02e),(1989,0x11601b008402e00f),(1990,0x748338190085),(1991,0x22c03f01b008402e006),(1992,0x15006c034010805c01e004),(1993,0x748358190085),(1994,0x3001740ae04f02000dc03e),(1995,20535738391),(1996,0x2640c00560270078036),(1997,0x43013a04c0080034014004),(1998,0x43019a09d0080034014004),(1999,0x7d03781b80d2065027c040016),(2000,0x14503501980c8042),(2001,0x5d01b007c00e),(2003,15637864471),(2005,0x3c01d40e405601d00d803c),(2006,0x9903a806c00c),(2007,0xd605b008002c00e),(2008,0x9903a802e00c),(2009,0x1f80ea07203300d800c),(2011,0x6e81d008800c),(2013,0xf207503980e806c),(2014,0x19a0ca04e81b40a200d),(2015,8993488983),(2016,0xc803a01b40a204d),(2017,97316040982588),(2018,0x6703200b2057),(2019,0xe607203781b80ca04981d00dc016),(2021,0x15e0a604881bc07e00f),(2022,2760973),(2023,0xfd03c81d00b203c),(2024,0xd7069027c0b2017),(2025,0x3f01c0079037016407c020),(2026,0x9c04c010805c01e00d),(2029,0x1c80b403c81d00b203c),(2031,0x19c09e048021801c00c),(2032,0x1cc0ce04001b80d803e),(2033,0xfe072833815c06e),(2034,0x6703200b0016),(2036,0x27804001f80f405801c),(2037,0x6300e006d035019009802c),(2039,0x37019a09204302100da051),(2040,3154287),(2042,2990405),(2043,0x19c0ae04001b80a003e),(2045,0x1e00ea07303380dc00e),(2047,0x6401d008800c),(2048,0xea058822807800e),(2050,0xf207503980d8044),(2051,80273207377934),(2052,3055933),(2053,0x2ec08103781980b2056),(2054,3072373),(2055,0x5d02280dc03e),(2056,0x21a06402a013008a004),(2057,0x1fa0dc04d82040ea03d),(2058,0xc803a014008800c),(2059,0x6b02e016e06e),(2061,0xfe07303380dc00e),(2062,0x8b82040fc03f01b00b8042017),(2063,0xe404001b00a003c),(2064,0x27c0f0075039819c06e01f80e806c01e),(2065,0x6b00dc03e019),(2066,0x7502e811402f),(2067,0x5b010207503781b40d402c),(2068,0x64021009a044),(2069,0x8700b80420170078034014006),(2070,0x1440320130090045),(2071,2220301),(2072,0x38013c09c048020007c020),(2074,0xf107502c415c08a),(2076,0x19c0b104f022810c00e),(2077,0x5d813c09204301e00cc016),(2079,0x43807e02e010803c01a006),(2080,0x8b03e019005801b007802e006),(2081,0x7f03c019c06e),(2082,0xb604902180ae016),(2083,0x5b01e207c03681a80c802c),(2086,0x18d0228034014006),(2089,0xe4064014008800c),(2091,0x2e808103a81900b203d),(2092,0x1d40ac03780f005e00f),(2093,0xac03f01d00d802e00f),(2095,0x133021002800c004),(2096,0x8403400b802800c004),(2098,0x6700f802c00e),(2100,47283093905431),(2101,0xea05601b807c03c),(2102,0xce04001b80a003e),(2103,0x1be0dc06681b40a200d),(2104,0x1ba0cd06002e815803c),(2105,0x1fc0b604f020007c03c),(2106,0xf807003200b0057),(2107,75873684799548),(2108,0x8a037015808a03c01b005c01e006),(2109,0x3f41900bb04201d408803d),(2110,0x2040ea06f03681980ac04c),(2113,0x1f80c005a00f007601d),(2115,0x5100a8051024011401a004),(2116,0xb603f40e806f036819009803c),(2117,0x5b810206f036819807e02e),(2118,0x8403400b803c014004),(2119,0x7c83a013c09204302040b2016),(2121,0xea067021809803e01e80d801c00d),(2123,0x67032010c06e),(2124,0x6703200dc016),(2125,0x1fc0e606702000dc06c),(2126,0x218051022808401a00a),(2127,0x66032008800c),(2129,0x5b00de06d028811407a01d),(2130,0x1fa0fa07082040da03d),(2131,0xce028008002c00e),(2137,0x19c09e043008001c00c),(2138,0x64014008800c),(2139,0xce04f024010c00e),(2141,0x1fe0fa07082040de03f),(2142,70926352638015),(2144,0xfc07c03c80e806c),(2145,0x8a03f01f00e403a0070030004),(2146,3055893),(2147,0xd601f00dc040016),(2148,20536811701),(2149,0x2ec08103f01d40cc056),(2150,0x1c80c8042014409a00d),(2151,0xc804201640aa044),(2152,59377789141006),(2154,0x6402100ca044),(2155,0x6402100da065),(2156,2269453),(2158,0x5b00f807503801b40d404c),(2159,34088887107596),(2161,0x6402100e8044),(2162,60477300768782),(2163,0x1f40e406f03481940c804d02100a0044),(2164,0xff05d827c07e03d),(2166,0xfc07382000aa045),(2167,0x43015a04c00e0034014004),(2170,0x3f01e40e403a01980ac017),(2171,0x1f80ac04001b00a000c),(2172,0x72032008800c),(2174,0x17407e82000ea059),(2177,0xce037008002c00e),(2178,0xce01f008001c00c),(2181,0xce057027810c00e),(2182,64328880037951),(2183,0xfc07203300d803c),(2187,0x6603200e8044),(2189,0x7e03a81980ac036),(2194,18724331574),(2196,0xce04f02180dc00e),(2197,0x15902a0070030004),(2198,7382458382),(2199,20535828538),(2200,0x72032009a044),(2201,0x11403a816404200d),(2202,0x6e832008800c),(2204,0xce010005801c00c),(2205,3072345),(2206,0x2ec08103f01640ac036),(2207,0x2ec08102c815807e036),(2209,26105823284),(2210,0xff06f034c10203f),(2211,0xe006b03200f2058),(2218,59377789018126)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem fstOK : fits4 (runProg 6 (evenMask 217) (s496888,get4 s496888 0) fstP).1 cutA = true := by rfl
set_option maxRecDepth 524288 in
private def nextS : Store4 := carry4 6 s496888 cutA
set_option maxRecDepth 524288 in
private def p496888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117418d8b57146604bc1098b0c8073196432886cd007212740758a3f16be3a0c063831b0e990cde213801f024a250a0dbc01700b2392400f80550cfa1a0c34080450c5e110422384970bfe003c00980110d9a11842ba861b09c213a432784c9036e04ac19b82eb050a38f219bc309003e01547cb908d12663d2433988eb13ae33541bb8170836f0c243ed82ef121642347a4867313ae395a02cc059002e19f472490f880b3005c34183b9008a109c0118059036e0c242f0853f030a3eb442681b31f063dcc47041b78d0624cc4898e6906122bbc7cb82e512163e2c204819705ce0cb441b838a80b3005c34180450d1a11440db878b061217dc7c586590ca219243af849b00b20cdc4998fb0866f26941589077066e09aa2fbc90f1d6a3ec20dbc68d004601143ed857110321e7c4df89c51e22135c0db865908fe028c2ba8f6e88a3005c1dc80450c5e2134185865b0de61d7c32484510fb62064372889088a30c2c0d9884d0f16075c18a8f7317da3394050c18103b9005e1dc80450c5e02842e285c1002e11441b58f310d9a11740078015008213a431e86eb109a0c2c379865109b21a343af849b098617dc2b387ed062233f439d8d0089b31b2434286bb0d2e1fd42b88329064a1362375c017030a114402280a10b8a005c2e086cd001e18f424d875f0d1a3cc422e84e9002a0dac31783090dd6243c4b68f8b0a4e194407384c3012a025c0cb8271103a3c7472d463d87561a64223875f0d761fd41288329064a1e2429ac2ef061232da228c0a10b8217140514017814217042e2801701473cc4270845c802f015405085c10b8a0ee4317836b002e14d42288656802f02842e285c106d603ac00f80550772194432480a31e421b5479886cd08ba003c00a801709d215a431e81b3016e23cc5d38719067a1bfc136471980aa0e6c1bb82731c4918f6807907706120cb47ad40a3814217142e0836b01d601541dc88e911ea02dc0d980a10b821b3400a871f073641da050c62f0142015400f871911d2247c05186570cb203ac03c849f093a18f232bc1ad02d203a432b439b803e01540c7839a8147028c050871f9e6209c400f80550daa41ac71082731db61c7621388528e33028c79082b10daa1c6413882690e370cb418482e48e33028402a83b91e6238843438719209a3b6a38cc01f00aa0ee40068f31003e011431784270cea1c6432c84e11d66193a38cc05501d6127c3af88448c7b3cc4364900481470c2c0d980a1003e01541dc86d5014618f47908ed31f1e053c32c857501d61b3400a871304da09bc1388285052e127c05a902f00f11c4e196912e8c7b1b540d9801f00aa0ee4022862f11d223d448f863d0cb2192407580b7016a133c14b8f310ea6075c40782690dff09c4142849f00f118f60d9816907f603a410140a38daa0c2c0d98045109a028400f805507f2063c05188e9128e0efc1de8297065a09a4138839b80ea38a4075865881470c2c0d980a107721f1c7698f8f0cb23cc471086872082119c29c8e4881430ee405081b30616028c1cd830b0366011442689470dfe0fe41a3863c8dff0efc1de8297065a3af2379c1b301da05a41fd8eed1f1d196e18581b3008a21341dc86590c9a074c7c7865b2039028e23f80a10de63cc437f80a30d923eea051c49b01451bfe23381050de739241858045109a18bc34c8fff0ac61f6c40c86e5112222543af83fb0cb11b964f989f71e22270c625879f025a1e82094c68f0ae210d2058c42700462372050c3090142172c23380b1126624d426b89151f1619647988e490eca0e0c32040b186121b92050c309014224cc37240a18aea0c242df86eb121e3dbc32c83b9029a4104022862f09ae3bac0948935119e26fc0508c471ffe1a2c40c87db05de1e82050c4270046237405080b1030a0b763af82dc82530c247cb890b1cb60b9c09681291ffe1eec0db88368dd73ad4372ce7b05c91a7e02990768cb70fec14b8347083e062c36a8b8f02f2068a32bc18903f9193e07481ad02d2062446b8f6e8c8f0b1c21146438936334a051c467008a1d7c1dc862f0c86148429580a31c92109c01187010705190e233896f09531f1c254463d9ee60f02305ce451f061b044ef45f78ebe24ec3e3896d1346149c0738095012e065c19bc2711c25061615886b282e30cdc0c24105860a152a02ec90b12ee02dc05d80550a7e3e0a022c04502e2017442d86570cb604140768f31074e20cc7f08169035a0c2414b84cf14163c52022c05d008a02022f6c2e105ca0bac196840b07dd15fe08f857e808b195c022849b1c92195c02285bb893610fa022c05d0cb6011478883a706123e2a022c65712aa01142d7c46709530e0c724404592d6195c32d80ed008a05c402e862f06d612a42934567804615c40db45458cf21512254c85b0951158e345868d1ffd151633d874a89531d5415884598daa0dce798874a86d7133c22c404582e2017442d86470cae196c31785750b7e0dcc21f810501da0dac472896b008a12560c4801f167901160158443088e12ac02284cf05623f8a022c67b0cf203b42938755008a1d2c1da82971ede06b4505436b9e220daa21fc497093e427a1b9c05d0cae196c31780810aea0dcc48f80ed00460e9c0b48f6f035a244c48781fd09ae3ad40db812f1f2d0dce769836b9ede0e9a0ead04d11d1) (ReplayFast.packedGroup 6 0x35920efc1df002e196402283fd02ea050c01c87ff109635546a58f0f1acd077e32c86ff03be03a400b81750ffe14ec322804510c2200c755840083bf196402283fd002e05d40a180390ffe14ec55c8aaf155a1d5c7878ab28287153c29e80a480730fd400b81750ffe14ec37f86590c5e050c0d583cf03ca09840ef80e9031a00e41008401124209c4475839a83bf05d40a183cf03ca1aca01cc17502860f3c0f286b3008a005c32c86ff02ea14ec3ff8143079e0f4c0f28261078e193459581df04d20b3401c42618e320dfc1be809901d2166404c8a4914da01cc54141e5802e05d43ff853b0dfe1964022875703ca098461f80e90a9a121488b8189103229641bf8afa84c3005c022875702ea050c1e383d3079e14ec40e8261107e077a130c84b1c1d079600b80450eae05d40a183d3079e14ec4258ca68287005c0ba853b0cb201141f984250eae050c40c883f183a2bec0f28b88828705d413082a90796005c02284250eae050c1f982c7078a0f4420387968287005c0ba853b0dfe19642e08161035a2fac591814318251e5e02288190c9a005c3cb8ee70dae20f442587db1c211e5e00b80450eae05d43ff853b0dfe19642a684850e4110961f98261058e05d41e283d1002e1ffc29d86ff0c9a19640228b2b03fe03a401c8407050a1c44349879710961f6c5804039884a0c9c19582ed007107fe59581fe807303a401c8a9510ea2a6a3cbc7f500890fce130817507960fd43cb8697002e05d43ff879b0a761bfc32c862f14962cac074802108e21c4441b8271031a38a4475892107e608023cbc01702ea1ffc3cd842704c20f4429d86ff008a1d5c352884b15fa307c05688d88c8f0c9c21243f3835a160c0b043678d460592130c3f3002e05d43ff879b07ea14ec37f864d0cb201143d4832d066a0cfc13086470d2e11c43598711102e00840c6827106ce38a2323c757103a34543238ca484c32cac1308797034602623d4c3f3002e05d43ff879b0a761bfc32c804503be1ea43f88b2b0eae153461f881d0c8d1fc675d847101d2128c3ab8ace8f53005c0ba87ff0a761bfc32c80450f523aec23880e90eae2a223d4c01702ea14ec37f8659008a19fc595875717ba06b40b241df802e05d43ff879b0a761bfc3268659008a077c59588070f521d5c4218c85094639ca0efc01702ea1ffc3cd853b0c9a191432c80451d761fc4137826900ce0df4095879703be1a5c19387ed0f791ea659588070eae210c61f854d894603a456743f3802e05d43ff853b0dfe193432c80450a9a1ea440083f31656201c41e4801866a0d0442043f384d20df442081df10060fca3f8c33f1e311ea63d484010d661c7c595828501d2063452e817903491ea640c87570c8f2bec0558c1c8a9b005c0ba87ff0a761bfc3268659008a191c0d6854d0f521fc407488010802311c14985711036325a400c8190eae32923d4c5f310820dfc1be809901d20624524454d808a005c0ba853b0ffe153440c8757151232943d4883f06f9153637f8659008a005c0ba853b0c8e06b43ff854d08021fc407481e50526206c59947f1802e05d429d804515122a34440887115162a3c2e083cd02c1153600b81750ffe1bfc3268659008a1fc41be854d034a03a40c68a488fff150429780a48fe3011400b864d0f5229b454187f110820dfc524807301311fc6401884b151d1ea637f86590c9a03a404c81a306fd191e53080e917ba1d5c359454d852621040ef880310120fce19183f28a77153429d80a482eb1bfc32686450cb2005c022829b0362191c0ba8867101e17ac2f785f3101a200c0ec87f1083e1ea45ea8bdf10321ffc53080e91d811ffe2a7853d011d1fc60ec81b107f62fcc40d8819050a1e740d0838c8c8f011400b86450fe2191c0ba8867100602140b241758dfe191432c8045002e1ed40ec8175109e0fec3ff86ff0c8a196402280170f6a07640ba884f05361ea464c8ba1024e2cd2323c045002e213c32c83fb0dfe0a6c32287ed10d21ed40ec81750ffe108c32382d3166a2e840f68a8e8fff2d3c6b3812717651fc637f8659002e01140e988690f6b06c442783fb05362fd45f087a98c8e0b1c12182ba8f3b0cf4773479b890a445a3cbc75704e6128c3cb8c5d04a2092c14a479787fa1d5c13984a31aa2077c62e479584e63d6237ec16912160624177801f0df9152e233854b09091d962a0852f00751d8e2a6853b00751c8e67e81431b791c862218441004e3b2a38fc81710361c6614284008dff11fc365c4e30075020634b85f519ba1b2c3864017802e0202379c2b30dd738fc06f46e58bfe132235dce3f0851196e49c818f06d1195e76590f88c9f273475a912e8c7b0bb473b45f7860e213423cc479225d005e00b83a68aab1b5483540bf817e1b548124451890a42d21f3c4b313b50f8e2429014866f121482942138136084c04b4129804604a20dbc12716cd01661f183e702c100e60c6881b14b62bfc80981a4802f0ee4317805900aa007c0db8427002e193c32c80eb093a0c242e99061121e0cdc0a64017836e109c02c801f00aa0ee431780170aaa195a00bc1b7084e016400f8055211a06dc02c8659093a03ac2ba8427003e015400b86830d020ee419b845100721f2482685d310a602c4474890f126a01dc03c8c4b030e09c42048f9888a3196424e86510b8a)) (q (ReplayFast.packedGroup 6 0x263440d8142849b020400b804500721d6c317824d188e1a2c40c81df13f226947b28e49087d09360228017010205d401c875b0c5e0c5c2b8868f0fb6212c1ee881b10320a4c12689f311320fec86f424d8d4a044c3e7830704990f763ed81df0d421e7a18bc62f008a005c01c875b02ea0c5c34787db109602043248f0d07ba00bc30c83f30cf219fc2b88023025210dc288849715fa218440185670e190c5e4aa893b022627d418b43f38c321aa41f943dd810205d47868057002e011401c875b007644e42e283dd02be0b2c212c03d01bd0f76425842b1c1a21a40e0429f8ae237420afc6c10f0d020601c83dd0102057c24b849f13b1057e040817507ba00ec30e829f052e005c02280390eb600f4275884b02be445c34e85ff0992111c21280130022009c01684290c323e4c34086af0ad214d406d81c1041206e44348e6d01c6063c5e4453582ea03f412e87ed0b9510a61ee808102be1a742238011222e17fc01c8175007613ac2648017008a212c352861d053e0a5c2ba84571656190413786bb0256260419f415f802e01140ba884b0d4a0a7c14b87db02be15d4865907d139a38fc595826f04d609fc4958429065a09c431e415f82ea01143ed801707ba00ec30e8039084a057c50081c082bf0f7404081750c3219e4354804502be00f400b80390eb6111c2e580110fea11cc19283290a6910ae6fd8b870282306a0afc017008a05d401e808107ba00ec30e803902ca160c33c8425037a057a212c84b0cca06242ee86030bfe21845dc4407837a0584180898e810300e40ba83dd007621cc24e84270c3a133c00b80450eb613ac352884b080e17042be84251b92371443087db0bba17cc46c8080884b05d41ee803b080e115c2c18017008a212c01c8873093a187414f82970f0a38fc1f98b2b0d261a14137881110c23e9c1848d00880f05d41ee803b007a00e4439849d0c3a133c14f8297002e01143ad862f0c3219e433f86a9080e26d4713852701ce03bc1f9884b093a1d6c6e488690395101e425875b0dba38fc13783f30e1a372440488608097012c02880de87e71e141a58786853f0a7c1eec5c50b7e119c0ba8017008a00e43ad803d1c92120401784650042127433c867f0d021abc740834b0f0e0f7483287e30612424a1eec84b10d20c1c7068d290fb61564189429f82ea005c02280390eb618bc01d84cf007a212c33889af136a3cd479089571c4e27cc18b83dd093a149c07380ef03961944434831b1912372414f87870d6e0e0423143dd82ea00ec275803d0c3a133c71f8017008a00e43ad862f222e125c2ff85270cca132407383cb039738fc0e543cb92a244ba18bc84b0d4a1f6c0ef87cf1036206418390d083bf212c3ed889082eb077c0ba8039002e134c022875b0c5e0c5c1e586c70f0a20741ee8fff107e378c1e7848b213d0f76075849f04e6149c3a88cde87970c5c0ef8039002e134c022875b0c5e311c02a80eb0796125c2938fcd06ed0f2e0ef817513b10c5e0ef81750072005c1e58edb1656023c142861d09ea122c2498711062e10a4136868505960cd41eac6af05750f2e0ef8175002e011401c875b0f0a0f2c88b881907aa0f7430e84f50bb620f421f8dc687bb011440c801700721e140ef817509a61d6c0348de3226a20f21eac4d30bca17742f585ef0dae13d4034879c879700e42ff83cb0bca17ac2f786d709921e721e5c5ff002e011401c878503be05d4269875b079613247ff8819107a378c1e7c61d09e90f2e2f1848b014a213c4338de483bf00e400b84d3008a109c0ef86a511b10f1e07380eb050613520efc039002e134c022875b0c5e077c138853f1d560084075849d0a4e3f3403c41df82ea00e400b808f0c3a13d4248849304da0cb402281df066a1cbc4d7839b9e4244ba0efc1750072005c047861d09ea124424585db0bde01140ef81f58e221004420869683bf05d400b808f0072187427a848b09260114248826b04da17a42f782cb0f0e091c35b869305761a140b2871507aa0f743c787af0612212c7b841758072005c26980450eb618bc2338e49090207d40ba80eb0e7214a4335866d12d63cd40ef872883eb00bc269829b109e21a40f241759c9200bc24084670072005c26980450eb618bc0ba89b51c4e077c2948ef301da274432481e510c2203c0ff41e58eb637947478c9482eb39242338039002e134c022875b0c5e05d44b689a103be19c44e88c3f103a38b20efc017109601120bac4d30eb63bcc4e8884b0ce100e623f803882870cd47734039802e05d43ff853b03be00e40fa81e5084e00e40ef801702ea050c3ff86ff0cb219e434b826107360a4c04c81c5030e008c2b881651056278a1cdc6ff0cf209840f2801702ea0294267865902ca015441d4261806200d42c1846283eb2cac142871083cb00e400b81750ffe276201cc01702ea050c01c87ff0a761bfc32c80450eae0984074909f03ea35240f28d5083eb005c0ba87ff008a1d5c32c86ff04c203a484f853b03ea0e6c1e3842b16dd0f1e00b81750ffe14ec5ae439b802e05d429d80450eae196413081f516a5098600b80450eae05d40a187ff0a76193432c8ac5159e2b942159117088620640158e5915f6296441e85f30341077e00b8175028600e43ff853b0cb201141fe81df0eae20746bb8d491aa220fc3cd81e58856) (ReplayFast.packedGroup 6 0xbc23380071c9203f46d4849f0056016c4ed801b08a63a6c3ac81ef0006134c2bd8dd681fb000c269875903de00bc02880fd1d42045463082c905a609cc648829b20b20cd436c9071099103f600184d30eb200bc0f78dd101162ef42698759036d03e60d98edc800f1d642698a1b01ce126c07c85248007119c00181831c91000e0a88003092e039c23387590d8e00bc01e8007010e3c340468ee30c6614ac4b58f1101fa054c14b8f8882a700f471f80e504d605f433f8ac10c4e04f40a940fd9c7e0abc83280e50af605b40d583090295001e01e802f1c7e07bc02880fd000e046c15781c101c90546001849701ce119c3ac89af136a1f1c713852b0b5e18cc78684c5000e054212fc81721ba20c211ac40b119507be16b855882a30abc71f84670a4a14ac0a88e490c6607020f1c27103c50546267803d01c9001e00184c5087a0c1c00381ef1d12401c0aa802f1c921194340823506260c84192910d063d03f600184c5087a125c07384670eb20b3c16480fd02a2001c017803d1c9218cc295896d174e07cc0f18e3f207209ac4c4867f15820c140a941f3831201ea0f1c273066a070e71f826680071d64001849f03860b3c16b82c905a631740a88c851aa209cc0038e3f04ce0e7419a400388ce060c00140f9869225ba001c03d01f2015c001881481f303e424d802b13b600f44c440f9807a00bc3ac80f90ab2015c23381e310a23724072862d10d62034407826e83c700f43ac8a1700ae1b1c14b8f89135e1f1c7208b9a838715640288759093e046c0f18c5d0386032c602825f055e34e41d783991b9235441088bb710d2105c450834f1b8d070e24f855900a2046c017803d0386070488541c38eb200bc6d48c850e4e372401e8e3f01ca070c1058d51072e027c69c41e3893e1d640178da9007a09c41398e3f03c63214135826701ca1c9c36b8335038621ac6e441e3893e09cc0f182af03df0c2c18a800683c738fc01e802f0eb2285c07384670d8e06f483280e5180a1a944288297055637247c48869136a26b420b8e27132a35442958831073e18bc46580070fd20c4a0a8c7590482094416782c901f2127c0a88c5d04e638fc13383130669054607c80fd0eb2131421e802f1c9200f431981510bfe41bc2b441518592377465087271c0e38fc81c898907ca18b42a78150800f1d6400382cf05ae0b241698ced03c603f407c849f19fa38fc13586d90992181c2ff8ba903e634720f1c4d3005e3422003c0510eb215640178d0909a6001c08d81e30c1e022c2028ba90ad234740f78b428ad326e400b41e380ae00f4724802b0c66006c68e89db0bfe022c23186691752187c30d86211a52345c5f587c303c6349445e8cec800f1d6407e8f0d0ab2127c67e84c51a2239245a185a90b26001c69245598d821e0a2a7ce3f059e03f44e78266868b007c1a2454d802e172229ec5a50a4514d624e868d0eb21b1c288c2730de9135657487ba83d3203c0eb861f0c5a35c40f48221101e11cc0eb86290c5a187c6b881e917e6357c43184d51aee1cf463d80b30f2107a65f981e91699135640781d70c52357c30f8d710a0e18b45f9847301fe06cc0598c7b02c20c944b844738c4a075a235caf7111e2bf2231c661002d10ae14d80bb11f219c2214cf311ead0c5e36a8269052a3af215fc2731f0509d636a8f270ea50936418838a83bf15ec185913e83b719b44e04175884e008c2f040f19c921a62040c03d1fbd011626781da80731a94428829b13cd005e04084291d5610ac26a847300720c5c30e80170852020402284cf05d226b40ba824d1e1a077c0178fff10961d6c2318837105221846d18afd18ce11ac15f80f111fa249c13a42e990961d6c4e8867084eb0a1c75a89cb04ea0c1c17482de88c705d401e81df08521a5c18b802f0e1e19fc34184630b82430226ac42901023aaa239c1750072005c2148081007a0934022884b00ae1c1426a878708e6090412882cb037a0704434830b131a0c4463744d582ea00f40ef84290d2e011400b8317005e212c35286a90fd6059423187c10aea0c2417384d10fad10ae0ef8081049a05d4786809903220c5c30e865109d604ac02b8213002610a42158cdd0afa15a2215c24d010205d478680990412015c109800f0852077c01c8017008a100486087eb08e510a60408175049a3c3432881df008a005c18b802f1ffe133c01c875b0d8e3f042b186dd135a13ac4d084c31c5a1bd440e827109a909360ef8045002e0c5c017861d109600e43ad824d0cca17fc21487851f823722214c045062e187401c866503be02043b843f39b4637cc7878dc8862f005c022884b03be05d4040805700721d6c01d85bf0b8a0c5c34b83f3049a00f42408f330d0202143de8601106e19941fe86211fbe11cc07c86471af10fce18b8175007617142df8017008a077c04080390eb618bc1f98817106e00f489c8f0d1096015c85980df0356070414b830b07f239bc44b894b13f50fce0428ac087bb202c41490c0862f005c04081750072011418b8869049a441218bc017008a00e43c286c702ea00ec2e285bf10961a940ef80810eb6289c01e83ab1e661a340428229102e268c716424d8c3e21842ee866483bf02040ba8039002e0114317824d0aea16fc01d84cf0eb61a9442590cb13a6044c4c289f30dba1b7c33881df0d8a))) (q (q (ReplayFast.packedGroup 6 0x1e144258861144d064601e80631c7e000c01d84cf0aea160c78982af0fc609ac8348ef90395060e33f8683158205942ba90f482f7109c34680d082a703bc0f940d1893e000c01d84cf0eb21b1c11d8229133e26bc37a872d1e0a0a5c42881e280c71b1c001856301fa1d640a986f504e238fc726803b09e2018c13582670cfe1b5c1968ac102ca15f418482e512663d2433b89d7084e03441c0833f15cd018e07e87590d8e000c2b181530de21bd414b82af00c626bc790895707021864897867f069a3b020a9c0030ac63934363899f02a63ffc213823a82db38fc38d826e82a7000c726803b099e267c79a8f051346270c4678563002e214486f881f05da1e843ec85cd1f2e160a07ec0030b75037612c865681a3109c3ac8ba5142d01a600b88c51dde1fbc3c14063800600ec26787590d8e013e726872c8007000c017806309a600f4375804f0d8e1d644aa8f3500c6134c0c1404f809e16ba031c04f1c92109c23381ef00c6013c724849b0d1a005c034802f0eb21b1c71686f5102e20741a687e701a2037407e8d3d118205ec407834281bb0344031804f1c9238b4363868d09361d6437a8357005e156416a80dd0c0e353206ec04f1c92018c29a86c70d1a126c3ac86f500b638b41ab8271005e156416a829f1a9a09ac36c84c281a3018c0278e491c5a1b1c346849b0eb21bd41ab90a3005e2ef45d682d50ab1018e0278e4901a2018c71640d1809e3924213846703dd018e0278e4909361a3401780030eb21b1c37a80630ab20b5414f81b7009e3924017800308ce1d6436d808101da2a1414d8c3e8103005c035c1970445018e0278069005e000c3ac8adb01fa054c42788691bc9013e0318759005e013c269806b0ada3742031c06b00c6013c07680eb09a600bc00184670eb21b1c0158081092e37442128ddd0a4225ac4b68f351342341c352872d0156302c10782091ab62ef41aa83590ded0206031804f01d601ac269802f0eb202046d4406b809e3cac269802f00d611542298e9b02d63acc5b1408180b60a3a035c55904a20904031804f01d63cac01580691f6e11f414f86c101da016c2068ecd03223fbc31f867f0dae3ccc2b28ae70766161a027c02f000600f418f8063005e1d640278509084a3742027c03d005e000c3ac80d11bba01ac24f8da9009e1b9424780dc80d701a401780030eb2020402b804f093601aa068c75901a205b40b78b8082db03443ac816d1d4a06f20b6c03d005e000c85b40d180c613fc01e802f000642dc027c03d00c600bc00184670eb21b1c31081f9009e1a34068805701be0a5c0b6856903820e0c4aa81c79e6a3e220b6c099012a09c459d8ff50de9034634687590d8e13147258bb70f8e01b47f5404f807a018c034802f00061d6437580d100d603bc0de857b009e03560b58b5c809f1a7431081f91dd200a40b58b13009e2e1c0c782f31fb501ae34e862103f23edc01580950956197c33081b9037a0704095857b005239f441888250c760cbc0b58b4680c700bc001875900d605b4269803d069e2bcc03180dd01be071c24f849b01a9071e579802f007a018c06e8621159e15a40de816b1479018e02b8063093e1b94567416d80d600bc00184670eb21b1c56d852913fa2b643c28559053e389c45488b505a22a145708adf14ee1c9437688d480d701a401780030eb218c403584d315b63cac2ac82d5053e092412882d115622a1453b829b02da127c1398ac91062071c19a843d002a00641c682358c0e3fba0b6ca85053629dc61f835105ee2a42035c02f00061d641a78adb06422b92034c02f000601a401e831f02da3924001875900d615bc572406b85fe01a401e823502da392401780030a1203bc1a4806b00da38fc06e81bd0af615bc72483e502d644aa1a4c23505fe142424f816d1c921a2c3ac86c70dea268c482897d13860d2400f8f7f07cb119c3ee85b285ff05b4724802f0eb20f9417f44258b4616340148de087cb01a41a7c03d005e000c18fc29f0dd501a611a849f02da00bc00184670eb21b1c26980eb00d22b6c2928ac90ab20b5414f896d087a0b4454289a10536001c12f9059066a1b647de838c846b016c3ac800302da08d40178081007a037c14f831f01aa0d247248db315ca14246f786210ad244e40b58b6e81ab00ac24b89db01a90d260b6856f1c910c8628485a30b1a00a457c431f805e08d4001803d01be0a7c0b68e490eb20bfe2b78dd0853f0b2c2ac423582da3924017800309a615bc11a80ed15a90a3e269802b1c9200bc3ac849713b62e9400d8c0d1d3508d60b68e490ade00ac01787591ba2156412482511d9a065c17882ff198905b6233842702da07be1a489a282db109c017800308ce1d643638e2d103e05b4269803d03de015c06f8e41052e255479a8f8921bd07be0b684d3007a00bc00184670eb21b1c72589551c7e3cd406f8183852e3e24157416d805e000c233875902da156416581830db606de71f8424830705b42ac82cb04a2092416a8e2d103e126c213802f0006119c3ac805b1c8224ec4b68525084a1b1c345875901da065c17d886482db00bc3ac829e82a7005c3f38ddd1e7a07dc5b340fd902e005c6ee80fd02a218dc44384091ab5054600b87e7046903f640b801706ae0d3440e8d5b1a7a1f9c1e488c0800f1a2c40f828e8007000c26981ef0eb2) (ReplayFast.packedGroup 6 0x1e1418e8321067213d431186290c563ccc186867f0d521e0c12982d105ae29cc540905904e618fa19cc31d0f0a02f426780030eb2122c2dd8525157e25ac16b8f35119e1e0c7b6825b109215cc17b432185160a3c18e8785017a000c07681bf063e13d424585bb18fe02ac5fb431f851603b407380bd0c3a133218ec785017a002c234831d01ce03ac07682ff037e10441e78220863b002c23487851d3602f412f82dd1d6a0bfc1e784f50c4618a479986a905ee1e0c319816f05ae28ea17fc0bd0916124c5d242f7882206fc16fc3f1060217b216ec00b0d4a02f426780030eb226b44b689cd1eda21242dd82dd0a4d097e35280bd099e002c3ac849f04be26b44b689cd1eda149c42482dd8b5618cc2ca81bf082225641f8425f893e2e9c24a80bd099e097c19c88491d6a06fc20883f1053e0fbc18082c1865a0cd417682de84bf254c4d08ba7093e002c3ac86c70b5616843198411053e1a2c16087a5066a097c17386ce853f02f40e3800b08d2000c88b428f8d4a3a6c14580bd099e002c00187590d8e0a5c39689b5135a3cd471388ed051e0b2c3c186b90d6e3d5c31184f50916124c2dd829f08d22e94222805501d6394c00e8495066a1024423429f8d4a02f426780030eb21b1c509852511a603ac3468f7c851f1a943ac80bd099e1b1c14b872d136a389c4d6828b0016000c1478a15132a3f0429085251dea18bc31980e709990a3e3528759017a133c36382970e5a26d47578e27135a0a2c005800301f202ec0d5828f093e071c293862f0b5a3342147c28f001611a44da8e27135e255c35280bd099e000c3ac85bb213e149c245808d011616ac31986310b2a13d43e984110c4618a41808bc118c635a41aa9072851f002c4da8e27135a1a9405e84cf00061d6436389ff132a3f0429385ad147903e60058469134203ac01580e700061d6436380f9000e438a145c0bd099e002c0018759041e0aec7e582cb007221440fc89af1b462bf479084691cc203e2107c0bd0eb2083c428829b03f2329a107c6a510a20a6c05e87850016000c10781f91906166c2ca8ca91172328a107c29b0eb202f426786c70e5a26bc4ab800b00063bec7e081f9193e3224311831c83f318a443585ef09e902f600580030eb2029401d829b09a63f14352803910a226bc3e389571df6020405e80d103f2324464a87851152228c64785ab192507e642884d318ae0aec7e582cb058e2b6c6308dd71bca356c07c862510d221ac1ab88251bc5034602086af08c102f6001803b09a6029414d87591b26320416582bb048e1e0a040c4690705018e14b829b066a09ba005c0d100c6000c05e80a5066a002c14b8081081207bc27a8491092609ba0f7c6290c560fba0e3c48b1e3e13d2040c00300c6020405e80a501a2002c61f849f052e0cd42698fd503120594145848b0e8a0e82005c0630006071c352875900c6134c363872d136a3abc4d780d1010203e4001810b0172158c0058228838f005c01a81c681f303b407c40bd80c6134c01c89b51d5e034404080bd002e000c0e3c5830b8d03e607380eb038d02f614d84d3017a00d407c810b01ce071e0158d068103018c04081650d0219e4352802309361a3421380d109a61b1c46c823b12aa267c21b856721120f82040c68d084e1b1c35280811f42159a040c063038e0344269801701023cd436e8f6d08161f9c418886e8103018c0e3849b01a2020418481f88103018c26980d1038e25ac0f786c709361a343ac899f0dea09c4844820f01ce03ac040420f841e0cd4781420f832e2e8a0fcc4d301da3f540d68f8b187e282a0f7c40b081203b431b82dc838f018c06884d30eb20a6c0d9803910a20c2c4db842b1296039c07580ed077e0fd4040417b804615c417788191e59054e22589ae81a3000c068817b133e054c716881f103a06de3f38183802e173a0a9c0d102f6267c472806300061d6436381530306064602a83768307158c7ff881f0de105ee031829b0eb21b1c0e34153800610fa068c0030eb21b1c05280d10ac6054c7ff802b103e05ec81486f082f7000c05280d102a63ffc178881f00c6158c269899f13463cd446789c31eda1e843e2890a82a7008c24d84270006029406885630eb21b1c0bd86f102a6205c40e816521da10dc1c7895482f71a94213843a82a7126c21387590d8e1bd4378835b1365034603187590d8e127c075827301a21bd44d388ed00fd034624f806300061d64363868b0d1a445c749848b0992175c1da406984e6127c0a9807f01ce072a031c003007613ac0318e3f1c9a005c0bd80690d0e1a2c86a9117005a009c26486050306064430c8f930b9a1a0435787ed0f7e097417b900080d3000c7268063093e38fc01d84cf0eb21b1c06881b700d219fc56081650aea0c24789890b055e24cc0f189bc80d3000c726806301a20014005849f0076133c3ac86c700d2205c378899f134e3cd4476872d1e0a0a5c42881e30fc6063c03e4069836e000c726806302f638fc3ac81f90b0601a434a81ef0f060b2c81a41ef86122844512831503dd01a62c1830900c6127c0018e4d0aea41f42be803b08ae38fc267868503223c4c37e878f0492104442b806883f3000c0f9c0170b8d07be40f87e2836f000c726806302f600ec27584f1002e1d6488b869d0992111c2ee8605005a060c0c885cd0fce)) (q (ReplayFast.packedGroup 6 0x19fc36b8ac10aca2b9a069c09302de07aa049c1970579013e003822901aa013c06481870312105c05e800b012603344ad4093819201a60c4822c809f007c00380d50452098c001803d019202f4275800b00d2024c319841701ba034c10f819b0992030c09a8003017a133c3ac86c712023cd471f80db052e013a069c00b01aa08a400380930c6602f426780d3038206f42bd8f12812701a400185bb019202f4275800b012603bc20b80dd1622002c03480bd09d6000c2dd809301de098c0cd84c9018636c20f1c0bd099e1d6436386a51eda1cb44248851052e0b7a06ec16b0585030e2b7911681272b347de8a5680d3000c2dd80bd099e1d6407380c3019e024c0348526812702f406780c301ce000c2dd84cf00161d6404989071dd623ac292807b0b2a3c4c0f14093800616ec07380bd0186033c00f84cf00161d64049852500d325ac4b688cf174e01ec13881e30e26099a003c0030b7602f4267800b0eb2001c00f818f00d2039c03f88e911de24144ba85270a4a024e2d085ad026901a6003818f0452002c034863301de067c52b4069800e0354114818f003e098c001803d0b76032405e84cf00160bac049801100d20d1409d816b0b263c4c26640699202241c46788eb1cc201a2049c2eb031e09cc00f800b00061b1c86784470276155c72f400781aa08a41318003007a16ec06480bd099e002c3ac802b219e001c175809301ba0a2c0de829f20610a2e319816f03162c4206ec0e71e1a18cc0b7818b0a4e04dc482896e8127015c00185bb00161d640498f0d011618cc5d28dbe812700ac00189dd213e047425e81a3053e072a003c00b0006035411482630056433c02b803d0eb21b1c0b58b9b097a0a2c7868093030e001c7ff409381aa08a4131802b00ae002c01e816b173612f41458f0d0582000c3ac8093147a146c5a9409381aa098c01580571e1a024c13c800301b90b0606a800b0452098c001816b0056433c5b6400785e2001c2ab8136851705ac319818b1622006c0bb81a284c7000c01e85bb001611a43ac80bd099e020449d896d0a4a039c290863312aa3cd428b81ca8453000c2dd80bd099e002c3ac862f045211a41314229800603542dd80c9001608a42ff86550c061104221869d1cb215bc5da422981aa08a405e84f108c6032445f88b5117222a43178003007a16ec27584cf00160a2c34e82c10992111400882dd10a23c4c6c6859b1b950b7600185bb017a133c3ac81c1055e036c1f880e70602149c2f68f2112dd0b0634e800321f10a7e05e84cf10a2341c7b68e9f1cc10a2e35280bd099e002c3ac86c70d161f74500856f11fe26fc79a823b0e5a28a450c8297103e1b94739422981aa02f427882130ad213ac37285ff0986000c00586a5045215ec18483ff1ffd08a606a8f0d00ae000c01e80bd099e002c3ac86c7037a036c35282970e5a26bc01590cf088e287434382288427000c2dd800b0eb2361c23482130016000c3ac843f0ade36ca12fc0030eb217fc32a8603087e427c0c48bb6819302f4278800b00061d643c280c91dd2197c3008213103236846e38469087d084e00580030eb23f046c38469222d032600586310f0a02f427880030eb23664234821304be032435e425f8d7a1ac4430880b0fe61a7434242138c62115c17b40d5817a002c001875901aa1e1431881c71b3207bc27a862305ed07be00586310f0a02f400187590bde176c2458dbf1f82206441e8e04838f18744ae83ce81ab097c01a80bd099e002c00187590d8e03540e3862f079e122c248849303de11a417f828f093e149c4b5896d1dca268414f810b0d16144403141ef817a0f3c2458003058202f430e83cf0bb6118c249848b0c5e133c00587590d8e1a3424d86db0a4225bc4b687c713422cec37a82710425071e06a825f051602f40058003038e07bc18e84f50c4618ac16e831f093611a42bd8d82863f002c001831f0f061ae47c98444863f0b5c4ce431d817a002c2488493063a11a417f849f063e40d43c1431f81d6096c35f8e8315a216ac566431d80060c74160c2ff093e03ac55f82d70582045218ec0bd0926124400580030eb21b1c346849b1b0a09ac13882d10dea1e0c4d186bf0f8e36242d1842e83df097c05e800b05961e0c35c86bf03de188c186c4c709e907be00580031f26111424d84691b12360c2cb8d84838f035412f828b017a000c24b848b038e13d4315840505ba07bc16580dd8f06096c06e42dd8c2a002a160c25b0f0507be05e862b0c52000c0f783f106023ffc3ac82dd12660b0216ec68b0d8e2694378881f1ce5035612f80bd00061d6407e80d509ea188c31582dd1b2e2fec0a08b5285bb02f407e80d509ea1d6400583cf0c460b7417bcdf50b3a2e0216ec00b0eb216842ca8dea81ab035412f428f81d6427a06ac00b0eb202f424580d484bf0a2c05e80030eb20a3c186825f01da06fc16e831f09ea122c2dd8c850156301216ec6a5017a133c00580030eb21b1c31886dd136a26b471380f90a4228544ca8fc084bf02f4267800b00061d6412f863110961b743ef89b51e6a389c4f98527112220647e0425f817a002c001875905ba13d424585bb1b0e11a412f909e85bb02f400580030eb2188c314862b0c3a0c7416e8eb505ee18cc6fa8e070f9617b218ecd971b3216346ca430d851e3a6c14580bd0006) (ReplayFast.packedGroup 6 0x24a021c043017a0b3c02780030ee6094402083f7020e09cc61780d9074e03745e6839f0626308a06ec20d185a2c9428385ad185600bc61340d99412015401a81b3016a0a344794043817a0b3c169804f00061dcc12a825304a2010407c86d50c7e09ac24f8273022e0054033806500860e8c1ce8f310d9a1d2c722862510aa00bc06c831103ba2f3a06cc5850bea195406c815b043a181c5e940d9988a30f428c8c42817b013c001877301b20b6405e83f701ba0e8c1d2839704f2127c07e8aa915a643a453240fd80063cc4722848b09921b94303822281f3133c04140dd809e000c3b980d905b209e436a849f1506063c524817918d90366027804108320b3412a825304a2000c36a863f1c2e09ac24f8273031a005400c8a75046a291a05ec00314fe2ae416c8279093e2abc041848b005e1b945568519156d020e7988e44809f000c1fc804f01060b5c16882d50daa29c415f8a7e81071d7c1fc804f0006020c36a8ab915120b3415f8a788107095412982510082000c16982cf0106024e13986d50c7d013e40e875f0006024c02786d101b202f43c486b90d6e093c3428811062d03660018809100603643c4824f062d0366368837281ab2edc6d9812716b902f61fc8ca51aee107421083230416349c1d88c1c809f1d7c001884d017a013c41f88430c0a03543c4874f1b1e372206ac04f0c0a20fc1fc825b04b2045420e8fb709363552027c3f9103a1d7c6bf804f1c1d02f640e875f0006075c2eb862d0c52189442180d50f121cd405e40d5983a378c0598ca4817b0fe440e800304b609643538115083a11743058c7a8127024c42680bd01a7200c42180c98bae075a05ec3f90ebe2af40278afc81270fe440e875f15f62aec027c78904b21072020c003009e01045a24091802a003c04b82070135013e027830f0466091412080030d9a0e9c0ad809101da04640d8816f14590246027823300061b340aa83a70daa0c04048802f01261a3423480bd1dc62cec7a08fac817b126c122824101d604542628abe81270244017800309d2013c11986cd02aa056c2c283a71dbe1b5418786ad0486091c122824113ba03ac08a80bd0e961e2404987f90fba0322049c0030daa1ab411f82410d3a3884223878b00222e44049826f052a0db2064ca6b16020edc54540bd848e000c39d80bd0ebe423c3ef8af8817b1b5411f824110aa024c20b88ad062e3ce410d40938442086432a81790be90246027823300061b340aa815b074e1b543568243047e091c1228241213209d43a684870f1222a445589dd022a0882044c5e70685013e01a8233060208fc12080030d9a15d418a86d5017a133c0488093062e0cb41eb83c305ca24cc49a88eb122a053c0a681ad1ca6016c135804f0442022410e409390b600d483b8e73066a102c02980eb07de06ac0ab409180061b5418a82330d9a0c04356823f048e0914120875f0f123d343a583d912ce0c5c134849f01d604545348091012502f600186d50d5a090c11f8247048a090413a874d0f12216a049c1ab035a239a048c27101d615d401a818706f601ec4728f11029e06ac0d683ef0442066c42d862500d7197c00b404f82d6005a005c383121a053a003c49f09362e6a001c00b017a001c02086af1e66188c049830d000e01043578003012602f4799862300d6090412387830016013c234809104be118c27582130dca015c0158f0d0036036c2b281b90241000e049806b000e090412387830016013c234809104be03f405e86af00823ccc31180030eb208bc155846309ea122c67e828f159e0834602813f16b9024e048862f009e03f405e84cf0eb21b1c3528093052e1cb44da89ad1c4e149c07c875901fa02f426780910c5e1a943638093052e1cb44da8e270a4e039c00386af00823ccc311806b0482091c3c1800b009e11a412f846309d6084c15a86e500560a7a049c0910016013c23480070d5e01047998241048e1e0c05e823702aa0c3c10784eb04261b9406b409181221d6400580070482091c3c1804f1bde169c5c040918016013c2d685a10eb2001c12082470f062dba035c0bd000e1abc0208f330c46002c06484f5038e07ba027c0fd017a001c35780411e66188c12082470f06002c00187591b0e01ac774804e80d702f40038241048e1e0c00580030eb2361c245806b0dca36646ca85a516a501ae05e80070d5e010479986230482091c3c180030eb2361c24584f5099e002c035862f0ad217fc2908f0d098625ac0158f35119e02440de829f0822078a035c0bd000e1abc0208f330c460904123878300061d646c3848b09ea002c6cc863300d602460b58b5280d73c34131802b053e1332027c00b00061d643c286311b31001e05e80d5007a13c427580c90452098c003804f00ae024c06680d900d6102c048841680d702f406c80cd0016000c131802b219e015c27584f1007a034c0358091812212f45cd406b817a033403540918056015c01e8b9b11e200ac02b803d032a024409e801b04ce047c19e40d3838218cc0b78b6c8127002c00180d50452013c00385bb019202f426787590126039c0678f0d0c66149c4b589751e6a233c49281e3001605bc31980bd099e0fd42058203165e0edc7b64093801603541148263009e00ac02b8007007a032405e84f1012618cc5cd80d313ba23c40bb836f1dce)))) (q (q (q (ReplayFast.packedGroup 6 0x31e2056c393033a02cc16a821905a6084c037806d043e156c2ae80ad01a6132c2428635185a2a1c0748060815b087c2f1862d099602b431a8484833b02cc16a8219083e0b4c037819d043e07b403682d5083e0b4c1b7820283db0b4c16a841f01660864037819d043e07dc11481ed110a07c2114c06f05a6107c05982d50432067410f806d045107c654681f1173d07b610f8a87173a07b4597422986e2080e7b98202843f198c00b419d896e067404c41f7951232840fb8b3084331d7c31b81ef1941084e037806d0e8218a43a380fd04d108262ee81d683d301b402341c39006344a037c06f04ed034e2f781d6815f1d7c55c8d5b0a1235b204ec4e709da127c3af822b1aa101be05980d301662074037809d059a0b446bd81e9065e34ca037c09d058a0b3416882cf00da02cc30f827704f220740bb8c7b157601bc6af80af03ae203c629406f9aee1d7c279852f015603a46a98bf300de08245d8417790064292070c011089102b60708a8717b602b4647406d90d2213c059875702ee01b416482c7058a0b2c6e48afd18ce35e4038820f013101b60bb884f0166000c3ab8213038601b404c820f04320a6c65382d518f9086602b8e368387213c059875705a20b346bc809d87f209da036c06d01661d5c001884f0426086414d8e3f04ce027453d86ef00e609cc0e1409d909e02cc001875700e201bc6338b9505aa1d8c04e8c6507f2221c1bc8c6a843330cc0388a8e8427040416b829b194d070e5818a8f14be0a6c1bc81c280db05dc42780b300061d5c6448dc905360b5416882d70ec638fc6aa8c5f15a6370c13383f9110e01b46e683791771027604e80711579083e1fd83f9032d05de059800302ee0a6c08082971c7e38da0bbc84f0166000c3ab8251048205dc65385470a8614c4651820f04263f94188830b18dd084e2d08c9882ef213c05980030eae0b2416382cb15fa35e41fd81770eca14bc6f28213015a307a109c20917922e2c0938df282ef213c16380b30eae0b2c6bc83f9092e084c1638757059635e47038887059205da109c84f01661d5c16582c71af2381c4438e0f10f2125c2678671135a268439887b319b637cc0968b8a82ef1d5c70780030aba119c23f847702ee1a348448ff51c69083e64182cb1b45080e6388c7314fa22140f88c7506fe2e5a027c8810a3a013c0178d9c809f0dc4756804e83df005c33485d70ccd07ae6a2802f1a9907966b6851d0a16351c0178d5883c73ba400b41c79dfa005a0dcce8d037235d443d8d6e837321dc43a8d6c835312c476d871081bb18b40eb40b3965609ec059876d054209a406e880f035206b6798874c835318a40eb415582aa0c4c0b3417989c21d320abc10f082a0b620aac251048238e4188830b03662f9a06ec27b165602cc150826b00ca09a43b685450e1e03744048342824338ac00b40dd81662cac3b6884d04f609541288241032a1fd43ed83131eb902ce1a582550536213c06e812101ce21a40bc8155035206e41fc80b302ae06b20dcc255069606a42ae827b165606540bb847e8353134c0f241578aba11fc1288e9682ab04840bc886901ba213c1a5829b02aa18ac3da81a902ae06b405984151af222246b941a990d20d2c0aa862b0f6a048407380dd07ea08820cac6971f55055e0aa80dd0c4600bc12a82510ff6171a0aac12102f221a407380dd109e0d2c14d827b165609541288157032a14b40d4870f02aa20dc1fc80b3035a1eac3fd868508ae171a059c12102f221a406e884f06960a6c05982c71946222465340b387f204840bc886901ba213c05988891af106b66be82c71951055612a82510fea1f6c0aa41a984aa094434b87090fea1f6c7a84195805e157a0abc0e7165603ac27a81ff095a17bc2ed81f502ad05e6595834b04aa094c12882410ef60b2c075863e82ef095412887e10ffa05567068e0b1952223c1638d7c827f2fbc604888f1815048606e884f06960a6c434812105920b1c165846b157904866518a8f05ae0b4c653888f18f90376427834b053609ec595801701ba04840aa8697027e2a3c16b8711194e1d6c2a4413f84f62cac16482cb15fa1c443ad813e82ab095412887fd0fc22c041648ca881bb005c13d8b2b0c3e219c06e85dd100609a432f82cb027e1002090c0e7109e09ec595834b02ee03a407586530ef604fc0aa8401024207d4163880904d105de073801704f60d2c12a82530d6607fc16382cb0242055c25684bf0972121c1e7808e82af10041bc809882ab005c13d834b04aa0944075813f18b21ff43f08dcb00e231a209fc52f0a82023a090c84f07f202746bc875b0242188409f81ff097202640c081d9041104fe074806d04122eca090c84f07f235e43ad809d16561ed45fa8653015a3584297840103ea3554404807103fd037640790ba81b318b4315874e81670fe41a58b2b04f602cc5f880dd0eda036402340b384aa094c128824901663c9c427811f90d235ca059cc7904d202cc1db8d591ae618a407ec80f03ad03661fc80d901ba0a8416c8207031e2eba06ec3f9109e35cc3168867101e0cbc69840d987f2107c0c68baf06962cac0d881a917e207642eb81a4817b157c017855a809f2aac285851d1a7600bc69a40478daa0904128825304aa0a8431f4043809e010400180bd05a60b3c0498043008d024e12a825304a2) (ReplayFast.packedGroup 6 0x17e045809302020fe40218dbf1ada10742108211064e2f1402f812519b1040606480eb02aa1d7c6ee84ff1b7d03265798ad909fa2b32049c08b01261d7c0648101027e05565258eab03fe1a5c200809910121824420413f82020324049875f01160a4c49e840101320fec076837f156d040606480930ebe0404017869882030324049875b0ebe00bc080850f027e367c3a386b2827f010c43e887510e2351c6cd8d9d0656108c20e820b06e22fe41d78d34820300bc06480930ebe1d6c364808b1b0a11a479884ef074e06cc6018eab0142074c10587111a6e353c33e839509b2222a064c0930eb61d7c045804301d603245668115048a095c0288d8501fa11a41d3830b062233ea07ecedb0099032607580930ebe010c045850f093a3b6c026802f1585024e04580431b7e024c24f849d01d63b6c579804d822a013402884448127213470381f90e8e022c6df8ca1068e1acc40e8d8f107e3812045c0930192022c3a386290e82040407e8eba8203024c245808b0c5203240eb813f0bba1322045c08b0202024c090884d1c0d022e08080c90126022c0aa415788d20e9a083c0eb022a2bda045c747109a048402182ad02ae18ac3118c19036206cc0b0808b01d6041c57b41578e8e21343af8121005e367c28e8157097e07fc23483a70366028460c415782421d1c4268af7005e367c51182970086045402681570ec105de12d82570fbe1fec705415780aa133c234802107721ec20aac0c90ebe1b2404986b306e604fe31481d70bba202c18d8edb0ac1043e670837119d5040606480930c620404314802f074e043c442851903ae06cc2f9880303ba2ff2087c0c90c62024c24581010c520e9c0d9810f03ae17742f988030992130c0ee8c1d10320eaa087c0c90126040431481d70e821d1c407880b0ac21c2c13441018192040414b8458820303240498101005e1464447851f10f618c431b8ac71a96082c5ff81b3074d0406080884d194d04064268100820f386c08a408b8086022c10d82211c3210740cb408b811604fc10e41018192024c3a186310c6e122c277802f074e368c0d9851b183e2bf405081dd0416350c2ef817f1af20fe40808ee68193024c090848b0086213c3ad829b09ea18a4315809d194e307c31882bb036608c40b2409380de21a4064875f0d9201bc04984970086041c08781550a0e142c2818f31074e3a6c84c8fbf0fbe01b476f8af503ae014440581150d0a12fc113869682ab0e9c74d86310fbe01b46ef413f86460c4a087c1b30616043c0aa862d0c4a04fc5f28323062208cc36641558366075c2f9880303ba303c4428c08821f06cc3af86c90086141c28585031e621d3408781d70be607745338bf900a204540ff410f836618b43128a670d9a031e06381fe820f03240378093101e075c3168625085206cc18581070a0e0c545f441078086302409f8be5110a0c8c20e8371181d040626489508193024c064863102023a6c3ef806d1c0504060378093019218c40d98c170c5a07742ef85f1030205fc69f810109923dca080c9511a7d032603783a7019218b40ee85f303ad03261d381b306160c545f540b38ebe3cc422f409d909e1d6c7034093838e01be821884f0eb6134c6f2406d9e621b3423085750051011e30d81e2808701b402380b301261d7c037806d00860a9c36a8e3f04d63f0c16882cd07f220743a7809d1aed02b62338e4e8087024c075806f00da09541298251049202b402184cf1e6209d2056c06d0daa0a84037825504a20ee479887fb0fbe1d2c42682d71601010e02a809301d602cc3af806f00da0a8402180ad136202dc05c841507460edc55e82d71af102b603682a10daa09dc13488f51e421c4a049c06d09c201b43ba806f04aa094c12882491e4e1d3a041ce4b08ed01be05681e901260a5c109806f00da02cc36a826b1c7e040406481070eea020a083c0e90c6e127c23740c9820201bc03686d501260a5c1358e3f015a07a410980b301921d7c24f810705ae03e46d4410781260a5c037806d0daa084c0568101019202cc1358e3f03d203ac0218415093e09441208aaf073a0c4c54e40c9821e0322080c093052e01bc03686d504d2203c30f81d681931dd42ad40ad83d2024c14b806f00da02cc08080ad09921b4c247826a815b02b4064410180da02b40498297042601bc12882410daa09ac71f80150032075c316862502a9034e23b803a815b07a40498297042601b405985dd0bde1b4426487750359024e0368047016601b40378213015a034c049810702ae040440e8273038630c20abc0b300da01bc10980ad01a6024c08386d51c2e09ac00a801907263fba083c10702ee1d7c0ab41778eea043c2ad810102ee20741398c30820f041c04c4157808e1b541358e3f01d6127c64282d71505024e06980ad00de01b40598241008e1b54134826b1c7e055c0ec8093082a0de40ce86ef0dce32143ba82d701d62a0a0cecc7b033a321a0abc6d504d6006400a82691c2e011c3038fef0eea055c40e82731a2a30c20ecc0d3015a084c0378c2b1852067461282d305aa085453684ff0ab5067603680b307f2083c24f81018eea055a069c253049201b412a82511e4d02b6036825504a609441248f2707f601bc03680b3048202b4612809301a61dd416c810103621b5471e8bd701b20762069c63703de)) (q (ReplayFast.packedGroup 6 0x22c18a8d2c8117017c79886d500de1d4c156800700162134048804901260c2c0d982970086125c35f806d0f120054383808b04da119c724832d0782251c3e389570f9e19ac81640938616213431887df1a46024c70540919e620e9c7ab85872132078c36080c880df001c021800b03c2017c7988e210daa21342458121005e13bc39f806f1d360e9c31887df1b3e05dc7058469020e1fcc25e802b01e901be42681b30616028418a8bec80bf213400580070086000c3c3829b009a07e438282470d7e048415d8ca91946220c65540498366213400b81e3020215ec30d8c1480172134005805f01aa392424e8043000e057c79881650366120c1dc80910e7a00bc0248eab00b6025c03786aa812f010c04d8097041e0464103821117e90406310865f0bbe077206ecde7184213fc1068b0081ab010c003805f02be024439e8297005e1b040058049109a1f7c06a81b3006a077c185857b13a6275401488db122a379c73284ff016903560178e9b00da379c27f8b0100a204542438c4681931f7c3188f31005e05dc7058487005201b47598e9a8123010c003800b0092017c0af86c91e6200bc3a980910c62031c06481d70c4a18b421481b30af63042064c80f10161a143818268818f187c104865e81430774050817f04dd0246021800700be002c0248e49093a1aca02fc043000e002c024884d018e02443c3829b03f2091c35f82bb1952320c3ef850d00bd024602180070016012406380910e7e1acc24e844080df15d403740c7800e010c0268f3101150246021800700160124381867b1db612747c186b90f0e19e4426808b0e761cfc641850d08d2017e00b8ca28093127c24d8789005611ec35c84448017001c0218049009a3cc402f8789048e096436086b91f1a118422e9099088a00c42ba81b30122005c1858311001633dc2808cfa812311a40b58b5080bf010c0038049009a3cc402f808b88c2117484c8015006215d40d9806f8616053c4878eb50795017e02f884d0086001c024804d0d923cc4183808b018e01bc3ef809102c9031e183884d0086001c024804d1e6201b474d80918d0a06cc18a878b1a0203745f1408b88ce3cc43ed806f0fe600a40b289e11c9101be183884d1b9633fc342831510163d5c2c381d680bf119c34b8f4b1db50136001815f011d01260038043009201340038f310e7621343ed8dcb0d7e1fcc3fa8165064a0c2c680404d805e001c02f873b0e7e213400380431b1a01bc3c486970d660c1c0758d0115a60c540ab804c80df245c1838d0080bf001c02180498f0e213c14d8247057621a464440078116012400386370c62017c0378f070122143428d8da9159e031c42788691b91031e27783a70366301410581dd1aa217cc43f81d71b910246037808b0122445c02f8d871f82127434b8a4a81270c9418840918116017c0488049000e01bc6c3851b159e010c6d985710886024c84f40918092001c037805f0a2a1434562809100de017c024800701163c1c6c986310c6e13bc1d381b31d86082c0ee8d490b8e17cc43f84731b450246037805f0092001c286884f10d2368a037c05f0092001c31b808b00de00bc0638091019220fc06a849f093613ec0cb8bbd00563744224812f0cf633241ba8ee681ab022c024800700be03243188e490ae236ca064c02f00de000c02f8049000e18c431b808b012a36a428483a7159e06cc602820701a9031e00186310c6e221c441881d103202546a88dc50826170c1d390170e462d7204ac49f0c8502466f184fb1b8d01be595805f0092001c3188637011601bc0178da909a603e42848f31074e3214567845f03663014105862d14a6028404a406f805e012400384fb0a2a017c56d804300a2045402f8049000e18c431b808b00de0a4c388867902ca06cc605820b012235742e18f3280df017c02183f91ab6107419183071a11017e02480070116144c44285190a0e017c6c5802f1b59017e0458049000e144c44785190a0e07ac3af808b0092001c2898889111e1464283805f0eb63a9c364863706fa104c38886930fea01ba04ac0c700d901be6c4802f1b55017e0f58043083a0cac1938b5f1b6a04b466140498116005c024865f0c02017c037875f0eb61004364847103f60a4c38684690ad603ac24e86931b02154c565406f80be005c024865f0c02022c021806f0e32025440c856f1be1025604a8db3093e126c7db40958ada2c2c7db8093804e0452037c05f011607bc1e380170092197c3018ae514b2049c51e405f802e012432f86010c06022c1fc805f002e024c595806e812707bc40e8d771b8e085c24f849b00b600ac04a406f88e207ec40d856b1be1017e00b80490cbe1804045875f0eb61b24200847103f63aac40d849d0ad636da024c61f0c3a01ba012cd5909fa353a003c0430116024c064805f00b60a0c0128007012e026c08c8196800f016c00780490ebe001c6df404980562cac52581ff08ea1a1c196871f0ae23d8a012c04304ae009404b809b0092040c028820f084602cc6ac40c981d6032408a804900a202cc6d38ddd0a1e3642059c4d3212d017e049808b00860fe4080805f022a095c028841d1ab2351c27c8d4e80bf0fe4049808b00b6017c3af875b0166292c75586b303fe1a5c34d8edb0d26100440788410c12026c01282ed1e4e15c466783271ac5) (ReplayFast.packedGroup 6 0x10840d2818d1719011e0238007009e0fd41fd83f9041e021c04881091a0d024618386c70d4a00ac213868d050619dc4998f98810f013c0038047109a0fd41fd83f9041e0c1c084805b17561b54683828317760d1c7b98fad003a026434689331d6a125c26b8945086e0f042b6809080a315c42b78450809f011c02780870fb620643458051012e0a5c1a38ebd00b61b54196826b04e20bc43d090091ced025e1838047009e021c02887db109a001c04b81b3077e251c4ab8d0f0fa2077c351857509c211fc22e4097808e013c0438051012e026e3ed8089074d014614d80508113213404d4087810e0224027884d008e0c1c049809701371f440ef85750851025e7b9864e81270c1c426829b0d4a054c0374087809e011c00383e3084e1a3404980871ee5024e02785f7002e011c00381ab0362042410d8187032e0cbc40e8e6105d63d4c1b24091802e06ac0d881090441022e2c185cc8113011c00387df07c61a34213804f060e017c043c29b0d4a1b1c48c806e80bf11fc7b983a7014615d482d404f909a011c02b804f065a00f4183912d065e3b0435282830cfe099c14b806f135e255c3eb85751e65014640c87db109a1d5c028806e809f013c02f406f8d4a422a02fc057000e38bc02f884d060e0eea02fc2971c6d011e143804680a33fc44494047860e011c42689d10776013e1cd8946808f001c1fd8109008d013600384e2808f001c25c83fb07f224f2012c46720e9006e3648cb8800f009400d8047000e01340b281bd0b061abc1898160809b001c01e8047002e010c1858315009a000c3af879109e6393c2c0806d1d52013a026c3150616001c01e8025109a011c00b804300a21b24798879109e6393c2c0806d0902120c026841d00be075c40586850d36097415b8b4480bf348c69687db110620dc6974051909a011c00b80430eb621a46918d290f0e057c35f8cf51a5a14344418d010e0a34ba012c01b008e005c003804304b20094001875f0f1200f43c883a709e6393c2c0830b00da392424d804f0646294c2628f0d015e083c111404f909a34a468e8d2503ae220c4018d26804b09640238007007a00943ec87ed064a013c279806c809f213400d8047000e010c3ad87870d4a21a4694830b0b06101a012c259109a011c00b8043004a01343ad878710d221e46bc404d808e005c0038791074e16041858315109a01346918cf1111a34b2026c1d71006202c86087db1a3e33bc4438d2a804b09640238007064e0c8c0128791074e44b42c0830b009a075c401880f09aa1f6c671404d89e63cc480d4025909a011c021875b0f0e21a46948e0d06161f242c18dfe8037011c00b80430c6e006c02882590f120094210832b064601343ed8697106e0a02026c3071a3d0096003804d0086006c02882590f12009431b83fb008e005c0274051804a006c31b83fb008e005c00380430846013401d8ea9009f00f43c8806d109a16046b78d7303ae1f6c1ee404d804a001c2794025803618dc1fd8047002e010c427878704b2108c08f401b8c6e011c00b805f00de1d6c02380170c6e017c021801b084601bc195802504ae108402686c9009e014408d82930fb60652028c1690919013e02380170c6e017c037800700a2013a037c169170101460d780e702d22e4a027c05f0c6e011c00b804f02d228ea027c047002e18dc02f80430036108c19580250842001c077804e804b05a45c1401b80be06bc31b83fb008e005c00380431ada2fc43ad801b019a079455b401b835e2fc46b6803b004a35642858ab700a2046c04380c50196030400d80d902fa04f202fc63707f6011c00b804300be108c6b6875b074d017e02f80470c6e0fec0378017060e33aa037c3fb008e005c31b8d6d0eb601340038325225a06e46b787db1a6235cc440880f1af6075c044883680bf18dc1fd8047002e001c021842106560c8c1838d1d1a3e1d6c440912d021e3482026c63707f6011c00b80430ebe35b42118327002e2e0466c812d1bdd011e0038047099e00ec026805f005215d43c8405f809a001c318806f0fbe031c0458e891f7e37dc312805e811715ec6fb8625228a1622037c7df009a011c2678631000e213470581ef0f22186c32f81e30bb2180c6e585891796037424481730c2e136c0da891b12d1017e0eb880f00bd013602384cf00861d6c026806f109e1f7c4348e0c80df001c0238043099e013401d8631005215d42bd88691d2e027419281ef1f5d011e0378003008d01be3ef884d000e00f4279806d00dd011e3ef884d0c62010c3ad8869008e01bc7058e0d005e04843c38da5048e09642348720808f21a43ad884d011618c4003804301221e1c023809d1bca20d4278865e81231d6c00386a90d7e1b0c560809d1bca0fcc31181e2808f21a404586970c62001c021858b0f0e1a04341809d1582011c386408b800e00f43f0808b109e13cc036856f1ba5022e3f08631000e010c3f9806f09e600bc3ad88691b4a383470584690f0e048412382590e4101be3188ddf018e379a02fd12d1a810126196832f06a5002e00b860c800f001c021800b03c2017c7988e2100921cf439d880b03ae189438b84650d8200543c480e28093017c4268007001601bc04881b30616012404583151a462fb468586370a122234553820b19e1022e0058007109a017c03780910616))) (q (q (ReplayFast.packedGroup 6 0x1a5c02a812709a603ac085867100021d544a6818f02fd049e003801d0fce005c41686971ce211fc29b870d011e049c31484a7096a36e2080cb2b000e00743f3801711d620b434b8e8b0ed216f42268271050a3aac29f88cb092e212442c8855065e0fd40c0857f003e040403e8079030e039c075821b096a129c7cf4181860e06cc23c401d800e20b434b801d1d1616f424b8180831b3cc42798ffa830323ac13882851d56063c03d80e70302007c29f807c830300f427986f282f30a1475582eb1cc2063c7c24159922a17e43b3814c803b007418286a50af626644ea89cd122a3ad4768815905c9007600e8180826f001c196832f026d007618386a510a21a5c003801d0fae26044e68eb5225e0cb409bd01f050a134c048401d860e1a944288007105a1a5c06e867f0d021abc00e82e705d61ee43ec87cf139a3ad489783cb009238fc09b87b6803b0c1c352885105c23d244eb87cf0b22167c2fd801d003e008c0bc4181860e1a94428800703021f5c3e780dd0fb2106a0c0c697130a21440bf89cd1d6a39820bfcb2b000e1edc14287551c8619c20bcc179089105f635286dd1d8e402a069c4e301a503ce418865d1e7a105c3aa80f3118905ee00f82eb031e0d142d3813a82f312cc00184be82ef119c23486ca812b125c04a41738d2e20b45958fb2813f18a404f40bd8d4a1cb43998755109602f20b1c46708d21a62088c18f01d2067c0888a4682c3133c711415f87ea10440c5836082b7008c74d83a708d215b47df87df0c62100a0abc07d00ea125c073855e82a70154075849d202201da05ec65d017904fe17880511ebd04f623f8fe4826f0b2c15d41278bce17cc435412182b6087208fc07900ee09c40c3838682332124645409381261e6436e410f81d21252083c4cf1fc9040e011868d0869031606287ce81eb113c7508268808705bc02140dd8aea3d5a06cce55052643da06ac6d50e921d4c00382b0819b15ac1ae40c78d523d5a058c2f10ae204ea04dc4270ae220ac09d404d8d1e0132039c055006a075403e406f892e128c3cd404f8d8e409a026c5711e5e04a2023c2710daa09b2021c189026d001e0238007009a013c00f82ef00862064363809b0d16031c398902700e601bc49a88cf0bf226fc09d87a10ade1f6400b84850b9d01be05889af0086013c0268e9512160ea403740b1809a010c17780b0818f013402182ef134602c64e180928087010c027409b894605ea027c04f009a0bbc04989bf119e391a049c8190d161f6c3d0408b8f42022600b87d90b9d013e00386c90ed6013c04581a901b2233c49c80890509022e027912d009a3a540268007009e139c01d84671266135c0944089a25a0134030863c809f001c3b586c9008e0154045832f050a06a421380210126022482f804e81130ee418380888127013436480070ed6022c197828503521a3c0238021084e254400a89d309ae3cc42708e3b08c1022e003876b0d92013406c8f491d6a275c4a283071a1e026c35181b309c24082026c04d060a022c04980c705ca3ad44a280070ed61b2479884e1204206cc07d409381160134182800701aa3cc42708e63006a024c05184610aea003c00a907921c5024e026808b060a011c0038e63006a119c23b842701250276273803a812700847258955119e233417280552259022e021804d000e1b1c3ab808b135e03ec14d8f888117013400380fb1da601341828047000e015401a8ed1189641342ba816b08ee07ca026c007009a02c406380cd053601bc4d789570d4a024c04e87d9002e11fc04540cd819a01340238055000e0c1c06e89d302ea00fa067c4e1213100fe79884e1007d033605880c7009a011c00383b9060e022479884e1007e274c26b80ae818f0cbc00380c6816303d405889351cc102c607a80d5016102be34680ae8163010c06c80f51656010c06686970bf2011c0268055119e24e405880cf0771040602a80e9031a253207fcf3102f103d6003912f12663d244c289d701ea031e02180c681eb013407a829b00dd03d618380dd81120e9a06cc6c9009d013602380dd01ea06247448007009a010c3b584e700360acc629912921d21d3a026ce3f07f63a240238007009a00ec2338e4b12aa257c79a892501b2037c07280e70356080431a847e81eb001c27190a680872cac02140dd800e013406940d9852e01bc15940d5808e0fe41398e611ea6021a066c69d000e12c43cd80d5126a233c2fc89391656010c06780cc81ab001c258869d1cc220dc88740cd8ed63a9a027c307009d031680687a4809f001c021876b05ca0cbc142890b0329010e00380c5065e03344a3830710d23b5414d80fb065e3b5414d8e3f109e0fe41de81ab052e010c74485dd0be6036c02780e4819f0cbc1fc8047000e007c175818f010e04ec1b282710ada205c258871480870cbc1fc884f008e001c0218ed5077a0a5c14d81ab1c7e3a2413780e501b63ce427280ff10ce10840c68bb2819b03147908e6081973b6c258856f090a1102064c01902c5031685e80070d2e20dc4b980c9018a150c04740c9906e1a5c4b980070a620312063c6c90ed60316142819481831a7413e82f50bf902be25180211c65028623b844081131f7c044409d909a0c1c3ef87ce812f0084251843681232cac0e74087831e3fa2027c047000e010c07f80cf019a) (ReplayFast.packedGroup 6 0x105c48888ca8137007404d80cf1cc207147a487d90fba275c07ac3810b95026e18580fb006a02840038e71003a008c2b882f11f22197404d84b901e9026e1788055013502862588edb0141026e0c7809a83db0bb43ee8f751cc107ae70a823683d31ffc29781e5856239fa0f1c47f03c3160c0f940ff856203fa0c5c4b1102e206c73881fa801300240c5409b8046026a039c02100e5077e2b78f7e827f1a2c09f41dd884e2362058c0230161054e010815282db0abc0b641d984721a5a0ebc6dd05d1075602a902a83a7007c7c041cf8d4a2662056c4a301590276001809c82a320c40a840fb81f6034e06984e320ca0c1c01d8611004904160828024839303ac22d411d823a07220e3c035087107165008024831b1b540c6416189a6058204ac737002d01be04a806e818715b406140b3899e02ca0e1c4d306d5012e025803a837315b486741b58a7e07120d8c27322a906be62a802481bb15ec06e41ad9d363b7a0d4c68f20ad069617c824b05f9062e02a8003000e19bc213879502c2062c4cf419f9c921a3c35a419d884e0084466419b8eb618c4448418b9e6a23343398a5483033e8c196813d803e063c7c28e94826f14c42a180a4825b1d6c2698670824b062c4f141018d8a050a07ac1090abd038e2ba854c81af0094182890b1d6e312a05fc3e713b9023e00184f5011d02a640f82ed002e451c3d040919036020e34782ed0ae2008c0c587a7218a02c202fc0031c9d01064cb80d2801b007c02a800c804b020c00e80910daa0c1c0038f310082005c3f3816501521a340118025122624cc6258f8b1f2e39847348125025a3cf40a98ed8804b008c2138f3102ca0ee400b84d70bc201547b9805f20b6009472040a98122020c798804102ca06cc1dc80070fce005c183869d075639242e68055088e41042ba800f0022244c82d846111b60cb426780be8083020c798801d0daa0c1c0548e9b0852161c020805b1f5a24cc26b80d70d3a00ac7db8b9b0d0a12ac5cc40d78d1a008c2b6808101a310d423380ce808300740488307000e007c02a8041015e128c4aa895f119e23bc1708e610e26043c1738831082e0e2c1c4818721dd01060488055003e02a40418f31003a1b54003869d0d0a00fc24f80eb01a244bc49988eb1f0201e403b8377082e09c40c3883101820e441c682f30f5a035c84c847b08fa3c9c020874d0ee6097206bc0c110621a7421485870b0a13a4017833d088e11042ff80271c2e2e44465876f04b903460488083015200fc075801d093e1a7402a801f0daa0c1c003832d065e0344267802f088e0044013804704de03d403c82970e8e239477280bb18a20ebc1cc841715790346418803f01d6127c34e8055003e3a6c03680d102de043c0c488e9120a430a068c03f1d3601b4418849f0d3a105c068807911ca233c1d682e081a310a42c385851d363cc41388047071a0064008819b054902b624b849f014102a60488083060e007400383150af600d40d98ed120b6244c4878f73065e135c75a8055015e20c47cb828d0d3a0b9c5078a070fee3f42048c083060e0074896912f126624d426b891501220274727802f1c9200f47df80a902d6052c0d5912881530074041912d225e24cc47584d70122027472787911e6200bc34e80a90b0e3edc75c8fc701ad02a662d9102813b109c0568e40812300740038ed909ce027423380d30d1a008c21984351c6215b400b4083860e0074363800310a21a9404187d713a60124069801d0d8e1a94428830701061f5c4e98049000611dc048801d0d4a214418380830fae274c4c280391d36133c363829b1f12273475a88eb11b6000c003846101a219fc0808e690fd2007c02a831301c619dc14686e10dc602a403c40e38536001c0048a0d207e1df41ea408381221a9400e80030d8e020c06984e3084e1a34011803b027a08ec233856d12aa10d2041c57501223d5c33f86a510a200740018307000e038c3ec87e71e9e274c4e684d7130a3ad401c8fad099e3f14233808281c715d40488f570d4a214400e8003060e038c08089331e92135c4c289d700721f3c267859b1f8a11dc34680230b2210d2080c6810cf20c1c00382e11cc20992071c01d0006005c07140918d4a214400e8003000e02442ba857b002e1f9c071c47f0b99024618387d713aa245476880fa8093109c3468676803b012400e8933225d01260808697000e0cb41978287026e038c595901f0f6e0244024877901d60aec122822f10a20c1c08a8a9f03f22a9a093c3f50439040600e8933000e20b434b8e8b225e038e1978284813f0cec26a4085802e16c200ec0071656040400e876903190076080801d130a1a5c01e88510d4a06040bf8085000e1f9c00b8e490b9a15d44c040858202007401e812703020c1c428834b1c7e2cac00387e7130a135c416819d011e13c4271849d033e1d54338829701c609bc04f80851a020c540b2419f802e001c41686970a6e1c3443585dd06350676352803d002e119c017847f090614e433687330e520a5c3aa80df01ca232c08d820a8303001c00e87e7105a133c04284d502ca119417384d10701049e35288511656001c4c284d7105a1a5c623898d02e63aac1c284970e1e01143aa84670e5619b48164101930a001c41686970202049c0b9838509a612e2093c85105362cac47588db130a)) (q (ReplayFast.packedGroup 6 0x42c02a803301d6242c4998935119e135c4c288eb0bf226fc0538755014216dc0c889e9093a15bc72481f28143134c00f85750e5a19b40ef809581de07ca044c0670aea015401980eb00ba01ac183890b1266261447584291eae134c14d88510cf219c43aa80a680cf015401980eb00ba01ac03386a30d4a0d9c08587690fba0c1c04489cd11e61f44424909b1066133c14b80bb075e44bc49984d711d6313476d80a6811301ac08583070d4a1da402e8367006624ec75a8c4d035e3b6c3db40678066017404480a11092446c180806b012a217442d809901d6160c78481170066134c56b8a9309ea06940338288814301ac019805d0112025404c80eb01420c041d3858309a63c2408b8ad71526069414485d120e50286019805d011225843e987d9121624cc26b80ef0b06172a04ac30712c21f5c42883a6811301ac0198089060e3a744e989cd09ae261475a8c4d035e3b6c14289ed09a621440bf40898fba01740358033013202243e987cd060221240508f61014a03e404a80cc81f306fc208907307da007c2b7818f19e5033607581170c6613045754095879e176c04a40a18fba02243e688490fa60c04019802900d6026401980eb00ba00bc0f284d315ba332c08b81bf034a41ca044c06b01321f7401980eb13a627544e684d7130a23ac2fc8eb512a631341ff830105c60cb40c58089005211f4017811515ba134c0f2408980ba3a6c03580990fba076402a803301d602cc899856f014e06fc20888ff0ed20fb41f4866d0231017603580330612033402e857b014202640858f971e3603fa02ec06b0066017404c8f9712663d2426b80ef01f2042c4eb808882172cac35186a50ed2031207cc033019a01ac02e80991f2e24cc26b80ef126a17e446d803500aa03ac2ba81c3021602dc14b8141068a04b2044c0891cad01760668033014215d402e81c308ce067a02ec0cd036600cc01a80eb06122cac02e40cd861201ac01980cd12663d2426b89d701f21a9407f80ef001603347a489d700d603e435288cf12722cac0e78e570fc63e8c196804481ff15ec74e40f98ed2063207ac0330fb21f7407780f51c9d03be23381931c91033671f8b2b079605b2035c033000e01ac07380eb01de00f40e5406b8fb6001c07c812d05da01ac1848f97119e3d244df89d7138219ac337882f1cae212c2ba801f0f220154846406b800e03e409682ed00d63e8c1969143000e06c440d82ed0cb501ae00380f9025a00cc02a80ff10361f6c0198b2b1e620e9c21481ad0fe618c42c2806b0d0a3b6c24e80cc80d71f6c3c785dd100a01ac70440ff89a603fa096cb2b050a209a07fc75b10961a943ed800705da206c07f889303360ff44178583218d03fe4f989f71e6a270c0ed872881f31f6c0038033052e0abc15884d30d4a212c09689af136a255c4828eaf0f9e1f3408580bb06020c242ba80310356408c0b38019068a0a22062c85b0c7102860758055006a028205ac01f00661a3c2b8849d02a610dc0c38189031e135c2048285138a0e34177899a814f007c59587b7031e2532050c1b30616001c0a789131d9e236c4eb80b7016a073c3b480f881373b2447f409985ce0bb40f640919c7e0a240c089ca8107056449a404585da06c409e818f0f260da2019c0a11656026c01982850aaa020c3478289003200540f480450d4a212c17780cb0fb6031447f8301137e044c82287cc81071a5c41b8195026e1c52022cb2b013600cc3f182850aaa41640508143004206d419a8427006a0a3447981d50812423417382ef106e0e22019c09b165603fc01980fa806f07cc0c185750fb2212c13f40338106015401982eb0142008c213908d03c500ce041818f05d6028401181e9165615b409d8901120e238c2fc8f350226233c26b88eb139206a434b80fb00aa1a94425893102ea0b8c17085790aee00cc01b832d06660cc4181809108ce11b40228099086e125c25084990baa029c33887550eba1c4411e82710449029e02a8297014e2504134409980aa19b42168733014e01da048c435086219b43448691094212642ea823d05321d743954083813612e435981ff1d56061419f83db078a020c29d8155013202440d1822081233aac25c809b030a020c0aa809903d202840cc80910ee1055675f85510149020e04d81ff06823aac25c81e901422cac0aa840103ea042440b8083106907a60f881e901f507c605084b91d5605cc87b82870d1e205c0288f6283db0a1419a8e7883d307b4175818f03d107b6738809b16560a1419a901f081639542aa877708020e2434d87ff05f60ca446541e980aa02840108e71084e2cac0f681f703d211c4386868f016207c433c8901120e067426b87dd1c7609820f4c05501420084738842701362cac0f488cb11820f4c1e883cd0792423413781f9802a37020fbc1ed004239c43ec81f10eee11c43f38271092e15b403e90d9027507c6065868f016207be47189c90f4907b640b882d01961a3c05890c50f4d03fe3b580fe83172cac13d829d04d1032e2b880ca82f3238c4e48907120217840ce866f09621e6c0c587a681b30c1c00e868f004615c448582ef086e05e446784971d45026e04d847f003a0284347856f03da036204dc09b01b30a140038e711caa100424b80a101b2008400e868f01f615c421b895f09ae23bc4e2810f0cba) (ReplayFast.packedGroup 6 0x14cc14a811109990066175800704e61b1c0c7801f00aa04ec48089071e6a23ac03a8e2900fa039c24b80bc801b063c175801f02fa1b744d78905068a164c09d400985d601540c7800704e60064170830105c60cb435286c7008a00e405284df09ba133c004867f0cf61b5c06e8f5702fa1614006826700c200b4223406185d600e477c829504a2103c4d583e9037e05bc0748a2e801b004403290e680130bac02a818f000e09cc00c82e3065a00e405284cf0012003200cc01f126624d447585f900fa04ec24b80c2801b001c139818f05d6007c01c826f002206e409d8901120e233c47582e11c520c040df841107d10026003801f0072212c00486dd135e00640064045884e1a342b680208073011401c8025060e1f74025405d8cee1b1c003404b8ade026c4854045810e009201cc025000e0c1c4858933130a0e9c001854b007203ea010c0210946235479284368073041c01c40378266007c0118c468067007c01a8055003b339c37c86751199006e15a82a304b9001e00e80070036272a003c007006e393c01b801d000e0ac4096803301122cac022826904de01ec00a801111ca23a447780b305d64334467890512ea03ac7cb805d074d00de00e8007056204b40448b2b005e00dc02a804504d201ec47288e9119e3cc400c874d033a1c1c0334045803a001c158812d00660224595832d05d60b8c49988eb00f606441358497093a038201bc02f003a0ac45958e3f1f463cc401e875307be0392003c01f000e00cc00e8b2b008a38fc157834b0fc63e8c175818f065a00f417189351e9217e44eb8345027600dc01780df0096039408d81c0806f1a9401b81b902d616a400981cd207500de01b81b6808b00cc07584d300aa007c0038089165601144da8e2711da01ec0478061129a01dc3aa8497093a1c54035882d0a5218c47249116811f01144da88ed00f6389c003803301d6134c02a80891656074c84e849700d61c544b2882c803b001c00e4089800e1a5a043c68b000d01ae03d801b000e1a5c233806b2262043a03dc01b003e015401980eb04e20a140c7807480d7119c00d801f00aa00cc07580070d2e2794030c007003a061c0c78335081220dc1c64045800e2cac02285b70066006c02a80eb0d2e007c0c7806111d2064403a8497093a09c47bc844880c301142db801b052e001c34b803316563c840308497093a019e17582e3065a038413740619656001c00e801b008a0a5c2db8019120a3c8401984d300aa03ac0c888e511de3b944ba80b700ba192c2c1834505d60a4202ec18f003e0d14175817b0a7a04ea00cc9051e4200c401a834505d60b8c170832d060209bc00c815d1c3e05bc0df40458066134c003801b00aa03ac34b8b2b008a1d543ad87b7105a1c3c2388271092e018402e8f21120a007c053818f11ca3b9405d80b9006a0d1417582e10276408c2c1817b0a79017602a88e911ea0172030c05512d625b47728ba700bb02e40008078808b1a9401984d30ce21cb4424884b0cea018403d8905000e20b400d801f00ce011402e806a808b001c4168033003603ac34b910f008a125c47789750a49017600d801f006603ac02e818f068a0bac477813b12ea1694294407b920a3c84003801b003a00cc23380a500ce01ac0bd8289066a07b420585d121920fb2035c7e708360592033c03500190186003882d0036015401980eb11d223d405c8001008a017600d8055006603ac00386971656063c0c88075092e09c438a4045800e20b400d8055006603ac00e8697050a0cd4205910f1f3a0e3200dc007003a00cc3598185052e134c00d805d135e1a940eb80450e5901767908b2b000e00745778142808b19b40038173095a12fc24b801d030a2cac0a1803315de008c49984d70866119c23480a5011e1f9c31185ca8037001c00e81851d561a5c0198b2b0eaa1d6c27b4007803607fc1968eab00662cac00389cb0286061426982ef1d2a06944998935119e135c4c285f9137e075c022868f0ae2008c094843701623d8c234850d06be005c61c40459db612fc07890fd0e29001e003801b0d660a5c02d8b2b1cd224cc26b898500ba1d543b486a510a20714022877f0ce21f7473a812901e1017600d8b2b1cd224cc26b80d91db612fc52540458066006c5958e691266261426b86b3052e134c42881c50ce21f743aa80d901e1006e0228307003627a4048801b008a233c49c893311d6019c71f805d0ade005c1b3808900f6018442881c500d61dfa03dc18f010e069c03d83f5037a333200dc04501223d244eb893309ae019c00d80f5038902262b780911266135c0448edb0066125c077844080d71f64071404581223d244eb88cf127224cc47580891db601740338e891c7e01ac59587e303623e8c157810b039a063c19680db008a039c81d807b0026184a048c0671c7e3a541e5899281130bbc00f80671c7e00cc347849d0ae2024421b8f410795019e04480670aea01740358b2b1d363d5c33c80a10602025414282891c7a0cd472a840b221e0e3400c80b50976059c0d081be812b019c05087c900ba15d47ab867900d6022404c8055006603ac0d28095019a029a04ac18f003e23a43e38905027615bc04a40cd8ef2063c00f8055006603ac595819100ea125c24e827101fa1c544578a968143017403385751eae19e4214806b0112))))) (q (q (ReplayFast.packedGroup 6 0x24d42fc8040802700240b580d70072002400980070006007434f857b006200a4233803502d60c240a68913121e3c440ba8eb512f21a747cb82e7007e04c47ed8a050ba500fe004857b02d616e42da8e99164e18bc4188fd2803b00240098007000600c42bd8029006a0074004857b02d60c247628e5a803b00240098035003e015424f82730322239447788cf1352027c40b801c806300c401cc0090ade15ec0b5830905de020c48540318012001c00980350af605ac018814d1226243c75a88eb1f82000c7cb82e505ce0bac196869f0072000c4b34039803e03ac0878409023d004e004801308ce00d42bd816b000e00c40a6891309ae11dc2b6810280630c240044013801205ac06b800700261a2c00487dd0612012a009c0070026405434680310012109c01a857b02d60c240a6891302ea1a7c352805c806300240099015004615b40b5800906120bac2fd4013801205ac06b800900aa007c01a816b0072004c01887dd0d1615bc177803e806300c40dc800f008900c601883350085011679884e108c1010e004801f0af605ac18485fb029a3ddc17389131d9e061c0c485e113ae10243398e571f9e0e2a018c009003e15ec0b5818f06123dda009c6a50062004a01fc1ef027100c6004857b06120ffa009c0090062058405286a5007215ec34e803f066a010c0dc80c30026004424b84af094a3f54184817102fa137c418812b1139010e004803102c2007c01a857b02d60c242fd8f7711a205f417381870812093201fc0090062058401c86c7003e15ec0b5818f04e60d140048055006a240448380431e2223ac0a480ab00e900e62828031801215b402a8035000e1a3404b819d12a900260248009074e013401c8031007e03b40df80e7008a001c004849b0102056c4aa8411119e396c0a3403f807e013602280090072259c15886d500b604741a08e9b035a1b342c28ae7173500fe0188045000e002401c856d093611a4040895512763a6c366815b119e25b44bd8fbf10b6396c593840b007e133c0368061102e20c43ee804c80c3230c78b88c4807f01140cb8039037e102c004885b0a4618bc09090728063002401f8045001200e4213856d004601844aa895f1276233c471897b1cb61a7c46680311f7e033c233806302de16d409c85b90c6a0bbc3ec885b1db220c420588c280c7011401c81090375018601180070d1a15b400480d0808b00241d380450093002401c84f320c9011600f804501d60154003849f00c2018c03c88e511d223ac08987c7120a2484024808100ca18cc0c4816f226604cc0fe82050d3a0b9c0d583f51fb6002401c833520ee0fbc1f4801510920c047df87d080cb00e420481bf00120cd483b83ef07d20054424885b06023efc89e4063801200e402c4061800e011424f800900720bac0c888e511d2233c48282e305c20d14196830102de403c0df81f8808b034c00480cf007e01142338f6a80b309c42aa4049801200e4158404580aa001c00480391d36033c01f8fbf08ce15b425180af12be23bc471810f037e011420480490fb21f7c76c865d1e7901262b6801f080618bc110821d01ce3e6a022c01f125900b61b48363030e049a013c4090441003600f856d210d002601080fb0042002423f8009000e1b1c23384770d4a109c47b40098042002401c86a5001a05942c186790cfe414c00385630d8e009c02489c5028602a4042400d9d36002405f8009000e009c36386a5007215b40118049120e003417382eb08160a0c19a838905de20c2006c039027204ec0b78187037e104400640278d4a00e405284cf03ba4054177809280130024010c003000d002600481e080331a2c21385710041002635280070d8e0114004801f007202942678335005a102c00c82e705de030434e883107120e2c1388277030e016401382a90086018409a90c303721fa43f2893e80c31a7401c816f0cba133429984408087015448089071e6a23ac03e8075092e039c07480bc804f016401c8009000e0cd4016840b00320b9c17788310716061c1c4827704e21a9436380450182029400f84cf004e23944748f35120a1ccc396804310921d5409a8eef0a5e030a02cc0390012001c19a802d0816006417382ef10620e2c0c3838904ee09c435286c7008a1a7406080a5003e133c14b802711ca23a479a8905008604d479b81b90d06004403140438072102c0b781bf0cba133407983e9021a1f9470a40278d3a0154056807c803300e40048007066a00b420586a50d8e011405284cf00860a5c154829d00b2240400c856f0372030c0608831004e1ffc09b88cb0fd21f9412e40598d4a00e479a88cf1dca1ccc1708849060241cc0d58c4f037d010e01c8009000e0cd4016840b0d4a1b1c0228e9b014a133c02180190ade06e406180c11062004401387ff026e09bc13388cb0cfe09dc3f487e503d60972021c6c70d4a007c02a80391202241c79a88cf11d60b8418083e907d606fc424818901d2043c39486e900e900b63528e9b00720294267884b02fa1f7c36e87570aea03744d780c70cfe255c48287cf06020324137829d0f02010c01682db00b2350a021c0c30b1e16343ff8d98805b00e40218f088033007c01c813b0086061c0df800d8cba0872004c6a50072029426780070d8e09cc0228009052e0a7400680190372030c01680270ffe) (ReplayFast.packedGroup 5 0x6400980090002050c33d8337084e021c08082ef13650066004800108fe029426786a50026001c00c80271faa071c47a8ed31ede15d424b80ad088619e40078f32804f0024000847f000a004c05284cf000e009c20586a5006a005c18482ef1f2e24d47a4891513ae07cc2ba81230fae395c0d588490fb208840aa87a2804f002402a86a5006a1f6c36e884b135e26d44d689571d5e268486587cf0e62013c0a28071016d006600386c70031001605284cf00260004013805105e21a940008017000e021c363813f137e271c79a85f90dba00a4002823a8053002409d8125030e042461a402780aa063c00f82f1002e001c04386c7103e09cc01389c50115009e47589a5208e055a009c0090002004c1f18023084e00d400b847f0052028c2ba802d0d3e174c184890f029e3e2c0d58109004d00b600480291e62000423f84e108c200540038013002e259c158906d0daa035418482eb1cba396c40e826b07be24d44678271122a24e47c5802c8053000423f800700260f8c05284cf00520cd414180090d8e1a9434684271366077417388311ccd00a600386c70002004c1f1868d084e3c04004401d8012008c38e40138002001c037847f00263cc42708461001e005486b801b066a011c871800900aa007c01a842700e606748468955025e025a00dc00900aa007c0c7827300fa239447789a9056200cc40e8ff68027002400e8575000211fc003806f00aa00d435280a5099e3f54009801b135e255c826879b026e054442583090fad0076004800108fe001c0378055006a028c35280a5099e3f54009801b135e255c826879b026e172c0a887d910960c243e7401b8d8e1a9436e87e701e5004e363800100de007c0c7827300fa23944778f3519ce26a436e86f90dea1f9c40b8318800300e40128000801b0c240048f11029600f42798bc68003004c000803f001a000c872400d807e00040098837001a006c02b84bf007a2e6a00dc0090612058c009816b0ada008c2fd82e709aa00242bd87d90052393400e400d8012004c0b58001106e1a5c01f857b0612003401d8029005e11f423d8e7d0d021a0c0208ac103a2189430d84d5013e0b9c17982f5126a3d2400d85f913ae1d4c01b87d500d100ee00483090026000441b86970af600ec72684f1113a010600486810f1a1624560400d80120c2400f80130af605ac2b68177001a12742fd895512be079c17388cf11c61f7c1728e6b0816420a01fc01301f50076004857b0b7244ec72b4001803a0024009857b02d60c241758f97126a24542fc814d0296265c1a280010356311c4c3800301ed00c60e090b2803b002400982eb1f2e)) (q (ReplayFast.packedGroup 4 0x414724400b801200141858001004a449400481b3006a002c0a7400580020014007800700060044029869f201e0ac436a832d05d6396c798826b1266233c13884d7134a24e400b85af000600042b180151f82004c37d401780061b543aa875f0189004e00b8817103a1f9c42d815f1189004600480350002004c00c84670022392200cc005000e004c007801580121a2c00189670562016c36a801b05de0cd41358fb10ae2207c0d282711266427c2dd802b134a023483d86fb197e147454c4013800a001c001800f0002259c19a801d0755004621380230e0204a2007c005000201540758011001e001c24f8013002a23a43e380ee802b002424f80eb00aa00d4158801311ca23bc77289a9003241dc2aa8335002a09c405980331faa02dc40c840903563e5200cc00911de26a4472881f04e600ca008c00501d60154000800f0022119c003849f002612a4474401180120014003849f001e03ac02a801311ca233c00c869d1f2e0bac223801120ed00660048055006a0672009c01f00f201fc02c400f8042001600980050032003c028801b800e259c75883348033000423f400f800a3cc42708461002a41dc00480051e621384230800f00aa004c01a80010032006c24b84a3088500660c782f1003e032c364817902750016000847f000a) (ReplayFast.packedGroup 2 0x90002002c233800e80030024003800b000a000401e847f1c9200bc001809d05721e444aa85750022015c01881690019004604e895f11de000c15c849b039201fc872400b8016001402f800680171b2c002c0090016119c002800f8002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok496888 : (runProg 6 (evenMask 217) (nextS,get4 nextS 0) p496888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h25 h35 h59 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u59 (R u49 (R u25 Z2908 25) 49) 59)
  have u123 := (R u59 Z2999 59)
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s496888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3121 45),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z801,(R Z4099 u76 76),Z801,Z801⟩,⟨Z1630,Z5279,Z1630,Z1630⟩,⟨(R u109 Z2358 109),Z5862,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z277,Z3275,Z277,Z277⟩,⟨(R u85 Z1109 85),Z4803,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u99 Z1852 99),Z5465,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 Z2512 113)⟩,⟨⟨Z389,Z3412,Z389,Z389⟩,⟨Z1341,Z4902,Z1341,Z1341⟩,⟨Z2035,Z5624,Z2035,Z2035⟩,Z2772⟩,⟨⟨(R u109 Z660 109),Z3730,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1543,(R Z5047 u76 76),Z1543,Z1543⟩,⟨(R u99 Z2220 99),(R Z5754 u106 106),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2888⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3179,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z828 u76 76),Z4679,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1656,Z5311,Z1656,Z1656⟩,⟨(R u109 Z2412 109),Z5884,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z302,Z3294,Z302,Z302⟩,⟨(R u85 Z1159 85),(R Z4831 u106 106),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1942,Z5499,Z1942,Z1942⟩,(R u113 Z2558 113)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3472,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u84 Z1422 84),(R Z4932 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2051,Z5645,Z2051,Z2051⟩,Z2797⟩,⟨⟨(R Z719 u74 74),Z3811,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1560,Z5101,Z1560,Z1560⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,(R Z2968 u57 57)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3207,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1008 84),(R Z4749 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1759 u97 97) u106 106),Z5346,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2460⟩,⟨⟨Z328,Z3311,Z328,Z328⟩,⟨(R u20 Z1199 20),Z4860,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1970,(R Z5552 u106 106),Z1970,Z1970⟩,(R u84 Z2673 84)⟩,⟨⟨Z519,Z3603,Z519,Z519⟩,⟨(R u85 Z1488 85),(R Z4986 u76 76),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2067,Z5699,Z2067,Z2067⟩,Z2827⟩,⟨⟨Z758,Z3843,Z758,Z758⟩,⟨Z1579,Z5179,Z1579,Z1579⟩,⟨Z2274,Z5808,Z2274,Z2274⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R Z3258 u123 123),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1058 85),Z4769,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5393,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2483⟩,⟨⟨Z350,Z3327,Z350,Z350⟩,⟨(R (R u25 (R (R Z1259 u9 9) u17 17) 25) u57 57),Z4882,(R (R u25 (R (R Z1259 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1259 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z2009 99),Z5593,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2746⟩,⟨⟨(R Z561 u76 76),Z3652,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1521,(R (R Z5029 u76 76) u106 106),Z1521,Z1521⟩,⟨(R u45 Z2084 45),Z5731,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2861⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,⟨Z1596,Z5221,Z1596,Z1596⟩,⟨(R u109 Z2318 109),Z5832,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3141 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z807,Z4255,Z807,Z807⟩,⟨Z1635,Z5287,Z1635,Z1635⟩,⟨(R u109 Z2365 109),Z5866,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z287,Z3281,Z287,Z287⟩,⟨Z1117,Z4809,Z1117,Z1117⟩,⟨(R u45 Z1873 45),Z5480,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u49 Z2525 49)⟩,⟨⟨Z394,Z3418,Z394,Z394⟩,⟨(R u59 (R u25 Z1357 25) 59),(R Z4907 u76 76),(R u59 (R u25 Z1357 25) 59),(R u59 (R u25 Z1357 25) 59)⟩,⟨Z2039,Z5628,Z2039,Z2039⟩,Z2777⟩,⟨⟨(R u10 Z682 10),Z3758,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1548,(R Z5052 u76 76),Z1548,Z1548⟩,⟨(R Z2238 u123 123),Z5758,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3189,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z4723,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5318,Z1712,Z1712⟩,⟨(R u109 Z2422 109),Z5888,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z307,Z3298,Z307,Z307⟩,⟨(R u85 Z1166 85),Z4840,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1956,Z5507,Z1956,Z1956⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u10 Z473 10),Z3512,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u84 Z1435 84),(R Z4946 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2055,Z5649,Z2055,Z2055⟩,Z2808⟩,⟨⟨(R Z723 u74 74),Z3817,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1564,Z5123,Z1564,Z1564⟩,⟨Z2258,Z5792,Z2258,Z2258⟩,Z2972⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3211,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1012 84),Z4753,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5363,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2468⟩,⟨⟨Z333,Z3315,Z333,Z333⟩,⟨(R u84 Z1214 84),Z4868,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1974,Z5562,Z1974,Z1974⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z534 u9 9),Z3610,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1504,(R Z5006 u76 76),Z1504,Z1504⟩,⟨Z2071,Z5713,Z2071,Z2071⟩,Z2834⟩,⟨⟨Z762,Z3849,Z762,Z762⟩,⟨Z1583,Z5189,Z1583,Z1583⟩,⟨(R (R Z2291 u76 76) u106 106),Z5813,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u59 Z3009 59)⟩⟩,⟨⟨⟨Z247,(R Z3262 u123 123),Z247,Z247⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4780,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1829,Z5416,Z1829,Z1829⟩,Z2487⟩,⟨⟨Z355,Z3375,Z355,Z355⟩,⟨(R u25 Z1293 25),(R Z4888 u106 106),(R u25 Z1293 25),(R u25 Z1293 25)⟩,⟨(R u99 Z2015 99),Z5602,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2750⟩,⟨⟨(R u10 Z566 10),Z3688,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1525,(R Z5035 u76 76),Z1525,Z1525⟩,⟨(R (R Z2133 u97 97) u106 106),Z5739,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2868⟩,⟨⟨Z784,Z3876,Z784,Z784⟩,⟨Z1600,Z5242,Z1600,Z1600⟩,⟨(R u109 Z2322 109),(R Z5838 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3150 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z817,Z4455,Z817,Z817⟩,⟨Z1642,Z5298,Z1642,Z1642⟩,⟨(R u45 Z2385 45),Z5872,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z293,Z3285,Z293,Z293⟩,⟨Z1121,Z4818,Z1121,Z1121⟩,⟨(R u109 Z1911 109),Z5484,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 Z2532 49)⟩,⟨⟨Z400,Z3425,Z400,Z400⟩,⟨(R Z1388 u89 89),(R Z4916 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2043,(R Z5634 u106 106),Z2043,Z2043⟩,Z2783⟩,⟨⟨Z699,Z3764,Z699,Z699⟩,⟨Z1552,Z5072,Z1552,Z1552⟩,⟨Z2245,Z5763,Z2245,Z2245⟩,Z2946⟩⟩,⟨⟨⟨Z88,Z3197,Z88,Z88⟩,⟨(R u84 Z969 84),(R Z4738 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1734,Z5325,Z1734,Z1734⟩,Z2452⟩,⟨⟨Z315,Z3302,Z315,Z315⟩,⟨(R u85 Z1170 85),Z4851,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1962,(R Z5514 u106 106),Z1962,Z1962⟩,(R u20 Z2646 20)⟩,⟨⟨(R u10 Z479 10),Z3557,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u25 Z1453 25),(R Z4962 u76 76),(R u25 Z1453 25),(R u25 Z1453 25)⟩,⟨Z2059,Z5658,Z2059,Z2059⟩,Z2812⟩,⟨⟨Z732,Z3822,Z732,Z732⟩,⟨Z1570,Z5146,Z1570,Z1570⟩,⟨Z2262,(R Z5797 u106 106),Z2262,Z2262⟩,Z2983⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u59 Z3229 59),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1016 84),Z4760,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1799 99),Z5367,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2474⟩,⟨⟨Z340,Z3319,Z340,Z340⟩,⟨(R u84 Z1221 84),Z4873,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1985,(R Z5568 u106 106),Z1985,Z1985⟩,(R u113 Z2718 113)⟩,⟨⟨Z550,Z3619,Z550,Z550⟩,⟨Z1511,(R Z5012 u76 76),Z1511,Z1511⟩,⟨Z2075,Z5721,Z2075,Z2075⟩,Z2838⟩,⟨⟨Z770,Z3854,Z770,Z770⟩,⟨Z1588,Z5197,Z1588,Z1588⟩,⟨(R u45 Z2297 45),(R Z5819 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u59 (R Z3022 u57 57) 59)⟩⟩,⟨⟨⟨Z263,Z3266,Z263,Z263⟩,⟨Z1076,Z4788,Z1076,Z1076⟩,⟨(R Z1840 u35 35),Z5449,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u49 Z2495 49)⟩,⟨⟨Z374,Z3382,Z374,Z374⟩,⟨(R u10 Z1307 10),Z4893,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u99 Z2021 99),Z5607,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2755⟩,⟨⟨Z590,Z3692,Z590,Z590⟩,⟨Z1530,(R (R Z5039 u76 76) u106 106),Z1530,Z1530⟩,⟨(R u10 Z2156 10),Z5745,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z2874⟩,⟨⟨Z792,Z3885,Z792,Z792⟩,⟨Z1604,Z5263,Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R Z5848 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3169,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z824 u76 76),Z4611,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1652,Z5306,Z1652,Z1652⟩,⟨(R u45 Z2398 45),Z5877,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z297,Z3289,Z297,Z297⟩,⟨Z1139,Z4824,Z1139,Z1139⟩,⟨Z1931,(R Z5493 u106 106),Z1931,Z1931⟩,(R u113 Z2554 113)⟩,⟨⟨Z404,Z3439,Z404,Z404⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z4926 u76 76),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2047,Z5641,Z2047,Z2047⟩,Z2787⟩,⟨⟨Z712,Z3771,Z712,Z712⟩,⟨Z1556,Z5091,Z1556,Z1556⟩,⟨Z2249,Z5779,Z2249,Z2249⟩,Z2963⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3203,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z1000 20),(R Z4745 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1738,Z5335,Z1738,Z1738⟩,Z2456⟩,⟨⟨Z323,Z3307,Z323,Z323⟩,⟨Z1175,Z4855,Z1175,Z1175⟩,⟨Z1966,Z5520,Z1966,Z1966⟩,(R u84 Z2667 84)⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z3598,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨Z1477,(R Z4973 u76 76),Z1477,Z1477⟩,⟨Z2063,Z5676,Z2063,Z2063⟩,Z2818⟩,⟨⟨Z752,Z3826,Z752,Z752⟩,⟨Z1574,Z5164,Z1574,Z1574⟩,⟨Z2266,(R Z5801 u106 106),Z2266,Z2266⟩,Z2994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3245,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1020 84),Z4764,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1809 99),Z5371,(R u99 Z1809 99),(R u99 Z1809 99)⟩,Z2479⟩,⟨⟨Z346,Z3323,Z346,Z346⟩,⟨Z1232,Z4878,Z1232,Z1232⟩,⟨Z2001,Z5577,Z2001,Z2001⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,⟨Z1516,(R Z5023 u76 76),Z1516,Z1516⟩,⟨Z2079,Z5727,Z2079,Z2079⟩,Z2843⟩,⟨⟨Z774,Z3858,Z774,Z774⟩,⟨Z1592,Z5214,Z1592,Z1592⟩,⟨(R u109 Z2314 109),Z5826,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩⟩,⟨⟨⟨Z270,Z3271,Z270,Z270⟩,⟨(R u85 Z1105 85),Z4795,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u99 Z1846 99),Z5459,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2506 113)⟩,⟨⟨Z382,Z3388,Z382,Z382⟩,⟨(R (R Z1337 u74 74) u89 89),Z4898,(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2031,Z5619,Z2031,Z2031⟩,Z2759⟩,⟨⟨(R u109 Z653 109),Z3725,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1536,(R Z5043 u76 76),Z1536,Z1536⟩,⟨(R u59 Z2195 59),Z5749,(R u59 Z2195 59),(R u59 Z2195 59)⟩,Z2881⟩,⟨⟨Z796,Z3890,Z796,Z796⟩,⟨Z1610,Z5272,Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3102 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3134 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z802,(R Z4107 u76 76),Z802,Z802⟩,⟨Z1631,Z5280,Z1631,Z1631⟩,⟨(R u109 Z2359 109),Z5863,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z282,Z3276,Z282,Z282⟩,⟨(R u85 Z1110 85),Z4804,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u99 Z1853 99),Z5472,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z390,Z3413,Z390,Z390⟩,⟨(R u59 (R u25 Z1345 25) 59),Z4903,(R u59 (R u25 Z1345 25) 59),(R u59 (R u25 Z1345 25) 59)⟩,⟨Z2036,(R Z5625 u106 106),Z2036,Z2036⟩,Z2773⟩,⟨⟨(R u109 Z663 109),Z3732,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1545,(R Z5048 u76 76),Z1545,Z1545⟩,⟨(R u99 Z2224 99),Z5755,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2889⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3181,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z829 u76 76),Z4707,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1657,Z5314,Z1657,Z1657⟩,⟨(R u109 Z2419 109),Z5885,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z304,Z3295,Z304,Z304⟩,⟨Z1163,Z4832,Z1163,Z1163⟩,⟨Z1943,Z5502,Z1943,Z1943⟩,Z2575⟩,⟨⟨(R u10 Z470 10),Z3473,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u84 Z1425 84),(R Z4933 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2052,Z5646,Z2052,Z2052⟩,Z2801⟩,⟨⟨(R Z720 u74 74),Z3813,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1561,Z5106,Z1561,Z1561⟩,⟨Z2254,Z5785,Z2254,Z2254⟩,(R Z2969 u57 57)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3208,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1009 84),(R Z4750 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5347,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2461⟩,⟨⟨Z330,Z3312,Z330,Z330⟩,⟨(R u20 Z1201 20),Z4863,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1971,Z5556,Z1971,Z1971⟩,(R u84 Z2674 84)⟩,⟨⟨Z522,Z3604,Z522,Z522⟩,⟨(R Z1496 u89 89),(R Z4987 u76 76),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,Z2829⟩,⟨⟨Z759,Z3845,Z759,Z759⟩,⟨Z1580,Z5182,Z1580,Z1580⟩,⟨Z2276,Z5810,Z2276,Z2276⟩,(R u59 Z3005 59)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3259 u123 123),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1063 85),Z4771,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5404,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2484⟩,⟨⟨Z351,Z3328,Z351,Z351⟩,⟨(R (R u25 (R (R Z1260 u9 9) u17 17) 25) u57 57),(R Z4883 u106 106),(R (R u25 (R (R Z1260 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1260 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z2010 99),Z5595,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2747⟩,⟨⟨(R Z562 u76 76),Z3654,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1522,(R Z5030 u76 76),Z1522,Z1522⟩,⟨(R u109 Z2121 109),(R Z5733 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2864⟩,⟨⟨Z780,Z3868,Z780,Z780⟩,⟨Z1597,Z5238,Z1597,Z1597⟩,⟨(R u109 Z2319 109),Z5833,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3143 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z4271,Z811,Z811⟩,⟨Z1636,Z5288,Z1636,Z1636⟩,⟨(R Z2381 u106 106),Z5867,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z288,Z3282,Z288,Z288⟩,⟨Z1118,Z4810,Z1118,Z1118⟩,⟨(R u109 Z1899 109),(R Z5481 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u49 Z2527 49)⟩,⟨⟨Z395,Z3420,Z395,Z395⟩,⟨(R u59 Z1360 59),(R Z4910 u76 76),(R u59 Z1360 59),(R u59 Z1360 59)⟩,⟨Z2040,Z5631,Z2040,Z2040⟩,Z2779⟩,⟨⟨(R u10 Z683 10),Z3760,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1549,(R Z5053 u76 76),Z1549,Z1549⟩,⟨Z2242,Z5759,Z2242,Z2242⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3193,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),(R Z4733 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,Z5319,Z1723,Z1723⟩,⟨(R u109 Z2423 109),Z5890,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z308,Z3299,Z308,Z308⟩,⟨(R u85 Z1167 85),Z4844,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨(R u10 Z474 10),Z3528,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u84 Z1438 84),(R Z4953 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2056,Z5650,Z2056,Z2056⟩,Z2809⟩,⟨⟨Z724,Z3818,Z724,Z724⟩,⟨Z1565,Z5126,Z1565,Z1565⟩,⟨Z2259,Z5793,Z2259,Z2259⟩,Z2973⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u59 Z3216 59),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1013 84),Z4756,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1796 99),Z5364,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2469⟩,⟨⟨Z334,Z3316,Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z4869 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1975,Z5563,Z1975,Z1975⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z535 u9 9),Z3612,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1507,(R Z5007 u76 76),Z1507,Z1507⟩,⟨Z2072,Z5716,Z2072,Z2072⟩,Z2835⟩,⟨⟨Z764,Z3850,Z764,Z764⟩,⟨Z1584,Z5191,Z1584,Z1584⟩,⟨(R (R Z2292 u76 76) u106 106),Z5815,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u59 Z3018 59)⟩⟩,⟨⟨⟨Z259,(R Z3263 u123 123),Z259,Z259⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4781,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1831,Z5417,Z1831,Z1831⟩,(R u49 Z2490 49)⟩,⟨⟨Z357,Z3376,Z357,Z357⟩,⟨(R u25 (R u10 Z1294 10) 25),Z4889,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨(R u99 Z2016 99),Z5603,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2751⟩,⟨⟨(R u10 Z569 10),Z3689,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1526,(R (R Z5036 u76 76) u106 106),Z1526,Z1526⟩,⟨Z2150,Z5742,Z2150,Z2150⟩,Z2869⟩,⟨⟨Z785,Z3879,Z785,Z785⟩,⟨Z1601,Z5243,Z1601,Z1601⟩,⟨(R u109 Z2323 109),(R Z5839 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3151 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,Z4555,Z818,Z818⟩,⟨Z1644,Z5299,Z1644,Z1644⟩,⟨(R u45 Z2386 45),Z5873,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z294,Z3286,Z294,Z294⟩,⟨Z1122,Z4820,Z1122,Z1122⟩,⟨(R u109 Z1912 109),Z5485,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2549 113)⟩,⟨⟨Z401,Z3427,Z401,Z401⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z4917 u76 76),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2044,(R Z5637 u106 106),Z2044,Z2044⟩,Z2784⟩,⟨⟨Z700,Z3765,Z700,Z700⟩,⟨Z1553,Z5077,Z1553,Z1553⟩,⟨Z2246,Z5764,Z2246,Z2246⟩,Z2958⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3199,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z970 84),(R Z4742 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1735,Z5326,Z1735,Z1735⟩,Z2453⟩,⟨⟨Z320,Z3303,Z320,Z320⟩,⟨(R u85 Z1171 85),(R Z4852 u106 106),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,(R u20 Z2647 20)⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3559,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u25 Z1454 25),(R Z4964 u76 76),(R u25 Z1454 25),(R u25 Z1454 25)⟩,⟨Z2060,Z5661,Z2060,Z2060⟩,Z2813⟩,⟨⟨Z741,Z3823,Z741,Z741⟩,⟨Z1571,Z5147,Z1571,Z1571⟩,⟨Z2263,(R Z5798 u106 106),Z2263,Z2263⟩,Z2985⟩⟩,⟨⟨⟨Z194,Z3235,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z4761 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1800 99),Z5368,(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2476⟩,⟨⟨Z341,Z3320,Z341,Z341⟩,⟨(R u84 Z1225 84),Z4875,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1987,(R Z5569 u106 106),Z1987,Z1987⟩,(R u113 Z2719 113)⟩,⟨⟨Z551,Z3620,Z551,Z551⟩,⟨Z1513,(R Z5017 u76 76),Z1513,Z1513⟩,⟨Z2076,Z5723,Z2076,Z2076⟩,Z2839⟩,⟨⟨Z771,Z3855,Z771,Z771⟩,⟨Z1589,Z5199,Z1589,Z1589⟩,⟨(R u45 Z2299 45),(R Z5820 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u59 (R Z3023 u57 57) 59)⟩⟩,⟨⟨⟨Z267,Z3267,Z267,Z267⟩,⟨Z1096,Z4789,Z1096,Z1096⟩,⟨(R Z1843 u35 35),Z5450,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u49 Z2497 49)⟩,⟨⟨Z379,Z3384,Z379,Z379⟩,⟨Z1327,Z4894,Z1327,Z1327⟩,⟨(R u99 Z2022 99),Z5609,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2756⟩,⟨⟨(R u45 Z622 45),Z3694,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1532,(R (R Z5040 u76 76) u106 106),Z1532,Z1532⟩,⟨Z2157,Z5746,Z2157,Z2157⟩,Z2875⟩,⟨⟨Z793,Z3887,Z793,Z793⟩,⟨Z1605,Z5266,Z1605,Z1605⟩,⟨(R u109 Z2327 109),(R Z5849 u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3099 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3171,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z825 u76 76),Z4635,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1653,Z5307,Z1653,Z1653⟩,⟨(R u109 Z2409 109),Z5880,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3291,Z298,Z298⟩,⟨Z1149,Z4825,Z1149,Z1149⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,(R u113 Z2555 113)⟩,⟨⟨Z405,Z3467,Z405,Z405⟩,⟨(R u20 Z1402 20),(R Z4928 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2048,Z5642,Z2048,Z2048⟩,Z2790⟩,⟨⟨Z713,Z3773,Z713,Z713⟩,⟨Z1557,Z5094,Z1557,Z1557⟩,⟨Z2250,Z5780,Z2250,Z2250⟩,Z2964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3204,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1002 20),(R Z4746 u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1750,Z5341,Z1750,Z1750⟩,Z2457⟩,⟨⟨Z324,Z3308,Z324,Z324⟩,⟨Z1180,Z4857,Z1180,Z1180⟩,⟨Z1967,(R Z5525 u106 106),Z1967,Z1967⟩,(R u84 Z2669 84)⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z3599,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u85 Z1481 85),(R Z4983 u76 76),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2064,Z5682,Z2064,Z2064⟩,Z2821⟩,⟨⟨Z753,Z3829,Z753,Z753⟩,⟨Z1575,(R Z5165 u106 106),Z1575,Z1575⟩,⟨Z2267,Z5802,Z2267,Z2267⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3246,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1021 84),Z4765,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1811 99),Z5372,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2480⟩,⟨⟨Z347,Z3324,Z347,Z347⟩,⟨(R u25 Z1236 25),Z4879,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨(R Z2003 u35 35),Z5583,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2734⟩,⟨⟨Z557,Z3637,Z557,Z557⟩,⟨Z1518,(R Z5024 u76 76),Z1518,Z1518⟩,⟨Z2080,Z5728,Z2080,Z2080⟩,Z2848⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,⟨Z1593,Z5217,Z1593,Z1593⟩,⟨(R u109 Z2315 109),Z5827,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u59 Z3053 59)⟩⟩,⟨⟨⟨Z271,Z3272,Z271,Z271⟩,⟨(R u85 Z1106 85),Z4798,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u99 Z1847 99),Z5462,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2507 113)⟩,⟨⟨Z383,Z3390,Z383,Z383⟩,⟨(R (R Z1338 u74 74) u89 89),Z4899,(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨Z2032,Z5620,Z2032,Z2032⟩,Z2760⟩,⟨⟨(R u109 Z654 109),Z3726,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1540,(R Z5044 u76 76),Z1540,Z1540⟩,⟨(R u59 Z2199 59),Z5750,(R u59 Z2199 59),(R u59 Z2199 59)⟩,Z2882⟩,⟨⟨Z798,Z3892,Z798,Z798⟩,⟨Z1616,Z5273,Z1616,Z1616⟩,⟨(R u45 Z2332 45),Z5857,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3103 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3137 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,(R Z4111 u76 76),Z803,Z803⟩,⟨Z1632,Z5281,Z1632,Z1632⟩,⟨(R u109 Z2363 109),Z5864,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z284,Z3278,Z284,Z284⟩,⟨(R u85 Z1111 85),Z4805,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1855,Z5477,Z1855,Z1855⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z392,Z3415,Z392,Z392⟩,⟨(R u25 Z1353 25),(R Z4904 u76 76),(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2037,Z5626,Z2037,Z2037⟩,Z2774⟩,⟨⟨Z665,Z3738,Z665,Z665⟩,⟨Z1546,(R Z5050 u76 76),Z1546,Z1546⟩,⟨(R u99 Z2230 99),Z5756,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3185,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z908 u17 17),Z4715,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1658,Z5316,Z1658,Z1658⟩,⟨(R u109 Z2420 109),Z5886,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z305,Z3296,Z305,Z305⟩,⟨Z1164,Z4833,Z1164,Z1164⟩,⟨Z1951,Z5504,Z1951,Z1951⟩,(R u59 (R u49 Z2586 49) 59)⟩,⟨⟨(R u10 Z471 10),Z3475,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u84 Z1429 84),(R Z4937 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2053,Z5647,Z2053,Z2053⟩,Z2805⟩,⟨⟨Z721,Z3814,Z721,Z721⟩,⟨Z1562,Z5119,Z1562,Z1562⟩,⟨Z2255,Z5787,Z2255,Z2255⟩,(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3209,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1010 84),Z4751,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1761 u97 97),Z5348,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2466⟩,⟨⟨Z331,Z3313,Z331,Z331⟩,⟨(R u84 Z1209 84),Z4864,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1972,(R Z5559 u106 106),Z1972,Z1972⟩,Z2681⟩,⟨⟨Z531,Z3608,Z531,Z531⟩,⟨Z1500,(R Z4990 u76 76),Z1500,Z1500⟩,⟨Z2069,Z5708,Z2069,Z2069⟩,Z2830⟩,⟨⟨Z760,Z3847,Z760,Z760⟩,⟨Z1581,Z5183,Z1581,Z1581⟩,⟨Z2285,Z5811,Z2285,Z2285⟩,(R u59 Z3006 59)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z3260 u123 123),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1064 85),Z4775,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5411,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2485⟩,⟨⟨Z352,Z3372,Z352,Z352⟩,⟨(R (R u25 (R (R Z1261 u9 9) u17 17) 25) u57 57),(R Z4885 u106 106),(R (R u25 (R (R Z1261 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1261 u9 9) u17 17) 25) u57 57)⟩,⟨Z2012,Z5597,Z2012,Z2012⟩,Z2748⟩,⟨⟨(R Z563 u76 76),Z3680,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1523,(R Z5031 u76 76),Z1523,Z1523⟩,⟨(R u109 Z2122 109),(R Z5734 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2865⟩,⟨⟨Z782,Z3874,Z782,Z782⟩,⟨Z1598,Z5239,Z1598,Z1598⟩,⟨(R u109 Z2320 109),Z5834,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3089⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),(R u109 Z3145 109),(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,⟨Z812,Z4319,Z812,Z812⟩,⟨Z1639,Z5289,Z1639,Z1639⟩,⟨(R u45 Z2383 45),Z5870,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z289,Z3283,Z289,Z289⟩,⟨Z1119,Z4811,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5482,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2528 49)⟩,⟨⟨Z397,Z3422,Z397,Z397⟩,⟨Z1373,(R Z4912 u76 76),Z1373,Z1373⟩,⟨Z2041,(R Z5632 u106 106),Z2041,Z2041⟩,Z2781⟩,⟨⟨Z685,Z3761,Z685,Z685⟩,⟨Z1550,Z5058,Z1550,Z1550⟩,⟨Z2243,Z5760,Z2243,Z2243⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3195,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),(R Z4734 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1724,Z5322,Z1724,Z1724⟩,(R u109 Z2424 109)⟩,⟨⟨Z309,Z3300,Z309,Z309⟩,⟨(R u85 Z1168 85),Z4849,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1960,Z5509,Z1960,Z1960⟩,(R u113 Z2614 113)⟩,⟨⟨(R u10 Z475 10),Z3553,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1447,(R Z4958 u76 76),Z1447,Z1447⟩,⟨Z2057,Z5651,Z2057,Z2057⟩,Z2810⟩,⟨⟨Z729,Z3820,Z729,Z729⟩,⟨Z1567,Z5140,Z1567,Z1567⟩,⟨Z2260,Z5794,Z2260,Z2260⟩,Z2976⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u59 Z3218 59),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1014 84),Z4757,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1797 99),Z5365,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2472⟩,⟨⟨Z335,Z3317,Z335,Z335⟩,⟨(R u84 Z1219 84),Z4871,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1976,Z5564,Z1976,Z1976⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z536 u9 9),Z3613,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1509,(R Z5010 u76 76),Z1509,Z1509⟩,⟨Z2073,Z5717,Z2073,Z2073⟩,Z2836⟩,⟨⟨Z767,Z3852,Z767,Z767⟩,⟨Z1586,Z5193,Z1586,Z1586⟩,⟨(R Z2293 u76 76),Z5816,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u59 (R Z3020 u57 57) 59)⟩⟩,⟨⟨⟨Z261,Z3264,Z261,Z261⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4784,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1832,Z5430,Z1832,Z1832⟩,(R u49 Z2491 49)⟩,⟨⟨Z362,Z3378,Z362,Z362⟩,⟨(R u25 Z1295 25),Z4890,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2019,Z5604,Z2019,Z2019⟩,Z2752⟩,⟨⟨Z572,Z3690,Z572,Z572⟩,⟨Z1528,(R (R Z5037 u76 76) u106 106),Z1528,Z1528⟩,⟨(R u10 Z2151 10),Z5743,(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z2870⟩,⟨⟨Z788,Z3880,Z788,Z788⟩,⟨Z1602,Z5246,Z1602,Z1602⟩,⟨(R u109 Z2324 109),(R Z5842 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3153,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,Z4575,Z819,Z819⟩,⟨Z1646,Z5302,Z1646,Z1646⟩,⟨(R u45 Z2396 45),Z5874,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z295,Z3287,Z295,Z295⟩,⟨Z1128,Z4822,Z1128,Z1128⟩,⟨(R Z1920 u97 97),Z5487,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2551 113)⟩,⟨⟨Z402,Z3428,Z402,Z402⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z4922 u76 76),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2045,Z5638,Z2045,Z2045⟩,Z2785⟩,⟨⟨Z705,Z3767,Z705,Z705⟩,⟨Z1554,Z5087,Z1554,Z1554⟩,⟨Z2247,(R Z5770 u106 106),Z2247,Z2247⟩,Z2959⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3201,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z971 84),(R Z4743 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1736,Z5329,Z1736,Z1736⟩,Z2454⟩,⟨⟨Z321,Z3304,Z321,Z321⟩,⟨Z1172,Z4853,Z1172,Z1172⟩,⟨Z1964,Z5516,Z1964,Z1964⟩,(R u20 Z2648 20)⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z3560,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u85 Z1475 85),(R Z4965 u76 76),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2061,Z5667,Z2061,Z2061⟩,Z2815⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,⟨Z1572,(R Z5158 u106 106),Z1572,Z1572⟩,⟨Z2264,(R Z5799 u106 106),Z2264,Z2264⟩,Z2987⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3239,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1018 84),Z4762,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1801 99),Z5369,(R u99 Z1801 99),(R u99 Z1801 99)⟩,Z2477⟩,⟨⟨Z343,Z3321,Z343,Z343⟩,⟨(R u84 Z1226 84),(R Z4876 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1997,(R Z5571 u106 106),Z1997,Z1997⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨Z1514,(R Z5021 u76 76),Z1514,Z1514⟩,⟨Z2077,Z5724,Z2077,Z2077⟩,Z2840⟩,⟨⟨Z772,Z3856,Z772,Z772⟩,⟨Z1590,Z5210,Z1590,Z1590⟩,⟨(R u45 Z2312 45),Z5823,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u59 Z3024 59)⟩⟩,⟨⟨⟨Z268,Z3269,Z268,Z268⟩,⟨(R Z1099 u21 21),Z4790,(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z1844,Z5452,Z1844,Z1844⟩,(R u49 Z2500 49)⟩,⟨⟨Z380,Z3385,Z380,Z380⟩,⟨Z1332,Z4895,Z1332,Z1332⟩,⟨Z2027,Z5616,Z2027,Z2027⟩,Z2757⟩,⟨⟨(R u109 Z648 109),Z3696,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1533,(R (R Z5041 u76 76) u106 106),Z1533,Z1533⟩,⟨Z2189,Z5747,Z2189,Z2189⟩,Z2876⟩,⟨⟨Z794,Z3888,Z794,Z794⟩,⟨Z1606,Z5267,Z1606,Z1606⟩,⟨(R u109 Z2328 109),Z5853,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3173,Z35,Z35⟩,⟨(R Z826 u76 76),(R Z4659 u106 106),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1654,Z5308,Z1654,Z1654⟩,⟨(R u109 Z2410 109),Z5881,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z299,Z3292,Z299,Z299⟩,⟨(R u85 Z1157 85),Z4829,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1937,Z5495,Z1937,Z1937⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z443 65),Z3469,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u20 Z1411 20),(R Z4929 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2049,Z5643,Z2049,Z2049⟩,Z2795⟩,⟨⟨Z717,Z3774,Z717,Z717⟩,⟨Z1558,Z5097,Z1558,Z1558⟩,⟨Z2251,Z5781,Z2251,Z2251⟩,Z2965⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3205,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u20 Z1006 20),(R Z4747 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1751,Z5342,Z1751,Z1751⟩,Z2458⟩,⟨⟨Z325,Z3309,Z325,Z325⟩,⟨(R u20 Z1193 20),Z4858,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,(R u84 Z2670 84)⟩,⟨⟨Z512,Z3601,Z512,Z512⟩,⟨(R u85 Z1482 85),(R (R Z4984 u76 76) u106 106),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2065,Z5683,Z2065,Z2065⟩,Z2822⟩,⟨⟨Z755,Z3830,Z755,Z755⟩,⟨Z1576,Z5168,Z1576,Z1576⟩,⟨Z2268,Z5803,Z2268,Z2268⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3247,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1022 84),Z4766,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5386,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2481⟩,⟨⟨Z348,Z3325,Z348,Z348⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),Z4880,(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨(R u99 Z2004 99),Z5585,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2736⟩,⟨⟨(R Z559 u76 76),Z3639,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1519,(R Z5025 u76 76),Z1519,Z1519⟩,⟨Z2081,Z5729,Z2081,Z2081⟩,Z2849⟩,⟨⟨Z776,Z3861,Z776,Z776⟩,⟨Z1594,Z5218,Z1594,Z1594⟩,⟨(R u109 Z2316 109),Z5828,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u59 Z3055 59)⟩⟩,⟨⟨⟨Z272,Z3273,Z272,Z272⟩,⟨(R u85 Z1107 85),Z4801,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u99 Z1848 99),Z5463,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2508 113)⟩,⟨⟨Z387,Z3393,Z387,Z387⟩,⟨(R (R Z1339 u74 74) u89 89),Z4900,(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2033,Z5621,Z2033,Z2033⟩,Z2763⟩,⟨⟨(R u109 Z657 109),Z3727,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1541,(R Z5045 u76 76),Z1541,Z1541⟩,⟨(R u99 Z2217 99),Z5751,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2886⟩,⟨⟨Z799,Z4019,Z799,Z799⟩,⟨Z1622,Z5275,Z1622,Z1622⟩,⟨(R u45 Z2335 45),Z5858,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z805,Z4203,Z805,Z805⟩,⟨Z1633,(R Z5285 u106 106),Z1633,Z1633⟩,⟨(R u109 Z2364 109),Z5865,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z286,Z3280,Z286,Z286⟩,⟨(R u85 Z1112 85),Z4808,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1870,Z5479,Z1870,Z1870⟩,Z2522⟩,⟨⟨Z393,Z3417,Z393,Z393⟩,⟨(R u59 (R u25 Z1354 25) 59),(R Z4905 u76 76),(R u59 (R u25 Z1354 25) 59),(R u59 (R u25 Z1354 25) 59)⟩,⟨Z2038,Z5627,Z2038,Z2038⟩,Z2776⟩,⟨⟨Z671,Z3756,Z671,Z671⟩,⟨Z1547,(R Z5051 u76 76),Z1547,Z1547⟩,⟨(R u99 Z2233 99),Z5757,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3188,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z920 84),Z4719,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5317,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z5887,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z306,Z3297,Z306,Z306⟩,⟨Z1165,Z4837,Z1165,Z1165⟩,⟨Z1953,Z5505,Z1953,Z1953⟩,(R u113 Z2602 113)⟩,⟨⟨(R u10 Z472 10),Z3495,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u84 Z1431 84),(R Z4941 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2054,Z5648,Z2054,Z2054⟩,Z2807⟩,⟨⟨(R Z722 u74 74),Z3816,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1563,Z5122,Z1563,Z1563⟩,⟨Z2257,Z5791,Z2257,Z2257⟩,(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3210,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1011 84),Z4752,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5352,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2467⟩,⟨⟨Z332,Z3314,Z332,Z332⟩,⟨(R u84 Z1213 84),Z4867,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1973,Z5560,Z1973,Z1973⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z533 u9 9),Z3609,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1502,(R Z4998 u76 76),Z1502,Z1502⟩,⟨Z2070,Z5712,Z2070,Z2070⟩,Z2833⟩,⟨⟨Z761,Z3848,Z761,Z761⟩,⟨Z1582,Z5187,Z1582,Z1582⟩,⟨(R (R Z2290 u76 76) u106 106),Z5812,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u59 Z3007 59)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3261,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4779,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,Z2486⟩,⟨⟨Z353,Z3373,Z353,Z353⟩,⟨Z1288,(R Z4886 u106 106),Z1288,Z1288⟩,⟨Z2013,Z5600,Z2013,Z2013⟩,Z2749⟩,⟨⟨Z564,Z3686,Z564,Z564⟩,⟨Z1524,(R Z5032 u76 76),Z1524,Z1524⟩,⟨(R u109 Z2128 109),(R Z5737 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2866⟩,⟨⟨Z783,Z3875,Z783,Z783⟩,⟨Z1599,Z5241,Z1599,Z1599⟩,⟨(R u109 Z2321 109),Z5836,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3147 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,Z4447,Z813,Z813⟩,⟨Z1641,Z5290,Z1641,Z1641⟩,⟨(R u45 Z2384 45),Z5871,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z291,Z3284,Z291,Z291⟩,⟨Z1120,Z4812,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z5483,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2530 49)⟩,⟨⟨Z399,Z3424,Z399,Z399⟩,⟨Z1384,(R Z4915 u76 76),Z1384,Z1384⟩,⟨Z2042,(R Z5633 u106 106),Z2042,Z2042⟩,Z2782⟩,⟨⟨(R u10 Z688 10),Z3763,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1551,Z5062,Z1551,Z1551⟩,⟨Z2244,(R Z5761 u106 106),Z2244,Z2244⟩,(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3196,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z967 84),(R Z4737 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1733,Z5323,Z1733,Z1733⟩,Z2435⟩,⟨⟨Z310,Z3301,Z310,Z310⟩,⟨(R u85 Z1169 85),Z4850,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1961,Z5513,Z1961,Z1961⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u10 Z478 10),Z3555,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u25 Z1448 25),(R Z4961 u76 76),(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2058,Z5652,Z2058,Z2058⟩,Z2811⟩,⟨⟨Z730,Z3821,Z730,Z730⟩,⟨Z1569,Z5143,Z1569,Z1569⟩,⟨Z2261,(R Z5796 u106 106),Z2261,Z2261⟩,Z2979⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3220,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1015 84),Z4759,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1798 99),(R Z5366 u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,Z2473⟩,⟨⟨Z336,Z3318,Z336,Z336⟩,⟨(R u84 Z1220 84),Z4872,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,(R Z5567 u106 106),Z1977,Z1977⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R Z538 u9 9),Z3615,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1510,(R Z5011 u76 76),Z1510,Z1510⟩,⟨Z2074,Z5720,Z2074,Z2074⟩,Z2837⟩,⟨⟨Z768,Z3853,Z768,Z768⟩,⟨Z1587,Z5195,Z1587,Z1587⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5817 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u59 (R Z3021 u57 57) 59)⟩⟩,⟨⟨⟨Z262,Z3265,Z262,Z262⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4787,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R Z1839 u35 35),Z5442,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u49 Z2493 49)⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u25 (R u10 Z1298 10) 25),Z4892,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨(R u99 Z2020 99),Z5605,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2754⟩,⟨⟨(R u10 Z578 10),Z3691,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1529,(R (R Z5038 u76 76) u106 106),Z1529,Z1529⟩,⟨(R u10 Z2152 10),Z5744,(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z2871⟩,⟨⟨Z790,Z3881,Z790,Z790⟩,⟨Z1603,Z5260,Z1603,Z1603⟩,⟨(R u109 Z2325 109),(R Z5843 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,Z4607,Z823,Z823⟩,⟨Z1648,Z5303,Z1648,Z1648⟩,⟨(R u45 Z2397 45),Z5876,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z296,Z3288,Z296,Z296⟩,⟨Z1129,Z4823,Z1129,Z1129⟩,⟨Z1924,(R Z5492 u106 106),Z1924,Z1924⟩,(R u113 Z2553 113)⟩,⟨⟨Z403,Z3430,Z403,Z403⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z4924 u76 76),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2046,Z5639,Z2046,Z2046⟩,Z2786⟩,⟨⟨Z711,Z3769,Z711,Z711⟩,⟨Z1555,Z5090,Z1555,Z1555⟩,⟨Z2248,Z5775,Z2248,Z2248⟩,Z2960⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3202,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u81 81),(R (R Z4744 u76 76) u106 106),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1737,Z5331,Z1737,Z1737⟩,Z2455⟩,⟨⟨Z322,Z3306,Z322,Z322⟩,⟨Z1174,Z4854,Z1174,Z1174⟩,⟨Z1965,Z5517,Z1965,Z1965⟩,(R u84 Z2661 84)⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3561,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨Z1476,(R Z4967 u76 76),Z1476,Z1476⟩,⟨Z2062,Z5675,Z2062,Z2062⟩,Z2816⟩,⟨⟨Z751,Z3825,Z751,Z751⟩,⟨Z1573,Z5161,Z1573,Z1573⟩,⟨Z2265,(R Z5800 u106 106),Z2265,Z2265⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3241,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1019 84),Z4763,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1808 99),Z5370,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2478⟩,⟨⟨Z344,Z3322,Z344,Z344⟩,⟨(R u84 Z1227 84),Z4877,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1998 u35 35),Z5573,(R Z1998 u35 35),(R Z1998 u35 35)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z555,Z3633,Z555,Z555⟩,⟨Z1515,(R (R Z5022 u76 76) u106 106),Z1515,Z1515⟩,⟨Z2078,Z5726,Z2078,Z2078⟩,Z2842⟩,⟨⟨Z773,Z3857,Z773,Z773⟩,⟨Z1591,Z5211,Z1591,Z1591⟩,⟨(R u109 Z2313 109),Z5824,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u59 (R Z3025 u57 57) 59)⟩⟩,⟨⟨⟨Z269,Z3270,Z269,Z269⟩,⟨(R u85 Z1104 85),Z4791,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u99 Z1845 99),Z5453,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R (R u49 (R Z2505 u17 17) 49) u57 57)⟩,⟨⟨Z381,Z3386,Z381,Z381⟩,⟨(R (R Z1335 u74 74) u89 89),Z4897,(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2030,Z5617,Z2030,Z2030⟩,Z2758⟩,⟨⟨(R u109 Z651 109),Z3713,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1534,(R Z5042 u76 76),Z1534,Z1534⟩,⟨(R u59 Z2192 59),Z5748,(R u59 Z2192 59),(R u59 Z2192 59)⟩,Z2880⟩,⟨⟨Z795,Z3889,Z795,Z795⟩,⟨Z1609,Z5268,Z1609,Z1609⟩,⟨(R u45 Z2330 45),Z5854,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3101 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3176,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z827,Z4675,Z827,Z827⟩,⟨Z1655,Z5309,Z1655,Z1655⟩,⟨(R u109 Z2411 109),Z5882,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z300,Z3293,Z300,Z300⟩,⟨(R u85 Z1158 85),Z4830,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1940,Z5498,Z1940,Z1940⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z447 65),Z3471,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1414 20),(R Z4931 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2050,Z5644,Z2050,Z2050⟩,Z2796⟩,⟨⟨(R Z718 u74 74),Z3810,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1559,Z5100,Z1559,Z1559⟩,⟨Z2252,Z5782,Z2252,Z2252⟩,(R Z2967 u57 57)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3206,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1007 84),(R Z4748 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z5344,Z1757,Z1757⟩,Z2459⟩,⟨⟨Z326,Z3310,Z326,Z326⟩,⟨(R u20 Z1194 20),Z4859,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1969,Z5549,Z1969,Z1969⟩,(R u84 Z2672 84)⟩,⟨⟨Z518,Z3602,Z518,Z518⟩,⟨(R u85 Z1487 85),(R Z4985 u76 76),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2066,Z5698,Z2066,Z2066⟩,Z2823⟩,⟨⟨Z756,Z3842,Z756,Z756⟩,⟨Z1578,Z5178,Z1578,Z1578⟩,⟨Z2273,Z5807,Z2273,Z2273⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3257,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1051 85),Z4767,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5389,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2482⟩,⟨⟨Z349,Z3326,Z349,Z349⟩,⟨(R (R u25 (R Z1257 u17 17) 25) u57 57),Z4881,(R (R u25 (R Z1257 u17 17) 25) u57 57),(R (R u25 (R Z1257 u17 17) 25) u57 57)⟩,⟨(R u99 Z2008 99),Z5592,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2745⟩,⟨⟨(R Z560 u76 76),Z3641,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1520,(R Z5026 u76 76),Z1520,Z1520⟩,⟨Z2082,Z5730,Z2082,Z2082⟩,Z2854⟩,⟨⟨Z777,Z3863,Z777,Z777⟩,⟨Z1595,Z5220,Z1595,Z1595⟩,⟨(R u109 Z2317 109),Z5829,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u59 Z3058 59)⟩⟩,⟨⟨⟨Z273,Z3274,Z273,Z273⟩,⟨(R u85 Z1108 85),Z4802,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u99 Z1849 99),Z5464,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2511 113)⟩,⟨⟨Z388,Z3395,Z388,Z388⟩,⟨(R Z1340 u74 74),Z4901,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2034,Z5622,Z2034,Z2034⟩,Z2770⟩,⟨⟨(R u109 Z659 109),Z3729,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1542,(R Z5046 u76 76),Z1542,Z1542⟩,⟨Z2219,Z5752,Z2219,Z2219⟩,Z2887⟩,⟨⟨Z800,Z4035,Z800,Z800⟩,⟨Z1629,Z5276,Z1629,Z1629⟩,⟨(R u109 Z2357 109),Z5859,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3108 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=fstP) (a:=cutA) (depth:=6) (init4 good) fstOK) p496888 ok496888)
