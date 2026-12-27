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
private def s529234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816751) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 837748701165731856) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125358017413317) (lf 819754093865517108) (lf 125358017413317) (lf 125358017413317)) (lf 123709890961569)) (node (node (lf 112710479093899) (lf 3326211) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040583343) (lf 918834384642424856) (lf 16040583343) (lf 16040583343)) (node (lf 8707800064226900869260) (lf 9371864829330008408128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68726792429613)) (node (node (lf 114910844559501) (lf 3359055) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685107355) (lf 8855364982673246896156) (lf 12685107355) (lf 12685107355)) (node (lf 132506252353737) (lf 9298239990318203011150) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 121506840682637) (lf 3539327) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251527134608856891438) (lf 7084369473998944649260) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 136354006221000) (lf 16712114409))) (node (node (node (lf 9463472261) (lf 70927023611969) (lf 9463472261) (lf 9463472261)) (node (lf 1908901) (lf 8265060158517142978576) (lf 1908901) (lf 1908901)) (node (lf 57730333745221) (lf 8855301946572114755638) (lf 57730333745221) (lf 57730333745221)) (lf 827459)) (node (node (lf 17043571204107) (lf 3195157) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686353) (lf 1144019866924613656) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 9372026958916594040896) (lf 131405532717199) (lf 131405532717199)) (lf 139104127590605)) (node (node (lf 1243039680132513816) (lf 3293529) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 68723839311901) (lf 9297942726354516951070) (lf 68723839311901) (lf 68723839311901)) (node (lf 5973385285) (lf 9372063005305799114848) (lf 5973385285) (lf 5973385285)) (lf 942163)) (node (node (lf 105014166282395) (lf 927820693310210064) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 7600977387255553949740) (lf 105015911243935) (lf 105015911243935)) (lf 2056347) (lf 16980599019))) (node (node (node (lf 9731907719) (lf 141304359002361) (lf 9731907719) (lf 9731907719)) (node (lf 128655344124042) (lf 9298239956233342550032) (lf 128655344124042) (lf 128655344124042)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (lf 15906709733)) (node (node (lf 96216999387271) (lf 3326241) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852236853) (lf 123151745450008) (lf 7852236853) (lf 7852236853)) (node (lf 53331750395977) (lf 8855446071655795523656) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332567638062)) (node (node (lf 118208171532423) (lf 3309933) (lf 118208171532423) (lf 118208171532423)) (node (lf 139100906021021) (lf 9298023791147809767454) (lf 139100906021021) (lf 139100906021021)) (node (lf 1761431) (lf 2097280) (lf 1761431) (lf 1761431)) (lf 112434676543674628493180980)) (node (node (lf 53328528793629) (lf 6346391609265000529936) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 7084387489496965791790) (lf 70922862567457) (lf 70922862567457)) (lf 8523604055) (lf 139105067245757))) (node (node (node (lf 1663115) (lf 141303419248833) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 86867055984664) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 9371864826031473524794) (lf 130306155323595) (lf 130306155323595)) (lf 16712081641)) (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 9371720694350722990108) (lf 12282290327) (lf 12282290327)) (node (lf 114912858317001) (lf 9371954907919625748556) (lf 114912858317001) (lf 114912858317001)) (lf 1144046262788145326)) (node (node (lf 10671579275) (lf 3309941) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211759) (lf 1116979577060229150) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769417) (lf 17114800311)) (node (node (lf 106113677910173) (lf 9371720687753653223440) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 8265069182209072152622) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 53332555800657) (lf 2089087)))) (node (node (node (node (lf 1161964988416442372) (lf 17114587327) (lf 1161964988416442372) (lf 1161964988416442372)) (node (lf 100067236438150) (lf 7600923328666862616592) (lf 100067236438150) (lf 100067236438150)) (node (lf 125358017388676) (lf 927840484922605620) (lf 125358017388676) (lf 125358017388676)) (lf 123709622460577)) (node (node (lf 95118293082253) (lf 3244301) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 1008906378532012056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850316) (lf 3244369) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 7084324430306089467934) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8265082710607389065360) (lf 1080987063388209236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347153)) (node (node (lf 990879889489084556) (lf 3277185) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405487) (lf 8264979109117012951084) (lf 106115691405487) (lf 106115691405487)) (lf 104576584825608356753915930) (lf 17249018073))) (node (node (node (lf 13221798021) (lf 70926889525345) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 927820693713305616) (lf 1515657) (lf 1515657)) (node (lf 14027399365) (lf 8855355989767643299894) (lf 14027399365) (lf 14027399365)) (lf 942187)) (node (node (lf 43432789811215) (lf 3326229) (lf 43432789811215) (lf 43432789811215)) (node (lf 7718002743) (lf 927853678659469336) (lf 7718002743) (lf 7718002743)) (node (lf 8781650092566125297806) (lf 918844280784126024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855504637150434525356)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (node (lf 95509714830349899919687724) (lf 7896026205547059920926) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 52232775720983) (lf 1146892) (lf 52232775720983) (lf 52232775720983)) (lf 2056435)) (node (node (lf 105014032031887) (lf 1080943082922508304) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551833775) (lf 9371864818334892130348) (lf 140200551833775) (lf 140200551833775)) (lf 6510321741) (lf 17114816699))) (node (node (node (lf 13490069641) (lf 141304358969585) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723149) (lf 9372080975723843518480) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758980235) (lf 8855446061760190873654) (lf 13758980235) (lf 13758980235)) (lf 15906676933)) (node (node (lf 113811198713999) (lf 3227955) (lf 113811198713999) (lf 113811198713999)) (node (lf 134153036562613) (lf 139646433132568) (lf 134153036562613) (lf 134153036562613)) (node (lf 53331750395921) (lf 9298239987019668127816) (lf 53331750395921) (lf 53331750395921)) (lf 132507192090831)) (node (node (lf 963870386419851398) (lf 3244399) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 139101174472861) (lf 8265042151815214858270) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603545) (lf 139104933028021)) (node (node (lf 53328528793617) (lf 7526983229984559317008) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115691421881) (lf 7600923345159537033262) (lf 106115691421881) (lf 106115691421881)) (lf 15101321423) (lf 141304224653501))) (node (node (node (lf 24740152582149) (lf 9482770504547611443392) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488437388) (lf 864785690750451736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9150593969139103825978) (lf 130305886871693) (lf 130305886871693)) (lf 16040960235)) (node (node (lf 44532435656719) (lf 3350935) (lf 44532435656719) (lf 44532435656719)) (node (lf 12416639157) (lf 8855256896282189807644) (lf 12416639157) (lf 12416639157)) (node (lf 123709085573321) (lf 9372062994310682837068) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946257)) (node (node (lf 6862900449933387776138) (lf 3424633) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956079) (lf 9150666011339979096094) (lf 69823350956079) (lf 69823350956079)) (lf 103972048137830297584173128) (lf 16309215415)) (node (node (lf 123708011454623) (lf 8264925050528321617936) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 1135002771931168814) (lf 565315) (lf 565315)) (lf 70925010214945) (lf 69827243663423)))) (node (node (node (node (lf 1138823) (lf 70927023841393) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860477239304) (lf 9298023783451228373008) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 14430101639) (lf 1080962874132299828) (lf 14430101639) (lf 14430101639)) (lf 8302034753247350751392)) (node (node (lf 112711552966797) (lf 3162383) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 1144014369366392856) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 1080969471202066496) (lf 14027448523) (lf 14027448523)) (lf 139104396091627)) (node (node (lf 14161207443) (lf 3162451) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 7379481342685233922078) (lf 35738222026781) (lf 35738222026781)) (node (lf 8855446076609772716176) (lf 1135043453861691476) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818464107210014896)) (node (node (lf 990895282853224588) (lf 927820693310562320) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115691372703) (lf 7600923344060025405484) (lf 106115691372703) (lf 106115691372703)) (lf 1810587) (lf 141303956283609))) (node (node (node (lf 10134610055) (lf 70926621089857) (lf 10134610055) (lf 10134610055)) (node (lf 12550791341) (lf 9371873810140984098832) (lf 12550791341) (lf 12550791341)) (node (lf 14564335817) (lf 8265069186607118663734) (lf 14564335817) (lf 14564335817)) (lf 1925349)) (node (node (lf 81604190059559036492267526) (lf 3277079) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 168232929935412) (lf 1080976068271767576) (lf 168232929935412) (lf 168232929935412)) (node (lf 62127843434573) (lf 9150503904843137646664) (lf 62127843434573) (lf 62127843434573)) (lf 1957999)) (node (node (lf 10256632915856673923078) (lf 3514795) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 95509714830349899516968988) (lf 8855274911780210950174) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14967054551) (lf 1540156) (lf 14967054551) (lf 14967054551)) (lf 68727597867061)) (node (node (lf 8191210140627843104918) (lf 6420169578360718196752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751548574) (lf 9150593961442522431532) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101304989) (lf 70926889558077))) (node (node (node (lf 5033287691) (lf 141304358772929) (lf 5033287691) (lf 5033287691)) (node (lf 11611185293) (lf 927827290380009496) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (lf 15369543845)) (node (node (lf 113810124955783) (lf 3506491) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 1080987063388209176) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 9298086866831360507980) (lf 62127843385361) (lf 62127843385361)) (lf 140203773485263)) (node (node (lf 48930482233367) (lf 3342703) (lf 48930482233367) (lf 48930482233367)) (node (lf 9298023808194401697964) (lf 8265060166213724373022) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526426882121) (lf 9298276040563618513076)) (node (node (lf 35736342700049) (lf 9150296708473952649232) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 9371810776238875213870) (lf 141300197744801) (lf 141300197744801)) (lf 17114587351) (lf 139104664395965))) (node (node (node (lf 42334217805837) (lf 3195139) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702671) (lf 819750793317302296) (lf 11879702671) (lf 11879702671)) (node (lf 121510062301325) (lf 8265042170506912530496) (lf 121510062301325) (lf 121510062301325)) (lf 16040943819)) (node (node (lf 88520417992845) (lf 3178821) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711622837) (lf 8265006121918684200988) (lf 16711622837) (lf 16711622837)) (node (lf 123709085573265) (lf 1117005965339295822) (lf 123709085573265) (lf 123709085573265)) (lf 111225898279995991999184944)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (node (lf 69823216705591) (lf 7084333445201925619756) (lf 69823216705591) (lf 69823216705591)) (lf 103972048137830297584074776) (lf 136355683942582)) (node (node (lf 123708011454609) (lf 9371729694952907980816) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943860034904130) (lf 8855446057362144362542) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 106390194929471083827036192) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1089541) (lf 70927023808609) (lf 1089541) (lf 1089541)) (node (lf 1368201) (lf 8855337954478412857360) (lf 1368201) (lf 1368201)) (node (lf 14362935430) (lf 7896044233139708969014) (lf 14362935430) (lf 14362935430)) (lf 9445746396616225063072)) (node (node (lf 7527046286980976582794) (lf 3293455) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 105558753935384) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 9150593972437638709312) (lf 14027448463) (lf 14027448463)) (lf 132507057823949)) (node (node (lf 5704687641) (lf 3178841) (lf 5704687641) (lf 5704687641)) (node (lf 35738221977629) (lf 7895990176750040891422) (lf 35738221977629) (lf 35738221977629)) (node (lf 16309182611) (lf 9298239994716249522262) (lf 16309182611) (lf 16309182611)) (lf 9445818463007429755056)) (node (node (lf 34636831121423) (lf 1080977167783411779) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200686117023) (lf 8855301941074556616748) (lf 140200686117023) (lf 140200686117023)) (lf 1826971) (lf 8523849851))) (node (node (node (lf 1368199) (lf 116061638510497148659695680) (lf 1368199) (lf 1368199)) (node (lf 102266259734666) (lf 9150593946049359642640) (lf 102266259734666) (lf 102266259734666)) (node (lf 14564270217) (lf 1008906378532257846) (lf 14564270217) (lf 14564270217)) (lf 1876069)) (node (node (lf 81605370723245044590043142) (lf 3211553) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7852236853) (lf 1008919572671741976) (lf 7852236853) (lf 7852236853)) (node (lf 44535523123217) (lf 1008916274136907848) (lf 44535523123217) (lf 44535523123217)) (lf 69826438094895)) (node (node (lf 10256777044239291965446) (lf 3178861) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 139101174472891) (lf 864777995511398430) (lf 139101174472891) (lf 139101174472891)) (node (lf 1761491) (lf 1769560) (lf 1761491) (lf 1761491)) (lf 112434676557187077582389332)) (node (node (lf 1318945) (lf 8855139796094808195088) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (lf 6510338135) (lf 114852675792889672121417788))) (node (node (node (lf 13624254603) (lf 141304224686305) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 783713199668314136) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 9371810782835944980538) (lf 59928820162573) (lf 59928820162573)) (lf 7584161865)) (node (node (lf 7600842263877932630150) (lf 3277117) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819308727) (lf 1144046255204073496) (lf 12819308727) (lf 12819308727)) (node (lf 101553901283135817486237712) (lf 1135019264605585484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1144046262788374734)) (node (node (lf 10537361555) (lf 3178869) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (lf 66526963769429) (lf 1135043461982748852)) (node (node (lf 87046201075363972919820312) (lf 7527046280379342618640) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197728417) (lf 8855355985369596788782) (lf 141300197728417) (lf 141300197728417)) (lf 17114587295) (lf 9445872513900345000124))) (node (node (node (lf 81000834017453136398098442) (lf 3260675) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 1135002771930857496) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 114909770817679) (lf 3293509) (lf 114909770817679) (lf 114909770817679)) (node (lf 11585104751533025091610) (lf 900805693018800156) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 114912724066449) (lf 9150593980134220103758) (lf 114912724066449) (lf 114912724066449)) (lf 132507192107241)) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672815) (lf 8855220876281263800364) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043081) (lf 70926621122649)) (node (node (lf 8265006124671624773776) (lf 9371756716550672252944) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115943859833552900) (lf 9298239972726016966702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141302345490641) (lf 17249067247))))) (node (node (node (node (node (lf 90117) (lf 17114816703) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 8264979093723850162192) (lf 12282355879) (lf 12282355879)) (node (lf 112163609419908) (lf 7896026217641687826484) (lf 112163609419908) (lf 112163609419908)) (lf 123709890896033)) (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452239) (lf 927841584031383576) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 927847081992372288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68726792233005)) (node (node (lf 114910844690577) (lf 3490127) (lf 114910844690577) (lf 114910844690577)) (node (lf 16845873339) (lf 8855446047466539712540) (lf 16845873339) (lf 16845873339)) (node (lf 123709085524113) (lf 9372026966613175435342) (lf 123709085524113) (lf 123709085524113)) (lf 141303419363537)) (node (node (lf 121508719763613) (lf 3178881) (lf 121508719763613) (lf 121508719763613)) (node (lf 96114251527134608856825886) (lf 7896026213243641315372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1117015867454570696) (lf 16712114393))) (node (node (node (lf 13221568645) (lf 70926889590897) (lf 13221568645) (lf 13221568645)) (node (lf 1515697) (lf 8855355968876922372112) (lf 1515697) (lf 1515697)) (node (lf 48933166948361) (lf 9298023804341949300790) (lf 48933166948361) (lf 48933166948361)) (lf 876647)) (node (node (lf 25839664226315) (lf 3227925) (lf 25839664226315) (lf 25839664226315)) (node (lf 8855301943827497320592) (lf 918844280247222296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (lf 139104127393965)) (node (node (lf 1243039680132481028) (lf 3342681) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 68723570810909) (lf 9371729702649489375262) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852466261) (lf 9298276037806919712880) (lf 7852466261) (lf 7852466261)) (lf 2007283)) (node (node (lf 88521357582479) (lf 79170474541072) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 918828887621337132) (lf 140200551866543) (lf 140200551866543)) (lf 9224371956932425629850) (lf 16980598971))) (node (node (node (lf 13490004103) (lf 141304359002353) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 9372026932528314974224) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9150548930943806783542) (lf 5302231115) (lf 5302231115)) (lf 16443580645)) (node (node (lf 113809185431687) (lf 3424553) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859493557) (lf 131948912214040) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843418185) (lf 9150593976835685220424) (lf 62127843418185) (lf 62127843418185)) (lf 110621361578709332299202606)) (node (node (lf 963857191810515078) (lf 3342701) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115557138605) (lf 9371810767442782191646) (lf 106115557138605) (lf 106115557138605)) (lf 1777753) (lf 112434676557187076642734132)) (node (node (lf 18144022437905) (lf 6420178585559972954128) (lf 18144022437905) (lf 18144022437905)) (node (lf 96718788228421268288241696) (lf 7896044228741662457902) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8523604047) (lf 139105067180221))) (node (node (node (lf 1155085) (lf 9482770506747171700960) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 963857187447488536) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 8265069188806141919290) (lf 114912724082829) (lf 114912724082829)) (lf 16175145161)) (node (node (lf 18143082831885) (lf 3244351) (lf 18143082831885) (lf 18143082831885)) (node (lf 855785096552431766) (lf 8855220867485170778140) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709085573325) (lf 9150666036628746534988) (lf 123709085573325) (lf 123709085573325)) (lf 1144045712696787118)) (node (node (lf 12550660251) (lf 3342709) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 8855401012569777553438) (lf 35738356211743) (lf 35738356211743)) (lf 53332287234073) (lf 16711868599)) (node (node (lf 123705863954589) (lf 7084333429808762830864) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595480224) (lf 8855364992568851546158) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70925010280529) (lf 70927023825007)))) (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 1106053) (lf 1106053)) (node (lf 466993) (lf 864770298930003984) (lf 466993) (lf 466993)) (node (lf 14430101705) (lf 8265069185507607035956) (lf 14430101705) (lf 14430101705)) (lf 141302345441441)) (node (node (lf 112710479126669) (lf 3260685) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583834161) (lf 1080963973643681816) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806735) (lf 9371873836529263165504) (lf 61028331806735) (lf 61028331806735)) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850312) (lf 3260753) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 6715398556030482104350) (lf 1548349) (lf 1548349)) (node (lf 8855378520966094717072) (lf 1117024657037197396) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507057660081)) (node (node (lf 990895282853224602) (lf 3309953) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115691405471) (lf 9297996777246626889772) (lf 106115691405471) (lf 106115691405471)) (lf 1827037) (lf 17249018041))) (node (node (node (lf 1105927) (lf 70926889525313) (lf 1105927) (lf 1105927)) (node (lf 1908921) (lf 8265069165716397735952) (lf 1908921) (lf 1908921)) (node (lf 14564270277) (lf 9150503894947532996662) (lf 14564270277) (lf 14564270277)) (lf 876611)) (node (node (lf 43433863553039) (lf 3162391) (lf 43433863553039) (lf 43433863553039)) (node (lf 168229171806260) (lf 112155823800344) (lf 168229171806260) (lf 168229171806260)) (node (lf 1712209) (lf 7896125307828606435400) (lf 1712209) (lf 1712209)) (lf 9298240007368015970476)) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (node (lf 95509714830349899919687708) (lf 8264961087021922041886) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1540282755513507922) (lf 1163278) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 1990867)) (node (node (lf 105014031999119) (lf 1134986279256260624) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551833759) (lf 8855364991469339918380) (lf 140200551833759) (lf 140200551833759)) (lf 8389369941) (lf 16846315707))) (node (node (node (lf 1138699) (lf 141304358969569) (lf 1138699) (lf 1138699)) (node (lf 12685025453) (lf 711654505045000216) (lf 12685025453) (lf 12685025453)) (node (lf 15772278987) (lf 9150593966940080570422) (lf 15772278987) (lf 15772278987)) (lf 15906676901)) (node (node (lf 96217938911371) (lf 3277107) (lf 96217938911371) (lf 96217938911371)) (node (lf 134152768102564) (lf 1008923970718318616) (lf 134152768102564) (lf 134152768102564)) (node (lf 62127843418129) (lf 9372026963314640552008) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735759)) (node (node (lf 7896026205551422750854) (lf 3260783) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996946589) (lf 8855337962174994251806) (lf 103915996946589) (lf 103915996946589)) (lf 53332287348809) (lf 136905641205941)) (node (node (lf 18143888220177) (lf 711647911599128592) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691421857) (lf 8265006131814288850990) (lf 106115691421857) (lf 106115691421857)) (lf 17114603743) (lf 141304224522429))) (node (node (node (lf 24740957921293) (lf 9482761497348356702400) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 918828887084204056) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 9298239979323086733370) (lf 121510062301381) (lf 121510062301381)) (lf 16846266603)) (node (node (lf 44533509398543) (lf 3375425) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953526455) (lf 9297978754052024352796) (lf 12953526455) (lf 12953526455)) (node (lf 132505178595529) (lf 9372081008709192351820) (lf 132505178595529) (lf 132505178595529)) (lf 70926084202577)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 9298239963929923944478) (lf 69823350956063) (lf 69823350956063)) (lf 103971162662587912732344344) (lf 17114521783)) (node (node (lf 106113677893777) (lf 8855220860888101011472) (lf 106113677893777) (lf 106113677893777)) (node (lf 680003) (lf 1144009971320127534) (lf 680003) (lf 680003)) (lf 106390194929471084095537232) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 70927023841377) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 9371810759746200797200) (lf 1368229) (lf 1368229)) (node (lf 14362984648) (lf 8855446060660679245876) (lf 14362984648) (lf 14362984648)) (lf 9445746397716005191840)) (node (node (lf 6346382602072256233604) (lf 3211535) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702673) (lf 102260219002904) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967755) (lf 1135012667535818816) (lf 131405666967755) (lf 131405666967755)) (lf 132507057873101)) (node (node (lf 115459056910483) (lf 3195219) (lf 115459056910483) (lf 115459056910483)) (node (lf 33539064438813) (lf 7527055295275178770462) (lf 33539064438813) (lf 33539064438813)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 1144001175226966046) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 864785692092792876) (lf 140200686117047) (lf 140200686117047)) (lf 1827027) (lf 141303956283577))) (node (node (node (lf 1171591) (lf 70926620958785) (lf 1171591) (lf 1171591)) (node (lf 15772016813) (lf 963849490866536464) (lf 15772016813) (lf 15772016813)) (node (lf 15638077641) (lf 8855364996966898057270) (lf 15638077641) (lf 15638077641)) (lf 1990885)) (node (node (lf 81605370651179753903570950) (lf 3293463) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 168232929935414) (lf 1117004865827602456) (lf 168232929935414) (lf 168232929935414)) (node (lf 44535523155985) (lf 9298077857433082495048) (lf 44535523155985) (lf 44535523155985)) (lf 69826572574799)) (node (node (lf 10256777031044749778950) (lf 3539297) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115557187765) (lf 7379562407478526738462) (lf 106115557187765) (lf 106115557187765)) (node (lf 1777879) (lf 1556542) (lf 1777879) (lf 1777879)) (lf 66528305913909)) (node (node (lf 8191210140627843104910) (lf 7526974222785304559632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751483038) (lf 9371954890327439704108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16980353229) (lf 70926889492541))) (node (node (node (lf 9597722763) (lf 141304224751857) (lf 9597722763) (lf 9597722763)) (node (lf 15906218149) (lf 963856087935844376) (lf 15906218149) (lf 15906218149)) (node (lf 44535388921869) (lf 9298276005921082507318) (lf 44535388921869) (lf 44535388921869)) (lf 7449944167)) (node (node (lf 113811198828687) (lf 3178813) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655831) (lf 1144037459110920216) (lf 3825655831) (lf 3825655831)) (node (lf 62128917192721) (lf 1008918473160163404) (lf 62128917192721) (lf 62128917192721)) (lf 140203773485231)) (node (node (lf 5972959257) (lf 3375473) (lf 5972959257) (lf 5972959257)) (node (lf 9298023808194401697948) (lf 8855355976573503766558) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 48934106505241) (lf 1135043461982863540)) (node (node (lf 53328528744465) (lf 9297870661063897497616) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557171361) (lf 900815588623450158) (lf 106115557171361) (lf 106115557171361)) (lf 14967038111) (lf 139104127525053))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 927837185984806936) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 8855337980866691924032) (lf 130306155323533) (lf 130306155323533)) (lf 1958123)) (node (node (lf 97316511015053) (lf 3195205) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711688377) (lf 8855301932278463594524) (lf 16711688377) (lf 16711688377)) (node (lf 132505178595473) (lf 8855401038958056620110) (lf 132505178595473) (lf 132505178595473)) (lf 111225898279995991998988336)) (node (node (lf 33537319477261) (lf 3416479) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576082975) (lf 7527055302971760164908) (lf 34638576082975) (lf 34638576082975)) (lf 103972048137830297449857048) (lf 139654621479094)) (node (node (lf 864779649745649808) (lf 7600869285471334072336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 9150593962542034059310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 106390194929469984315408416) (lf 14093889002892771967038)))) (node (node (node (node (lf 106501) (lf 70927023808577) (lf 106501) (lf 106501)) (node (lf 1908903) (lf 9371846788543219826704) (lf 1908903) (lf 1908903)) (node (lf 14362984582) (lf 8855274924974350483510) (lf 14362984582) (lf 14362984582)) (lf 843877)) (node (node (lf 7527046286980775231620) (lf 3326223) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 963875879145439256) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967695) (lf 9298167925027583557696) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823917)) (node (node (lf 5704687645) (lf 3211609) (lf 5704687645) (lf 5704687645)) (node (lf 68723839311925) (lf 8264925058224903012382) (lf 68723839311925) (lf 68723839311925)) (node (lf 133055269986450) (lf 9150666047623862812768) (lf 133055269986450) (lf 133055269986450)) (lf 1990771)) (node (node (lf 34636696838159) (lf 131948912214083) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911309487) (lf 9150449846254446313516) (lf 105015911309487) (lf 105015911309487)) (lf 2056403) (lf 8523833403))) (node (node (node (lf 1677860873) (lf 116061638510497148659564608) (lf 1677860873) (lf 1677860873)) (node (lf 128655344124076) (lf 9298167898639304491024) (lf 128655344124076) (lf 128655344124076)) (node (lf 119311039013061) (lf 1080963973643927606) (lf 119311039013061) (lf 119311039013061)) (lf 7852630117)) (node (node (lf 81605370723245044522893318) (lf 3244321) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 958517) (lf 1080977167783411736) (lf 958517) (lf 958517)) (node (lf 62128917192783) (lf 1117002666804412488) (lf 62128917192783) (lf 62128917192783)) (lf 110621361578709332567834702)) (node (node (lf 100615985488019) (lf 3195245) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916399665309) (lf 8265006123018195828766) (lf 103916399665309) (lf 103916399665309)) (node (lf 14430134423) (lf 1933420) (lf 14430134423) (lf 14430134423)) (lf 112434676557187077582389300)) (node (node (lf 18144022470681) (lf 9150287701274697891856) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356260897) (lf 9372080991117006307372) (lf 35738356260897) (lf 35738356260897)) (lf 6510338127) (lf 114852565098911132447113276))) (node (node (node (lf 1171595) (lf 141303956250849) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 819741997224149016) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625468997) (lf 8265042167208377647162) (lf 59929625468997) (lf 59929625468997)) (lf 8121032777)) (node (node (lf 7600842271574581174410) (lf 3309885) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639127) (lf 7084261378811794538524) (lf 12416639127) (lf 12416639127)) (node (lf 101553901350691461298487312) (lf 8855401037858544992332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1144046262788374702)) (node (node (lf 10537361547) (lf 3195253) (lf 10537361547) (lf 10537361547)) (node (lf 35738356244535) (lf 8265069173412979130398) (lf 35738356244535) (lf 35738356244535)) (lf 53332287332377) (lf 17114800371)) (node (node (lf 87046201075363972919820304) (lf 7600833256674315042832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695649) (lf 9298077843139431333934) (lf 141300197695649) (lf 141300197695649)) (lf 9371954918370892693662) (lf 9445872513899808129212))) (node (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 1144009971319816216) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629901) (lf 8855355995265201438784) (lf 130306960629901) (lf 130306960629901)) (lf 68727060930637)) (node (node (lf 114910844559503) (lf 3342661) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819341499) (lf 918820091528314908) (lf 12819341499) (lf 12819341499)) (node (lf 132506252353741) (lf 9298167932724164952142) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363565)) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216672799) (lf 9297942734051098345516) (lf 69823216672799) (lf 69823216672799)) (lf 136904298930377) (lf 13872528070709319761976)) (node (node (lf 1008911880453079184) (lf 6863008529720864587792) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 9372026949020989390894) (lf 125907840344261) (lf 125907840344261)) (lf 141302345490593) (lf 17249067231))))) (node (node (node (node (node (lf 90119) (lf 17114718431) (lf 90119) (lf 90119)) (node (lf 11745419399) (lf 7379562399781945344016) (lf 11745419399) (lf 11745419399)) (node (lf 1026932878649892996) (lf 7084387492795500675124) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 141302345474209)) (node (node (lf 95117487743109) (lf 3178765) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 100061195714584) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 8265069192104676802624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 110016824881924623630630988)) (node (node (lf 7674566190327676371080) (lf 3178833) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325083) (lf 9298239962830412316700) (lf 12819325083) (lf 12819325083)) (node (lf 132505178546321) (lf 9372062995410194464846) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363505)) (node (node (lf 121508719730829) (lf 3211649) (lf 121508719730829) (lf 121508719730829)) (node (lf 96114251527134608588390430) (lf 8855256905078282829868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136354476007624) (lf 16712114361))) (node (node (node (lf 11074117765) (lf 70926889590881) (lf 11074117765) (lf 11074117765)) (node (lf 1450121) (lf 9150503874056812068880) (lf 1450121) (lf 1450121)) (node (lf 12101460473106039078920) (lf 918834385179476022) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 942183)) (node (node (lf 43431850270731) (lf 3277077) (lf 43431850270731) (lf 43431850270731)) (node (lf 3959873589) (lf 927851479636181016) (lf 3959873589) (lf 3959873589)) (node (lf 14966972559) (lf 9372062987713613070400) (lf 14966972559) (lf 14966972559)) (lf 9298240007368016167116)) (node (node (lf 1243039680132513796) (lf 3440987) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 68723570745373) (lf 7527091324072197799966) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852433477) (lf 9372063014101892137072) (lf 7852433477) (lf 7852433477)) (lf 16846332147)) (node (node (lf 105014166282391) (lf 963849490866044944) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 8265060173910305767468) (lf 140200551866527) (lf 140200551866527)) (lf 1810525) (lf 17114816755))) (node (node (node (lf 9731907717) (lf 141304359002337) (lf 9731907717) (lf 9731907717)) (node (lf 59927477755949) (lf 9298275985030361579536) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 9298122883533751631926) (lf 13893214411) (lf 13893214411)) (lf 15638241477)) (node (node (lf 96217938927759) (lf 3162419) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859460773) (lf 136347495596056) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535388905489) (lf 9298167929425630068808) (lf 44535388905489) (lf 44535388905489)) (lf 110621361574202983892762670)) (node (node (lf 963870386419851410) (lf 3162479) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139101174472885) (lf 7527172388865490616350) (lf 139101174472885) (lf 139101174472885)) (lf 53332287348821) (lf 136905641320629)) (node (node (lf 53328528793625) (lf 6715326490739862650896) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288176160) (lf 8264979110216524578862) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8523603999) (lf 141304224719085))) (node (node (node (lf 24740957888523) (lf 9482770506747171569856) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 1008893184392282136) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8855364999165921312826) (lf 130305886871749) (lf 130305886871749)) (lf 16712016073)) (node (node (lf 44531361898509) (lf 3277119) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655833) (lf 9371729701549977747484) (lf 3825655833) (lf 3825655833)) (node (lf 132505178595533) (lf 9298239989218691383372) (lf 132505178595533) (lf 132505178595533)) (lf 1974385)) (node (node (lf 12550627475) (lf 3252619) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 8855446048566051340318) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769369) (lf 17114751191)) (node (node (lf 106113677910161) (lf 7527055287578597376016) (lf 106113677910161) (lf 106113677910161)) (node (lf 9445602264933327044768) (lf 9371873826633658515502) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 53332287299617) (lf 70927023726687)))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 1138821) (lf 1138821)) (node (lf 860209) (lf 8265006115321614434320) (lf 860209) (lf 860209)) (node (lf 13893181575) (lf 8855364995867386429492) (lf 13893181575) (lf 13893181575)) (lf 141302345375905)) (node (node (lf 112711552868493) (lf 3293453) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 1116992771199516696) (lf 7583703057) (lf 7583703057)) (node (lf 12322920488879407095882) (lf 963875879145603136) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252833928) (lf 3293521) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738222026805) (lf 6862972508620426952734) (lf 35738222026805) (lf 35738222026805)) (node (lf 8855446076609906966672) (lf 1135039055815114836) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419117745)) (node (node (lf 8117414157133615939724) (lf 3342721) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117051) (lf 7379562415175108132908) (lf 140200686117051) (lf 140200686117051)) (lf 1810635) (lf 16712016089))) (node (node (node (lf 1543626759) (lf 70926889394241) (lf 1543626759) (lf 1543626759)) (node (lf 1908873) (lf 8855364976076177129488) (lf 1908873) (lf 1908873)) (node (lf 15638012101) (lf 9298077847537477845046) (lf 15638012101) (lf 15638012101)) (lf 942147)) (node (node (lf 43432789794827) (lf 3211543) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378164162030911540) (lf 963882476215304216) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 44535523156041) (lf 8265060189303468556360) (lf 44535523156041) (lf 44535523156041)) (lf 9298226494919463764140)) (node (node (lf 47832447000599) (lf 3440993) (lf 47832447000599) (lf 47832447000599)) (node (lf 95509714830349899919622172) (lf 8855256897381701435422) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12617996333166656897046) (lf 1228822) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 2007157)) (node (node (lf 7010483411371519295630) (lf 1143993478645219344) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551768223) (lf 9298086849239174463532) (lf 140200551768223) (lf 140200551768223)) (lf 15101305037) (lf 2072701))) (node (node (node (lf 1006739467) (lf 141304358969537) (lf 1006739467) (lf 1006739467)) (node (lf 11879686285) (lf 774704900767711256) (lf 11879686285) (lf 11879686285)) (node (lf 13893197963) (lf 9150666024534118629430) (lf 13893197963) (lf 13893197963)) (lf 16443547845)) (node (node (lf 113810124955787) (lf 3309875) (lf 113810124955787) (lf 113810124955787)) (node (lf 134153036538020) (lf 1080981565829988376) (lf 134153036538020) (lf 134153036538020)) (node (lf 62128917192777) (lf 8855365009061525962828) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735727)) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 139100905971869) (lf 9371846796239801221150) (lf 139100905971869) (lf 139100905971869)) (lf 66526963769431) (lf 139104664461493)) (node (node (lf 53328528777241) (lf 8264852992934283558928) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744829) (lf 8855301942174068244526) (lf 141300197744829) (lf 141300197744829)) (lf 15101321375) (lf 139104664527069))) (node (node (node (lf 42333143965709) (lf 3162371) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585039) (lf 963864884028997656) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (lf 1941739)) (node (node (lf 44532435656717) (lf 3522881) (lf 44532435656717) (lf 44532435656717)) (node (lf 16711622839) (lf 7084387479601361141788) (lf 16711622839) (lf 16711622839)) (node (lf 114912858284177) (lf 963883575726997582) (lf 114912858284177) (lf 114912858284177)) (lf 70926084186193)) (node (node (lf 1946378253) (lf 3187075) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148527) (lf 9372026940224896368670) (lf 34638576148527) (lf 34638576148527)) (lf 103972048137830297584173080) (lf 139654621708502)) (node (node (lf 123705863938193) (lf 9150368766067990708240) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (lf 106389051217826615441096736) (lf 14093889002893577404478)))) (node (node (node (node (lf 1204363) (lf 70927023841345) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 7527172381168909221904) (lf 1450151) (lf 1450151)) (node (lf 117661570236550) (lf 9150593965840568942644) (lf 117661570236550) (lf 117661570236550)) (lf 9445746397716005126304)) (node (node (lf 7526974222789667537028) (lf 3244303) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 1008908577555300376) (lf 16174686383) (lf 16174686383)) (node (lf 14966989007) (lf 1144019866924777536) (lf 14966989007) (lf 14966989007)) (lf 139104127639725)) (node (node (lf 3557007385) (lf 3359063) (lf 3557007385) (lf 3557007385)) (node (lf 68723570860077) (lf 7600842271570151194654) (lf 68723570860077) (lf 68723570860077)) (node (lf 12470512451469814947906) (lf 8855446079352376918102) (lf 12470512451469814947906) (lf 12470512451469814947906)) (lf 9445818464107209818288)) (node (node (lf 18144022421519) (lf 864785690951942188) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115691307167) (lf 7896071249239915102252) (lf 106115691307167) (lf 106115691307167)) (lf 1827019) (lf 136905641107641))) (node (node (node (lf 11208417415) (lf 70926084087873) (lf 11208417415) (lf 11208417415)) (node (lf 15772115117) (lf 1080943082922999824) (lf 15772115117) (lf 15772115117)) (node (lf 14027399305) (lf 9150512902146787754038) (lf 14027399305) (lf 14027399305)) (lf 1990891)) (node (node (lf 81605370723237347941498886) (lf 3522841) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 113255335444504) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 9371864833728054919240) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574767)) (node (node (lf 10256777044239291973655) (lf 3195235) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 106115557187757) (lf 7527136360068471586846) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564384919) (lf 1605700) (lf 14564384919) (lf 14564384919)) (lf 68727329300565)) (node (node (lf 8191210140627843072142) (lf 702640712344371216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588483047582) (lf 9298239971626505338924) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14832738461) (lf 68727329366077))) (node (node (node (lf 10403029131) (lf 141304224751841) (lf 10403029131) (lf 10403029131)) (node (lf 12684992653) (lf 1008892084880637976) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 8265006138411358617658) (lf 59928820162629) (lf 59928820162629)) (lf 7449927719)) (node (node (lf 6420178585566483398790) (lf 3195197) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228309015) (lf 1117024657037197336) (lf 4228309015) (lf 4228309015)) (node (lf 101553901350691461298487368) (lf 1080976068271833164) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 131407411798191)) (node (node (lf 84628054252200188107210760) (lf 3457393) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9298023808194401632412) (lf 9150503881753393463326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426882073) (lf 1117027414004498612)) (node (node (lf 53330676293649) (lf 6420241635954756255760) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 8855337970971087274030) (lf 106115557105825) (lf 106115557105825)) (lf 17114587343) (lf 9445872513900345131228))) (node (node (node (lf 81000833945388945089052676) (lf 3227907) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 1008901980485435416) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 9371846814931498893376) (lf 130306960629957) (lf 130306960629957)) (lf 2056427)) (node (node (lf 114908697059469) (lf 3227973) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 123709085556937) (lf 9150548944137946316878) (lf 123709085556937) (lf 123709085556937)) (lf 111225898279995991730552880)) (node (node (lf 4093878285) (lf 3441021) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705567) (lf 7600842279266732589100) (lf 69823216705567) (lf 69823216705567)) (lf 123709622509769) (lf 139654218825910)) (node (node (lf 1008894837821505680) (lf 8264952072126085890064) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025179345) (lf 17249067259)))) (node (node (node (node (lf 4630618117) (lf 70927023743073) (lf 4630618117) (lf 4630618117)) (node (lf 1450149) (lf 7600977371862391160848) (lf 1450149) (lf 1450149)) (node (lf 1646665) (lf 864791189650931766) (lf 1646665) (lf 1646665)) (lf 876645)) (node (node (lf 7527046286980976582788) (lf 3457297) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953460881) (lf 1008911876090232856) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 9371954901322555981888) (lf 16040714443) (lf 16040714443)) (lf 139104396091597)) (node (node (lf 1243022086335823876) (lf 3227993) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 35738221912093) (lf 8855220868584682405918) (lf 35738221912093) (lf 35738221912093)) (node (lf 5973385299) (lf 9298240000213807661152) (lf 5973385299) (lf 5973385299)) (lf 958579)) (node (node (lf 88521357615255) (lf 702640708586242064) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911309471) (lf 9298023798844391161900) (lf 105015911309471) (lf 105015911309471)) (lf 2056395) (lf 17114833147))) (node (node (node (lf 4899086345) (lf 116061638510497148122693696) (lf 4899086345) (lf 4899086345)) (node (lf 128654538801290) (lf 9371954874934276915216) (lf 128654538801290) (lf 128654538801290)) (node (lf 128107668971721) (lf 1116992771199762486) (lf 128107668971721) (lf 128107668971721)) (lf 7315693637)) (node (node (lf 113809185431691) (lf 3277089) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094107701) (lf 1144027563506122776) (lf 4094107701) (lf 4094107701)) (node (lf 53331750412305) (lf 1135017065582329928) (lf 53331750412305) (lf 53331750412305)) (lf 110621361578709332567834670)) (node (node (lf 118208171532435) (lf 3244397) (lf 118208171532435) (lf 118208171532435)) (node (lf 139100906021045) (lf 8855301933377975222302) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 1949806) (lf 1827031) (lf 1827031)) (lf 112434676557187077582258228)) (node (node (lf 18144022470673) (lf 9297861653864642740240) (lf 18144022470673) (lf 18144022470673)) (node (lf 70922862583869) (lf 810743596075876398) (lf 70922862583869) (lf 70922862583869)) (lf 8523620447) (lf 141304224768245))) (node (node (node (lf 13624270987) (lf 141303956250817) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 918821190502694936) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 8265060181606887161914) (lf 59928551661581) (lf 59928551661581)) (lf 16175145189)) (node (node (lf 7600842271574581174406) (lf 3326269) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 7084324429206577840156) (lf 12819292327) (lf 12819292327)) (node (lf 101553901350691461298454544) (lf 8855446073854818779212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1080995317913600174)) (node (node (lf 12550643867) (lf 3228021) (lf 12550643867) (lf 12550643867)) (node (lf 35738356244511) (lf 8855364983772758523934) (lf 35738356244511) (lf 35738356244511)) (lf 48933972287513) (lf 16712098007)) (node (node (lf 87046201075363972919787536) (lf 8855211853688846254096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7121298999747529801888) (lf 9371864819434403758126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1843297) (lf 9335178535360133824700))) (node (node (node (lf 81000834017453136398098436) (lf 3293443) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040452263) (lf 98961684070424) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 9150503900445091135552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727060930605)) (node (node (lf 97317584773261) (lf 3424585) (lf 97317584773261) (lf 97317584773261)) (node (lf 105016045559963) (lf 8855355975473992138780) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709085556881) (lf 9371954909019137376334) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107217)) (node (node (lf 103914386186381) (lf 3408255) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216607263) (lf 9371729710346070769708) (lf 69823216607263) (lf 69823216607263)) (lf 123159866687688) (lf 113643749955257345633878072)) (node (node (lf 1008911880453062800) (lf 7896026197850478526480) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112713432342661) (lf 9372062977818008420398) (lf 112713432342661) (lf 112713432342661)) (lf 123709890961617) (lf 17249067199))))) (node (node (node (node (node (lf 548871) (lf 17114718399) (lf 548871) (lf 548871)) (node (lf 12282290311) (lf 7527136352371890192400) (lf 12282290311) (lf 12282290311)) (node (lf 125357748953220) (lf 9150503893848021368884) (lf 125357748953220) (lf 125357748953220)) (lf 141302345441489)) (node (node (lf 112709673787525) (lf 3195149) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458745999) (lf 963870381587218456) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 8855365002464456196160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110016824881924623630630956)) (node (node (lf 7674638247921714299016) (lf 3211601) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16845889723) (lf 9372026939125384740892) (lf 16845889723) (lf 16845889723)) (node (lf 8855446076609906966728) (lf 1080981565829988436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507191877809)) (node (node (lf 846764701413228684) (lf 3244417) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96114251522628260181950494) (lf 7084387488397454164012) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 778333) (lf 17249018089))) (node (node (node (lf 13221601413) (lf 70926889590849) (lf 13221601413) (lf 13221601413)) (node (lf 1908913) (lf 9371864802941729341456) (lf 1908913) (lf 1908913)) (node (lf 12101532535098593320968) (lf 7896125297933001785398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 843843)) (node (node (lf 25840603766799) (lf 3293461) (lf 25840603766799) (lf 25840603766799)) (node (lf 7718002741) (lf 1080973869248479256) (lf 7718002741) (lf 7718002741)) (node (lf 16040714383) (lf 9372081002112122585152) (lf 16040714383) (lf 16040714383)) (lf 9298240007368016167084)) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 95507501207548606221221916) (lf 819741999237611550) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (lf 16443662547)) (node (node (lf 105014166282383) (lf 1008885487810838544) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015642808479) (lf 8855355984270085161004) (lf 105015642808479) (lf 105015642808479)) (lf 6510321749) (lf 17114816747))) (node (node (node (lf 13490004101) (lf 141304359002305) (lf 13490004101) (lf 13490004101)) (node (lf 59927477723173) (lf 9372062961325334003728) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 9371909859828724056118) (lf 15772262603) (lf 15772262603)) (lf 16443613413)) (node (node (lf 113810124972175) (lf 3195187) (lf 113810124972175) (lf 113810124972175)) (node (lf 103366442524836) (lf 138546787287064) (lf 103366442524836) (lf 103366442524836)) (node (lf 62128917192781) (lf 9371954905720602493000) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 963870385950048390) (lf 3211631) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472877) (lf 900806792530427934) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882133) (lf 139104933028069)) (node (node (lf 35736342749201) (lf 7084261372214724771856) (lf 35736342749201) (lf 35736342749201)) (node (lf 96718788228421268019740704) (lf 9150422825756193669166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15101321431) (lf 141304224719037))) (node (node (node (lf 42334217674763) (lf 9482770506746634698944) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304812884109) (lf 1080950779503951896) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 8855446063959214129210) (lf 112713566560397) (lf 112713566560397)) (lf 7449976939)) (node (node (lf 44531361898505) (lf 3326271) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 819740899725983772) (lf 8120639513) (lf 8120639513)) (node (lf 114912858316945) (lf 9372026965513663807564) (lf 114912858316945) (lf 114912858316945)) (lf 70926084202605)) (node (node (lf 12550627467) (lf 3375481) (lf 12550627467) (lf 12550627467)) (node (lf 35738356146207) (lf 9150593953745941037086) (lf 35738356146207) (lf 35738356146207)) (lf 66526426767385) (lf 17114751159)) (node (node (lf 123705863954577) (lf 7600842263873569800208) (lf 123705863954577) (lf 123705863954577)) (node (lf 9445602263833815416992) (lf 1008901980485746734) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70925010280481) (lf 70927023726655)))) (node (node (node (node (lf 1204357) (lf 70927023841401) (lf 1204357) (lf 1204357)) (node (lf 860217) (lf 8855301925681393827856) (lf 860217) (lf 860217)) (node (lf 14430052487) (lf 1008905279020630068) (lf 14430052487) (lf 14430052487)) (lf 9445746397716005191888)) (node (node (lf 112710479093893) (lf 3326221) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 1135007169977434136) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 1008911876090396736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016824881924623227781164)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 35738222026797) (lf 7084333437505344225310) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855446076609906933904) (lf 1144046255204073556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9445818464107210014928)) (node (node (lf 990895282651873420) (lf 918813493921603600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691372719) (lf 7527136367765052981292) (lf 106115691372719) (lf 106115691372719)) (lf 2056413) (lf 16711884985))) (node (node (node (lf 1122439) (lf 70926621089889) (lf 1122439) (lf 1122439)) (node (lf 8560118009300832780424) (lf 9298086833846011674640) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 13490495625) (lf 9371864823832450269238) (lf 13490495625) (lf 13490495625)) (lf 13060808272824844976194)) (node (node (lf 43433863667727) (lf 3227927) (lf 43433863667727) (lf 43433863667727)) (node (lf 168232929902644) (lf 1008918473160097816) (lf 168232929902644) (lf 168232929902644)) (node (lf 53331750412365) (lf 8855355999663247949896) (lf 53331750412365) (lf 53331750412365)) (lf 9298240007367613317292)) (node (node (lf 47832447049751) (lf 3473761) (lf 47832447049751) (lf 47832447049751)) (node (lf 95509714816837451367415836) (lf 9297978755151535980574) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14564384979) (lf 1310752) (lf 14564384979) (lf 14564384979)) (lf 68727597867093)) (node (node (lf 8191075032088930599054) (lf 5829873768000938803216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9371810785588751548590) (lf 8855446056262632734764) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16980386013) (lf 70926889558125))) (node (node (node (lf 1812062219) (lf 141304358904033) (lf 1812062219) (lf 1812062219)) (node (lf 15906250925) (lf 810733698323546136) (lf 15906250925) (lf 15906250925)) (node (lf 1053955576194228362) (lf 9298239977124063477814) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16443547813)) (node (node (lf 96217938911367) (lf 3326259) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675520925860) (lf 1135024762163740696) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53331750363153) (lf 9150512914241415659596) (lf 53331750363153) (lf 53331750363153)) (lf 132507191861423)) (node (node (lf 5972893719) (lf 3309935) (lf 5972893719) (lf 5972893719)) (node (lf 7084401006900703232156) (lf 7896125284738862252062) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348761) (lf 1135043461982863588)) (node (node (lf 53330676293661) (lf 8855148803294062952464) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 9298023799943902789678) (lf 106115691323553) (lf 106115691323553)) (lf 14967038159) (lf 139104664527037))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243183) (lf 1008900880973791256) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (lf 16846282987)) (node (node (lf 82209907429036952849055752) (lf 3547567) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12953526453) (lf 7600923335263932383260) (lf 12953526453) (lf 12953526453)) (node (lf 132506252353743) (lf 1080977167783460942) (lf 132506252353743) (lf 132506252353743)) (lf 111225898279995991999184976)) (node (node (lf 2214830093) (lf 3219847) (lf 2214830093) (lf 2214830093)) (node (lf 34638576148511) (lf 9372062969021915398174) (lf 34638576148511) (lf 34638576148511)) (lf 103972048106303450790821912) (lf 139654621708470)) (node (node (lf 123708011454621) (lf 9297942718657935556624) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 8855401021365870575662) (lf 46734412161093) (lf 46734412161093)) (lf 106390194929471084095471648) (lf 14093889002893577273406)))) (node (node (node (node (lf 80273610948740) (lf 70927023808625) (lf 80273610948740) (lf 80273610948740)) (node (lf 1515687) (lf 8265042144118633463824) (lf 1515687) (lf 1515687)) (node (lf 13826064518) (lf 9372026952319524274228) (lf 13826064518) (lf 13826064518)) (lf 9445746397715736690848)) (node (node (lf 7527046280383705464964) (lf 3260687) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 1080966172666970136) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 8855446067257749012544) (lf 16040730831) (lf 16040730831)) (lf 139104396091621)) (node (node (lf 5704491033) (lf 3490135) (lf 5704491033) (lf 5704491033)) (node (lf 35738221977645) (lf 783713202218582046) (lf 35738221977645) (lf 35738221977645)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (lf 9445818464106941382832)) (node (node (lf 34636831121431) (lf 819750794189783086) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200686117039) (lf 8265006130714777223212) (lf 140200686117039) (lf 140200686117039)) (lf 2056415) (lf 9445854496202495295672))) (node (node (node (lf 1237127) (lf 116061638510497148659695712) (lf 1237127) (lf 1237127)) (node (lf 12550791307) (lf 8855446040869469945872) (lf 12550791307) (lf 12550791307)) (node (lf 15638143177) (lf 963870381587464246) (lf 15638143177) (lf 15638143177)) (lf 16242262244)) (node (node (lf 81605370723245044590043146) (lf 3178785) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 499765) (lf 963883575726948376) (lf 499765) (lf 499765)) (node (lf 62127843434569) (lf 927851480038883400) (lf 62127843434569) (lf 62127843434569)) (lf 69826438291503)) (node (node (lf 10256777044238889312262) (lf 3309923) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115557187741) (lf 7600923336363444011038) (lf 106115557187741) (lf 106115557187741)) (node (lf 14564384919) (lf 1704016) (lf 14564384919) (lf 14564384919)) (lf 68727329169461)) (node (node (lf 8191210140077751713934) (lf 8264843985735028801552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371806279240076607646) (lf 9372026947921477763116) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16980353181) (lf 114852675792889672658419804))) (node (node (node (lf 1155211) (lf 141304224751809) (lf 1155211) (lf 1155211)) (node (lf 15906349229) (lf 1080949679992307736) (lf 15906349229) (lf 15906349229)) (node (lf 44535388872717) (lf 8855301948771138011194) (lf 44535388872717) (lf 44535388872717)) (lf 8121098345)) (node (node (lf 7600770206283894702214) (lf 3244349) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691307031) (lf 1135039055815114776) (lf 3691307031) (lf 3691307031)) (node (lf 101553310987325458780586000) (lf 1117004865827668044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773255855)) (node (node (lf 10671595675) (lf 3482023) (lf 10671595675) (lf 10671595675)) (node (lf 9298023808193998979228) (lf 9298077834343338311710) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332287332425) (lf 1135041812513980596)) (node (node (lf 87046200935750735069642768) (lf 7084324422609508073488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197728433) (lf 9371846805035894243374) (lf 141300197728433) (lf 141300197728433)) (lf 14966972575) (lf 9445872513900345131196))) (node (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1080959575597105176) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 7600977398250670227520) (lf 121509793800333) (lf 121509793800333)) (lf 1925323)) (node (node (lf 97317584773263) (lf 3260741) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228358203) (lf 9371810766343270563868) (lf 4228358203) (lf 4228358203)) (node (lf 132505178579145) (lf 8855446074954330406990) (lf 132505178579145) (lf 132505178579145)) (lf 111225898279994892218925104)) (node (node (lf 6241624093) (lf 3506557) (lf 6241624093) (lf 6241624093)) (node (lf 34638307647519) (lf 8264925065921484406828) (lf 34638307647519) (lf 34638307647519)) (lf 136904298930391) (lf 2039929)) (node (node (lf 1008911880453079196) (lf 8855247882485865283600) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 9150666020136072118318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141302345490649) (lf 141304358985919)))) (node (node (node (node (lf 565253) (lf 70927023743041) (lf 565253) (lf 565253)) (node (lf 1515685) (lf 918813494458548240) (lf 1515685) (lf 1515685)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (lf 942181)) (node (node (lf 1171471) (lf 3178773) (lf 1171471) (lf 1171471)) (node (lf 16174817457) (lf 1135012667535654936) (lf 16174817457) (lf 16174817457)) (node (lf 13893197967) (lf 9298239982621621616704) (lf 13893197967) (lf 13893197967)) (lf 132507057627309)) (node (node (lf 1243039678521868292) (lf 3277145) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 68723839311917) (lf 9150368773764572102686) (lf 68723839311917) (lf 68723839311917)) (node (lf 64327403610181) (lf 9372026976508780085344) (lf 64327403610181) (lf 64327403610181)) (lf 1007731)) (node (node (lf 88521357615247) (lf 918813493921251344) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866551) (lf 9371810775139363586092) (lf 140200551866551) (lf 140200551866551)) (lf 1663131) (lf 16980599027))) (node (node (node (lf 4899151881) (lf 116061638501487749844697152) (lf 4899151881) (lf 4899151881)) (node (lf 128655344107658) (lf 9150666003643397701648) (lf 128655344107658) (lf 128655344107658)) (node (lf 8560262142083443753096) (lf 8265105215404137693238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852564549)) (node (node (lf 87420906365063) (lf 3293473) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094074917) (lf 117653516222488) (lf 4094074917) (lf 4094074917)) (node (lf 62127843434513) (lf 8855401035659521736776) (lf 62127843434513) (lf 62127843434513)) (lf 110620845065368920025317422)) (node (node (lf 100615985488007) (lf 3260781) (lf 100615985488007) (lf 100615985488007)) (node (lf 139100906021037) (lf 9150449838557864919070) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967038103) (lf 1998964) (lf 14967038103) (lf 14967038103)) (lf 112434528969722038816768052)) (node (node (lf 35736342749213) (lf 9371648630159615164432) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862583841) (lf 7896026214343152943150) (lf 70922862583841) (lf 70922862583841)) (lf 6510338079) (lf 139105067245805))) (node (node (node (lf 1269899) (lf 141303956119745) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 927828389891653656) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 8855355991966666555450) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15638241481)) (node (node (lf 7600842271574514024582) (lf 3162431) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292311) (lf 7527046286976412385308) (lf 12819292311) (lf 12819292311)) (node (lf 101553901350691461164236816) (lf 9150593979034708475980) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9372026984762365821102)) (node (node (lf 10671579283) (lf 3277173) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 9150512888952648220702) (lf 69823350956091) (lf 69823350956091)) (lf 66526426865689) (lf 17114800343)) (node (node (lf 88521357631633) (lf 9297933711458680799248) (lf 88521357631633) (lf 88521357631633)) (node (lf 9445602264933595545776) (lf 927837186387722286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332690018385) (lf 9445872510601273245884))) (node (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226767) (lf 963869282075574296) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 9298077853035035983936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722466349)) (node (node (lf 114909770817677) (lf 3375437) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001528627387) (lf 9371864809538799108124) (lf 138001528627387) (lf 138001528627387)) (node (lf 132505178579089) (lf 9150666037728258162766) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107185)) (node (node (lf 103914654638221) (lf 3506559) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 7084360466799689891884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136354476007638) (lf 17249018101)) (node (node (lf 12148121765) (lf 9297978747454954586128) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 9372080992216517935150) (lf 125907571875973) (lf 125907571875973)) (lf 141302345474265) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p529234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc6954e33852e0f9a1c5c38b1a6529c65388d2a9b3b367435245698ad238c64798e2f92de246a1e6c3cd1a651ffe3ff8d3c9c5b21bc4784e2b927a38a64b2895c9137220c44d48979c3a1cfa43dc87b112d22be18183010b45119e2338d2890ef22bc0eb88771175389e0008151032e04c2712c6d91a7937166e288c49c4731243b08d1a9c43172c700474f8b661d3a70fc5451a19035e06b8d2a9c3b23dc4a6895e9c3721bc49c4e198432081c21f84189c2f16b43078595090537766ee88aa8e2b16cc241859d0fa91c3e38a82270e1d3856157886f90de2312709c8cf0e76220c4b141a1834234ba708c96d11e123264b288c89c1f25344724df79bee22aa706c87b127d19b669580330a7a129420d425985ea015c3368259047d382e391877f0edd38260cd8d329c0f0654098425584aa34c2702c96d1155380e01984a7083503c60788d2a9c0316b43074dff8dc6139436d4df38a3e18fc1f8405b8486016c6f94dfd8dd2199c35d4dfb800204cc1bd81368f9319b43e482570d4d037634f86930479036e06d801101b937e64a0888d92522232433c7c907b2219a6fbc96d127137d61418243049234a40298df38ce608f26f8c26b0ce61b726e8c003000204cc6e880ba9bdf37440594ded8bc6248637684d490ff21fc4904deb89622ae26f4c7a70c6d37262998dc89b57219c6a0486990d235024c5cdab1a6522fe45f89291315379e0ee88ab12da22da6f2c94d1215378e457896511c51bf637e8d3a8f071e0c69c4de192da22426efc057002d37764b689188fff1ffc69945358c9234ea215c42b0a6a10626edc46700b2113a279c4f30215226644c8929129d3766244848b1a6e10a420b4dd78e0634da6eac6890d0a090c3d683569b871c6c38e8dc29ba704c46e8c8951b9f25944574dc39b8634fa6e6c209045d372e07e829b0125372621584189b8f1914328822e9b8b25b44ac4d8180ae09546c04da38e3a368a6e1c64d0c6d37062798d369b7f12240594dbd80ae19cc120493580ae0902439c873126a18ba6ddc0ff08de02526dcc8ad1b6f25bc46348b390fe22ca6dac8070eea18d43714db390fe22626d8c8070dc536be0268dad84b234a26d5c61d0c361f843fe86bb0dd635026d4c2b71b4f053c0914da585ee0ab26d1c2b90561368614c81069b3f25bc4494d8f8022363a01bc0371a5900c60188d2c9b3b18d43a744798022002c23c809a9b370aec1584d99829a04821e8c3d11a5d365e33486fb0d4d00c60188d2a9103220c4404d958542041a6c9c86d12da2412644cd93191233e44188c84991320bc41a8c889b2733fc67b8833190d1b7e36f8d3c876b0ed469946df8cd21bec36f4d918e9e34fa01ac0351a59363e336823c8c17182c69740c18526010406081069b1b039405a4d8b88f234a26c4c01b001135fe1de87b1065135c6005843b08da1012538c41d0912149c0198414911f220c44747098c8e1c243e286a681eb016c69680330932106c20b8533085234e469a8a711ae2354407c80f51a5e34a46bd88f710f622946bf4d8185f608e26bfc01d02a214840b7811e9af710a469a841d1ace35d46a94d7184fe0b546994a719a5a35c40198499083614cc69c852714e2053c09a4d498e1234ea538ca711a6634b46b880330932105c2148d35083614cc69c841d0a7a2a0c69e805b115622bc437887711e2238c6a4826b1af635fc11f82f5070e1f9c6a08d531a5203d406b8163036218346c08d3b0c7a2a446a78451012d360623987090a19354e2148d3507d2107400e8d671aa634ea6bfc8f11af6352413880330932105c2148d3507d210746bf8d7d1b0234a4134801d1aa7361c69f863f1aa5361e39186470c6d360602d8d2d04b234ec0198499082e107420d85331a7210a469a88f10c7a2a4407a889f1b0a02542288d809b0b05ac6c1c14f003e148408f4d818c7a23c46a74a9187d200645484d7b9a9200cc24c8417085234d420e841b0a7214f402d86350cda19d433b82331af234ec6b38d2901ea035c6bd81b10b4611c40c080989af70fa40af8157002e026400c845107e935260198499082e10a469a841d083614f402d8d511a9203d41208d290cda35ea538cd2d1ae200cc24c8417085234d420d85331a7210742938a831a7a016c13f8d5101be03e407a8d2f1a52054409a88ab10de23c46b38d3b0cda29c41204d71893200cc02d81931ae2037c13f8d329afb09441298d7c9a9312640198d491aa135fe12a82571afb34a46bdcd671a7535e631c863d1aef18dc6bac66d1a752a4629083f69507126402d8d69050619cc6a885050db929c61d2839d152229c435c8a829ae70adc08e4d71893200cc0c9819701ae03e46974d6f804e05bc6944d6d8f5a148c39c873d0c760b046b5cd3b0f9234c26b4c033094e105a6b3c01d07d2117431e83f49acb10ac69c4d638c3e18a43464d6187d218fc28f845707e1350e33386e91a85357e07a850c9abb09ac1368d5b847a356602d8d2a9aaf0c0402f823e9aab00ac0008d53082e106424c85411a5600b46964d53883a10a42188d351a72147c1fb4d518066126406c4d4f87d2353629083f09a9700c407c81a301ad352606f80f902c606c203ec24902ea01e603c800300f9351e07080f501fe34ac697826d0173066405bc0b7000a02e26a2c0f51a51350e31e84550d09) (ReplayFast.packedGroup 6 0x34a2282c5051a6d03fe6978d3701fe34a26a2cd2b1a8a34da03fc07f1a5102f605e8d2a87630ec469943b7876e34ca0c6c063061606e40c6418f80c60c2c0c7418b861606e40c5430986b20c2c18446cb8d9634f2250cd3d094234aa24ec49d1a791b5e36b8d3c81a7034c69546cf8d9e34f2251c4a31a7912a604f86b1095612a2068c0d11a55031e0638d2a8187030c69540cd819a34aa064c0c91a55125e69e84971a6d129e69e84a71a5512462488d36893334dc24c8d2a892b125469b44a5894a34aa06cc0d91a550ece1d98d328dbf350436f8d3a8db71b6c69e46e38dc634f2370c6e11a79036e06d8d2a9b1f363c69d4d479a6e351c69442db85b634b21d5c3ab1a6504fe09f8d2c873f0e7c69942d985b234ca1cec39d1a650b7616e8d32874f0e9c699439b873634ca1d4c3a91a650e3e1c78d329adb35b46a04d699a7a35a469541a79a6634bc0d38d2a893f127c69542879a6634f41438d2a893734f4695849b1a6d00ce0198d2a85c7049c1ac82e2858f0c2c16342cb8e5a0b2a164c30b0e5a0b22386cd410e1a34da1e7cd2f079e34ca1eacd3107aa34ba13bcd3d04ee34aa07bcd2f01ee34aa13acd3304ea34f2137c26f1a651c1e69e87071a6d1c2e69d870b1a6d03f669780fd1a51040e69781031a6d03ee69b80fb1a5503ce69480f31a550f5e6a083d71a61040669481011a6d09c61388d2a88f334ec69a84791a5121964328d408ea31d4469f47578eae34fa3acc7591a7d1d4e3a98d3e9b2f350469e8d971a750d561aa8d3086a70d4c698435186a234c2353c6a71a751ab63568d3a8d2b1a5469d46a38d4634ea34fc69f1a75368604f84ab00c63682044c0891a51094e1298d3a849f093c69d425b9a62096c694424b849634c2131cd3104c634ea12ecd3b04ba34c2126c24d1a51097e69d825f1a51098669882611a5109461288d2884cb34a41328d3a84cf099c69d42cd86161cb4166433d867a34c21a6c34d1a610b3e185872d059d0cee19d8d3086970d2c6984343868634c20d0c1a11a650f4e69783d31a6103c669780f11a51077e0ef8d2e82ff34c4694817f1a5d180e69b86031a5d18366a08d2f0c1a34da304cd2f1a6e182469c40f99a5e34ac07c8d369a9734bc6968d2b1a9634da2bfc57f1a71050e0a18d2c82930524696443f8a860fb4255843e8afb15f469c450f8a1e34da2c2c5851a7116062c08d38880b101469a4403880634d2203c4071a6935566aa8d368e471c8c69f48079a66201c69e45379a5a14dc69c45418a8234b216fcd2d05be34ca3c1c7831a7d14ce2998d388dbb1b7469e46a58d4a34ea355c6ab1a751aa63548d3a8a1b143469b4d5f9a5634a46af8d368a17142c69b46938d2634ea272c4e51a6d138e2718d3689cf139c69b44e189c234da27ec4fd1a6d13ee27d8d3689ff13fc69b44779a6a11dc69444759a6a11d469d446b9a6a11ac69b446788ce34d2232cd3508ca34ea236cd351a6e11b469d46998d3234ea23dcd2908f634ea230cd3708c234ea048c0911a511a863508d3a89f313e469b448380c619e42558482890f0fb403186790956121a043c0871a5111a669d84691a51118e69484631a6d11f633c83ed095611f2239cd3b1a5211cc69b4d8b9a6a362c69d43fb87f634d2237cd351a6e11bc69444f789ee34da27ac4f51a6d09a633c8063061609a26abcd571a61095e69d82571a610bee69882fb1a6509fe13f8d3284ab09546944dad9b5a34ea140cd33050234f2339c6731a7903d60938d2b01ea34da29ac5351a69008e0118d3487fb0ff469a4d6f9ade34d2326cd3f0c9a34d26b8cd351a7234dc6b88d3a9d0b0034005828309360362708c2eb03f522ae70888aa9ce700343398e729d07002c20c4e818262398408f4e7f829a381c73081229cfb065c0a681309cf7002c20b4e798016106a703c14d1c0d035606a8d2a9cef0aec7388e699cd2049273acdc50e8139ce139823c9ce31c7415d82ae9cdf0fa41fc84c107ed220e44188a88297052c696486390c63502736cd390dca1b9c28886071a810c8e19181229cd71ed47294e6990de227a2c1c5831a71399e0068e6584d608f2731c11f026e3986702889e86470c8c3434e5f805a053472ec1950265382613582811c1202da490c4551241396e34c87189cb3003413e823c86af0d5c6984e5785aa04c272ac6670dce1a12729c71d05761d046e282b09ca325b44364e4f8f660f0457a438d871a34ca726c6670dce1ecc3434e4b892e10fa724c1530ad51b6669e86d91a810e861d08d32828f051c6964389871234ca401c8031a65391e01680088c93009c32484049c8b009c324840884cf34c41338d288d5f34dc38b84570cc610062008d3480b70a0c02d410982120894082419180be057411f4187832216440c346ab8d5e18c435543c3801e0054049420b8786082c1e240cf819e032c00b47038c6a1db236cc7030db1390e24c84169c83149c20d4e3f888a17542d14e3b85e621341ef415b82b605741204cdf8af638ea0a2c1451a5920c64188ce310663372418c831106a337a40dc81b1a4a208468d481b9066206c68f4e3d8326036c6958e3d13d602bc5164e3d8152029c5f14e3b89d2183a71cc193028a34b40958129186d05160a280130291026e04d8d289c6f23144b688d29c6b00ac29984990835381e0168e0684ff)) (q (ReplayFast.packedGroup 6 0x370e6e18d348c33375469846178a8606e440684ab0c31078e0f18d2e83cf079c69741a59a5e34cc0d28d2c835734b469981ab1a5504ee09d8d2c834734bc69681a31a55185640684ab03721852307c543101a12ac3074613901a06e42a18612836306e42a1880d0956185a093c1b9024e0d640d846118a8606e42558610836f049c1ac809f036d06be0dc8127013e06ba0dac1b9024e0d6404f81b48c0b35043028d2e8c0334e43008d2e8bff34e42ff8d408bfb34e42fe8d3683e707cc697484f909e3502422c8451a81202e40686b106b2202a1d2c3a51a6506a669981a91a550676697819d1a59067e697819f1a551fde6a087f71a651fd63fa8d409003200469e405580aa34a202ec05d1a55016602c8d2886030c046984307860e34ca182c3051a650bf669982fd1a610bfe69982ff1a610c0e1818d308d9b1b3469e43ad875a34ca1d1c3a31a65032e0658d2a8aef15dc69c45758aea34e229dc53b1a5905060a08d2c8a5f14bc69c43af875e34ca3cbc5430e5a20343cb484b9096350242ac8551a81216e42d8d408af715ec69c45798af234e2392c7251a7d1c9e3938d3e8e931d2469f47458e8a34fa3c7c78f1a711e2e3c58d40858734c41618d3e8f2734fc3c98d408f0b1e1469f47959a7e1e5469c42c59a7e0b146984025804a34a2014c0291a691c5e40686b109561c5a144c6b1013e0d6414441799a5e05e4694417b9a6205ec69741839a62060c69741819a5e060469441859a620614694417d9a6205f46944081810234a2420c8411a81216642c8d409087210c6a047d9901a1cb418587d88f8334c43e08d3e8f7b35043de8d3e8f7f34fc3df8d3a8f9b34ec3e68d3e86830d0469847c79a6235043e38d3e8fa334fc3e88d308fa734c43e98d3a8f9f34c469d87cf1a7d1f0e69887c31a750cfe19f8d30813b02746944099813234a2049c0931a51025e04b8d288e1334fc6a08d3b0e1234da09ec13d1a5904460888d2c821f043c696434f869e34c23aac7551a7d06ce0dc809f06b206ca0d6c1b9024e027c1ac81ac8313018c0dc8188830f018c18581b9030d09f613e8d3c84f709ec69542e185c234b2142cd33050a34f23c6c78d1a711e063c08d3e804300846944433886634da216c42d1a6913a62748d368a07140c69b4437886e34e221ecd39087a34da280c5011a6d361e69d8d871a7d1be669e86f91a751a463488d3a8d3b1a7469d4711901a1ac433c87108e1f203433c84ab0d621c3a38cc80d095619e438c44eb89d634da277c4ef1a6d1c0669e87011a6d1d1e3a38d3e8e9b1d3469f474b8e9634fa34bc6971a75190e3218d3e8c9f193c69f46479a7e191c69d469b8d3634ea320c6411a75192e3258d3a87ff0ffc69a46518ca234d2322c6451a69025604a8d288813102469a408b811634a2238cd3708e234a2041c0831a51023e0478d28810b0214694405780ae34a2013cd35004e34a2029cd2b00a634a2382cd3d0e0a350237fcd3d0dfe34ea139c2731a790a0e69e82831a551ffe3ff8d40892734f42498d368d931b2469e46c78d8e34f237ecd3d0dfa34da217c42f1a6910e621c8d38886b10d469b4d659aca34d2214cd35085234da218cd39086234da541cd3d1a562a0c69b427984f234ca089c127022510ee69c8d37087634d26a8cd2b1aa234da389c6790d6212ac38947d5901a19e439687d48faf2034185872d0cf21f5a36ac6d51a791b4e3698d3c8da31b4469e46718ce234f2335c66b1a7519be3378d3c8cd334f43348d3a9af735ec69b4d539aa634da1f3c80d061606e41f34391872234ca1a3c3471a610cd619a8d3087cb20340dc835907c9217642e8d4090bf217c6a04345868a34c2199c3331a610e661cc8d3287bf20341ac830b07bd07860f08d2e83d307a46974393872634ca1e4cd31079234ca428c8511a8121364268d4086730ce469843dd83720d6418583dc87c320340dc835906160f821f1c80d06b20c2c0dc83e286930d2469841ef83de34ba1e5cd311a5e0f2c69941f183e234ba19bc3371a610e561ca8d32908f211c6a043db9a820f6c697486190c2350242bc8571a810e5e1cb8d3283ef07dc69741fb83f634ba0fcc1f91a5d07f60fe8d2e83eb07d469745118a2234da283c5071a6d14262848d3690d721ac6a047f99a821fe469e47cb9a821f2c698484990923502305cd410c1634e2429c8531a810f666a08d2f07b234c23bfcd410efe34fa3e2cd411a761f1469f47919a8234e43c88d3e8f0f1e1c6a047fd9a661ff46a047899a821e2469c46fb9a8234f437d8d3a87a335041e88d32879b35041e68d309ad735ac6a04d499a82352469b4dd79a82375c69e46079a8234e43038d3681bf037c69545fb9a8217ec69747fb8ff63502402c8051a7914fe29f8d2c9013202469945318a6234e22fccd410bf234da2fbcd410bee34e22facd390bea34da240c3ed00c612ac33c84808fbf2034396830b0cf21f7a3edc80d0cf20c2c3ed47dd8cf20c2c39687dc890b0fb40318679090911fe1f68063095611fa0f5c1eb1a5d07b60f68d2e818b031469540bf817e34aa0f2c1e51a5d042e0dc84ab013e042a086c063095606e408641098372018c255809f0211041604f84ab00c606e40824107813e12ac03181069b2b027c03184ab1b2913c62788d368183018c25580c089db13b469b408d811a) (ReplayFast.packedGroup 6 0x3445cb813f02822e3402184ff03a607140e689d716122b7405f81050216022c1508b8f098e2e6227fc03702822e3427f8b090256103c5ca44ff82822e3409f80d1172e10345c884bd11b1050609f80d1172e133c26084b5099a275c5c78b91173201040618d950116380209fc4ff0b7604fc5c082e502822e54710891501a22e5c2d38155007623664eb81df1c01169e2dc88b511de24cc2d345bb9c4216ec3a2c4311719171643880088b77107471080d1172e16ec2e285848b7716ec2dc88d88b8b388448a80d1172e17142d3c5ed0b4e2e4a2e2c03f1c4203445cb892d12d623f421384250cb22e644958e35173a204c5cf85c5172a04b43b08b808b8b00cc01c84ff122a10445c88b931c02046429281df16fe1d143a589d70c6e17143634e35972604642928e338e922dfa495c7910b7f14945c944ff9c4224540688b9700162c240fd85bf01f200dc095812903362e545c08411081e2e440578b7107520e6c5cf8b870f362e4c70585a709fe17b45cc892b103a1acc4bd89790fe138860688b971c33156c5c9491581a22e5c0e28b09122a05442a78141172924560688b97038a2c240e68add02ae074c4eb89150b6a0624045491581a22e5c0e989d7001624545c884ed1c1538465cc8b8f173a19ec355491581a22e5c0e28b09039a2b740ab81d313ae02fc2448431006e06bc2e9841290fb24a443e800881a3002c06889150a0613f470549159c22034402089150212042c150829317322dc470b85cd1c0216c40458611171e0b9c2618b8c9c2f2c240cc81bb015e2b745c885b10b9218542154e1181a238445ca8031017e04ac58440d1922a275c0e581c315ba2c242d885cd1c2e03a430880d105ce2e4425c8b8c9c2f24544eb81cb15ba070c58481571c222e54008800b1c2e025c07180329c2f173427a84e3171a2e4453881af006d384648a814d00161edc2ba8e0b1c02245401881411612070c4eb84fd0212022a705cb8d17262e3c1f78402922b380c48a80329c0707b4700cadd12eb045c5c949678aea101a48ac9d712ce245458480a9172200dc208812b172925a62ae8b9292cf1edc30449158022002c0f181e713ae039404948d9972a10445c847b7806e053c534477d8ac629a23bdc4e3172d196e1f78b928b8b02ac0548b7116120a5414483ac8b830a8408645138066106204fc2a1013d0b9e2ba857b172629a45cd82e70b8a144c5ce872f0b56172c30a85b10a57045c56e4513973616bc30a85970b9617342d58b090e661f640dd8b7f069a2b72173c57b173629a420e852b0aea2e6417386ed102e1df45cf85af0b961852173cb9b05ce2e4c28987f90b5514b649488f88a272e6c5cc8657172a144c3978733173a2dfc4228b9f0b821dcc381877b05d21b6c4b3820312f624544bc852d05c61fca295cb8d14d215ec5cd82e70aea2e545c985130cb62e6432b86eb0dd21df44228b9f0b821dec4b3897b122a14aa3becb9b17262e7439786470d4e18d46c8465b8cc6171438b82a113ae072c0e18add161216c42e686148b8b2e6c5c98859109e2e7439785ab8e461db2041cb090b92070c0dd842b13ae2b745cc85b110b2213c42d8611173a2e7c5cd85c50f320b9c46c8b930e5e16ac04185751719020e20e865b01061df43db896912d625d26ffc41d08a20fbc48bc535080123666ff8b0881070a84389822d0cba0434041808b080a11545c745c590b62e6c1738b09109e2e7c2e28859173a1e6436786fb0fe20ecc4bf8979126225ec48b896711b22e3432d877d0e621ed419d8b7e91b317142ba8b93172a144c095852c885717245348b0903762b742d8861103861b9421588d9098638045c648d98ffe2b744eb8b8f01161114241810900f211fc33480c9111614d435383b3129a1eb46b582f511b20cb2215c5c914d22c240dd8add0b6218440e189d70dd2380c5c684c3171e022c222810908fe032429a8b710d6a2e7c2158e098046101a701ca69161238062ba8dff972a04ac6fac2df028936762668b8d0816359469fc54f172934f622b8b8f08fe16b42da81f69a77115c29a4d3784d612a46ba844d047910ae37281bb038a2b745cb85b1108a13c437486110d56022c222810508fe030c0a6842a9a5734f46958e851a6d34be7088d2e9a6b39cc69e480d9cda34da358ce091a791abe72c8d3c8957203435884ab0d5d34a669f8d9d1a750c2e69a8d3b1c8a34a20dcc80d03720c2c71946499a6a34a43248d3a9a8320342558e5a9a7334dc69c8e351a55033e0678d2a8a8734dc7218d2a87870f0c694405b9a7a016c69543ed9a7a150c1f68e4a86b30c2c1ac8e3a99bf203466f46d98db234da698cd3f1c1635023e4cd371bfe34f206ec0dd1a751cb66a08d310f9234ea33ccd3d1c0634aa031c54300c619e4255880d1c2d1c5603184ab0cf21cb440687149bb720342a184ab1c4136be2a1880d095638023a7c74f1a7d34b6255854307da386212ccd2904b234ea457c8af1a6113ce6d78d3a885734b469c842b1a69027e0dc809f09e536d669a8ddb1a5134ce6998db51a79219e6a08d311a76219c6974dcb9a5e372c6944dd99bb234d26ddcd371a5e34d46dd8d289bbf377c6944dc99a72372469a4dc79b8e34d26f8cd2b1bea34f26d8cd331b6234f26eacdf11a7936f669e8dbd1a5124d649a8d289b0334c46948d811a65))) (q (q (ReplayFast.packedGroup 6 0x16b40a083730d3217242228b9508fe11f42dd857b1726045c2928add0c8e078c0bc808f01022c2400b812b0222168c3df872486e701fc5cb84cb1722050403f8b9705ce041453480d113ae12fc5cc83730b761d121b9c5750a422e4a0a0ca6901a22e341b98b91028212e44eb437394d202fc34c841885cf04145c782e70cb62e32173cb8f14e204145c7845700fe2e5c53480d1017e1a641738b951726045c56e81e3161204ac0a1800f002a025a03fca6906e6275c28c8a690e6a2e542a7837313ae0414068807f1722050425d874517310416534810506f22e5c39a8d3e86f329a40688105132a0de45c784b312d22e421bcc5a7172a1a642e38b911b5e12fc1bc8b988a332e3c53884c105ce2e321b9c4c9097a2e3c03f8b90820b04140138a6901a214645ca869917221cd45cb8575171a382c25c83728e6b1a645c88a6901a212bc25e8373171d14662938d650b81132e53480d10a31041653480d11a7a2e3c0828735172d041653480d10a3204145ca897514d2034405f89d701ca2e4c08b8add03c62c2406b812b10cd041669e8b8f12ea2e4453480d1020a171c4eb84b9097e2e345cc84cb0ae934f64ba8a7194d203445c884af172e12cc4cac51913ad25d634c8a6912ea17062e08a6892eb1a645ca8b930a923592265cdaf06f10b9e53480d1171e25a41738b990cc61464265474b8baa12a2265c2a114d2034405f8699172a2e4c2bf842b03be2c24095814902860bb4007811916fe132c29282cb0ca21022265c7910e921d2c38c87170cd21ab2173c4c709962e5c4eb82e70a3125a634c8b950b4e29a24b3c535080d1a664ba89d70d322e3c26289668d33259c34c85cf12ea275c26784d1172e2e646d7885b1736159c534496788162e3234cc5cf12ea26544eb8969172e15d430586010aee2e345348b9309a2131405f8b99171e11142158a71011e05e4040817f002e145c2d1896708fa149434c869d0e4b1c946c849679b16259c3d9864d0fbe2e72538c975132a25a45cb860113ae15d45c684c5171e11142688b990aee2e6c5c9860b09061a6434e8b9d101e1cbc5cf87651b2125a64ba89d7099225a24bac975132b0344534497588162e3428c8b97098225a65c7807f14d124565c6896914d123660d180d510cf00540a14745817e1cd45cb85ad0aea15ec5c98b9b0836111423e86990d3a1a4c5ce86370e5e1c8a39ac07f172212f41b9c9d7020b29a40828141009210745c880e10a322e5c25d8b9905422e4c08b8add0116077c08383728a5724a44a0451983da10ae56e897514d10de642d842b173505065c88b8d096a380c5cb413f8cba3502082ca69017e13e420a84fd172e29a427f85630a6501fe2ee807f13ae074c0fe81fb0bae055c22284cf09a62e345cc81410b6a02fc23e847f0d321a4c0478081002e2e4c29286370a32020e39285a280ff139c03f84cd027e2e4a03fc4e7088a12242ee8b99010604141bc84a9171a1b3c36480491b2a01fa041c4e70106038422285dd08a202fc2c585cf0bae17545ca8b0903ee2e7c2a7812b02d6022c0a4848300f20b4434e8885173a25b440988c510ca39c43c8413f8bba111406886e50a56162c2cc85d70baa07dc5cf808b103a120c09f452b8dca177424480e1088a26541bc84a91b3a1cd4045852a8e6b114423f8481003a01342d9866900ee1a9c44486390e6913fe5c68b9709f213dc4eb81d309fe1d1239ac96511ea0fd2379c5250f051bbe36386368b8302fc20c44ff89fe16ee5ca85a78a922e4a27fcb991726156c2ae855f0a46045c08c8b97171a2e6c56e8b7f03da1d244eb8e1109ea12fc2058b90841b1bbc10686f28857157c5c94373972e12ec5cc8489171a114406880bf03ee05ac03c8885111225b44b2894511ea10ac1b98b8d0cc6017406f84ff0e260a0a27fcb9f171a198c2288b97132a119434e843f003a2e741fa83f310261cd43c8886488572e3425d8b990cc6122422880bf132a1f84215805d01be09ac366871308ca00741fa861b0c3a1af2215c0d106e50de606880f1020a2e345cb8b91088a031c1b9cd3d02832e4c2ad8d64827f063c4334105972e158c20e80bf0a66106203fc07f0479034609f89d7010703440248b8d01062e5c0e284c1096a2c245c78b91018e175c0824083817e04fc4eb80d10092105c09f89d701a2012402285c90106382c082c13f13ae04240688049008a02fc045807f15ba005c0dd8105161104fe05f81cb0386074c07480ed15ba2c245cb80530b6217340a9861505ce2e3426284d109722e3c5cc8b91011e213c0698017173e2dc40a681ab02760de45c040d181a204fc5cb81c5039a2c2456e80c7172212bc25d8b8f17321704045413f81a204fc150810d02822e3c0418b91095a2e340a982e6810704fc2e480c701922c245b881bb15ba16c430a8083109e0df45cf414180a602fc043808b02a6005c56e82e703762e3458480c7172229c45ca814d027904fe5cc813f0b5a054c1738b8d096e2e442e480c7019218545848b71085606ec1b98add170e022c0ae8188827f2e645c78e110962130c2d78b91171a17240a040d1817e042408582a105262e645b880d1172e385c2e6813f171e384426185af171a050630882e6827f173408485ad010e01fc308801705ce04160af81af027a1062068c1cd098e2b740458b8e817f) (ReplayFast.packedGroup 6 0x1cac176820f06f2172442f885510b6307c212835f06d611142d68c191652058c2d14379988e30fc2f28379078a217460f836906be0dac5df8c1916521b3c14a85d701a61c4c254844504621ab21e2cc451b560f6415c87b518061a9c0ff82ce86f3215c4298c1f18820d7c1b584c718322ca461385d702c611142d985a285db102c145c4290a3e30da107c40b05da128c40387730eea311c332871b0e460de41e7878b041e30fc2ef85e50fe60f444bc8c1f12f623ac10582b90592300a107c723100e311c3b9885f10aa216c60f8c4518821e6414587ed12f225ec4758953084a16b430883c5078e1ed410786f0884b310462286330c6a12e461343cf8bc61e5c61f82f30c1e307c2d7881518890de633287771aca123c2bd863f187e17a4410881d1026307c6208c45079e0f2c38c869d0572309c39d845712b209644b688c505590bb6221840b05da0de424786eb084a3104150829b0e1e0a544fe8bbf1a6e029c2eb8b2886f3102c221848d05da0de427f8c3f0bc2177c2f187fd07a2307c22084a90bae0ed41d8845f18821ba426384d3184e27f40248293087e041c6c5445f8ffa311c4298295188a1c4c3cc87ef12fa25cc4b887b9063e08c45c144418bc61ff462385df0bc20bb42208445184e132426389fd1882012442982a1087e365462287130f32117c3f788ff12f625e227fc3790b9212a42c6844b088a183c61387fd10aa216c3ba8c45188218cc25cc67b0d49123625c85e5187e1724308858d0951110e206840b094e110c25c848d099706ac0a444b985da123c375842518820a7c1508a87183e07444fe44438816129c176840d0885123e3c487fd0ee5110e13f8d59088512360a88a868887069c06a80f7084a1ff4215c3d107691096375871718810de63b8877318861c8c3bc87fc85db1994331877318821bac3fe428d8c9a1d52106c2ed0cca1e5a0e2c6690cd6202a0aac1a303f503be20e8584817f00ec0778a69017e105a077c07f01de0a345cb8a6902aa2e6c2b2843082ab29a470c878881df00ec5c88b9f01de1acc5cc86b916e20a54331828d172e204c40c8711173a2e6c348869714d202fc20d875d0c6d03be1468b97173e01fc0aa881d102620645cc8b9d173613dc28286fd171e275c07784cb14d238642db807f08762e4c22e817f0fbe04647194155883a0a3403f815509fe29a20aac07f0076375c146850d038a03fc5c78b99172e2e445cf85c30b5217bc497895712aa083422e8155087507161468b97084a2b741bc8157038910961468b97039a29a21bcc28d172e0de40e2cb09038a29a21bcc03b00fe375c146850d0dc22e3c4348b91173e170c0628379126225fc21281b30ba610ac3db841a885701fc495843a884b00ec5c885c307421fc43cd8b8686f3110c481848c851b00ec5c88b9f0b8601fc1bc860d0bf2109427a85010a062e3c7088b9913ae03bc22188550d660a345cd86570dea254c4bd890112f2123c0548b0902ae06cc3f9442580fe0de448a860686f301fc1bc8b990a02109403f86090b8214dc0a68a6881df275c0778b8e884b01fc1bc8b990a0224521bccb9f10222e7440b8b9b06f21d245c98b7f023229a21bcc03b0dca2e445cf86b310222e742d78e250f420d363ea8668807b18c4712403b80fe00f45cc803b17260d345cf881d172e138c27884e9171e275c5c684251c160fbc6ff864d004e1b9c291849b01c618221a6c42b007600f45cc879d069a0de45cb882f0ec22e6a215c03b007a2e6403f8b9d1c2220a43bd434d869a10aa1bcc5af06f10d363ce8b81007616dc1bc8b9709721f641a0834d170e0a945bf44b9807600f45cc882f17362e4c3af87830a8a2e52213c6d10c6d10965c78b93171a0fbc2004379972600ec03f84e309d22e3c5c683ef1bfe10043ea864c81df2b7403680998132003404e403f8346052a01dca69007e2e6c1bc807f0c0e161403f8a69007e2e6c1bc8607172e00f45cc865709c213b421d8b8f13ae0a340e9803b084a24bc4ab889d12aa03bc22e86f686f301fc2b28567172e13a45c6403f807a01fc01f8155172e138c42a8e1082ab3864534403f80fe1e4401f8b8d0b7e10ea01fc07f0c0e2e5c534803d173200fc0aa84e713ae074c1bc84258be6161c2f843798cb2109a0aacb990cb201fc3038b97171e38442d48841173e16f425c403d80fe370427284eb09de275c5c78b8d172e00f42d4837902aa35244248853173e2e742de8a6903a6158c2f781fd0f2224b43da896b02fe23f422e842482ab0de403f84e5171e13bc5cb85a91b82275c2758b8d007a1df428c8b9713ae01fc53481d30ec22e043af8b950b7205542f688b511de24ca172c7a70475055609682e502a9146603f84eb09de0de42c98dc109ca2e5c4eb8a6903a62e7c3f381fb034e2e343308b8f172637fc38882950a31164e03f84ef09d613946e0849b0d9e1b2c28ccb97173e204c5ce89d716e2029c5848b8d171e2e4c7058a6907de009c0e9811903fa2dfc0ab85b7031e0d32265c1d314d112e62f58427925a25ac47e842686f301fc2758b8d173613bc5cb85610a6601fc2778b9709d62e345cd85610b050dce10182e285cf164c2cc8112828325bc45c41058b66120a061c0c3017a005a068c10f0222168a047c727010502060058011012501fe53480bf01a2041403f8b9705ce)) (q (ReplayFast.packedGroup 6 0x31c06988d88ef705ac3bd80e502ea02dc12b8e648fdf0bd417b877d84ae08fa2fcc95912c225b449488c51122229c158812305ea054c0a281a3034a064c17b836d047e02dc07282548a9f0fa4292801f0c7e225c1fb445f8e5e043c088840b083a05142fc871d0576153c2188d65086e0fa4292801f0c7e0fdc47b894d12be1cfc3a087770f5a1dc431a86330e5215fc3be845f0b5a38fa3bec5d50ffa182c2ff81b3093e168a2a7c5f905761c74205814503761074291854f07d2007c31f873507ee054c47888f7034a25b44a688c512be0ac439f82f706b615543bc83d91919153e39781110bf2148c20581450baa043c214854f0ee218cc394877d0b1a159425487f90d961de429187ef0dda342a2b2c429081a102c06380d311b2054c2f284090b5a2b022a7c42d08521cbc08885f90576102c087875b0dee15943fc884b1092148c3f786e90a9e2b0a3f7c5350efa1efe23a84088def148c3cb822305e21bdc21386cb0a6a1bb460846f78a461bac38b8c108bf3102c0a285d50e4616ec3b887850f0617e4214842f0c9a0fb431b844b0f4e12a440581aa8bf3102c39187710f0616ec0a281bb091210741f48521003e17e40a981a3034a1efc24b84270bc618e432389210dee0fda3f6c96511e91efe3c185210baa102c405858f0b3a1e9c66f84a91b0e13ac373854f9a0e153c68445f98a421fb400f85210baa10743dc87bf024606941d282a50bf2179c54a47ed892e109c36586470dda2b0a3dfc01f0a421ee440581230f520a9454947b987d222944a688f71af20fda3dbc8a911d2258c44f896d128a1ff4403898b0ef21cfa3cdc5b508111df671f84088ef7362c6d6809a8e8b18ec735473587d2149400f863f02460fdc25c88a4878f0f1c403472f881a102c0a343c789c213ac1e347278002048a1f6c6650ff2109c1f687970c9903362eb80cd02c206ca392c4d70def1acc47945878bae11342c346f58d6624ea378c51908ae1a6634c88f28d6725bc483469d9a2a04b4568469992de241c26a43c7886210a4391851f0e3618cc31a875b0ffa1de41e386e71a151a5e00486919ca223c232dcdad047917063bb87830e3a0ae43d8863f1c260ac2154c80705ea0a9415485c10ee235e43bb87830f621cec4af894d11ee24fc28c8d4304b1170640188070baa18d431987230b8209fc254858d088a1f6422f451987d2115c28c45c18c6a170412046598ef2201c3f085e30dd620dc4c1898712da25944a2895d13161cea32bc6471aed17e60d884e88be71dcc3ba86650f2e1c8a2f8c251045d17be0b183088bdb0a0436d45df8c661dd21e7c3d10761083e1e885e502a2065453241bb881606ec2dd83cf0f121e2c2ef820e8bd7058400b45df8572148c1648c00841f102c1e781bb041e212c3ba871b0c66216c3c487770bbe16ea2f0c1a50291177e15d8e710a46233c47489630e7e18ec39645c1889a12a46ac420f881606ec2dd83cf0f12083c2918a850a46153c61c45bf883a0a2a1e7c40b037616ec1e7820e8b7b11543748c28879f10741458d650a460f3c2aa8a848b771c8c3bf87708b730aec738801b0b53233409185a79252229a2c9c8790011161e25480cc8acb1fd4394877486f30bd41d841bb883a0de46b281bb09ff0a2c391442585421c5a145c63f07d2149400f8e711c5a0fda0ddc3791aca06ec145840b0ee21e0c27f84248a3300741fa44ff8c7e149400f8e6f091b23c44b688c51ce110963798c3886f306ec145820f0bc630e42a48a888377102c0dd87730eea19942bd87230f2e0bc429182bb180106ee2e4828b083a0de431a86330e521c8c3ad84251aca10e421b83e90c7e06ec30a848d08a214947388e2d07e112e64a688f6891b117c3ea87d90972099c22b848c89731aa436587170542123422b84ab82fe0262246c5251849117e22f86cb0e1e110c356445f8d4a115437687af19c9110e365829b0e2d06ee21285af0b5a18042d8844303761cc441387af0f621cbc60086ad068630720ddca8f185a2bac22a81cb03761a9435689ff165e0a6c08580c6888730ac629845708aa1ec4220c2670d5910963bc83cf8a4630f21bcc5c90516083c206840b0ee219942bd8cdf036236bc2c7858d0b621dc41bc87970a460bc45738a85022a30021bcc3cf0a921484540864d06f2109c20486eb095200340138a8b034e12ac150829501a90f3e6128a8506f238e40a781a5164d0a2e107840b09d213ac24b8431051610a4218851f187210c4214851f0a9a0aec38e863f0e7e38544ac43c7885218fc218851f0d4a1aa43d6873912be253447b8d531b590a2e391877505161dc21e2c6470d490a2e3bf877705da1b9c71185451875083e205828b041e13a42758497086610c461f8c41105e1b9c41a8c43183e0bcc3cb82ed9aea361a107c28b0816083c17685e3187e17246d7860f184e163c61b852306f31c8c3ba880b0da2109c6c384550c990bb620582ed0f061c8c3b842ed9aca102c2928c368517102c14587710ee6310c39187fd0ff20bb41e783c7188217541e28c1f108e0de21e7c84306f10f1e61f884506f331143978c3685db0bb4218428b88161e243bf83790baa1ff442587f9109a212461f8c1f18820a2c1e2c4c709a6309c4fe8445095203240638bbf06ce2ca21bcc78b0efe1e24332840b0eea311c31a86330e52) (ReplayFast.packedGroup 6 0x6ec2918e71118e25bc48388e104a6006c1e18e7704ba05ac12f80e101ee08bc100820d03ee177426e86e50dd61cb2106c1f107b20ccc3bc85e3041a31a212fc1a311b207cc13583b907b21f9c1c042538a6a1dea04ec14b007e06ac16d82df05c206f429a842d085e0b4404e800f002a148c13182c904a608bc1e18d8b01fa097c04b43c380361bda131c03f013a0aec0d5852302960b6c16f82e1037a00540dd813b021e003c29a842d085e0b4412e82630786006c73b816b0b0e08741ea82cb03ee07cc2e482930fe62ef22c3c22f0402041c0f9833314010f0e00a800f02fe362c04d426381c203940bf83c284bb0974131822e813b00fc0d5814b05b60b7c17081bd085a10bc168840d081612240a181930bae067434e8e71118e25bc44985870fde1fcc05b80e101ca362c04e47f38a6a09b424e866904ae18dc394872b0b4611d43e986ac8fdf009c01480e5045e02dc12e826d1a69161e29182d10b0e006401386f782ea39da2c3c2c90bae14d4129822f002e11342c386690c6e1ca439585a308ea093c37b425384a6080237bcd75002e1aa42c386fe8d3b05ac291869d1ced06f6168840d0816122420e81bd0dee050c0d1852305761fbc4b788c71ce11fbe483863b0e3a10743978e71119e23a44b1873f0e821ddc3bc87ad07b21edc22c80e509b2135c37285dd10d51ede0138dde8e5f18ec38e82f70f6a39d415646f78c761c74168813b0a4639c415d88c7119e25bc474890712c617843a087790f6a0f6433d816b0d8705fc359c01b1ced19ee0fb81f30bba038426e867b09ad06f616884890bca1bdc25386e90d661b0c2918e710576054c46388cd12de24a448388a709ba06f409046f785a2066436186b382a61aca361c13b0a46054c53046c18b5a1842359c5231ce20aec4668929114e048c34ec0190036377a34ac1fb0bca05440e3ca65153a071c4d3409d84ce0272348c0e50cb323cc35984d88b831e2412c85c08bf335d46d68d5c8be31ebc72a45bf84da1bac3f385658d82188c36144cb88a2026a22fcd59002d110e6cf88c687ff015c11e824d0be10fb61408dbc878f0fa400e851906db1a44105426584be099411742a9834e07ea105c04d1c8d06ee6ba87ee835735940a5c03f02930b442df403f881a102c20e81bb0292003c01f87710e46052c2188d65086e0aa40a3414b881600fc3b881490e460aec38d8773003206ec20684890a46052c0a782d502461edc1e3414b801e051a01fc149008e003400781bb081a102c01f87230b761e143c1877507da175410585210852009c1ff83fd005218dc22587a70952202c1b681ab02950db637585e30cca102c0a7836d0d3a2abc221871714de0a8403789a686db1754332840d0362337c2d881a706da03541cb81f286db03dc0648dcc8417003c00c840d0816082c152814705aa053c20584cb074a2a4a105c777081a102c0a3841d029e048c450896f123615cc2f187b9085100fe205820b0eea17540a4800f057619943bb80190376103420e871d0a9e10a46b283ff0a4620dc31b84270dee112c3fe84a905aa00fa105c149001e10342058147083a1ddc0a482bb0e36153c6b2852300521d6c0a7845f0f160b2c53e41498376102c20e814904160fa400f836d0a4a18fc1fb88f7129a257c2b28431086e0aa42f9c7770bc31c7415d873e8553123c00f83e90a4a18fc1fb88f7129a257c45288f112da231424487710ee61c6c16a82bb0562201c2a78735024a1d0417a82a90dd605340b587ad0f5e20941e586f104ce0d52247c2d5091d1596105841d06da05240a7852985761cd21b6c20b003e05242058489083a1c8c2dd87710eee1e0c0a7852106da13a427084ed09d6125c3dc811f02d62aac4d18ac1158601b43738829013a361c34a8ac6884b099c355436d8a4210742f18573123e253448589210cad082e6b281490416102c39187750baa10a42dd864d03760b5440384090dd6178c6d7869d0c6e1c3c349420b9aca05240dd840b04161ddc3bc877305aa1ff2105c2bb0e3a05240dd82d506da35942918149029e10b421481bb081a102c24484250ee6005c22f820b0b0e132e55f812f14c1082e3c58523029e19e42518ac914fa2afc1648529025e0f343f98a61153226040b081af041623bc476445f88161dcc29185f305e229f2212c5230ffa201c32c87b70f621eb43d781230242006c0b58d8b04ce027421286aa86db35940a4842d085206ec205848906da1dd43b8845f0dee1ff222fc14905aa06ea1b6c523029e1074319872b05aa044c0af8165081211441b68d8b003620dc09187b70ee60ec417985f307a10db631d873f12b625bc483891b1bda15cc3fe85e5079d05260dd840d0816122420e872f08be1dcc3ba87770c661c6c39487230576153c2148d650a4617e40008003003605241b685e102a6179407481450ae6064c48f887b01650db6206840b099505263bb840d0816052420e82bb0a9e3594291810f022212240c985d706da127c2b285a286db210439f895912da231444882b106da02ea420c63b0ef7362c20445f98816117c3ba8723083a1dcc3bb871b0e5e0aec2a78d650a4610a431a80150376103424485f90e7e18ec41b85e10ef6051241bc1530bca048c2b987f19c5e22823bdc19309121fbc15888c7119a25bc4948893114e048c092877b02a6)))) (q (q (q (ReplayFast.packedGroup 6 0x115c068877f0f06178c26b890912ca23d46b3865681a31c8c244876d0fc2034413682ed0dd2359c2b288f102cb25b44a240d188ae0394244877b05da359c37686588187027401f840d0816122421384a7094a1a7437480c305be1b0c38780d11aca193401385e307ba211a068c6c3083a0fa422a863d01a21fcc6f640d188aa0b6416e86e900a61c8c20e8439086e1e0c3b683ab07520e7c06a80e101e61364117890912ca23d46be82388187109c252849f013a1c8c01f840d08160eec3bf876d0fea030c32687ef08ee1d546c887c70f6e0ba4163821305c60342061c3bb08160274391877f0eda1fd43f08165084e129c34e86e9093e00fc2068489083a115431e88450d3211f42da85ad0b661d3c43586310cbe0bac0618d2d087e20dc17180470092117c2f2813b03e91a661f48ce319b6151c2a6869907e121163318713044a10fa1ddc165084e129c34e86e900a6129424f809d0e461f9c38785e30776193401383dd1a3e37a440543dd9b5e10221ddc5e30e1e1f9c374845510ae07066738daf1a3d059621384a70d3a1ba43338053094a127c04e8723081a102c244841d1aca1e0c1f484550c7a1db43f088570fea059423e85b50e9e18c406185651292253c4a28965125225b447a890d12720fd426c86890032038412180928187014c135823d018624d20b2c40b081a00fc04e8427094e127c25280530d3a1e0c391876d1aca215c3fa88970fc211543748489083a0eec1ee81c101e609340b2823887bb18f41f4848904d615944a4896511ea075600f83f48383014c0e0823918be0bdc12a41c197b2030c0b280f1018e2d4c1b381c1032e31ec57e82db07ba0cda0b2c05301aa288c04c85ef02fe0cdc0ea8c7a8187014c12a85ef061203540b2808501850eee3f0841d106e3374135860b108a21446c88c7b0c620eec44ec2550479225e427857e90af1154374870f1016163c3d387a90f3a11f467287b310ab095411f4847829e2b4241bc56510aa13522c3c2950e2d109e04e803f0816122420e842705be161c36186eb0d3a1c3c42385e3106e193442b85c90bae34545b2812b15a1215e01384a9088a102241bc5e307d2115441b484788160274391803f0f061db42ea83a9073e12a422589348d871c8c3bf87fd0ed9161e213809d0e46102c25188070ef61db433287830bc6215c37686c30c9a225c6d788471a2a34242a48586912f1b0c013809d10cf193420446c3881602743bd86ed0bc6128c244841d07d2248421f84550c7a242411289650d861bdc47a8daf07e22b442a48d1490af027433dc6691b0d109e04e87230816107433d842705da1ba442b864d004e219c3b6877f0bc61f9c3878d1f081221e62e48dae90cf1754254844b0c6d215e374826d0e46122422a863d10ae1dfc3b687e10aca25244b288f51a9d215e2f185bf124221564a7884192522432213c67b013a1c8c2058489084e2104426c64d109319cc31b48478d9218da420c4510ef6178c20e83e905da20de31e89210fe724244b288f51a99109e04e84270fdf19340138408884f102c04e877b0cf61a7422a8427087e089436186f68ef71c8c3bf87f90ed91bde3768cdb1562152466a46c38e461b2c38c86b38efe1db2213c09d0e46102c332865f084e1db234ec09d05d919ee04e8723007e102c244841d1aca10e421b878307d21db43f085d50cf609b42548445089a0bb422a863d0cce1ba42b28949129e25144b2892912da23d4486893907ea1364344801901c2090c04b467b8e461e0c3b685d5093a1fe436586d10dae19ec176847d0b5a15fa33dc67b05da066c22a86ed16a606dc0b189348cf70b6c17083fe82931f3c355409d807e02740a443c3833605440da8a5884bb0a3c1444149829210a2129c71d057236920dec7790e7106ae0cc80e3016d052e016819b026102760de814b085a10bc0d5803f05a2103412982dd05b202740d3867b04ba0f0c13f8d5901aa03dc1178dc700521e6c22f8159031d0f0e0b585230d85097601f81bd04a6027433d81a7094e1c741688489083a097431d86670dd211641e182b90f6a09241578e1b0d0d0f0e1e583c309b2135407085dd03f10f0e482890712da25bc462893b055e0ad430c425d807e052c0de825305ba0b6404e867b078610b421781ab05a209744668929114e148c15d801b024519ee0d3840d00a603c42dcc27f01a902761e18253013a06f40d5803f0912107401685b90c761c7416885231ce20aec46388cd119e25bc49488e9115a241c4538963026204843a0819302d61ed41e5867a8b730f0c0d5803f05a21a7429185b884bb1c7415782b3056a0ae417a83cb04ba0d3a34ec14b0617362c1854253813a06f40d5803f05a210341e185231ce20aec46388cd12de24a445688a702460484000801b02d6094c098458795862b342a28ad0878702740a781aa84c7085411182e284a7064c0cd805301e207cc06a82eb06e505060a088a0837b06ac04e803f083a06f2106c053012d06f60a885e505a2148c73882bb118e23344b78929115a246c45385731b32048c3bc81710002389c1e68131037e2a6204ec14b035600fc16882df037a14d404e8253041a1dea12fcd6b1b2d094e013820d8a4605bc359409d829600fc0d582db05be0b840de8535085a10bc168840d0816122420e809d094e068c0a1800f002a) (ReplayFast.packedGroup 6 0x23022c9c94d0b2524764a6894a80132594004491392ca2472451c965114517164b785c490eb25bc43a491192de256a479c96f11e523564b788d4914325bc450486d92da21b21f5c96d07d516264988588842325ac108462f926e18ba2c4c9270b11230e492858887d724441f5487592260faa108c8c30421002643a800890db21b4004465b80ae35d432d4a7d806e29c620c803f083525f64be886a891f0b4424741c7838e07ea358c6b105052036374880c94df191c6944007800e3552220c647088124a61248928922b013448a45bf891616fa2f8c63b0be129a60138dba94c30fa46f94a0184da375228aca91004d0fde1f483f687e70fa41f943f587d20fd21f5c3eb0a290fe61f483f887e30fa41f849fd883e35824bcc67312f11abe33986ae932b00b469c498b8a6a35c24c3c27d04e608ba481c58b090511063e7844090e325bc43889029303017c120497f84ea08ba4becc9f193620bc6514381877a0e024bac2d112ea25ee29b877092f3201c2f6497585a20b54403876e92e7198c38c41ab85ee06aa0eac63d08aa07524b8c0e300e525a612c82b092bb015c11f49578f461f6a4aac7231b21254e15a82aa928b193439187831b2124fe2d987da85d30ba4171493b8f661bb434549338ce624ca445c94d111524ce1418240925f19cc141889c925b1794724492b80ae0252494c24300ae025a48ac04b09e6025a486c6e70d75242e6ba8dad0d51240e0268d88920305ac04a48819102002247fc96f127523f613d822e91f32ebc66e806f146d23de6728a4100de2ed2295c63d1ace117447c852b0d0923d66d6883683ff07fc16348ef8a42007c6d448ed85ee23ae16a82aa91bf05c46b948d98a4e15fa467cd1f1a4a209469348c78b1a183a32fc65f0c6d23160fe85e502a603b44d348b9804e005a45ac19307611a4622a86911acd22a66ac8d7504e2093c11e48a78a46053c2b748979c1e252a448c2550125221e6ba8257047521a66ac81ba90af17940a8857090a309fc12045a98b520aba421c2b702ea047241bc27f1aea356a2dcc96d11bd102e0d385b8821f193400781110816043a132c265012d043e08780830cd6168a3fac08f1b211fce17d83548f7f0f4443443ed9aea0fb23dcc38705661d3e46488e28def042451046c58bae12a42cf81b28d67095c11e469d811e015400b4699920e19664b788868a9f009c32684770811151e2da84828a33058c0d944ed80ae0abc15982b705ea2152270c6330eb111ee07481951bdd02e607480b8886b0a6c38c442781d210360ca80b28817191c3df43ed9b5a0fb2041c10f0222020c31b43ed8c8e1f3423d86ac863736b435641c18f9e1a9a0d5c2f507d9050e3ff83b281a309ac02b823c818705bc03a409d8576153a031c171024900fe206840b091200fc04e806309d2138427684eb0932125c21a84330852125421882ed0c7a199c168841d01861dfc361826d0416034422e8d6711e223d44b68965128a231444888df127a1b140d5862507760bdc1248381055a0c6c34640d185a20bb4361820b0e461dfc3b687f504da070406882630336146410b82eb051221ac0a187c705ee109c2f78d2f02a2296228cc19b05c6080c1e1814307760bdc21385ef1632153458f43bb8f8e0f64435414397e62fb42a38be681a3015c13682db05c203440b583bb02860bdc1b6842704ba025c00c8521056e1ee40924427978e15345e1414380ae09540bf817d012e06cc007814287770eec0bf817d033206cc0a98a64877709b417b836d18ba2f1433f825d17110db60ae83088383015c31e86670aca25244a2894b12ca25b44a688f51272239454880970486095434382f70f5a0e041dc886a81870bb41f4841d0dce030c16f82dd05b2070400e836d1acd070602b81c104de08bc0128251012d07060688d8107fe1ecc33a88470bce06040a787db15ad034602b809501320094126822e81871b9c31e826d041615944a4894512ca25b447a89391ace2a4402b80970486393412a4063813a00fc20580c301a2129c0e082df0d861bac1dd8d650d3a1164387842700c61bda213c5e3108d0eee06884a7081602740e086c30dd6127c0618489083a115c34e8d67090218f438788f50de225942f1893d0f06350c4128ce287530ad43ab41c181a2129424f84a701860274391803f05a2102c244841d04160eec6b2864d05da116437481c10efe35641d484270a321d3c241451999b61534671442781a2122406184a708160274105803f05a2107439183bb05da12946b2864d08b207043bf876d108636421d4c6e90cce116426a8837120a241c135896d12de2514462893b1bfa186c31283a90d11070637485e30e1e18dc33a880b03810eee22b8d790cae356428c86670dd223c447a896d12ca2514462893d0aca37f4344826b0c4a0ea6121823905ea0aca105c7230fc21f9c35940d181860274391803f0816122420e804d01ca034416f86c3005a0ea4375820b1aca19342f186570c6e1164387844b0952162c2e4848319b9082e07283e908ae007426c8d9304150ea63618723083a201c3b687830bc621341f48457003a00246c984d681a3030c072809d0e46102c244841d01a209b417684590dd21364482896d128a16fc2b2877f0fc21db2068c09d01a20e7e32687231091034606180e5013a1c8c2058489083a)) (q (ReplayFast.packedGroup 6 0x36841258077045a2214389899910d9314e7548c5d001a314a552c0b51d5e36cc3138aa49a773ab47544aa5929e1afa3f9cd6109161fcc5c3814f083e2a9254ac04b05f62a52443cd7518b91fce6b0848b005a192400d804d01ca1fcc0ba888713220024444889500ea01cc05a8d3b048635d473348878c9205d400d85351ac200b47048de9110d38266b08e091b41221e32480e5009a122c44388851bc202d41358d750479221e32480e5009a14d403a84511a76008c6ba8d950d511fce6b0864901ca013400d848b005a1fcc4c88009112a02d417d826b110d1fce6b0864902120f2c755816b04ae14d46f48eb10f9e1fca758cd6101ca013400d848b005a3aa405a889511460aec5c38da78a46369a755cd61005a3aaa757c0b500122252755c2571d563ab600884169d57358432480e5009a006c2458ea9016a224c32c80751cf634ea754c26b05f608e2753c7ed03a93a3615b8e8c9c5b11543268e2c9d4b055c0c54ea38c9a3112750c64d1c393a7e29083f8864f0adc17b83269d3b0adc4764e9b8c3e3a6615b82f70561367607080ed1b391d3e6d6809887030adc16a88ed0e9e0e0274bc2830cb5237e0a688de985b1ba46164743829e1d0c74ac1231d27220c4b14e8d823a3a3444f4e918322063a747c1f7018a07f2746c86f11d93a2e2d8818a985b1b943768c2c9b2f199c3f38d969d131cfc3bb8582915722ac1fb492f80a624ba743c52f0b053a163188d909bc7378c1bf48978706225c35e497b85a20b544bd4e7d85861d4273bc5cb10152f1631d87af178939ce01881a31bad39be07081f29cdb009c23b84029cd705bc00d81530a46047a732c2f5126735644994e5d9236228408f4e5b85aa39f472ccdb91ce1394633087169c971e0c2c04c1d8dca1b9c60e4e498c9a1002723c5b10c2139163c485829c7f232471f4e439102254271fc2d51ce138ee0138e229c730aec08e4e35848608fa622c027188938ce00584069bdb14d46f64e2f923a22c2716c45108b2009c2024e2b9ab2035a713cd5901bd388e23784029c43145c0894e1d804e101a70dc4731a921aaa3fbc41f19510bfe1e687f705fe0eca70cc86d110a01da70bc88b00e538566ac8bae9c23193420342618016003406f420184c20b141004e0f803e149473b4e0b823a0ad43aa4e038c761a12700c8a3111137f6005800d01ad37de29b8144906f095c41b47578e461d5a69dcd3b1be7114422b84049bdf191c6c843a9875204726f6c46d080137a600684069baf014c07880d69bab0a0c2308dbd01b620042f74dcd8b8e18426ddcdf70d1136a62d787da87c30f8411183e296ff1ecc5bf8e4c864b199c31e84550dd2350c19286889b4b19d42d14c8d805a3232230c67308c1368e33486fb1c49367e1e881f69b3b069c06d4d998b96184a61cc1931872069a4b8c04d02e625c24bfcdb1050a25fa19fc33f047921466ac82fb10a1365e37386bc9b271eb472a87c69b1300b44404415806e150420a4d7d840208ba6b8c02d0a622a1c1e54d618066105a6adc78f05c52bae339824b15d5355610888c29a9b0fa43398baf0a6222c44568db705660bd411f8255009a350600e85929a7f23b46dc8530975f0bec5d74d3d8ce60a046d84d3985f60f341d84d3792b238140994d2f8c6208fa38ac4590dd21ebc3878d010e2a3332696c5f11c5606f2694c5950905342e17783de8a0f11cc2834cdf85f60a0411d4c8d8336323266dc0e101fe065405b453183360b5409c43818fce0e02297c52f0a62168a651c87d1199323609c8db905653176135826d05f608ea498c7791261314e3188406988f06840b44c4588de1012621c8951883373c0994c3f848603fc0494c3d910223ec1fc4c3982a204ca61bc3e9003a0022616c7ff0dc1309e3728686837b18ec0de4c2581c203fc0ca80b0837b1ebc0de4c1f84e2037a60ec60d0a1d30665cb83f898230a6c11e4c039bc22212600c19501c602c25f9c63b0f5e1b9c3434bed9c4a1b743f0826b070d2f9e6a4872c978f065c1df8384978b1de43a1446185061b8a227cd7500c211842274bc38b421f625dfc24f1a692ef61368564975f19cc140824091b718fc1fc8e1d0e810cb6196888d11b52e7e29a846d08092e76718856e97370a0c36e464f8c9e190c4c34b978a5a25025cac0ff01311ce63da8738836b03fc3048508835b06d42cc81ac972701642274b918ce6215602b8854971f16844054b8d927a1a225c4c4b912be1fb449e87b51ac61d025c3c53308252e0e33486fb0ff238925c0c05301ad2dfe72a8b2f88a224a2283cd490c0e141a3efc67312b91f5e3ef858f0fad1b7e3ff86de9653119c6da863108092c9e149828896131fe436c4aeb84e608f2573c6e3052a3892324cd8b0c912b7637286dc83571c7415c81ab0561030e07680c2952b35d411f4925809a038c492440d809a038c20649c981c606cc0cc89c8952700441204035845e261c170803504112a463fc86da92631c7415c8930951f35d46ac88508aab0aec2f0855502452a1e0a88e5c950b06ac735496f8e3a0ae43da874092db09646d1496b8ff21e243b6496585760ac444082f5009613cc11f495b82d605fc4a6c14d023d252e135865a926f058c09349318f621cea493c72910021db2492c199016523a602b8dad012d239e47488e691bb23a446e48c191d2) (ReplayFast.packedGroup 6 0x217442982a10cca02745388679007200dc6ca814f155a2b3c54d808d01162afc5368a530a461cdc18e822f058a0d5a3c9c02f14e11cde17887930e6e29fa519c9a50ab628ca565cacb1deb0274779ca71029e00da04ec777083a35943c1871d01393bc63398e249ddf16dc3ea4eed8a6a18da439c71d10e53bae6ef80171dd311242414ee78eee3b9639187549dc7014c76e4ee18a8229c276fc03d0f6d3b76013803d002d094e38e8252807b004c01384091d5600fc20d85171aca193401e8edd05aa0c2c00a82bb10ce044c397815904aa026a76ec9b51d553b6e43789590e7d2e4617a82f717213b660af85d7036d26d601f89b49daf39c438e82bb06de0ac2129c25312fe0aca76ac26d016d3b4e2938a709da300b42984db596ca2d4c2608b4a9653228c44a497f85ea21524b5ce6d0c92009c4b587750f5e200440287d50b462ca425084930d96066c0db86ed16d51e2e3388db48ca31dfc37687190bc6183c423403d9b1a009c2048403007e0c2c214842f085a19443198631100e25fc573803d0e321e2a542c63b150936366c6830a9d9f35ac1e683509d9b351406b4ecb885202826c6cd8d1d9310a47554d8d804e36346b284029b1b363400a8ec3004e053c4338ec89d87009c75f8ec30c8a1012764c6e915853b1e01f8e2c9d8b053c55d478b85b21ff43c5876e9d87198c75f4ec187a207c42f18cf69d7f1c4c14d82a1012d25a615b89689b1b15046c64e1982fe29a26c6c01314e1219e2918866921b199c4864cb788ee119c2d14c1d806629c2418c83118f52f7e3348e24936b150401b841a92a701346c6474f882a2e1c3a78d610142066c4a988ad1b6e3a723a7cd610142066c01681b504da26d4458874f10f602ec026847305aa32da4dacd610142066c5c389539ac200b40a78ebe8e9f066c016826d116222b448e887b1b6e16fc05d80b91ad60f64025804d09e605fc1ab81bb05aa254a283c17501c6061c4da43819ac200b400f814f1d7a04cc45883e9009a164a0dac415014206d417b8bdf1ac2122c136819b183a0e043a785069bdb06ec64641b5836a1052697c2570d5906d66b0848b01420b5460e8473196e052c703814f036932de4568db71ce235d42204c1d81420b546b0802d17be007c1f4804d0b8a22b470c814a97bf35842458dec962f3834452495d803617123f9cb1701522f7a284cdad12b9028605084148997099c25540a1970e132c28486671a5e32dc3f98d61005a053c2908ebd11be03fc60e83231c0a04cc76080ad014228a2760c6671ac2237c07f8c1d1d810c8e31e8e6104860c8a760c63d003e0fa40168ec1048621b4191c521029e18f400f889f12720c8c6c14ec1803e0fa40168e6790da3986290801f113e23c46c183f902d6114404c48df82e2397c7308d8289971fcc65b8d2f0a1218f446f804b04aa2e1c2908d611d7a105c00584cb1cbe05fc07f80808997007c45888ad097222841fc895b0995237e6b08d2f111a32dc284801f07d21fcc016886d0012227c4788895184a2e1c31e801f0a42256c1fc84511cf624aa284cd2f196e007c3f98d61129611cc7608509009613cc6ba823f05ea0adc7338ec3113e23bc46f81b49d87059443782b10c52189438e86bf0c8e1b944854e679ac202b45c3874f9ac200b40a78ebd1cce23ba284c4731ac2252c00f83e9005a21b4004889f116e2254612850b0a1235242ee874f0c1205c40a68195078207623a7cd8302d61d3a760cd2f04ce2a5469782670fe611cc6b0894b196e007c1f4802d10da002444f88b7112a309417d8509013217740b5817f12b605340ca8525023a07643e782b507720d42697cb871ac234bc0ba804d196e007c1f4802d1b063ad6436889e9d5b3ad40c18eac9a5f35840168cb7009a34bc22e8b870c7a007c1f48ebb8a4230f275bcd3b08193ad61aa85b31d5b12142238449047d35ce2da85b306a934ee61b88949a5f35d417d82571d5a08fa65bc7f31c7634bc3f98cb71ae634ec0ba82491ac2013400d802d113e22946f0888b1c1a103403d807308a20384284860d1c1239326b9cd611ae6114475b4d739ac234bc0ba8cb70492013400d807b1112228c69dcb8702ea006c0a78d729a5f1fcc17d8d3b188a015c12a8d2e9d631e0c2c14d3b9a762e1a601c04d003600b40b780e31806103269dc14f1a76105c0058eb09b7700b475a840c9a772e1c6b0804d003600b40a78ebb08a236ec69d80af0156090c03b88851c0a3afe0998ebd8a4e104a75dcd611d6f3aec2014dbb9ac2114475b8dbb1d77002c6ec4dbb88a2053c6b0804d00360bec65b86670fe600b475984070c7218c43268dd908260044293823f04863aec03b80e1015230746dd81329d77053c44488a31d730aec0914c4782f6311a6d2cda50c6d3ade026801b005a05bc0718c011807300c03a4eb5912a373c72f4cb78fe637b23becd7505f61df23f9c7f31ac2122c5c3841f0a4232da759c5231c211fce5c387f31ac2122c0a780271d6338442918ab49d57009c2014e679cc204ca70cc14f170d37a648e85930c4e1afa629c17f1123015c448488d84d636023f9c7f30dd2199c6b0848b005a006c02680e508b22a944468c531bd2090c4c88e18911b006c124807d110a22344a086891c1318844364de99ac200b424587f30cce1ba400d804d01ca2a9422c8c530486))) (q (q (ReplayFast.packedGroup 6 0xa0c19f43dd8e3a366a1b1c2f50e3a0ac21a5c26b0ce6015c44e42c58a663072154c6e908aa136a11bc6330ed907fe29a86a483e7356411f418f85a210741458d6482db042c14982a10dc1043e05781ad018714dc53e40af9ad215d433c408381062b442578aba8107131c6f54001813a000411b87930a46219c326802712aa21643e28459133e2aa425f8ab08003177420e84510002148400f83f31c6215aa000c0010106148c2a08abe810700041fe83fb0b5a027453e840f0b8e184429d80af08ce043c04187551b221ef406140838c6a020c34e410f87b21f1c08787f4815f02bc1ec87c71b221d6431a810f011e112400b813d03e60d2c19d823e821f06740bd81f2815f02bc232810f146502be0ba84830492167c0c78a4d056e07fc527400187f602740008ab7134a2afc25f8523159a21644aa400187fa0fec2d685dd013a107420785c70c2205b429189a3156a2b142b584bf1232246c5618e05114221844278859015e2b2456387310246000400d8dfb1872375a0b6c5ad0b8e184429c87230eaa36443e387c50f7a030c24184470c6d030e65b817900aa07fc049409d818600a404e89fd029e00fc3bb841d02da11442178521003e2e741f9416d829e05b411bc5210f2505b6023814f10ce1e4a061c09d058a00fc4fe80c30052199421f816d046e053c154877f0a46268c25e8ab48553053c1ee8ac0846f053c33285e31572269c53684b315a22abc1fd89a709662abc3ae875f0c6e1a4c38c829f052a29d41b180ab055105b604e89fd0cca10fc01480c3029e0b14207803f0eee10742ee85c70ae2246c45082370036135c6d7860f0b4a16bc3ae87630ebe1e4c291851d10ce19341d4800d02ea05b422989a100da2aa2229c815133e26b44d5845908a6170c3cc87bb0b1225da40ac0e50966035c0d382d515011e4e4d18ab509662aaa26bc14f10b61dfc29189a3158612fc55a43dd8a461dfa11bc09d13fa053c20e87770bba15c448c8e05058a171c332843f0052030c2078027046e3b8c016813303260f740f985b10c1e212c05743dd90be0bcc3cb83dc846f199404e843f004e27f40a7841d0eee17742b889191c0a0b142e380290186103c01f8daf1096217c05788151bad02be702802d026e04cc168819303360ec40f983b502ba388411b4029818627f404e814f0cca0b14207803f0eee10740708049087e00a40578293020e3b7c04584511b161e4c2ee85711232247c7028de51da2135c24582808f2700b40a787770d6a215c0c9819b1b3d1ad62f187190dda2b42057c02d029e1ddc35a85e30ae22464702813702660b440c9819b0f2629d40578ab88f2707c43af83b48d6b03840a7877710ba1e4c2ee884b10b615c4370891f0916379426e8a730d6a2af23c9c14f11fa066c52f8a5914ca1e4c2578a0114ba3654339808d01a123f60a7877707a207dc0b588fd00361dfc2918e5d114d23f60458ede90bb00b40a787770326215e0998e051232229c3bf4029813a27f416280c3029e103c01f841d1ab2215c48c8e050052037c40ac193034e0da616a813486c729d454e836915a500a620e809d058a00fc4fe80c310ae246c45080f10036053c06289010bc6205408f8523005229540f58362805303dc0248028902b031407b80f10092053c0b5885d0b8e07c430780290b5e148c54c8ac70ebe205456440298cca10fc2e383dd00521e1447e49019236228400d82610efd215e0a78777114e215c2b84363813a0b144fe814f0bc6299454e876315120d8c13f485d9d1e21742f18a6514aa1d8c3af817515122b4c1bd83ca90bb194442e8a5514a212ec52b48578bc61dfa328c16b02ea0f640fb42618576369a061c9fd013a053c33282c5081e00fc3bb841d0bca215c48c891f1236248c7028de5111622844608e5f0ca20384024843f1202006c0b7810d1cd6075c149864d0326098406f84090096114406149018cca012421f80e10bca053c207841d00a63b7422884771b16137c376877f0a463734560465193fa02743bb841d10ae24647028e5f0bca053c33282c5081e00fc4ce8b8100a6064c2e980d9026600044808edd08ee362c3088a6d15822b4429182950ca1240648d88a1123e12e420e843f0a420fcc6c1804708a224024cec1530bca05bc07689a7133a171c7234a6d934e12fc55c4a6387d20752529c3d903f128ce00b805f00c2023c6d24237846e0ec24fec5410589121e00d817501ca01d21eec64d07b91206243858d090123b62c5859508f91e4e136848b162908de11b80168e7318ec39c475b8d0e2cbc34245698a3e15a44fe43798e3a0ac447683788e6f391c0f142c5807e0b1404e86650f26012421f873714e219e401b875b1096216c778475b829e1d6c1508d950e320c2a3adc75b0dda2b323adc5350cd218dc3ad8e248e6f027439b8ef3156d1e4e04e866514661e4c21f4a33858a02743328a330e6e29c401b8a7f14c612fc5294a6394da0272529ca71006e004473c8679096602a407280e91de6298c5298acd1b16372c38c4a7f946629c401b82c5013a216c53f8ef3159929fe25f8a6d829e2692531c1e3029e298a529c09503c62d3a519cef5156d0b16162803f013a2b2c55b855b19d9214e024843e858b2b2c04e84bb058a2b342ad8d06858b027456584bd095e1e4c51985e3058a1cde2458c1c858b) (ReplayFast.packedGroup 6 0x1ec4480c2570d5520364068dfe91fb10c40c7c4991ac102be0c780ae913b0a0c43bcd5901b121862d6848290bf1c8c3c1875290bb164418448578dda016c22c863b0f5e1a3a425cdc71c3920de2448d60902b0ae46bf418f831e030a3aec3f30c76394c292875c8feb19cc66f449388c6124c3388b928f770efc0b883e115b51e6621d8e3a8f2711bc01e475d8876388a3acc43b1d451c962928e5305ea1f7a362c43b18891a7604d81ed012d127600f849c8d2f045c55d467982e61ec44dd8a4517860632332c163036d171e24b841289d3006c026817500e625c40728608893b18fc29283f683af0fa400f887c831f075c3c18723031e201c332442580962eba0c7c18f0c1206b402c83bf084a075c3918783032a17f424e819512f62e446f18e06893b0efc135834b07c205c43398adb02b6062a212c1d70e461e0c0c78609032a01642ee80e309d21db43b8880705a20efc0a68de71c0d075e0c7860903ae201c2298e5a83af063c02c81d7093a0fce3d687af0f621bf4239842483af063c30485dd01c6065400d814d02de075c1f988ba89d3063c30485dd0a4e038c0ca814d02de21dc72f449d831e18240ca8453093a149c2ba85770e3a13a44ba8633188a18fc15d8e5f0a4a22b4488874089d3396409c449d831e182424e87770af6171c31884e91889171e0c7849d0af61ddc30485c71c4a13ec2748eaa8b8f063c24e857b0c12138c2e38eaa8bef0a441f245c78eee13a638e801f0a4a0aec0a68e950e7912763818581080f13a42808e24831f0164203849d0aea15ec0c78703007e10dc57387191c49063e02c84070bee1ebc24e85c70af615d437685dd0fc2201c0cd818f0ee218d416a8b9104a621bc6db898311c220f41c383bd0695063e2fb818f093917de203849d0b8e17dc228860188aa1fba2fbc41d00b21bb422985dd0bee135426f80a51aca0fa400f869714c517de20e89090fda17da21aca0101a2198c21a45c7883a016437685dd08b2039426f89090fda359c6b2449d80b2101c37684530bba14cc283849d08b2013407284db120a24244838de111fe02cc0cd88070b8e16ae3c185aa8b8f1164376863b0f5e006c342862b001112765c3849d1c3a18cc02c84071d421ebc2e385330c02201c11b87750e3a0aec3bb82d11c260aba300c533093a387431980270806119c2e48dc90026146c02c8e6d0c2a00e40178011080e3a8437685810f1e371c30085a105c625aa300c7af0faa168c0bc8dcb160a343408b8ad689af2e44729449d880e14cc28385c714e200440058b87093a115402c86ed0bba19e426d80e101d2180423e8095012e05fc12185810f06135c29282c1171119e648487ed09ae392a27fc04902d9123e140865a880f123c27f8d6509fe14d4203460785fa311a27fc4ff003e0fa433484530a6619ec31f852505761c742c087770e7e256430389628ccb14cc3b6460b803e0fa431f85250e3a0fdc47888fb0c0f21bc4b244ff900e10742ba857b0ee61db416884fe891f123c2448b871aca19ec20e84c585aa0a2a247c453091e066c33482d5098a19246c380e51ce2110c08744c58cd2007c33d8e71051618fc29288cb097221ec1fc84c5021d17fe00f8008891f114c20e819b0cd2361c16a8e710516232c185887b01ca043e05980b7009a13cc0684059821e016424786fb12f1123e02c80af0c0e123c22a8d650c0e123c2b8c45506c5123e299860b0ae23814061848f1c0d15c630388f10ae210742fbca631ac915c648286070c1603a4299810f00b21774283857109b5135e00f852509ad15c63ff85708b8f18ec31e8ea08b8718c436d45718dca0a04289c6730db511ee23d8e5e8a0f1224209436388a21164755405980b2043c2fb86071aca028429983630952144a1b1c60b0bfe17dc087805906c605c46b280a10b3e127c0c580c3029a06bc0ca8a4a86c7181c2fb810f00b235940508363089612a4299851287e7228c71c43638c0e17dc08780591aca02841b1851314e212a4005844508050d8e30586070bee043c02c80c31aca0284244852706c6127c2228dbb1d550d8e6b280a109522142084c6331aca1002031c2af0a66123a02cc3f30c0e182c292801f00b2135c47d88830b86030a02cc01f07e6149431f810f0bee181c30585ff06c6042444f88f107ee0fe420e8457014212a422580591b5a08fc15d806305f5042608483cd1ad60bec12b8d7506aa21546ab8188821321bc1b1852512da042428343638ae2227c4378837151e0b041b14571803e14942b888368b87053475c45718582018a26bc63d08aa0fe2232cd65080f101c0058dc887e7043c29986c2830f135448487ed14c5043e1f98465021e1f1c4a2410f89ae11941f986070c163594057810f1d4203a40cc8171030e04244d744d787e6119430389450f8a1ba46b28e2d0ae11196303846509ae169624582c489af0fcc26b446587e6119426bc5330ef5119630384d708aa119420e86e90ae30fcc3c885f70c0e182c39182c50a662e1c3b6819909521b14427844516a504d6293813488cb181c30585dd08ca03a426b84550e4a298a26bc3f309ad147632387c512a911961f9846509af1f14323879112a9119630385dd08aa298c479890709aa1ba405743f3858a0fcc3054453805a030a1f9c0c3005a396a154cd430dea0aa219fc9330ce6)) (q (ReplayFast.packedGroup 6 0x1840d7818907d201840ab80af029a056c52688fd0c12191c0dc81c304ce026454a816b003e14940618eb51299070e47e81b9031202bc0a680a109121824061804d1d6d06e6015802d0a6e10620d7cd7504ae1aa20c4c061015e0534526891680c302bc0a6815b00c2293427788fd0c120164373818901c63aac0dc8c73035e31ea0dcc0af029a293402c86e70c1223f40c480e31d5613bc0e881b903860fbc56141c3815e053452684ef156106e6057814d09de01643738609031207445534189815e0164373814d02b6293427785fd0c1228645118a3507de392420187af004e35bc52089b90faa16840c44157815e05340ad8061149a13bc30480590782055c37387b3193e31cc63d87d7135a06be1f78c9082af182447e81b901c601641e080af029a056c0308a4d09de17d418581c30396055c11a880c82af0f040ab81af0a6e17043b9415782ae058c12c817115d9072e4a582df032a0964406839d074e2f020e1c1c3015e23f43048059078205340ad8061149a13bc0e581951019072e0e1814d0a6e37d20e1c0af11fa18240dc80e3129601641e0814d02b601841d683a504b22f020dcc60900b20f04057814d02b6018452684ef141e281c50286e71bfe282a0adc50309e20282030c3b9015e053452684ef11fa18242ee815b03260e540dc81c30396038c0b9806103b61aac45e8243111613a20e5c14d02b60e540dc865a80c305340ad83950372196c02c80af0c1223f40a684ef149a056c1ca83990372070c1c585fd1aea018411d829707cd070e4808349068e02640718887013226c44ea807113c906e6057814d149a13bc47e860900b21b9c0e181b9111a038c1c9843b1c9205bc3d789b9069229020dcc0af11fa0164373814d02b60e2c1c88399072a13bc30487b303721f5c03041b99482038c02b8935047218d40dc82f30edd070e05780590dce05340ad839107320e5427788fd0bea18244f58a7703962b8c0ab81af0a6e1dcc3c18a330fae0d220adc0af029a13bc3048059065a0edc373815b0f5e1f5c5b58a4103862b5a0adc14d02b609e41c780af00b20edc373857705220e241cb83c90cf115de057814d09de23f43048577028a06545968a67025a2d8a33cc67910aa18d43b74679815e0164373814d149a13bc47e8609072610ec4b543b7865a056c0a6838f072e02bc52684ef0bfa01646ba8755076e1dba1f3c3e705de0bcc15c86788a1335d4284467981c619e44fb881713f11d5631986a50d521e7c3ec8346876f15dc3ba432d82b605341c783970e461e0c3b74235832a37da0adc15b015e053452689ad077213bc47e85fd0c1201643aa82f505f60c1411a83b70c8e0f1432d86a90f5a00740b98243065a25c21dbc6e70f66255c1db8bf8846b35d411a89ab031602623aac15b015e053452689ad09de23f4304805900c21d543ca8d750dce0e4c44687b3076d1e5649a83c501c611743738a228eab02bc0a68a4d09de23f430480590eaa24d41e280e30dce27aa3aac0af029a13bc47e860900b235d43738b1d032a030a030c0af029a29344d684ef11fa17f4304805900c235d43d089bb0dce1f6c5ec845d1b010186057814d149a26b427785fd0bea182402c89351302090411d8061068e023c4d581b90c8e0bbc3ca8754937735d43d086e70fb622341c9c45d01c6288a0adc0af029a293427788fd0bfa182402c839302b626f44dd8d750f421f524dec2fb060e1f624ddc23b068e1f640dc879d13752606182898082b727b4355865b123e35d412b80e302e626f40ad818c93db1ebc37383b79482029c5b54393815e053452684ef11fa17f43048059148a06541db89ed0726038c51986ab0616099c29287b117d128ce3d786e717f127b62d087d906920d1c04c80e302de26c21dbc059015e05342778a4d076e1ebc37389eb17f2292c3eb8346876f23f43048059015e05342778a45032a29341db86ab0726038c0e182670f6229e21c9c0af029a13bc02c89eb13de208c40889ed13e215dc1c98144876f02bc0a68a4d11fa17f43048059076e0d1c519818d01c605cc4d84a4d89ea138c05043b791fa182402c80af0bfa05342778a45032a292c4ea89e5076e1f641a489b100e202621dbc79d0f460b7c1db4a4b91fa18242fe80e30132062c1a44a459386038c58e86e70cb528ce13387d903721e743d189bb85d60eda277c50109de02820a6c8fd0bfa17d430480af00b209b40cc814d1466202c3d4859b0b3a16843d3879d036629141f089bb161a2c843d78a4b1386038c4bf4a4b8a0613c43a74a45836606641df8b410f621ebc12b89af03120d520a6c14d018528ce47e85f50c12016405789fd0366055c3f383bf146623f42fa860900b202bc4fe81b302ae1f9c13689bb17d62b9408b8a7a94672a8464a811715ed053647e8609033202bc13685f500b206b44fe880b0e461e743c183bf1b221d4c32386430dce053459e8b0f052a1c420a6c2ef07ca17dc0a6829f14ed27f60cc87e7077e09b45a18b23137717dc1488217051126be4578854935b10ec72449ab8dce092422e89ab174e088c10f826893570f04373824908ba31ec0dc8ba6934b092472649a18a0613c46b0499d89ea138c6b049778a0213bc6b0480d96662ce459e880d166925b63d4880a92d7100c20080231b8d160629b858092671c7474c491f8f5a) (ReplayFast.packedGroup 6 0x1f6c3ee86c2818b00a424586e90a9200fc02480c51b42041c5d58293053a09245f1826d18ba0bec33b8d7309050316014848b0dd200fc2a48cef01162c0424586e90d2d021e0cd8ed480631ba4245899901c211541b584d880530b1407985490dd200fc0198031010e03c40468ddf0bca00a408680c5136a19b40cb860916c904360198d5901be057c60e85d3024e04f2014cd5904fe037c11e82391c820e9431a839d00521dba018c033007e35642a4804900620fec086827f034e037a2dec7ad1c061f1a2afc3cd10d5152615085fc8757090c1d5445f8efe1eb44aa43fb81e6120422f81cd07f61ba460e813b0ec61da431b8677090616b42d988630fce233a22fc2d5136900c6079848107fa1144070841d0dd20a6414980f70062073401f80331aca179426f89070cb20f4c1d58d59183e117c60e82d502790f4e0b780788757092417d81cf9ab208e2079c6e9039e1164079829905420a4c14e8ba700622f6463d8249039a356411c836105f5073e07881cf0756179416243ab8dd211541f480e1083a137c1b5cea71211073e01980531b1a22e2079c5fd00921ba422c810d01e62e9c1b580c516a608c413f8c5f06ea0dbc0e78ce686d711642fe8049021a00fc019836b034e389a1b5c6e9007e33345ec86b919ce00cc6ac80df03ca31ec1b081cf839a04ee3b58c1c81e71164374803f199a090c1248d59136a03cc5ec82390d720bec6738c1d05aa1dac0e640f388b209244da86e9018a09ec13f8b53183a0b540e6876b05c6339c1e9836b18f500c63748299052603cc22c813b174e09246ac823905f6098c0188ee0827703cc07b86e909020ff401f8d650066179409d85ad1a52182209dc29319ee2fc435c8d1f1ab2307c22f83ab0bb217d409d41cd8dd2073414c82a105260a74610854901ee03cc22c8c291ab208f433b84830b6a16b457481cf18911526245803f1865073602486e90bfa00fc619848b0a9204342af85bd011623b457486091892073454546098d8201622afc0530066359401385e5002e312401e85ad0cda12aa2a4c6e901ee03c42fe84591852120461d8d651516157c2a48029189917f633187128beb356414c80f7126e08e21ccc0331dc203d46ac8673050635a425386dd0dc6036433182a10731170600d88428b7f006c15d8e71023a0b4416a81750ffa34e22cdc59b0a8a1534678459b99ea1564676458788ae18f437486670af7092434444e189c21d4a2bbc8b1026515d63b08c230ebe0b5453e45038a06283450788291421140e2818835105a2902281ca37105628ea278ca3d106a290a274c81d10262902255c61100b1121e13680b71132159220cc4cd0976285401f8a1c8817024c27c809a87df03e444e42698ce608ec1348dbc87cf00bc15443c98df62a421dbc7f90e0a1b6a1ccc7190ff10e563e588648727092406843918cbe10fa1c7c673130e1b8a1c5c19b005a1924072804d05aa374c059434787d2007c2c9432d9aca1922185c03317010aa62998a70836b12240da428b9996343c6ff8ce6837335941b141af806603620c4c52519dd04263318716815f1acc17a82431029010e021804901b1016602c82c480c335642054059835e062403080af0916016437585dd021206e4333870f0f660a2c75087d71a0209942228eaa8517039422c824909b61bd449d41b9821206bc03080af0916016437585dd0616013407281b908a2136c34c8486837306bc0c48916821306bc0c48061015e06e429a8d750e9e17242548445021218da0dcc1af031202bc02c80610dd61c3c0dc8e490f5e0a2c15485c9095216343ea836319c90aa602c87af015e018438781af0312122c37587151a0239b43ea428b8916165c2c7859b0b3a19d42548715135d06e603085ad0372165c2cd859d0cea120c4d741b98b5a02bc02c80610e1e06bc0c4848b0dd606e42418ea10f5e1f5468082658b9212a20dcc595088a02843f3880b1a0506be0c48061035e06e42d6847d088a2e1a0dcc061035e115405780590e1e122c37585dd199a1724254859d0b1a18540dc81d10552288c3d781f118f6209c11ac78319c5074607080e504aa12aa0dcc7b30fb633920d7c061015e122c02c86eb0bba06bc12184f31b5a0074072845709b61a6403b41af83120184057874f0b9212a4225844d047e0fa402c801f035e0bec2df894912a223246c381b90e3a25920d7c18900c202bc3a785c90952112c226823d088a16342ce805903860a540d7871701ca115c7488175045a36544d941c38d521aac3ec8646835f0624057874f00c217242548445089a01642c686150d3a14cc741418980c202bc24580590dd6177420e85751aca070c0c480e50de2137430d861d120a05940d786ba8387107424586eb0b7e09b44a788411b66137426a892114e226d40708451001600ac0cd8915017506266b28575083a0184057848b00b21bac2ee8189129e210426e84d51242038422881c283971bac681858717c9070e6b28a71001600ac48a81d6831310e421b8d650af615d420e8061015e122c02c86eb0bba062448388ff035e15944a5888d0f66350a0d7cd650af615d420e87e10ee60b4414585aa8313122c37584dd09aa24840708451129615943f0877314e20b7416c800b002209920abc39b047d01862188060829b0bec42a4061815e053452684ef02ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf415f88751aa90736135826d05f609020c4c5d50bae0eca0aec445120612a209ec0e901c203940138c52825b14cc09640f3803e149415d871d0f5e236a030c24908b203cc03e80e100c104b6000810d80b215f2079c0ed07a5023e3188e1c80d300042b840478456212a014c0270419000600085a5000235941f4841d027a00a40008d6508aa18f402c8069007e1ba43338d430d121eb43d983150f22011c04780f318ca218c0ae87a90611023e0238029000235946a186670c7a11543748689063e00fc2fe829f011e16d463b408f8002359401485870cce18f422a86e90d12015c6a1831f048600fc2fe829f03a631dc11e867708f9011e01480011aca350c333863d08aa1ba4344831f064a00fc5808aef053e17f2014c0011aca011c0148d42808f00046b283e9083a04f2014c03f0052011c2fe829f03a6057c0008d65007e00a420e86e90d22023c07489e7019709b4446408f80b201760bf81fc808f000402c8069007e00a43748a2d19ee0434412878319fd000602e86e9007e000424580470a4233ba02ec04700ba000407480e5091601a401f8029083a1ba4333864d004e023c2288cef074a33dc26a8905120e059447f8c5301961afc0538b5d03d2078c6438b01063a0c8434540cb8cce186c3428b7f08bd023e02e800101ca011c245803f0dd2032c666404780ba00040728057011e17f4111821500ba00040728845004e074c33180e9091601a475f8dcb02f204b4013854f085e011a096c03f081e00dc2cd814f013a151455a408f8bfa088c10a805d00020394422842f03a61c3c331848b007e023c2078037029e2ae41ff884f10b61c0a065c0570399023e2fe8223042a017400080e5108a009c034854f085e074c33180e900ae3afc6e58179008f3bac1ff867514e2145c65b82e70a7d000601f802900660c4402e803f0dd2000425e83a519dd0006019803f00521ba40238cf7011e1164666800110c2112406b408f806601a401f80290dd20c2c029800108aa023a023c6e9008e032c0a98ad08197011c37480cb108e068a065c033007e00a4715404780ba12cc019803f005238ac000c05d00d200a420e86e90cce173439b80010c7a032c029812d0b5a11f42238a630fda24f434487230486024c0238390825b026404a82430a2a2e5c34440cb8c7a1ba433384811ace2bf43f6806b17190006019805d00d200fc01486e910ee032c04780ed0346390400080cf829e2ac2000c64d0b9a1cdc6d7809d029e295c0008ad502ea0b0c773408f8c9a173439b854f004e0254233860f0c22067c0d181a7011e390404e8d910f8e1ef42f782f7029e2a5a02ec03f00521ba40968189091600cc1b58a3700ba035c06c823108b211540674231946e00fc019805d01ae173451186090346053c4d4405d80a6017422c8861144506260968069007e00a420e86e90cce28b426e89911456211438785fd03a62104427885b10b2193414d89e7146228bc4ed86b70d0218bc38d8d90825b01a401f80290dd2178c096848b145a21142fe829f03a60874111829b1412279c4ed826d031211641248a1d0f8e3aa417d83fd002200541aa85b51dd506264f3826d13b6223418b82c713e504b601f80290dd20dac516827f146901a601f802904a200cc188812d1aca00a437480690a4628d2034c23104a200cc0c4812d1aca00fc01484bd01da0b3c034806b1ab2035c0d18e410a4635941ce814f1cb90b3e0c48231097a11640968d650c761ba43338689127a228c4898e29059e006c2aa839d883a15ac0a789b4846304b46b2803f0dd20e7411843a58ab2151404e8cfe873b09441b5c033007e00a4188c1d310ed09460c48459025a00fc014841d0dd2199c24580e50e2a28b426c8a1d0bfa0a7c0e9890707fa0a6c4f388ff04da03142de8c5d05f619dc2a383548313015c3748029025a062401f830b006603640e98251019e0b3c6b28cd5146a12f468485cd0c1239cc0a78ac2819f009c228803d019d0b3e09685231ac909fe25e85590a8a027451f4251807e0624014803301b2074c0968d650dd208c62918cee83a70a542fe4189825a359401f80290916148c0c480e91451073624580271aca00fc3748451007a3b0c00b8ec5006d06260968d650a46009c01f86e919de17f410e82231b9605fc16082cf181104b620e83e9025a04f6753893c825b0fa420e8d43025a122c00f81d511f623cc441891b083a26d460e82c50a4e369c39888a6825b00fc014841d0dd204b42fe8295027a1a440afcd59035d04f609685fd052a088c10e829f1a861ed422a83e9007e00a420e86e900ae0754479890709b206bc333863b0dd203a40bf82cb0c3104b601f86e90311043602c879119ee0eec0e98aba81e71eb402c8cf701e604342f4882d0796321a086c0590f22157a079c7ad00b20c7c18a87b3190e31943c8838d10c5031631d87b50eb502261ec8864806321cc4a340298052122c2a486e9007e10740188d65085a03146668459004e015c01e8017081e00e401b808904da2c9c5f140898dd21524014848b199a116402b8027009203cc5f1829302163b0464380890d3a053c0414089811209541188b0106223192079c6e90a9200a42458cf3199a1164024826b111a03cc128824d045e0b640e6812d157503ce02b8027199a026c5d5823d0d0618c433a8d010f36) (ReplayFast.packedGroup 6 0xda030c12d019e061c1568005004e014c0238033039a039c25280610bca3b740aa87b71122056419b88550cea307428b8cb682ab01840a981c680c305fc5294005808e061c0678005039a05ac0b783d901ce04b403080c7118901860e6816f0ca1001600d8047019e061c156800100660734073849f025a001403085e507b205540d181f90306120c03c811f000215c407384890dd2199c44f88a502ca38342de8d5901aa09ac2b282710fc236ac43287870e25068e09680cf030e011c00280610bca07341ec815500360ab40198193034e068c76982bf023e047429182b50c9a1f1c3ab42bf913e38141b44061800a00042b881cd01ce127c096806101da0f640aa8a55025a0014073849f000215c403080ed055a060c241807919a505560a7815480f3148c72440619442151c4db4005803600042b881cd01ce122409686e901c2031c05e80c9000a136c4828909120e21bc45182be800b039c06480e1003600042b88489025a1ba403088a51bca222c26c807900ea155c2b1854b0756001401b82d51cc50186000857101c2039c05e80c9018e006c0e68489025a1ba403084d9120a241c43782bf8cb201e4121823d0c6218d401b82bf029e16fa030c5570ac6047a023c047019e018215fc0370efe053c7054061806604b403085c1018b053c01b4061849200042b886e90cce227c452886f111638343448e9b00c1011e01b812d0002033c0c382ad004e3acc02980330dd2199c0a78edd08ee0afc078804702d603147504047819e061c156802700a604b4019814f1dba11dc15f80f1058e000437480471352133c5534047819e061c156802700a603c4049824d0002011a163c0cf025a061c1568001029e009c7598ac0818b0b040628b1702410afe0a785e502e2295400b815903150ab6096841f0c7a00042b881cd01ce122437486670a4203ac47888f30fda21bc483893d09aa13646a186890bca03843d68243055a2be419283d906aa0d5c0fc82f5056a069c47581a2855b04b407588fb110605ac6c18036830f00042b880e7091204b437485dd055a107c0c342ad8002033c2b881cd025a0ab42d686050b621004201864d1ade148c57d42ad81ce033c25284ab055a00cc0008c1d006e14e415f8053004e387432280170e26044c0ac8dca857f04b40678037029e039c0008571093e120c724852315550ab606780e7093e04b400086e9041e16b4430847d006e053c0138eb31585083e0008571025a1ba4657841f041e04b400086e906c6148c66a427f80021ba42d686050b620d8c755816f15f9073607384a5025a0004374870f039a36bc30785af041e1ebc6648ce5083e0d8a107c12d00021ba47168caf083e39220e6c12d0e1e178c3748847006d06263918636819f039c09680010dd2033c38785e3025633040ae84a90b9e0c520aec12d0bc61c3c07380010dd216742c6844519ba38b43d787d51a3904ae2e488c704c9033e01b802d01ce122409680010dd2199c067812b0bba0994222844b089a057420f82c705ce116426d8905120e378447f82bf12a618ec2bd81cc82bb039c132844500020ab407385c904ca1634255844d088a1774244812d0dd2199c31e84550d22135448489070fda23fc28a868904861a72095c0cf006e09fc0738489025a0004374815d03120c4425485cf0bae083c18b8455083e1a446568cab0a8a153409586c2862f04b400083170e2619747418404862f0a8434a431181ce04b4225844d0622107c1638459062e3044389431781ca08b43308d95144a1584510431180020c44156c2c708b2039450a82a1055a041a188c0e7089a112c09680010dd2199c31e8455195a08f4121829b0d121c4c49e86610fda32c42ac83f08313039c0968001052a1c4c32e86610312173c254844b0c6e15c439184010a461fda0c4c12d00023a0c2028455083e32c4655854d19590576067803704fe039c0008451088a057425485d711da083c0c48295008f1c4c1168046841f083c09642ad845a1c4a0c4c0e70bae17540008189076a0b4475086e90622232c17d82f50e3a0ab2188c63b0cce383434287b51b0104ae38e85d70baa06241da82f505a20acc43789590e723602067c03701ce00043748069019e12a42e785d7062232fc5a5812b154d0c460738069019e12a4374812d04ca173c18883159a2a154c5684311825a1ba42ab854b1a0d033e067803685cf039475540cf825a1ba40738445019d0b3e15089a6858f039c222844d1d850ab615c82ac857f039c0ae812d083e0004724427f81ce04b400086e904a209741448b27052a00dc0cd82bd139e039402b8b4b139e039420f84cf004e025c5b2844504c9094613680e70dd2094401b819b057a2c72128c70f04da039c0968001006e066c128841104fe0af62eb81b70b3e12a213fcb19162215442a58b1f10b62c6a128c037033609b4073800114e2173c254859f088a06dc2b88b12806f00dc77041d384da149c2a081d3005a053c0cd8c428463066c09941d3891210442e78541095200b4222844d12a63b720bbc039082d03ae20f8a6281cf04b40008ebd1ac2122c050826d0dd2199c20a802d029e066c20b81331ba2002c45888ad1c0a247443d8de90d7e159405c8953010e014402786250caa194c3f487eb01c2039c1918c5281cf039c07588a11d66047c091813d02ee)) (q (ReplayFast.packedGroup 6 0x3941ff4191915209b43f38149030e35d41278d87031a088c10a8037055214cc008823f032218cc1718774832335d435486a70c6e11142d987a30fb21cac457418d844e088c3bc87971a4a34845fe8835052232920c3c24f1aea22a40c38295031a175440585a10f521e7411f86a7006e0044323819b036e29c4154875f0ef206420c6c187052a05640708149049e35d4454818d10161ea43ce85090d4e1aac02680e50c7214d4228850f07d2007420e83f511f606fe6c48036831b061c14a829102b203840a48d751152089c11185d9031a122c054850f0862361c3bc87970323148c5b0418d8ba217646448761031a2cdc5ad883516b906364548145833605120c3c15901c222a41278d75044e0894111821507fe08ec11e80e301ca1ea402f870b02bb0a8c18483d482b305243f388a904da093c6ba815902ba363c11d87a910161744538415d84da1f9c0ac829305220a54281879d101617642e8815d077e0ef40fc8341047e0044538415d825a271a0acc15905260a4414a84f1142505665fa89f105420a745fd883517a105263f388a904da093c6ba805902b205240ae8647030e27c415086a917f61bac27e4187849e35d4149829514861aa4375818682bb089c11187970ef2291c1498bfc82b301641278d750b96202c0ac858f0f3a08ec3078295030e1aaa0a4c0e10fce093c6ba88a9031a038c07286030e16061c0a486ab02ba070c14887a3047506360708059049e22a411382250cb61424148829502ba06342348d8b08e610fc132874e831b1aac1a080988293016412788a9044e088c072818702921e5c3bc8ce900de2ee20c3c4e309ea1d3a0aec7e7077a02fc65086eb02ba17340c3850908e602640b181b303c5061e071806b03c62bda0aec7e7077a328437580bf1aea27f45a186030152322c27186ab038632043d1806f0a1105663d48e7682ab1f9c454826d049e35d40888291053a08ec4f48b1b17ea02a43d48be10baa202a094c5d90bae1b82088c3bd1152093c0968b3b02521bfc08880d2825b066c01b4111877a044409482730546077c0ba8af082530ef43f38c9d0bb2202c3d482f718a904461de83e102e62bc44548d750332064459d81b30b160632073c511007e1432069c673042a088c11280d281ab1bb41ef822b05d61c6462440d3844e09cc1ff40c7844e089411180c6819b2574449406980d2000433983b6819316d40fe407f89122802034c001077a01a403f82a105360a7c33989d70726278a03fc6ed077a01a4000807f0ce6283c4f582970726277203fc227044a088c00b8001053a0a6403f80c7849219cc1ff408b8116327c14e8a4081170a8414f8a1080d31ecc376800100d2022c33780c9018e1c6432e82210c6e1eac13440c980021e8c3ce80910e32088413440918cde1b6a045c3bd0dda022c04887d70fb61c8c2d785b70b66032438c80cd07be0d64177828d08aa033e57e8cd5022e2ac2066cc7b179a3b1c50040c98e460004376822d04561e04321810707be153c22a86ef1061024604580010f661bb406387190d8e1b2c32e80910eca18da063c3bd17f2327c1ef83e305d60794627837716d5022e00080c70116032438c851281930ef43d9822104560f7c5e7837d04d217bc5a040c7877a1f5c3ed85af0b66032438c86630cc208ac0638e2d07be31e440c8c7c8193000428940c7811616cc3eb83bd045a08ac08383df0a9e1154640408b877a1ecc3768ca70116349a048c3bd0f6608b4115810707be104c21a8bce80d301a401b408b8e3208ac1ef4069877a1ecc00b819b05aa0bdc03489c513fe27ec3d185ee80d31bb4171822b05d61c645074017802e00e410440618022002c04b81df0135017606685d70a32090200bc2e1002e0b72023c60f00b1005e00b8207000229c429382d1042e084c10d82191da222c43b4876b1c1a19cc424838f047a1b6c1208639007e090c37282f50ae232343148688802f066c103800114e2149c01682170426086c10c804b1da222c43b5887b00ae0e3c0728dbe800b116422a8edc8003001401c80010412005c12882dc802f001401c8001006e039c53885cf00ba085410d8713025a011c20f806104fe12ac24f820f10c2014c01380f1002e035428b819f0225000601b805d000a085410d8713025a011c20f806104fe01a4073803914e2173c00086e90406022c13d408f85aa2cb2045c4ab0952111461482e71446079c5a981291561018603086e9025a001410a821b0e26011c684855d15a1018609680470ac6155c3748005042a086c3898ac280bb039c002803914e2173c09681cd095204ac0ae4047800a085410d871300021ba40968037029e2a9a002c0e7019e00cc252849f039a061c1568047000a014c03080c701a601741e6808f07b1017607380d3018e04b400082ad004e3acc029849f094a00cc045805d011f023c23b8edc80bb039c063805c811f009c02980331dba22440138053006605f40488127002e08e408888ae8117069c2f28153158101860968001019e061c1568005004e3acc0298047006615c40e680e7094a1224374866700c2038406480f10bca054c26d8edd1212241c487808b011a228c47f88c10b7a05541ab8355056a04840ac808f05fe0bf465b81a38a7230720accb1b037e2f2a047c08f1ab9055609681530bca0ee41e681dd032e) (ReplayFast.packedGroup 6 0x5645b880c703061c1c15180fb033219cc6ab8b0f025206ca0c1c5e903622f2a0acc03b00d60a7c080c6730db902f66cc805880bb11c40c28098807701ac069806d00d61b5c36580bd05460ee401d86d10baa0444080805d07aa1ecc1248b7b16f21e7405487db0dda00fc2c885b30b6e0562080c05b09361bb45bc405d8332038c02e89c2817b00ec03586d10dae1b2c0368111017a08f400884970dda11645ec82a9038e178c5f840bd820203f437685e903622fc201dc06b01a604440368183053a01ac36885d50dae1b2c11e8011017a017c01d81c9039e040c273819903662cd433f8b3c839f1bb422c8c7b0552071c2f18c968393175403586d700da1b4411e805f030602f400886cb02220efc1b0836702061bb453880370ed606dc596403b853a044401d83bf06c2040c3768b8504c600da0c1c06b0da2175436b86cb00da04440c1849b01a608ec11e87a900be073c0e4830902e507260cc80e3139206cc0e4867f1381073e03580d3054604440e7830902e60ce40cc80e30366270433e89d2839f04440e48173127e06320e4c19901c606cc4e7418d8f6609245da418380d61b2c03681110dda06340e38182831b034c22c8ba71446039402d418382221bb4036806b0dae1b2c3688105090208f40088d5901ca00fc50c8a37146a155c6e4410580d6034a036c06b00da034a05fc79d127d01b6036824a814f126c25084590dda041463d406d80da073c147829705360a6403581110ce6029c3ce87db0b661b7401f851108b21bb463d40a782221ecc03681cf052e0a6c2ba897c80db073c147829705360a6403581110496093433987b301522f3c50886dd193e1bb425384e3014e038c63f8b4100da078c57a40a98f3a36a2035c06b039e01ac14b829b017e0444373824b0f66327c3ce87db0b16202a035c0bf02220004373806b030606342ec85d5015209b407d80da815302a414e829f1c7a2c72054cbcd161e2f2415080db0152278a0c6c06b031a02fa0c1c06b017e044400083bf0206060c0c6c96d05ca202a0c1c3bf0772165c2ec85cb0baa17440fc80db04da060c419882d025a270c5908b1f16323bbc3c185450fe5060e06d89e9163602a45f0406b817e0a4c148806b077e0ef4104806b077a0efc08880bf05260a4414a818d0dce060c107896d10161e9c3d2879d0432088441681c91d5a317c47c835d03c62d4a110c3bf18d60d741ad8b6b189e078c3b08d1d1066348a10cc45108ba072447b420f852a0a4c00085950b961754286850f090a10a2035c111017e0a4c1488295031a1b9c5cc8a0f00d601bc1388af318f616d4107880b0bb2175459e80a9190d083e373859d0f4e1e943ce8485193e07263d7864d0c6d0636373820f141e063410b817f039225b44058c570f4e25fa0e4c5d90b962cf40e48c96842f1ecc64f879d0b6e1f6a0c6c20f17322bcc040821712da06341898c56842f17642e585d5167a07e40cc8b80841f0efc1de8207041306342ec85cb03f106364b6880b0f3a0d5205fc7e702221b9c0c680bf05260a44147829519ce290c5db8ca100de081c04c40bf831a1f9c08880010dce083c10480bf0132081c109826d17f60a7c5e8421380a63542104c7e702221b9c14d82971942073e1de824a817f082408886e700021f9c107821304da356411c80bf13c21a0c0388249039d02fe3f3811100021b9c037806d176e2b8414f8977017e2ecc1de882d06822eea109cb7d00de27c2107c0fb054209b45fd41cf949227c44df826d0682073a104c18d0fce044400086e717ba339c136829f05360a844bb8d5919022ea45138ce104720ef4416806b19d60d0457f40bf817e01bc5094207877e0ef40bf418d822200040c6826d01f609ac6ac8d50831b1f9c08880010dce06345fd84fb09ee13945fa8207170e155c5f5418d8fce044400086e705260a4414a8a4319420efc0c6899d09c6340c10480a916d908260f18b0715b2045c687418d8fce0a4408886e7052a32841de845104120a4437382951942347c4168293031908263f381110dce0a541488ca11a3e20b4693881b08a212242b2894711fe17c43a48c171a1e046456c418d8dce349c000850f083a10c4214818d0c7a364c5cb8d4e840f2f5c14a8cca8363016430b858b03610736637803f18ed072e6d78058838f376c02c419188622e1a0a4c46d0a6a1aa2088c8a91aea044437f827301a62efc0a486dd091200fc01b8967030f00b40ae417382060f54151415d809a066c61b8895021d0566288829d020605cc0cc81b315b505261278d75022209cc11d81490f5208f402f80d31152038c37f80e102b9055643c8058829304446ba86ff04e61b6a088c8a9044e09b43f3814902b203840c381c70222055424581ca82ab143c2188d75031a361a088c159038e061c0a487e7115209b40c885d713fa081c0aa81cd02220f54650882f1939081e0c388a90322175c4fe815901c205241dc81fa8383191c0e04155830e22a40c885d713fa0564070814902aa0f540fd41558322165c2c581870fce22a413681550fb21ec45ff8291194d05560c885d7029205543c185e3092906460ac81c7032104460ac81c7030e05243f388a904da04441488bf5105e2fea088c3bd02b2071c0c381490fce04444178ca0839b32941488bfc838f35d44548227044a088c10a870b052a))) (q (q (ReplayFast.packedGroup 6 0xfc36886d70076030c0cd83e7055200440488b4b099e08f44e78107011902463328240811f036c047826b0a25023e0368091007e133441a84d3103a178c2f48a1b18ea07940478b4c8123178c06d80c701222fec409881917f22fdc36d85b3069a1e0a063c0db0bc601b40aa8445018e175c01f80c3055214cc33281b7002200e42c880f705aa034c60d40f785c61e3c2c140c7818e206440988210bc600ec01b819b167a2dac5b4878f07be0ce4598837106e62cb2063c0db00da1b542f185e9088a128c01f80c31996066c2678b6d148619940db81e518da16440b08ca1077a031c42a40db80da055422287e70dd612a42ea85d7014e2db42f1808f8336030a036c03b00da023c375848b04da33dc5f185e305120814154408f80d601b404786ed0cd2200450086dd01ee040c0888c6302521d8406d8c3106de2d6a094cd87191233e44118cfb0b661f6435083450c6e302c3b382a51861036e631876118620d6c64282f30bee079406d8a2a82231f842698835025a02dc43d88e5070a041616a80368207023c376866900d628043f0803705ea066c08140f78dda19a43f084bb097e12dc01b819b01ee0bd4081cd8702030b5438e87b881ef00dc0cd880501ee273450181b701f705840dd40f7818201a415480e301db1de433d40e3807631a46618049020e2e42060c0c10a11036e0728b9081a72e44063c4830375023e036808f19ee178c03580c303362d742ec81b70b22167c0b18b871aca11fc23e8508811f00dc035806d011e178c0cd8b650bb206dc2c8859f02c6058463380c709062e42063c1bb18cd023e03580c301a6023c2ec81b70b3e058c5c38d650a12164423f408f81a601b403580c70186066c01d8b65096a12f45a589cf086e10e4083808d01b62dac35086370ece023a06dc7ad105a20943538b3d16d2192c1798069007208ba069cb870186066c0368d6511da034c5b281b70b22167c23e40d39aca23b4061819b097a034c2c885b3036e2dac3d788250f062da2069cd6511da1204061819b08fa16742cf81b7139e02343ef80d316d21e0c3d787d50de63432069c833104a2cf45b587db0671031e061819b00fe19c43698669163a2fc42ec81b7096a16445ea847d1ac902fe3768bde814f1f9c3758d1e80db071c035cef10fce1bac2458d0280d329c420b8527013900ee03580d3022201b4376803b00d601a413b86731ab208f4575829b052e0ef43d986e1014e327a054c41d1ad101a601d806b044e0894111821d011601a4244838e811700b401b4069809a01b4072811108b21bb401d806b04e601a40458925016602d41ea836706fa284c1508ca0811701ac5758011022201b43768de1120a02fc26d406d80d6125c03587070076089c1128223043a261c370403b80d600ec054826b01c6162c2c880c700da1c1c3018a0101f6036c093803680db038c06385b101160414036806b02221164076805b15be2e8c08b8a6a81db0444035806d007602a4082808b01c61bb422c80ed0542031c2d880e51366287c08b899e818f022c08280a904d600ec036806b0222031c376845901da1b1c15080f700b608f4072810281ef2e844ec84bd174903b6500805b174d031e38380c7140203ea071c08b020a02a4135803b00da01ac0888673047a356407b810101da038c2f484590ded040607b806d00d619cc054826b047a356404581050076044408086ed08b204a4150807f199904a6054826b00da01ac339803b011603dc0808111047a356408280e508b2040e00880bf1441040608180c681ef02a4135806d00d619cc11e8d59007601642e5860f01db1c1c50040c78e0e1432045c105015209ac036806b022203dc04584830ce2112411e408b8222041407b8481018e03b437683bf00d616cc04587af073d03de0358707015209ac01d8100819310a46b040c7815209ac036806b0192031c33787a904750326054803b0542280407b40c7820a02a4135806d00d6044406485b30fb6031c7748184819304a4054826b00da01ac088813d05461c1c36381c71a6a08f400a80c91dd504f608280a9007601b40358111053e0f543d98249031a2eb44ef86ed01560fba094c105015209ac01d806d00d6044400880c702520a8c1ea87b304922eb44ef80ab01b6067c7328309171504a600880a904d601b403586c70479031e03581110b661f6c57540a980d602a406940bf8bc60aa2054c11100d601b401d8129030605cc05480c7030a1ecc12480bf16f5031e088806b00da00ec094818302e602a410a86ed038e12040d980c700b60f5409e86731a6a08f400880151dd616cc36e82a113de278c41689e883672dd45bc8b77054212f44ea40a9839202a437681b281531c1c081850d030a02a43d9824916f5072607e80988367034c339823d1ab2039422c8bd9054227920b9c183025201b40358111042a034c339823b047a35640b981c9018e0f541a081b30d0619f45ec8707054203944f241b3979e06cc5ed41738ce608f400a8011047634d406985b51dd61c1c0b987b30492255c5bd41c9830604a401d806d16ea2dcc0d98b71053a0a7c0f789d5096614320d9c06b02220ef41038459030b1c1c0b94183844a087403582270446261a0acc45108de18f400f83f507f2107429080590a1d04a60358227044a088c10e8987077e01b40358111042a) (ReplayFast.packedGroup 6 0x1401180610cd218dc01b82d500461c8c03f82a914e201a43bc8769185501fe38d803705aa00ec002802300c219a403687e10dc609ac0cd86e5002206ec15988cb1b6e3794470837f077e0ef441081d109bd01b601b819b0076001401180610cd201b4371826b008201fc31b82d5020230bc0dd87690022106a03fc03b000a008c030806d006e066c5ac86f90c9601fc2e685d319c2106c11b85e3007200bc3c7822e80ff066c5ac81b70cca05840dd8c6080db00dc33486cd100a01b434d807f0ed6363c20d407f85aa066c5928665047501b640280370cd20b5431b803703361d9c3b28b25083619945494061800204243a74023800a00ec01180010e2e1f9c136821b0c820a245ee85d5038a18dc394880a8047001436786c90d96008c01f8489007600dc03080170e3208ac33082d505c630ac3b987790a65018601b80610a6a01ae016865b01ca0572030c02d0336196c072804d02ba043c0228405112a263c00c80088047001401186c9000a00ec020c7230cf618dc32e87188047001401d80010e2e1f9c136864704360a245ee85d5038a0622002c06d008200142f485e300d6008c03084c1099e01fc5114083838a361a03fc0c303362d4c0f2878310610186030806d004639240358caf1c5a115c323890a804701b4035807f008200140308caf099e288c01d8cd50a4a100c0118eaa80ff0104002806100d613242608a1900c201ac020800500da178c2f480c3033636d40f28c730b0a15f4410875f199501860358041000a17a40368061007e023403f80830fae023c22c8455095e05fc580802719de102408d8631181a0cf442a408f80da0104002806b0106178c6b2852519a9020e01f806100d6010400285e30bd201b40418ccd097a030c511819b16a6077c067408d8bc620943d7823501071164300407f9a0212bc672406180d6010400285e30bd201b4030803f199a122c03f84bd01862f645118bdf03362d4c0f285d9106219940464061807e010400284af099201ac516803b0092041c0358041000a178c2f4806d0106099c061819b16ba07940308c890af229c2041c06b008200142f483bd190e07945ae819b136901ae020800500da131c41484cd097601ac659803f19a101ae0368041000a131c41a84cd097607340368041000a131c40e882f106a133425d806b09a617a419c841903ca020c0478cb5168a1d7c3b08144811f01b40208005098e20bc26684bb09a61bb420c80830dd619a401f86dd011b03040344083996200fc667406b839a00ec1ef82f305de2acc66b8119180d010603680590082183c2d7806b01061bb437586ab0cd20f140ff82670d4a107c28f80e508ae19046548853143d020e03580590082183c2d7806d0076020c480808d0f5e148c686408d811a335422c84550a9d023629088670a9e008e0118106810701ac03681b103a20164020860f0b6228d44dc8117135101ae02c80410c1e16bc2d8806d077a01ac02c808d1aea020a046c1b10f66327c67281f108b2115402b80270129020e1e281ff0f62147c686406b80b2010430785af00da1bb437586690d560f140ff8dad0f62115c28f8cd88083172c2e4806a800b00ec036808d011e020c02b82550082001404b809b021605fa002c05700160244376800519b902460138d7512161424220863905ea247c2928e52808300840208096811f0394047810700830104024841681070234036803b077a02440418107045201241ef8c8518e212b463c4083877a0234036805701061bb437580bf121636b432d85090c8e192c29a86410d561ea43ec85b70136008415c89870a4a303c1778c8e810701b40468091077a00ec66e8c9707be0f8c0f582ef1606020c08a8c128123023c07280c70dda33dc2598cdc811f28dc51584b114410236036808d0dda023c04880af018f242c6d685090c8e1aac04c87a30b6e1f62057c091011e0234376806d04ce132c3558099077e03a41a48a0c8123023c04686ed012200fc3244091811e023437586ed007e024426180af198e1b5c32d40af8076207c40b881118e2330c66282f307ca0f7c0f2833916920dd462d4091807e023c04686ed00da32b420f80c303362d446d681ad00c20aa2047c08d0dda01b401d80e5011e28840838049195a011420f83e6808b14d4022408f81ca0234376803b00da130c22b8535008a00fc50b408d80da00ec66e808d08b2115c0728535146e0116083804500921012046c08d0002029c2ea81c5011d023604686d5011f01b404780c70a11023e02b8cdd08aa3b1c01387af1a3a1f5c12a88550682026a046c06d19ba2fc41a5865b0f663b1c3eb8d1c80db01b40aa80db011a023c04886d70da202bc0638934815f023c046806d02aa024401f8cc10076039451b8107008229c456883e70ebe159c68d4091811e023406d806d02aa12242288d1f0a26024407284db120a378435880368123023c0368155011a024406d86d5015e031e01b819b16ca175c33240af8076142442a83bd01aa325a048c37b06e22d9463385d70cca00da047c0db0dda19a4046806d02aa1224251803f006e066c016867b011e13440878e3f1129023e0cd8b490cca06dc07d8c5a811b036c03684890bc6114c04786d70da2030c0cd808d0dda134c087889311aa19ec1548011048202bc6c7408d81b6178c036808f0baa)) (q (ReplayFast.packedGroup 6 0x1423988e880530b541c24023800a11cc6a280231b5a00a2011c0050932008a020c00508e60efc1de84ca80473a5c2fc87e700a600146a284731ac2107401186e50082064c2848dad1aea0bd404c8097040e01141c1862911c61fb4464849d1d321102022c41d0706225c471861b0fda14542184041800a35142398dfd1b5a0832011c00508e6357c6a2804109960ef40114041800a11cc6af8e970fce35141df80c700b2351423982670a42017404c86ab017a0d2464a402380b2014c6a28d4b029e148454c81e903de37f404a4005804600141624023800a00ec2f180230912358402086ed006e25cc02281b102a22b42022c0450092038400280410002116437680230912358420e85e309be242448387ed11fe359c42b839e80930014020800100461224141815e808b010400080050046122402980f1050606ba020c0450092010403086cd000a008c2448d610cc610742f1806b087e00cc0218ed300a615a433d406b808201843348535000a18dc3b28c1c80c301040118489000a1182024c0410cd2008c2448005173501160768041800a008c24485e300761f9c0308041183a19b4024880b0b1e183c03587790089012600280230dd600ec2448061008219b43f385e3014e349430781cb0ef216bc5374041800a008c2448d61013a149c60e4023811a01b40248005006600ec3918c1d0cda0104769860f039616bc011808f1bde02743af8d690dd61c5c145408f806600043768719094e01a467f408d809200143bb87230cda010430785af1bde020e00083988083001402487230082129c03fc0010cad01160008083014d0106002866d00da01242f1803b1ac233f420e8041008a020a036c049000a00cc2f1803b0fce129c6b480690cda10740368817101e01fc02080450cf501fe391860f0b5e340401187191bdd01b667c81cb0cf6333c376806d19fd012600280330ef201243f384a700d2148c67840498ef2001401980371da6012401f809d1a0a04ec16a8c34809300143368c1d0ef2178c01d8d69009201ac3af8e51014d01ae37580010076348468d8765038a1c5c32e863680931bac00080051ac21de401d81550c1e163c405828b0e2e19842918d12808b1bb438c8cc1007e33da020c7230bc600fc3318cf70cbe1bb4375866880471c8c32187811b210016002803b004604fc01b80450912111402087190e2e1a7c34984a30d9e18dc03587290e5611d411d823d02ce168a020c005008a008c2228049006e086c115866105aa0b8c02085330ee501263a586ca808300dc022802302aa066c002803b0bc62cac62582bd0ef21b240204045806e001401d8061008a19cc371804105aa09f4024822b0cc619841718b87029e1de45464049806e001401d8023027e018416a88490e361c640248417082600442938dec809300ec0028719006e008c09f80610ce60b54424871b00821b9402485e30ef201fc53880690a7a1da40e58c4a80ff10742288011005e06ec21f82b31b16232c0728de509bd012620e803b000a01843398037008200b43058d64808b00ec002802300c21b3409f88490eca104c20d866300221c6406e4023804601fc0228d6508ae00ec00280c3033610e42298059007e107403682a9011e00446d6809b012e081c08581df03d62cec2578b36808b00ec002802300da01fc08486690cc600dc0228ed3002200bc21f8dc305aa06ec15988cd1166053c0a540458076001403f8109004601b4022867b0ef200dc0cd85e30d9a00fc20e809d00922d9c67c8d17096614f451c866501c5012604f81b103360014331803b021202345af867b09662744024810703e207b421f8b3f077a0d7c1b2871d04ce323423c8ed2813f17343078591036d02366828b6f0966079c5234045811a00ec002807f0212008c0368669007e1b8c01b88050336027c3078591036e196c33d80e508ae011429189ca813f066c2f1803b000a042433486e3013e2d6c259865b139a115c022409f900a19a4048c1b70cca0584120408d8076001403f802300da359422b865a80ff00ec002802300da00dc0468061082e01fc209408d806e023401d8005004601b42448091080a002c154814f0715024601b819b00760014011806d08ae36b404884c1083e01641f382a90016004404b809b013e07ac0ef82071675024601b802d033600ec002802300da115c6d6808f015e0aa40088091012e026c2f481eb03be081c59940af806e066c01d8005004601b46d6808d0bc6024453885cf015e2d2476c85eb036d02be095860f0cd216bc3564091802200bc04b809b013e07b40ef8b48811f00dc00582a90bc63b4c290814f0ad63774099408d80760014011806d0c621a6c32e86470a6a1c5c22b80d1011a002c15484170a4a107c3678bd2811b00dc0cd802300760014036853508ae191c34d808d082e2e1c008802f0a4a178c20f8097168e32e408581e6811b00dc01d8005004601b431885350cba1c5c24486cf00d501b622c84550e32009c216865d0809008e002803b004601b438c86630cba39ec2098415080a14cc20f814f154501b601d80050046018403684170826105403fc0110a4e19ec16a871d1bd901b620e803b000a008c030866900da1f8403f86470a6a18cc31c803705aa1c741e38b9104a6323446585270972106c11b877514c200e46ad407f8076) (ReplayFast.packedGroup 6 0x35a018c0050851009623787ee8047148442f4021809200c43398023000a00ec03083bd0f6602940128021013e1c8c3c188490c8602bc0428d2b00d614dc01a82db0ee102be0188061014a027c01187b3077a01243ef80af12ae1e8c42e40af8ce6015c11e80210e46212432786af0f060164057885f0d9a0bbc4be409f8046009c31e87b30062001404f40af8e4616ac42f876f05d214da052c02300c21ecc1de804900ae00c40028b91056e1d74391878312f60aac43788d306560ca40b58171187d018602480310ce600140118855172201843ae8783014a0d0419d84e0814b1e0c3398855060609546ab805900ae124c04d840b08e23a1a030c0310ce62154181805704aa08f46ab804900b200142498023004e008431e80610e461e0c424864f058613843e8852f0afd01860188023000a02ba024c0310ce6015c0608023000a0184497825510aa08f402480cf014a0ee419b83330672030c44880990042114407987231092193c3c284e08187001407080ff0332179c0a981dc814b008c02b8061006224bc12a80490c7a0304002801f0a42029407f817f013211441fc80c311e102960028023018200c4030892f00ae095402480cf0a42007c31e83e901160efc0cc85e702a602fc0b581dd01c2026422883f911e221b40528c82819f22dc061ce05010102fe0ec8141023d0126018834b0116001423780271c32026c04b80490332179c0b580e110ce054c0ed88b71176378445180b10006047a030c031018200140308d451ba9018601187b30062001401d80c301a2180c05f8521019e0f7c17782f305d601843ed84e10ef23442067c0cf017f008c0618031000a11bc0138867017e21245c887450e4502fe002846f01fe02fc32640cf8046030c00280d10c061ecc1de80310a42033c64940d1800a008c06180ff01a207f400280230186034407f87b3077a00c4339803b07be0bcc17581f501a601ac0ce40d381a606dc01b40d3900a174c3b940d18046030c3d983bd006219cc0608005092600ec0c0817901a20f7c0f082f305d6018406985a30e561dc4035853a81a719cc40285db00d614fa030c72900c1034601187b3077a034464d8a9f0ab6324a068c023018606041de8031019f1f5c4ab872305ee0adc602874d1091030e3d983bd007606642f383e302e2030c64d8af1167616dc75240c382e200ec1f180cf0f76393c2e680c2819f3a2c2d885990c25030e2d78612818300c40028496817f008c0138929077a001416080bf00ae29a205fc7af02d60cc402088d71c522f1205ec2d5191902be3d7809f8082135a035c19b17220b5474e82b710de36dc46988e106520dfc12180d080c320043b740318046001433386e700620184035826d1b2e253c0b28db3013e122401f8d471d4602bc299802300d601841368d970062199c3738165013e1224002894f1b66351c01f8ea31c9602be31e80371cc20c8c12a409f80c2008c035826d1b2e25246e780050103022c01b81910336053c72b406b800a008c373803b006e020416240618062008c3738005007600dc030806b010312646b0842908661c440a78521158501ae0188061006e008c373800500760204244809f00720a24053871108663af40a7806a814f066c13687e7163a2fec2ec8b8f036d01ae01d809f00720a24008800b006e066c136808b0062018430d8023000a029c751801f0a4204cc45888ad1b9e12e470688a111c60fe46c1845100d605ac04d80ff11be0952053c6e70866103c3888bee813f020424480370336022c01880610c3637647698417011f1074046c14f003e14844558132810300dc0cd826d00461b9c3f38565090e25244a3895101c2373c47f88e700d63b4c768406d829e04ca035c0370c361f9c011800b16fe314c16a8bc680c3001402c8783008b10c42c24031806201144a488c9126501160308031077a008c31d87af0dce1f9c00280451b2e0174486826b04da10742448d4500a6036411c800b01020bd45bf820d02d624f44a18e0d08a211bc3f688dd13120fc419587331071011601186e70fce0014022849909122ef2030c031004618ec1218e4d127221bc499403184aa01ac0118005006201846cb826b04da351410940618912008c3d786e70fce00144a3816511fe260c2f88451009220e43bc8190806301ac01887e700460014486894f128e36cc47f8d4700c101ae01880230dce1f9c0028037008a122424c819b04aa121c0708bbd0046251c47f806180ae17c42288096808b18940118667000a064429181bd008a257c1218e0d17e5011601187af0dce1f9c6968779037a11444888049130a20e2018c0230032009c292804508a2002c3d786e70fce0954024803111e6261441c8779055100c601385250016008c31d8005093a10740188625006e0aa42a18007029e3b4c0de819b1a6d00c6011802707d218ec333803100bb1f9c6cb890d04da20da024c005077e081c5ca40458c7630642f840418a4a148c3cc4029883a160a011c0050046252c01480ff0332096402087e7006e040417640418dfa19a42398dad1216052435586390c8e1eb439240298046252c0968005008a1bf4334804108e6125c01b8e250a1614343f084310bba00a433d87790b720fcc4c1883a808b010401187e7008a09b4005803714e20aa401680290a4e053c62088e2808b)))) (q (q (q (ReplayFast.packedGroup 6 0x14d401a87d30f5a01ac12b8d570029029e29a846d0a4610ec2004015800a008c3f382bb02923574053844f0dca00544a486bd0aca187472982f50376033c0088dd8802b0aec01188c91c5239c4158873d05a20b540dd87790a5e004400a8146814f1b9424484eb0aca2e7c4a4800d119206ec158406780ea00841f4801d04ae357403380a709121494062804d01160122062c7ad0c7e35640dd8e52814f029c24e406780ea095c6ae849d00420fa431f801d0fce029c244852507f2114448086e50aca25244a888c900ce008c6ac80af8376366a03ac0050c8e1f3c69780af00ea13dc3a740618e460182057c7cf0c8e34bc00284e500e9029e20e874e814b19a437e807584ae0702030c0af1b2100d6002846d1a5d008e011871d05d900a603088e28047008401183bd04921ecc01a845d0052358a01ac021004609241de871d0e36187c3268849134a00a64a188dd013d008e3128021004618b4002801b00e9008e011871b0e3a2132011c035004600dc010801d0c5a1894002802900eb029c032402980421174314861f000a00a43468689104620a402e88f111e6381448d80750a42053c2b94075892e10740408d6880bb117400e8e9e8053117400e893d0fda3a7a011c02108ba00d438e86250f0601d449c893d02ca1fb46b38029083a14dc02e802280eb1c743c180590c52187c3468689104620a44158c9917620cd41a18c69054e3052014c0590051008e38e87830e3625d4010845d003a00d431686290c3e00144ca807500460ad4052804d1b1221b42c988fb110a22c41fc807b022e052a052c021000a399424d82ab1ac2232c20e84b91acd008e22e801d00461d441fc863111e21fb4436893d009a1a24141849b15b901d622e801d0c5a1eb46b1893910da012c026833e80cb03d401b40358042019422e801d0e3a18b431286290c3e00d403a805b014a01340458eba80eb1eb4010845d0dce364c2958939083a059402e403580420194121871d0c5a1c6c312861f006a1e0c05280751292365c7428d5c80eb1e0c02c87ed00e900a60148d66814f0084026826d0116390c6cb40a58e3a1e0c02c801d0c5a016c026808b10da23c403ac0ef1acd00d6010845d003a090c29083f911f600d402d8067809a06fa01ac021003a117429083f911e205946cb826b04da35746ac863104720c04336803480cb008438e871b0c4a193442480670f5a251400d8065006201744a488a3018a0ea2032c0210e361c743268849000a01942148021003618b4312800500ba2524004808b031d019e38d80210e3a19344248075014a006c03340a58dce008431286290c3e001403880a480eb1b9c01086250c52187c002806f0149019e38d80210e3a193442486e70c4a18a430f800500ea019c052c68512720594214805c80eb1c6c38e864d10921b9c314861f0042029422886851bf201d2052c71d0c9a0014042c429080100ee00e845d07f100d601a880b0fce00ec3918035077a0214052403b806e00d440587230186029c31b803b1aea1c4410d866105c61dba053c0d1018600dc16a803510161f9c0028c5105c6080c05380f481a31b943738d7504ae1a9a067cd7503e5030e39187851cf902be2908782814b0bdc1848c58810b00ec1ef80850f0a1d4204fc175064d01ae002846d00d5021601d8d0a80d719ac03540498b8a224c43e80bb119a3b5a01ac0370b2e001401a81b7014a030c04287e10fce19bc024826b092e1b8a024c0350b2e06dc05280c3010a1f9c0cd8021009a022c002809f0cde1f84311859d0b1e0124712845d090a1b940578b450a56101c4098b50815f10741c08190810b189c0cd808b0e5216742c78021000a033c33788010c6e034413580af033600840268489010903463e485c316b2117437e40cf8c4e186c0cd8021009a022c13680cf013f122404f40cf804200740cd804d011600140c88381083a0336290888111f60fda061c0a50c4e00d40cd8597036e0084026808b000a030c21480cf04da034424480cc81a3013404240a5806a066c2cb81b7004201340458729000a029421480c3019e09b406884890176226c4a88d970cea3bb2068c00503223af43a7814f1b2e38bc09940cf8852200424b8993019b064475e801b029e164c2bb40c3800a10a40cd808b0e521f9c33784970322105c75e814f001604cc31b8eb3115a18e4326891101831de42f040a5806a066c2cb81b70e5216742c78021000a02943f087e70cde125c02481911c4a117424283810e02140431b8b51102620644108b5716aa2cd43a382f30f2d029601a819b0b2e06dc0108005014a16742c78801092e02be024845d090a2d62052c021003a0fa40cd804d000a02942448191070235ec6c488fa814b09b40cd8021009a022c04fcd3b0175021606680ba806b001424c803480c3232474e40358b2e0084002803b1ac200d44d080f90a0a13e41df8197024e10a403080490fce02141f187c3120102165a18b3b167a1e744148b40806b35840028035085101ae3e18d2e80c3358420e8d670fda24f4030880108c1018631e845d0cce1b9c4d28689060619d46ac8e3480931bf44008bde806b358420e84c505da35640108d61083a359c4788e050b3a163c24284c505aa001401d8035032601240a781351839012602c8995087a1e0c28681390e22149c49340358066) (ReplayFast.packedGroup 6 0x641548533058a1e24008819b04da01640888101037600040814019806e1ff40a78019183a00d601482d51ce236e40a540198ff21ff43b280af0032021c01a841d006e131407140878192000429a8d76803302bc01b814f0ff21ff46b0805f010e038c29a852300320aec091889f10de259c006808e815f149c01b814f0ff21ff4136808b0336042445888ad10f6228405b80c3015e122420881d3017601343c987b6815f022c1368037029e105c3a7800b00023acc05781230242000c00d816b184a03b449540c384da10a4207848b12a603b476f40b78ffa00dc0a78109115a228445884b90336022c04380c3083a023424e863d01c5021e01b801f0ff21ff43f08489007e0344290814f010e149c3af81150246045c08480b71162000420f84b90215045e290805f01ba038c1608cbb1ad61cc465e4115806e053c44f88a51c0a12e4084805f01ba042e24e80e28213022c1184087806e053c290801f183a29c4045819b010e048c44f8e051cad021e005819b04da0b54740814b02d622c46e7887b11c602ec0438385009a038418c8890816f1ff43fc826d0186122405b80d180b214cc72240b7806e066c00f808b0fc214840a78d83024605ac0688a7100160b5409888b11b9e21ec47180bb016e0e141c3804d061a2242068c037029e066c04585270eca04cc45888ad1c0a21ec6db80bb016e01346bc8e611d3a0952061c037003e2e1c290814f024602be15d802881230004254874e811f038c38e80ae8033006400f801b01da1012044c7b1010718fc15c871d0a4a007c0b887411d2600c202fc0331ad200042a1402981c600a401a80290732038a01ac00100c900a600280290f8e044401b82d50efe066c04180350112023c02f82890186042202fc0370122149c7688dcf11c60b540028083006a09b40cd80891a621f841c382f5115a14f40458029132e2c2c0db805f047221c412a408f806e066c002877f010600d413682d50122149c7688dcf11c6022469887e1070a0ee4458891d01c6199c01487c70222023c372886b018718340a881ad14b5023e01c8d310fc2022c01b80d10d7a12246ec861b011e05da044c0910a7a00143bf8083006a09b401487c7022200dc3b580c304060f0c30680888187001401487c7006e1dfc08582e281231c8c002877f010600d41368037033600a43e3811114e216ec3b6803904c61fec1718289018618c4048814f14b100d624b80348107044401b80050e46038c000877b0a4e3b4445884b9109203ac3264029806e00a4293808301160452041c0e3010600a42938111006e3a7446688b30b4e3b4447780c8822b0adc69f402985ee00dc16a80050ef63074105826d033600a41c34111806e038c00280590a660aa43bd85bb0072000421880f682170b0c270410987ae1c34435400980360134004410788a2116404240a987d202a40ea410580b2040e218858280bb017442640fb892e1b6207cc02b055103d617b825681e722cc2d38727026d038e00280e28193126406440ef88c6000423440ed88de00046c540e38efe147206ec41d083e063a06dce171149035e0298ecc81ab191c3e28d750635034e20e841f0c9103462b287e11a61033e2448eca80e701ec039845101c21442062c295051102de07080b7016a066402680fe814b054c2f2856c800f054c00340819ad6099c70d40718486363a01ac6731a7a0014584403185821494092402387d2149475a81248043199c5f94015892e0642003c16f024100160108005004600d400a801b0576001c3d78667013e18ec01885f117e601c404088cd10de169c4ac81250e76148c3bb805908761612040c035020a39c2018c035000e008404f82bb0046001449c893d10de38a4738842905aa0202003c007002b00c401a80150042027e22e80f2806300c401b40818f5e18ec3a0873b0a461ddc2c04031806200d400a87af0c76008c01082d500360aec73888cd10de169c4ac8da700eb1cec02c87770b09019e293813680b7148c0de4015800a19a437e801500ea0524033886f11a6016c12b4075802a399401a80231b3600d400280150936358420e88cb09721272035c3e91a81016e732803500b6205200ac0050dfa19a4010804d00d60bdc12b814907d200740458ca3002901ae00286fd006a125c01b8bdf1402066c3f08100806b008c01b82d500ea00d403582b31b6e238400286fd0cd2125c5f6819b01e900d603a803705aa008c0028035092e2a0c01680810b8e105c293800b002235347084081806e01d401182d500420014541802d083a10a41f4801d1ace23c4437886d056601347324075800e00dc00286670dce01d444a894901ea008400d87e7000a0134016819b04da02ec35e84890c4e02042e288ac80eb00dc00280f51b9e00dc16a8021000a01340168ed1029630dc293814f08520432035c2f7000a01aa02ec63d00b901ae00380a480cf19a400a40079aea001a01ac02300420ef41248e991c6e027a00ac037000a001c37e802305aa0acc17b82571ce20702003c023000a00dc16a80071162232c1598065037600b429880111da5001e00a861b006e00d41768021000a12e443d800704ae01946bd8d5d009a066c0da80ba802b00dc16a803505da123400a403580463a6417687b105720bdc1de802110de234c0ba832a802b001403a8067014e)) (q (ReplayFast.packedGroup 6 0x14d4042402380d629c4005802308522e7a011cd7500ca001400180fb00d609b401b819b01163524071863f0a4a008c396808100de04e42f9402381c635d40328005000603ec0358a71002200e406182f50a4a007c31f80371a920b040118d8f05120a4416a8e7f0c1a36ac3d68e528047038c03282c1011636b427981750045030e11f825d048101ae03280370116149c0028d4901c635d438e8ed1017a22c407a81bb01860524025806a8273257c25c89591bc201946ba804d0176354c0da40f7800a00dc3c482a90a6600e407b8020826f293427182810dbd04d62188537021901260248028819b0fa40664023803e008a07bc05901ed04c615c8378811b0aec046412d805a11ea095cc251a8900c600f80308253094c0144127809a3002090c02d150d0476016842682371cbc014410788ba041a054c001015104662628028822f03946ce41119cb600a2085c02d0819042631d896e819f122c06740798a4201e2082c489082d040e33483c88087010c6b04101800616aa077c52110cd03862908eb281870bdc4bf40b789e62a5205ac73700b102be00187748157000c69840a380061dba048c0030ed901fe00185de80df000c11b402180061dca00cc63f12610026164821f0599000e0108003001205d401b801b00de006400288070fc2199c37387b30492028c045804d00fe269434586390c7a041a03fc001000a24e449e80ab1146360c067402180420bb2004c0210e46195c0018091009a022c03f803700de053c00d80210e46006400288070fc21b9c0578429019e0284055889f12720bec00482b50246047403c816b02de293427383cb03f900263268667009a006c00486bb0c36189c2e28893016900263268667003625244a780091b66188405ac40d079602d40b583a9020e364a05ac353069e1eb41218686815f000c048804d0116006c03783e90a4202b622e863d18790246032807f80421c8c00c8005100e00043e7807f183a1d7c6f7407f80320014403800100061f8404580ac80df00843918019000a201c03f853300421e0c0824021800600640028809100e1f84010871d00de016416282a90a6603e4026800b05760244218898b0c7e149404d89591d11024600d804d000a02b40ba80231aca14d40508091088a1012056c48b1aea095c62e80af1132254a037c06f113e00dc001801b04c101be001806f009a022c29180190ef200dc00d82bb1b4e027e43688830c42258c2f0409b87d20074436406f983a149c00c82c50ef200dc001801b0576148c0a78da70136220c20e8923031e178c2b64021800600643d780a3009a022c00288070dce00043f0809f019e02b42b2894f128e36cc47f80b50be201bc01040ad8032001440380010f5e028c04f80cf006e1c74001804d011618ec3f0801b0576016c1548011015624e401089a504863aa2055c16510da189c486405b80b63a4c6d3409f8032027c00140a38032001440386e70cce0004001818f01921074295409b8ade1fc4091408d8e3a1cf47498124808b2a3c17a801b02ea39a41ee40038032001440380030002026a001c045003200144038061000613e427380a080c3139427b80a0800700640028807008a11cc37384711006000c05b808d00c222343d987db1a0202ac520408d8032001405b808b0006064401b88070142107402280ed08e618f437383e9002639040ac801f0a42023447d8881015a33ba030c04508e6000c0c880c3003200144038471149a03bc40488030146018453840a3800a028437380a2818700640028807008a03b4228871b0e46147c696406180320014403804508e61b9c2388a4d01de2024401875f0a72168c02a80610f661f6c68e8d0d0ab2348a051c011081e146c2d180610f661f6c68e8e1f1a31018600282fd0c0e05f42f38169075a2fc2001c019000a02dc2448019000a201c02280ed08e618f4373847108a2200c3f0808b018614b40eb800307f2028c2b2894711fe17c472a87ad0f660184068c6310299028e3738005111a028c3d987db1481030e37380051282253c72a85650f662232022c019000a011404d40af8dd6122c2b2409b8cb60e8c284409787d217fa022c019000a201c0008ec9003200144038001016e00dc3738045012e03840ad80ff00ae030c0c882a91b82002c04d80af0782085c1c68397047102be022809700ae00640028807006e000405b80e102b603fc06182a90016026c0b58191091214cc218801f111a02bc4a68b2919b5030e0ca86e7000a1f842f381510186223453a83ad14c9030e3d983c1107a22fc0ee4097808a18f41f48019000a201c00080b7011600dc04c80c3012e004402582a9003e399a061c16b0032001405b808b006e2024401880700160aa45388ed31b06398429c88a51c0a12e45438515030205e420e85a309220282022c243008902de02984991a8a35441d6830a808b18f401b8019000a201c3738001016e22343d98e4d049a24f470688a3131201144778019000a201c0008059086214cc28887110f1a160a022c019000a201c3f0815b01fe0f0441c883d0eee179c02240b78c7a00dc00c8005100e1b9c00087e104aa1ecc7268939127a38340b287ed114626242b284890142064420e8515016e03fc2f383c1107902de6c2892a815f01642928eb0810f016446c813880331fe43fe87e1006e) (ReplayFast.packedGroup 6 0x42400f895908de00f443787b71ce210a402582d100dd019e00c8001002a009401b8723005a0adc0a780190cce0fa431e88ef0a42007c44f88a511060594702886f10da12e4706898d00a2013c1fb83f9083a1084211845108b60284244805d0eee1dfc3c086e71c9a091c122806705560ac416b82d30c4a1c8438f82110d761f944614067848600643d986e7002a015c00082f5061e08e441f826f0bba179c38880ff01cd017601b80a301220b440334023806e148c3a140158032017415d80070036026469e82c5002a00fc011405d800e006401b8723011e053c2e088a509720172003c019011a0aec000801b0e3a02640328431000d026601b85231b4e3a4c084408d803200dc15b80010036023c0a785c1011a0192047c5330201023601b804d005a227c452886f10da3824706862d134a0abc16880aa80fb02a447d888f00020a1c22a811700fa385203bc1191ac9002600086730dca1bb40044075806e29c40828527025901ce1e5825b04ea03f438282a2802f0004142801680db00dc15d8e7500c5008e01b845901ca0134016828100da22144478de1128601cc5d787f505f6004412181050046300c05987af0796064c0a14073806e223c4a188850f6a0924011406d803601dc03e806c800f01340ba801b0582016400c80070cce1ed4124807312be01d2039c88b1c1a309c039408b80023852044c1a71bad01fe3ff83ce80e3030c091403b806e1484026802d003218f401d809b11e101be03f8e1c80db090c3fa406b80020062024c2d1015d011629180711ce100e615d85231db60f72015c2b90235008e00d802d009a3824346862b10d90076436802b14e1001e31d80068033001c17640098ffe17b2003c06d004601340228037003a14d4232806d0036008c02680450116002400c8523000e00e44a988951c5201bc024400780d6008c036804d0116002415d85230036000c03d8da7000e049416f81a502ea34e203dc09f113d01be31085e080d7148c036801b0046013400c80e5008a022c002806b00de05d43d8808c80df35d412b87f518ba2a943158eae80db01bc03d404580320114002806c80f7142417a8009065a18fc29283dd00e337142f0406f8a120bd46d680230116002400c8d7501a6148c01b814f00de246c2b985e30e3a182c1ee85351b1621bc35689591ad901be6db83dc80db12242458d3c80d71b9437589788097104420780a0808b12242458b8280730014135826d0205008e1628d590a460aec01182bb006e0b54047803180622332011cd590efa011447a40099aea002401b802310a20b54434871d0566233415d8031983a0b14293814f0a4603ca011c2c10012307429382c5006e053c291871d004623d44b482d501e62332011c01b02ea3a340224009806e1ddc004871d0046013401882811a7a040c2448779003a14cc01f8a710016259a018c01901ca000c6ba80050df6368c08184890d62061c44a853511923a7439640238116000c00c8d750cb614246d6848f1722252c13e800503360b5405e82b31b46149c4658489004201bc493887b05c6097c1b685ef0172043c1ed8e6e8013006404587771aea0024025804d09e608fc11e80230062107420f853301ee0e6c01040319aea182a004c0190916022c3bb8d750012252c011803103360b5405d8443025100c602b85090cb6000c3be839b07420e2409883471195008e284865b0a6a362c324803d0f6e242c10280c50736103c01040098032122c3bb80e5003a008c12182570572002400d817501b6369a004c2b90a6a0394245800300b20aa46b283e7001637cc07b84051b42300c004869f0d4627e44fa84e90f7d008e00c848b003a022c3bb802312a622544648dcf006235d41548d650a6600446c780f702ae0082018c71d0eee35d43bc8031002208fc17a82b105660ad415c82d5014d00c66ba85350c6e022c00180191da629c476881210a7a1da41e8803105f635ac69c8865016a0d52018c131032601b2011c0190916007429a80e50e3a022c0018d7504d6357462e8d8f04760ae417a82b1119621ec08e80b303260aa453886370ef21da4215401d8032039404583e908ae18fc61b801d078e2224757841f00ee09ac03882a8803300dc6ba80230032214401c814d003a02dc1f48d8912c6008c01c80190efa004403d82ed055218fc03580c080330194044817500720064452803105d9006600c8089007201341a3802d026900660448175056e00e400f807b0a420494441896300320bb2044c02308e6196c2848dad091e0c141d08389018e13bc06a80990112062c0fd40899b5a11cc011848f018e035404c807b0072060404483ec81ab370428280a0818f008c28483071b5a11cc03d80391aea031c35581c301fe1eb404187cc80f7035403d806481ab00e42398dad01aa386c12c863f0f5a010472940a784ae0bec767407b814e0adc0ba807a814f35240118d7504ae0bec5f383cd1ad61fd438486ab06a2192c52682cb05e221aa03dc04d007235246ba80a700f6038c1e286a51c1e18cc16880a281c7352401181370006218a03dc0a7003a35243bb80e30e120f143c8824308a2148403d8e010249038e38e806b0c7e00c4061c88312c61cfa053c7ad0f8a1c74035863f00623a4c3a0408d8ef20232040c02d02de2534594812680d71494053403988da))) (q (q (ReplayFast.packedGroup 5 0x6c407486b5059e2b42007c00500061c8c02e877f004a009c0bf8ea1007e01a437080111b9625ca005c005006e00340a780350012109400c802d07d2007c290863d068e21b406688a5116223c420e841f12b60fe42e3849708a2149c20b8e5f0016004407f8094801b1c8c004803b1099002600c800100120094002803700320004026801b029e00d40048429019e193439182fb001a18dc00a86770cea0ad4007826b0466020404283cb00c211ac1a7835102d605ec3e3811f00c61b9c44f899b0039003e001864d001e1dfc01183af0ec638cc5384023800a00dc00d814f07720f2c0b781950bce02fa007c7230519003601b80050032053c01a8429020e18dc0708079180619dc33a800b001e00342358a710c0e018a00ac037000a000c00d804d0cce1c8c01a802d0246227c4528e051bc221b4085862d079601742d4877f05a21b9c1d7826b1bd100260028037003200040a78035005a007c290863d0012032c00a8051009e095417d814d1b0218c413c826f00460ad401b8019003e1484004863d029e3b943bb877f0f021e140158ed3007a381448c8e610ada179c07f403d806e001472f8d7102fe0d3a015c00b005e35f2011c0050c7a007c33387230246227c45281651c0a21bc25c805d07ee0fe43bf841d08b61b9c05084890d7e159431287e30fca16a415882f905a2234405785890a4e0faa00ac037000a032c00f83e9005a025c4368895025609547304009806e0fa4016804d0159001e01b8523057601ec6d34005806e002400280230f1203e402c8007002a399400c8df11d3a00a416a82b90222233443787b51166234c043832f0652064c0b58175077203c40fc40238032002401485230045005601b8009000a00ac3c4819b005a0052015c0370012053c01a40159d3a0b5400a88cc804700dc00482d50055001e0048005004600f40038019000218ec3da80410e3a01b2011c007007a008c00c8001085203b47554023806e053c1608009003e18fc39a8da7083a045400c85510f6a008a01ec0290011005645980868013012c00a803d0356232c7068019150a148c02087b50c76012402b86730502002411e824303721a3a031c5390a7a168a025c049007a0e7a024c03d0032005402485251509012601b803d0032023c4778d3d114a125c25c80ea807b012c00c8001007a005436286330c621d64020871d0212256443784ed0a660122025c04b006e00643da8525057618f401e8001002a020c38e810901fe25644af886f1c1a0aa4031800b16fd012e047803d8032000401e8067019200dc31e88ef0a42037400f88a509720fda01ec2b70032000400a85230132) (ReplayFast.packedGroup 4 0x149c2b680a50266178c0c9807e802f18cc70e4015885238ea007c005006e00d4000842901a23112006c0a300ba0b4472c400b806e001400380090e3a148c15d80190c76053c01a801f00e216a43bb82d1014618d40a64007800a00dc00180090e3a148c15d8019029e00d4016804d0036369c00385a900b6227c3bb82d1079a3814437802107ba149c17a88b5026500260028037029e00d400c800d0016009c01180ef08de005c233845101c200fc20e854f0c9a0024212802d001e10bc21688b11bca21ec00a85e501d2065426f80b104d630b200ac005002a05fc00e878500d208bc008825b01fa024a00ec005006e005439180911b2214f43e387c10dda178c023801d108d008e0028037001a002c2a7814f006a002421287230032009400b800f1162381443d89190056179408e802f083a24b40118527012100be001848901d201d4283802f0a7a05b425589a680570014012864d004e00543918ea1083a10bc21680230146024416c8527045e15ac2f1807280471ddc3bf85e30ae50076002817f0146024416c8063045e01546e5400f806e053c01a8019001a002c01280170c9a009c00a80090e4600b402e800f0f021e1413a822f085e3a8200ac0050401003e01b800d0016009400487230032053c016805d0efe1e0437685e3001e)) (q (ReplayFast.packedGroup 3 0x26002800705520044004806b175d00260038431000e14cc0864007800a00dc00580070012148c00c863b029e00d4016800f084a005400b841d007e00343bb809d0bc20114293812f12b225841688d331bc221fc13580bb0ae612f4058400d806e000c0a780190012148c003800b001e00b401a863b002a005c01f878b085a003431a8ae71b62389438c801301d213fc4d14013800a000c1e6817f002618141ca4013800a000c1e6872b0e52004c3b4806305fa06841d84013800a0f3453880210022004c1d3860703ee17ec2d14017806e1c74291814f002e00343bb80390bc2011417a895912c20b44702887f00de) (q (ReplayFast.packedGroup 2 0xcc01f800900020a1c37080df0086198c0d4843f022622e2004c037000e006402f803f000a00cc044841d00a6053c6a2842901ae036400f863d0a4214a41d383f70e4602ac47980a30bce246c3bb8572800b001400380190012022c0644009800e006402f803f00fa0192003c037000e002407b841d00ed) (ReplayFast.packedGroup 1 0x200dc001800705aa0aec0188e70800700a4000c007058a000c0038037000a014c00c805f0346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529234 : (runProg 6 (evenMask 217) (s529234,get4 s529234 0) p529234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h25 h35 h59 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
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
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u123 := (R Z5889 u59 59)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u115 := (R u123 (R u113 (R u99 Z2615 99) 113) 123)
  have good : Claims4 f s529234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u123 Z3248 123),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),(R Z4842 u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5514 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2474⟩,⟨⟨Z282,Z3327,Z282,Z282⟩,⟨(R u85 Z1170 85),(R Z4982 u76 76),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,Z2752⟩,⟨⟨Z395,Z3680,Z395,Z395⟩,⟨(R u85 Z1481 85),Z5168,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2073,Z5833,Z2073,Z2073⟩,Z2872⟩,⟨⟨Z712,Z3886,Z712,Z712⟩,⟨Z1575,Z5341,Z1575,Z1575⟩,(R (R Z2292 u76 76) u106 106),(R u123 Z3080 123)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1015 84),Z4871,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1832,Z5604,Z1832,Z1832⟩,(R u49 Z2493 49)⟩,⟨⟨Z302,Z3413,Z302,Z302⟩,⟨(R u84 Z1227 84),(R Z5011 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2019,Z5749,Z2019,Z2019⟩,Z2777⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3730,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨Z1516,Z5220,Z1516,Z1516⟩,⟨(R u10 Z2151 10),Z5867,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R u49 (R u25 Z2913 25) 49)⟩,⟨⟨Z753,(R Z4743 u76 76),Z753,Z753⟩,⟨Z1593,Z5382,Z1593,Z1593⟩,(R u109 Z2327 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3291,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4899,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,(R u113 Z2549 113)⟩,⟨⟨Z332,Z3475,Z332,Z332⟩,⟨(R u10 Z1307 10),(R (R Z5037 u76 76) u106 106),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2041,Z5779,Z2041,Z2041⟩,Z2811⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,⟨Z1536,Z5266,Z1536,Z1536⟩,⟨(R u123 (R u99 Z2235 99) 123),Z5890,(R u123 (R u99 Z2235 99) 123),(R u123 (R u99 Z2235 99) 123)⟩,Z2971⟩,⟨⟨Z781,Z4768,Z781,Z781⟩,⟨Z1622,Z5443,Z1622,Z1622⟩,(R u45 Z2394 45),Z3191⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3310,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1119,(R (R Z4930 u76 76) u106 106),Z1119,Z1119⟩,⟨Z1953,Z5679,Z1953,Z1953⟩,(R u84 Z2672 84)⟩,⟨⟨Z353,Z3608,Z353,Z353⟩,⟨(R u123 Z1387 123),Z5087,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2057,Z5810,Z2057,Z2057⟩,(R Z2838 u115 115)⟩,⟨⟨(R u109 Z659 109),Z3848,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1558,(R Z5295 u106 106),Z1558,Z1558⟩,Z2259,(R u123 Z3032 123)⟩,⟨⟨Z806,Z4798,Z806,Z806⟩,⟨Z1655,Z5483,Z1655,Z1655⟩,Z2446,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),(R u123 Z3256 123),(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,⟨(R (R Z988 u81 81) u115 115),Z4851,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5559 u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2479⟩,⟨⟨Z287,Z3375,Z287,Z287⟩,⟨Z1180,(R Z4986 u76 76),Z1180,Z1180⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,Z2757⟩,⟨⟨Z403,Z3691,Z403,Z403⟩,⟨(R Z1496 u89 89),Z5197,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2078,(R Z5843 u106 106),Z2078,Z2078⟩,Z2880⟩,⟨⟨(R Z719 u74 74),Z3890,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1581,Z5358,Z1581,Z1581⟩,(R u45 Z2312 45),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3278,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),(R Z4876 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1845 99),Z5621,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u49 Z2499 49)⟩,⟨⟨Z309,Z3420,Z309,Z309⟩,⟨(R u25 Z1248 25),(R Z5021 u76 76),(R u25 Z1248 25),(R u25 Z1248 25)⟩,⟨Z2027,(R Z5754 u106 106),Z2027,Z2027⟩,Z2783⟩,⟨⟨Z518,Z3756,Z518,Z518⟩,⟨Z1522,Z5241,Z1522,Z1522⟩,⟨Z2196,Z5873,Z2196,Z2196⟩,(R u123 (R u113 Z2930 113) 123)⟩,⟨⟨Z764,(R Z4747 u76 76),Z764,Z764⟩,⟨Z1597,Z5389,Z1597,Z1597⟩,(R u45 Z2331 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3295,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1096,Z4903,Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5643,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2554 113)⟩,⟨⟨Z336,Z3557,Z336,Z336⟩,⟨(R (R Z1337 u74 74) u89 89),(R (R Z5041 u76 76) u106 106),(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2045,Z5784,Z2045,Z2045⟩,Z2816⟩,⟨⟨(R Z563 u76 76),Z3821,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1542,Z5272,Z1542,Z1542⟩,Z2246,Z2985⟩,⟨⟨Z786,Z4775,Z786,Z786⟩,⟨Z1633,Z5456,Z1633,Z1633⟩,(R u109 Z2410 109),Z3199⟩⟩,⟨⟨⟨Z259,Z3315,Z259,Z259⟩,⟨Z1128,(R Z4941 u76 76),Z1128,Z1128⟩,⟨Z1960,Z5699,Z1960,Z1960⟩,(R u113 Z2708 113)⟩,⟨⟨Z362,Z3613,Z362,Z362⟩,⟨(R u84 Z1422 84),Z5123,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2061,Z5815,Z2061,Z2061⟩,Z2843⟩,⟨⟨Z665,Z3860,Z665,Z665⟩,⟨Z1562,Z5307,Z1562,Z1562⟩,Z2263,(R u123 Z3041 123)⟩,⟨⟨Z813,Z4808,Z813,Z813⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2455,Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1006 20),Z4857,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u99 Z1809 99),(R Z5568 u106 106),(R u99 Z1809 99),(R u99 Z1809 99)⟩,Z2483⟩,⟨⟨Z293,Z3382,Z293,Z293⟩,⟨(R u84 Z1213 84),(R Z4990 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2004 99),(R Z5734 u106 106),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2762⟩,⟨⟨(R u65 Z447 65),Z3697,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z5212,Z1503,Z1503⟩,⟨Z2082,(R Z5850 u106 106),Z2082,Z2082⟩,Z2888⟩,⟨⟨(R Z723 u74 74),Z4019,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1585,Z5365,Z1585,Z1585⟩,(R u109 Z2317 109),Z3090⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3282,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1051 85),Z4882,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u99 Z1849 99),Z5627,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2507 113)⟩,⟨⟨Z321,Z3427,Z321,Z321⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),(R Z5025 u76 76),(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z2033,Z5758,Z2033,Z2033⟩,Z2787⟩,⟨⟨(R Z533 u9 9),Z3763,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1526,Z5254,Z1526,Z1526⟩,⟨(R u99 Z2220 99),Z5880,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2959⟩,⟨⟨Z773,Z4753,Z773,Z773⟩,⟨Z1602,Z5409,Z1602,Z1602⟩,(R u109 Z2359 109),Z3171⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3300,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1108 85),(R Z4913 u76 76),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1924,Z5649,Z1924,Z1924⟩,(R u113 Z2558 113)⟩,⟨⟨Z344,Z3595,Z344,Z344⟩,⟨Z1341,(R Z5047 u76 76),Z1341,Z1341⟩,⟨Z2049,Z5794,Z2049,Z2049⟩,Z2827⟩,⟨⟨Z572,Z3825,Z572,Z572⟩,⟨Z1548,Z5280,Z1548,Z1548⟩,Z2250,Z2994⟩,⟨⟨Z794,Z4781,Z794,Z794⟩,⟨Z1642,Z5463,Z1642,Z1642⟩,(R u109 Z2420 109),Z3203⟩⟩,⟨⟨⟨Z267,Z3319,Z267,Z267⟩,⟨(R u85 Z1158 85),(R Z4953 u76 76),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1965,Z5712,Z1965,Z1965⟩,(R u113 Z2719 113)⟩,⟨⟨Z381,Z3632,Z381,Z381⟩,⟨(R u84 Z1435 84),Z5143,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2065,(R Z5820 u106 106),Z2065,Z2065⟩,Z2862⟩,⟨⟨(R u10 Z683 10),Z3874,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1566,Z5316,Z1566,Z1566⟩,Z2267,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨Z823,Z4812,Z823,Z823⟩,⟨Z1733,Z5499,Z1733,Z1733⟩,Z2460,Z3235⟩⟩⟩,⟨⟨⟨⟨Z35,Z3270,Z35,Z35⟩,⟨(R u84 Z1010 84),Z4864,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5592,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,Z2487⟩,⟨⟨Z297,Z3388,Z297,Z297⟩,⟨(R u84 Z1220 84),(R (R Z5005 u76 76) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2010 99),Z5744,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2772⟩,⟨⟨(R u10 Z475 10),Z3725,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1512,Z5216,Z1512,Z1512⟩,⟨(R u109 Z2128 109),Z5858,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2892⟩,⟨⟨Z732,Z4635,Z732,Z732⟩,⟨Z1589,Z5369,Z1589,Z1589⟩,(R u109 Z2321 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3286,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4895,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨(R u99 Z1853 99),(R Z5633 u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2522⟩,⟨⟨Z325,Z3470,Z325,Z325⟩,⟨(R u25 Z1295 25),(R Z5031 u76 76),(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2037,(R Z5769 u106 106),Z2037,Z2037⟩,Z2807⟩,⟨⟨(R Z538 u9 9),Z3810,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1530,(R Z5261 u106 106),Z1530,Z1530⟩,⟨(R u123 (R u99 Z2229 99) 123),Z5885,(R u123 (R u99 Z2229 99) 123),(R u123 (R u99 Z2229 99) 123)⟩,Z2967⟩,⟨⟨Z777,Z4764,Z777,Z777⟩,⟨Z1606,Z5416,Z1606,Z1606⟩,(R u45 Z2383 45),Z3182⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3304,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1112 85),(R Z4922 u76 76),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1940,Z5662,Z1940,Z1940⟩,(R u20 Z2647 20)⟩,⟨⟨Z349,Z3602,Z349,Z349⟩,⟨(R u123 Z1374 123),(R Z5053 u76 76),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2053,(R Z5800 u106 106),Z2053,Z2053⟩,(R Z2834 u115 115)⟩,⟨⟨(R u109 Z651 109),Z3842,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,Z2254,(R Z2998 u106 106)⟩,⟨⟨Z800,Z4790,Z800,Z800⟩,⟨Z1648,Z5477,Z1648,Z1648⟩,(R u109 Z2424 109),Z3207⟩⟩,⟨⟨⟨Z271,Z3323,Z271,Z271⟩,⟨(R u85 Z1166 85),(R Z4964 u76 76),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,Z2734⟩,⟨⟨Z388,Z3639,Z388,Z388⟩,⟨(R Z1471 u21 21),(R Z5150 u106 106),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2069,Z5829,Z2069,Z2069⟩,Z2867⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨Z1571,Z5323,Z1571,Z1571⟩,Z2276,Z3064⟩,⟨⟨Z827,Z4825,Z827,Z827⟩,⟨Z1737,Z5504,Z1737,Z1737⟩,Z2469,(R u123 Z3242 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u123 Z3250 123),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),Z4844,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5515,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2476⟩,⟨⟨Z284,Z3328,Z284,Z284⟩,⟨(R u85 Z1171 85),(R Z4983 u76 76),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1974,(R Z5725 u106 106),Z1974,Z1974⟩,Z2754⟩,⟨⟨Z399,Z3686,Z399,Z399⟩,⟨(R u85 Z1482 85),Z5183,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2074,Z5834,Z2074,Z2074⟩,Z2874⟩,⟨⟨Z713,Z3887,Z713,Z713⟩,⟨Z1577,Z5346,Z1577,Z1577⟩,(R Z2293 u76 76),(R u123 Z3081 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3275,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z4872,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,(R u49 Z2495 49)⟩,⟨⟨Z303,Z3415,Z303,Z303⟩,⟨Z1232,(R Z5012 u76 76),Z1232,Z1232⟩,⟨(R u99 Z2020 99),Z5750,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2780⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z3732,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨Z1519,Z5221,Z1519,Z1519⟩,⟨(R u10 Z2152 10),Z5869,(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨Z755,(R (R Z4744 u76 76) u106 106),Z755,Z755⟩,⟨Z1594,(R Z5383 u106 106),Z1594,Z1594⟩,(R u109 Z2328 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3292,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1076,Z4900,Z1076,Z1076⟩,⟨(R u45 Z1873 45),Z5640,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2550 113)⟩,⟨⟨Z333,Z3510,Z333,Z333⟩,⟨Z1327,(R (R Z5038 u76 76) u106 106),Z1327,Z1327⟩,⟨Z2042,Z5780,Z2042,Z2042⟩,Z2812⟩,⟨⟨(R Z560 u76 76),Z3817,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1537,Z5267,Z1537,Z1537⟩,Z2242,Z2972⟩,⟨⟨Z782,Z4769,Z782,Z782⟩,⟨Z1629,Z5448,Z1629,Z1629⟩,(R u45 Z2396 45),Z3193⟩⟩,⟨⟨⟨Z247,Z3311,Z247,Z247⟩,⟨Z1120,(R Z4931 u76 76),Z1120,Z1120⟩,⟨Z1954,Z5682,Z1954,Z1954⟩,(R u84 Z2673 84)⟩,⟨⟨Z355,Z3609,Z355,Z355⟩,⟨(R Z1388 u89 89),Z5098,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2058,Z5811,Z2058,Z2058⟩,(R Z2839 u115 115)⟩,⟨⟨(R u109 Z660 109),Z3849,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1559,Z5299,Z1559,Z1559⟩,Z2260,(R u123 Z3035 123)⟩,⟨⟨Z807,Z4802,Z807,Z807⟩,⟨Z1656,Z5484,Z1656,Z1656⟩,Z2452,Z3213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3261,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1000 20),(R Z4852 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u99 Z1796 99),Z5561,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2480⟩,⟨⟨Z288,Z3376,Z288,Z288⟩,⟨(R u20 Z1200 20),(R Z4987 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1987,Z5731,Z1987,Z1987⟩,Z2758⟩,⟨⟨Z404,Z3692,Z404,Z404⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨Z2079,(R Z5847 u106 106),Z2079,Z2079⟩,Z2882⟩,⟨⟨(R Z720 u74 74),Z3891,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1582,Z5361,Z1582,Z1582⟩,(R u109 Z2313 109),(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z88,Z3279,Z88,Z88⟩,⟨(R u84 Z1020 84),Z4878,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1846 99),Z5622,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u49 Z2500 49)⟩,⟨⟨Z310,Z3422,Z310,Z310⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R (R Z5022 u76 76) u106 106),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨Z2030,Z5755,Z2030,Z2030⟩,Z2784⟩,⟨⟨Z519,Z3758,Z519,Z519⟩,⟨Z1523,Z5242,Z1523,Z1523⟩,⟨(R (R Z2210 u35 35) u59 59),Z5874,(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,(R u123 (R u113 Z2933 113) 123)⟩,⟨⟨Z767,(R Z4749 u76 76),Z767,Z767⟩,⟨Z1598,Z5393,Z1598,Z1598⟩,(R u45 Z2335 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z194,Z3296,Z194,Z194⟩,⟨(R u85 Z1104 85),(R Z4904 u76 76),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u109 Z1911 109),Z5644,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2555 113)⟩,⟨⟨Z340,Z3559,Z340,Z340⟩,⟨(R (R Z1338 u74 74) u89 89),(R Z5042 u76 76),(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨Z2046,Z5785,Z2046,Z2046⟩,Z2821⟩,⟨⟨Z564,Z3822,Z564,Z564⟩,⟨Z1543,Z5273,Z1543,Z1543⟩,Z2247,Z2987⟩,⟨⟨Z788,(R Z4777 u106 106),Z788,Z788⟩,⟨Z1635,Z5459,Z1635,Z1635⟩,(R u109 Z2411 109),Z3200⟩⟩,⟨⟨⟨Z261,Z3316,Z261,Z261⟩,⟨Z1129,(R Z4943 u76 76),Z1129,Z1129⟩,⟨Z1961,Z5703,Z1961,Z1961⟩,(R u113 Z2712 113)⟩,⟨⟨Z363,Z3614,Z363,Z363⟩,⟨(R u84 Z1425 84),Z5125,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2062,Z5816,Z2062,Z2062⟩,Z2848⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨Z1563,Z5308,Z1563,Z1563⟩,Z2264,(R u123 Z3044 123)⟩,⟨⟨Z817,Z4809,Z817,Z817⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2456,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3267,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1007 84),Z4858,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5577,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z2484⟩,⟨⟨Z294,Z3384,Z294,Z294⟩,⟨(R u84 Z1214 84),(R (R Z4995 u76 76) u106 106),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2006,(R Z5736 u106 106),Z2006,Z2006⟩,Z2763⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3699,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1508,Z5213,Z1508,Z1508⟩,⟨(R u45 Z2084 45),(R Z5851 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2889⟩,⟨⟨Z724,Z4251,Z724,Z724⟩,⟨Z1586,(R Z5366 u106 106),Z1586,Z1586⟩,(R u109 Z2318 109),Z3091⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3283,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1053 85),(R Z4883 u106 106),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u99 Z1850 99),Z5628,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2508 113)⟩,⟨⟨Z322,Z3428,Z322,Z322⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),(R Z5026 u76 76),(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨Z2034,Z5759,Z2034,Z2034⟩,Z2795⟩,⟨⟨(R Z534 u9 9),Z3764,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1527,Z5258,Z1527,Z1527⟩,⟨(R u123 (R u99 Z2223 99) 123),Z5881,(R u123 (R u99 Z2223 99) 123),(R u123 (R u99 Z2223 99) 123)⟩,Z2962⟩,⟨⟨Z774,Z4759,Z774,Z774⟩,⟨Z1603,Z5411,Z1603,Z1603⟩,(R u109 Z2363 109),Z3173⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3301,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1109 85),(R Z4915 u76 76),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1928,Z5650,Z1928,Z1928⟩,(R u49 Z2576 49)⟩,⟨⟨Z346,Z3598,Z346,Z346⟩,⟨(R u25 Z1344 25),(R Z5050 u76 76),(R u25 Z1344 25),(R u25 Z1344 25)⟩,⟨Z2050,(R Z5797 u106 106),Z2050,Z2050⟩,Z2828⟩,⟨⟨(R u10 Z578 10),Z3826,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1549,Z5281,Z1549,Z1549⟩,Z2251,(R Z2995 u106 106)⟩,⟨⟨Z795,Z4782,Z795,Z795⟩,⟨Z1644,(R Z5466 u106 106),Z1644,Z1644⟩,(R u109 Z2421 109),Z3204⟩⟩,⟨⟨⟨Z268,Z3320,Z268,Z268⟩,⟨(R u85 Z1159 85),(R Z4958 u76 76),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1966,Z5713,Z1966,Z1966⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z382,Z3633,Z382,Z382⟩,⟨(R u84 Z1438 84),Z5144,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2066,Z5824,Z2066,Z2066⟩,Z2864⟩,⟨⟨Z685,Z3875,Z685,Z685⟩,⟨Z1567,Z5318,Z1567,Z1567⟩,Z2268,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R Z824 u76 76),Z4818,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1734,Z5500,Z1734,Z1734⟩,Z2461,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3271,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u84 Z1011 84),Z4867,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5594,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,(R u49 Z2490 49)⟩,⟨⟨Z298,Z3390,Z298,Z298⟩,⟨(R u84 Z1221 84),(R Z5006 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2013,Z5745,Z2013,Z2013⟩,Z2773⟩,⟨⟨(R u10 Z478 10),Z3726,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1513,Z5217,Z1513,Z1513⟩,⟨(R (R Z2133 u97 97) u106 106),Z5863,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2893⟩,⟨⟨Z741,(R Z4659 u106 106),Z741,Z741⟩,⟨Z1590,Z5370,Z1590,Z1590⟩,(R u109 Z2323 109),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3287,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4896,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1855,(R Z5634 u106 106),Z1855,Z1855⟩,(R u49 Z2527 49)⟩,⟨⟨Z326,Z3471,Z326,Z326⟩,⟨(R u25 (R u10 Z1298 10) 25),(R Z5032 u76 76),(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨Z2038,(R Z5771 u106 106),Z2038,Z2038⟩,Z2808⟩,⟨⟨Z550,Z3811,Z550,Z550⟩,⟨Z1532,Z5263,Z1532,Z1532⟩,⟨(R u99 Z2230 99),Z5886,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2968⟩,⟨⟨Z778,Z4765,Z778,Z778⟩,⟨Z1609,Z5417,Z1609,Z1609⟩,(R u45 Z2384 45),Z3183⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3307,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1116,(R Z4924 u76 76),Z1116,Z1116⟩,⟨Z1941,Z5667,Z1941,Z1941⟩,(R u20 Z2648 20)⟩,⟨⟨Z350,Z3603,Z350,Z350⟩,⟨(R u123 Z1377 123),Z5062,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2054,Z5803,Z2054,Z2054⟩,(R Z2835 u115 115)⟩,⟨⟨(R u109 Z653 109),Z3843,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,Z2255,(R u123 Z3026 123)⟩,⟨⟨Z801,Z4791,Z801,Z801⟩,⟨Z1651,Z5479,Z1651,Z1651⟩,Z2433,Z3208⟩⟩,⟨⟨⟨Z272,Z3324,Z272,Z272⟩,⟨(R u85 Z1167 85),(R Z4965 u76 76),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,Z2748⟩,⟨⟨Z389,Z3641,Z389,Z389⟩,⟨(R u85 Z1475 85),(R Z5158 u106 106),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2070,Z5830,Z2070,Z2070⟩,Z2868⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨Z1572,Z5325,Z1572,Z1572⟩,Z2285,(R Z3077 u59 59)⟩,⟨⟨(R Z828 u76 76),Z4826,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1750,Z5505,Z1750,Z1750⟩,Z2471,(R u123 Z3243 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u123 Z3254 123),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z968 84),Z4849,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1761 u97 97),Z5521,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2477⟩,⟨⟨Z285,Z3372,Z285,Z285⟩,⟨Z1173,(R (R Z4984 u76 76) u106 106),Z1173,Z1173⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,Z2755⟩,⟨⟨Z401,Z3689,Z401,Z401⟩,⟨(R u85 Z1487 85),Z5188,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2075,Z5836,Z2075,Z2075⟩,Z2875⟩,⟨⟨Z717,Z3888,Z717,Z717⟩,⟨Z1578,Z5348,Z1578,Z1578⟩,(R (R Z2294 u76 76) u106 106),(R u123 Z3082 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z4873,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1840 u35 35),(R Z5618 u106 106),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u49 Z2496 49)⟩,⟨⟨Z304,Z3417,Z304,Z304⟩,⟨(R u25 Z1236 25),(R Z5013 u76 76),(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨(R u99 Z2021 99),Z5751,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2781⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z3737,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨Z1520,Z5238,Z1520,Z1520⟩,⟨(R u10 Z2156 10),Z5870,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u113 Z2924 113)⟩,⟨⟨Z756,(R Z4745 u76 76),Z756,Z756⟩,⟨Z1595,Z5385,Z1595,Z1595⟩,Z2329,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3293,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1091,Z4901,Z1091,Z1091⟩,⟨(R u109 Z1899 109),Z5641,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2551 113)⟩,⟨⟨Z334,Z3553,Z334,Z334⟩,⟨Z1332,(R (R Z5039 u76 76) u106 106),Z1332,Z1332⟩,⟨Z2043,Z5781,Z2043,Z2043⟩,Z2813⟩,⟨⟨(R Z561 u76 76),Z3818,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1539,Z5268,Z1539,Z1539⟩,Z2243,Z2976⟩,⟨⟨Z784,Z4771,Z784,Z784⟩,⟨Z1630,Z5449,Z1630,Z1630⟩,(R u45 Z2398 45),Z3195⟩⟩,⟨⟨⟨Z255,Z3313,Z255,Z255⟩,⟨Z1121,(R Z4932 u76 76),Z1121,Z1121⟩,⟨Z1956,Z5683,Z1956,Z1956⟩,(R u84 Z2674 84)⟩,⟨⟨Z357,Z3610,Z357,Z357⟩,⟨(R u20 Z1402 20),Z5101,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2059,Z5812,Z2059,Z2059⟩,Z2840⟩,⟨⟨(R u109 Z663 109),Z3854,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,Z2261,(R u123 Z3037 123)⟩,⟨⟨Z811,Z4804,Z811,Z811⟩,⟨Z1657,Z5487,Z1657,Z1657⟩,Z2453,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1002 20),Z4854,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u99 Z1798 99),Z5562,(R u99 Z1798 99),(R u99 Z1798 99)⟩,Z2481⟩,⟨⟨Z289,Z3378,Z289,Z289⟩,⟨(R u20 Z1201 20),(R Z4988 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1998 u35 35),(R Z5732 u106 106),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2759⟩,⟨⟨Z405,Z3694,Z405,Z405⟩,⟨Z1501,Z5210,Z1501,Z1501⟩,⟨Z2080,(R Z5848 u106 106),Z2080,Z2080⟩,Z2886⟩,⟨⟨Z721,Z3892,Z721,Z721⟩,⟨Z1583,Z5363,Z1583,Z1583⟩,(R u109 Z2315 109),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3280,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1021 84),Z4879,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1847 99),Z5623,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u49 Z2502 49)⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z5023 u76 76),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2031,Z5756,Z2031,Z2031⟩,Z2785⟩,⟨⟨Z522,Z3760,Z522,Z522⟩,⟨Z1524,Z5243,Z1524,Z1524⟩,⟨(R Z2212 u59 59),Z5876,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z2946⟩,⟨⟨Z771,(R Z4750 u76 76),Z771,Z771⟩,⟨Z1599,Z5395,Z1599,Z1599⟩,(R u109 Z2357 109),Z3158⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3297,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1105 85),(R Z4905 u76 76),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u109 Z1912 109),Z5647,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2556 113)⟩,⟨⟨Z341,Z3560,Z341,Z341⟩,⟨(R (R Z1339 u74 74) u89 89),(R Z5043 u76 76),(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2047,Z5792,Z2047,Z2047⟩,Z2822⟩,⟨⟨(R u10 Z566 10),Z3823,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1545,Z5276,Z1545,Z1545⟩,Z2248,Z2990⟩,⟨⟨Z790,Z4779,Z790,Z790⟩,⟨Z1636,Z5460,Z1636,Z1636⟩,(R u109 Z2412 109),Z3201⟩⟩,⟨⟨⟨Z262,Z3317,Z262,Z262⟩,⟨Z1149,(R Z4946 u76 76),Z1149,Z1149⟩,⟨Z1962,Z5704,Z1962,Z1962⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z368,Z3619,Z368,Z368⟩,⟨(R u84 Z1429 84),Z5127,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2063,(R Z5817 u106 106),Z2063,Z2063⟩,Z2854⟩,⟨⟨(R u10 Z676 10),Z3866,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1564,Z5309,Z1564,Z1564⟩,Z2265,(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨Z818,Z4810,Z818,Z818⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,Z2457,(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3268,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z4859,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5578,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2485⟩,⟨⟨Z295,Z3385,Z295,Z295⟩,⟨(R u84 Z1215 84),(R Z4997 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z2008 99),(R Z5737 u106 106),(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2769⟩,⟨⟨(R u10 Z471 10),Z3716,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1509,Z5214,Z1509,Z1509⟩,⟨(R Z2107 u9 9),Z5853,(R Z2107 u9 9),(R Z2107 u9 9)⟩,Z2890⟩,⟨⟨Z729,Z4271,Z729,Z729⟩,⟨Z1587,Z5367,Z1587,Z1587⟩,(R u109 Z2319 109),Z3094⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3284,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1058 85),(R Z4885 u106 106),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u99 Z1851 99),Z5629,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z323,Z3439,Z323,Z323⟩,⟨Z1288,(R (R Z5029 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2035,Z5760,Z2035,Z2035⟩,Z2796⟩,⟨⟨(R Z535 u9 9),Z3767,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1528,Z5259,Z1528,Z1528⟩,⟨(R u99 Z2224 99),Z5882,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2963⟩,⟨⟨Z775,(R Z4761 u106 106),Z775,Z775⟩,⟨Z1604,Z5413,Z1604,Z1604⟩,(R u109 Z2364 109),Z3176⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3302,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1110 85),(R Z4916 u76 76),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,(R u49 Z2588 49)⟩,⟨⟨Z347,Z3599,Z347,Z347⟩,⟨(R u25 Z1353 25),(R Z5051 u76 76),(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2051,(R Z5798 u106 106),Z2051,Z2051⟩,Z2829⟩,⟨⟨Z590,Z3829,Z590,Z590⟩,⟨Z1550,Z5282,Z1550,Z1550⟩,Z2252,(R Z2996 u106 106)⟩,⟨⟨Z797,Z4784,Z797,Z797⟩,⟨Z1646,Z5469,Z1646,Z1646⟩,(R u109 Z2422 109),Z3205⟩⟩,⟨⟨⟨Z269,Z3321,Z269,Z269⟩,⟨Z1164,(R Z4961 u76 76),Z1164,Z1164⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z383,Z3635,Z383,Z383⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨Z2067,Z5825,Z2067,Z2067⟩,Z2865⟩,⟨⟨(R u10 Z688 10),Z3876,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1569,Z5319,Z1569,Z1569⟩,Z2273,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨(R Z825 u76 76),Z4821,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1735,Z5502,Z1735,Z1735⟩,Z2466,(R u123 Z3238 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3272,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z4868,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1818,(R Z5601 u106 106),Z1818,Z1818⟩,(R u49 Z2491 49)⟩,⟨⟨Z299,Z3395,Z299,Z299⟩,⟨(R u84 Z1225 84),(R Z5007 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2015 99),Z5746,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2774⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3727,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨Z1514,Z5218,Z1514,Z1514⟩,⟨(R u10 Z2140 10),Z5864,(R u10 Z2140 10),(R u10 Z2140 10)⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z751,(R Z4733 u76 76),Z751,Z751⟩,⟨Z1591,Z5371,Z1591,Z1591⟩,(R u109 Z2325 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3288,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4897,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1861,(R Z5635 u106 106),Z1861,Z1861⟩,(R u49 Z2528 49)⟩,⟨⟨Z330,Z3472,Z330,Z330⟩,⟨(R u10 Z1300 10),(R Z5035 u76 76),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2039,(R Z5772 u106 106),Z2039,Z2039⟩,Z2809⟩,⟨⟨Z551,Z3813,Z551,Z551⟩,⟨Z1533,Z5264,Z1533,Z1533⟩,⟨(R u123 (R u99 Z2232 99) 123),Z5887,(R u123 (R u99 Z2232 99) 123),(R u123 (R u99 Z2232 99) 123)⟩,Z2969⟩,⟨⟨Z779,Z4766,Z779,Z779⟩,⟨Z1610,(R Z5424 u106 106),Z1610,Z1610⟩,(R u45 Z2385 45),Z3185⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3308,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1117,(R Z4928 u76 76),Z1117,Z1117⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,(R u84 Z2667 84)⟩,⟨⟨Z351,Z3604,Z351,Z351⟩,⟨(R u123 Z1385 123),Z5077,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2055,Z5807,Z2055,Z2055⟩,(R Z2836 u115 115)⟩,⟨⟨(R u109 Z654 109),Z3845,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1556,Z5288,Z1556,Z1556⟩,Z2257,(R u123 Z3028 123)⟩,⟨⟨Z802,Z4795,Z802,Z802⟩,⟨Z1653,Z5480,Z1653,Z1653⟩,Z2435,Z3209⟩⟩,⟨⟨⟨Z273,Z3325,Z273,Z273⟩,⟨(R u85 Z1168 85),(R (R Z4972 u76 76) u106 106),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1971,Z5722,Z1971,Z1971⟩,Z2749⟩,⟨⟨Z393,Z3654,Z393,Z393⟩,⟨Z1476,Z5161,Z1476,Z1476⟩,⟨Z2071,Z5831,Z2071,Z2071⟩,Z2869⟩,⟨⟨Z705,Z3882,Z705,Z705⟩,⟨Z1573,Z5326,Z1573,Z1573⟩,(R (R Z2290 u76 76) u106 106),Z3078⟩,⟨⟨(R Z829 u76 76),Z4832,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1751,Z5507,Z1751,Z1751⟩,Z2472,(R u123 Z3244 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u123 Z3255 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z970 84),Z4850,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5556,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2478⟩,⟨⟨Z286,Z3373,Z286,Z286⟩,⟨Z1175,(R Z4985 u76 76),Z1175,Z1175⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,Z2756⟩,⟨⟨Z402,Z3690,Z402,Z402⟩,⟨(R u85 Z1488 85),Z5189,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2077,(R Z5839 u106 106),Z2077,Z2077⟩,Z2876⟩,⟨⟨(R Z718 u74 74),Z3889,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1579,Z5352,Z1579,Z1579⟩,(R u45 Z2297 45),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3277,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),Z4875,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1843 u35 35),Z5619,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u49 Z2497 49)⟩,⟨⟨Z308,Z3418,Z308,Z308⟩,⟨(R u25 Z1242 25),(R Z5017 u76 76),(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨(R u99 Z2022 99),Z5752,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2782⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨Z1521,(R Z5240 u106 106),Z1521,Z1521⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,(R u113 Z2927 113)⟩,⟨⟨Z758,(R Z4746 u76 76),Z758,Z758⟩,⟨Z1596,Z5386,Z1596,Z1596⟩,(R u45 Z2330 45),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3294,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1094,Z4902,Z1094,Z1094⟩,⟨(R u109 Z1905 109),Z5642,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2553 113)⟩,⟨⟨Z335,Z3555,Z335,Z335⟩,⟨(R (R Z1335 u74 74) u89 89),(R (R Z5040 u76 76) u106 106),(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2044,Z5782,Z2044,Z2044⟩,Z2815⟩,⟨⟨(R Z562 u76 76),Z3820,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1541,(R Z5270 u106 106),Z1541,Z1541⟩,Z2245,Z2983⟩,⟨⟨Z785,Z4773,Z785,Z785⟩,⟨Z1631,Z5451,Z1631,Z1631⟩,(R u109 Z2409 109),Z3197⟩⟩,⟨⟨⟨Z257,Z3314,Z257,Z257⟩,⟨Z1122,(R Z4933 u76 76),Z1122,Z1122⟩,⟨Z1957,Z5698,Z1957,Z1957⟩,(R u49 Z2682 49)⟩,⟨⟨Z360,Z3612,Z360,Z360⟩,⟨(R u20 Z1414 20),(R Z5120 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2060,Z5813,Z2060,Z2060⟩,Z2842⟩,⟨⟨(R u109 Z664 109),Z3858,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1561,Z5304,Z1561,Z1561⟩,Z2262,(R u123 Z3038 123)⟩,⟨⟨Z812,Z4805,Z812,Z812⟩,⟨Z1658,(R Z5489 u106 106),Z1658,Z1658⟩,Z2454,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3265,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),Z4855,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u99 Z1800 99),(R Z5567 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2482⟩,⟨⟨Z291,Z3380,Z291,Z291⟩,⟨(R u84 Z1209 84),(R Z4989 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2001,(R Z5733 u106 106),Z2001,Z2001⟩,Z2760⟩,⟨⟨(R u65 Z443 65),Z3696,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1502,Z5211,Z1502,Z1502⟩,⟨Z2081,(R Z5849 u106 106),Z2081,Z2081⟩,Z2887⟩,⟨⟨(R Z722 u74 74),Z4015,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1584,Z5364,Z1584,Z1584⟩,(R u109 Z2316 109),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3281,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1022 84),Z4881,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1848 99),Z5624,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z320,Z3425,Z320,Z320⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),(R Z5024 u76 76),(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,Z2786⟩,⟨⟨Z531,Z3761,Z531,Z531⟩,⟨Z1525,Z5245,Z1525,Z1525⟩,⟨(R u99 Z2217 99),Z5877,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2958⟩,⟨⟨Z772,Z4751,Z772,Z772⟩,⟨Z1601,Z5408,Z1601,Z1601⟩,(R u109 Z2358 109),Z3169⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3298,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1106 85),(R Z4907 u76 76),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1920 u97 97),Z5648,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z343,Z3561,Z343,Z343⟩,⟨(R Z1340 u74 74),(R Z5045 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2048,Z5793,Z2048,Z2048⟩,Z2823⟩,⟨⟨(R u10 Z569 10),Z3824,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1547,Z5279,Z1547,Z1547⟩,Z2249,(R Z2993 u106 106)⟩,⟨⟨Z793,Z4780,Z793,Z793⟩,⟨Z1640,Z5462,Z1640,Z1640⟩,(R u109 Z2419 109),Z3202⟩⟩,⟨⟨⟨Z263,Z3318,Z263,Z263⟩,⟨(R u85 Z1157 85),(R Z4947 u76 76),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,(R u113 Z2718 113)⟩,⟨⟨Z379,Z3620,Z379,Z379⟩,⟨(R u84 Z1431 84),Z5140,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2064,(R Z5819 u106 106),Z2064,Z2064⟩,Z2861⟩,⟨⟨(R u10 Z682 10),Z3868,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1565,Z5311,Z1565,Z1565⟩,Z2266,(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨Z819,Z4811,Z819,Z819⟩,⟨Z1723,Z5495,Z1723,Z1723⟩,Z2459,(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3269,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1009 84),Z4863,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5583,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,Z2486⟩,⟨⟨Z296,Z3386,Z296,Z296⟩,⟨(R u84 Z1219 84),(R Z4998 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2009 99),Z5743,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2771⟩,⟨⟨(R u10 Z472 10),Z3722,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1511,(R Z5215 u106 106),Z1511,Z1511⟩,⟨(R u109 Z2122 109),Z5854,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2891⟩,⟨⟨Z730,Z4319,Z730,Z730⟩,⟨Z1588,Z5368,Z1588,Z1588⟩,(R u109 Z2320 109),Z3104⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3285,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1063 85),Z4894,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R u99 Z1852 99),(R Z5632 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z324,Z3469,Z324,Z324⟩,⟨(R u25 (R u10 Z1294 10) 25),(R Z5030 u76 76),(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨Z2036,(R Z5761 u106 106),Z2036,Z2036⟩,Z2805⟩,⟨⟨(R Z536 u9 9),Z3773,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1529,Z5260,Z1529,Z1529⟩,⟨(R u123 Z2225 123),Z5884,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z2965⟩,⟨⟨Z776,Z4763,Z776,Z776⟩,⟨Z1605,Z5414,Z1605,Z1605⟩,(R u109 Z2365 109),Z3179⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3303,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1111 85),(R Z4917 u76 76),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1937,Z5659,Z1937,Z1937⟩,(R u20 Z2646 20)⟩,⟨⟨Z348,Z3601,Z348,Z348⟩,⟨(R u25 Z1355 25),(R Z5052 u76 76),(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨Z2052,(R Z5799 u106 106),Z2052,Z2052⟩,Z2833⟩,⟨⟨(R u109 Z648 109),Z3830,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1552,Z5283,Z1552,Z1552⟩,Z2253,(R Z2997 u106 106)⟩,⟨⟨Z799,Z4788,Z799,Z799⟩,⟨Z1647,Z5472,Z1647,Z1647⟩,(R u109 Z2423 109),Z3206⟩⟩,⟨⟨⟨Z270,Z3322,Z270,Z270⟩,⟨Z1165,(R Z4962 u76 76),Z1165,Z1165⟩,⟨Z1968,Z5717,Z1968,Z1968⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z387,Z3637,Z387,Z387⟩,⟨(R u25 Z1448 25),Z5147,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2068,Z5828,Z2068,Z2068⟩,Z2866⟩,⟨⟨(R u10 Z690 10),Z3878,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1570,Z5322,Z1570,Z1570⟩,Z2274,Z3052⟩,⟨⟨(R Z826 u76 76),Z4822,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1736,Z5503,Z1736,Z1736⟩,Z2467,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3273,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u84 Z1013 84),(R Z4869 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1829,Z5602,Z1829,Z1829⟩,(R u49 Z2492 49)⟩,⟨⟨Z300,Z3412,Z300,Z300⟩,⟨(R u84 Z1226 84),(R Z5010 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u99 Z2016 99),Z5748,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2776⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z3729,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1515,Z5219,Z1515,Z1515⟩,⟨Z2150,Z5865,Z2150,Z2150⟩,(R u49 (R u25 Z2911 25) 49)⟩,⟨⟨Z752,(R Z4742 u76 76),Z752,Z752⟩,⟨Z1592,Z5372,Z1592,Z1592⟩,(R u109 Z2326 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3290,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4898,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1870,Z5638,Z1870,Z1870⟩,(R u49 Z2530 49)⟩,⟨⟨Z331,Z3473,Z331,Z331⟩,⟨(R u10 Z1305 10),(R (R Z5036 u76 76) u106 106),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2040,Z5775,Z2040,Z2040⟩,Z2810⟩,⟨⟨Z555,Z3814,Z555,Z555⟩,⟨Z1535,Z5265,Z1535,Z1535⟩,⟨(R u123 Z2234 123),Z5888,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z2970⟩,⟨⟨Z780,Z4767,Z780,Z780⟩,⟨Z1616,Z5437,Z1616,Z1616⟩,(R u45 Z2386 45),Z3189⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3309,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1118,(R Z4929 u76 76),Z1118,Z1118⟩,⟨Z1949,Z5676,Z1949,Z1949⟩,(R u84 Z2670 84)⟩,⟨⟨Z352,Z3606,Z352,Z352⟩,⟨(R u123 Z1386 123),Z5079,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2056,Z5808,Z2056,Z2056⟩,Z2837⟩,⟨⟨(R u109 Z657 109),Z3847,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1557,Z5289,Z1557,Z1557⟩,Z2258,(R u123 Z3031 123)⟩,⟨⟨Z805,Z4797,Z805,Z805⟩,⟨Z1654,(R Z5481 u106 106),Z1654,Z1654⟩,Z2440,Z3210⟩⟩,⟨⟨⟨Z277,Z3326,Z277,Z277⟩,⟨(R u85 Z1169 85),(R Z4973 u76 76),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1972,Z5723,Z1972,Z1972⟩,Z2750⟩,⟨⟨Z394,Z3671,Z394,Z394⟩,⟨Z1477,Z5164,Z1477,Z1477⟩,⟨Z2072,Z5832,Z2072,Z2072⟩,Z2870⟩,⟨⟨Z711,Z3885,Z711,Z711⟩,⟨Z1574,Z5329,Z1574,Z1574⟩,(R (R Z2291 u76 76) u106 106),(R u123 Z3079 123)⟩,⟨⟨(R u84 Z920 84),Z4836,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1754,Z5508,Z1754,Z1754⟩,Z2473,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529234 ok529234)
