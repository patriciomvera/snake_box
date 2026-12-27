import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s529996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975031351) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 3227975) (lf 1515687) (lf 1515687)) (node (lf 106115691421881) (lf 864777994168942616) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826971) (lf 9371810780636921724982) (lf 1826971) (lf 1826971))) (node (node (lf 43432789811215) (lf 70926889558125) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745452175) (lf 3506553) (lf 11745452175) (lf 11745452175)) (node (lf 44535120453701) (lf 7896107269240841109532) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441441) (lf 9150485886046581620800) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5838921735) (lf 70926889525313) (lf 5838921735) (lf 5838921735)) (node (lf 16711622839) (lf 900822190994817082) (lf 16711622839) (lf 16711622839)) (node (lf 14966972615) (lf 8855401012569777553438) (lf 14966972615) (lf 14966972615)) (node (lf 16712016101) (lf 9372062992111659581512) (lf 16712016101) (lf 16712016101))) (node (node (lf 53328528793625) (lf 3490065) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 6420241635954756255760) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 5973401671) (lf 7600923345159537033262) (lf 5973401671) (lf 5973401671)) (node (lf 1144046262452797614) (lf 9372026976508780085344) (lf 1144046262452797614) (lf 1144046262452797614)))) (node (node (node (lf 4630585349) (lf 135805995245751) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 3424599) (lf 58827026571307) (lf 58827026571307)) (node (lf 9445602264933595545760) (lf 1008906378532012056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14832738461) (lf 1008906378532257846) (lf 14832738461) (lf 14832738461))) (node (node (lf 113811198713999) (lf 141304224522429) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 783715955024183312) (lf 16174686383) (lf 16174686383)) (node (lf 128107132035269) (lf 7527055295275178770462) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892581) (lf 963875879145603136) (lf 1892581) (lf 1892581))) (node (node (lf 10671579275) (lf 141304358969537) (lf 10671579275) (lf 10671579275)) (node (lf 103916399583387) (lf 927851487487967304) (lf 103916399583387) (lf 103916399583387)) (node (lf 53331750395977) (lf 7600842279266732589100) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 8855446073854818779212) (lf 1941613) (lf 1941613))) (node (node (lf 87046201075363972919787536) (lf 3178785) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216705583) (lf 8264961079325340647440) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108007568553951430) (lf 8855364992568851546158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175177905) (lf 1933420) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4899020805) (lf 113643749955257345633878072) (lf 4899020805) (lf 4899020805)) (node (lf 59926672416811) (lf 3260771) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115943860034904130) (lf 1008919572671741976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 9372062982216054931510) (lf 14967038111) (lf 14967038111))) (node (node (lf 44533509398543) (lf 14093889002893308837950) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852236853) (lf 900827138461597726) (lf 7852236853) (lf 7852236853)) (node (lf 13893197963) (lf 9150404802561591132190) (lf 13893197963) (lf 13893197963)) (node (lf 7315693637) (lf 9372081002112122585152) (lf 7315693637) (lf 7315693637))) (node (node (lf 14832378013) (lf 9482770506746634698944) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860077) (lf 1008923975214694486) (lf 68723570860077) (lf 68723570860077)) (node (lf 114912858317001) (lf 8265006130714777223212) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091621) (lf 8855446074954330406990) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1008911880453062800) (lf 3359023) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691372719) (lf 7527172381168909221904) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287234073) (lf 9298276001523035996206) (lf 53332287234073) (lf 53332287234073)) (lf 16577880275))) (node (node (node (lf 11476885643) (lf 9445854497302812229816) (lf 11476885643) (lf 11476885643)) (node (lf 15906218149) (lf 3178869) (lf 15906218149) (lf 15906218149)) (node (lf 98531217785703672605851654) (lf 7084333436405832597532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095537184) (lf 7896134307331279798330) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 14027202705) (lf 9445881521099733975230) (lf 14027202705) (lf 14027202705)) (node (lf 7986470967) (lf 927848737299611694) (lf 7986470967) (lf 7986470967)) (node (lf 15906480325) (lf 7527172388865490616350) (lf 15906480325) (lf 15906480325)) (node (lf 7986798631) (lf 1080973869248577608) (lf 7986798631) (lf 7986798631))) (node (node (lf 122608365609119) (lf 3391749) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 5829873768000938803216) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709085524113) (lf 9298167914032467279916) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175161551) (lf 1117015860944044116) (lf 16175161551) (lf 16175161551))) (node (node (lf 12282290311) (lf 3326271) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588751548590) (lf 8855401004873196158992) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 136354476007624) (lf 9150548929844295155764) (lf 136354476007624) (lf 136354476007624)) (lf 136905641320629)))) (node (node (node (node (lf 548875) (lf 113038991888536552793096246) (lf 548875) (lf 548875)) (node (lf 1515685) (lf 3424585) (lf 1515685) (lf 1515685)) (node (lf 106115691389089) (lf 864785690750451736) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056395) (lf 7896125297933001785398) (lf 2056395) (lf 2056395))) (node (node (lf 81605370651179753903570950) (lf 68727329366077) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819226767) (lf 3416479) (lf 12819226767) (lf 12819226767)) (node (lf 99135754527527676485877768) (lf 963856087936303132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445746397716005191840) (lf 8265060184905422045248) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1252047979033067526) (lf 70926620958785) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 1116998273120780468) (lf 1080966176089964602) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8191291231262545068174) (lf 8855446048566051340318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712016073) (lf 9150512914241415659596) (lf 16712016073) (lf 16712016073))) (node (node (lf 53328528777241) (lf 3227927) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244535) (lf 7084333429808762830864) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144042963649282222) (lf 9298276037806919712880) (lf 1144042963649282222) (lf 1144042963649282222)))) (node (node (node (lf 122887) (lf 9372063017957968232630) (lf 122887) (lf 122887)) (node (lf 10994736874783114616842) (lf 3277145) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 565315) (lf 1008908577555300376) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 8855401025763917086774) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911367) (lf 139104127525053) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 1008895936393117712) (lf 12953460881) (lf 12953460881)) (node (lf 128107668971721) (lf 8855220868584682405918) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876131) (lf 9150548936441364922432) (lf 1876131) (lf 1876131))) (node (node (lf 6862900449933387776138) (lf 141304224751857) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844155546) (lf 1117002671837872200) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53331750395921) (lf 7084360466799689891884) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930637) (lf 9150666036628746534988) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 106113677910161) (lf 3162407) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 7379535378184181071888) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426882133) (lf 963865983540953134) (lf 66526426882133) (lf 66526426882133)) (lf 17248952497))) (node (node (node (lf 13490004103) (lf 136905775554745) (lf 13490004103) (lf 13490004103)) (node (lf 103915728511147) (lf 3457383) (lf 103915728511147) (lf 103915728511147)) (node (lf 1026932878649893058) (lf 131948912214040) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9371954918370892693662) (lf 864793388674187322) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10805715087) (lf 141304358985919) (lf 10805715087) (lf 10805715087)) (node (lf 134702859493557) (lf 1080953531370700830) (lf 134702859493557) (lf 134702859493557)) (node (lf 12249052440094493458500) (lf 7527109338470707314718) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638241477) (lf 8265060189303468556360) (lf 15638241477) (lf 15638241477))) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311901) (lf 1117010366271782998) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709085573321) (lf 9371810775139363586092) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091565) (lf 9150666037728258162766) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020201989) (lf 3227955) (lf 3020201989) (lf 3020201989)) (node (lf 140200686117039) (lf 7600977371862391160848) (lf 140200686117039) (lf 140200686117039)) (node (lf 103971162662587912732344344) (lf 819754093865517108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68727597867093))) (node (node (node (lf 11611119761) (lf 8523849851) (lf 11611119761) (lf 11611119761)) (node (lf 34637770743823) (lf 3309941) (lf 34637770743823) (lf 34637770743823)) (node (lf 127007486189767) (lf 9297969746852769595420) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345490649) (lf 8265105217603160948794) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1728659) (lf 70927023841377) (lf 1728659) (lf 1728659)) (node (lf 135252682408119) (lf 900827139937992756) (lf 135252682408119) (lf 135252682408119)) (node (lf 44535523106831) (lf 7600977379558972555294) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577798375) (lf 8855401035659521736776) (lf 16577798375) (lf 16577798375))) (node (node (lf 999887088878043278) (lf 3482023) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 139100906021037) (lf 6715326490739862650896) (lf 139100906021037) (lf 139100906021037)) (node (lf 8855378520966094717072) (lf 7527091332868290822190) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175128751) (lf 8855446079352376918102) (lf 16175128751) (lf 16175128751))) (node (node (lf 466983) (lf 3473729) (lf 466983) (lf 466983)) (node (lf 9371806279240076607646) (lf 9150593946049359642640) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761883) (lf 7896044233139708969014) (lf 761883) (lf 761883)) (lf 139104664461493)))) (node (node (node (node (lf 1335431) (lf 136905775538391) (lf 1335431) (lf 1335431)) (node (lf 1450121) (lf 3490127) (lf 1450121) (lf 1450121)) (node (lf 141300197744801) (lf 1080959575597105176) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321749) (lf 9298077847537477845046) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370723245044522893318) (lf 139105067245805) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703087) (lf 3506559) (lf 7583703087) (lf 7583703087)) (node (lf 128106595147973) (lf 9372026939125384740892) (lf 128106595147973) (lf 128106595147973)) (node (lf 843877) (lf 9371864829330008408128) (lf 843877) (lf 843877))) (node (node (lf 5973155865) (lf 116061638510497148659564608) (lf 5973155865) (lf 5973155865)) (node (lf 4094124075) (lf 918841539252813888) (lf 4094124075) (lf 4094124075)) (node (lf 62127843434573) (lf 9150666011339979096094) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941739) (lf 1080976068271833164) (lf 1941739) (lf 1941739))) (node (node (lf 35736342700049) (lf 3424537) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 9150368766067990708240) (lf 35738356211759) (lf 35738356211759)) (node (lf 135804250415303) (lf 7896107279136445759534) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722499121) (lf 1310752) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13355786375) (lf 2039929) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 3440993) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 1135012667535654936) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 8855446061760190873654) (lf 8523604047) (lf 8523604047))) (node (node (lf 6420178585566483398790) (lf 9445872513899808129212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873589) (lf 100066497314840) (lf 3959873589) (lf 3959873589)) (node (lf 8560226109437932765320) (lf 6862999530218191224862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 9150593972437638709312) (lf 1990891) (lf 1990891))) (node (node (lf 1279072873855819802) (lf 141304224555201) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1126003273486385306) (lf 1144026466477916236) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 62127843385361) (lf 7084387488397454164012) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630956) (lf 9372062994310682837068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 123705863938193) (lf 3506473) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856891422) (lf 8855274904083629555728) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 66526426882121) (lf 9150548926545760272430) (lf 66526426882121) (lf 66526426882121)) (lf 1990771))) (node (node (node (lf 2885804043) (lf 136905775456473) (lf 2885804043) (lf 2885804043)) (node (lf 12684992683) (lf 3260781) (lf 12684992683) (lf 12684992683)) (node (lf 125358017388738) (lf 1144031961552699416) (lf 125358017388738) (lf 125358017388738)) (node (lf 53332555800657) (lf 9298023806540972556346) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 114908697059465) (lf 17249067199) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443154597) (lf 864785690951942188) (lf 16443154597) (lf 16443154597)) (node (lf 15906480331) (lf 7600923336363444011038) (lf 15906480331) (lf 15906480331)) (node (lf 16443547845) (lf 9371864833728054919240) (lf 16443547845) (lf 16443547845))) (node (node (lf 34636831121423) (lf 3252619) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714830349899919687708) (lf 1117015863829921888) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 132505178595473) (lf 918828887621337132) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127393965) (lf 9372062995410194464846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15369412773) (lf 3424565) (lf 15369412773) (lf 15369412773)) (node (lf 140200551866551) (lf 9150503874056812068880) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622509769) (lf 9150449850652492824628) (lf 123709622509769) (lf 123709622509769)) (lf 68727329300565))) (node (node (node (lf 94568470151306) (lf 16980599019) (lf 94568470151306) (lf 94568470151306)) (node (lf 11879702699) (lf 3228023) (lf 11879702699) (lf 11879702699)) (node (lf 127008023109831) (lf 7600923335263932383260) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345490593) (lf 9298167921729048674362) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1474706) (lf 70927023808577) (lf 1474706) (lf 1474706)) (node (lf 4362543159) (lf 900819991971561526) (lf 4362543159) (lf 4362543159)) (node (lf 114912858300559) (lf 9371864810638310735902) (lf 114912858300559) (lf 114912858300559)) (node (lf 1892519) (lf 8855446071655795523656) (lf 1892519) (lf 1892519))) (node (node (lf 999903581552459918) (lf 3162383) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472885) (lf 7600770206279531741200) (lf 139101174472885) (lf 139101174472885)) (node (lf 5839167571) (lf 9297978763947629002798) (lf 5839167571) (lf 5839167571)) (node (lf 17114685647) (lf 9150666042126304673878) (lf 17114685647) (lf 17114685647))) (node (node (lf 401417) (lf 3178821) (lf 401417) (lf 401417)) (node (lf 70922862583841) (lf 9298239956233342550032) (lf 70922862583841) (lf 70922862583841)) (node (lf 1827037) (lf 9297996782744185028662) (lf 1827037) (lf 1827037)) (lf 1117027414004498612)))) (node (node (node (node (lf 1597579) (lf 136905775440087) (lf 1597579) (lf 1597579)) (node (lf 1908873) (lf 3260753) (lf 1908873) (lf 1908873)) (node (lf 141300197728417) (lf 1008905279020367896) (lf 141300197728417) (lf 141300197728417)) (node (lf 15101305037) (lf 8855364996966898057270) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387271) (lf 141304224719069) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703057) (lf 3309953) (lf 7583703057) (lf 7583703057)) (node (lf 114912455614601) (lf 8264916051025648255006) (lf 114912455614601) (lf 114912455614601)) (node (lf 942183) (lf 8855365002464456196160) (lf 942183) (lf 942183))) (node (node (lf 10404224882845128286218) (lf 141304359002361) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3959775259) (lf 1008913531800387648) (lf 3959775259) (lf 3959775259)) (node (lf 44535523123217) (lf 9372080983420424912926) (lf 44535523123217) (lf 44535523123217)) (node (lf 1925323) (lf 8855401037858544992332) (lf 1925323) (lf 1925323))) (node (node (lf 87045020344130017658339344) (lf 3391773) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956063) (lf 9297969740255699828752) (lf 69823350956063) (lf 69823350956063)) (node (lf 999917878962176198) (lf 8265060175009817395246) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13577380161131920359472) (lf 1605700) (lf 13577380161131920359472) (lf 13577380161131920359472)))) (node (node (node (lf 891803995215036551) (lf 70926621122649) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 8633859947400709554314) (lf 3539297) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 55530505183301) (lf 963882476215304216) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114603743) (lf 9150666024534118629430) (lf 17114603743) (lf 17114603743))) (node (node (lf 7600842271574581174406) (lf 70927023792191) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 168232929935412) (lf 783715955963707422) (lf 168232929935412) (lf 168232929935412)) (node (lf 5302231115) (lf 819741999237611550) (lf 5302231115) (lf 5302231115)) (node (lf 1990819) (lf 9298239982621621616704) (lf 1990819) (lf 1990819))) (node (node (lf 1286299) (lf 141303419248833) (lf 1286299) (lf 1286299)) (node (lf 35738222026797) (lf 1117005968225271886) (lf 35738222026797) (lf 35738222026797)) (node (lf 101553901283135817486237712) (lf 7527136367765052981292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110016824881924623227781164) (lf 8855401038958056620110) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1008894837821505680) (lf 3260715) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691405495) (lf 8265006115321614434320) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287332377) (lf 9371954891426951331886) (lf 53332287332377) (lf 53332287332377)) (lf 16577896691))) (node (node (node (lf 1663115) (lf 136905641107641) (lf 1663115) (lf 1663115)) (node (lf 130304812916909) (lf 3375473) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687899719) (lf 1135039055815114776) (lf 56630687899719) (lf 56630687899719)) (node (lf 70925010280481) (lf 9298059835337991585850) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 10805715081) (lf 17114816703) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 878307492130979886) (lf 516151) (lf 516151)) (node (lf 14832771277) (lf 8855301933377975222302) (lf 14832771277) (lf 14832771277)) (node (lf 1892455) (lf 8855365006862502707272) (lf 1892455) (lf 1892455))) (node (node (lf 88521357615247) (lf 3318163) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 711647907975200784) (lf 106115557187765) (lf 106115557187765)) (node (lf 132506252353741) (lf 8265105209906579554348) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368015970476) (lf 1117010363385823316) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6912663591) (lf 3162431) (lf 6912663591) (lf 6912663591)) (node (lf 140200551833775) (lf 8855364976076177129488) (lf 140200551833775) (lf 140200551833775)) (node (lf 123159866687688) (lf 8265042163909842763828) (lf 123159866687688) (lf 123159866687688)) (lf 112434676557187077582258228))) (node (node (node (lf 112161730035856) (lf 16846315707) (lf 112161730035856) (lf 112161730035856)) (node (lf 105015105904807) (lf 3342711) (lf 105015105904807) (lf 105015105904807)) (node (lf 8486430125394151096454) (lf 9298023790048298139676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890896033) (lf 7527172407557188288576) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5838725145) (lf 70926889590897) (lf 5838725145) (lf 5838725145)) (node (lf 8120705081) (lf 963870386754863158) (lf 8120705081) (lf 8120705081)) (node (lf 14027448463) (lf 9150512888952648220702) (lf 14027448463) (lf 14027448463)) (node (lf 7584161865) (lf 9150666034429723279432) (lf 7584161865) (lf 7584161865))) (node (node (lf 35736342749213) (lf 3293455) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 8855148803294062952464) (lf 139100905971869) (lf 139100905971869)) (node (lf 64327403610181) (lf 7600896323561772761134) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114652847) (lf 9372062999808240975958) (lf 17114652847) (lf 17114652847))) (node (node (lf 860169) (lf 3293509) (lf 860169) (lf 860169)) (node (lf 96718788228421268288241696) (lf 927827290380009496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1810587) (lf 7896071254737473241142) (lf 1810587) (lf 1810587)) (lf 69827109511255))))) (node (node (node (node (node (lf 90117) (lf 113039213253971786519593046) (lf 90117) (lf 90117)) (node (lf 1368201) (lf 3260743) (lf 1368201) (lf 1368201)) (node (lf 106115691421873) (lf 963857187447488536) (lf 106115691421873) (lf 106115691421873)) (node (lf 1728715) (lf 7600959378354602573878) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 70926889558077) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 3539321) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933166964805) (lf 8265042150715703230492) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345375905) (lf 9298059838636526469184) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1252030385236410374) (lf 70926889394241) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 12953526453) (lf 900827140340645946) (lf 12953526453) (lf 12953526453)) (node (lf 122609439662223) (lf 9150548917749667250206) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638241481) (lf 7896134317226884448332) (lf 15638241481) (lf 15638241481))) (node (node (lf 53330676293663) (lf 3522833) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 7084324422609508073488) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7986683991) (lf 8265006131814288850990) (lf 7986683991) (lf 7986683991)) (node (lf 1080992568866095278) (lf 9298276029010826690656) (lf 1080992568866095278) (lf 1080992568866095278)))) (node (node (node (lf 4630814725) (lf 140204310192311) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 3178841) (lf 58827831894059) (lf 58827831894059)) (node (lf 9445602264933595480224) (lf 1135007169977434136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16980353181) (lf 1116992771199762486) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911371) (lf 139104664527069) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460909) (lf 878297594512916496) (lf 12953460909) (lf 12953460909)) (node (lf 114912455598217) (lf 7600842271570151194654) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925349) (lf 1135012667535818816) (lf 1925349) (lf 1925349))) (node (node (lf 12550660251) (lf 141304358904033) (lf 12550660251) (lf 12550660251)) (node (lf 138001394393259) (lf 963880284506996808) (lf 138001394393259) (lf 138001394393259)) (node (lf 62127843418185) (lf 8264925065921484406828) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930667) (lf 9150593979034708475980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88521357631633) (lf 3277089) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823216705567) (lf 9297978747454954586128) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777753) (lf 9150512897748741242926) (lf 1777753) (lf 1777753)) (node (lf 17248952553) (lf 1998964) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1677860873) (lf 141303956300021) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964965) (lf 3309923) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 1080977167783411736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587343) (lf 9372080996614564446262) (lf 17114587343) (lf 17114587343))) (node (node (lf 82209907429036952849072136) (lf 14093884496544902398014) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852171301) (lf 927848736225869854) (lf 7852171301) (lf 7852171301)) (node (lf 8634004080183119200394) (lf 9297978755151535980574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852564549) (lf 7600977402648716738632) (lf 7852564549) (lf 7852564549))) (node (node (lf 121508719763613) (lf 9482770504547611443392) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 1008923970718318659) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709085573325) (lf 8855301941074556616748) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057823949) (lf 9150593980134220103758) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1351843) (lf 3457327) (lf 1351843) (lf 1351843)) (node (lf 106115691372703) (lf 7600959357463881646096) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769369) (lf 9372062977818008420398) (lf 66526963769369) (lf 66526963769369)) (lf 1126035163149394130))) (node (node (node (lf 10537279627) (lf 9187586568371679461560) (lf 10537279627) (lf 10537279627)) (node (lf 15906349229) (lf 3195253) (lf 15906349229) (lf 15906349229)) (node (lf 98531217821732469624815622) (lf 8264925057125391384604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471083827036192) (lf 8265069188806141919290) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 114910844690577) (lf 2105473) (lf 114910844690577) (lf 114910844690577)) (node (lf 135802505339063) (lf 1008901984982138926) (lf 135802505339063) (lf 135802505339063)) (node (lf 15906611405) (lf 8265042151815214858270) (lf 15906611405) (lf 15906611405)) (node (lf 6912794663) (lf 1117002666804412488) (lf 6912794663) (lf 6912794663))) (node (node (lf 105014032031887) (lf 3416479) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665309) (lf 7526974222785304559632) (lf 103916399665309) (lf 103916399665309)) (node (lf 132505178546321) (lf 9298239971626505338924) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175161519) (lf 1117024657037197396) (lf 16175161519) (lf 16175161519))) (node (node (lf 15503646887) (lf 3350935) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588751548574) (lf 9298122862643030704144) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778333) (lf 8855446060660679245876) (lf 778333) (lf 778333)) (lf 139104664576181)))) (node (node (node (node (lf 1161964988416442372) (lf 113039213253971785714155574) (lf 1161964988416442372) (lf 1161964988416442372)) (node (lf 1351817) (lf 3457357) (lf 1351817) (lf 1351817)) (node (lf 141300197744825) (lf 963864884028997656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131))) (node (node (lf 81605370723237347941498886) (lf 141304224768245) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 3359103) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135754527527676485861384) (lf 8265105201110486532124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445746397716005126304) (lf 8855355995265201438784) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1252047979033116678) (lf 70926084087873) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 1531963) (lf 900825489529700416) (lf 1531963) (lf 1531963)) (node (lf 1712209) (lf 9150593953745941037086) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 9298086866831360507980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 35736342732817) (lf 3277079) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356244527) (lf 7895990169053459496976) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804250415315) (lf 9371810776238875213870) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974385) (lf 9372063014101892137072) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4764852231) (lf 9150697582724241866934) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380184383498) (lf 3293529) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 581699) (lf 1135009369000722456) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 9150548930943806783542) (lf 6510338127) (lf 6510338127))) (node (node (lf 113810124955783) (lf 9445872513900345131228) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174817457) (lf 1008913528579162128) (lf 16174817457) (lf 16174817457)) (node (lf 119311039013001) (lf 9297942726354516951070) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925351) (lf 9298122889031309770816) (lf 1925351) (lf 1925351))) (node (node (lf 1286173) (lf 141304224751841) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261226) (lf 1135017070347386952) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 62127843418129) (lf 7084369473998944649260) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930605) (lf 9298239989218691383372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 123705863954577) (lf 3375401) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216607263) (lf 7600896307069098344464) (lf 69823216607263) (lf 69823216607263)) (node (lf 48934106603545) (lf 1116988373153251374) (lf 48934106603545) (lf 48934106603545)) (lf 16174948529))) (node (node (node (lf 13490069641) (lf 141303956300009) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 3178861) (lf 11879686315) (lf 11879686315)) (node (lf 112163609419970) (lf 1008923970718318616) (lf 112163609419970) (lf 112163609419970)) (node (lf 1843297) (lf 8265006138411358617658) (lf 1843297) (lf 1843297))) (node (node (lf 11879456911) (lf 17249067255) (lf 11879456911) (lf 11879456911)) (node (lf 16443187381) (lf 1116982328389730334) (lf 16443187381) (lf 16443187381)) (node (lf 114912724082885) (lf 8855274911780210950174) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443613413) (lf 8855355999663247949896) (lf 16443613413) (lf 16443613413))) (node (node (lf 1302559) (lf 3195139) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 1117010363385823299) (lf 33538661785629) (lf 33538661785629)) (node (lf 132505178595529) (lf 7527172396562072010796) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057627309) (lf 9298239990318203011150) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3557072901) (lf 3277107) (lf 3557072901) (lf 3557072901)) (node (lf 140200686117023) (lf 7896125277042280857616) (lf 140200686117023) (lf 140200686117023)) (node (lf 103972048106303450790821912) (lf 7896026217641687826484) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 68727597867061))) (node (node (node (lf 13758603409) (lf 8523833403) (lf 13758603409) (lf 13758603409)) (node (lf 11142112670088899674150) (lf 3342709) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 113812943986823) (lf 8855256896282189807644) (lf 113812943986823) (lf 113812943986823)) (node (lf 123710025179297) (lf 9150548933142830039098) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12147990675) (lf 70927023841345) (lf 12147990675) (lf 12147990675)) (node (lf 135252279746726) (lf 1008905283517022260) (lf 135252279746726) (lf 135252279746726)) (node (lf 12322848423588720623686) (lf 8265060166213724373022) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 15638257863) (lf 9150548940839411433544) (lf 15638257863) (lf 15638257863))) (node (node (lf 999903581619609754) (lf 3490053) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021021) (lf 6862900443329807499280) (lf 139100906021021) (lf 139100906021021)) (node (lf 8855446076609906966672) (lf 7600878309163263246382) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734799) (lf 9150593984532266614870) (lf 17114734799) (lf 17114734799))) (node (node (lf 319497) (lf 3506497) (lf 319497) (lf 319497)) (node (lf 1581121) (lf 9298167898639304491024) (lf 1581121) (lf 1581121)) (node (lf 1007711) (lf 8264979114614571089974) (lf 1007711) (lf 1007711)) (lf 1135043461982863588)))) (node (node (node (node (lf 1597575) (lf 136905775538359) (lf 1597575) (lf 1597575)) (node (lf 1908913) (lf 3178833) (lf 1908913) (lf 1908913)) (node (lf 106115557171361) (lf 1135002771930857496) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510321741) (lf 9371864823832450269238) (lf 6510321741) (lf 6510321741))) (node (node (lf 87420906365067) (lf 139105067245757) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 3539327) (lf 4362477613) (lf 4362477613)) (node (lf 110514274869385) (lf 9372062967922403770396) (lf 110514274869385) (lf 110514274869385)) (node (lf 876645) (lf 927847081992372288) (lf 876645) (lf 876645))) (node (node (lf 10330573028833030774792) (lf 116061638510497148122693696) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124059) (lf 963875884313002048) (lf 4094124059) (lf 4094124059)) (node (lf 44535523155985) (lf 9298239963929923944478) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846266603) (lf 1117004865827668044) (lf 16846266603) (lf 16846266603))) (node (node (lf 53328528744465) (lf 3522841) (lf 53328528744465) (lf 53328528744465)) (node (lf 69823350956087) (lf 9297942718657935556624) (lf 69823350956087) (lf 69823350956087)) (node (lf 135804116164807) (lf 8265042160611307880494) (lf 135804116164807) (lf 135804116164807)) (node (lf 13577380161132188991568) (lf 1392682) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 11208351879) (lf 70926621139061) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 3473761) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728707) (lf 1144019866924613656) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 9150593966940080570422) (lf 8523603999) (lf 8523603999))) (node (node (lf 7600770206283894702214) (lf 9335178535360133824700) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 168229171806260) (lf 102265520603160) (lf 168229171806260) (lf 168229171806260)) (node (lf 8560262138234951729288) (lf 7084369466302363254814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315))) (node (node (lf 1279072875734867994) (lf 141303956250849) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1126004372998013082) (lf 963883580894396494) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62128917192721) (lf 8855274919476792344620) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 963883575726997582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 123708011454621) (lf 3162411) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608856825886) (lf 7527136352371890192400) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 48934106505241) (lf 8855446057362144362542) (lf 48934106505241) (lf 48934106505241)) (lf 7986913395))) (node (node (node (lf 1171595) (lf 136905775325369) (lf 1171595) (lf 1171595)) (node (lf 130304812884139) (lf 3309933) (lf 130304812884139) (lf 130304812884139)) (node (lf 1630279) (lf 1080987063388209176) (lf 1630279) (lf 1630279)) (node (lf 70925010313297) (lf 7600959380553625829434) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 97317584773263) (lf 141304358756543) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098981675520925860) (lf 878307491996762156) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510062301381) (lf 864777995511398430) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443547813) (lf 927851480038883400) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080595983) (lf 3260675) (lf 2080595983) (lf 2080595983)) (node (lf 95509714830349899919622172) (lf 1135030262339436640) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709085556937) (lf 7896134299634698403884) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 9372081009808703979598) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1026919682631049378) (lf 3178813) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911243935) (lf 9298077826646756917264) (lf 105015911243935) (lf 105015911243935)) (node (lf 136904298930391) (lf 7527172400960118521908) (lf 136904298930391) (lf 136904298930391)) (lf 68727329169461))) (node (node (node (lf 112160656195722) (lf 16980598971) (lf 112160656195722) (lf 112160656195722)) (node (lf 105015240155279) (lf 3252619) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211393151111) (lf 8265006121918684200988) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890961617) (lf 9298239979323086733370) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12080873618) (lf 70927023743073) (lf 12080873618) (lf 12080873618)) (node (lf 3825655833) (lf 900827140072210486) (lf 3825655833) (lf 3825655833)) (node (lf 14027448519) (lf 7896134291938117009438) (lf 14027448519) (lf 14027448519)) (node (lf 16577781959) (lf 9150593976835685220424) (lf 16577781959) (lf 16577781959))) (node (node (lf 1318945) (lf 3211535) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 711647911599128592) (lf 139101174472877) (lf 139101174472877)) (node (lf 16309215443) (lf 9371765740242601426990) (lf 16309215443) (lf 16309215443)) (node (lf 17114685615) (lf 9298239994716249522262) (lf 17114685615) (lf 17114685615))) (node (node (lf 860209) (lf 3195205) (lf 860209) (lf 860209)) (node (lf 70922862567457) (lf 9372026932528314974224) (lf 70922862567457) (lf 70922862567457)) (node (lf 1810643) (lf 9371783759039157452854) (lf 1810643) (lf 1810643)) (lf 1135041812513980596)))) (node (node (node (node (lf 1335443) (lf 136905775308983) (lf 1335443) (lf 1335443)) (node (lf 8560118009300832780424) (lf 3293521) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197695649) (lf 918834384642424856) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980386013) (lf 9150512902146787754038) (lf 16980386013) (lf 16980386013))) (node (node (lf 113809185431687) (lf 141304224719037) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702701) (lf 89619861536784) (lf 11879702701) (lf 11879702701)) (node (lf 128107668906183) (lf 9297933719155262193694) (lf 128107668906183) (lf 128107668906183)) (node (lf 843843) (lf 9150512907644345892928) (lf 843843) (lf 843843))) (node (node (lf 10671595675) (lf 141304359002337) (lf 10671595675) (lf 10671595675)) (node (lf 105016045559979) (lf 1080971125838446656) (lf 105016045559979) (lf 105016045559979)) (node (lf 62128917192783) (lf 6862972516317008347180) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925291) (lf 9150548943038434689100) (lf 1925291) (lf 1925291))) (node (node (lf 87046200935750735069642768) (lf 3440925) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576148527) (lf 6863008529720864587792) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108007568621101266) (lf 8855355985369596788782) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16175177961) (lf 1622086) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1122313) (lf 66528306077785) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 3162467) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336097181701) (lf 1008918473160097816) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101321375) (lf 9298239977124063477814) (lf 15101321375) (lf 15101321375))) (node (node (lf 7600842271574514024582) (lf 14093889002893577470014) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 168232929935414) (lf 819744752982736926) (lf 168232929935414) (lf 168232929935414)) (node (lf 13893214411) (lf 7896026205547059920926) (lf 13893214411) (lf 13893214411)) (node (lf 8929278100447367282850) (lf 9372026958916594040896) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12684861595) (lf 9482770506747171700960) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 1117005970372755534) (lf 68723839311931) (lf 68723839311931)) (node (lf 101553901350691461298487312) (lf 7600923344060025405484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057873101) (lf 9150548944137946316878) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1008911880453079196) (lf 3309867) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691405487) (lf 8855301925681393827856) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865737) (lf 9150666020136072118318) (lf 66526426865737) (lf 66526426865737)) (lf 16846332147))) (node (node (node (lf 10403045515) (lf 141303956054201) (lf 10403045515) (lf 10403045515)) (node (lf 15906250925) (lf 3441009) (lf 15906250925) (lf 15906250925)) (node (lf 56630687948871) (lf 7526983236581629083676) (lf 56630687948871) (lf 56630687948871)) (node (lf 70925010214945) (lf 8265060181606887161914) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 14026940553) (lf 17114783967) (lf 14026940553) (lf 14026940553)) (node (lf 7986470967) (lf 900815593925050414) (lf 7986470967) (lf 7986470967)) (node (lf 15906513101) (lf 9150449838557864919070) (lf 15906513101) (lf 15906513101)) (node (lf 7986815079) (lf 9150512912042392404040) (lf 7986815079) (lf 7986815079))) (node (node (lf 105014166282395) (lf 3326211) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 900799095143333904) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709085556881) (lf 9150548925446248644652) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298226494919463764140) (lf 1135024762163740756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10847144912193109417990) (lf 3211583) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 140200551833759) (lf 9150512881256066826256) (lf 140200551833759) (lf 140200551833759)) (node (lf 136354476007638) (lf 7896134304032744914996) (lf 136354476007638) (lf 136354476007638)) (lf 112434528969722038816768052))) (node (node (node (lf 1171471) (lf 9372081034555501134010) (lf 1171471) (lf 1171471)) (node (lf 11745452199) (lf 3375481) (lf 11745452199) (lf 11745452199)) (node (lf 8486466154191170060422) (lf 9371810766343270563868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345474209) (lf 7600959383852160712768) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 3691192327) (lf 70926889590881) (lf 3691192327) (lf 3691192327)) (node (lf 8120639513) (lf 963870381587324982) (lf 8120639513) (lf 8120639513)) (node (lf 13893198023) (lf 9298086841542593069086) (lf 13893198023) (lf 13893198023)) (node (lf 8121032777) (lf 9298239987019668127816) (lf 8121032777) (lf 8121032777))) (node (node (lf 53328528793629) (lf 3326223) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 9150296708473952649232) (lf 139100905906333) (lf 139100905906333)) (node (lf 12544308438262711230546) (lf 8264979110216524578862) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15503843503) (lf 9372081014206750490710) (lf 15503843503) (lf 15503843503))) (node (node (lf 89464347826477860477239304) (lf 3342661) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 96718788228421268288176160) (lf 963856087935844376) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827027) (lf 8265006136212335362102) (lf 1827027) (lf 1827027)) (lf 69827109511223))))) (node (node (node (node (node (lf 548869) (lf 113039213253971786519593014) (lf 548869) (lf 548869)) (node (lf 1908903) (lf 3293511) (lf 1908903) (lf 1908903)) (node (lf 106115691421857) (lf 1008893184392282136) (lf 106115691421857) (lf 106115691421857)) (node (lf 2056403) (lf 8265042165009354391606) (lf 2056403) (lf 2056403))) (node (node (lf 43433863667727) (lf 70926889492541) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226791) (lf 3187075) (lf 12819226791) (lf 12819226791)) (node (lf 48933703852103) (lf 7600977378459460927516) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191888) (lf 9371846814931498893376) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1252047977422454790) (lf 70926621089889) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 16711622837) (lf 963872585778118714) (lf 16711622837) (lf 16711622837)) (node (lf 13893165199) (lf 9298122870339612098590) (lf 13893165199) (lf 13893165199)) (node (lf 16712081641) (lf 8265069198701746569292) (lf 16712081641) (lf 16712081641))) (node (node (lf 18143888220177) (lf 3162391) (lf 18143888220177) (lf 18143888220177)) (node (lf 9298023808193998979228) (lf 8264916043329066860560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986667591) (lf 8855301942174068244526) (lf 7986667591) (lf 7986667591)) (node (lf 1144046262452601006) (lf 9372063005305799114848) (lf 1144046262452601006) (lf 1144046262452601006)))) (node (node (node (lf 1170973288927657989) (lf 9372063017957968363734) (lf 1170973288927657989) (lf 1170973288927657989)) (node (lf 10994520702001000833034) (lf 3211609) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 9445602264933327044768) (lf 864793387331960856) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135030266232406172) (lf 1135007169977679926) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 113810124955787) (lf 139104664527037) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 819744752043212816) (lf 11879686289) (lf 11879686289)) (node (lf 128107668906181) (lf 783713202218582046) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990885) (lf 8265105220901695832128) (lf 1990885) (lf 1990885))) (node (node (lf 12550627475) (lf 141304358904001) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1008916278633300040) (lf 105015911211163) (lf 105015911211163)) (node (lf 44535388905489) (lf 8855220876281263800364) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722712141) (lf 9298167931624653324364) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 106113677910173) (lf 3293473) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638307647519) (lf 9371765723749927010320) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287348821) (lf 9298086850338686091310) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175145169) (lf 2015350) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4899151881) (lf 136905775554793) (lf 4899151881) (lf 4899151881)) (node (lf 59927477723179) (lf 3342691) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681115941660810297348) (lf 117653516222488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14966972575) (lf 7379562422871689527354) (lf 14966972575) (lf 14966972575))) (node (node (lf 10035389090458612408328) (lf 141304358985975) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 11363716799950966136868) (lf 1008895937332641822) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1679437) (lf 9371765731446508404766) (lf 1679437) (lf 1679437)) (node (lf 15906709733) (lf 918844280784126024) (lf 15906709733) (lf 15906709733))) (node (node (lf 1548445) (lf 9482761497348356702400) (lf 1548445) (lf 1548445)) (node (lf 35738221977629) (lf 1008923977362178134) (lf 35738221977629) (lf 35738221977629)) (node (lf 132505178595533) (lf 9150449846254446313516) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823917) (lf 9298167932724164952142) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1368227) (lf 3162419) (lf 1368227) (lf 1368227)) (node (lf 140200686117047) (lf 8855337954478412857360) (lf 140200686117047) (lf 140200686117047)) (node (lf 66526426767385) (lf 9372080992216517935150) (lf 66526426767385) (lf 66526426767385)) (lf 2007157))) (node (node (node (lf 11611021451) (lf 9445854497302006923448) (lf 11611021451) (lf 11611021451)) (node (lf 8707709976289488486564) (lf 3228021) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821735768159698950) (lf 9297942725255005323292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929469984315408416) (lf 8855364999165921312826) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 7674638256168252850312) (lf 70927023841401) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 1008913530592428078) (lf 135802505322663) (lf 135802505322663)) (node (lf 8707854109071898132676) (lf 8855337962174994251806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13208400238713586106406) (lf 1135017065582329928) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 122608365592719) (lf 3424517) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 6420178585559972954128) (lf 139100906021045) (lf 139100906021045)) (node (lf 8855446076609906966728) (lf 9298276000423524368428) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734823) (lf 1135039055815114836) (lf 17114734823) (lf 17114734823))) (node (node (lf 8486322024707295297670) (lf 3375425) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751483038) (lf 9371909838938003128336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 761931) (lf 9298167918430513791028) (lf 761931) (lf 761931)) (lf 139104933028069)))) (node (node (node (node (lf 1138823) (lf 113039213249465437307715638) (lf 1138823) (lf 1138823)) (node (lf 1908901) (lf 3490125) (lf 1908901) (lf 1908901)) (node (lf 106115691323553) (lf 1008900880973791256) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056347) (lf 8855355989767643299894) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723245044590043146) (lf 141304224768237) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 4362477615) (lf 3383707) (lf 4362477615) (lf 4362477615)) (node (lf 114912455614661) (lf 9150548916650155622428) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397715736690848) (lf 9150503900445091135552) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5972959257) (lf 116061638510497148659695712) (lf 5972959257) (lf 5972959257)) (node (lf 4228358203) (lf 900827140743299136) (lf 4228358203) (lf 4228358203)) (node (lf 44535523156041) (lf 9298167906335885885470) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925227) (lf 9371873843126332932172) (lf 1925227) (lf 1925227))) (node (node (lf 53328528777233) (lf 3293463) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244511) (lf 8264925050528321617936) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610110881991) (lf 7527172397661583638574) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695761) (lf 9372081028500401651824) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 581639) (lf 9372063017957162926262) (lf 581639) (lf 581639)) (node (lf 10994736881380318601226) (lf 3342681) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1614019) (lf 963875879145439256) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 9298122883533751631926) (lf 8523620447) (lf 8523620447))) (node (node (lf 113811198697607) (lf 9445872513900345131196) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686353) (lf 1080953530431176720) (lf 16174686353) (lf 16174686353)) (node (lf 8560262142083443769540) (lf 9371729702649489375262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990887) (lf 9371909865326282195008) (lf 1990887) (lf 1990887))) (node (node (lf 33537319477275) (lf 141304224751809) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261210) (lf 963882481382768716) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 62128917192777) (lf 7896026213243641315372) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722466349) (lf 9372026965513663807564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 123708011454623) (lf 3408169) (lf 123708011454623) (lf 123708011454623)) (node (lf 96111964126363120197550110) (lf 7896044212248988041232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769431) (lf 8265105211006091182126) (lf 66526963769431) (lf 66526963769431)) (lf 141303419347153))) (node (node (node (lf 109960827576454) (lf 141303956299993) (lf 109960827576454) (lf 109960827576454)) (node (lf 11611234469) (lf 3195245) (lf 11611234469) (lf 11611234469)) (node (lf 1026932878649893058) (lf 1080981565829988376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332690018385) (lf 8855301948771138011194) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14026940559) (lf 141304358953151) (lf 14026940559) (lf 14026940559)) (node (lf 12685058213) (lf 1144021518340046878) (lf 12685058213) (lf 12685058213)) (node (lf 14027432139) (lf 9150422816960100646942) (lf 14027432139) (lf 14027432139)) (node (lf 15906676933) (lf 9150503904843137646664) (lf 15906676933) (lf 15906676933))) (node (node (lf 2214846479) (lf 3219847) (lf 2214846479) (lf 2214846479)) (node (lf 95507501207548606221221916) (lf 1080987066810892384) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 114912858284177) (lf 7600959372857044434988) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127590605) (lf 9372026966613175435342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12148121765) (lf 3309875) (lf 12148121765) (lf 12148121765)) (node (lf 105015911309487) (lf 8265060158517142978576) (lf 105015911309487) (lf 105015911309487)) (node (lf 103972048137830297584074776) (lf 8264961099116549947444) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 66528306045013))) (node (node (node (lf 13758734481) (lf 17114833147) (lf 13758734481) (lf 13758734481)) (node (lf 11142112670088899641358) (lf 3162487) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 127008023060679) (lf 9297978754052024352796) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490641) (lf 8855446063959214129210) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12080873618) (lf 70927023808625) (lf 12080873618) (lf 12080873618)) (node (lf 1107989974287311014) (lf 837769597188259894) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12322848423588720623630) (lf 8855355976573503766558) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2023655) (lf 9298122893429356281928) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104910) (lf 3514795) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 7084261372214724771856) (lf 106115557138605) (lf 106115557138605)) (node (lf 8855446076609906933904) (lf 7896026214343152943150) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734767) (lf 9298167937122211463254) (lf 17114734767) (lf 17114734767))) (node (node (lf 303113) (lf 3522881) (lf 303113) (lf 303113)) (node (lf 35738356260897) (lf 9371954874934276915216) (lf 35738356260897) (lf 35738356260897)) (node (lf 778267) (lf 8855274924974350483510) (lf 778267) (lf 778267)) (lf 9298276040563618513076)))) (node (node (node (node (lf 1204363) (lf 140204444672215) (lf 1204363) (lf 1204363)) (node (lf 1515657) (lf 3211601) (lf 1515657) (lf 1515657)) (node (lf 141300197728441) (lf 819754091852234776) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369941) (lf 7896134305132256542774) (lf 8389369941) (lf 8389369941))) (node (node (lf 113809185431691) (lf 139105067180221) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477585) (lf 3178881) (lf 4362477585) (lf 4362477585)) (node (lf 119311039013063) (lf 6715389548831227346974) (lf 119311039013063) (lf 119311039013063)) (node (lf 942181) (lf 7896134310629814681664) (lf 942181) (lf 942181))) (node (node (lf 1269787) (lf 116061638510494949099438144) (lf 1269787) (lf 1269787)) (node (lf 4228341803) (lf 963877535526600768) (lf 4228341803) (lf 4228341803)) (node (lf 53331750412361) (lf 9372026940224896368670) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 1144026463994544204) (lf 15906726059) (lf 15906726059))) (node (node (lf 53330676293657) (lf 3195163) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356146207) (lf 9371729694952907980816) (lf 35738356146207) (lf 35738356146207)) (node (lf 135804653068487) (lf 8855337970971087274030) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577380161132188991536) (lf 1540156) (lf 13577380161132188991536) (lf 13577380161132188991536)))) (node (node (node (lf 13355835527) (lf 66528440393817) (lf 13355835527) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 3490145) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1613893) (lf 918844280247222296) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 9298167919530025418806) (lf 15101321431) (lf 15101321431))) (node (node (lf 7600842263877932630150) (lf 9445872510601273245884) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1378164162030911540) (lf 123156241842200) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 8560262142083443769480) (lf 7527091324072197799966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 9371954901322555981888) (lf 1925283) (lf 1925283))) (node (node (lf 1279072875734892573) (lf 141303956250817) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1548349) (lf 1008919577168183374) (lf 1548349) (lf 1548349)) (node (lf 101553901350691461298487368) (lf 9297996777246626889772) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630434348) (lf 1117005965339295822) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 123708011454609) (lf 3195179) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608588390430) (lf 7600923328666862616592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426882073) (lf 9150593962542034059310) (lf 66526426882073) (lf 66526426882073)) (lf 958579))) (node (node (node (lf 1269899) (lf 141303956283609) (lf 1269899) (lf 1269899)) (node (lf 15906218155) (lf 3342701) (lf 15906218155) (lf 15906218155)) (node (lf 47834058006599) (lf 1135030259721961496) (lf 47834058006599) (lf 47834058006599)) (node (lf 70925010280529) (lf 8265042167208377647162) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 114909770817679) (lf 17114816759) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499191) (lf 837765199141748782) (lf 1499191) (lf 1499191)) (node (lf 130306155323589) (lf 7896071241543333707806) (lf 130306155323589) (lf 130306155323589)) (node (lf 15369543845) (lf 7896134315027861192776) (lf 15369543845) (lf 15369543845))) (node (node (lf 4228112399) (lf 3285391) (lf 4228112399) (lf 4228112399)) (node (lf 95509714816837451367415836) (lf 1144037461594194016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132505178579145) (lf 8855364991469339918380) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167084) (lf 1008923970718318676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1368103) (lf 3195197) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 7896134284241535614992) (lf 140200551866527) (lf 140200551866527)) (node (lf 136903762043081) (lf 7600959377255090946100) (lf 136903762043081) (lf 136903762043081)) (lf 112434676557187077582389332))) (node (node (node (lf 112161729937546) (lf 17114816755) (lf 112161729937546) (lf 112161729937546)) (node (lf 12819243183) (lf 3277175) (lf 12819243183) (lf 12819243183)) (node (lf 8486466157489772093634) (lf 8855301932278463594524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345474265) (lf 9372026955618059157562) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1474716) (lf 70927023743041) (lf 1474716) (lf 1474716)) (node (lf 3825639449) (lf 918834390481076278) (lf 3825639449) (lf 3825639449)) (node (lf 114912858267791) (lf 8265069173412979130398) (lf 114912858267791) (lf 114912858267791)) (node (lf 15503777959) (lf 9298167929425630068808) (lf 15503777959) (lf 15503777959))) (node (node (lf 18144022470681) (lf 3244303) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 7895918111459421437968) (lf 139101174472861) (lf 139101174472861)) (node (lf 14430134419) (lf 7084387489496965791790) (lf 14430134419) (lf 14430134419)) (node (lf 15772278959) (lf 9372026971011221946454) (lf 15772278959) (lf 15772278959))) (node (node (lf 466953) (lf 3227973) (lf 466953) (lf 466953)) (node (lf 96716463925156082222497824) (lf 9298275985030361579536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1810635) (lf 7600923349557583544374) (lf 1810635) (lf 1810635)) (lf 1135043461982748852)))) (node (node (node (node (lf 1597587) (lf 140204310421719) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 3342673) (lf 1400875) (lf 1400875)) (node (lf 7121298999747529801888) (lf 100061195714584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304989) (lf 9371873831031705026614) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938927759) (lf 141304224653533) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460911) (lf 734173610343907344) (lf 12953460911) (lf 12953460911)) (node (lf 119310502125705) (lf 6715398556030482104350) (lf 119310502125705) (lf 119310502125705)) (node (lf 942187) (lf 9298086860234290741312) (lf 942187) (lf 942187))) (node (node (lf 12550643867) (lf 141304358969585) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559963) (lf 1116999922857476160) (lf 105016045559963) (lf 105016045559963)) (node (lf 53331750412305) (lf 7084333445201925619756) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250155) (lf 9298122895628379537484) (lf 16846250155) (lf 16846250155))) (node (node (lf 87046201075363972919820312) (lf 3473693) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216705591) (lf 7527091316375616405520) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108004270019068102) (lf 9371864819434403758126) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248952557) (lf 1704016) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1140924421) (lf 66528305946681) (lf 1140924421) (lf 1140924421)) (node (lf 8633913991695749628042) (lf 3195235) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734143692805) (lf 1080976068271767576) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967038159) (lf 9372026953419035902006) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 115457138711704186634616894) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 864780749256523806) (lf 1482805) (lf 1482805)) (node (lf 15772262603) (lf 8264961087021922041886) (lf 15772262603) (lf 15772262603)) (node (lf 1876069) (lf 9298276011418640646208) (lf 1876069) (lf 1876069))) (node (node (lf 1319069) (lf 9482770506747171700928) (lf 1319069) (lf 1319069)) (node (lf 33539064504365) (lf 1144027568137027662) (lf 33539064504365) (lf 33539064504365)) (node (lf 101553901350691461298454544) (lf 864785692092792876) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104127639757) (lf 9298122896727891165262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8265006124671624773776) (lf 3326251) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405471) (lf 9298023783451228373008) (lf 106115691405471) (lf 106115691405471)) (node (lf 48933972287513) (lf 9298239972726016966702) (lf 48933972287513) (lf 48933972287513)) (lf 16443662547))) (node (node (node (lf 11476787339) (lf 9445854497302812360920) (lf 11476787339) (lf 11476787339)) (node (lf 12684992677) (lf 3457393) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821735768226848834) (lf 7084324429206577840156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095537232) (lf 8855355991966666555450) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11879587985) (lf 17114783935) (lf 11879587985) (lf 11879587985)) (node (lf 450599) (lf 900827139535339566) (lf 450599) (lf 450599)) (node (lf 130306960629957) (lf 9298023791147809767454) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047274567) (lf 9298086864632337252424) (lf 7047274567) (lf 7047274567))) (node (node (lf 105014166282383) (lf 3350935) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187741) (lf 963849490866044944) (lf 106115557187741) (lf 106115557187741)) (node (lf 132505178579089) (lf 8855446056262632734764) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007367613317292) (lf 1144031961552699476) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282355879) (lf 3244351) (lf 12282355879) (lf 12282355879)) (node (lf 140200551768223) (lf 963849490866536464) (lf 140200551768223) (lf 140200551768223)) (node (lf 136354006221000) (lf 8265105214304626065460) (lf 136354006221000) (lf 136354006221000)) (lf 112434676543674628493180980))) (node (node (node (lf 17043571204107) (lf 2072701) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015105904783) (lf 3424633) (lf 105015105904783) (lf 105015105904783)) (node (lf 8486466157489704943750) (lf 7527172387765978988572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345441489) (lf 8265042170506912530496) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5838921753) (lf 70926889590849) (lf 5838921753) (lf 5838921753)) (node (lf 12416639157) (lf 1008906383028650038) (lf 12416639157) (lf 12416639157)) (node (lf 113813078204559) (lf 963857187447930910) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638257865) (lf 9372026963314640552008) (lf 15638257865) (lf 15638257865))) (node (node (lf 18144022437905) (lf 3375377) (lf 18144022437905) (lf 18144022437905)) (node (lf 7084401006900703232156) (lf 9297870661063897497616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1761367) (lf 8855274920576303972398) (lf 1761367) (lf 1761367)) (node (lf 17114456239) (lf 9150666047623862812768) (lf 17114456239) (lf 17114456239))) (node (node (lf 1368229) (lf 3162439) (lf 1368229) (lf 1368229)) (node (lf 96718788228421268019740704) (lf 1008892084880637976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1827019) (lf 9150449851752004452406) (lf 1827019) (lf 1827019)) (lf 66528440279127))))) (node (node (node (node (node (lf 90119) (lf 113039213253971786519461942) (lf 90119) (lf 90119)) (node (lf 1450149) (lf 3342663) (lf 1450149) (lf 1450149)) (node (lf 141300197744829) (lf 1134993975837704216) (lf 141300197744829) (lf 141300197744829)) (node (lf 1728667) (lf 9150485880549023481910) (lf 1728667) (lf 1728667))) (node (node (lf 81604190059559036492267526) (lf 68727329366109) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745419407) (lf 3219847) (lf 11745419407) (lf 11745419407)) (node (lf 48933703852101) (lf 9371864809538799108124) (lf 48933703852101) (lf 48933703852101)) (node (lf 8302034753247350751392) (lf 7600977398250670227520) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1252047979033116696) (lf 70926621089857) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 16711688377) (lf 1008908582051905594) (lf 16711688377) (lf 16711688377)) (node (lf 14966972559) (lf 9371909846634584522782) (lf 14966972559) (lf 14966972559)) (node (lf 16175145161) (lf 8855365009061525962828) (lf 16175145161) (lf 16175145161))) (node (node (lf 35736342732825) (lf 3211543) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 6862972500923845558288) (lf 1564735) (lf 1564735)) (node (lf 103367511432038939215151174) (lf 9150449847353957941294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262184165550) (lf 9372081019704308629600) (lf 1144046262184165550) (lf 1144046262184165550)))) (node (node (node (lf 1105927) (lf 9372063017957968363702) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318609451) (lf 3227993) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9445602263833815416992) (lf 927843783054671896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1826911) (lf 8265105215404137693238) (lf 1826911) (lf 1826911))) (node (node (lf 113811198697611) (lf 139104664395965) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 963859940119330832) (lf 16174686381) (lf 16174686381)) (node (lf 119310502109321) (lf 8264925058224903012382) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876163) (lf 8855401031261475225664) (lf 1876163) (lf 1876163))) (node (node (lf 12550627467) (lf 141304358772929) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610987) (lf 1008916280780783688) (lf 138001528610987) (lf 138001528610987)) (node (lf 62128917192781) (lf 9297942734051098345516) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478797) (lf 9371954907919625748556) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 123705863954589) (lf 3326241) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216672815) (lf 7084387473004291375120) (lf 69823216672815) (lf 69823216672815)) (node (lf 48934106603593) (lf 9371873826633658515502) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952529) (lf 2097280) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 9731907719) (lf 136905775554777) (lf 9731907719) (lf 9731907719)) (node (lf 11068316686594672508964) (lf 3359079) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 125907840344261) (lf 123151745450008) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 7527136375461634375738) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731956873) (lf 17249067259) (lf 9731956873) (lf 9731956873)) (node (lf 12685090997) (lf 1008913529518686238) (lf 12685090997) (lf 12685090997)) (node (lf 59928820162629) (lf 7084387480700872769566) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 7896125307828606435400) (lf 16443580645) (lf 16443580645))) (node (node (lf 1810589) (lf 3162371) (lf 1810589) (lf 1810589)) (node (lf 68723839311917) (lf 1080981569252753494) (lf 68723839311917) (lf 68723839311917)) (node (lf 114912858316945) (lf 9298023798844391161900) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104396091597) (lf 9371954909019137376334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1400995) (lf 3195187) (lf 1400995) (lf 1400995)) (node (lf 106115691307167) (lf 9298059812248247402512) (lf 106115691307167) (lf 106115691307167)) (node (lf 103972048137830297584173128) (lf 7527091336166825705524) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 66528306159701))) (node (node (node (lf 13758505099) (lf 9445854496202495295672) (lf 13758505099) (lf 13758505099)) (node (lf 1433647) (lf 3277173) (lf 1433647) (lf 1433647)) (node (lf 118211393167559) (lf 7896017197248293535772) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179345) (lf 1116994970223018042) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1269907) (lf 70927023841393) (lf 1269907) (lf 1269907)) (node (lf 104465954168998) (lf 900818892459933748) (lf 104465954168998) (lf 104465954168998)) (node (lf 1695823) (lf 9298059819944828796958) (lf 1695823) (lf 1695823)) (node (lf 1908967) (lf 8265105225299742343240) (lf 1908967) (lf 1908967))) (node (node (lf 855771900802187406) (lf 3449251) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399599773) (lf 6641539514444890226704) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265082710607389065360) (lf 9372062976718496792620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175128783) (lf 1144050653250650196) (lf 16175128783) (lf 16175128783))) (node (node (lf 401447) (lf 3408193) (lf 401447) (lf 401447)) (node (lf 9371810785588483047582) (lf 8855446040869469945872) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1007709) (lf 837769591886659638) (lf 1007709) (lf 1007709)) (lf 139104933028021)))) (node (node (node (node (lf 1204359) (lf 140204444672243) (lf 1204359) (lf 1204359)) (node (lf 1515697) (lf 3359055) (lf 1515697) (lf 1515697)) (node (lf 141300197744817) (lf 1008901980485435416) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224371956932425629850) (lf 9150503894947532996662) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81605370723245044590043142) (lf 141304224768189) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719377) (lf 3473791) (lf 3288719377) (lf 3288719377)) (node (lf 119310502125765) (lf 9371954881531346681884) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746396616225063072) (lf 9298077853035035983936) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 5972893705) (lf 116061638510497148659695680) (lf 5972893705) (lf 5972893705)) (node (lf 34638710399019) (lf 918839888039215168) (lf 34638710399019) (lf 34638710399019)) (node (lf 53331750412365) (lf 9371954882630858309662) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 963882476215369804) (lf 7315742763) (lf 7315742763))) (node (node (lf 53330676293661) (lf 3326231) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956091) (lf 8855220860888101011472) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804653084887) (lf 7600959373956556062766) (lf 135804653084887) (lf 135804653084887)) (node (lf 70926084186193) (lf 1163278) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 9597689991) (lf 9372058511608756486326) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 3318163) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630403) (lf 1008911876090232856) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 9371909859828724056118) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198828687) (lf 9445872513900345000124) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497320592) (lf 1080971122617221136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7969930299079227113608) (lf 6715425577628246376478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892515) (lf 8855446067257749012544) (lf 1892515) (lf 1892515))) (node (node (lf 1279055281669775386) (lf 141304224686305) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9224227824150619963546) (lf 1080976071694614604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53331750363153) (lf 9150404810258172526636) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016824881924623630630988) (lf 9298276018015710412876) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 106113677893777) (lf 3424553) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608856891438) (lf 8264979093723850162192) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 53332287348761) (lf 8855401021365870575662) (lf 53332287348761) (lf 53332287348761)) (lf 9445818463007429755056))) (node (node (node (lf 1138699) (lf 141303956299961) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 3244397) (lf 130303739125925) (lf 130303739125925)) (node (lf 125357748953282) (lf 1135024762163740696) (lf 125357748953282) (lf 125357748953282)) (node (lf 70925010329681) (lf 9150449853951027707962) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 88520417992841) (lf 17249067231) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443220149) (lf 864785697394393132) (lf 16443220149) (lf 16443220149)) (node (lf 13758980293) (lf 7379562407478526738462) (lf 13758980293) (lf 13758980293)) (node (lf 15906676901) (lf 9298077857433082495048) (lf 15906676901) (lf 15906676901))) (node (node (lf 4228128799) (lf 3227907) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899919687724) (lf 1080987068958376032) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123709085573265) (lf 9298059827641410191404) (lf 123709085573265) (lf 123709085573265)) (node (lf 130307497500845) (lf 9298276019115222040654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15369347237) (lf 3326259) (lf 15369347237) (lf 15369347237)) (node (lf 105015911309471) (lf 8855355968876922372112) (lf 105015911309471) (lf 105015911309471)) (node (lf 103972048137830297449857048) (lf 9371765743541136310324) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 66528305913909))) (node (node (node (lf 13758734493) (lf 16980599027) (lf 13758734493) (lf 13758734493)) (node (lf 105015240155307) (lf 3211639) (lf 105015240155307) (lf 105015240155307)) (node (lf 118210990497927) (lf 7527109337371195686940) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025113761) (lf 9150593969139103825978) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1278098) (lf 70927023808609) (lf 1278098) (lf 1278098)) (node (lf 135252682399910) (lf 864791194952532022) (lf 135252682399910) (lf 135252682399910)) (node (lf 14027448523) (lf 9298077834343338311710) (lf 14027448523) (lf 14027448523)) (node (lf 1892551) (lf 9371909869724328706120) (lf 1892551) (lf 1892551))) (node (node (lf 999903581619609742) (lf 3383707) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115557138589) (lf 7526983229984559317008) (lf 106115557138589) (lf 106115557138589)) (node (lf 8855446076609772716176) (lf 8264961095818015064110) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16174932143) (lf 9371954913417183887446) (lf 16174932143) (lf 16174932143))) (node (node (lf 466993) (lf 3547567) (lf 466993) (lf 466993)) (node (lf 70922862583869) (lf 9150666003643397701648) (lf 70922862583869) (lf 70922862583869)) (node (lf 1007643) (lf 9150422830154240180278) (lf 1007643) (lf 1007643)) (lf 1135043461982863540)))) (node (node (node (node (lf 1335435) (lf 140204444672183) (lf 1335435) (lf 1335435)) (node (lf 1908921) (lf 3244369) (lf 1908921) (lf 1908921)) (node (lf 106115557105825) (lf 963869282075574296) (lf 106115557105825) (lf 106115557105825)) (node (lf 8389369885) (lf 8265069186607118663734) (lf 8389369885) (lf 8389369885))) (node (node (lf 87420906365063) (lf 141304224719085) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834161) (lf 3211649) (lf 7583834161) (lf 7583834161)) (node (lf 128107132035271) (lf 7084324430306089467934) (lf 128107132035271) (lf 128107132035271)) (node (lf 876647) (lf 8265069192104676802624) (lf 876647) (lf 876647))) (node (node (lf 3959660571) (lf 116061638501487749844697152) (lf 3959660571) (lf 3959660571)) (node (lf 4228341787) (lf 1008911880586788928) (lf 4228341787) (lf 4228341787)) (node (lf 62127843434569) (lf 9372062969021915398174) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056427) (lf 8265105227498765598796) (lf 2056427) (lf 2056427))) (node (node (lf 53330676293649) (lf 3375389) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956079) (lf 7896017190651223769104) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076798002144061571270) (lf 9371846805035894243374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577380161132188794928) (lf 1556542) (lf 13577380161132188794928) (lf 13577380161132188794928)))) (node (node (node (lf 13356032135) (lf 70926621139033) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 3514795) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734412161093) (lf 1008916274136809496) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321423) (lf 9371954895824997842998) (lf 15101321423) (lf 15101321423))) (node (node (lf 7600842271574581174410) (lf 2089087) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 168232929902644) (lf 123151745310744) (lf 168232929902644) (lf 168232929902644)) (node (lf 8560262142083443753096) (lf 7600878300367170224158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 9150666030031676768320) (lf 1990851) (lf 1990851))) (node (node (lf 10805813403) (lf 141303956119745) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026805) (lf 1008919579315667022) (lf 35738222026805) (lf 35738222026805)) (node (lf 101553310987325458780586000) (lf 7379562415175108132908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110016824868412175078228012) (lf 8265105228598277226574) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 864779649745649808) (lf 3244331) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96114251522628260181950494) (lf 7896071233846752313360) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287332425) (lf 9298167915131978907694) (lf 53332287332425) (lf 53332287332425)) (lf 974963))) (node (node (node (lf 1400971) (lf 141303956283577) (lf 1400971) (lf 1400971)) (node (lf 12685025453) (lf 3285391) (lf 12685025453) (lf 12685025453)) (node (lf 56630151028807) (lf 1144037459110920216) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 8855337977568157040698) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 114910844559503) (lf 140204578889919) (lf 114910844559503) (lf 114910844559503)) (node (lf 466999) (lf 864786796906020910) (lf 466999) (lf 466999)) (node (lf 14027432133) (lf 8265006123018195828766) (lf 14027432133) (lf 14027432133)) (node (lf 9003074085041038983332) (lf 8265069196502723313736) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6375596047) (lf 3293443) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899516968988) (lf 1144050655733727352) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 114912724066449) (lf 9298086849239174463532) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855504637150434525356) (lf 1080981565829988436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6912598055) (lf 3326269) (lf 6912598055) (lf 6912598055)) (node (lf 105015642808479) (lf 8265069165716397735952) (lf 105015642808479) (lf 105015642808479)) (node (lf 136904298930377) (lf 7896107282434980642868) (lf 136904298930377) (lf 136904298930377)) (lf 112434676557187077582389300))) (node (node (node (lf 112161730035850) (lf 17114816699) (lf 112161730035850) (lf 112161730035850)) (node (lf 11879702671) (lf 3309943) (lf 11879702671) (lf 11879702671)) (node (lf 7896134315035445444742) (lf 9150449837458353291292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961569) (lf 9372062984415078187066) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3691241497) (lf 70927023611969) (lf 3691241497) (lf 3691241497)) (node (lf 4362543129) (lf 100066497560630) (lf 4362543129) (lf 4362543129)) (node (lf 14966989007) (lf 8855364983772758523934) (lf 14966989007) (lf 14966989007)) (node (lf 8121098345) (lf 9371954905720602493000) (lf 8121098345) (lf 8121098345))) (node (node (lf 18144022470673) (lf 3260687) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100905971885) (lf 8264852992934283558928) (lf 139100905971885) (lf 139100905971885)) (node (lf 1089988771729391762) (lf 7527109347266800336942) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114652879) (lf 9298276023513268551766) (lf 17114652879) (lf 17114652879))) (node (node (lf 860217) (lf 3260741) (lf 860217) (lf 860217)) (node (lf 96718788228421268288241712) (lf 9372062961325334003728) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056413) (lf 864791189650931766) (lf 2056413) (lf 2056413)) (lf 2023543)))) (node (node (node (node (lf 873787397950750854) (lf 140204310421687) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 32438747504683) (lf 3490133) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545776) (lf 963870381587218456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16980353229) (lf 963870381587464246) (lf 16980353229) (lf 16980353229))) (node (node (lf 113810124972175) (lf 141304224653501) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 878288798419763216) (lf 11879702673) (lf 11879702673)) (node (lf 119311039013061) (lf 7084333437505344225310) (lf 119311039013061) (lf 119311039013061)) (node (lf 13060808272824844976194) (lf 9371873836529263165504) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 10671579283) (lf 141304358969569) (lf 10671579283) (lf 10671579283)) (node (lf 138001528627387) (lf 927851485340483656) (lf 138001528627387) (lf 138001528627387)) (node (lf 62127843434513) (lf 7527055302971760164908) (lf 62127843434513) (lf 62127843434513)) (node (lf 15772246187) (lf 9371909871923351961676) (lf 15772246187) (lf 15772246187))) (node (node (lf 87046201075363972919820304) (lf 3490077) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576082975) (lf 7896026197850478526480) (lf 34638576082975) (lf 34638576082975)) (node (lf 1108007568621101254) (lf 8265069182209072152622) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16175177937) (lf 1769560) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1677795333) (lf 113643749955258445145505848) (lf 1677795333) (lf 1677795333)) (node (lf 1417261) (lf 3228003) (lf 1417261) (lf 1417261)) (node (lf 46734412128261) (lf 963883575726948376) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351))) (node (node (lf 44532435656719) (lf 14093889002893577273406) (lf 44532435656719) (lf 44532435656719)) (node (lf 7852204085) (lf 878307491057238046) (lf 7852204085) (lf 7852204085)) (node (lf 15772278987) (lf 8855256897381701435422) (lf 15772278987) (lf 15772278987)) (node (lf 7852630117) (lf 9372062987713613070400) (lf 7852630117) (lf 7852630117))) (node (node (lf 12684894365) (lf 9482770506747171569856) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 123156241842260) (lf 68723570860085) (lf 68723570860085)) (node (lf 101553901350691461164236816) (lf 7896071249239915102252) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 130307900154029) (lf 9371909873022863589454) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1008911880453079184) (lf 3440941) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117051) (lf 9371810759746200797200) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526426865689) (lf 9372026949020989390894) (lf 66526426865689) (lf 66526426865689)) (lf 16846348531))) (node (node (node (lf 13624270987) (lf 9445854497302812360888) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 3482023) (lf 130304812884133) (lf 130304812884133)) (node (lf 98530627489893313900199942) (lf 6862972507520915324956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106389051217826615441096736) (lf 9371864826031473524794) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 14027071633) (lf 17114587327) (lf 14027071633) (lf 14027071633)) (node (lf 974903) (lf 927837191689322542) (lf 974903) (lf 974903)) (node (lf 14832738501) (lf 9371810767442782191646) (lf 14832738501) (lf 14832738501)) (node (lf 7986798663) (lf 9371873840927309676616) (lf 7986798663) (lf 7986798663))) (node (node (lf 122606352326799) (lf 3375365) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472891) (lf 1008885487810838544) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506252353737) (lf 9150593961442522431532) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734827) (lf 1080987063388209236) (lf 17114734827) (lf 17114734827))) (node (node (lf 11745419399) (lf 3277119) (lf 11745419399) (lf 11745419399)) (node (lf 7084410014100092207262) (lf 8265105194513416765456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454570696) (lf 8855401024664405458996) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104933028083))) (node (node (node (lf 25840603766799) (lf 68727732084845) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226795) (lf 3449251) (lf 12819226795) (lf 12819226795)) (node (lf 1646665) (lf 7600959364060951412764) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 8855337980866691924032) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5838921759) (lf 70926889525345) (lf 5838921759) (lf 5838921759)) (node (lf 12953526455) (lf 1116992774085738550) (lf 12953526455) (lf 12953526455)) (node (lf 13893197967) (lf 8265105202209998159902) (lf 13893197967) (lf 13893197967)) (node (lf 16175145189) (lf 9298276015816687157320) (lf 16175145189) (lf 16175145189))) (node (node (lf 35736342749209) (lf 3457297) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 9371657637358869921808) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 65426915254343) (lf 9297996778346138517550) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262452797646) (lf 9298240000213807661152) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1450151) (lf 3211591) (lf 1450151) (lf 1450151)) (node (lf 96718788228420168508112928) (lf 819741997224149016) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2056415) (lf 9298023804341949300790) (lf 2056415) (lf 2056415)) (lf 69826975162455))))))
set_option maxRecDepth 524288 in
private def fstP : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e47e484d71f3a13a47cd85930b2a183a83cc42d09be114283bc07b00ee01c426b84df055a3e7407284e9080a3e6c1f085930b2a0c74307507591ba1bb40108f99007a01040018001208e20bc27386b10f621ee4044878105723e8c4b8878b057a0b044a48f95142641bc838907380ee00540765071898a135c29c8f9ca0df000c11f8263045641b63878fa0a07323743768317129a271c01e803f000600040e3871b047a1e2418d84e71f2a02244ba8951131240e4082506b8b0a160c7cd8f9f091e113a11ec0570e3608f24cac05704790c5e0108f99007a00fc001800112e6261c044810509ce15f48238fa50b0a412c189c6ef1f35054e3d986bf0233253451e869e822b04540a98003069625344ca811906160c5c18983191f2e3e547c98251038e015c13f8234869700f401f8003000225cc4c38089010e040c08284e704ce0b5416f82d90afa04b67d290471f2d045601f8153000200f40018115010e25d44a88989020a15f408182d512e2252450980211f3204ac0968f9106963e4c02b81171f3a010416f82d91f4a3e5c13f871b0dda411c46e84e70f0220bc3c585ed098a14e2831c6d90de611847cd45ed885a1a94228411781be135c039411582a6045c1a58f930bda3e941338057038e00f401f800300021c6c376823d047209447ca811511ba1e24273808912e625d44a68951138e2624081810505aa40e62be882f0f621ee481c82b8822b054c08a803d007e000c0008f97065a0b6443b81030f12262482cc4e712a225d404445ed807e000483145e98f061e243c588b70e620d241d8434b822e054c0108f99085a00f400180010696021c4b9894d136a08b438790591f410d2e096811702a617a401e803f0006000413382691f2e17b416a8103130e26244a68951136a271c4ba808909ce0d2c7d290698f6e0aea1a5c2d503ea07b400186ed11ba1e2438682b3057608ac3da834b058a04d44e88a7f1335419e0108f9920cb1c3c82d8fa08bdb045c0a9803f000217b4831c2df0f6e040c830c2bb20bf261c619ca87138d17b6134812d022e054c0108f99007e07d40f88003000217b47ca905b1f421c3c122822b186641764dd85ef0205416e21690598d9a415e2708450a0ab25344da89c70456414e34e82baa09710b42be85830b0a3e7c7cd848f08e930ce1348f9704ce04b408b8153007a00fc0fa81f10006000416f8fa50dda23742f68f9511861e24273808912e625d44a68951136a271c4c4822b020a1a742be82b9105e0b043dc8fa29187000c00086b10e1a20bc115857d137604142f7c959131917b67cb8fa511ba3e442f785ed0bd20cd42028135132e26644b789631516279c46183f5186504b6095807b00423e6401d8173025a3e548258f93038e094402b807700e2135c072829f20a31c6c11c504f85b23272825c12d1f2a045c0a9803d007e000c000904b047e098c7d0870f045626d44a68973130e02240438103020a139c133826905aa15f47cb9047209b0b7c7d2504b82e6045c095815300f600847cc803d0076000c000904b010e25cc4a689b5045a1c343878fa10d9a13843ab80790f3e1e84072504b84ce09a47cb812d1f2a045c0a9803d007e000c000904b057a0b3c7d187b50572271c4a68973130e0224081810509ce0b5416f857d1f4a411e37688dd208d412e09580f4a0931bb40b486410c8a411e41786b10f11411654289b2a08726ec045897992b225e2820c8dd0f1140fe02882551f25093e1278f929fef3fdc7c9503d8e7a1aea81dc30d056940e61608fa2a06f1a541868ff2a06b0b84085503385820ae2818c9b5205f2a1c4b9502d906a2022815c2291f253fde008800d1fed40a632a88370b8d409e11d8f92a04b1ac43f55023950e26d2810c00d09c201da80fc2bd203b0c2c15c501b863e22541c05019819205740df50178d2a0c4415c501588223e42809c84d1f494046388879d0ea9403e0a5808892b725744ad500d88c214d4805c9fd150a284a804d00920163d0c4838e96a01724144858e9aa0133d247a089091d31401e00780eea00b2034801ca752003295c5014fff84723e4a7fec3e71f2d3fee388879d0f093fe63f58fa29fef1c5411c46818d023e4220dc85b0d02106c4a14ff59282175c49e4ff385b20aea7f8c9b51fdf2a1c4ff4fed87de220c1a74feb847a3e4a23bc47f09ce15f422a8f9b085e00d423b4fe98dda13e43cf87829fcf00b4215898513fa041422f814b09ce02ea7f2c31b04693f8e16c8f969fc31a0c20c81c08f5b1eb47d04fdf8f721b2c35d4fdd823e007a7edc7151f413f66003810a9faf13d402e8fc50dde0a0438d8fad0ac61e0a7eac30b05753f4e1db89dd12a226240834807900e1a644054fd1885a112c227861f0d9a22ca7e7cfa1113e3e527e6c6d1085a113a7e5c6df09d200ac2304fc9885a11427e3c47f091a127c7cd8f9f08561b7c015857f08c53f1601a842f0a0a1bbc23c4fc38db21b7c7cd8505085e00d423c4fc19f36123c7cf4fbf8d221a5c39b4fbd8d2a1a7439b4fbb8fae3ee615e80f29f6f10b436c86df1f36141401a848f08f13ed63d988350b06201a7d9c0cd0ad53ec63da869e80c3071c190806104753ebe23f848d092a3e647cf85790889118621584609f5b00d427a80b49f5704f4038408f82a202360468007011d3ea636084c70e5d) (ReplayFast.packedGroup 6 0x271c4a68987021215f42c185851f3e3e6c847c48f08f541ae208840d080a0bfc37682e50f0241ac61590758d921b5410d4c2b885a41e461586baa0d7070c5808707043530ae7d38f950f721efc7d188af110630aa7f2c13d00423e642168041116e234446e8fa71f4a1edc5058fe50afa160c2c28f9f1f36123c077800f08f53f960108f99007e010400280010212262c4c6895512b2280c53b845f100e3e6c41988371f463e7c2478fcc97f310b48354a0b8db21bbc81b8f9b140616144aa8a7510192746280860e93332a14530496980ae09447f241f58e1a1a8c099814d1f2205547cb80850296099c0108f99007a0104001871b0e223e4c7d081f50622091411589b31292284c16282d505be3e9446e83e71f92104426b90711f4e0fd63c78f9c858b1c6c7c980030e1a0c443888fa1048a08ac4db8951139226d44a689871366252452583350e2e00847cc86a320f21ac4355803f0002042415990690d2a15f415e82c11f4a1dc47d188250fe6210c45841f5826605347c881551f2e02140ab814b04ce04547ca840512d207b416a82df07ce23747d241ed9f2e3e5401f8f91080a282c18e871b1f261c6438b80211f321a8c83c86b1027a00040f6812f03ea1d843b883e7058a25344c381090afa4124819860e858b101435a86b10d4600ec4da89c720de0acc15d9069057a1ed47d281d31f460b9417187f1108a086c06e82ae83eb3e4409e803f17f107b67cb8f95007e00f47c8840514160c7438c87170e2200847cc86a320f21ac4355813d008207d40f88001132e26644cd896f12c6259c54589e713a20fd40f689c7129a261c084857d2066183c82488df0589412631b81baa06710b40748576984f10b422785d703750b1674f8e7b176a1e1c82588c1055a037c38388e30f5d07b60fa81ed05660aec3da82c494170f943b88c2692d31c447d0871b1f261c3435586a3026605347c8813d02aa3e5c0a5826700423e6401f80010616087c1ef83e505aa23743b88fa5209604244c28987131625244a689551496271c501896886971ed48194317885a01bc2284199910a3e52099c13304ce01ec01e803f062e0d2c09e813903323e5c0b382691f26071c02b823900d22d620ccd08d05aa41347c8807b007a00fc001800111ba410482484e707ce02241f58977033225544d1434b862e282c13388c31f2e09a47c981c700ae08e41288f9500423e64216834b05b225344e382b3057641a416087b11f4a3e8c37690598da21aea461c8c321190c5e5058267007e000c00086a30d561ac4386871b0e223e4c7d082691f2e41640a28f95048a08ac4da894d130e0c5c16a8102a0b33e8401e803f000600041a588c3129a040c4e38a4d1312416434a4a0b84ce0c2c83e8f9304d2088c10f8f97141641d4841908d807a00fc0018001020626244c5898d12a225544ac8975140629dc04484e72111282e185907d1f26282c83ac1451f8f0c447ca4a0ba1061c447d086a3061641f47c980211f3200f401f80030002040c4c289871312262c4a4894d12a2255452589c712ea280c04484e712d3267483d830b062225a47ca499d8e223e8435586a3085a1e2c3c388d111ba3e9c7d2878f1f3a135c7e3844c92d321f48468fa30f6a185c2f4c2bd056d04ce1338115007a00fc001800120ea040c4c289871312262c4c68949129a25444aa89591496271c51e8975140629dc04484e70bd20c2c83e8f9304d2088c10f8f9721121c447d086b10d460c2c83e8f93025600847cc83111f2a04cc3db82b7057a25a47d18fcd0fe63f1c43e889b1f3a41ec3c78fa692d310b435f86170e6e41ec2628511089a3f1c7ce461790fa22041bf84071f4d04ce7ca87111f421aac35184e700423e640fc81eb000a3e9446e87870f1641ec43e86170266265c4ce896f12d2291c505908d1f461afc7d887330dca12e427484c8a11b1ac435182cf0fe53ec635f8fb0a11300847cc804120823e9481b904b0f1222dc46888071f4e20cc41b8fa31f3e3f34247849f1f363f2c7ce45e9800200fc83a8103130a2524525803d000626244a889750112139c4c3894d138e099c2f48f9304d23e5c84486a30d561ac438687111f421a560108f99085a41a415982bb1f4a0af434a87b511ba3e8c3c387f30f16114443e908b898a1cba81bc00500021b643778f9b0b0a118a2f4c001007e41d408189851292292c01e8003131225444ba808909ce27744c3894d138e099c0e380570e3608e411f825504a23e847ca908b1f2e41a415d90371f4a1a7437685e8a1171c6c844d069210f3e94820c6ed208141d6095826720ea0e6c7cb9083861641f47c982d500f600847cc803d007e000416f83111f4a3e5437688dd07c20fa41f58407080a41247d38f9100aa420c35186b1105e15f40828985129226840d08fc90cb6421626b8f9ca10700847cc803d007e010400180010f021e243c584e7011225c44a489a114260684838865b210301cc83fc5511f3941f60e3823ca0f710b439a9077898a114283acfe30256099c46143458f661e243c188b711a21e2c7d388331106200c4878691068a1f5a81cc70f0d3d230e16a8317129a271c4da80211f3200f401f803b0006000416f8fa50dda237481c8f9320ea15f4082898912a225d404484e70f121e1c35187110e2e1c644618fa1047e09147ca907700aa)) (q (ReplayFast.packedGroup 6 0x3e440f583d9116e04f40108f99007e00043bc88d111ba237c3be8fa71f4a412c084898d12b229dc4038833106e3e8c7cf8fcd01de123c07485a1183d07ae0f8814d1f22052c08a81eb1f4a230c4ce83e30616282c4a689c720d1282e09880211f3200f401f8041000600044b9898713fe022c084903709ce412a4cec11503e205347c881eb1f4a09fc7c9828504ea04c40108f99007e00ec000840508123e5483a8bf90212261c4a689b506222672461c285027a0bac2f6c2fd01e907ae08a827f1f260a1413a88c303e205347c8814b026200847cc803f00761bb40f585ed06161bb4098803f000226744da89b7129a25444c389c902120aec2be87b1105d26760108f9900062656832822c8bdb0f8c202840908223e5483a831115da30aa0f5c6ed04fe3e4c1428275027a00847cc803d0076000c00083c1079a0b8c83a85ed136626d44db8949129a254452589731392022c273877f0f1607ac16282bb056e0c4415e8f9506fe0df443e823f04c63e84387907a8bdb1bb409e80211f3200f40018001133a1dfc273808b0bda25cc188894d1f2a271c4ca87b5058a3e8c00d82cf01e5267601d80211f3241d409e81eb132f1bb40108f99085a41e435d87b90f7e419401d8003045208b411f83111f2a0df41c082cd04361e6c3d188aa858b10b43d887b50589265600182bb056e0c4415e8f9506fa08fc131906d0451230e0f8814d1f22052c08a81310e1a1a8c09e80211f3200fc001800104fe0a143888f931f42230c7d28bf90212261c4a689b5045208b411f824506163e54202837d07c60bf417548c38e223e8413f8f930e1a1ac4355803f00060004461882f0afa04244c3894d136a08a4116824506163e5420283e291871c447d0827f1f261c6438b8775050a09d40108f990d4641e438686b10d5604f401f803b000600041e083cd05c620040848987129a26d44e38229047e09147ca837d057a0b3c15b87b51f452006216857d206620946138f9f0b023e6c23a847d0e120034007821b0252183c324867110ce0b4407946959f4e196c32c8f9d1f3e135c24f844c8bdb00847cc842d007a01040018001011625cc4ba894d12a226d44e38a010576418c34e87b10f6a08b47d18f930da2071c35d43e9838e26520f8c131007a00fc0018001010e040c4ba815794e6262208ac157022a07b646e904c822b07b409e8157022a0b7c7d2904109ce07c40a59083118507b60ab82d5022a04c403d80211f3200f401f80410076000c0008f91029a021c4b88975129225445098989140204142be81ed1f4a200481b8b951b2e1e042b182ad01c907b621686ed20821e0441784e70f161a94838845083c725744c7415782ae23747d288b7022a42340a68f9100423e6401f804100023f943db84e71416412c084898b131a25544ac8a0314ee42220abc115211a05347c8814b026200847cc842d007a0104001800103c60c2c0f68fa50dda41040ab878109ce07ac7ca878b011625c44b98949129a284c4e39071069617b4162d0591f4507b6020909520d2139c4e38789129a27fc81b4157a082139c8354115822a23747d282df00423e64355811511ba3e943b8904b0ebe04c401f80010212262c4aa8a03133a304208ac7111f4200847cc86a320f21c5c35886ab026200fc0fa814b029a3e4408a82d507ce10142088f951f4e22c44428c12822b1aac35881f5029a055c0a58131022a07b41628f9483db3e443888fa10e363e4c38686b10d561a8c1c38003066a10141f2830b03da08b427389b3136e25244a88a4b13921a520fac131007a00fc0018001010e25d44a889890206041416a857d05be04ce4178fa48263045403d813302aa053404281f51f223e5c0a58267026207c616a80211f3210b416f8fa50dda2374820878107d20f9c0f5830b080a103420881f10d921b343d784d70a96112a0f8cf950f161bb40108f99085a00f402086bb0f621ee47d182c1057227144a48a1320e2113482d87070a961eba098cf911f2e099c0108f99007e00047f281e3061642547d286ed208241ac3c08f950f16426c0f581310d4a1af436686d11f423e8c44487b505820aec4e289c71292253453089870fae0424418857d104907ae09e9090826300847cc90791f2a0c2c7c8813d04ce10b401e804103e207ac35d90970f621ee43df821d00ae08e415d8fa304d6045c12a824d138a0b044e08f9d1f4222cc169894912de1afc4448a1314c2265c3ee8c690a7a1844098509b85c610241f3509981ba0a9c0385097861604f40108f99085a00f402086bb0f621efc15d8331138a18043058055024a252408b801f14261424838846b089942560108f99085a00f401f8041000241a44e289c712922534509898713fe042481b85830b0a1e047cf8f9b0f16123c838844aa0d73f9420283e703c60c6c7c9831d063e0c2c09e80211f3200f4020803b0dda410417282e30f021e2c83586c90d9a1b4436a821b1f423e8c12b80dd0f5201e47d384df088e22044558bc6a0d71bb409e80211f3210b483c906b21271aec848c01b01dd41262be90490b0240cc30784fb89f63e6a835c13d00423e6401e80410f621f0415d89c5139225244a88a13136e41c4837904900ee016430741e380423e64216803f008200ec000907d1f260fa41f282ff080a3e54188906b1f4a0bac83481e103c6) (ReplayFast.packedGroup 6 0x3e4401d8f97029e3e6c01e803f20ba026604c80a916b100ee37681151f1e2a6c01980111f36014c0108f99085a00ec144884d206e139c04d850709fe13e40398075027207c461590a90d761e0438286cd0daa0a9c10d884f0f5d213608a8f8f05121bb47c880211f3200f401f84c509ae133c26f8f9d20ba139c04d8507215a3e7c85590a9109a3e9c345865b16bd42ae85581f0a15b00f402080050002160432b845f214f402c29b505d80423e6426f84cf09c2135c37681151f1e10b401e803f0f121e1c35186b10e2e1e2c82e8f9f089e129485388250b1e162c30790ab8272401a82ec0211f32135c7ce84c5007a00fc02080010b02195c29f8a13142e25244a88985144e04242e682d51062209a5adc8cb11b63e447d38f9d0d16196c55a4a9b80423e6421681151f1e014c7cd803d007e42947d28b5b20ba235446d8f91019204f403984cf09be2a6c00f90a181d23f9e073860e96b73e6c0108f99085a04547c78053214a3e94376803d007e01047f380c9027a01cc03884cf047e3f9400d80e901ce425c28381f107b21aec2238b5aa12f00847cc81151f1e014c01f80030002427405a80b31f2e099c140814b05b2427c7c98103212a089282ec8b7022a3e3c01f8001214a3e9446e88cb1f2e3e9c0a782d9213e0fc408183b1131229cc4ee4fe79f223e6c08a8f8f00423e64216803d007e00ec7f3905d0036039c8528fa50dda4284273850709fe13e40f88c2b0d761b243669097089642a442985d5214e20bc3c081dd05120b9a854c03f008200140008825104e15f416a845f21460422853cf9d109a175c7d387af0cb6032c5af5097885a12d4225505d9f363e447f381151f1e014c0108f99085a007c35484508f3f1e7c7d04fe7822a3e3c0108f99085a131426b84e1099e3e747d09097003603a407390a51f4a1bb485084e70a0e07c41ec86bb0d7a1b447d18fe705023e4c387905c9fcf1bb408a8f8f00a600f401f804100021e043c58539142628544a4894d13fa3f9c52684610afa160434b88251f3e1cbc42688811f4d429601f8041000a000436f858505be042423190a3a002262a850c1151f1e00847cc803f0082001400086ed213a3e5c0a782d90206261c4c5894d12aa271c501909f05761a643d887b508c63e8c2be8581104a211e4238f9ea13f0c2c18a8f93050241f284ec0e701d2014c1449041017605941ec509780423e642708fa109ae3e7426281151f1e014c216803d007e01040009077003e3e4c0e286a90d5e1ad435c870f20ba1e243c084e70f1614e45098a15129225344e289fd1fce2934230857d17f2160434886991f4a3e7c3978733105e209412282d50602211c7ca82b705760b9c7d18145057a0c2c30b505d822a3e3c01f80030002099c1448f97062a053c16c905d045942564da8a87130d423604590899426420e5428970a0ef071c02b801ea0e7099c043506d950a288a835cfa720cf23447cb50658d9a3e8282dcf95057a051407950598d461e02521d04b01e52816502869f12b2290a82bc079209705147ca5037885a1e2435184509fcb04f40774fc7885a1b442284c699f3230ae3518fc8984f015409c812895db1ac43bf41f18d4a1efc3e081f0940310b42678059098515462a880e4932b1c1c2a584b4881325d41faca7314010f6635187170e3207c683c860e822b04547cb815505b207c20fac3e3029604120f6c30b063607ae1a58f94826309541288fa11f2a1afc44482c10fad04560f581ed03d6413408a828504ea07ac16a80211f3200ec37683d9027a04c435290751186209a098c1eb022a09fc7c983d908120c2c1e983bb03ea1ee47d1813100060fd47ca899d139225444db906704590fd60f5811504fe3e4c1ec83f508120c2c1e983bb03ea1ee47d187b100423e6409e86ed026200f40018001132a26cc4da89b7129225344a88a4b12e6272404582b909ce0af43bf878b15da309c7d0870f1825309e09e84e104c641ca609c6bf14152bb6216907695673e9c3d38f9c94171ccc397823f10fa0e124cac13d14161a5600a80ee83eb04f437682d5026200847cc800303ea209c07f8831184e3e7c4ca813d007e010434a4a0b80423e64001822d20de1c3c03b899789c23e82204c3d90dda0454142827503d60b540108f990076265c352907503ea10240a583e2932f07ac16a83f507b21bb408a827f1f2600847cc803f132e0f8c20284111f8e2acc615499780423e6483c83d90dda10b40a5816102b607d43df87c10c1e133c22843f587b204f4376811504fe3e4c0f582d5026200847cc803f0082000c35186b10e1a1c440fa88271f42052c07f883107ea309c1f18f9f061608b434ac9b31292288c2e6864b03750fd60108f99000610142088f951f4e09144428229136625245258fc920f6135c1fa43d98dda045413f8f93050a09d40f582d5026201ec0108f99085a00f401f800300023e440a6808703ea25c44b989750d4a1ac435c87b9129225344a88fa3134226d44e38989020a15f4416899d1f2a051434a83d9061608b438790571f410f6637680211f3210b401d83d907c61dfc4cb8a0a8d2b10b41f584070d2a0682505c64502d201547ee4997885a00e4235844e87b300ec1ec8996933b0c441a54997932e230e18280f487b31c141838935084e086c12e82cd03a507ae08a81f1029a))) (q (q (ReplayFast.packedGroup 6 0x20c416c8f9721de43b44a489c5147602647c9827f20fa25a418581eaa1db1afc16a8a1314c2438c7c8813d082243947c9870f013228fc520895112aa26dc4e590eca1df10bc00790a10a0211f2876c99d1f2a000c7dd80f310fa0af415c830b07020f8411f82670451439602b813104fe08e2871c657017e14fc29b878b09ce1dfa05cc4df099e1bcc05c87b90da2210c3f58825111616542c99049a142183c09c80ee9003043421780010f8e04247c7857d006a11ea05ccfa309c23e8440080b89f6305547cb47c7800204342d9c14d020502e67cf8f9d01723e8c53085b28b7716ec3ee45b388fe3f147c784e11f421afc26f84cf00021ed4870894d130e16c4084810b021a17142de81551f221f6c3ea8f97027a0af4160887d082242fc8728f948b631ed423f8fc51f1e1afc379842f000215f42d885b30b4e11d43ed81030faa140415e82c1029605340aa8f951f223e5c0a284190c2e0c7c18e81f1209102e62708fa11f4602e440084c509c23e843e38f91027a137c26786f30002284c871810b029643a42ca859321d63ec47c750eb80a6032401a850501653ec6000810b029604f40028003217e055405e8f97082206ec325853f0a6e1e2c27380850efe1c3438b871b07b23ec48508f93184e28fc1858951136e08b2874c0010216052c21784c5213a3e3c85f8155017a3e5c20881bb0c9614dc27390dfa00e11f205cc4e11f423e8c05c8801929216d651d89c521bd02e67d184c509c23e843e38f9121c6298409e84df099e1ed48738fa30f6a29843e38f91027a1afc05c85ab0b6a03d415e87da8173284c379857d213a3e3c7d187c71f2204f40008103029605547cb8411036e15f409e86f3085e02f406c80dd0a7e14dc3c584e70efe11f405c86a30d621c5c01b882f05c60f3440050e78d7e000432585ad0b5e16943ea81030fb621f4444814b057a3e5420c81bd21cb01b41c250e389c23e844c3894d21c328f44e390df800a3ec43da870d0e1e0adc15d8f9305820c2c0e38057047643761288f948f8f0004086865721b615f40848985130e25244a68a23138e17242e687cf0f8e0ada86dc6f3000242747c7814d20e6040c50990d9950a261284ec42f006a4272839c0030002053405f81030a6e14fc4c484e70f16254405c897520e5435e000810b029605540dc90d581923e3a869c6190d09434644290cf848a1cda866c7890a8a1e02865c10d0cb21732864c0530e42139425d90070165431e2bc86c3088143163f5883121871edc404502d8f6640b2860c0f5057a1edc15b50bf8002042c0a581551f2e10440db50bd89f21e9c05c50bb80a6099c001828105123e4c7cb870f216e261c4a689b5045208fc81590b9a09601c239dc1c70e961cec11c40b98dda1e1a05bc0b7001a02e285bc001021a053c08250b5861a0d2a859c89f08322502858c70f000608a439990af936642b65428a4aa15712f425d8788a1530004828c2d9021540ae8158245206f0a047c9502b847e09147c98053038e41427e9c001021a195c08289851292284c29b853f09ce1e2c3c34bf597ea20545f14c2b84ce09a43c18b5b8e363e4a515c88111123e9c7ca813f1fc100fe001877f0f0e1c3438d8267205500f632a803b8f1e14d2010c0211f3200ec01e803f091f10b4247844a808301047d044d792b228aa08acfa10d9a1142020c7130d7500fe01e81151f1e00ec01a805300423e64216803f1f8a1414377848d08fa01047cb82890176059461590410b3628043c485f316b5010601d86ef022a3e3c01a80211f3210b4282847d0afa00f47e38fa30f6a00fc00082d9213e4184084403d808200f40108f9909be133c26b842d022a3e3c01d803f16b722dc02980350a0a1bbc23e857d16b6032485280b50166099c144814b1f2e0b647e94b5b8c7e3e7c7ce8f910d0e195c5ad859b0aea2ad400f4b5b8c7e2d6c46a85931fce007a01ec041007a3e7a020c0211f3204547c7803b091e3f1201ed0371f4a00847cc81151f1e00ec16f84d71f3a131401e803f008200042c18109130a261c4a4894d1426271c83490a90cae3e4406490a5806a014c282909f214a02d2854c53f0a6e1e2c27386ef213e1e1c852c2891f2d40de0108f99022a3e3c01d8035211e40da84ec50508f9423e379842d0b22423a84bc9411f4d40de01d86f300423e6426f84d7098a10b408a8f8f00a600d401e803f00820004282847d0afa165481b8f9705b2427c0848985130e25244a689a11426288c4e382b3057a4274064813d00e203cc11f9096a13b3e7c7ce8f910d0e195c0a781a10a7e17341f583f10f1620c482ec9431f4d40de029842d051242743c486b5003d3f9602980c9027a01ca54dcfef14792a6654289fc80773e6c54d800f214a3e9401d88dd119622dc7cb8fa715322d667f28f90953300847cc842d007a00fc020814f07e22d647e38fa3206e3e7c228844b0d9a127c7d08f9d1102196c0d0878f122626945178a98a06f00f401f80010b02196408281a1130a2a144d04b59898a135c2708f9d1f42196c3c781a10a7e268c426ca57143100ee7cd8a9b214a3e9401d800f1fc9026600286bf207100ee7c881151f1e2a6c0108f99007a00fc376803b1f2e053c426809916b240da426c1151f1e2a6c7c8803b1f2e053c01e803f109a2d6604d80ab16b1213608a8f8f1536) (ReplayFast.packedGroup 6 0x3e7432a842f098a444c7c8813d226e0b443f3821b01ba09d42068e71079e06f434286370bfe18043c4871b066139c67cf8f9d1f4e195483e83e51f26058418890d31ce144de3f980f3116221c400d86baa26b221435f90bb058220e43da9133939e1f5c4ae8a6a8173008c7d38f9d1f421e3c7cf8655098a051405c9127873e3e8a889c10d21b50e7e167814501e902e635f80b90b6a20e444087b51292292c5308a950e721f5c48b823f057a0fac1be40239f3a3e7c011839f22263e947cb82e11f3e160c00091271f2a0c3483489c7129a261c85b810b22633e440a5815521d743ac7c75127898a3e7c0028fa50b063e5c17084e11f32121c8938fa3225f225c36582632021444e7cf8023073e3e947ce82df2225056e0ad8f90a25b001426284e11f32121c2bc86c3218e27cc4fb894d12aa289453385c70fb6195c895c2bd223144a6377879d0e221e02893d02d218e29b454289f0a24b29cc4e451138b0644947ca91131f46225c3db8001098a1c5427090691f3227144e3848712922534509898714de042c0848809029604342e188311f22104409e893d036e1e2c05e853ea24b101c44f87b721c240b44048fa310621b2c16787f4a1c31edc537894d138e0adc83482bd061605141bf439f9f4a160c7d090e11f2e0e7c88fd11f1f29448e4bb8a5713bd4486001870f048a08aa88fc2e100022ffe186911720d23e4c4e3894d130e042c0a581551f1e00d4282805d050202ea1cfcfa51f2e160c1cf8fa3059e226c88e84159f261c6c0e38fa51f2e0b840a2825100ae01841c28239083210541408f9102ce0ba4086814f17fd44763db82e100060004387831520d2271c4e4894d12a2261c53789b7021620341d5822c873f1edc1708583000240b45378a77129a25644e38a3d131a41a404c90b702163e4c7c88155073e0e8c1c684191f1e0a046c550ada15a261288dca750e7229464aa8a50a2333e4409e80eca1c33e848708f9521f30b7c88b8f9300ae071c16f85830dde1c6c13f907d0f1208e4185850500de01b48348f8f138e25344c390bf21f1445e001870f048a0c448349115a21a08aa889d02d217644466198a6ea1c30514203858300060b7c8708fa3059e226c1bf838506160c6c11f90691f26272c387822b221f25544dc50e1a05a43845438a6ea21b272453989b6a2171afc5258a611f7a1f5a884c8311f75441e39b87390e1a1c3c3c58f9304fe1e02389c7bf0e2621ea882cf8f220700d4379842f0b2a140c23e51018f82164c81950ff86363e4a87ed0a101e543ee09f8f90a1f31f1c7c850f1862208aa872c22b1f25068620c81a1029e3e4285dc7b505820ada839c23f0e7106861f584191f22043432b81a09fa704fc07a45bb8b761f5a522c94d130e04220f6c78b0c9614fa05cc7b506160c6c15d8f93139e02644ae8a4480471bcc0028f9d1f3e131405c8f99090e008c16a90ed1f4615e486389f113e625244a68971138a28ec50a8a2503da3e8400180010f3a1c443c0877f04ce139c2828f8f21c602447c880ff01ee05542e585c91f2e20c43258411128526be3dc88430d96225c3f5471586160c447c981c700ae1c5412a823a907b015c11c40c19f26071c11c402381723e64379842f1f3a3e7c26280231f461ee442190ed104a16540608fa10d96138c3ce88970e221aec3f6893b127a0714165868708220b9a060c6f30f72210c412857d21da3e640008f9f0e421b040608949130a0424085810d02963e44875813d1f1e055485f8f9700da10440dd867b09ca12f425d90ab03d61dfc1e68f95125e0e02060cf990de61ee442188250afa43b47cf8f9d090e13144d08a1303b63e540608f97107a3e4409e81db0e4226bc7c78053019200d42828fab016a0a6c0ee828104ca082417349af83b63e547cb830d000205540858987129a271c15989a9857a03d241ec10d0cae0fb40a7907303423e3c05e8053006a141485d80b481833e6436087211f3a121c37984c501823e4420881eb09ca186430f893e83d7131425e84bb21561dfc133827f0f163e4c12290b083b70b3c44d87ee81831bcc086865720e63e3c02980350a0a0a2405a80bb017a052c7e94023890e008c37988e30042001400180010af2431c4f889f3129225344b889851352285451285b51f421e7438887810efe099c273850503b63e3c3e3808b01223e4405e80c10296055409e90bf1f2e03e420881bd0c96173c29a883d10761e540fd8a5b14fe26ba05cc6f31f3a3e7c27084cf09be3e8405c82d521da3e8c0f590e51292271451d81ed85b21ed47cb80991f2609fc0f6907ca1cb11fc5308fc51f1e1bcc16a90ed1f46000487c857d0b2a164c87290f11f2228f4086814d129a261c08250f98de60b54217882f0d4a113a876c7b91086209a0f5c4e11f42137c26784c51f4607ac2ca859321da252451d90f185b21ed47cb80991f2609fc83e8325064e183a876c1eb05aa288c53090f11f2243962c9859505aa1bcc21782d91f2e43b43da8827106243e400d80e721420f648728f93013229044aa89cb133a3e5444790f6a1f304f435f8fbb10fa22247ca90f50c1e0f6487bc31f10f543d60ad90f3863a309a878c5950afa1bcc217810d0cae1734418882721db1a9435c87bf03e2113c850805508de007a0f5c2d50de64274417882d1f1e1ac435c87b10f7e)) (q (ReplayFast.packedGroup 6 0x1954217882f0b2a206c869909122a21cf43a387e71fbe449c5a68aeb16aa0b6447a82b11f2e2c5c58383bb0f0142467ca8fa70e223f7c0e38afd16aa3e4c16c88eb06223e5c58b8b07077a2b1407b8ab4905f1ee4379882f05aa3e7c7ce8fa70caa10bc26284e11f32121c848813d22263e42848c71121223f7a7dcc6cb1f3e3e747d38655114a0b3c7dc8fa50b0620dc16f915522b63dac7c28f830fda38cc8ab88b911d61ab4358859b1f2e3ac431e83c10f11456e7cf8fb91f4a3e9c16f9155059e22947ce865522b63e64243814504c60e0c1c2830710ca08143848e0507720bb28adcfa505be3e7c1678fcd01ea124409f88651f220c048acc10d1841455e3de87f2a2ab0b3c30c8fd30d1d454e7d38f6f1c4e3db447383011ed21c144324fb9859e229436587b90fe521867cf8f9d00463e9c32a8fa310723ee47d2858310ba21848a985f10be618642cd8f6aa2a73e8c7d38f95110621747cf88391f3a19548a991550bfe18d44578f82a2ab3e8c7d38f95110621747cf88391f3a1954869859b1f06181445751539f463e9c7ca88831f3e20e47ce86551ed63ddc34285ff115d21867dc8fa505be008c7dc885d1f3e3e942c18fa71f4620e404c8f9d0caa00048168a7712b22634084810b021a052c7c8813f10c2453c2cd863503763e1420288b91f2d453e07480ee90c33e7c7ce8fa70caa38ac7bc8f6b1172186434286371f2e1bbc388877f0f1210143a58747079a0e0242ec85d042e21827dcc0230132453c7dc515196a61c4435d514f898a3e7c7ce80051f4e19547d18839229b413489dc4e11f3141362438579218e27cc4a68a250b8e03f42e7503d9042206c5a8903d1f053ee67d180231f4e3ee47ca888301323e747cf8fa71f4620e400284c509c23e6436187b522913ee601180991f723e72820c31f112a1c4a7dcc6f31f3e3e9c7d188390caa001426284e109a2138c0a282631f32121c2bc86c3218e27c44f989f7129225344aa89c5144a299c2e385cf0afa04347c890411f7220bc82688249f731bcc3d887bf0fb643bc7dc504d8602219c10282e6a0831bcc202901b0f6a43bc7dc82b68133008c04c82d5209a0b7c7d2839f07cf0b647cb8fa71f423e5444286f30f7220bc2ca90d3104e21147ce8f9f0caa44ec7d38fa11f2a221437987b9104e211441785930b2a10bc7e686d109be119c1f388b110e241021f3cfa71f3a3e843c78f7f16a61ebc35d827505560f641f3812307c1452e0598f8ea09b02647f18023013241347d38fa11f463e7c41c8f9d0f1e195426286f322963e5444086bf0f6a0b043eb8a6114c629944a4894d12a2271454b8a4f0696245c19c9106a2973e9c7d08fa311023e7c41c86bf000a3e7426287b521be3e648a4c4870af2431c3ea914793ee295c53350df828a1bcc7d38fa11f4622047cf88391f3a195421784df21be165486991470f7e20444558f82a28f3e9c7d08fa311020b547ce878f1f3e19544139147169a3dfc455887310e239b435d82b10e02378c1638866a28f1c143d7820f10cd437e3798fa71f423e8c44082d51f3a3e7c32a842f105e1efc45580b90d0a202e31b90de81733db407e8c548133008c7d38f9d1f421e3c7cf8655000202647cb80b91f4a160c41b88b9101629b45378a77129225344ac8a95138e263448a810b071a41a205cc099004639c405c5141856641b689e8a4a9ce31bcc7cb8fa11f3e3e747d38655085e0e7c7ca888507de4504738859521a641b430f91390d8e452a836cf971f4e3e541f78fa1110a3e743c784e50c1222c48368f7f1d660b2c155841ea28b00c425b51419f2a1ee43798fa11f3e3e747d38655085e131436891410b2a434c8a65141910a1bcc3c78655085e20944188917152e25345269141048a44d67c981c70e361aea893c7b90fca4512836cfa71f3a3e843c79149097a42ac8a382a10d8e1eba738c7b90de620bc4128849108a0b9c2dac42f0406078425b847a8173008c7d38fa11f3e3e8c05c91351f2902e641c8fa1028a220435f85b50f6a252453089a90fad02660118fa71f3e02e47d28e7101323e52738c8370b063e747d0878f0caa22143db880914da29bc4a4894d152a271c48b82b7066e41a204cc4c51f3e3e9c7ce86551f421e3c7d285830132449a1a1cf9f1f4e3e9441b8ee71c4e3da47b58707060221920f5d06d1309026641b87b3205a1afc4408a6d14de25244a68a4b14c22a5451e87390e5e1f5c48b8099047e1c341a18f931f2a071c18d827f046d02e67cf8f9d00463e9c7d080b91f2a44d47d186f30caa10bc738859521a645340f5861f1162182427241eb9f423e643608f9f1f3a121c7d388850f1e19548a48ef50e0e07aa8a6c7b91f4e3e847ca888509be1b448a588b110e221cc35d81c7160e0c447c950418efe410413a87aea2971ee471a881b0fd545267188f7f1f02206c4728f7ca28f1ee43f691458d76206c57e5143859e051426784df0da21fcc07988932141450639c869320f544fe35d801108f944f64a489c49ce31bcc0118fa71f423e7c05c8f95110a44d47d187b9104a2114738913b9f321b040f5d13903d6139289ccf9f1f3a3e642438fa71f421e3c32a86190c3e3bd47bf84b704221eba89bc10d18a539c67cf8fa71f423e5489a8fa31f9a124c23f86d109be1bcc3dc882f05ca20944228849110a) (ReplayFast.packedGroup 6 0x3e741618f9704623e544448651149620f44a485ad0b86261408446519112195c7c8864b00060004262872f0e6e14cc28d902b027a3e3c0aa808912e225d44a4895114c2262487390d684633e7432b8f910c963e8436c86990d2e1a447cd80030002131409f8419131e20bc11883ff10fa187c447883d0e5e1e2c299877f0f0212ec280850504ce42847c78fbb02aa021c8418a6087ff1a6434b869112820dfc3c5830b1416292c4a489c51fe508c62628fa11f3a195c7c88419131e0cd4328864b11c61a6434b869100420014118887d229220f439787370f1a1e4428d81c9004a257c4b0896512de258c4b38a4713ce266c372813503d2075c1ff8c610eea31c2417c2bd121908c61c2837f122a08c47c942c39f3a195c7c88fa10d2e1a442628411131e0b0c7ca8889107a1cdc11f82451f26071c38d882e858713147d08f9d0cae3e44208898f0c961fdc36c86990d2e1a44002813f121a0b0c15e89bd10fa187c44791491f32440441e872f0e6e1e2c11f837d0efe0c7425d89d0907b1a6434880011496293c4a48951130a299441e49bd86fe245487f498f8c961a5c3488001106216b42e18943127e04243c5887d131e1cbc4ae8a548587243415e82c3057e26f241ec83d0fa926f619a8f9d0cae3e4420883870ca2193432588e31f421a643488021000a131438d8f93122a21f48a4802512be25844b2896f12c6259c54589e7133623041fc813518f524564a0878b0bd1243634c869100020adc4e289c71292253453089870fb620f62dc85a5021117a634b869100060e141bf8a0b047e0c2c52a822b12ba26f2011c0011f3a3e7c01188b70bd23e9c32a883d121a24547d28583106e0b7c4038a6f14ee25344ac89c7131a04240868f91066e3e5c860813f2079430616f90c0866f29bc4a689c714da252454a88b70f6e41a415b91391f2a0cdc19f8910a273229420290e0922b20f448680230bd242447cf8f9d1f4e195421786f30fd7026416c873d91ba3e5a04cc7b91f4e245488e8f950e7a3e5c1f787111fbe071457e8099162d1cf63dc8915223a3e5439e8fdf038e2bf47c983d106222c1a39ec6cb0e7a1faa88ec6cb114a0b3c3f649159062444c3888fde921b008c2f490911f3e3e747d38655116e00047d0878f223a3e942c1883705be201c5368a771292256454a898d121a24540858109110a0fac0a5810d10c33e544308f90a23b20f401185e9047323747cb82d91f4e3e747d0878f21223e7c32a88b7098a0e7c7ca888507de244c54a8a97129225344e28a4d223e447435186a90d7a1b44363872f0e7244e4272870f047e182402c8f93116208e43b68f7ea23f0af418682b2a23b1ee4379842f223a20c43f8511d9f4e3e747d0878f22261aec3af911d1c6120f601185e921223e7c7ce8fa70caa00147d18839107a356c88f8fa510ba160c7b5863f0b361814470511f9f2e20e432a88b7223e3e5444183ef12222a544a489c5216944b624390c6a23f3e5c16c86f3107219542178005098a234c88987110d761af43668f99090e15e446a88db218e1344271814513ee42844aa8a6701da0af43da87daa23b205c7be511396a2205c57e4d5b9f3e3e9c7d1883921223e7432a88b7098a3e843c786bf1102243454b894d149a1cbc39c869d0e1a1c3c11f91491f263e640e380570472137c11d876d10ee22ac7bf483d9f3e17a47d38fa31072008c8488f9d0caa22dc41e8d5b1f4a21742c187b31ed618fc2cd80e92259424631c90d29ab7237401148d3901e207c719483d9f3e3e9c7d188391f3a19542628fa10f1e1afc440890d152e2534526872f0e721c34387823f1f26071c417c27f107917a601188b71f3e17a441786cb112e234c7cb88cb1f4a160c16f8d5b207b3e543db830d101a44447f94d5b859e0b7c2c188970f6e20345378263028a25341c189c7061641a2469c8b700023e7c46688d31f4a160c16f87b71ab620347ca8a6f14ee25344ac89c7131a41a415b8109067e0cdc0868f9108223aac81e859a905f17a40118f9f105e3e747d08fa50b0623447cb88b7223e226c16f85830f6e44744068f9314da43840a2805704a2252403889a1017a06826adc40711361edc870880c933f187c3f545e9905e3e9416f8fa3105e3e943d98023116e3e7c2c18835100629dc4ac898d14de25344e380010bd2042a4b6c41910c304fc0dd46ef92da267a2f4c6ef119e23447cb81551f1e42742cd80e90bd203c2417c8cb0045026617f82e680473e747cf80231f4e026443086cb1f723e541dd8fa50b0620dc16f882f212218dc31a8711222638ac7bc88b91f2e1bbc3bf87890e961d1c1e68d5b1eee0d047355113885e1bbc23e90c5001e1f8407850c5885e44fa848cf9f1f4e3e9441b86cb0caa1c448a88f9f1f4e3e9441b842f222610bc84890c4a2a31ec44048a6f129a271c893c71520d142460e28afd06020baa417cf9f1f4e3e9441b86cb1f3a195421790d3105e166c07487bd207a1cf4848911396a2431637786baa1231f9c078503d8f7a455c86282bd14de25343db89c7056d20be7cf8fa71f4a20dc365842f1ed6389c5a0915306021cf43ef88650dd61aea1ddc6cb1f3e3e747d38655085e1bcc3dc83bb104e20942ca90d3105e21f439e8747207a3f7c5a688ed16a920be3dc86cb0fd50eee3dc86f31f721b2c7cf8f9d1f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x250449f878b10621cbc3eb8a4f04a329cc53241c99f3e3e44086865718a904fe01f82d51f463e6c01186d905b23e5c0e48619027e223c495892f105a165463d868683b3133c7cc413f8c323e7c01182d505b23e5c19184071f421b6434c8691000a3e7426281d90bfa1a1c09f84cf1f32121c82690c7106227c449e89490f1627144e8901f04a108c64ae897a83b318640a281d90ce20b0c63841d98c3210bc3438595101507267cf8f9b00463e8c01f82d91f2e0c8c20380051f3a13140e4813f03b2187c447823118e2133c7cc8487209a431c41889f30382250c4a680bd0f16285429f41d985b23e5c1918407000a3e74262893f1062413418d41c99f3e3e6c0118fa3007e0b647cb83231f2204342d881c9099e3e8c7cf8f990af2311a0e4c88f0c3e21f40868fa11f3a131427282d505b23e5c16b81d90fee1b6434c86970d223e6c01085e90e5e1cdc3c6879103921b940fd8a47151a26aa2f4c1452202292c527894912a2261453285e9105a43bc88445e9800215f42ca81052142183c0a590f28b633e7c01182d505b23e5c1918407000a3e74262893f106241347cc9101099e137c20389410f163e8434884c5028a094418f831d0c1e1654280904707a61922128c38107c208fc128826721623e4a191c4070db23e7432586571f220c8c3c589410c3e223c4f3823118e10c8e7ce86571f22192c7d086970d220014262832310fa187c447872f149e25444fa912d1f32440411885b086473e7432b8f91027e192c2038fa1000a13144e8893f057a20c4190831b9f32133c26f831a86431a6434884870af2431c8a387da86371394880823106360b0e3df871721ed08c62ca81610a02192201fcfa31f423e6c0118f9f007e3e540f3c8890d321a4400082c12176258c4e289c71292253453089870fba16fc2d4810883af25544bb403f9f3e3e6c01182311f421b6434c86970d2213141618619107a04fc338803f1f2e075c43e888f125e279c27290a12202183c02a832103ce01c44e2823f1292292c39b4321827e06ac613836501d9079e307805500e23fcc128880083af3e6c118803f1f2e1064338813f0c321fdc7d086d90d321a5c0018f9d03ae1e2c49e883113ce139488081e706163fcc4e48951136e091c7c9906f04560e14395898e848f0c8c190860e83cf0dfc1c082bd04a23e4c15b83151396443c83741d7883204fc0b983350d321a5c3488005098a17a415e82b7138a27244a4895113e2292c4db912d0e5e1ccc443823f07020c2c0e486970042000c01281d712ca24cc4b3899b137e04d463a8fe71921075e0e486970042000c012895f12ca25bc4b38a47133626fc09a8c7710761b940f381d7048d31de0e4800318ee324c7f3c293072e091e11682468bd30e142f482511f2500fe33886190db200fc447892f18f7279c638c4e522020c6a4f3c4bd09761dfa2d8c4cf0637428487a860e807f101c09f8fa10db21a6434b8691000a000c7ce84c513ce1e2c49e883118c20af415b8963138a271c4e4872b129225344a889f1142629844c389b7225a1f6c01f8f9909ce12ec2828f8f0b620e04185831b21c916c60018001098a01b409890bf1f2616c42d582290a6e01fc0814c618d321a5c001838506fe08fc185831b057644547c949e78d321a5c3488005098a274415e82b7138a25244f88a4b225a1ccc7cc823f22020e0418f831d099e183a4e8c37f0bd243fa41ec42f1f3a3e7c7c88687021a165431b847508fe436a161cfa100463e747cf84c505863e5c0a285a7107a10641b98f910f8e26144a489a1034202f405f89999f1e014c038483d898a3e747d08f97028a169c43e86510f8e3e440e080bd107a1e2c4a1883101ea263e15e8962917b05547c7483d8db21a6434b8691085e00043978a4d149e25344a88a1514ca14fc29d847f09ce11d423c857d001e04242e28fba8ca31a6434b8691130a25245258a610e5e1e2c4a188310fae0af432845a78d32169c20c8f910f8e26144c38949129a26844e381a1017a02fc7c7805300e2094415d8801862a3e4a2d3c6990d2200044a0893f07fe1e2c41882bd056e27144e38949129a284c53089870fb61f1c7c881c1017a14fc2de85a702111f1e000810d029e040a161cfa100461a6434b86911f3a3e7c2628407058621f430f888f028a20f441889430f161cbc5258949138a0adc15d82bd06160df47d084c51f3a1f1c7c8806d03811f1e34c86970d221cbc5258949138a0aec4c288010f8e02f48528f8e907b1b6434c86970d22258c15e883c90031b6434b86910e5e292c5268949129a261450a880108fe14fa41ec4c5000a45247cc91010c4e1e2c41e88bc92c71a643488915a2660ada486c999138922f626291071496293c4a489511366299401f8fbb097614047f3483da20208fc1be830b063a0aec4e2894914c2133c7dd860f0b2a43ba328c6990d2e1a444c289871292253452589c70e6e0aec11f830b06f9189e3978a4b129227142d6c9a9056d0b0e7d080231f3a3e7c0a2840712821e2c1c3833511c61fdc34c86970d22008400284c5137a0af415b89c5138e25244a689f11496261c896872f0e663e6443f823f039244041c0831b063e0c747c98241004a137c267895f12c2183c4b789630c4e440c54589e71f1e22f43e383fb1d6908c63fb8fa10d321a5c3488f9b0002) (ReplayFast.packedGroup 6 0xafe7cf8f9d0046066404c8f95000a3e9c32a86d9085e0eec84887ea800b1b2c7cf81c90db21a5c3488897135e3e942c182df20220afc45b88d11f2e08fc2c180050006000426284e104aa3e647c9830f045626cc4da8949129a27c44c38a6f088204242df8806857f08fc3ce871100061314894877f04ce1414037825500da3e3c7c98229136626d44a4894d1426261c87190bf1f2102667cf8f9d0332072401186d9085e0b3c8978fa71f72195445b909101323e942c182df106e201c53689491446432c7e98f9081330b3c452809905b2098c0a28f97070a0efc1c142818ae61aea11cc08b039725cc4a689b5045106667d180230d321a440028f9d1f3e13140cc8fa71072072c7ca8883229244ea0e5cf9f1f4606647d388391f3a195400284c5229a3e7c7d181991f4e3e7401188390d321a4400284c509c2098c0a28f99090e431c190914913e20af443e8949070627147ea41999f3e06647ca80051f3a13142708f99090e431c4f88715129227141a541998332008c34c8f9d1f3e227c16c8f97080e001426284e104c605147cc83850702121c86382bd061627ec05982b883333e747cf81991f2a001426284e11f32121c86389fb016642ea0ccc0230d323e747cf81cb1f2e227c00284c509c23e6424390c713e225244c287c71f2210640cc41cb913e008c34c8f9d1f3e101c0ccc005098a138413181451f320e1424390c7057a27ec15b80b392ba273a01fcf9b00461a5c3488f9d1f3e13147d0803f039202cc45b82391f4a160c16f81cb1f4e424432a878f106e0d0c403863f0b3629b42f986030f7a25242728a4b2286066439741cb84723e9416f8f9f0b0602cc7d0800111a23e5c0e58bff1f29072e01182391f4a02cc46882df1f3e1a6444d81ca847302cc11c88cb01673e7c7ce81c91f42008c34b8691000213141cf8f9505023e9c32a878f110a1cbc5258a4d129225344c28a15007a14fc27380bd057e3e942c182df0216052c0408f8f006a014c05942bf8502008c1cf82bf05aa0f9a15fce71098a3e747d08fa70f1e1a5c3488f95110a1cbc5258949138a1a6415d830b06223e4c13f907c85030e7c7ca8fa100461b640008f9f057e3e942c182df05863e5c186911720d23e4c4e3871b129a261c08581551f1e1414140878885870afc7d28f9f073e3e5487c8fa0857f0e7c7ca8fa1057e3e5c3dc80230db2210c41290ed05aa1a647cf857d00020c3415d89c7139225344a88987136e1f1c08591211f22052c0aa8f93027a3e3c02e90d7006a032430c80b32192119c7e642bf9f3e000401186d921da0b543dc8843104a15f426282c3021204347c8813d057d0b0e34c8985130e25244a68a4b138e0c6c15b833f05750afe01186d921da1ee442188250afa0b547cf8f9d03921a6400084c501ea0af415b89c5138e25244a68a131496261c18d8109021621f4086814b1f2210440db893f127a02f40f641f58f1614fa0f3c5c713e62a1c51241cb9f2e3e942c182bf20be0b0a0e4c47f090e3f347cc41a18da21fca09fc4071f2d00fe7d08f9b004600147cf8fa3007e356c09f8f9503ce06847d282e120cd06864668fe2827f00146ad88b71f463e7c0d08fa50b0620d416f880714ee25644c6813f1236249c87041a1800a232c6ad403f9f463e847cd80231f3e00fc7d281a11f2a0b7c0f341a19f463e947d080230d321a5c3488f9d098a0b7c0d08fa70f1e22040a2862683433e8c7cf8fa5106a3e840118f9d098a07247cb81a10c32188430f81f483433e5c0118fa51f3e20d42c186d9085e06840e585fd0c0612ec4f3859b126611f4715803705dd072e7ce8f97028a3e942c18fa10d3213142728435057e261c4a689c7039621f4161cf971f4a0adc83482bd062a105215fd0b7226242a20d0c0231f4a3e7c41a85831f423e74262813f130a252453089a10d321a440a281f510fa19447dd83730342005405e807083eb169c32b882f1f2210641ff41c99f42008c26282bf03ea186431081c8857f1b6421785fd0c0612ec4f3859b0f4611f423a84cf228907d60118fa51f463e7c7d08f9d098a139421a8145039207d40e5c6db0dc220d434c86970d2200844b1862703960afc3c8802503f6258454489ac83eb21f42038fa51f3e20d42c186d90d321a440008c61057a0adc4e289c7129225345098a61130e1f6c08485bd021a03bc7c880e90ce2166c87441c9880e3e947cf85831f4604fc328887d137a250449f82c70f46218a09fc0010212042c086814b12da3e4201fcfa31f423e6c01186990d2e1a447ce8f9f098a00fc7d3878f107222043978a4f12a229943eb813f05823e5209fc4c51f3e3e740028fa31f423e9c44080230d321a4441c91490d2e1e3c7cc814521be189a01fcfa31f3600fc09f8f95039218647d082d5004613147f188891f3e0c6c0fa841112620b0a18dc6d90d2e1a4439787370f1609147c9827f0e361e020fac2c10d321a440008a4b149e25244a88985138a29941a587dd0fae0c2c2df85a903e90b0e7cf8f910d0e0434881863b1f1e053460341c985aa3f8c7d080231f3a1314161861f03910b0e7d18fa11f2a222401186d90d321a5c3488f9d098a0b040e488b30f7e21c4439882710621f5c5308a65129225444e28a4f133a1cdc7c9823f038e015c11d41c99f463e5416088890d321a5c34881c90822)) (q (ReplayFast.packedGroup 6 0x3e3a11ac2351f2508de11b8f92937f3fdc7d045b38b663e9223dc47b1f35208e4118fa4904320847d2481390263e9240bc8171f49207e40f8fa485d31fdc1c382e887b70f6c7cb42eb8fee0baa177c3870fee0bba1dcc3b91f2d0f461e88f9685c73e941718f96879f0f3c7cb42e59f4a0b947cb43d787ae3e5a1e6c3cd1f2d0f061e08f96927b24f47d349bd9f363f147c740c7818e3e3a4d7cf911f1e40647cb415d9f2e3e440ae8f8e89fb3e6c27e8f8e85133e5c1448f8e89f33e3c27c8f9c806700cc7c7402f805e3e3a01acf8f006a3e6a176c3870fee0bb2173c38705cd103e7d3840f1f2d10367c8840d1f2d105e7ca84171f2109de13b8f8e81a73e440698f8e88073e542018f9684eb09d47cb426f9f2e09bc7c947ab8f563e7206ec0dd1f21038e7c880e31f39035e7ce80d71f1d032e0658f8e81c303847ce42739f2e09cc7c749ad9f4240847cc493f927e3e9a3f6c7ed1f451fce3f98fa28feb1fd47d147ef8fde3e8a4d5cfa720223e821c0c3811f290dfe1bf8f948eab1d547d0475b8eb63e823a4c7491f411d463a88fa08e971d2c7d0422f845e3e4a127c24f1f41095e12b8f9484933e4c1248f9484bf3e5412f8fa084b33e8412c8f948497092c7c9425b84b63e8212ec25d1f2909861308fa084c7098c7d042658e420cd410e82648fc71f8c7d142d38f8a0cd4169436586ca3e521bbc3771f290de61bc8f9486df0dbc7ca436386c63e52167cfa3059e3e52163c2c71f290b361668f9486db0db47ca436186c23e520b0cf9702c23e420adc15b1f2d104e7c884131f2904f609e8f90933b43547c841a383463e424cbd0fb1f2919e67ce86791f211a0e7d38f910d063e7233fcf911f3a19fc7cf40d59f223e3c06a8f9c8bb7176c7cf498f9f2a3e9c7ce8fe11f21218e2d187c50fee218a25ac5a30a16114c25a44b188a610d428584b08daf1f1439084350dad12ce2d18453086a12ca256c5a30a1610d422984ac896f168c21a850b096d11d623a8f9a931b3e647e68fa28bb317647cf4977866a3e643e28fd08adb15b47ce45e18bc23e7a2eec5dd1f3d112e2258f98889f113c7cc46e98dd23e92376c6ed1f4913c62788f9a8dd71bac7cd47b99f461ee47d2473d8e7a3e92423cfa3108e3e922c8cf9b0b223e7a20dcf911f4e106c7cf47538ea63e82313c6271f411d5e3ab8fa08ad715ac7ce496f9f1e3ecc7ce45698ad23e724b3cfab1f211cfe39f8fa08a8b15147ce45438a863e722a3c5471f3915062a08f9c8ab7156c7ce45598ab23e722aec55d1f39137e26f8f9889bb3e6426e8fa089a73e642698f9c89ab3e647ce84d51f411d0e3a18fa089c7138c7d0474f8e9e3e823a6c74d1f41155e2ab8f9c89a313447d044cd899a3e72272c721086a142c27244db9f42136c7ce4965932e3e62223c4471f31258e8428f988aab15547ce45538aa63e7201cc07b08a600e2257c5a308a6142c21a84ae80c33e540308f9284a73e847ca82531f2525867ca90ff1f2d1c7638e8f9284fb3e5c13e8f9292bf43747c942559f2609547d0427f9f2e09fc7c9424d849a3e4a4aecfdb1f2525667cd8f931f1e3f5c7ce423384663e4a02ecf8f00ba3e4a0e3c1c71f2525568328f988da33e8c3688f9892a33e3c7cc8fb71f3d10b62168f98929b3e847c78fa51fd23e7246bc56f0ad611fc24a84e711ae3e6a4a4c4e709e63e6c36f858508c902c60588f8e91bb24343ee45918b223e92413c63d0b422374413494387b62384306816c928323cc4768f230e5a357a49dc93b1f4d235e214844508c22a644f848d192ba281a2efc5df1f3d22f605e808c913f0534082483d84ce09fc7d8808c8077131c01d483b8e861eba417d0ed1f490e161c28f94905b1c3c868482b904e3e921dfc3bf1f2d20a602880830451209628d850f1d95202e4128fa4900320ac7d247eb8dbe11823e3c4b309e612da3d3c70f044d11f623e8f9a8f231edc34f475d8d461a8445c85b18b623e9a1e9c3d31f2d0e0e1c18f948eb33e9446b8f96828b051403b471b8e061c1c3ab46cd885e190c31f8474889b1b3422646f38692098e1318f94889311247cc46518dfa1c1c3c046278eba1a8c3ac43f9802a01c20f7c3f903de0fea2d3c5810b4e3e6a2f4c6ab0d6220922d9c8290d5a20b22d8c7a70efd169e217857d0b0611f4278c6f31f49104621584e708be00ac27c8f8e8193052c09e81bb0372104406488bd1f2d138625d86430c1d133e2fb85f10dda2382265c42d099613c42614477841a084c13244158416084413244078ec21d9c35d43bb8bae0eea1ffc3ff1e52242479043ff920e242c79143e7877a3e2c47b8f7c877b24244788f8087771524342439f81f203dc70f433786160c4411dcf93038e08ea191c34f0643271454289d2863700a42d942c38d2a01da13ec27d1f1d0afe151842683330ef47cb409988ee3e3a01fc2a9084d008e8128752800b3e6c7ce8f9f004600fc0cc81c901323e540028fa70caa0afc7d2858305be20dc16188b7100e29b45378949129a288c4e390cb20d23e4418683371f2d0b0e01186d903320afc7d28f9f1f3a02647ca80051f4e20dc16f858309c2134427191270e223e7c7ce86cb039210bc00089c5138e25244a68a23130e432c0858f91029604f4077800f00361aec3dd90a121de140431a877f08f206e43cd80d9096d) (ReplayFast.packedGroup 6 0x3e5a433cfa11f2e406c7ca405f80be3e3a02dc05b1f1d0c9e7c983271f2d0c967cb83251f250c767cb831d1f290c7e7cb831f1f2902a60548f8e87bb0f747cb40a381463e3a053c0a71f1d162e7cf858b1f49207640e8fa4902b20547d245a188a61fdc2d045d38ba63e7a2e8c5d11f3d165e2d184530fee165a2cdc7f70b46166a2ccc5a308a616622c4cf9b0b123e7a2cfc5a308a61fdc2cf45939f36164c7d243e187c23e5a3e2c5a30f8a238c433485f91c61fdc3e2885e90cb238c3fb85a310c9247e48f8fa6925724ac7d3493392663e9a40cc8191f49206e40d8fa490bb168c3e287f711c62172408c8111f49203e4078fa48baf175c7cf45d58baa3e7a3ddc7bb1f451ef63de8fa28fcf1f9c7d147e18fc23e8a42dcfa710b63e7a429cf9f10a63e92427cfa5109e3e9a165c2cb1f450b267ca82c91f45215e7d188571f4d21267d288491f4521667d188591f3d0b461688fa285170e1c03d821d051504de09b8f9086cf0d9c7ca41439f2a050c7c8414182823e420a4c1491f2904ee09d8f94923324647d3492f925e3e9a447cf95111e3e9a446cfa7111a3e82457c8e30f8a0cd445748939f2a224c7d1488b9f4e222c7d148919f4622447d048a39f42228c7d147df8fbe3e8a1b5c36b1f29226e7ca8fa711363e8a453cfa3114e3e52454cf9511523e821bdc37b1f2922967ca8fa1114a3e8a44acf95112a3e821b4c3691f290df61be8f948fe31fc47d1416d82e601ec1c3816c82cf05cc03d838702cd09ee13d8f92850f0a1c7c74285850a3e5a428cf9f10a23e92422cfa3108a3e9224bcf9b092e3e72248cf9909223e6a2a4c5491f3915862b08f9c894f3e7c2538f9889573e7c2558f9c89373e6c24d8f9e89533e7c2548f9c894b3e7c2528f988abf157c7ce44a39f3a128c7cc4c7b9f423e8c7ef8fa48f831f047d247bf8f7e3e923cdc79b1f411d1e3a38fa08f5f238c28587210f5d152e2a58f9c8f4b1e947ce47e58fca3e8a3f4c7e91f451d063a08fa08d8f1b1c7d146d38da63e8a365cfa30d963e823a2c7451f411b163628fa08d9f1b3c7d046d58daa3e62364c6c91f3131de7e48f9888a311447cc44d989b23e7202bc0571f25014e0298f8e8f531ea47d347a18f423e82138c2711f2531d681b8f8e89df13bc7ce479f8f3e3e72236c46d1f3511be2378f9a8deb1bd47cd44939f32124c7cd449d9f3e12747cd44999f3a12647cd4c719f363ebc7ce4c619f823e62246cf991f3a12347cd4037806e3e6a018c0311f3511e623c8f9a892b3e6c7cf84951f3910be2178f9a8663087419a83308657087419a83870655311e7e18f8e84f33e4c13c8f9685073e5c1418f8e89433e642508f9c893f3e7c7ce849f1f31309e7cd8f8f1f5a3e72455c8e30e421f1445548ad91c60cd43e2872111591c463888fa08e3f1c7c7c9442791c60cd40b9842687870f0c7cb437386e63e521adc35b1f2910964718173070e109249ac9351f4d24de49b8fa686e30dc47ca435986b23e521e5c3cb1f2d107e4718387066a107a0d2c1a51f2106b60d68f90878b0f147cb440b9f2e102c7d344019f2a10047cb4927924e3e9a490c9211f4d0d7e1af8f94883b05cc1c38335083910864718173070e0cd4210442391c60e1c19a817308450dd61ba8f94836706cc7c844059f2a3e442028f96836b06d47c8435d86ba3e52492c9251f4d0f1e1e38f96927324e47d3493192623e9a496c92d1f4d0f261e48f96837706ec7c841bf837e3e420dec1bd1f2107060e08f90837306e47c8456f8ade3e722b2c5651f39159e2b38f9c928b25147d348cb9f4e232c7d248a19f4e22847ca489d9f4222747d347a38f463e9a48ec91d1f4d1a067d386811f3d24a64948fa688333e9c7c884191f29210e7d38fa510863e8a44bcfa71f42225c7d148559f4e3e7c42a8fa291333e9c44c8fa290973e9c4258fa4919b3e5c7d388cd1f49301e7d390131f3d1e767d3879d1f412ffe7d390151f2d04fe7d3813f1f292a267e78fa68f5b3e9c3d68f9c8cfb3e9c7cf867d1f390f7e1ef8f96817702ec7c746719f4e19c47c8458f9f4a163c7cf45959f3616547d248cf919e3e9a46dc8db1f49237e46f8f9682cb3e5c0b28f8e8cdf3e443378f9c8cd73e7c3358f9082bf3e440af8f8e8b1b3e6c2c68f9e89ef13dc7ce466d9f4e19b47ce46699f4e19a47cf46679f3e199c7ce459d8fee168c229859c916b238c3e283350e4222d2458c8e30e420cd445848b38e420cd43e288b2835f06bc7c841b183623e4204ec09d1f1d025e04b8f8e835306a47c840e582e6142c03d80e48a9f153c7ce40d981b23e42067cf91019e3e3a2a6c54d1f39024e0498f8e8ac7158c7ce40df9f22037c7ce40cd9f1e03347ce40db81b63e7204ac0951f1d03467ce80d11f1d291e7d38ff51f3d0f8e1f18f96865f0cd41c3821d065d0cce1c3821d06650ca610e8387066a0ca23e1c7f70f8a1f0a196c387066a0cb2238c4711f3513fe27f8f8e8a0f141c7c7446988d23e6a057c0af1f1d14062808f9a8a1301ec229850b0a1102ae0558f8e813f027c7c7409b81363e3a052c0a51f1d02860508f8e815b02b47c7447388e63e6a233c4671f3513ce7cd84f31f3911ae2358f9a8a0b3e6c2828f8e89eb3e6c7ce84f51f1d140e7cd85031f1d02d605a8f8e87cb0f947cb49d19f4e3fec7d040b7816e))) (q (q (ReplayFast.packedGroup 6 0x2644504848903ee044a7cfc0990f0e037c0df4f9d8132350441dc5b91a791e1e08680991a82062462e8193170601ac41d47858f0e1aac3c2483b813235040c98b83107634ec2a68a809f37350c69c8d470e52189a41dc0991a82060464b818918ba046c0c98b8309ce20ec7cd8ab30ac93e6e04b84950ac6287c82e8c071f3317542c28d3e943f233c0b6906a907702646a08181192e062462e811b03262e0c04b8a810ac6350c4798d490c8e05a204cc099107615842ad8a809077287c04c804710760394156829f1a863474413863b200e187403586871a7215ec2918d36904f325c04288271a75287e04c8a1f1a7e025c7cbc0f9192d026641d8b83030a05f462e8c970c3a18ec04c80bf0d0e02ac2bd8d3b0a3234da04cc83b1706061462e817d192e046c50f8d3f001a01d431d85530a8634dc69d81690131287e41d8635143e174c2e890071a8a34dc540806b170605f464b811b02d205ac0558d3b0a3219f42ac8d4311da352439e8f9587b63e4e16f8d2a950334dc69e8ad31a7210dc2254a1f821a20ee540883b006a3e4c69f8635143e16642cf914f1a7a069c7c78c96943f3e4c69f8a81107600d456986810cfe19dc2e985d11a7a401c6a28d370902287c4aa86d10f92351c45a89969f2703e464b81a7200d2a060d89006943f1744227483b801a2e0c50f8a81192e01d40408d3b0c6e12ec28484731075287e5c1800d143e34ec0408c97034e01c27c8c5bd1a79287e33f8a1f15a6150c2a48d370906112a7c7c0f70b7e34ac40d8d44950300340d381ab00e1287e50f80351812043480381b1034e2e0c64b80f9010229ee69f84731a75287e6a08a1f1a7e16bc6044a1f9a8211bc69b85c1181125262a18d4091af015c813462f886e34f22a8c2ad0aa1185622a84748af717442eb8d3d181235142bd88d70c2a351c3e489490c721d7c34586191a72133c26386cb0eb518566a2861b0d1617fc31c863b1292325c3e788af02ea34a41bc8c5c8af7175c6a28c090ba2350c2bd878f11da238c6a4861b0c721a2a2bdcd451a861bdc17d8d3f1a7a15c43178841150228dc50f89491236351c30a857a9293351469f8d490ff21bb44a1c7b9101518be6a28d430dee34fc3e487cf1a8e34a448d8d490c5e1fe42d986ed0bd220fc17e878114f607745468a8b05ce2302471cd451a7a351c3e486cb0eaa1ac47fc48d79a8a34fc69e892f1246351c6a487c90ff21ee440586a11ff11bee64b863702ea209c62e8d430c3a1a1c37d483d88fe131421b844c8df724cc6a282fb192e248c6a48633125e351c434876f0f3a22fc1f28a8b151a29ec41e8d370df621043e5888906c634a2413c6371812325c0ba8c5d0c3a1a1c0be88270a4634dc41ec5d1107703e469f482798ba2e0c3fbc06b1a711f1e2968d3708ce31843aec5af1a7d1c8637789ea8e373e7c46b8f9c88a725247ce417388a6209c7cb407b91c605cc3fb807b12850cd641e8f9281933e440648fa6807f238c19a8173007d17a62f48fa4862f0c5c7cc44cb9f3a3e3c2658f98899f3e8c7e38f98870f238c1c384ce80473e8c0118fa08d9b1b347cd44778e363e8208ac1151f310afe4718173066a0afa226cf99089a3e820a2c1451f2908763908335043a11da20ac21d066a1c8420a450b91c6142c41d46f38eba3e722d1c6f31f4110462088f9c886b168c21a87c68777238c1dd45b18b623e72809d0ef1f3540468628f9a8687238c2d187f7068520be7d1882f1f4d25b67c88fa712da3e527fdcf9b1f4244a47d34ff7a19a3e727facfa71f4a3e7485e8f8e8e773e8439d8f929fd33e6c84e8f8e9fcf3e6c8758f909fcb3e948828f9a83433e640d08fa29fc73e5c7d08f9520823e92389cfa50e263e827f0c8e30b46142c8484fdf8b46238c28590d2933f267c7d14fdb9f223e5487a8f9691a7234c7d24fd79f363e648808fa49fa7444c7d241db9f2a3e9c0ed8fa29fa33e547d191431f313f3e7ca8fa3223a3e822dac50b0b463e6c21a85b48e2b1c547d042479f26091c7ca40058b46142c00241c983923e8a515cf9114563e727e6d09f1f1d3f2681f8fa09f8b40cc7cc4bf997f23e62247cf9f1f32123c7cd455182e601ec2a84fc39f4a3e5c84d8f909f83418c7d2499588a6168c4ca4a0194023e627ddd0791f313ee67d38f951f4242cc7c84fb7a0e23e620f8cfa503e23e621ecc3d91f313ece83d8f989f6342647c841179f3a3e4408b8f989f5f3e447f28f8e9f5b41dc7c94bf597ea3e927d5cf9f1f4a3e6c8478f989ce341d47cc4d5fa0563e3a1a2c3451f2d356e8438f96847b08f47c94c93a0fa3e4a1f4c3e91f2525a67ca8f9312d23e5a162c2c51f31282e5058f949827304c7ca46179f2e185c7ca4c91a0de3e52098c1311f251a3e2d1817311c6142c34741a7834e3e420d5c1ab1f211a2e471850b02e61a2a342c5a311c6142c342468991c605cc2d186888d1b05cc2d188e30a161a32470c8e30fee0e1c470416b82e60e1c0b546878b4605cc285868682e30e1c03d817082d305cc03d816882df05cc1c3807b02dd19ee7d3867b1f2119de7cf86771f2119d67cf86751f4d19ce7cf86731f3906de0db8f909247248c7d3491b92363e9a1eac3d51f2d058e7cb81631f1d05667c881591f1d23267d388c91f2d23167d288c51f4d231e4638fa691ab23547d248d991b2) (ReplayFast.packedGroup 6 0x30c287851d1a721fa60fc8b82813330242be80990fd235044918d39130614a45c147e99812030c3f482348133302406180991a76264469c8965132a1a043c78d4311c62e0c28c8d3718c2129427487af00a60a8405a48e39812030c47149959812030c6a085d90a3a31847d08b82932330240618d3b0a1e350428988e31705260e60480c3022a34fc16181a31f2d238e6048d3f0fd306ac7cb47cd822a34fc60484af8b5634f2256c4ad043212ba08ac115046b08d4315c13d08e30fe40774115822a08d60618c08822b045423887cd0b2218ac11a8d370ec21dac6a487e91a82148469c892318111fa65678ad303621a042e98d451066239407a8d470fd21f8c35d462b8f9a08d469b8acf15a6350c315852303621a042e98d39022a1e3c6a2859108e2238c38888330e9a1aec3f180f48f9b08d43c3cd371f22302211ac467022b18f45698c090f0e35043158235055a34e42908d3700961c1c4ca84b10baa267428486090bea130408a876b00ee11443d7893f132e22cc36847878c7a1e1c54084bb0a1226723c3cc09009617444c184b48c5735046a185271a7214cc5c1823518110bee258809915a618ac6a086190ba21a042eb8d450f0e0bec25d84e50f411e1e56987af06261d1c23e8d470ed623946a4462b81322b4c4918d3b0a3a2e0c0fc82fb862611f20fccc0901be18a423f8d3b1f1e3504315851b1a860ab4383883b0baa351469e82fb0f0e18443308a3114fe264453e8fa118c2044c6a184c515a207e401088410f921f346a384430e8e27e439c8a2f14a53e86274899c9f1f302406f8629036206ac2e886351f1e325a4c1c70913053e3e6048d3d229e166c7c74f9d9266260e4c18d448c5334ec04c8d370a2e14546a18d41055a18a44de8d3715a612142408681089e142e37f850a8c2b34dc69d8ad30c2a34fa2dbc5430a8a3e742a08d371a8212ec30785731a7a16dc2ec4f9d9a86350443788751a8e23fc84b49238c9608d45c187f783261f1e09e81c08df71eec30742358a8e1bec29682348df7151c05e84bb09ce192c2628acf1a861f1c37d87f70a1234dc29c876f0ec21dac50a8d4910762a1c4918c6100ce29343608fff0e1e1cca3e3c63d0c8a3e5c69f42359a6e139c7ce8d3f046a19147cb42358f1634dc32584e71f3a34fc25d80c30fee14243e3846900d606ec04c8acf15a6019c00f811f01fa05c469583cf07b60f5c6988781046a0c4438883811f3f187c2724f9d9a7612ec31e84670a121fda7cacd371a8215042ab85551a762e0c6a18193008620ec3158f9514be28cc7d14f95853225fe4bf80c48f2f29cc4fa84428f2721b445741f38f2607cc3cb49838b7e34f24bec03305d9248e3a3879d11d2351a3fbc0c313391bee061899d1a8214b46a185151a7612ec2e0847f017a030c04c8acf15a6142418987610ede11ec2be8591005201ac03381bb1ffe052c02885e5811215ee4ba8a731312143616f810a818714345c180c3009634dc2f28d410302148428a8c971a7234ec04f86450af5179604c850d1706030c02585e5018e18a669d8ad309d20c4c23c45e58a1a2e0c061804b0c6e18a4540857b8a1a2e0c04c8acf15a601ac0338c5d003e05d42f28c968a1b02645678ad3030a05f40c980bf18ba325c6a080530c3a18ec086868b0af634dc29285310a3234e46a18d3b126624bc25d801f1a8e351407590a11a7a1f243dd87ee8187030c2868d410302062464b8c5d013e34ec28787f68a1b030c4be8d390c5234ec2868d37021a15ea314c6290c6e027c0508c971a3a05d462e861d0d161bec49183ab1a9125f6314861900d6043462e857b02ea34dc64b863b0d1624cc4978d451a8e26f469e84810f922632314cd430c5204342bd8d370a2e34ec04f8c9702ea209e0358c5c8c53350c69c8f9b0a22148c30d8d3b1a6e18dc4be40c381320394156829f1a8634740618d41104e18ec3148d391f36148c30d8d3712fb1a1c2bd46298c762b3c5698067003e179608f81688187062429387f718b9026604c8d410186179469b80490c52064c0c081891706325c62e809701ca01ac1568d390a4e350a314c5e51a6e030c04c8d410c5234ac07e80f71a7e325c320846f200e068c5c1851d0a5234ec69c80ab129712ec28446298bca34dc024809903c218a464b81bf01f234fc2378039133918a60f085e51a6e030c04c8d410c5234ec28e8b830346401a3c3c7af0e8e23ec6a34629809202ac01c846a8bcb030c04c8d410a5e14845c18d39051f01ac80340c39f3e3e743c380991a820a3c06a80ab170634ec02180c30c5625f44c18a8d13de283c51c865f0bca13b2147cf9d051e34dc25584951f3e1e1c006803903be347480381a31706020c69d854100e90bce4a5800a851f3e7404c847f0bb23e84314804508fe3e7c7ce87870132350469e90071502184408d81a317063e9432f8a31146629fc52f899112fe2974061828f103634ac1798112851f19040b88b8308fe35042d086051f2a35241478d1d07ae3e4a147c28f010634ec2a28d430df223cc3cc40c38152030c1478d1c9f2b3e540b888e109f23e9e559856c9f4b1904316862b1a9234ec40a80ab02e23e527d0c47f1f3a02642f04a7b94fe29f2314c0991a823e84315862914f53e867ce8787013235047d08fa38cbe184469e4fa1808a3e743c38a3114fe)) (q (ReplayFast.packedGroup 6 0x1224716874d1c11184e2d98e2f0bae214c71388f711d223cc6fc8e2d1c520aac20f859f86e20dd407a40618f821efc3588643101e38ac7f484fb0efa1dac6b68e2904d2241c48288f91bf2389c716861b115e183c1b980608527119c14983fb919616ca149c8cb109e210c603846908ce04cc71786b10d4a1efc3e0829303ee0fec31b8937125624cc6fc859f071e0e6425d86191bd232ec091860e87f738bc713865707f6184c49a8df9072e1dbc6b646139c5a425c20c82c11112372c3aa8611839a0b4a1fdc92d125237e4714838f0732149c6f48cbb1c12191409184bb0c3e183a149c467091a15e470f41f788d2119c280873d0b6604cc71787090f621ee43088613109e07dc713864d0cae23045ff8a8b1bf22a344f281ef0582372c16981cd1a5a0a4c1fe82f7183d07de3dc873d1c5e16cc49b892b126637e47168e2910d20a5c45d8a8b151a279452c859f0c321a1c1fd83fd111207dc3ca459f9c5238b435286b10b3e3822309c6550f8a389c18386851bf2186c4758e2c8c231c244188c6109da175c3618e270cb623dc47988e91bf238a420684050f5e0b042e2c7d714c21c5454289c50569170625b89648b6f2a34545459f8e521d4a276cc07119a16ca275c13d036d13260868c1e89732ffc7fe443988561604016845e85eb1b443f8429986021c243e2411390621782022c39b1a6e302414c8d410b8217840898299008a0264559909682270114604839b053235040218099125215b42b280df0312209a022cd49053235044778d4511d2351c4798d43073634dc60480450b82010c69d8631013234f430884b90fce1f94694843905ea15745c181930cbe1f3408944b9853235046a488f31a8602643cf839b1502352414c8d4111d2351c4798d43181202642ae861f170622d40c9848b932e070222ac5fb0b3d0e965428a3b0d3d0e6e14c8d411a9202641cd88f31a8615542b18b8300f218bc09e439b88fe0a6404c839b1f2a30221cdc09900862acc14c856b01be0a646a0845518ba0e6c08d83a488ab0a646a0818918110e6e14c8d4107360e9664b818118110e6e021809915660a642b5804b0f0a34e482e87091a8234ec6a48631013a0e6c51b8a9102ce010c69d863107a622fc4358d30873712e43098a35141a284432e84c9096613aa14cc0431a763524318809907361a0c33683a50aa6157c2b08d391f36350c5c18079097224ac14c8d450f0a1bdc3cc8a59151a283c54584ed0102325c08d816d07ae18a446043a581320e6c3c3867c873702641cd8d430ab2157c540439b9a9202644768d450736154c1d287870ba50e9669b80431a7634fc30a845506250e6e021878b1a9207cc4738d470c3623b46a28099073610e42b087090bae0e9443286ed0efe21c438888b120ad0e961808f9310910e6e021878b1a9207cc4738d470c3623b46a284390bae2174376877f10e20de6455871083e71a84351877e808702643ae8d43008607cc6a488f31a82150c2a48a8083e70e6c021875d1a860264321886d06f207cc6a0890509163514180881711c2217c27c877d07b61c243808d1d192e10e403f854717050e6e021875d1a8602646a38f9b11fe25221bccd2b0c86026443681f31a82122c1bc84f90efa34741cd83a51a62325c1efc12302e10de61bc804310da07cc1ef85b71502187c455874c8b6f31746a080990b6d0f7e43681f31a822b3c56983df091116de2a68b83031a07020f9c61b03e50f7e1bc8c5d10da190c02180990efa17142a3861f0b6e2e0c457831d031a056c1ef45c5813210e42a6807886f321b469580430c4607cc6a0848b115e0dac1bc8d31056234a2245c0430eba350c4828d45159e2b4c3f287df09131ddc3b886ba887334e469e8ad31a6e10dc22441f39a7a010c04c8ad30a86152469c8d37086e20f422488ab0da1010e60481f31a8a10e404c867d0bc2026460481f31a8a10e433e8d410eba350c2a68b830532064c02184891466297c4bf44398132170c2e28d410a9234da0f9c75d013207cc21c8d410a8624ac7cd4439907630220f9c099180e07cc69b8f99092907ce04c867d1a8230243ae8d43008a07cc2a38b83032610e4244c6650bc6198a21cc2990df228cc52f8a5d0f3107ce6a186f9180e21543d980990cfa35044188ad11a723e6c309887d12323524316865d146228cc53f8a5f141229742458489086e10e436f87d514c22a1451d869f0e4a07ca3e6c99313de28e23aec0990a96151454046fb8afa1762317c193181118a63fd8d2a85f700b4232423583ba0b9a04ac09b012a007a0fcc7bd0df50456006807081871ab47fc4099846a0bec6a08099022a238a04cc09905f6350460480c3046a07e447144af82ba02c204cc0991a7212bc3178d36895f026469c82fb1a82302406184af1a76264428885130ba2350c5c1870701b212da257c98304690bee60489950fd22e0c4fc8c09132a34fc2d787e91706026406189231a7618a428d804b1a861c1c17d4099981202642578d41132a1d72257c0991812030c3e68b8314fa12bc69f811503f129f660480c301321f345c181b105851f3653e8d390a261f3469d4a7d895e34fc08a86351a763f7c28f8f9d1a8527e669c898313211fa6294851d1a72248c69d40999812030c04c8d3f022a34ec4ca8d410ba234dc54085190fd1265608a8d3b1812) (ReplayFast.packedGroup 6 0x119c183833a84df071c365895d0d7502e603082d9001211a423380b9079616cc18381368173191403082d9001211a4233826f0172069c39e85b3118604da05cc06105b20024322826f02b611a423382790caa0d041cd80b90e7a20ea05cc6090bea12ec2678883115e02e21cdc13d096e012c0e04341842e0cee39e813684f315343e3426f8cb20fcc0868c2f049f1a342a441378b6604cc38487c50f71002603084670012040616c84ec8013119c23486f905821ed4030846b09ce11fc09b84e110621c2442782d9119a04cc35886a50d721a4c462824f07c62ffc086826f0fb629845318a85150e271451282b90b960c4407f8101001209f2137cbff126e1b0c435848d0c5e0a0a127c26705821ed4273814b015e0f1c01480090d7e1b0c2468493123225d453989c914ca0ae480b87d904de0cec1a0839b049e09e410d4919811a024405e80bf009e3f244b3400984ce0b043da847f0fb629845338a8514ae27144b889f70572024418880030012013c1378279088a0cdc24988e3849a086a462c8cd109e20c416087b503ca0f8443587db14c22a144e282b906220fa2435c92d0e121afc361848d0926238a349c6b90d4a1ac4384883105821ed4234846b06160ae44e589cf14ae278c4dc8a6b0fb61f6434986bf0d8621f42468493118a0794471886b1ff9238e49a893717fe103c3aa810d0cae086c0e68c18918b1a944d58267061608fc113822e90d70f4c7fd44e188ce1384030483d82460cb209bc46708d21be4030846b08fe15e42468493092220f409b44e189c216ca41ec5f50bf217c437c857905b2233441dc1f1026513f613f878087f71a9409942338582070c1698aea826f1be42bc8fd70ca610bc09b83fb046604cc270c2d9119908ce42785791fae0b043da842f0d4a1ae44078c77098a12ec27e801f09c20b64119860f0242049c31787e997fe0f8a119c6010c8a18bc5ff83e31ffa0cc411944fd89ce42843228fe505b213f45ff862f8cae04342c3c14d180913f607383e31ffa0c2c198822f057209e413789c704362a1c0e98a1501d606ec32b80bf0a6d04de1fd86370df215e4329891f126e04cc35286b918ee20ec25d801f0c1e048409382d907c5018631787e908d610bc27e801f08ce11a409b80610c6e161a3f4c46708d204dc32987e909fa018448f81330d4a10bc22885af8c6e16ba41dc63718ee16be25d86192141018609b87e9180e01842d78c210b4a30722d7c5ab0b5e388227ec1370fd2301c384883108ce11a437c86530c5e13cc235847f0d8615e425b804b119604cc35886a50f620a4c15e82c1107620f427e84190cae2e8461080bf02fa02bc65e483d885224cc49b892b107a131c22089f1150a271415d830b20960dfa41dc83b12661e0241ec2630ea920ee27e89350f0113f641d84fd0916195c05f8ba089fb191421784fd014a007c8508149104e070241dc1bf104f195c8ac47e988ce04dc1fd47cd91ba0ada3c9c06d0ea91be63dc88431001197e4a9800a8ca723143df81328b0f1304465813300aa07c22b8d125056d1386260850300b6183a09bc4e118c215c43dc87b1026e13cc23385870ca60adc15e82c10cc9194e23f87b90d861efc3d886a50d62139c4e389cf150e278c50a8a6b0076176c418880f10a638dc32f8653110622bc71a46538ca6199682580f48ca70af43eb887d11ce23ac29a8dfb098a0db43ad458788ce11ac2b884e118c2126c24e81370c5e13cc234865b0f721ec42ed8831101e214c2c382bd0582193e4cb80f48b0f1b0c15b89cf13c629ac3eb890311d223fc4418e011b9e38f416682ab04361dbc0f2457189c2318409b84f300c211a4233847f02662004332865b0c9e194c42386c3106204f407a82bd05261ed42b882b70b0e273c51089e314fe29ac4cd87d711fe220c09a876b18d5199642988470cbe1be43da84e7209603d407782bd002a0adc4e38a87142a00ec3328263097601da37cc8830f2638d2332c643209623543ae465f8cbe187c71a888109c5197e0a3865f1c16189426388a901de005403b826105a5197e7108dcd01ea1f4c3118e3489c313cc32a813700c230842d58e20826f11a42338637026e16cc09987090bae0eec3dc87c506f7187446141378c6e13cc32f86b10d4a1efc3dc87c1101e1994630849d0df21a2c1bd84bb09c204dc3ae479994ae27da3aed0a101dd0dee3ae88ab115e1e641bd837701e91e663b587568f0f265c03c475d8ed61c963a984c70f1e220479546f98c6e199430d86190cee187437c87250f9623f444088830f9237243ad836d1bed1c966118e1118da131c0c281750ea61d6c5d18cc3054e039404f46f99c1e38fc26388830cdb098c3ad46659fbe20e471186638af231da32fc63709e611a423388010bae0eec7ef861d0e12230c3e284cf096e012c32ec0ef0c9b0054039462f89e6018423484670d7204cc40088cb0c5e2bf42eb8af70b562ac2317c1c30036195432d884710a618a607880ef05a6265a149c7b50d861f6c5308a85138a0ada0fbc6cb0ea50186279829308ce2be4234842f00c2195471386371fbe1a14704861b1c5a387c0fb86159102184e2bc895518ed07de3dc81330ee2122463d84c70da10186234846700c2211c3dc880080c307dc149846715f211a4217861300c220042eb8e270ed638a43c788ff0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d417e82e703ba2d6c7ff48dd8d7e0b0444488dd0b7e24523acc2ff046908ce3ac8fe28337063c086865700120b54234846708fe08cc0cd84c51346284c542898515d5268e2738537017e14120cdcb6b029e1ed42738c0903363fa45b08a0f2096015c57b419b942628645428a57130a268c18d819b00a604ac03b4c09817a02fc5d1c05300e92dae3da84e716c2257c507850496c31ed416082b7138e2a1c4c38aeb86361412119c47f0012063c3da810d0cae0b54235842f09ce0b8c57582c1056e271c5438987142a0c6c281805304662bdc30880f484670b0432b81470d0e08cc60c80eb003d2bde03b8071098a02f429b4aeb841a124c0c7800905c60b943da810d09220b5482580ef01ea005415e82cd056e086c4e38257150e01c44c3831b01952b4e12b821a95a325544b28450959f02f44cb83f884bf096412f821a95031e843ab4a7f8e1e25fa46ec6bf0f6a0c3444488dd056929f630c868694cb21cc19547cd8cae10a426390c713e62a1c50a8537017e3fa2106c009031e299453f8205041a085c38487070f9a0b9c466905d027e2ffc16082d30cae043460c47cd8c6e2a043da85790d860b5417388cd17fe24f443e8a7d057a1f32540c6870c36187407a82d305ce04fc466893c94ff063c00482d508fe12dc105821500962a0453f8a7c9503119c2348009031e299425b85b500963fa410a8a80951710642454a8185ce2a0432b810d017e2d7a540cbff0f8d29fe3da8429057a0b4c15b89cb14ae27dc86384c5098e412c131807894fb18dc07a861d0d0e04f2532c00905aa063c41c857905260b0415e82990caa03d47b089970c6e1a320c7c00905aa11a4273847f092a318424e849b0d86063c4188c070bae13ec53284c711022454825813d028e22d432d84e51e4924563da80f5057a2452532c2d5180e0c0440b88310d861c442e28a6504c6412c3c5847101ea1e0414f82cd03ba086a532c7b5180e20c436185c5209603bc5328015098a27ba2e2c7b50582220c2e24a6581de03d400a82bd14720adc13189c700e22a1c05e8a150a71297615e8a3b827a03d251ccc070e2a0e6a519d04b08e128464ce813d02ba06e20c7cc6109360024234846b08ce063c5088504946308fc262807694231ed416a842f09ce283c7d680e716b628440ee82e705fa140427d877d10161efc4fc80f49423071c02b83e91ffe093412a895f0dae0cb43df86ba941f0554014831500a209a415d809113db40bc4e3418f88fe002416a8c610936127424a846908ce10bc27382e505c627b47f4850109f61cf401485e910161a9435c89f9141e1e044718a111442086c15682a708061e8403c84e50c3e18641c083cf031d2886166825d03a528463da82c1056e271c4e589cf150e295c4f18a1512a626e45358a1091c7015c7ff824b11c52846160878b0f6a1b0c21480510622002c89087a11ff6086c44182610fba10fc29c80bd08e1283e01487b505aa099c1e0827f04ea0f5c1e680510436283c16082b7138e2a1c4b980910116053405e81b6941f0b3412e837c847b09fc11e418f941a06e40a68b7716c2196c0c78b6d07820ee409f83e906222daa506c0bd017e06e2504c25b04c2086a4fcc139028e428430787c10aed27be825826300ed27b63df87591015266e09f905c932b05740df4971862a25744b84993951225124c8c2630c4d260e4f789ec92ff0144134822c92e30c2c18a830d04a6409a26ec4dd08a1231653989f490d7195420c472592ca095403b46939922257a030c8770665002603082d900110dee32280a5024205b21b1c37b0d090026233846900121cf40994137949a2a1c50a40098e7a1ee43d8846708d21a4c279800908d6139c23f85b310621c2409b8c61180e175c36183630e4a131425d904b01ea0af41e584e320250f2e3c788810fae298c5438a150a6a14e432d80bd07951c9600a86a50d62412c039807701ea0a9413183770f5e1c921b1c7c10d7210bc1b14587880a05740dd4363803e03bc07884c102920dbc09d83630c1e19141f1413788ce16cc38486a508d21a4c2798009085e21ac09b862f042a12dc22884bb118603c40a485af214219142c3486b8d720024235842f10d620ec00f486b90d612ec004813f08ce11a434985af118a3ff44a488a1202525263b790968b0f05244cb90a10cae04342c38fe4918b119c234869310d616bc07384bb098a002409f84f30f721ec4273847f0c8a42840a4861f212e1e2c462879d0ede0f8418589610e1e252429c80bd038125265098a15150a2a1c4e28a4d05720af460948c58c8a05a4282486b8012119c2d984f308d21a4c43588c492470da403b48c58d7211ac2178709003e1a94234846709f6404c0a48451096e012c039486b801220ee00a86f9a09603ba349c7bf0eb204ca317c2cf058e1f12270d04b00e50f2e4cb8279880a070205cc8a50fe50026030846908ce002416c80b918c21cf413c439b9062211c3da82c111061b0c89982b884f316cc0998831108e1ac43d882c111061b0c3eb8a61150a271415c830b062209fc1f440b980c20b6423380b90e7a16ca05cc0b900c20b64004846908ce20c413c839b02660f8c35287b10f720c2c16088830572273c4f18a6b0fb21f5c2bc86bf12ca31da1cdc06105b21cf21a0c4c5099d0cee2bb860e84f3018416c800908d2) (ReplayFast.packedGroup 6 0x7446574d45840a085c1764d39914a07da177d06b0f010ba6174820105dd2aee5588abb01f22be2149c8a50fd900fe149803f031d2bbe452875491470bf4078403f885e0a4c23484fb0a02119c7f4800909ce00fc45185b5954a12dc2da821505d52a96102821705d5228e38886cb0f6e0b7c2c18d3915f21aec3dd87bd1bee1f8c715883720d61e7444b893b127a0afc3438bfe8fc71f8407a42bf9146138c0fb403f885e0a4c38884690d9613ec2808009007e0afc3f186bb0fe2071416582ea8fc710bc23480090a0213ec38882930d9600fc2338fe9057e12743f1486b857a0df23f1c7bb0f7a37dc2ed80f501de1d7416580150b5e19dc1758dcf00e50afe18082eb038a1aec3dd87e10f7a37dc07a403f89ce119c00484691fd21c44149842f0d9621ac24e84fb05be351401f813d0bb603bc33b801b20261eec35d403f8d961c447f4842f017e0afc35d8ff90fe23f3c552889705960fcc01f8aee88070c2c11e42bf8a0213ec3dd87bd1bee3fa40a686cb0e22176c07780f50eba039c20185af05961f8c33a816907e61d6c15f8cb29bef04e40a3860e9a8b1b2c38888550bae351409e80ef1bd303d400d87e10d7535163658711017e196c5d08afd01ca1aec3d0825b0fbe1d52435c7b71a890a4e149886a9adb0e041be887d057a1f726a4c14d021a05a46014d3f8e120c04431441b84ce09a402b8ffe85330f6c1eb87808527352427d846708d200242738d3f05aa106c41a857905260af416082632096160c14c8867827e2a241c2429985323d6220dcfe910ce41ac3ce8ffb1ada07741eb83cd05821c5417582fd083605346584867893a0b544334dcf83fe0392201d04b04c6100a69fc2df1fd237a469f8dcf20d6014413f8ffa9bd320d42c18e2b0e12218c10a84b69b9f3fa401487b31a7e41ac3ce8ffb04ce35b416082b7138e2a1c4b989190116052c0a686811b9704f45064d6d827e2a245234d3f893a219e36188330b8a098c8258d3f080700544f784e31ada404c20188669adb412c1318fe907f2404c072840510cd352600487b30e22119c2348fe909ce351616d8d38846f071c11b4d4383ba0a2c10782ec9a7f1b0c41985c50df134e60148155141e071c02b8971057609547ff89c704ce2a1c4b98918801300242794b3f823a0cb2575c05700e52b5611490af0e612a063888c7a93eb1cf43888c7b0386086c3d0898584ea1e02004c0090a0916961958b088777225c7fc418f92ca133a004c00915aa063c3dc82d508d2119c21784e708fe140439e8d3d10161c24423865507761e3c4fa86d1150213147ef803d14262a144c28aeb1ed23d7c2d585a495d7195401487610ede1ebc35d8ae3055a2d045548b3f00fe16ac0814a8193ea063c26749f588ce11a40c78d3d0f1e195428084e708fe10a401d84b7098e1b0450b821114e634e457589f51fbe110462985ab1ed10eee0c784670f7211a456a873d1016211c3848d3d0a02002417182e5085e1b2c3888c7b03860eec25b8a090436259454043bb8036195402583bb1fbe2aa4695c0bf16b10eee00b807500e6098c38a83bb160e0f3469543bb8c3a0eea695cae315522c1c03f83cf15892cbe31b8fde92cf02f411f8966943728bc50d4ad59a56063c3dc800908d2119c21784e708fe140469e8655165e13147ef8ad509221b444b2878f007a284c54289b31a7e2d3435d870d16b60c544bf4d3f8ed61d843b787af05561aec58b8ae3072e2d5256ac4c51a7a195423f842915aa1b0401d8a1714e627d400284429a6f0c5453f4ad59a7a19543dc842f04de1c4456a826918f612dc2da8ae304220a2a597c18f085e2cbc3688450965f119c234818f1a7a34ac69b84c7165e12dc1088d3915d534f63dc88431196202a575c78f1e322bac61e4d398f721dac3d7884310152cbe0c787b908d2119c21787090e0e1c0c40588cb09121e3c5974d379a56063c3dc800908d2119c21786cb0e221aec0e28ad51a6312dc10a82e695ab1c443dc86cb0d76071413782130e121c1c145880b11aa2b52695c18f08d2119c63087b9108e202c321842f09f6232c3b587710efa23546988ad509ca18642ed4ad58f721b2c1378c7b1a560c54134875515aa0cac4524d319a621b2c69587569a630554263878f1b3633b41348d2d82e2048c1f44d2b8f7209bc63d8263062a34a6134832b15a932ee4528626831f063c2794c6d8f6a0b0481d4c6b90721f52634c02902aa040a624c051189131760278057189309a40484c1fa0da1cc260ec405182614e429a80bd0c9606f2609ca13142a2a1454389c5149a0adc15e8a0a8b5316a43eb4b6b87b21aea569ca2115a52d8606e821a95ef070c10d420d8a6e066e8448088831f066c09e820d1fae11a4217818f0976111c077801b01ce1404392c3d90e49063e0cd813d041a00240c782e305ca124c234842f0a0213ec5ac80150036039c0398c6903e2037473886ba90d710bc568472583e21aea0c7c4e700120b540c7819b0e4a21ac28245a5989231342d28c52943326dc89282ba90d71ed423f8029141e0554081898b130e295c5438a19138e0adc15d82bd05820c2c4cb805712be2bdc435837c8e4b00240cd820d0e4a063a575c5ab1e2123760ff820f05cd13764aa84dd0083006c85087bf00811c962738505027a1ed416a8a0f038e015c39288dd12be)) (q (ReplayFast.packedGroup 6 0x1edc36f82df005a234415d4dcf82aa40d26e3c14d020d36c611f824500ae01d26d5c04f1f9201d24ecc95d13b135263db858505be2032681c99d00e532e6095807281731b2c05c495b92b6002a526ca87149911a6234869e995f3fbc4e34a9b885615fc3c88a9b08b9324609d807289c3014c270472184aa1c82646c215042e12ca60ecdf700e5306e108821309652d2e85080f08aef10cc2bb4b49861a0b641594afb9bee10cc4fc4af9940e02cc1594abb8afa176a4e7c23f174523464e788d108c129b631e85da8f2f1b04263842b0076403450b80010f2d291638186e90d7528fe42a85da943b225c42a893a93ef225c49d49d984aa1d5a4d9c8970fe9002600484f2919304f40dc487b919221ea4d1ca8514d926265ff81ba895f2674257497b8cae254e08685cc8fe71edc7fc87f310620af44049111056d0b2642c82c90fe921be167864e8e43071c13e895d00ba3ffa2e2ca8513b10c7636588a5059e1fcc0fcc2cf01e203d4073814903f104a6029816302760c7409445b590661712264cbff212d12e641b86551ef911ae5ff905c88d329cc51f4467a24a2772203c89703ed0d0e0e38fea86331b4407c8299803e1aec02a87170c1d040e18a8a1914fd03e636884df08a100fe1348daa80130c6416a80090f6e040c07c803f09f6140423384691fd211ac21785830b6a1b447dd8343027a0a6400d84068687195c086868718950c6608180f9007e119c234800908d611fc3db84fb0a023fa421780290b060b7c57c83190da23eec1a1813d0532101e07380e903f22daa14ccfad01e6014414c43438cae1a1c713431995f6131c3608e0909ca18640028e1f1c4e110c2dc8a4513e5066e83584b8820711fc273846708d23fa401f80f900121ecc41a81030922140418c81c716b6015c2c182df080e34fc174834304fe08f483589691ffe0f3c160819b1bc1101e16f8583106a101a18cc47f09ce119c2348fe9007e03e400487b3106a040c280805109920b5469f80290b060ba45a5834320d621bc00a80e701d235241ec813d17fe3234754812f1cd60aec1e783cd138e272c6818db10f022a1c52b807f0f1628544a989b91f6e002c03b9117192104be1888319025e1c840f7486f801203e4233846b08d23fa441a84c91a7e160c2808b49085e007c02a8d4916b10d0e41a878f0caa22041a18f770f9b186c34244c988fe139c23384691fd200fc07c80090f6620d408184910b060b7c203ce2b10c6132409e88c282071afc21484c70f9a15e4863813d13e227cc4fb8a85150e295c4d98a1514ce00f43ea87db10fa222415e8419070a0dfc11f895f06161c3c028822a81f300fc2338469001211ac23f8c61093a126c07c81028677048c0b641db859e226c0ed81cf8d4a1fd2081c4c709f614047f4842f039e13ec280842f0f6e0ba408181c716b6015c7d6827f047a039c0748fff07a20ee4193824b0f02183c3d78855113219d449f410385aa13ec2808fe900a20a6419d80f501e204f40a381030e2e404a0e7c2df0f6e073c20381c71f5a09fc11e80e903ca0c9c6fb87c316b6238a3e1c2cb01e9101e0288299067603d4263813d028e05342728cb48677093407a42998e1e0af416782b7048a0c4488a424d827a04e40b441cf898e139c5078155038e2d6c02b8fad01ce05c465a84e50c42186430f8a0d19862da40368c951ffe1cac3b78cbe811f02fc04740f981f200fc63086c1093613ec280846708d23fa4004846b09ce093435886b50e2e2d6c3b08771039e01440a3802905aa1ecc174833b017e0534044897514e627242d6424d885e11ac2348009007e318424d80f905d20a640e380571f5a09fc11e8fff01d20f44193824d0f021f0c36b84068533139c23484671fd200fc24d8c61098e03e42178009093a00a4174829908fe0144081813d0e1e0ba416a87b30d82131c23f80ef003603a407a82fd05d607f436b82d30d76307420287c310de1e2c3c788d9148d066e17482fd05d618440ee836d06c20f92081c02905aa139c05f814d0112066c4ba897b0f161e3c53989e320d6262450e87810206268c1e08275032a03945b6429988fe052c1e183d7079e0a641f4878b00a2066c05e80bf027a0704238868112930a9c3d7419b833614e207cc4e708ce11ac00484691fd2318401f86c101f21ac435a8b5b0ee21d8438b87750936127427d8501039e051c2fc87b305be283c19d80bf029a05a45b48cbf1ffa03943c7840e867719dc07a85db10620c1448a885f10fa2ffc52341cf885e404c00f8055067503e60e780f883a302fc0a6808881f300fc630849b09f6119c2348009085e0b7c2638abb01f2139431080f50bee17cc3e186bb03a21b5a07cce09196a03e460d41cf88d6002401f8c61098e126c27d842f05be252435486d703a2073c65784e50c4203d2657cdc70582412c03c8077002a32e24a4c00908d210bc4a485f70be6051c3e190929293119c235800908d23fa401f8c6105be32bc26384fb085e139457a86bb129202f405f8b9d827a19724a4caf5085e2e7465c84fb0a023fa4073901302d223644378879035606a470983e11c22382c47489489973007c03180ee995f119c235800908d23fa4280803f18c20b840aa87b3098e126c27d842f09ce283c0e38fad01ce03a40b88cb509ca32e42fb861f0f86330c35d87d30dae) (ReplayFast.packedGroup 6 0x1dee1ab800909ce11fc36f877b095a15042a6854b080e1b0454d870f00ae01d44af8de10807071c20144078e22101a3bdc47f0012139c0b9802b0dbe11844ff8a87147a271c1ab842b12961b043c8870f00ae1dec2a0854d09ee13bc4fa80730f761ef46fb49f580ae01cc0a389f510aa1fbc4458b4a93eb0af44fa477b801205cc7548f5f098e2c6c3bd87bd05be161417589f90c7a38224fcc2df0b0a0bac2d08e0893eb071c3db8f99056d1dee0048173163610ac23f84e700561b7c23086c113fe2a1c51e87910e1e0d5c42a8a0314ae262c4e387b713f227d4350877b0fe2407c6494b1b897613942f8850893f31edc35387f1057a3e524fac057005644d438184b1009601cc09e82df0b0a26d60a6810a92970d5c42a800902e61c4444b879d03ee29b44a585408feb09d410d435786ae10d6167866486af27d40048357095a152c2a685410a92323460d87f502e600ac273847f136a1c2421a8b1b16b6271416c89f89637091420a8079027a19641f984271a8126d64fa800906ae12b42a5854d0a821fd43dc81730056139c23f89b516b627147d089f9887232bc4fc49b589ce01441888245136927d60048357095a152c2a087f50e2239ac0fb8f9b00120d5c256854b0a92323460d87f513ea1c4437687b904de27141f7841f16362c744828b1893eb05cc3888009095a152c2a086cb0eae3f2411f87b909ce11fc18889b49393183c02a8c1c9373271c4e58a8714ae27fc4dc84610d2e08aa4dacfa1087241544ff43578fea1bb43dc800902e611fc4238f5913ea34a42a0854d0a96211c3dc802b09ce3e844da8b5b138a0d5c4fc82bd13921a9c3f849f9910a0c341f782bb0d32118402b89fd1b6201cc542812b13a60d4a4e2c6ed1389272627786ed1eb2271c54389ff082215f402b880b00e623544fc49b5805601443878311048a08ac4da89b7150e29cc4ff89c908c23e9634c82ba86af1bb47d183571692271639e84fc86af271454289d306ad3e8e028870f06220914115910d05653e8637682d505b21cf44154d29910a00242d284c70f1e142430485f5097622c47958af98e0e1eba4fac7f502e61c4457c85410a9612a425581f7112227d400c843309de15342a087b90dda211c7ac8c1c93eb1c44365875703ee224473589f5059603c24fac6ed0f7209bc18887110d961aec0e181c5043627d414d8d2895f31fd43dc86ed108e3d640048173005611fc754850908622be27acc63d0c86202a57cc6cb108e1ee43f882bd0dda139c13783111eb23e8439e86991056118416a8af89f430af4376842b1eb20ae439e89c710162a1c2be89ff08bd3e760e3827f12d134e63888d388feb00243fa847f09ce05cc01586df08c2280c52b8a750f6e20dc2bf8f9785be20224b3c8b711ea0f9a3fac9670fea259c3888f97114a3e742a0854b03ed3e7638480090962012c7cb85d70baa05cc43780bf0cb616145ef4f9792ce3e5a7cdc7e701e1259e23f800909ce05cc01586df08c227fc5438a3d13fa2a1421586c10f221c3438781c700ae259c4af9027061637824b3c47f00ae071c4e984e7110a259c2a0854d1b6201cc095813d07e60d4c201c30d08050d5e02b83569f330ae416d840286af22146d88073025604f41f9835692cf1b045258a13098e1e3c01d85390e72196c4b347f58d963e5c45282cf0fe93e5e23f800909ce37e27cac2df056d235e0e388d69f271424536c63714d93c466af8e11910a1ce22d2c2111c2107e643988b082e73c44368842d03f213e400484e708fe3e4c0b98f95087227f45428a130b4a210c01e84c508a116963dc85a49f2b05cc78886d103f21ee442385a5859e1fc20b9c1f90dda1ee4788842d0da244d47c984f90012139c23f831102e610e44fe89ff150a2a1c50989c708a2131401e88cb108620ac3f882d5057a0aca0b9c6ed0f7210b43689135062200b421584e7108e1fc415e85a50afa162c22f89ff150e271c5a482b305aa05ca2d2c6ed0f7244d41888d3d10161e3c39e876b11aa16942444f939e22063a7c8c73d0f013e3e39e82890f013c4600484f91ebe3aa40fc84ad108e1bb43dc84ff1e223e3c2638f6105b20b9c41588010ed6232c2e8878f1c1a38c471c84e511f6229c71d4f8f895a211c3dc8fce9e23002427c8f5f1d5207e425688470dda1ee4273847f1e22131c7b082d91eb20b9c415876b11aa232c3c787ef1c1a3dde30f88b09ec313e42638009005a12b4376842b09ce11fc39e882b10160b542be85d108be27f45018a8514ae284c4c5810b021228440c0817d0a6d3c4600484f91d5207e425688470dda1ee4273847f0d963c447ac87f09ebf085410b84b09eb300b421582bd1692271c54389ff08be15f44008f2585fa0b9a788c6cb0e2212b442386ed0f721cf414487810ca212c47fc804b0e8e1d245d14ea9840608142584e6b8dda006c00e8a809c5f22e44024e2d910a388e3c787349c4320c442a88b9100d382e0e38b5b1c15387e35c801e9c23084c25845ad8f6e1b7c16f802d08c227fc54389c70b59382e63a8fea863b071437881e483f311fc004831d0a0e13fc27384cf1bc20c2c7e6828919260c440fc8fd095a310b4568431d8012139c23f831d0d821edc36f842b005a3784230830b1f9a27fc1448a87192628f481c431d8012141c27f84e708fe0c746fcc7151bc3))) (q (q (ReplayFast.packedGroup 6 0x5cc3da8041005628d411c854d0a8212ac25489e300e608fc12b825d12be013c00a8a43057a0b1c1b683610436194418a873d05ca0a141f0465193720ae211cca41209628340208009098e2c6c52f80bd009612c4384823900ee01647c942398e120024273847f02e61ed40158a35047e257c387805114da142438c8a71062a1cf43288267047129c6028802b045626e44db89bb05760fd44bc845f01fe022252fc00900e6005402c8b590a1202fc0a6864516dd2906020809b141928de12887d6813705cc3da840311120b0404d82b90a9a15044e5913d1b62443c4e9879106aa015c65c409b82e6222416087b5001211fc27384c71636100c04d82b9047e09146d889cb16b6015c06080bd03ae0cd2506ca372096098c4f18a3704c6412c0208711001200ac51a847f09ce3aa47af85a51482131426885090c7a190c3228637141a012c07284b103761c2420282e70b6528368258a0d04c601c4464804f029a07445bb90830cb6284c6038a89153528de0b982c10e2a1ed40208009005628d423f84e714720ae44e5900108be15f46588a71146e15342a084f709de2bec03c4a3780821c4400484e7146e13447c94a3788fe29c452f8477146d29c60158fc91519297e4e581d7005636ac0e88a8d079704f403c404189ce11fc0048173146a010427c84c714be3d7c75484ff14e2139430f83cb018e027c036899d1a9212c40a782e705b21c1c64a8cbf0e56330a1e5ca350082139c23f800902e613e42638a5f14e213fc27286190bf217dc8258f5f1d52014c3da86c300e208fc4af870f07963f3417382d906660aec5cd8deb139614cc52887328797412c27c8a3502e6139c39e82890796175407a8f6106da0d8441083e08797131c361847f01ea176c15e88310796301a502c42b140a1182538c4f9098e00247af8ea909c23ebc04f8d4905ce0b645384d4989f2002406384b10e12028439e8f610d62194252fc7b5058222246af84030137234415c906d1f7d010600484f90b4a3d7c51a86ed0a0e13fc029871114be412c13189ef00e2138c06380a1133a026c25887030ca2010439e88cb0cb61a2c21283f1162e2c6400f4a5f82e60b0438a80090a0e13fc3da8a3508fe139c0168a390572272c800845f0afa297c2718cb115f61d72658c6ed0f7e23544054a8d847e26e412a4a5f82e60b0438a87b5057244f44e989cb221e139c23f800911a21a5c38884f91ebe3aa40298a351f5e297c11f82550c22089c1338a8d025601cc07980c7013e039c50486510e7a01840a78cb0951b0d541a6887d11060fac465879d148d2a1e34f89ca91a300b446882b8950b1c3c08c4a73805616146e74a71829e32d2531c14b029a232252fc4771746031c2584a5789761392524c001088928d6004847f09ce28d482585ac948311dc03c8a37809612c251ac00908fe139c2018de0945f0b6c63649e38a9a150403c49e193c627824ebc9e313ad269e4f189a6801728bc00549a5945e269234fca570d3d197e52b865e929f29cc4a74a2794e6289a4f9ca7314e10bce54382f293ab2a1c53149c3950e27ca4e0ca8713a9251e5428946804b28dc0124981946e26024d8ca3714691b9652f86e492d7297c4e14957951a2702372ca490dc91a7e520869e83f726c40fd402592d60092005c9570015253e4a7800a928f251c0054d4180ae257412a80c089bb13c423dc47b001211f21a2c3451ab50c662168318803b007426e4041803a0102097c315025d238e0e388e287370e6c6034d3d8626404a69dce21108d040616a810098bb31740294335866a31d203dc64700f5008e36580229a53447c16746179112185a098c7b5026127d601689f48cdb1b2c3364c918dbe3522646c0551921093e31b824e959f02fc5674c1b8dda2a0217dc42b05f52536388894c9697232c7fa4b1d81ce3f6a379c8b70de50ef648383bc904b14544124a038852431a012c021004911162148444888710a4221444188521102232c42b08c9118e215846288bf10ac22f445d88561172201c311080527165ad89c493fb1bb469e4969885a3eb211ec1c70479132e0e3896880bf017c265444b885a112a226c42d08991126216844888f710bc23d447d885e11f2227c42d089d010e0218d3a83a7070c0e941e5838a0792261c431098511e6217847888eb10bc23a40f9885a03e24fcc3131fd11dee50381e30215114613d827104350d5e1228e2c82e70d5c0b98541099d05ce228800902e6280c3dc86ed0ef6210c69e8f590a12180c2cc477b88a21dec00484e708fe27e4262803d14262a144fe8438953724ec49f878b083202fc29c4a03801205cc4fc84bb0a1218f431b847f1f9611442738a0314ae29d454d8b1d0cae04f42d64b1d8afe3d547b585bf18952a6e2bf8a3d8f6e1b7c4188f9693f30d5c26749c78caa171a228c77b06ae00240b9847f093e1b4421684510976142431e8643138e1ee437688471015271e21686d108a212ec28486450c6e13142738fcb13fa2a1450989c710aa29b24fbc78b127527d616f85850211271e3c785350a72196c6e54791848a271a203c79d080d19b6452866c8ef72b441abc17306ae1dec3dc86ed1196210c69e882b05aa1e424e3c0510e1e43c23c8c47f001200ac273842b0afa117c3c88a0314ae262c085814d0191252e3ce89f68f2300242e884ad0a91) (ReplayFast.packedGroup 3 0x232c0f9444d92ca1132661c7b50582100c15c4cb985760adc20182bd0cc932563768f8e973704ac4d44b77801a0d0a5b7c5770c1d278e37689e29637232c3c04afb84d20892328c7b50582194213ec30b061a09f41a14a9b8056160444fc10d113d278e13382691f210d2e201865d121a0d2a32ec7b5058222243ee409b8012010425685410a9a11fc273843913fe30cc4f184f90136412c32e4a8d85aa0f82538c87d212d278e0b98a6d2096098c4f14a6d8e2a0d2a52fc5810dbe0b7c8164a418f1e3ea251ac8cb180e202a506cc49206208924dcc04b01c9194644187d6847313bc4e440419482412c273847f0012)) (ReplayFast.packedGroup 2 0x6d8c4c51b613f3e80184629f8f1eb47dbc67d0ac93e6e14480b69f332d6c46b4f938bfe18142d048b5916a17dc4564f91956619f42b64f8f8512274683589d09ec3131c76188891dba187c2728609116538b646585b09c43091456a4dcf84e203026e5c78905421dfa6a4c78b0f1e))))
set_option maxRecDepth 524288 in
private def cutA : List (Nat × Nat) := [(2,0xcd02c814408c005),(4,13893181510),(5,0x195021002800c004),(14,0x3981bc0ca04981d80d8044),(16,73733),(17,0x1f80f807803300e806c),(18,0xd68110048005),(23,9195020302),(24,9195020358),(25,11208286222),(26,9060270094),(27,11208286278),(28,0xa6044021c08e00f),(29,0xa802040da0600288138090045),(30,0xa802040da0590288138098048),(31,0x3e015c07802a00fc05600f),(32,0x6783240b0045),(33,0xc0056013808002c),(34,0xfe06002b008002c),(41,1138702),(43,1138730),(45,10403012622),(46,9328476174),(47,0xea065814008800e),(48,0xff05d826807e02b),(61,0x3fc16e09f04081dc04200f),(70,0x21c04e017007802000f),(71,0x4380a204e01f80b804200f),(73,87420906332174),(74,0x19e0c2051024812200e),(75,87420906299406),(76,0xc0056014408002c),(77,13893181509),(78,96217938927630),(79,0x67827c12200e),(80,0x6782bc12200e),(81,96217938878478),(82,0x67827c11600e),(83,0x6782bc11600e),(84,96217938845710),(85,0x67827c10e00e),(86,0x6782bc10e00e),(87,0x6782bc13e00e),(88,0x15c09e048022810c00e),(89,3350835),(90,0x19c0ae048022810c00e),(91,0xce057027812000e),(92,0xf205a01d00d803c),(93,0x19c0ae04f022810c00e),(96,0xea05702b011402a),(97,0xfc07c039c1c8074),(99,9731907598),(100,0x70020004001f),(101,11879456782),(102,9731440654),(103,79723787190286),(104,79723787583502),(105,97316510105614),(106,79719961985038),(107,97316510498830),(108,9731907616),(109,9731907664),(110,11879456800),(111,9731440672),(112,11879456848),(113,97316510498848),(114,0x160091044014404200f),(124,14832009284),(128,0xd604001d80b0037),(129,0xe406d01f80d805600f),(137,0x7003200f2058),(138,94568470151303),(139,0x9c0450140088020),(140,0x31207203501980c8042),(148,0x9b04900f807800e),(150,0x1ac0ce05b02b80ec03e),(151,0x10004101d80ac04001d),(152,0x17405681e00ea02a),(153,0x1fc0f2073035816c076),(155,2990417),(157,10537361468),(158,1286176),(159,0x60820007c03c),(160,14832345120),(161,0x6e8274078020),(162,0x6602b011403c),(164,14832345148),(169,0x6240ee07503681a80cc042),(171,3252503),(172,87421576544270),(173,87421576790048),(174,87415335419918),(175,0x6f827c04000e),(176,0x6f827c07c020),(177,87421576790030),(178,0x6f827c07c00e),(179,0x9f04d00fc04200f),(180,0xde04f826804200f),(181,0xde04f826807e021),(182,0x1bc09f04d00fc04200f),(183,0xde04f80fc04200f),(184,0xde04f826807e00f),(185,13893181556),(199,7785513028),(204,0x6082ec13e03e),(205,0x16c0ae04f020007c020),(208,0xfc07902d00e8044),(209,87421711687712),(210,0x60827c13a020),(211,0x70827c13a020),(212,0x60827c122020),(213,0x70827c122020),(214,0x70830413e020),(215,0x608274122020),(216,0x708274122020),(217,0x70830413a020),(218,0x708304122020),(219,0xc004f0270120020),(220,0xe004f0270120020),(221,0xe00600278138020),(222,0x1c00c004f0270120020),(223,0xe00600278120020),(224,0xe00600270120020),(227,1335338),(228,63777647763529),(229,0x21e06a01700b005600a),(231,0xfc07c03cc168074),(232,0x4380a204e010803c014006),(233,0x7202d01580a5),(235,3285263),(236,13758980164),(237,0x7c02000e803c),(241,3350807),(242,0xe605b02b814e086),(243,0x5140f006002c81580a8048),(245,2826519),(246,0x5401e20e10288130090010),(247,0x28008002080f8078020),(248,0x1e60de06502680ec044),(249,0x7f03c01ca0ce),(250,0x5401e20600288130090010),(251,0x1f80f007503300e806c),(252,0x1fa0dc05d82040da03d),(253,0x6b00d00380180098048008),(262,0xc0051027013009001e008003c014006),(270,0xe905681b407a02b),(279,0x5d82bc15a02a),(280,3350799),(281,0xfb03b01b007c03c),(282,0x5c02dc15e03f),(283,0xea05d02b815802a),(284,0x7d03781b80d20678330120050),(285,0xea05d02b011402a),(286,12482756650),(291,0x3781b80d206502ec07802a),(292,97318389383210),(293,11879686186),(294,0x6f027c13a00f),(295,0x1c20cf06482040b2021),(296,3252597),(297,95115004051498),(298,11610718250),(299,11879686204),(300,97318389776444),(301,11879686252),(302,11611185212),(303,0x3a01700ad05302200d803c),(304,11611185260),(305,11610718268),(306,0x1600ad05201b407a02b),(311,0x1e40e606101d00d802a),(312,11879702570),(313,97318523617294),(314,11879702590),(315,11879702542),(316,0x1c009c04800f8078020),(317,11745419306),(318,0x1d408a01e80ec05400e),(319,11744559146),(320,0x3a81cc0e406b834c1840a2),(321,96218475118606),(322,11745419326),(323,11745419278),(324,11744559118),(325,0x1600af05300fc05600f),(327,13758505095),(329,0x3e01e40e405a01d00d803c),(332,0x3c81cc0e406f03701a40ca0610288124086),(351,0xf007503740e806c),(353,13691617436),(354,0xea07302880e6044),(355,12416622652),(356,0x1f80e405c81d00b003c),(357,12416622708),(358,12148056124),(359,12147654716),(360,12148056180),(361,0xb805a82900ea03d),(369,0x5c82dc0ec03e),(370,0x5b829c0ec03e),(371,0x5c02dc14c03f),(372,12281897023),(373,0x5c02dc14c077),(374,0xb805b82980ee03f),(375,0x1e00ea07302b810003e),(377,0x189021002800c004),(378,0xf807902d00e8044),(381,0x146033015809c047),(393,1892422),(395,0x7202b413a044),(396,0x1e40e606f03481940a204902180e8044),(397,0x11601b008403000f),(398,0x5b02b814e086),(399,0x7d82ec07c03c),(400,2597171),(401,0x4cc0f804001e80e806802c),(402,0x5d826c07c02a),(403,0x7d82ec07c02a),(404,0xbb04d00fc07a02b),(405,0xfa05d80fc07a02b),(406,0xfa05d826807e03d),(407,0x1f40bb04d00fc07a02b),(408,0xfa05d826807a02b),(409,0xfa05d826807e02b),(410,0x10e0578138054010),(411,0xea056022807a03b),(413,0x1bc0bb04f80fc04200f),(416,7785259076),(417,0xea05d02b811402a),(418,0xc005d82e80ea073033815c07502b00f807a01d),(421,0x7503681900a803d),(427,0xb602040da06a028813007a02b),(428,0x6082ec16a03c),(429,0x6082ec15a03c),(430,0x6082ec13a03c),(431,0x7e830417603c),(432,0x5d82d415a03c),(433,0x3e41c20de05c82040b2051),(434,0x7e82ec16a03c),(435,0x5d82b413a03c),(436,0x7e82ec15a03c),(437,0x7e82ec13a03c),(438,0x6082d415a03c),(439,0x6082d413a03c),(440,0x7e830416a03c),(441,0x7e830415a03c),(442,0x7e830413a03c),(443,0x7e82d415a03c),(444,0x1fa0fa0758370102075),(445,0xcf04f822c07e021),(446,0x1800ba05a02b013803c),(447,0x1f80c005d02d013803c),(448,0x1f80c005d02b013803c),(449,0x1f80ba05a02b013803c),(450,0x1f80c005a02b013803c),(451,0xff073837410203f),(461,0x1f207602c011407a03a),(463,0xd605b015003e019),(466,0x30a07203501980c8042),(476,0x6082ec16e03e),(477,0x1f00f207202000e806c),(478,0x1fc0f007002040f2041),(479,0x7f830417603e),(480,0x6082dc15e03e),(481,0x6082dc13e03e),(482,0x7f830416e03e),(483,0x6082bc13e03e),(484,0x7f830415e03e),(485,0x6602b0120020),(486,0x5d82dc15e03e),(487,0x5d82dc13e03e),(488,0x7f82ec16e03e),(489,0x5d82bc13e03e),(490,0x7f82ec13e03e),(491,0x5b82bc13e03e),(492,0xeb06f0348134044),(493,0x7f82dc13e03e),(494,0x7f82bc13e03e),(495,0xde05d827c07e00f),(496,0x1fc0c005d02d815c03e),(497,0x1fc0c005d02d813c03e),(498,0x1fc0c005d02b813c03e),(499,0x3f81f00f007002040e0041),(500,0x7502e815c02a),(506,3252551),(508,94568470175888),(509,0x1fc0e6072835816c076),(511,0x3e01e00e00660204098041),(512,0x6082e407c03c),(513,499771),(514,0x6080f8078020),(515,0x6602000e806c),(516,2679055),(517,0x6082e410003e),(518,0x6082c407c020),(519,0x6082c410003e),(520,0x28c0cf02b0140090047),(521,0x6082e4078020),(522,0xad04481b407a02b),(523,0x6082c4078020),(524,0x608200078020),(525,0x1d40ac05100fc05e00f),(526,0x1820b805800fc07a021),(527,0x1820b8058020407e03d),(528,0x1820b804080fc07a021),(529,0x1820b004080fc07a021),(530,0x1820b8058020407e021),(531,0x1820b8058020407a021),(534,1597508),(535,1597510),(538,950332),(540,0x14602c8138090047),(544,0x28806402a0130090045),(545,0x288064026012008a004),(546,0x28806402a012008a004),(547,0x728334192044),(548,0x720330190044),(549,13691846724),(550,13422657604),(551,15302459460),(552,0x1d00b8057829011002a),(553,0x28c0cf03b8140084006),(554,0xd706981dc0b2047),(558,0x28c06602b0138090047),(559,0x28c056027012008e006),(560,0x28c066027012008e006),(561,0x28c06602b012008e006),(562,0x28c06602b013808e006),(563,2613555),(564,0x31a07203501980c8042),(565,0x3f81f00f0070020007c020),(566,0x73835c192046),(567,0x6b832410e046),(568,11544002704),(569,0x6b833c10e046),(570,0xe606b0338190046),(571,0x1d40e9066032415806c),(572,0xe6067032010c046),(573,0x73035810c046),(574,0xe606b033810c046),(580,0x1fe0f2072033c1840a2),(581,0xe00600240078020),(582,0x64814008c044),(583,0x66016008c044),(584,0x74832408c044),(585,0x64822408c044),(586,0x6481600a0046),(587,0x7483240a0046),(588,0x6482240a0046),(589,0x7483240b0046),(590,0x6482240b0046),(591,0x6481600a0044),(592,0x7483240a0044),(593,0x6482240a0044),(594,0x7483240b0044),(595,0x6482240b0044),(596,0x7483240b0050),(597,0x6482240b0050),(598,0xc902c814408e045),(599,0x15c08a04300f804000e),(600,0x1d00c9044014408e045),(601,0x1d00c9044016408e045),(602,0x1d00c904401640a2047),(603,0x1d00c904401640a2045),(604,0x7c03c01c008103b81c00b2051),(609,0xea067033019608a),(612,0x3f81f80f0070020007c020),(613,95661672857642),(614,13758980176),(615,13691158596),(616,13758980204),(617,0x6e83340a0044),(618,0x6681b00a0044),(619,3318105),(620,14832738384),(621,13758201936),(622,0x6b02180ec046),(623,14832738372),(624,0x66024007800e),(625,14832738412),(626,0x1b80cd06501b40a2045),(629,0x600278120020),(630,0x1ac0b604001d80b003e),(631,13893197904),(632,15503114310),(633,13892190278),(634,0x67814008c00e),(635,14966972496),(636,13892190222),(637,13893197894),(638,0x1fc0f0075039807c02a),(639,13893197838),(640,14966972486),(641,0x6f833c08c00e),(642,13892108302),(643,14966972430),(644,0x1bc0cf065014408e00f),(645,0x1e20e506682c0102051),(646,0x11603b815803c006),(672,0x678334192050),(673,0x70833c19a050),(674,0x78833c19a050),(675,0x678334122050),(676,0x70833c192050),(677,0x78833c192050),(678,0x678324122050),(679,0x70833c122050),(680,0x1e20cf048822004200f),(681,0x708334192050),(682,0x788334192050),(683,0x668324122050),(684,0x78838419a050),(685,0x708334122050),(686,0x788334122050),(687,0x788384192050),(688,0x708324122050),(689,0x788324122050),(690,0x1e00e00670330190050),(691,0x1c00ce0660320120050),(692,0x1e00ce0660320120050),(693,0x1e00e00670330120050),(694,0x1e00e00670320120050),(695,0x1e00e00660320120050),(696,0xc681c806c034),(699,0x7903581a6092),(701,0x10f03b815803c006),(707,0x1c009c01f00f004000e),(708,0x6b834c0b0046),(709,0x6b834c0ec058),(710,0x6f835c0b0046),(711,0x6f835c0ec058),(712,0x6b81d80b0046),(713,0x6b834c0ec046),(714,0x6f835c0ec046),(715,0x1bc0d706901dc0b2047),(716,0xde06b83480b2047),(717,0xde06b83480ee059),(718,0xd706901dc0b2047),(719,16980123708),(720,0xde06b83480ee047),(721,0xad03e81b008201d),(722,0xc9058814408e045),(723,0x6702180b2057),(724,0x17403e01d40e406402c815c0aa034),(726,0x9c03b8138090047),(727,0xfa070833c19a093),(728,0x1fc0ea0730338100050),(729,0xfe07c035816c076),(730,0x2040ee075036019007a036),(731,3383679),(733,0xba01f00ea0720320164092034),(736,0x3a019a0c904401b00b2051),(738,3187007),(744,0x70835c192058),(745,0x7c83841ae058),(746,0x7c835c192058),(747,0x7c8384192058),(748,0x700358190058),(749,0x7c03801ac058),(750,0x7c0358190058),(751,0xf80700358190058),(752,0x7c0380190058),(754,0x3b815809c01e008003c014006),(756,0xfe07c03ac1ac076),(758,12416639132),(759,3318039),(776,0xb805a82b40ea03d),(777,0xcc03a81b00b2055),(778,0x19808103e81d40b2055),(779,0x2e816809c03e81d40da03e),(787,0xfc078033015806c),(788,0xb805202480ea020),(789,11543904288),(791,0x1f20e805a82040b203c),(806,0x660270126090),(807,12080087072),(808,0x2e808103c01d40c803d),(809,0x1f60e606b02d8100076),(814,0x2e807503681900a803d),(815,0x191021002800c004),(817,0xe406601d40b2055),(818,1474620),(819,0x70837c0b0050),(820,0x70837c100058),(821,0x70837c0b0020),(822,0xea06601d00d803c),(823,0x70837c0a0020),(824,0x70837c100020),(825,0x7083740b0050),(826,0x708374100058),(827,0x7083740b0020),(828,0x7083740a0020),(829,0x708374100020),(830,0x7082000b0050),(831,0x7081600a0020),(832,0x7082000b0020),(833,0x7082000a0020),(834,0x1c20de06e02040b2051),(835,0x1c20de06e01640a2021),(836,0x1c20de06e02040b2021),(837,0x1c20de06e02040a2021),(838,0x1c20de04081640a2021),(839,0x1c20dc04081640a2021),(841,0x12a05680f0074005),(842,1278091),(847,0x32207203501980c8042),(866,15638241388),(867,15638241396),(868,15638241348),(869,15368880236),(870,0xff073037c190046),(871,15369281644),(872,15368880196),(873,15369281652),(874,15369281604),(875,0x1d00e505201d40da045),(882,0x352076034019c08c026),(884,15638257782),(885,15638257734),(886,1892470),(887,3514653),(889,0x1ca0ce03f81dc0a003f),(890,15503515718),(892,1196092),(893,0x7003200b0057),(904,1925228),(905,0x1fc0fc07d82e80ec06c),(906,7248257083),(909,0x78038019809003301900b0054028011400c004),(910,16846250026),(911,15772246058),(912,59377788993550),(914,0x1cc0e406f03481940c205102680ec044),(925,0x1e20cd05702280d802a),(926,17113727038),(927,0x75833415a06c),(928,0x7e83c41ca06c),(929,0x78839419a06c),(930,0x78839415a06c),(931,0x7e83c419a06c),(932,0x7e83c415a06c),(933,0x78833415a06c),(934,0x7e839419a06c),(935,0x72833415a06c),(936,0x7e833415a06c),(937,0x1f80f0075039019806c),(938,0x1f80f0075039015806c),(939,0x1e00ea072033015806c),(940,0x6082dc15e03f),(941,0x1f80ea072033015806c),(942,0xfa06f037019409c),(957,0x14702b00d803c006),(962,0x7f03c019c0ae),(963,0xcc0560240078020),(968,0x12a03680f405600f),(969,0x3f01e00ea072033412206c),(971,0x10207003681980c0051027012008e045),(972,3285317),(973,16175145068),(974,16174284908),(975,16174121040),(976,16174686316),(977,16175145088),(978,16175145040),(979,0x25406d01d00b805802b),(980,16174686336),(981,16174686288),(982,0x7882000d8050),(983,0x1e20e805802040da051),(988,16308420724),(989,16846315636),(990,16309182580),(991,16846315638),(992,16309182582),(993,12416417908),(994,0x1f20e805c02040ea059),(995,0x700300120020),(998,0x1fa0e106f02040b2051),(1007,0x7e83e41e6074),(1008,0x7c83cc16a074),(1009,0x7c83cc138074),(1010,0x7e83e41ca074),(1011,0x7e83e416a074),(1012,0x3f81740b604f020007c020),(1013,0x28c077027012008e006),(1014,0x1f80f80790390168074),(1015,0xfc07c03c8168074),(1016,0xf80790390168074),(1017,0x7e03c81c807703a01980ac036),(1018,0x3a01700af053029011003e),(1019,0x1c00c00480184032011),(1024,0x1f00f2073035816c076),(1027,0x2ec07e03c01dc0ac036),(1029,0x1fc0f807903981ac076),(1031,0x7f83e41e6076),(1032,0x7c83cc1ae076),(1033,0x7c83cc16e076),(1034,0x7f83e41ae076),(1035,0x7f83e416e076),(1036,0x7c839c1ae076),(1037,0x7c835c16e076),(1038,0x7f83cc1ae076),(1039,0x7f83cc16e076),(1040,0x79835c16e076),(1041,0x7f835c16e076),(1042,0x1e00cc06401840a204f),(1043,0x1c00b602c814406c021),(1044,0x4a80d404f01600ac02200f),(1045,0x1fc0f8079039816c076),(1046,0x5b010206d032013007a02b),(1047,0x1fc0e605b02000ec074),(1053,1138748),(1054,0xfa05d827c07e03d),(1057,0x7c82000ec074),(1058,0x7c83a40ec074),(1059,0x7c81d80e8058),(1060,0x7c82e40ec074),(1061,0x7c83a4100076),(1062,3285329),(1063,0x7c82e4100076),(1064,0x7c83a40ec058),(1065,0x7c82e40ec058),(1066,0x7c82000e8058),(1067,0x7c82e4100074),(1068,0x7c82e40e8058),(1069,0x7c82e4100058),(1070,0xf904081dc0ea059),(1071,0x1f20e805c02040ee075),(1072,0xe00600278078020),(1073,0x1f20e805c01dc0ea059),(1074,0x1f20e805c02040ee059),(1075,0x2d015809c04001b007c03c),(1077,0x1800ba0560270078035),(1079,7785119776),(1085,0x3f01f60f207502e810003e),(1093,0x7e83ec100074),(1094,0x7e83ec10006c),(1095,0x7e83ec10003c),(1096,0x7e83ec0e806c),(1097,0x7e83ec0e803c),(1098,0x7e83ec0d803c),(1099,0x7e82000e806c),(1100,0x7e8374100074),(1101,0x7e82000e803c),(1102,0x7e837410006c),(1103,0x22c05902b008401e006),(1104,0x7e837410003c),(1105,12416639122),(1106,0x7e81d00d803c),(1107,0x7e83740e803c),(1108,0x7e83740d803c),(1109,0x1fa0fa06e02040ea06d),(1110,0x1fa0fa04081d40da03d),(1111,0x1fa0fa06e02040ea03d),(1112,0x1fa0fa06e02040da03d),(1113,0x1fa0fa06e01d40da03d),(1114,0xfd04081d40da03d),(1118,0x21c09102700b803c00f),(1121,16711622812),(1122,3252549),(1123,17114816640),(1124,0x700278120020),(1125,17113809014),(1126,0x7f82000ec03e),(1127,17114587264),(1128,0x1c80cc04e024011c074034),(1129,0x3fc1e60e003c01d80c0036),(1130,17114816630),(1131,0x7502e815802a),(1132,17114816574),(1133,17114587254),(1134,12282372159),(1135,17114587198),(1136,0x1fe0fa06f02040ee03f),(1137,0x3a81d00b8057029811002a),(1158,3055923),(1162,0x13807c03c01d40c8036),(1164,0x8701b00a204e017007801e006),(1165,0x7f83f41c2080),(1166,0x7f83e41e2080),(1167,0x7f83e41c2080),(1168,0x7f83e4182080),(1169,0x1fa0cc05d827011403c),(1170,0x7f83c4182080),(1171,0x7f8384182080),(1172,0x7e83e41e2080),(1173,0x7e83e41c2080),(1174,0x7e83e4182080),(1175,0x7e83c41c2080),(1176,0x7e8384182080),(1177,0x7c83c41c2080),(1178,0x7c83c4182080),(1179,0x7c8384182080),(1180,0x788384182080),(1181,0x1fc0fc07c03c01c0080),(1182,0x1fc0fc07c03c0180080),(1183,0x1fc0fc07c0380180080),(1184,0x7c03801980ac04081fc0e206d),(1185,0x1fc0f807303580ec074),(1186,0x1f80f80780380180080),(1187,0x185021002800c004),(1188,0x1e20e805682040da051),(1189,0x1fc0f807002000e806c),(1190,0xae03b01b00a000e),(1191,0x18d021002800c004),(1192,0x77033816008800e),(1193,0x5600f006002c8158090021),(1194,15368814660),(1195,3383599),(1196,43985163075598),(1197,0x199021002800c004),(1198,15771467818),(1199,11610325034),(1200,0x5d80f807802a),(1201,13757972548),(1202,13758201924),(1203,0x1f00f007002040fe041),(1204,80273341972522),(1205,3481903),(1206,0xe004f0200078020),(1207,0x1e00e006703300a000e),(1208,0xa204501b007e03b),(1211,0x1fa0fa06401d408803d),(1212,3318031),(1213,0x5600f005902b0144090021),(1214,0x1700b704381dc07e00e),(1215,0x25406a01f80e805600f),(1216,3514641),(1217,3547457),(1218,0x1fc0f0075039816203e),(1220,0x1c009e04e020007c020),(1222,13422723140),(1223,0x1380900400140078020),(1224,0xfc07803300d803c),(1225,0x3e01e00e006002000d803c),(1226,0x1c00c004800f804000e),(1227,10536583200),(1228,94568470151182),(1229,0x3f81f00f0070020007c03c),(1230,9731047438),(1231,0x1f00f2072037419a074),(1233,3187063),(1234,3318049),(1235,3350817),(1236,1278005),(1237,0xfc07202b010006c),(1238,0xac04e021c0d8044),(1239,0xe006000f804000e),(1240,3514721),(1241,0x1f00e405a02000e806c),(1242,0x22c05601b008401e006),(1244,0x1920b0048814404200f),(1246,13422346254),(1247,0xae056021c0d802a),(1248,3219773),(1249,3219781),(1250,0x7801d807c02a),(1251,0xac02040f005902b01500a2048),(1252,0x3e81bc0dc0690330194090),(1255,0x66024005a00e),(1256,0xce05702000d803e),(1258,3219829),(1259,3350845),(1260,0xf007203300d802a),(1264,3350847),(1265,0x1e00ea03b00bc05600f),(1267,0xfe078039819a0cb),(1270,2515215),(1271,0x6602280d803c),(1273,3252599),(1274,0x8b01dc08e018),(1275,0x1fc0fc07c0380100071),(1276,14361870350),(1278,0x6b02000ec074),(1280,0x750338196044),(1281,0x28807502c8130090045),(1282,0x3901a80cc064027012008e006),(1284,0x1d00b8056829811006c),(1285,0x2d80c005a02700e006d035019009803c),(1286,0x9c03f01d00b805802b00f003c014006),(1287,0xe404e01f80d805600f),(1288,0x7000f804000e),(1292,0x9581c8074036),(1293,3318097),(1294,0x3f81e00e004001d00d8058),(1295,0x1fe09f04d020004200f),(1296,0x72029414403c),(1299,3252569),(1301,0x12007d03a81b40a0020),(1303,0x13203b81d407e03d),(1304,85771168620589),(1305,11543904316),(1306,0x1e40e606b02000ec058),(1307,0x6340f807803a81c80c8034),(1308,0x1f2076036016008a03d),(1309,1474592),(1310,0x17607c81dc0ac047),(1311,0xe006b02000e8058),(1312,0x5b010207c03681a80a2045),(1313,12080791612),(1314,0x3c81d40e90648308144076),(1315,0x3f81f80f00648300100058),(1316,0x28806402a012008a007),(1318,3219821),(1320,3285357),(1323,0x1b80cf06681b40a2045),(1326,434208),(1327,0x17603b81d40b2047),(1329,0x70024003e00f),(1330,0xfd05d80fc07a02b),(1334,0x9901d40d803d),(1336,0x1fc0f0070030010007d),(1337,0x11603b811c07e00f),(1341,3449209),(1342,0x1c20de06681640a2021),(1343,0x25406d01f80e805600f),(1344,0x1cc0c205101d80e806c),(1346,0x6240e406d033019008402b),(1347,0x26607203501980c8042),(1348,0x7e82000d803c),(1349,0xe00480200078020),(1350,0x1fc0c005d02b807c037),(1356,3187015),(1357,0x11602c811c04200f),(1362,15637864567),(1369,16174284880),(1373,0x7c03800b0057),(1383,0x15809302880f002200f),(1384,884804),(1385,0x7403901700ad053028811003c),(1386,0x7c03801b40d406401700b005600a),(1397,0x66027012002a),(1398,0xfe07983c01cc0ce),(1399,0x3c01d40e405601d00d803c),(1403,0x1d00b80580298146088),(1404,0x1e20c905802040da051),(1405,0x4a807e03a01600ac01e00a),(1421,0x1e00ea07302b8100076),(1422,85216312393760),(1431,0x1c20cf06682040b2051),(1439,0xfa05d827407e03d),(1444,0x9900fc07a034),(1445,0xae04001d80a000e),(1452,1196064),(1453,1925162),(1456,0x3a01700a60520244110020),(1461,0xf207303901bc0d20610288134044),(1463,0x7d03c81bc0dc06b0328134092),(1467,0xea05d02b810e02a),(1485,434205),(1486,13691387936),(1489,0x6602b012000e),(1530,0x7f83f012007c03c01d80ac010),(1532,0x7201dc0ae044),(1535,0x60820007c020),(1539,0x7c82000ec058),(1540,0xcc0560144042011),(1545,0x54418009c03901c00da06a0320130078036),(1549,0xc205101d80e806c),(1550,0x3e81bc0d2066032812008a),(1551,0x4cc0f807003681a80c802c),(1555,0x15c090045014008c00e),(1557,0x1e00e606700fc05e00f),(1561,3219763),(1571,0x6401dc0ce00e),(1572,0x43809c03f015807801e006),(1582,0x21c08b02700fc03c006),(1584,0x64816008c044),(1588,0x11601f80d803000f),(1589,0xba02040f807503901900b2054),(1590,0x13203a80fc07a036),(1592,0xa203240ea0640280118084004),(1594,11744395278),(1595,15302492228),(1597,0x3a81cc0c205101d80e806c),(1606,0x66026c12003c),(1608,0xbb01f80ee047),(1609,12483674154),(1610,0xf007501d807c00e),(1623,2679091),(1624,0x7d83e01ac076),(1628,20536246326),(1629,0x1e00cc05601d00d803c),(1633,20536270909),(1665,0xcc04e022804000e),(1684,0x13205a81d007e036),(1685,80269784784911),(1686,0x3a81bc0ae04f80fc05400f),(1688,0x74032416e0a602c814408a03f),(1691,0x12a03680fc05600f),(1692,0xf006601d00d803c),(1693,0x5d81f207402c015807e036),(1694,0x1f40dc06b0328126046),(1695,0x1f20c905b81dc0ea059),(1696,11677827114),(1697,0x16e0af03b80fc05600f),(1698,0x7482dc0ee03f),(1700,0x1ca0ce03b01c40da051),(1709,0xea06702b80ec03e),(1711,59927477723150),(1718,0x2e80c005d02b013807503901900a803c),(1749,0xcc04801b001e00b),(1752,0x90036813407a02d),(1763,0x22c05601b008403000f),(1765,0xfe075039819c0b1),(1767,0xea05882b011402a),(1776,0x77027012008e03a),(1780,0x7c83a81cc0e40610270126074),(1787,0xfa06f034819409d),(1788,0xee06c027012008e03d),(1797,0x5d022805400e),(1800,0xb602040e006d032013007a02c),(1807,0xf30610248114086),(1808,0x7c03801b40d406401e80b805600a),(1809,0xb602040f806d035014409802c),(1814,0x1d40e606702000ec050),(1815,0xbb02040f0077039019807e036),(1845,80822024437868),(1848,0x1ca0b80580298110044),(1876,0xc9053814408e045),(1928,0xb602040e006d032013007a00e),(1938,0x5b82d414c03f),(1964,0x1f00f2073037c19e076),(1967,0xc905c814408e045),(1968,0xce06401d40da051027012008a03d),(1979,0x1fa0fa06682040da03d),(1991,0xce04001b007c00e),(1992,0x19c0c804802000b0050),(1993,0x7d835c0ee047),(1994,0x9901dc0e4034),(1995,0x2ec07803b81c80cc056),(1996,12483657770),(1997,0xce04f024007c00e),(1998,4161241130),(1999,0x1fa0cd06501b40a2045),(2000,0x7c03c80ec037),(2001,0xda03d01b00d005600f),(2002,0x99019c074036),(2003,0x1c00ce0640240100050),(2004,0x5b00f807003681a80a2045),(2005,0x8603b016008c044),(2006,0x61024810c02a),(2007,13690470414),(2008,0xf10588270114020),(2009,0xb603900f807003681a808802c),(2010,0x2ec07e03b81d40b2036),(2011,0x3c019c0cc06402000b0050),(2012,0x3f81e00e004001b0078020),(2013,15302631492),(2014,0x2d807c03981b409802c),(2015,0x2d807c036819c09802c),(2016,0x28c0e703b0138090006),(2017,0x3f81720ae04f01d807c020),(2018,0x7903581a6044),(2019,0x3381980c804001b00b0050),(2020,95115003682827),(2021,0x28c077028812008e00f),(2022,4228341774),(2023,0x2ee06602b012008e006),(2024,0x1e40de06681d008803c),(2025,0x3fc1c00a303c01d80c0036),(2026,0x9902ec0e4036),(2027,0x6981d808c044),(2028,0x11602b00d803c00b),(2030,0x1840a204f826c114086),(2031,0x1c20de06682040b2051),(2032,0x1fe0e106682040b2051),(2034,0x6f81d808c00e),(2035,86866116476942),(2036,0x73035808c00e),(2038,0x9e02040ea03f01e80e806802c),(2040,2679083),(2041,0x9901c807e03a),(2043,0x1fc0ea073033415c050),(2044,0xfc07c03c81c8074),(2045,0xfe05702000d8046),(2046,0x1fc0c005b02b813c03e),(2048,3285319),(2049,3072327),(2050,0x51c0fc07703901980ac036),(2051,1278087),(2052,0x3e01e00e0067030010204e),(2053,2761031),(2054,0x7003301800a204e026012008e006),(2055,0x43813e04e008003c014006),(2056,0x3c81d40e6072035819c046),(2062,0x9902ec0e4034),(2065,3219755),(2068,0xac02040ee05902b01500a2048),(2070,0x5d80ee07503301640ac036),(2072,2449679),(2081,0x4ac09c02e008003c014006),(2082,3186987),(2084,0xfa06f03701a40ca),(2085,1286204),(2087,0x16c0ae04f00fc05c01e),(2088,0x11602b00fc03c006),(2089,0x9901ac074036),(2091,0x6602b012003c),(2092,0xfe07803981ca0ae),(2093,9798385717),(2094,0x1fc0f80780380180080),(2095,2515223),(2096,0x8b81c8074036),(2101,17113808958),(2102,2990387),(2105,0x5b015a07c03801b40c804c),(2111,0x78833c122050),(2112,0x1e20cf0660270114050),(2113,3186959),(2116,2760975),(2117,0x5b019a07c03801b40d4064),(2118,0x54409c02e008003c014006),(2122,2449687),(2123,0x1fc0fc0780380180080),(2128,0xfa06f0370194093),(2129,2679063),(2131,0x51c0c00510270130090010),(2133,0xfe07303341960ae),(2134,2990359),(2135,2990379),(2136,0x3801b40c804c01700b0056005),(2138,0x9901d407e03d),(2140,94567664795708),(2145,0x2ec07803b81980ac036),(2151,0xb601f00da06a032013007a02b),(2156,3186967),(2174,0x1f40de06e032816809c),(2181,0xc201f00f0075036813006802c),(2183,3285291),(2184,3072307),(2188,12080791584),(2189,0x5dc0f8070036819009802c),(2192,0x25406d01e80e8056005),(2193,2613519),(2194,3252531),(2197,9798328352),(2201,0x4cc0f807803a81c80c8034),(2202,0xf2073039018402a),(2203,0x1e00e003801800b2021),(2206,3186995),(2208,0xb680e806c034),(2213,0x19c09e048022810c00e),(2215,1728668)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem fstOK : fits4 (runProg 6 (evenMask 217) (s529996,get4 s529996 0) fstP).1 cutA = true := by rfl
set_option maxRecDepth 524288 in
private def nextS : Store4 := carry4 6 s529996 cutA
set_option maxRecDepth 524288 in
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22241229025149640cc39884c5218335242244a31a19a1ed486087b5018e433482590d100a628c486950d5858e03b2869c02d05b242dc2c089cd0bde0424085810d02961064578c99d036d28c638786bf11021e3c578872f14621cc2578c7b515e143468668665018e1c3c35f87b5089e1a84352844b098a00b416c90b71396273452885ef1a921cbc4409087146a053c867c57d021543363328df992c6112a635c88118d52b9e06684e08ccb031c35f8df9098e19944449033204a292a332cdf90902031c26387b50cca280c57389f08ccb412c6fc80c7098e1c3c35f87b515e242fc60388cb0cca4304866823f06ee0db4399878b127943360298071133a00b416c90b7029e27342f790cb821643262be85dca17f22045204df9862a031c35f8df905822224122902513a629841a78fed0cba0fb42bc9086a04b44f46614df9862a031c387842b0f6a37e424190252077412c38786bf00a603342708071098a08fc50189f1118a41141d28a4f044e3efc1338881169537e618a870f0f6a37e4812c97f136e396689290b69bf3412c38786bf0f6a014c06684e100e23e44262823f11021cdc578ca4b15cf44f485b4a6b8d46113a0bac8810e6d031e063817515ce11343618af1018e2b9c2268a6b090213a46fc4af19f1e0b7c2da4ae794d605d4063844d09020c44837901909d2220c7298edd10e622bc2fc833094d705d40638311058210ac3da90650d8641d436f816f09b63f1c41988830ca2298453589d5074a275c54b870d0f3e1594325867f07e60d3c488823f116e07cc3ab416f8dbe1b0c2c188350af2120c0b787da8ea320cc32841758f6a05d43a890c90899299616081c315e22b9c17e82d28ea305d4063844d090240644418a6509d21d42532c3111ca6299476e4751a032220c1889025027a2d647d7899d01ce0fe419487511cb1409680c83ef11061c44188865b20761e842118e831cfa4094722503b87de1bb418887830efe09dc46a842314db0cac72241f58d860b043da87dd14c244f45364175818e1e7c0ba8a2f1396075c26d8569017a033406f802b00a209a40a8808682eb1ed406390650d8605d42bc84db0dda1c4480c879f0efe20e42b488b72076037a0bac0c709b63f1c1f7888306221bb4388879f0aca15a43bf86730cfe038446a8423065622bc72840c7889a42fc0ba81f52096031c24084e90b59031e22684810dbe1b0c825826300a63e3c4f780711066131405e899d0cb6031c3c5853f1426285c54c88c508860004357c58508c5031e7c782632096014c038899d0cb6031c06589ef09c60a2438887850f06237c35086af0de21b9c3458a210436230c77950bf83ea098c82584db00f2038406d89ef002a1c443cf87570d421b143678783050a290c163821a82eb07d422690bf0af2120c0ba90758dda41d285fc1f5089a412c131842b0f6a42fc240906f0056014427486ed0e22406439e8d5b0efe3b7c133878b219643343a380671dba2f0c47580bf080a39ea866c6c300f23b0c05e808b12ea420c128894f142610fc29e88ef11d21f52865d04b04c627bc03884c5017a423429c4ed393e22016000844283eb11343da81f50906431c22681f5090615e4402817582ea320e2748ed282eb113424185792096098c02989ef00e2131427180bd133a280c32b89c3142a289429f878b0dda1c4480c878310721a3c04e85cf190605d46714805a096098c26d807901be1bb438890190f3e1dfc313856511b622a434441f5862a113482582630f6a07d436f82db219627bc03c805304d2201424084e91b1e350c70148059f8e037c0a88804a197136c864c481218f1b7c01690b70b0a43164e5900108c507d63da81f5217e43062748a0f85b2283a85fc7110dda098c3cf84db0efe27bc3ab856511b6235400a805900aa1a9433990bd8c1e38be2c5857683eb412c131844d00a627bc03884c509b602f44ce84810dda1c4480c865b062a0b6485b814f139630cc42689db03e904ee09d81490c1d27864198e2e900b20cc45c83f113c2201285dca070462022a222c579090611120fac1f5213942de16c8315057542ce4ed83aca15318d42cd50a5825603ba84fc4c5089540b62c1902c81a30344026c02f009942763bf8783116e099c1db509b829e0fc41d85099908e1fc2849c48509d23b72848c4e90dda2d6c465908f98ea1e22843cc07210b1a042f0507d817a021a83dc64102d541e60aa8086a0ef176440d85e0a0eb1cf4388879f0efd41c61338d5aa0df1bb439e871105121e22834c5ff0c020cba4f0ca7913c20ec2833cb5b04fe0d0a63fc48509d231fa832c95509aa1122831c6bf1509415645b82670f09102623284090111413645b83b0a08f41ac5598784a0832d6c89a87890da61b1c2284dc7821a371a81fc4c71d9d29260ab8a9a82df29845338a990f322924231416782de18040b3503d80b2130a81dc88307e61f544ea8a97121e24443c5864b0ac940e65ad903780ae257c11d50358e1e0e92819c70f219d40be20f8e82a0570b840a7810aa04f18340b84fa78d063e9a812c8730c3622ba810c4f10b2211d27b0c48109d23d8280fc2890f09406e4578cdca0331c44376879d11961dfa80bc4c7202b121c5015013944e25d27ffc6a30f113fd645b87889fdf1c443ce906b0efd3fae0a68fe380a6452a7edd00108c9) (ReplayFast.packedGroup 6 0x71c3da82d902aa015c4f7841b12e2136c15d84e913da2462569c96104fe08da541cc751a811a7e01987b5062626f423a84790afa0954013800d12ba26fc11d827f06161a7a332c1550cc929ae82f810a94bf05548284a49812228c689183b2941720c432849a98b16163c3074999805a1604231427d80ba09f4468487b9f2a002e00589cc90d71ed42c188351f2a0b7c6198a6f1011111636184448df3121421c469f82aa0b64332d0610215178e00786f8807307c430783d9111e00e20bac2bb056e0c2c4354033806619942f1904b02e9185e18586168ccb00cc1898479004e11d42be89bd089a1b0c3328cc3227a298434f9021203220fe41c86508d3f330c4e685ef05be16d408581551fdd1996825803302e90d161a283548bc726f43c889b7224a330a2acc0df219a04340a6897502ae04120bac3130207401c23c40c785b2040a01cc31f10f500ce3da842b018e1afc387866500661b7c81a8a8513e2292c4ff8a6f02ea00e2106c289017505d60ba855920d60a2410645598dbe00ac274858508c908363c2878b041a113c17cc6a11ffd083635f842b0f6a1b7c34f89cb0902131c7d484410fa63e520bdd06b0f0900e6063870f08561ed435f80330dbe1a7c4e5803905823e5201cc7b5018e1afc21580330dbe2a145378a5f018e00cc35f842b0f6a1b7c81a8a8514de05d4332897314961c3c01c802b00a2411c7c88267219905d636f87b510660b7c2c288088073412c35f828915ce0b0c82384c5047e05d2019c0c70e1e1afc0198039111209148128a4b20661cc426284c7218100e6063870f0cca00cc01c817b090a412c39e86ed05f200ac02884e918fe3b7c10684c508921a8c3648d4903e6356c6e587af04ce04fc73d85650cae02fc846853c841b1cf476f8559027e39ec2b28657017e05e4106456583de27944f585b70dde23042f181348ab31afc440878f007a116e09b872e85f305ec1448a6b1ab505ee24284c70af2405c4f888c5227a293c85f873d027e320c82586bf0f6a0a243c2878b0e5e1ccc505887d047e0af480e83808073412c0198665018e1c3c35f87b50072113c364844b098a1a9435186a10e7a35240f98d5b1b961ebc144813f180e421c2748fa1105602fc60990770c9614ea01cc033018e131c240904b0cca1c3c17c803909d23534761806d178602fc20281c10c961a0401d8881026e290201cc73d098e120482586bf08561ed4144805300721e143c587331496293c52990d9074a231450d84430002156405e899d00da14e429f8c7d08b605ec0c481048ab3401c05a42f9806612048258665018e1c3c35f87b5047e090401c802b09d2281436e8559017a159409f8c071cf63b6c17c883f07ee260c5414565898e22043c78a41026e14e22acc3f91a562f0a01cc73d0512014c6ad807100ee1c644ce84e50c32187c01c8457827e28c201cc8810cb63bd2019cdf9018e1afc3da803305820c448128a61007215e432e4039848a222438786bf13a6292c530834f20661cc43eb84c50f16241c7db403388ae120c01c8665018e10ac3da873d006601442b285591492037a2b2c70f0d7e26dc527822904ce411c3c288810f161cc22acc579118a0944501855b098a2acc2b440338e7a0a2481d80330616100417183e088af19942b280392096031c387873d006600ac22b855901b626641338d5b0f0a1a8c35a87a5135115662ac84c508ae0974332856500660144063806711021bb401c904b0e1e1afc2b480730ace1e2c3d2800d002a005c00c80590ce6199c56a86d704ce356c3588a639c5e0a622acc4570cca15940198051018e019c440873d0072412c38786bf0e6e292c822822904ce356c3c286a30d6a1c5c3d2855901b626a656982e501de003c18e45598056014421580c70e1e1afc440873714961ed45278251128e411411588c5074a43644d484d90ab222ac5318c6b087a3b744148bc698d71ed422087dd08b20ac408549a9910232342b386730cfe199c455814d02d233ba22bc6650aca00cc015873d0072412c063870f08ae131403b8079001a005c06d80e11332099c6ad87850d461e94510821b05ca0c724ccc051045240c486644578cca159401980510056031c033888100721c3c35f842b0f6a1cdc5259045074a08a41338d5b128e1c5c22b88ab09b2354421e8d4a88af353c22b8d5680671cf48258289019a014c1618d5b0f0a02d435186b50f4a00bc0198ad28acb214c20082e3058e0c2201cd04b047e0b0c0288665018e1ed401c85790906159450184c50e5a01e406f899915663b824ccc55b14c2436454d45658e1e1afc4f88799208a299c2ad813f208e099c116830b1ad9156e35f8c6a8073412c33287b500ce00e4525913d210608fc16180510ab6087c4d482b88ab70b0c01590cd08e10b0e066899880cf1cf409f8ab30cfa301c82e4039847e412c01c823f098a0b0a01cc0c711021bb4332873d20961c3c35f872f0f161e143bf826705120a1435986b50e321c5c015805121a243344b99023045a0c2c06f80db209600e42b284d900ce156c455801f070242841e386498b1e19222b2c14d110201dc2b280550ce6199c0b488ab19dd434603c856d09b2199c3ae50cd817a037c0a680869463301c49f4665818e1c3c35f842b0f6a199436f869f139642da332c0c70e1e1afc33290cd1462)) (q (ReplayFast.packedGroup 6 0x22141f984810cb619ba54bc7b9108e3e8434f873d05121c3c6ad87850d461e2c84c8731057a45024ebce25136a22141f980d500be100c019898d0cb2120c4eb84210cdf3a0c722866f1cf9295630d88b093af22146af86c10f721a7c39e82890e1e356c3c286a30f161cc452a8a4d13ae2a5c1a78917057a3fd24dac0d500be00cc3dc8e25131a1b2c80c906f07e6108458584830902211c4da8ff888431084107842296172c2c5868c1a9c070bfc20e49b5819a136c76e8ba28cdf186c0fc45c38066263424185811daa0354701810910363b6c8a785c30b3218d476b40d59c4a100c06a80330cde1edc4c682df00520aec4e589cd186640042f78a6f136a1b7c2c28c131012042c418814d200b19fc2f049b59c4a100c3db82df057627342f780d500520c4c23c8475001e15f44da8b589aa3099c05a40d5937a38946a8830d188e00cc4c680d509023ffa6a8c7b71c4a00cc4c68403137a0a248028481019a02dc16f8585005a3542332c0290cc940ee5ad908ea03b1c443ce877e8cdf40ec7128403203a160c3db82df00520aec4e68c330bde29bc44f810b027a037c0a58fa7037220dc33788090db21b7c23a9051a29e166a81dc033131a26f42419004a06303a42cd501d8066072480e9004a04b0c4c23c501d9c4a100c01985830f6e263416f80290576272c4e690010bde304c44f8103862604f408150059c4a100c62389bd1fff0b7c7e24ff590621fc27ead00310053f1e802846481ab0b6c3db89bd005a161415d89cd186617bc537902b1922035445c8fa69f8b1edc0168585218a0aea5cdcb9b06a53ede168821a9f2326a42ee4dd58f6e37527b0c02d001642da581c6ed1c4a0c440198b1f0e2213a483a879f0efe23541958b011606306a770c6390d113b763a485689c4b00cc21a47f59ab60a143fa495b8052256a29cca130a7137564068dcf94de30cc15d4b1f96422c7c60d4d6d81be052c0db4d57859e03d25e3ca230b992f0e36081c9098e1102379c6ed085e11e40088c1a8b6b233441743678052297c44f840480bf13c402f434586160e0a0b7c4db15cd017e01a8478806700cc0b7834500be16d437983668ea320c43eb46f38d7e2f0c7b087510dda1bca3a8c02d05821ed42c28f95190644f45e38a610ea12f0e016888905822d6c35f87b500ba31d46af834306160ae44e6913d0bde274c530834f0fae20c437986ed0b0a0b7c4fa8833021605fc8424367868a00cc1b3455d859a086a1b3cb5b038e1ed41b386ed0d3e0b646a7815500ae257c825841b047601c403b830b017a0aec4e58c3303ae276c046909d09d215721b3c02d0b0a0b7c1b380571785354615d814b14d5353e5ad805d15a731d44bbc95f0181017e1a2816f006616d422786a100be1bce44482c10d7e1ed401686f30d3e0c345a4913d13a629843eb883112ee432464149778d3e2d6c63a8d5f0f123fb446546f396b61ed436f85851f2a272c89e8c332002298453782fb0fae324441988b70b621e242748c74848f214c173413b82761d7202fc7b5006616d4227844b068a00b40b784c50de6017c36489630d3e131435286a116b613a46a482470afa28d4269850b03fe083c108886b84e2238a269c8810efe3d2c46a861f1155091e16c802d0d7e1ed452f898b130e40045288c3308ca0adc34b872f11021f2c3e98c071e69017e35286a116b6017463a836718fe1e243c183430afa236c465850b1f8a017c26982468de700b43508b5b0d7e1ed436f858505be0d9c435846509d21bcc13f8ad3178e1e0c11f888110661e2c88d88088de729cc37985ef14ee3242435c585005a2d6c503900103c629d452f8c9104fe3fd22dac345006605bc2da82c1005a1604435869f061a2d2464189cb227a357c80089d31fda25da435c6df10d53536015848509d2117a63fcb5b0492373a2dac34500662d6c3da802d0b020d9c2da869f05b2297c4c38c3305760c2c81b49778dda2d6c7169091090a117a2dac3450dbe16d21b3cb5b00ba31d44b0834301820b64185836106ce0aec4e685ef0216052c05d88ad801e03b21a2c03316b605bc3da8313137a11d423c857d001a009c4bb88ad20420b7c5e182c11112320c7ca827f20ce44f461980c10616274c5308a9514de08fc1a24bc396b62f0c4b048ad862611e4013800d08ea15f44de8b5b0af231fc13f90670d3e25843c4832705be222483583d1115a389263fc5790f6a0b6452f898b130e17bc3cc89d514ee405c2ad8e2d0b6222dc7da4977862611e4013800f001a11d42be89bd00662d6c4bb848f01de412c1608c8304fe01bc0604977862611e4013800d08ea15f44de803316b605bc63f82c11112320c13f90670d3e1e24193883505be41ac1e8897710ba38fa641cb4920be297a63fc31308f2009c00684750afa26f40198b5b0f6a258416c8bc394be261c4af8c331faa08ea4b0c96120cd1a7e5ad827f1ab5193e26289cb14a21cda2dac58305be21ac81682bd14ee17bc6e3864e82df00cc4ae869f15062f0c1608d4104aa015c226827104fe08ec0b785b520321bb463f84db0f3e01dc313877f10da2cfa63fc3ef090213a473d8dd518d70c0c20f45b5889a1b0c51782db139616d48008c1309b63f1a609c4811f9505be22682c10f6a15e40b781f5110640625e3c27f208d2f0e019895d04a62b4c34f8a830056) (ReplayFast.packedGroup 6 0x43ec26787b508fe012c25184a700e616048808a2312f604f2880d13d197143ce0288228a1df1bb438487070bd21dfa500d0fb005a10ac56885850dbe112c23f846313fe133c46fcc33002a1afc3d98a85198625822bac42b153240d417d827f09ce1e222acd00114ea3242252c7191401105687d8575082a1cf446f85a0882b15d42be90fb005a2b4400d8415089611fc24f84a5094e175463b86a10d461a9436886d50ab2139c31e845f0b4227fc61982c51f4232e22acc6a10d7a0be487c827f05121b7c38784e921e51056225857521f616742cc863d0d3e1904106805115a21c3c31a857d002a15643c5870718ee105435e86d105f2158c559888104ce01d411f8ad48ab31a7c02886ed005a00543c2877f04ce1ac42ac84e9082a1c2441583c121dd15662ac856a882b014401684e91a9a12d4503804b046201cc03a81d1082a265a87dd0fb099d083600a800f041912e63c787af097143ee87d848ea1d709d48758780a1f7003c873857506262b442258c77091a002424984910d461b5487c859b11be0be46e58285051239c413f82df21f643fe1608fa2a1f7412c16380f4a1f31a94351873d0fea372c0f987af21d90d2e35f834a921b243466150f780a2022a861c2df218543d6066914aa1e711fc3da8a04a1e305cc86050efa012233482e50ed85c62334427882aa1d70a9c1568074a10b41ac09f8a89210943a63878152a1cf0c4c23d50e5880a06ea871c42b0dbe0e92870c4df03b2183a86fc4f11fd10ffe1ff8e8aa1bb094c06050db885a10bc101820509653c9679287f0a1af1c443bf50d392e21992234c7b508d1235e12a88d6a1a3098c3c350c98d7e1cc22c4c5890c1d431602b895f00e11e9e13387a718e9430626386d11fe942be320859a9f2b1edc7ca50ad8022004c60d509d916e203284ac1bb013a0702845c30b061e382a0bdc78b0f1e05ea2b3c56d0ace1e2c8455093847e01e2847c57d1469423630288e095a7014c386870f15a5006600b801918352a1e3db83150e1e2a1c83045178d7e00b4387842b188e1ecc2c28153206a27fc525846508c6145c3995087917220dc40349a39346288a842c79d127941de26f844aa0c31edc16d82ba9c170174705446788ce0aea829c05d18ea02ea802c61d0d0d15de3e085769feb13142244fa7829602ea7d2c4db0f5a189a701c6bf0e5d35263d7878282eb1edc16f81748cdf20cc3d988028b87014c4ce914a81ab00cc71280d50dda017c09e81031a9200ac76e8e030cde232c4fe882f0afa0b5476184e91a9a281c0f185c29d8700cc71280d500be04f46a4810300563b74701866f01be3e9a701c8470bba03d42be82bd190519be4da80571c4a3b7433788851a92017c081813d0806380c06f807300e2394e262823f0056160416c866514be42b47de4e039c4a19bc4428d490066035402f81031c06100c4c684e9098e424c7298ec31f3721cc7bb49b59dba35243378d37215e26d276ec1031a9200ac01980d500be380c3378e2508061bb434f8791136e41141fa9125149626d44fe85b50afa0b547d284629a9300cc06a805f0206380c4c6866f0d82389420186ed0f723ebc4ce8d5f098a275c581870f152e2c3442188cb1f4e1ccc3c58d4913ce267c2724e03931a120c240884720092c0e3768c752076324c05b88d510792a5e3608b0d1059275e0ae8f9a8207017c08149b59c4a19bc122870f00662634360805f110a20b43988a41098a1e2c06f85688cdf017c06a80331cd62d6202fc0d50dda3894019898d00be19bc4da88cb13fa20bc2be82d513ae4084015814d0216262c887879116b61a7c71684811605275e01980d5136a27f42be86ed119620bc337805f1c4a26344eb802b09062a5c581c15107da059c46e8e03199d2a5e34f8791212a227a4ebc03301aa26d44fe857d0dda232c417866f00be1ee4712842f08f200a444f80311316443c3c8869f20820fb417f89d6936b00cc4c6866f0d82017c712840301aa1bb43dc83f3110a26d481088471f4200ac0a690cb1316261c0ab910f14a230cc4ee879105762d6c34f869d213a10840b3878b199e334c21b872e936b38941f989b50842275e02f8151021a059c60049b59c4a19bc4428033131a1b0402f80d50d3e1cf402887910e1e09144dd904512f2292c520882d0e6213143c585690f0a099c379c029219919be02f8e25080600cc06a87b9131a1b2c379901907e619bc2418481108e1e7c26d90751ff227640aa8167084222441958cc68cdf389406a901907e600cc379805f16162c0c210869e80bf389420180d50dda00cc4c6805f136a1b046af866f1086232c4fe903b105e15f438782d513ae00b454b814f2196262c4c39001221e30cc11390b704ce1a645a5848108c52a5e3dc8289152e356c43e86a31ff1275e06a86ed006619bc465882f05aa27f42be903b1c4a26d46af805f0806263424189d707da3b747168b4b0e2e09dc1958e031c893b7638788430d821ee42638b0d20661ccc43e8d491ff12c363608a4b149e411446291210885275e37688cb20761c3c360828916961e14016810d098e1e2c08490ad0e6519be71289b51abe00cc4c686c101aa017c20187b9110a275c4238fa1005a2a5c210814f0cde0334865898b130e2c345288c330f160aec2b484c51f792c364c5898714a230cc82987308cdf))) (q (q (ReplayFast.packedGroup 6 0x1f4408c8f0317aa1c343918792867b0a5c418847f0cb60cf42cf840c867b1c24183829710be060c2ea847f0cc213a47e5900114ea0cf416d8d3a867b0b7c32d8405060e217c4188e15100e0ee41e283c111d239843c28f3d0f5e1f9c3a48ddb067a354a330c2970cb6060c418847f0b3e275c0ae81af041a03ba2cfc8b906df1b7c01682e108c6400c4034297860e060c2ea8709108e301c32d8bf5052e13a428e859f083e0dbc33084b1009603d41ac8fcd1759198638485d5108e301c5fa829709d2146c28e865b0c5b2b444ce87af17c1167e39e859f20dd0a5e23f829705e300b422f42978baa211c6038bf50cb60fac384883115322a5448782f11ef60a5a178c8310e1217544238c0707d62fd454c8a95121e2b4214bc4b10096265c131847083071754384847f02e6002404d81830cc20a5c18382f1180e2fd420f873d0b3e2b42178c30709ce20c436f885f0f6611745ff900114ea0b8440442978012139c23f866f180e1b7c22e900114ea28f20cbc62d07260bc414b819707f928f651e8c068e8320c4861466f8cc2026c004817309ce1754384847f17ea220c3a086df08ba400453a866f116e23cc47b859f1d563a9c4aa8f1e8e8300240b98bf50306026c21685d70baa1c243768b47148e052c0dd874111e61e3c4858ead0e2225545898b97901e1aea5a3c1830bae17540e087410a66242c5db474182e61984441800917ea175438487410f5e22d47b947418cc2026c216800902e6175c2ea870912aa1d043b5880f168e1222330c1830bae198405e848b0cc214a429980bd0306026c216800902e617543848419060e3c7442f876b101e2d1c78c8447091119860c1809b001205cc27385d70baa1c2423f866117ea300c202836f172d243e3c788810b3e22dc4874b9781ea0af401682d90f6a0adc657845e86df0dbc0d78375172e2f743e98be29807122c523814b10c1291e523890b11ee240c6018d070ed63402601c645013e142430485f515a21ebc4558f72948f33540d18645013e142425d89b1882a03ba330c831180e1b7c3d9845d200229d47cb45e78c5a0e4c0f7819793ca27ac2db89b1117e179c33041838136129c004842b02e6139c2ea883108fe196c60386df0f6611744ff900114ea20244018197148e319c68281830302065463f8cd48307139c6168183180631fe322809f00561424072840900b2014463f4d05827e0ea468241978cb6064c0cb8533185a24d46264a478012196c60386df02e61ecc41884e708fe11748008a75100622dc04d85d5223e2d74523892d223a313a523c65b0136129c0048173185a060c5238c02a23f002432d8c070dbe05cc3d9883109ce11fc22e900114ea200c45b89ff0136129c21585d50302065488f8d0519aa291e322809f0a12154430485f5148e44864598ad09a0b24b449a82a901ca027c5688d051a021c8c0a9511f832a196c5db892d17c644764448ad098cf196c88e8b5d17ba06545db892d027e2f8c1ce8bad03121f4c1ae835918cd447605f8ad115a6054a58ac997160b2c1428e8193187d2c1632d8bd516ba146c0ca8be1126a2eda3a0c6ed0e22196c4418eab0c4622bc3df887302662c1404d84b10efe1e240258741037e0f5c1f78b1516261aea582c6ed0e2210b44aa91350d760c445824f1d8e1217545fa859f060e217c78e8ad10cb6265c7bdc709060e217c51c4f1f8e8e31da78ec6ed1b5e3dec78e88e917ca14742948f3f22363c7a78ecbe30a3a14a479e8f1d2237026c4b24f7b8e921d1c03c4daf8e221dfc04d8ad08b3f1e3c44087af1ee63dd445a88f70b3e3a9a5fac65b0bae17543848831041e169442f8ad10f1e22046d782ab055a07045fa8eab116a265a755cf7b11ee3aaa5fac88111aa1dac88d8bf50a3a3cf288dc623115536be4408f73116a105c75388f71eea205c39e88d51c5222ac1c886231b5e0a7c0e049858f421c44376873d13093ef602e8c750169068626784c512ca446c4c5898714a230cc21a8311048a0aec1598fbd0f620af443e81a0a23726340b98109020e009c014814b00a6170c05d814f0511445e23f84831319444e2be857f21cd441e325856aa09b135c534504380a2410c1124f61805a0554274910708c2117c34b857d146a22043c78731047e01d420d88bc94ff265c681441598ee1b2436886a50d461a8435e8ad1089611fc20a801505b21ed463689cd227a30cc2f789d314c2276c88d802d222e127c53f9039058222243eb88311ec205548838a5f0afa28d440583ef20993d867d78d5f07da0d3a53fc2d918da272c80089cd0bde443c3da8a01222610ac16c904b00ee01cc152869312be3d8453f8faf029e3f642be80f5146a0d841b683f10f5e1e3c7265117882a31dc35186d105b231b44e685ef222d446e20a8c770d461b4416c8c6d139a17bc225911718c131b63da8c6ca22f003c880841521f63ebc0a7810d020d445689e8a610fb5444e21586df1f962a1c6a7510d87da267281cc30b062a0c3481c51098d7644d40e58710a20f29cc8518fca90031bb440051058c161422881c7b90fd931b66368a01057544062be85830b02137287dc02914bd43ae6848ced0a423392500c30b062a40da251c26921e5072e387826900a2072c6244415889631dc50084150dda1cf4352813305ca005435190eb05c639c4405883105aa) (ReplayFast.packedGroup 6 0x65c19b851d0301065e041870900d612d4025817f0caa195c0b981810a6614a414784bb068e3d5c48e8935032e06fc75086450a12265405783971b510d1e2dc8c4d151624a449a8c4f185a22241a3874b181501ae0358009010605fc19bcc3f0b723cca035c06b02fd0a3e61c85b91e1d065e62885b91eb901ae041850f0a3614740c087090106195432b828f0b72313461c8929126a065c6278c2d066e218c437834900d62fea19bc30510ae1f4c60b428f8e12020c32a86571eae3c3c6228929126a3d6c7508197051e218c69f88c3073e068c67e428f90de0d240358c88832f0cf426e418196ba16e45ee417f8106312c086813d0e12020c0bf84b5042212b456885e700962f7c10a820b040607045ff8935083203d47b482d305b20b9c28f81731c2d05fe625808321ce003c0868b5881a700c487340838e1217542eb80d302fe318424e80091e6e06044fc90e7001a003c01b80831b5a0a843b18197041b214c10d80f1039a0b3419b839a832f03c418282df05d6389a041c08317be0ab40c3c0e516b1060e02980b483033cdc7b485111e2e147c5ef828f21cd05fe06985d70baa11fc0c0817f005613a405f845f1e6e2f7c54c809b0096154450980e51ed22b4429b82a50e5a35620bfc1810bae17540698c4b0e12060c5ef804b0962065c7528187191605fc1f9904a82ff17542eb80d303062f7c0c08c4b0e12012c25881971d4a05fc67f809d013e061c645883110aa301c3d9820d123a0be40358c76841b1b7c6d68785116e41ac40183910716373a0cbc2a915a2179c49689351eda3da439587291ab201b478b41838302175c2ea80d3189606440c28ea519160c1c0c18f690a3e14ac79b8f1702e6026c037819715a23564496872b1ed9060e18389350556109c82541818baa175c0698f550e1220c423f818109ce13a40c183070cc208345ef89d70a3e144c2cf8f691e2e211c15585e7083e1d1c7e68f6d1cd21f4c1ac8ddc841b312c0d481af19fe03dc71380ef200e005410680bb050e0b9a330c4e710aa24844968935083207cc7b68f691112147c3888753135601b45ef4183830213a42ea85d701a611fc0c1899d09d22f7c28f87231ed1060e06985d50bae3a940c084e909ce1c240c184b1009607044eb862d87de265a0c1c5d7030213a4418847f0306211c2cf89ae8bcf1e3c3d78f688307060427485d70baa034c6258709106211fc2f3859f10be057418081828bcf034c2ea85d71d4a060427484e70e12214c0cb85e711021ebc7b682ad116a122a2f3c6ed16822d14388895520de1aec40788131ede0e4c713418181a6175c2ea8709106211fc79b8173013606042f38c0710a6065a2f3c6df08ba0a5e8008a752185065e2ea80d30bae3da45a08b450e121e3c42f871112aa1bb435d880f1b5d060e71380f719fd060679b819703020aac0c141978f162d0c60389290f3a1b7c7b6845d13fe2a640a98a130e4e14d20c0c76f1b5a1dac7b78ea5072e23ac7b6818117be065615681838f5e2b420c0c0bd038206fc4ca86230c8a142456886091155034e2eb85d50e1211fc0c18181052e065406982110092012c25381c1162a18b474a8bd5032e179c2948f390f5e240c78187471e7918b6274851d0a36143c4ca8be1176e0fbc84588550f3a1f447de40d3832a0a5c0c081830bae1754316866109d2147428d80d3132a07045f08bb7162a0fbc3d446618c5a1c2414b84b1085a06540c081830baa11fc5998e95032e179c79c89030cc22fd479e875f0eca1b443ef86ba8c5b1c2414b84b1032a06040c185d508fe18b474a81971e721d242f3c5e710a91d2674a87af1206255478f8f3c8bcf065c79c8831180e2474494879d0dbe1ecc79f8f3d08ba222480085e714ea20220cbc8311216215460386df0f6611748008a751012065c401462d8e120a5c25881950302060c2eb85d509d2147428d862d133a2f82316c51b0a3a13a4568862d133a215449481c117c6222458a472388562154603879d0f661b7c35f8723150a382c1858ffe8e471b7c3c94195852e10ac0c081830baa1c2423f865b160a1d2442a8c0710b6012c274851b0f661b7c0ca891d0f3a1afc3918a850f2727fc01684628e472d6c63a903b0de2238a14bc1810306175424e82970e461f843a4879313f10656753819518991e4e28d8b050cb603943d487931c520b8483547e1867a439a3e8c6c311122c348194723852e17543914793960a03943d4829f0f091d2661f81951d291c8e180866fa1ce00dc17546619e7e23dc74a42978baa19820c0c1830baa1c2423f818118c2127414b8661980e137432d833d801e2d6214bc29713f20c1c42f90e7062600340078037067a0aac10d87af0da61c4480883c98fc203c219ec65b067a0f2417082ed1c2a146c714440d883e21ba1e4c40507920efc3c190670e22131c1888a96867b196c3bf87850e1a1c445ad8267053a1e3c360828b00a23dd420288e91c410a5e490893513f2439c1898785006e1dfc14e8b5b05162ffc0728b0483030c1c0c185d50e1211fc14b833d10aa248449689350f0a07cc14e840d18ea0a1c330851d0a362f846268f571ee6012c04e87d3043634046ef81cd030226ac44484188cc31b7c215845d1e7227fc293853321d23c0c5ea806d135510363d986df085613a47e58f331e723cf44ff85270a66)) (q (ReplayFast.packedGroup 6 0x453c0778337096a12dc267896503b2230c43780f5057a0b5c421859b05be19047d185c285af11b409a870910ca165416b43378106007409e80ef00360054035914f066e04d423f804b03720fe40398641098a166c2cc88431032124c4378311152e1cfc63d4337827a0074384808300d618d48a782dd096e03bc00a859b1086012c7ef807285bb453c31a84cf1fbe166c42142d78036039c1b1872483a7428414c40fb8436097c16681d2803b1c24041806b003a21744318d3f066e0c1407d82950b3618d416f82c11b9a37242dc8c14852b03a407840fb81f618d4343859b132e453a07dc2df104e265c4b6914f215d0076384808300d620c4147801d109e03ec32b829505ba07140e182d70832122c0258b6085af070c00d82d301e10a5632b82d707161af43da829505820c444aa82b9111244ca1c5c4190916265c02584b706c603ba16bc657026a0d247d682d706c50b7604180fb0cae0074147806b102a20644088709026a0d2406988310d760b5c16e896d0c820e2c38f871d1f7642844b4438b851e020c07d8657003a20c4384806b01a6206440a813510221aec1a4881b05ae0b7420c848b00961ed4427838b139642dc4b6815b132e19048a783d8871725b40a584190916075c05e899d01ba288401480510436021c13381e485bb1ed4386834905820b745ad83110572272c619910f13b6032409e81c107d62ffc16c897f075a014c6a843658e6236c439742dd85821ed45ad83110572272c887899d0f22407216bc4b700962a2c14ac6c30af21ed416087db14c2299c89e87990572405c38a4135885e12b421640fb810601ac40d828f01a6206440a801d01f624a449a82950f6a213c80e87a905ba0b5c09a82d9104e38dc4cb8dfb072e0e3c6b7866521290b5e1b28f44826b221c43f8134852b0b5c0888c20826b0e2c45d8c571d6a043414a899713d6323c377813487172a4454986ef13060a54617810d132e04d4639429583de0fdc086828d052a303c5af89b905110d9662a8e351f0e3acc08682d90c6207bc46085b713c90b7616088891c6a379416c86110d3e09146b040fb803a0a3c03588151032206c06980830e1220c423f87b501f617346208c531842315c55b8a230a3e0b7416c863111822d7c80e878504fe2a3c02586bf0f1a40d425a86e481f71ed400e884f051e01ac40a881b0e12020c069883108fe04341c5857915a21afc1cf84190916265c4b69097017a012c07a814b10fa0d9415e82cd0fae245453082d901f6420c2c383e104ce0a7c043821b00a209ea1cfc6bf0f6a0b0444487d714c244f45a482b906221a7a1c5c7b50b8e288c512913d13aa0e2c7dc82c116921f645ff8a7087171ed435f865d0faa1064538401d851e01ac40c88110e12020c32a87c5041e085418284b5096e10bc2ca833701e2006c1b18c770d7612f4850801d10e21e3c3d788811efd0d8e2238414866f051c461428f80d6020c3848635051e0d8c3e2428f810601ac31a8347066e0e2c1cf8687051d0e7e30e80ee87170e2c384808300d618d41a38337009612dc20a438b80d6020c3848635068e0cdc02584b50b2612dc40c88110c32111c34381b101de006c0738b6a869311bc02484b4868f10cc2cc842e866f01ac31a864b10322044041883108fe0cdc00a801b01ce03a41a3813d00e613140f3844721c21c5c35d41e78af2079c501434781d2005434385f70bea186460e433780d618d40418337126e13ac0358635010603bc80281a6832b195c05f8bd681a701ac0418709106211fc0b98009096a082c10a863d09ce10e42cc8a9901d2288c4bd862880d7020c384883108fe01ac06984e702e6002425a8203041608543e288631266065421c8a99144625ec33d863702e613fc376862921421c5c32982e719290cde80280ee832b01ac04180d30012026c31b85090bea12ec343817f882a2d62069c06b01061c24069804b096a12dc21790e713f20c4c0bf891f12661e143bf829f0e2e1c64072867b0ce206c43ae417f801e0cdc0ca817f0f1e313219bc10d051f06c4077417f8022255438886bb0efe203c31c885d057e1a12069c0830e1205fc25b84ad01a506060ae85c282ff06040bf806b0106439c4fc800f1a562d74086828f034e265c5ba80f7010a05545cf8b8b079a09fc1888bac851f05fc0cbd00721cd06060bf8bd521ce27e40078d2a82ff10b403580830e1212d410882150302065c599817f1e0614ac1478f3882ff065c61f8b330302020c38484b5042a080c108842d00d611fc086817f066e219460d87af0f1e3ce219bc92b126e247c49988431e7a3a5479f86df10d20bdc14a845d140e08c43c2833707260bb470a433784ce0ff44eb827f13ca00ac02885b7012218cc45f41978302020c38484b500920854101842d00d613a428f8513066e065c3e2893712663a9c626819102fd065e0cb8937123e24cc4218ea70f0a3dd4144839305da38a20cbc6191fbe1a3c0cb4337842a084478c8b2d051d06060418709096a0854108842d00d62f5455384e903022f2c2888be1051f24cc3d788650f8a306a0c0cb5d0092085403580830e12186408689d702fe060434281978c76170a0c0c215040624dc48f8843176e2f941c982ed173d05fe30c87c510c6247c49986710dda1dfc4f38717027a1d72035c0830e1205fc03584b50096) (ReplayFast.packedGroup 6 0x131c15a818b02f206442d2808f2106284c29b84810b1201dc01485ec856b0fb46438399071e316c637837b124506464de84811782027c6704153872a0e3411240958d0219f402085e7056a0fb41f58d4f012a1e742268481024a1ecc8634125980e232c49e40958c961a0433e80410bce0ad41f680d509fe0fac33a86bf15a6025411f8153024a1a843528397180e232c405893d1056053c2be878b05aa112c26287331496294c86c8a1b020e064429d43979a9e112c262851682a71afc24084c709ca054c3d986df21c63b4c502415387d6301c465893d1da21dbc1cb8d8c824b010422740958d0219f42f382b507da025405e80532171025633e80410d02179c15a80d507da2b4c02984ff07d619d404a8a13142a2a6489e8153180e232c49e8761024a113c1a6802d0afa119434c859c824b13940a240958cfa010432586810bce0ad406a86310a7614dc3c58481089e10b41f68d4f00a603541f586a10d461aa4825838100e2028404a8781024a0182318c4c5098e3fd420a842d0d5202545d142b587da0fac0a8802b0b4a023c4ba91250bda0ad4825838082a710ac36f8152856b0fb41f582b5057a412c1c24629898a14da15ac30b0f6a0b6415a45ed847e257c0e582628bcf0d2401486810cfa02fc1f683eb0b4a179c15e904b06fe0e14185823f2086257a2f3c67d0d020d241f685a5011e25d489283eb0c52179c3ce85ed0c6224f2314c67d0d020d241f685a5011e25d489285ed0c5218c67ca88ca8c53420c50986810cfa02fc1f5864b127a1e2c29d84c5091d179e33e868106920fb42d2808f2106284c4ba9125017e0e2c1f580410cea192c263853b0f16179c49e85ed9f2a301a2f3c4c702a2179c27284fb1c49179e674877d19411626006805900aa162487345a584ce09a45ad805712ed16765008ff28b0f164486f4573898e14ea1a6c6a10d4a202a19dc9550ea504ee61990b68083175c2e886690d0219d4020833b069a04ec4fc847f08db1b7c016858508c6428c815413b8dda28d465885e90b661f0409d8789050e0b9c82585ec827713fc09d434d867601042eb85d108fe19a433e86810c9602fc0a8834d0dda28d42f485b30d4a0fdc274846d0a12026c25d8c7688db1dfc3c4878b04ce14f4844808c87ef439c007803711460b9a1a6c68102a219f405f85d70ba211fc1a6838b001212741908b7516fe1fe45bd433b8082174423f867d0d02232c19d834d0bc6439a1a6c151017e13a40158fcb140e08c40468c4904ce31745ad89768677232c3d988b708fe27e436f802d0b0a0b847e7880c80831a040a785d70d020fb4020892712360cec845834d118e20f4138434d9ca239243e48e4e8677010448d89270d020fb42eb86690cfa0544138838b143e13a4305850907ed09c666d8cd30f923372020c68107da19f402080bf02a209c4189838b0012127480e888906422df44988b6c8643039414f82ad0f0909c633e8681008202fc1f684e904e2026c2d2834d13722ed2138c6810082054433e80bf0cd219d4253846d064208fc25e8889048a015c5ad80c1047609c4072833b16f912f64aa89aa88db0fb4498912109d20544304860d0a1205b46684321894e19f43408041017e0fb423f832112721e743d4888901ca2ef2190c02b09d2054405f83ed15a222240e58b5b0642274c1868454864313a454c90831f96023437682670f01010634085d70ba219f44fc908b008224e449884bd064111565cd834e869b3d7c22a432188da0c841a644bd9abe1c446af823f0eaa2b4404d81f288db1ed41608a2f056a0b542d9434d85820fb41a7834d111204ac07a8ad1060611562d2841c8083422c2e889f908fe0104219c6df05b63f12020c6750ba2175c34083ed21161bb465885e908aa10cc72487c91ca224bc459877f00822b4222ad08b1c9e10ce59f832d01ce03ba1fbce931d361f2474e40c38d42030a1c5c167069326f42e889f8867315cc2cb87b8866f44f47ca42dd829605544c442d7838a2bda0cec6d11fbe31da0cacfdf1265034e15e8f94810711542ce406b80962d7a00ec01d0e12020c09a806b0692034c418847f05ae065425a84b708da06744bd80291446436444f419d899e076407c86d1106225ec5148a51033a3eb407483370b361904829419d821a133c26289650e1e0ce40d082d505be16d4408859506ae3f420cac08305ae0074384806b0692034c025819d01f2124c16e8687032a014c05a828918ea0ce608682d903410b7632086351fc606562748194833b012c04182d70cae1c24035834901a606743208635021a3fac602419d80d6020c256804b05ae0074384834901a611fc32b8831021a25ec5148a2d0f32269c16e812b209604e48028b5f188202fc2898053229602d461d814b02d60f4c037819d18520ce460642dda29e03bc2cd801507f2210c0398fdf098a00145af8c410886147c360874b18a50b5e00e8709010604d4035834908fe04f416b8fad00ae03a41c5804b07f201cc11f825512be131416e84ad0d82001422188c5149e0e7c2cd88430f1e38421cfc5f10bfa139216ec04b09260b742cc864103710e2e384808300d60d2409a82d71f5a03a409e801d01a612d425b846d0da2133c07c81d911860cdc2cd863f0fc6410219bc1c71022165435d871d21410b5e09e801d0e12020c035834901a6)))) (q (q (q (ReplayFast.packedGroup 6 0x25cc8929023045208fc122813f209605d2020c0290cfa1a0405f819109ce0404001864b008209c4133827f00a2022c4ba912507ea304c873800f0202064404d85dd10aa03bc661904a856b04ac03842718cfa19a400181010322026c83582710e221e747fd87810a121a8425d875312561772138c6810cfa000c0c884e70202026c3258675008202fc138827d0052131c15a831309f6439c0e884e5006201448358b5b0f0224bc2a884cb11122f4a15ac481214e304a13ec8550bb909c601484e720d625d44b99083224a0fd45098c13062613ec7fd84e5098e14ec29b878b0f021a8c3588b5b00a209c442a80d30fe109c621490e904e210f417942719e1e1ffc78a4041805202fc04d84e720d6301c37685b30bd20b540a680410f021e2c3ce84c70a76284c86c90ca80830b54014809b09ce099c020808c8323000c835867d0d023b742e885d7032202fc014827113fa1a7c2d983170f6a014416a814d04ce32e44f6808684e30644014867d0d0202fc0018edd0ba20404138826704fe014413e84e92176304a13ec02921ce0534007808701e225d415e87b705be15c2138c67d0d02064405f80031dba175c2e8847f020241ac32589d10f0a0be40bd84c7125e14fc5098a15153229346098313093a439c3c48321001a1ac438682b51ff106460018edd020241ac33e834905121e143d184b10307012402581828203000c83586690cfa1a04325819108fe17442eb8c61094e0404016827105123e3c17c817b18ee131413e83170b0a118c4ff8a991866284c29f80bd00a602d4007839781a603c218bc5e91ab509f636c86df0bd21e22138c0bf09d205341908b7102d2039c08d80ee820305cc2738c610856129c23f906b005a09c414481010d421aac36c86ed08c21ecc4ff8ad111be014c35f80ef150a0c5c0604101851241ac08087110f3a1e02080cc61005a05cc273847f20d61afc0808a1304fa1c342f487b312a2281213ec28902e6139c630847f20d61e043c587a90a6a14f426280bd18ee30241b184e10daa0d3407882650f66254415e827c82033184016847f153244f423087eb0d32040465c4271885602fc284814d0c1612fc25d84c102d231dc4aa834d0b0a3f2c36f8b7513fe43a407282a504fe03020c8c00320d619f4340864b131a3b74225844f089a139c26286a10d461a9413883490f6a02fc014814d03221e043c589330a76284c86c90cb07170b7c7d0419184ce09fc046870f00a225d44b99125204608b4114830b047e091409f904b06fa0af40c842718cfa2634226844f0d4a1a8c35086bd089613140018edd0976139c83586690c96142414480530f021e2c1388a13149614ec05e82b515a622246af873884e3000c83582890f0224cc89e827110560b543da8cb884e31ecc62385850ae906467ca82b70b220402061c4d113dd01be44b80c280671b2c1dd4003806621540ed803300061b4433e86810c9601bc4c6847f0ba227f40c880bf09d23f2c54c8c77142618a20c8c9fd0dbe263423f908b1ffd01be001803300bf31844c640038006139c019806f03221a041a481510cfa02fc01988550c96017c0ed85d107da439c00780ef01e204ac069819f134a27320c8c033000601bc42a867d09d212040ed908b086501be27389fd0ba20352001c0330cfa000c240806f024b16444fe406f8cfa000c24082e10d0211fc4de8151071601bc263867500be13ec27282e9196901be33e8003090211fc019806f0d01025661989db076101be44b86cb10aa26ac4de815100523f2416c81d1008325d40ab90ca800700cc42a86690cea000c36588971ff21eec20389ab09a201bc3ae4003806619f4340864b0d82131c0018349012a27c42218001029e11b44fe88cb0dda15f4417804105aa1dea04ac64b0d0219f40018349005a2a6432586810cfa000c01980951f82010204ac7eb069101063dc8587211e117a001c4c70d8202fc0a885371426285c84188c50886000400180888067010404a80d5032200cc33486810cea0494216844f0d421a8c35483970a2e1e044998939125e1674073814f02d609c22cec053003e02ac0a782708a2f014c06a84ff137a22dc46588c70f66311c850801f004e0b841ccc5851f8d0e5e13387b51f9a0b647f98c33029e42ca092c041012a035427f89bd006619f433a8481024a131c2728e79126e24e44988ecd1d963b3c3e588890e56374c1b68d4a824b010404a89bd0cfa12040198a83207204945448931111a29b2092c09505b21ed4541879d008226f40c886690d0219d41cb90c702490e5e3da90391506014c3ce871101aa13fc4de8937124e0e642ce83972142039c28b846d0e260ca44f7459d8d4e2cac5948af30eaa1f2c17f82630c222ba228bcff30b5e11b44e58cb1005a40042be845e87331aa45808a6506b61d521cbc053003e02b46f086ed0f010e568508fac871b1314263844a856b1afc3978733111208fc85c40958d02054433e80bf032200cc0148095056a02346248c5d04ce2d6c6a080c107d2222411f830b06470b041918cc2856b1a0433e8033032202544ba9125216902560a880950b4a075c4ef903905b20eb20c8c04102f100ce020803302f3139c06a4095817e05442d2808c80671a041f680951512246c44780410cd219f433a864b0066412c0bc84bb0eb905e61f6904b0896) (ReplayFast.packedGroup 6 0x108455e8abf1836221466e81f92072331a11cc26d0cfe08e439e816711aa053433986670006134c270840f0aa3150c28bc5531d8513861f884212035103e269873d02ce23540a685a5081e1e7c3b688ab1955103e2d284d302ce0fc40a684e1115633746778cab1a26103c14e872d04020a2c4af8c9a89c31c4413187570d4a27bc270805900aa26a2270c9ef002a016402a8b6e847309b4001823909a721f444088830f3e136c4c8439b8bd20a4211cc26d0cfe0534339866700520e6c2be85d10ba6162c2698fa10f7e08e2269c7b50216132e4c384a7986632e21cdc26d07ee175c761826d07ee175c33986670a86153c277839b0895116e21b844a881f0a74212439b8d8620c4376840f0f7e04cc16a89152096100c1cd440f939242842bb43f78ce6199c3768cb1101617a43e08291047303542a1854f04710a462a4855f0efd09b63768029000609b4148847f0ba2175c20786bf11020fdc1a685e908b6002424d8dcb0f5e1dfa22dc0030f1e192c274839708b6131463b43f7800609b420788810522175c2e8878f0c9622dc39e815507ee200435882d9207231b489e8c33152a276c48983b707de16921fbc73d000609b420788810d7e00a414885d108fe1e3c32584a707ee116e274900d0a6a1a5c22d44a7903e1cf40aa826d081e1afc014829108fe000c3c786ed0c9613142638c6109d231dc0f486a3094e14f45098a151532420c5268c5d1ec1129e13684c7098a1054695440f84da0a442eb85d10dda1ee44058801116e1cf416a840f098a11b626384ce881f174423f80030f1e192c20785350a7e13a405f87e0881f05cc0148a13227a103c27490e7001e34a4078440f8b8a420c0aa81e918922d6c2079039076d103e615841b0e0e2522179c84712850a46179804d000609b43c786ed081e2634227844b0d4611b481084d30522142c46d8dca88db103c22581d9000641dc31b85090d160cf47d5440f84da0bcc0268101072e439c018800f001a408427d84c700061e3c31b800316b2053434585f70bf217cc30c8c1d02d215446764397898e000c3c7864b09021e5c01d8697142a293439790bf10fa221442387b9059e1fba179c26d0052000c325857d0b1e164427482910902117c805803a852313a43c786ed20ee2634227888108961a8c35486d50d92076428484d30f5e083c1088dcb054e0a843fa88d5083622ac6d2426d85e609b42e88591089a13a4240829084db0e5c33582f30052103c05e846d089a01340f484a704d9130e11f82551f92098c134830f141912fe00a85af00e5129e09e85dd08e203d4429826105a6098a236c13d0cd619dc2eb8b591962005485084d100e5103e1cb82f302aa00a400184a707de11b420744a78052265c207446d836206cc0d38b6c872f0e5c0cb80bf05e600a4001840f0c3a1a2c2c7863711b61774219c04b0641103e0aa871101ea03bc15e800f002a006c73582d912e21ed415b8665139615f40eb84dd09d206420cbc0030bae174c06a86370d1617d430e8509032d0e5e179816700060fc405f81550e221bb45b68a9f153a2dcc2108c7b072e2dec429842504b628ca1cbc7c90f9e2df41b88b6685e700a438882f3081601441cb9083134225d4892814d017e2614001864b081e412c11980ef04c6412c00a83f913de03942d7804b1369103e1f98cc3033e39ac8524397829a02fc0e8808709ce41c2179c66b15a20bcc2e885911dba13a42408509008212ec26089ff16b227bc6198cc31cd50bce568866b0cee0bcc1cb440b84fe35021cbc5dd16b228e400a80e901ce27bc11984d10c1d0bce568866b0cee1c442eb809b19622d6400a90a109a2130a178c051128d0a462c8857d008209c650381e321f509b638886ed215a31ec87384310902142458f41e982aa071c18a8a0f18921a744b9902312fd0646044808d1f92106a0bec6a120b1040635f86c11319013627384e9062611d2020c57d05e1000e001906b0cfa1a0433a864b0202064404d8041069213fc240804d098e139476881e90ba630d4029848101363b342be84ff09ce00b422f8a071532078c5098537017a05f4039810b02721fec4d487bf1f4107a60808191008213fc33e8675009a139426383490902026c001906b0cd23b1c2c28c0713fa1bb451a8cb10f8217a464a90a10c1e24bc767888902510136080867d00820d2424080030322026c27387110f3a3254623804d005a16143f589ff200229d43a08c330f3a026c77482891b220a443888c95210a3bac37b879514b2296c4ab8a7b04da07a41dd8840809b1c44001906b00820a243ce87810dce1bc435081010322026c64a8c470cfa0d2424084ff09ce19a433a857d0ba611744ff8c33009a2234179404d8ea624f43aa840b081e0984036804d043501060c884e70202000c83586690cfa1a0433a864b017e00a402085d304e242141cb814d1ff61644133808d12ea44941dd80d30d9626ca1ddc2c11f290e5e2be84e70902142422f8603140e08c41cb826721ee09fa1cbc79d0e2241ac3c085a10dd909c62be8029017e139c26382710902429c22f4271898e15f401480bf09ce41ac18984fb029a1644138839716b61e043c5853b1426436484181d105be3f621cbc4c7017e01440e8897521064494509853b0f161e0438b82f3a1420e5a138c26704fe0234028870f12ea)) (q (ReplayFast.packedGroup 6 0x18dc31d86352296082e05f8b5c831703bc00a86870c3201ca0bbc0492202043402582150416084432b806b17fa312c0c5817700e230bc602836d0c820b4c213841d0b36166446683c309e220ba3e4d0050c6e18ec7f14305860a03c23cbc4c10a12014a3cac0710aae01da3c9c0310cd51e3637688510f4a12a4385478782aa05c4670477b8dda1e7458d47498e0e1e0a3a0c8390f8a3af41518d648e7f1ebc465472b84ce09fc38790f28e5311fc2628a9712c51c9e822913d04520adc1338a8c86af10e400443418e1e22141ab8a410681072606a87070efd040e23f81c909e6040a391c581005a04244c58987200230cc15d86990f6a445c4cc471f88fe121438ec4f901a91c4e09a82d90cca1ec41628a45096d0cae2aa807286530ca4306832a8c0b41a42cd86050c0e0cba386c4f30def123406a46ef90fa0dfa372cc3301a51b565ad84510f111ade4cb841911360dfa357c5830d570b84843468ba0d63fea207c02d081d1a062bc895509aa198a20dc1550986106c48c467f801a440233ec47f09061214832434782e62c8c31e83468cef014c1448505016919d601484391a9a103c27390748ce731842264671806a3f8a335c59109b919a635685591fd1199e43a88910a9d19861988b008ca7012402580b48c6702f44af87868c631d5c31388af0d9518a66d580908bcf257446b45dd89ce02422ebc37500f1174e44182628ba3383407e8f188b5b094c31345598ab20e6a253cfd507350fde45b88b9203d0e6e2c2802d0dbe103c0bc82fa872f1aec52284b1088d0d2618583111c150a5e36f8585052e0bea19ec6ed073501f618180f480070cf403e834900060fdc25380d5131a139c27c863709021a2c30d861d0b5a263442387b9072e153e3658ff8894f0fdc03e854f05120d2423f85d10bae05cc25383178e7a0c5a253c02d0f6e0b7c20784a713fd0fde2a7807d0692000c3da83f715a2177423f809b0ba641ba2eec3f7067a01f4029800301aa13e431b868b0c3a18642ee888313dd17764f7807707e6100c11f832287ef0cf403e8349000622041fb80d509f218dc345861b0c3241dc240903e87ef01f42a78289067a000c2e885d70bba1cf418b83f7069a18dc04d868b0c3231da2eec47f0f6a01f41a480030ba720cc2d7c6df005a161416f840f200620222cec73d05c616ca1cbc101072d0cf603e859d133a014c2a7815d067a02c22cec07d0a9e0a222b9c0711f621ebc504417988fe05e22a7c07d0692000c7e6854f0f6a15cc36f82db13c215d65378c3320c115ce2a787b500fa3f3400182d9057630cc4ed85730cfe13e484d80d5116e17442eb83f68ae701f47e6854f0f6a0b6415d8c3313b644f44e989cb14a2213488787990dda014c1a480030ae61b0c2408575133a3ebc09e84c500e2110c11f86930aef0b047f6457587e2053c84d83ad116e099c2ba878b0f1e1c443c0457580a6192c2ba87110f12139c31b85350a7a15c426280bd00e515d636184c7217e3c44569457380fa3f342a787b505b20aec61989db227a2a544e685ef139629441a4802d0dda000c3258ad10f1e220435f857307e2053c84d891702160eb445b88310afa099c2d985e90f02432c46e8af88ae726747d7813d08e2131483945618d6e387a2a7c00300fa0d247e68573108e1ee437682d9005a153c0a785770aea1a644ee82bb2136273445b85ef219e202a2a7c00300fa0d247e685730cfe2d642b0800f0a9d15de03e8349005a000c7e68573108e1ee437682d9029e15d44ee909b116e202c2be85d1021603544c584e71fb515d603e8349005a211c3dc8003224a055c159810b057a15f407a87ef0fe232c430e904b11621b2a2b0c8470f721b2c568807d069212042b080d509ce15d40208ff90fe227fc45282bd18662d222bac8470bb9158603e8561069115ce45c9061222232422a7c07d133a211c3dc807d0692153c360839709ce03542b0c5d11d523d7c17388008a9f211c3dc807d00a6263436885d102e61fc440080b505fa08d204ac2db1172025483044cd899a13bc38c903c847315842a78ec280fb000c11c807d0ae63184081844f089a263431b84f30d7a20cc440857105be24522b9c07d04721b7c2c2857305f627fc61987b705be32e22b9c4e709d2127c06a44cb85f6281c0cfc1e30a19065e24f8df880fb08e4014842900fa19fc229814d140e078c0cf80d5032e12520cfc029047210a403e8453140e078c33f814d09e6065e2c2850c80ff44547ca407d833e065c33b800301aa18dc2b884e704720b7c3db80290c962d6465c80f5001e00544e589cd057a443c800884d03ae17bc609831309f6439c3ae857d0e2e43ec08588d90296132c05e807f00fa0fe403981b7047e1394202840b08060892265c7b7085209b42058051011621ec13387810f1614f421d853a832f08e416f87b7005205340cb84cb2195067e11c82df0f6e000c32585d11972272c4e69001134a304c873800f16b203bc0a680bf0256412c1f9819e8ae31874345813c88a7114c06a847f081e12522afc5850929138618984f308e9103e36f86ae84db1e3c2b9423980521bb4136867f029a08e442387b9081e1cf44058fa10afa17442c890cb1316261c8008c3309c1013e027805112c1138676e8cb909ce1a6417d440f847209b433f814d0ce6000c1f88167086a) (ReplayFast.packedGroup 6 0xc7401b84e90332056c5ad826905b235aa0ccc6450a12182c0b8415b837e0c7401b84e90de208140ff826a802703dc0a581bf063a00dc274802700261bc40e2820503fe06640ad81d504d71e243c186470f5e05c446586070b0a0b842d08e1483ab1a8c3588b5b048a44220adc19901ee06fc18e803709d21bc40fe820503fe05ec3c3815b04ca09146aa87af20d62ffc3c483e10e2e0cc20ccc0f7037e0c7401b800f001a1bc410081fd03aa08140ff83950c8a1424304860b0c061c6425d81710331066e0068075034601da0ccc64504d6066445888b3033509ae4428889033716d40b9858505be16848608e0883330664132824506220cc469a4199992603040cc83d50f021ebc0cd8dff1ae2308c14682f704d60ff44b589e883370b7c4178611223103de0df831d006e003410281ff01ee0bec5ad8343072a0f3c4b0819b064e1e3c3d788851162271416f8e3a879f06fc18e803701ee003417d8b5b068603044af83cf001a2d6c1a186090c160cb21cac5f10bea142217dc1bf05f60554134904e85f703dc0df831d006e1bc40fe820503fe066c3c787af05f61e047fe87190e2e10142848265048a22142f888b11ac50bee274842b0c861cf428485850dbe180c25d82fb0b4227fc78c90e921e103de0df831d006e13a410281ff072a0f440cd817b0f5e386467b80f718850f460aa826919450e560df831d006e13a4378820103fa081410181ff16b61e1c36a878302aa1ebc4928ca319a20e4465b41bf805206fc274839502aa0f44260cc4912e6408c69b43d196b60fa45ad8395037e130416a86f1040a07fc18582e907a2236c46585091a910f465ad86f1040207f4102820303fe1b543c085090c7a1ebc31b89fd0f6a19942c08c070bb50f3e28485ff0c020cb21cac1bf09d200a416a82e50dbe16143db82fb13fe281c8008c3303c60aec085830b0296053434e8c92837f130401481e105aa10bc873857d0bfa0b943db86ef16b61e1c28083d119260c2c1e7832707720aec4e685ef0216053402b80c1037e19ec1ca41bf837e01a40dd43d18dde2d6c2fe86f1040a07fc3d7878107a208f23c3cb5b0de208040fe8205040607fc36a87830f5e41aa39ac68500051bbe2fe82e503c2439c16a87871316443c3c8904b05aa078487385fd05ca1e1c4c5910f0f22261c6198f95057a1edc15d8735002a15f43878a5103c629e443481d700521bbc05f91188ddf0c2c028870f05ca1edc16a820503fe021c044821f09ce05ec43887af0f0a0f1437788068e6b17f417282d503c2439c3c3898b221e1e4482582d503c2439c2be85fd05ca1c3c3c3898b14a2261c61981e314f2443c3c888690f6e0aec1858f95057a075c028842f098200a40e28205040607fc39a80bf01ca074404384e7043e05ec43887af0f0a01ec5bc4871827e0dfc43e90c911351cd63db82bb06163e5415e840502ea0dfc11f887d100e0f940b0815b0e6a2284447860f01d2446239ac78f14821cd426287e0900f22dc403906a90d31edc15d830b1f2a0af40a5814d080a265c1f2817506fe22dc835823f10fa201e406878f0d221cc23c3c57d0052042c0a5814d0d3a443c3c88405132e06ec001863520a11a763db89cb14ea0aec1858311080a0f9445b906b100e20dc00188608bfb17f40f090e70afa10bc16a86f1040207f4102820321f60ba44c588211046443c5288d3716b644d436a80c10f020d0c35e8009047e1e2c185838d0cca1a7439945fd83c2439c2be90fb1316443c69b805689830784378820503fe1c6443484c10cd613ec3c187890f5e0ba483544c18e32180c30585fd0de208140ff84e909821e0c3c487af20d6232c0aa81710b42161467944c189d2180c30584310bfa00a40f082d5038a12ec26088710f0e15f42d0882305ca05540b890fb19e232844c583a12002199434c84648f0f130425d843103c207143f084bb0c1617f404d84811d8e16143c382e490e3131c3f048698c0617f40f086f1040a080c880886909d212d424285991daa12ec1c68ec690d31c6430185fd21ce13ec2cd88230f11218e16c8cbe90b7164c86f484f84120992420c6ff0891209e1c68ecb090e112a40dc17119d91bd601b86f508f120662f1866a902b02fc05e87ea902316442ec4801a09604523fdc48113191d660ae82d90eb238c23fcc6c1000a110a3fbc6570a7d0d462d3801c856b0d4411f82b48fdf412c86243658d7e22241b247eb932e43123f3c87d1c06226a3f1c7b91ff11f8620a801e8fbf208c86f473f94fa000a02ec03512b213c402e8b5b18ea26f428287830f1202d438382ad0e7d1f4e00185da8aaf000c7598bbd0fee30c20c4c7d30fa2155c3ef82391d66037c0348c79031230c23efce8f1d72351c39686268fa341fc3e847d381aa151c22d47d18ac603520e7c1cf0fdd116e7518e8308b63a3a3e7c61d0d111f2651880868d0f153404d878f12a9186631f88e11029109e2138bb9177623fc5de4427884e242c4818bf0884f2f9c4808bea84172fb44858bf283171a1c00141778bee17e419940eb8a5a146c5e0809b179101ae25684b50e0631da024c049009604d432b810d220205dc0c5806b156a312c05f8053209604e400f80eb18320b040b980b5229641ec144418ba202043480287c90c6a082a0bbc0492202043402580ef01ea005407481770316))) (q (q (ReplayFast.packedGroup 6 0xd7613587a1041609dc08e8259049e0aa420b82fb05a6196c388861104260844107805306ba14ac298851f079e217c7798f2322363d0a1e7c7110dda161c1e787810eaa189c35286a70d520e5c779881705b238121aec2a91b660d666ae821f1cda0d7403842fb85a6196c388861110661bb43c182fb0bae36cc6ae821f1cda0d7c1ac8f7f0f96378a2ebc71111f214c41e787550bea3bd21e7c35f1f9a0cc217dcbe7170a2e3447c821f17d60d7c5d7424f8f42082c13b824e85a7000c34785f10d19047610582770f42093c2eb826b041609dc3d0842105460aa42fe82d305f60c3c4b283cf023a14b428d8ba901362eaa17dc30f023a2ec2169c2a90546175c135830f041609dc3d082d30a3a14cc2978965023a399404d8e56823b014c17d8123023a045405842d3841609dc2eb8421055217f415187a105a517f60d686ef0a0e02da2ebc26b061e082c13b87a10e2217f415182a90c4e1d5c2eb86a112aa05f43c1886d0a0a026c31884810c36395c5d485331ca917f613b87a1049d109e1098211084e3a2c28985290a4a3a647578e7f0a0a12d400144278426084429985310a56147c7448e791d0e000c25a8008849f096c06582ae84171e84388826b04160fbc187824f0bfa0a7c14e829b084e1cfc2eb8e470a56393239fc26b061e0fbc109821112ca1e1c39f80030dde12dc24390691c891e1e28e85330a5e3a6404d8e7e8e7f3abc298851f1cfa026c74b4427861e0fbc38888a3174e109c83485d70ddf3f7c00145fd8426084410781ff1412093c105826b0f4217f41878269065235f45c385330a56147c1e78d770d3a35e22fec24f04d6082c18783ef04d21e841548d7520d20bec2fc85fc849f0384105824f053a0a6c26d87110f4221ac31387570d9601e4311863110da07cc2da84f3013621c400145d78c4e21cc19785f90c61093e135820b061e0fbc134824f065235d2127c20b0f421084151871109b61d5c03c86a103661bba105c7a104b2082c12784db01c2175c313424f84161c4412c87a10c2209ac1348787049e189c3ab88a902fa190c2fe85d78bae0aba2fec0dd0552196c1f8873e849f1c443d0826b04d20964308820b0f0e093c27185fd017a037415488070cb60fc46c588db0e7f062c6c145fd855e105c0a8865b017e2d945c683fd0e7d082e127871104b21e84308826b04d2084c107829f0bfa000c41c87c510fe082c05f90d112ca3f842bc8f6690ff136c82b45fd853e09643d087110bfa136c3bcc5b50ad517f614e829f0e2209643d086110bfa082a127c71104b21e8445b88b90dda1e046e5829f053a093c21385b50bfb02fc24545b589b617f2127c71104b21e8430880030c6e132c346824f10d621c42794427884e23cc47a8bb8884f2f9c47b8bba84170a7414f87a10e22084c10788a30b6a109c105877d0ef222cc5f38bd9155e2ab4484850f17de2f3c42f880f10fd22ce109820f120e242c5548aab17d22f5c42f880f0a221aec3a68bcc8b6b0a7c109820f000620e43e285b517de1df47f08bdb0a222f42451cbbf17761df45da851b0a222ee45d988879fc2000a43fc74d0d7521ee4b3887b1d6e23cc758487b91de23b475748718426083c41c87c509063a0478088f51df121ae26a89550ead21a618a83b2907b20f46c189051b0920f648489071b65201e109820f1172217c4198b911b76370c15486431b0e2384480886d1b811e1e109820f0f061bb4189885f106613a46d140e381c6105c15746ef8bfa1e0a34ecb2f000518463658aee8bfb15bc3ab85f5813625522f5c09b093d16de6688cf5121633da105c5b7053e0a74150820b177d16de6dc8b95055a0aa46df890b1b1516d6109820f0f8a20e45fb829f1b851686313836b00f1132e00190d11fbe136a1fec6470c8a1e121e5c30d1c950b4e1f78d4105a610846c182af05ef09a406542d385a6037426d83ca85a703741698d4105ee0f3e6a0830f06621c4417d860d0bf20154091811d0c6204544b280b104d22e3428f85311b3e026c6c94331975e147c29585311cc6396c88d8e5485f71c44197887310ee05f43aa42f7861e0ca473642d383fe1e3c0ea8d5c84d72d6c0ff820f042209aa146c78f083e085c17f87af1c6109ae109886a83fb00a483c41d584260844107824503a907be27384e9062630aa0eacb5b11c506fe38b86090bfe1e143c085090625056e3c0826916b504b61f78885042e107c6c482690756324c41e8cdc81ef0fbc442878f1d823e343d78217083d004e0ff8203037e004c05f814d01ca03dc0b382d916d103de0ff8203002603940df831d029a02fc01b84e9004e0034378820103fa08140ea873d01ee2d6c3c3834312c227141ca83270f5e20bc44482d3058222cc5cc40f7837e0c74013803709d2004c05f814d03aa1cf40ff820301ca081402881d112ea25cc0ab90230f222a6c00180f7027e13b47fe83e10b1e048c0b440f78f1e1ebc32d8be6802706fc18e803709d2009c07b814b03aa04b40df831d0026056c20280f702c200dc00786f1040207f410282030fea1cf428490ab07c2066c1b09118825b004c0ad840501ee05840a581bf063a00dc2748027040a07fc35887190a1205ec0968e191bea1ebc3af81ef1c3a27942db81d5118217ac45d41d58b0a1b7c265412d85be04b47d0857d003a03520adc0f7037e) (ReplayFast.packedGroup 6 0x1e3c442824515aa128c35e86c1208a292c7d94099808a035c10582ab054e07fc1f78d5f013107fe1058053019601141098211041e07fc12489970ae50926065827700a6092c058824904160a9c155826b008a0fc432d82d3031a0264759821f1c96048c43983328497082c15380cb1001092610582a70556014c0658277008a010c06b88810492200405a42498196141c28281730ff6097c12486ef05a6092a12fc8e912063a12124cef711d639f2105c27704d6035c022878f0086082c12484170cb60b4c17b8f8111720e841d586ed1cda34243c081230e2e0cca124c20b054609dc06580d7008a1e3c4428d5f2116358c6928d3303f2187c152420b819609dc06b80450f1e0abc12b83ef110a422c7268bbb1d723e6c213404584be010c0ea804509e600ac105854309ce092406b829b02a21304135429b882e122a12fc04303aa0114105854101ae09ac103c4c50e1e091425190451496040441640458f56010c06b82130422083c103878508a20a7414d825f07de0914022425f84161eac0218785053628cc124c7ab053e151c3c2420b81c21eac02180d70426083c10582490ade026c0b9849f10721f1412f82a912ce0f9c4858f8485530aa417d835d1d7e0a8c6b3435d92820a8c43d43599e4623cc79842fb847e1cb44a08f3085533df475b8659082d097e10782130f8a20e406b888107de22d43a08f2f0e5a3e22124c20b09ee010c0ea80d7000609241f7888504be054434484210bf2186c0b68cdc84bf010c0ea867901ae22141f7826b0e1e09a4122830f094641144e9835302560da4151829b1aea07e46c442498492092e4cb82288493000c10584f70d121874114c25700f1082e02187ab01ae084c108820f040e1e14228829d053601e412c8045048a412a0eac7ab04ee13e43c2418589d219aa071d0450455010e02182670496092406b826b04d2014c06580b7016a0d7408a807504b2046c310816b132e097c0d288850552351a021c24b0492035c0ff8185008608a41b4826b01ba0454071878f110e145c0ea841704160abc0de87650ebe191c470835905f60e021acc61f11561ee41ac8aa315422e245c686bb12121f945c843598f72084c108835915ca2b8c6cf86bb0a321b446c984b1096e19aa1acc6550a3a14bc3358adf15c20e5c6c740e383fe1364071888503aa0d6228bcd211a4a348c156851d17010da606e80788453010c0c2824901ae097c1148621132e22141accd27055321b4458425f83fe07544cb42298086061412582491a42347c12c8d1d05520aac0d98b810a2615aa071c7ab01c5082e43b825e8087010c1f7829d053e0614125824904b201e40db864701aa122c37785528327409c47040438422081c109820f08a209dc02880d70e1e0a7414f8249116e064c0218b830452020481189db10d1064e150829d053e08441038213041e11440c2824b0492035c122899700f2064c28b81c08327221c1d941858496092406b82130422083c10383f1030a114414f829d054209dc105824503260b4c1d9419382a20fc41248149079e0d6466b8b6d032630021acc0d70492191c0b6860d0246046c1c0837d11560b3a105c15102ce325a0c2c3f10492035c0c2818d0f560d64157418d8cb60b4c6c14185830a1084825418585520aac21080d705ee09240a483cf06d2082c0c288ff0319082e12482a90842035c15582f702920f3c105418d972606346324185879e2e346318185181d082e1af903904150f3e7708002829313640a4807886d32e3c6d981931821092e12480d70ed61df41258369055e09ac1e7841705ee0fac27388b709f213cc0288151005640e452443cf84d6092c3be824901ae07fc44281d5061e349c68d886d116217e4197436984961df43b580d706b3038406e82f78f1e196c1698db28497092c17b826a8497092c27c826904d5092e12482a5110e092a152c26b04d22e8a125c0d70f1e09243be876b055e09ac13480530496105c32d835884972214122852b1ac5092606b82a5054e0a8c1e7824b049209ac12b8269110a0c3c1b484f90f1e2eec75c84270a5721b47bb4369876615ac394856c8493092c1e7829b05460a9c15280d70426083c1038d8515b2360c56b883d0f1e23fc6c38d8910da14ac2a8856b0c3e22c41248369062a35d22a8c4f709122384407452b8fca1b5c3e288ab093e187c2b743b38f1e2eec74c851d1d5d092e12583cf05360a8c15380d70766095c442852b1b123ae4134878f09f114ae4368a548767035c38783cf05360a8c152823f116e14ac2518269204636045c489db01020ecc18782568a5718e4001829b054a084c10880b701aa014c05a8035096a154403987cf034d0f3e1f7825686bb191c32180b685f7048c199425f90da0e0212cc3f10c59093e1f883ef21a1082e6bd8d7d170e23fc0c68d7f06ea317a08ec86d115e05ca06bc26b0426084410781ff0e221e841058277023a035c27c894d0f0a1e0c05b86a107fa238443b886d0eaa1d4c12f82a30aa20fbc1878e4d1c9623fc728411d841609dc3d0871104d6084c108820f023a0964308824f0552105c32d82d305f60d743e28be91efa14ac2988f230b823bca1aec26b0f42082c13b811d04b2093c154841705f60b4c32d87110c22084c108820f06ba2f9c5c28b8d17d2087c42f8baf0b0e0f3c2d0848112c9)) (q (ReplayFast.packedGroup 6 0x179c0aa83df1a1d084e0c8878f0086035c34e805f03fe084c11ac2691a81084e45c8ae51b72190c470887510da12246db86cb0d8a240447c8d831b6a0c1c42f41ff838a071c134828b15c506fe0e2828b038d06463c780d70d3a017c38886ed032212ec28486430c8a139c01581be83c337ac1af8dfa837f05540f48ac71a1e23b44738d0b1a1a1d3435d8813037b0b6465e41918f1e1c4402f80d70d3a139c21785010012055401481e9183606f4298819112ea449416c8c6c837b055467183df02e2092c72a406d92aa0b64469848880bf035c25d84e70caa00a40de877d0c861dc4284842f001205540f4805f0f1e23fc299852d032225cc4e0806d11c2306c33581bf001a09a41a189bf21ba0c2c11f857680db0554306886d02e2339a02fc65501ae12ec0de86430a12055400487710efa078403688e10bee183443684e502e2344c440805e80db0554335800d03fe32a467282690a5e03040368b7883ff0f7c1a18269207235f20f0c6550052035c27384bb037a190c28481e9085e1dc43be81e111c219ac00681ff07be0d0c13489711af907fe0aa877d1952084c13484890e9e26fa0f0c1550ee2190c3be860d10ee21d40b8848919521d3c1348236837b035c25d84e7037a099c13481c716b61e0436c86ed062622e4284864503c200a43c785330a5a1184503823102aa06420dec1bd01ae139c0aa81bf921614cc47982a6837b19540de81bf1b7e22e447488ef0dda36f46dd87810c3e0de442341bd8caa035c34e84bb037a22e40ff86450a120024335859107be00dc11a82d9207237b211ac2e710a6177a0ffc1bd11de23a447b88b90caa010c0aa8cd91a263444429841f06be332c1ce8235197d06f606b84bb037a142432281e182aa34520dec0d70eea196c021850100123bf40aa852f1a2a2fcc1ef81a91cea3aec1f783891c7a0774145903681af035c0ff81bd0f1e1c440f086ed18561e0c12482a1055240e473142a9916e14cc4858155054f02340eb89df054b0b641da42a38f72211c7d042a183fe035c0de81e10dda30ac3c787110f06092446d88b70616055401481e907be2b0c150424991b61bb43c78711116e13a428d842f02aa092418583df158a0a8663d829b85b21ed412fc467076d092e0908970849310bc021822921ce083c3358823041620e460d820d85b22bf2105d0391cdd07860de80d703fe082c0aa82e1041a0924323863f0b6e32dc67982ff0b0a0bb40f090e684930554470860d10da05c467d88ff19e9083617081550f1e1c44274851b06261e0c12488e10c1a05c4106424985c20554323820d997a350c2f3420b837a035c0ff887711c2191c0aa82e10416146c1748cbc8417010c67a85b7196e23fc17f841f06be33ea0dec0d7037a082c10681550b0a33dc79c86471f262382106c0d7037a236c0aa8cf702e2048c81c8e64841707fc0de8f410caa035c0218313185605546d08cf70c8e05c430685f90c16048c470866b204200dc630828b09ca179a0dec0d703fe06f432a81551a12191c0b88123207239b20dec4e90626035c0ff8043037a1e0c105820d0c8e05c4306812311c219ac114c0370516179a106c20b09d20c4c0ff80d7037a055421780431a122b2428a851d19ca2de424d849d00da0834689874d0d76084c17082e9197d084e40f8862841b21f448188fb0eaa336468886cf060e083c01b821a841713a418981ff01ae06f43c181550086082c36690210dea2384145860d10ee21b40b89037110a344a105c4e902aa07fc630839f041634240b885f90c161392105c4e918c20e7c0ff80d7037a055428e820b0bee17e430f88e102e2344c44088fb108e3442105cc61073e127424d83130f06055406b804309ca1824305805911c205c43358b79001e00dc036828b1f32082c1068d108417242447d8cd91a2622c41af41bd89d205540f787190ee61c446548db30c8e05c428a85f91b2a139463040d783fe010c3c2821101ae15f40de84e906261dfc3588b5b0516077437a801d105622e41708e3c837b3d047a68655117223a447786ed1e963d2486b877f0c3e084c42340d783fe082c02187850422035c11484e9037908a67a688b911d21bb41798f4b21ae1dfc30f82138e2e22aa108c0430f1e435c37683130dce22e42748f47120a23fc4858f511ea63a7c183885f083e2292105c65501ae1e3c86b86ed062613a402240d78f0a010c7c08f41117213a437680d683ff000c3778887013318ec31a80430f0a02640dec31301af439c3bf803705162d6a04cc4e9008a1bb486b878f0103055467b4045917215fc79f40438422084c06b8043008a1e3c04c81ff04ae02041f8825901ba08a408a81bd0416092400186ef0c6a439c2748485096a3b62124c3e7041e13a47a088f71e99083e18990e708f215f400e41bd81020fc406e81ff04ae096408a822904d602641348045054206f4105c69d053506f610982110536000c377863521ce13a424284b51b1d02060ff825704d6026413480450086035c04082ab05420ab40c68d8b1712265c45c8229022a1bb485581bd1b0213a428e90e71b0618d437741bd831a1a746c181bd0caa1914284866a81031e3c1058d85053e2eec05f89970452020434e81c081031e3c5dd8e9907660204377863b19b1082e14e82f7082d07fe135809900a209a406b870f008a) (ReplayFast.packedGroup 6 0x35c08e88b50d7e196c783851d179e0554676899703520ffc61e8831003a03f448a411d810201f4032806300b2196c02f846d1e0e14745e7815519da06a40d18e8b07de355a075c6550cb6240c47d8885110211b47838e8b1e5213a420985d5108e19bc2e88c3c81af3d2c2878f2a8103018c02c865b00be026c0bf407d8e22019403180590cb6017c021807d010203ac78384e903de14741898d9b179e435c0aa8ced0352191c1ff83df01ad020602f806300b2019403e808101d7026c0b9800912aa0e543ab8099115e098a04cc5ff0c121422040c06300b2143c29480650caa017c5ec808112aa19cc3ab821313b10206025806500c6016432a865b00be0204131875708ee1a84258815519ee06a40cd90090baa11ea040c06500c6016432d83ef1d3206a4040407d8c4e07dc19d809b00fa143c13188831e9501f631385d31e550196031805900be1e3c29388ff0a5a146c388806506763b3c04d8f0a80cb017c03180590a4e23cc48288ff121614b428d806500fa1e3c3888533112a026473c8b0f16223a347488bb31d0e190c3bb88e10d0e2e5a04cc78f00be018c02c852711e6241447f890b0a5a146c032807d0e2214cc32d835f06e61d5c4aa80eb035202640aa8ce08133017c03180590a4e2414296851b0a661e3c4aa80eb01321b1435087110086012c34384b10f06035e114820e81333b343438f0880fb010c03e841f060e0d647978ecd023a3c2203ece8f1cf23a4408e8e8680cb1e3c03180590a3614b4485853311fe149c32d805f00ca0264311807d1cf20644743407d808601f420f40998c4a2f4c0d78e8e80cb22a40a1862480c7017c00180990d0a186c03180650f1e2642032c06300060264342861b05a6017c03285ad10de220441c8f651e5631647c48579213e16ac42e828e80cb018c00180990d0a186c30e82d300be09a403280d7042201e48688249047e1c3c440847f094603e44db84c70d82231485884428493209c86842119e562fc428985251e963bec0c8c3950011035e1348003008606ac06b8f651b7a316414585bf1aae081410087c51f11035e13480d702aa32a206bc8fd00860a2c102820102aa34443e28d5680cb017c169800301321a142fb861d0c36018c0328eb901ae06ac0aa8cd881af3a2c5dd851321a23a6444090f080cb06d4032835b00f101960da83151cba2ec42898e65097e03ba031c00301321a1430d861d0bf217dc02f804307de019406b8269061e0cbc6be80631c99035e001819112ba035a0c8c2d3110a3ae40da8aea81af07dc19d88830af23d92032c00301321a1430d805f0f1e019412a86268133000c31c8637013101963c787110006017c021826900ca0a2c10086f1083e01a434286390c6e435a034c30f07de17dc2fc861b065e07dc4418e5080cb0c3c3c787110006019431b86850bee17e430d832f03ee220c6bf40658f1e1c4400187850f0618e41c3868480b3017c02180d7049209a402c83ef00ca01a420f82010516367c2888d9880d33a5c2888e8880cb0fbc13480431b663abc031c28b0402107a02cc24904d2010c02f80d703fe0164131878f1e822d3c7908db30a26131c1458191082a077c032801e80b3017c06b8069001a01647908f050f1e08442748627197621b4873820f115218fc1468f2280b3010c06b806900b20054006824904d207fc031878f098e3d046d984e904960a2c18990e7041e124463081dd1efa12e441c87b91056236c2c9831880c701a4006805f0086035c0318079049209a43138cbb1152225415085110a461c446cf8ed70eae0a2c025847712aa077425884b71c2e0b8433542a1801a3d0427487110626439c107877f0c7e3df4146c8390b1101a6031805f00ed018e021805f01ae265c05f819101ca01a4031828c8493010c02f80d70492015c4af828d00ea01dc0728996851b010c10a807500ee011c06c804b04b2109474b824b89d24092124c0d700be015c124878f0422276412a85e70d96189c43b88af0c4601da124c05f01ae09241f780431d5e108c0d481551a1109260c8828d0f1e3d042898f2083232f9c5eb85111799035e02f80d70f1e06441258249051b276412a85e70d96189c03c88730c4622ba124c24b061e0922125c19101ae1e3c02f826321a2189c03c83f1017e0dd45dc42498322035c3c7805f06620ca413185a08323035c3c7871109ce017c05e819112aa11344ec87570012084e134823f04c600ac18790428323035c3c7809b0322148c1098ef70efa35041348d928427010c47a88ed11ce39f47798ef5060e109420f81a906be338c1d18e548323026c06b878f09ce017c76484810a0200a40aa8ceb098605c40b381a3024201da0adc043083e0dca06bc04301ae1df43ba8f8102b60a2c0ee82491c61056e02f815b0426179a0adc0571e4243c44408f7f116a257c81b836b00ed035e02f8f211b6609a42d28d41110a43c445a8f7e80bf035c34e805f0322056c3be87711b6609a410983e882b7064402f80d70d3a3e0445c86ed0496056c6d9424b8322035c34e805f049238c4021877503ba0a2c125821382aa084c684424b8086179c81b83ef051a3aba124c3a9073a342473682138c8a0f7a0c8c05f01ae1a7402181911172084c3be8249051607741708e3684931df445c869d049219140aa8d0e84931df445c878f0d3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e423a800d0afa434a090c04300b21ebc03184f1085e00fc28580fb16b60b6489a81c700be048432a883902861374107859510421bbc719414380621702090c06309e2010c02c808101f62d6c3c48267085e0b640e3805f02aa318433586c3001a25c4636829b1866276c1d688f111d6096448a40fb8102010c03184f101f61ac43d88789018e0a2c0ef86f5036219aa07dc04300b2018c278803f0a1603ec23a90110e0e1ebc38840fb8086016403184f1007e142c21785910b2a195437781ff0d76050c388408180860164031802902aa13c401f850b116e1d7c16c808104d20c541db829b13ba1ee40ab90110afa297a040c76d09e2142c2179135103a03ec23a406380b2010c01f850b085e018c189913501021db43b5887511c218fc36680fb88fa1c1c00687af0e75020645c803f01f60554170808102420ba471b8cc51c3a196c28e8909174a06a4700412191720b8409082e91c810486031831316b603ec3c48059007e22e4170815504ce010c285842f226a1ec4382820f0f5e00343a5823b0616097a08dd1251fe503ee02c806316b614043b788b902aa0b8469682e91989018e134805902aa0b84031876d03260ba464e406385c209a445c8059007e0204031876f05d235ca040c1551172000c37782110b0618d46834063862609a445c80590086018c3c48da71b721c4428a87af0e0e365a031c2e1117200fc02c80430516350c10281df1c6e1ebc10787471c8223ec721403f80b2018c0408009007e1db407d8003023622e417081211a8638dc2878e1c8243046c45c8063010203ec021805902aa127401f876d00ca095402b804300ee01d412c80e5034606bc66f411b80c6020407d804300b2055424e8003007e0024032866b001a00dc145825500ee01d412c80e5034606bc66b850f19a103ee021803f037e099c02c806300ca0204388831300121c1c08d8155036209ec0909101001a003c01884b712aa0b1416c89710576273461985ef13b631a41d6810d07de03ec4cb90d4824310bc08d804300b202040318065007e06fc60d883902aa19543b68009003a04846858f6b0b2a0f7c10541b1837e1c44145820303be169c18a871282430844169815500b21c1c0908acb19f2306c2898b7b009606d40d884b719b60fbc1c783930f6a098c33289ad2201084631d86850bf205c2090cf511a2e144c0d58bf682370164040803f0eda099c0048063117220dc0aa80290d5e0b842c18a7514ee00740eb85ef1ea23f642898086807f010c02c806300ca02043888313001210bc3c4811b0caa04840cd81ff007e238431f864702aa160c67f403f906e21dc43a86bb0e8a1b2c4aa823710ba15e401f419b8c721a142fb88e08243046c021805901020c4c03180650e2200243c4842f11b6055409086850bf205c46a08269194a2ae43098c1a8243195438887890242066c6a04121808607fc46d871102e20f7c090834304d225c46bd411b80860164040831300c6019438880090f12000c01481551a82066c0b3864702e20f7c08d812100ee01cc13184c303520fbc201850f1c95066e134815507a2143c65341938c8e064a040c0d509ce00a40f4831300b2018c02180650336035421787110d761ec43b784e7010107be2e481eb0209066e06a804300b2018c03286cb09ce06463b780d680cb131c3d784911081018e02c804300c601940a1c7af023b1c1c06a406580c603540a1847f00ca22e402c80630e221e6c189842f05b604740aa82e91c262bd465a86bb0c8e1eec470414388fe019402c80630f361b2c08ec83305b603ac1748e0e81d7083c42f800f06090196031871100ca22dc07586cb12aa1a9418982d90f6a40e46368665139615f43cc847d069a04cc5018037048d03ae021806306261c4403288b70f1210bc07586bb226a071414540eb85b2018c3dc80eb0cd6439c10788391042383a075c7b10d720b64021805900c60c4c3888065116e1e2413381550f16003401b897105160aec4e58c33109a276c1d683f107de23dc319853e80cb0554021805900c61c44189842f00ca1e24598826700be03ac35d82d90536384c4b88821001a11f2075c04300b2018c189806502aa33c43cd86cf01d618ec3208f2708fa0d3432a80370062214c10d40eb82aa33c4598817107be04844b88e5e80cb055438883130eda236c03286a90e8a1b2c075882308fa00344df826912e20a6a075c2d902aa35a465a826907be08da032c8db0e220c4c21782d900ca404435d882315e901960aa881f103a35a465a847d04d20f7c5bb406380ca01643b580eb117220cc798870510be0c0403140eb80b21dbc3b5806509ce010c06b80130f5e085c38282d905ce383c2d988390b21035e3da8081941e3502032c4e7085e016402183130ed61d843b780651172017c01481e880cb0c4c217805900862cc46ce826900be019403ec7af1a8101966a2806385b6384a02fc7b918361aec37f87ae80b3017c032808100c6016403e8ecb104a3c1c32a844b090217842ec859111723cb430c863d0c1a055440d408180c6016402f807d104a01942948521178a3b640408155033243aa040c07d00ca018c02c805f104a3b6432a865b0a02055487581a902e239fc2f085d90c1a23dc30c8efc80fb018c02c865b00be01f404084c702fd020603e805f00c60164032808101d6) (ReplayFast.packedGroup 6 0x22e47c2805f0c6a1a142f9859a80bf27e42bf8f7880471c4402284e701aa008c3bf86ed06261b9c45c8837096a3e2c025851f17ed008e388804500be018c443863900461a1430d833b0af23d8c2888f1280c7017c388804509ce195401f8f7d0a3e14445f48f2300ca018c31f89f90afe3daa031c655007e018c470406581aa012c5a886ed00ca0b644694065826a291435d84b7088d018e43b819080bf00fc02284e701aa04d432a8839106e1b2c3dc86ed1836236c89a8fcd00be241c47c8023160e2c5c5a9832906bd008e34286ef0045017e32a8b4d161205dc34240238c36008a022c05f00da019401f8045006a1414107806280bf01b4035803f008a00d402187b91fca017c88086850c36048403e854f003a26f203ec0350f1e1ebc282820f1e9101b6022803f106e3f9402f82d30d0a1bbc30e80531a05017e01f80450a0a0114278806b085e195402180d5166a11fc02f80cf15010196035803f008a00d42178655008622e428289bd041e3f9423f806511da23940368b3500be033c60d406d8f721a1430d8f4b02421ebc2a74065885e3d0c59c86ef18363c243c780651e9101ae01f8045006a195441c806b117214141078fe51e861a14377861b1e9e185479a406b907200fc022803500d644040368009003a3d443ef82d91c3501b601f89bc80d720e4022803f10ba1414031c6551e86066c7a84045890a018c41c804511721b7c3d9857f1006400c22e4045808a018c41c8655090a03dc03584ad00fa3d0c0a184b5040608540368f85025a1dbc6da83a705ce38ca096c03f025a06467e68e6e80db2d443b58f7d0f1e01b20a1cb51007e085c3838f7d0f1e3f34737812d00da3e12096cf7d0086239c43d8f83083e0d7a035c6ed1072195407b803f01aa3bcc592806b1de21e3c388812d0f8a1c0435d880f10263bdc3c08e05015e0ea4671412d86020c1c7028e7d07260e4477b877d1b2501ae41c8ef30e0a1dac3b787c51dee364c18083a71c09018e32a8485008a03dc021806300d6033c60d8b3502e62c9207bc135164d033e3c787af1de205cc7a0406b890a1b7c2bf845d200229d43554063808a121432a86c700c6211438488b90afe03545928b271dee3b9c32183390911018e242865500c620dc7a181731de5018e36384850caa1ee4374805f01aa2c94593870b0ec21aea02fc7b90caa04d40b98707166a3d04522878f0e21011601f804300c601ac06a84ad0da2011425a87090dfa017c41b87b901621a1430d8ff8816318e431a880a808b00fc021806300d60354256802f033a18e431a80450f72169c376801d101501ae242803f00861a7431b81730d0a17dc2f9861b01ee1ee409080b10a9e033c03541218f721b1c4228ff881ef22e4470857f0b2e3bba067c831109215fc2cf406b890a1a740b980b10c6e1a1430d861d0be60b4c43290ad133a01aa058c78f0f5e4304765406b82e618dc365871100321d4c3ad876f016206b4880859916163bb42d18c8080c71214031807d00d6035203ec709024101ae31b86850c360b4c03585791dca2204441899d099501ae34e844a80c720e4242805f0d3a18dc342861b00c63bfc30a8ee280c720e4256806b043231dc4aa878f0f5e22047c4405f81aa12b402f84b50e0e1bf47a4878f0e22435c44386390f9a0cea02fcb3916760b4c067802f00a63f8c3f0805982be1bba01fc04300b200fc274806300be01f43d780f7000620e4242812d1db612b4568412d8f8a085425a80d482431f1410a84b481ef010c02c807d0f5e2b4407b804300b201f43d7803f005613a42588f5f0096048408e84c30c550486031803f09d2010c1f880bf084a2ed208ec14b02a2232207bc06301a901f6031811d00b1017e031803f09d20164021807d00be1ebc07b870702421db43b181bf02862c840968ede8287010c01f805900be1ebc38387fa824313a43fd8d8e80bf01f4031803f005613a402c871100be22dc3b68adf15c2306c36f82db0f6e0e6202fc059007e13a4031807d01ee010c3c481bf0242017c2168b3d09022c8409a8003108e2cdc4778b3a8243018c01f802b09d222e436f82db0f6e38747e381dd0afa15fc176800310b2176a07bc6ed0ed21d9445c8da680fb09a4133804300b201f402c8707042e018c01f84e900861fec2d283ef083e39ea031c03f00b2010c1ca809900c6085c383879b024203dc3fd85a507de2214458902e825b22e402f40f7824200fc02c80630f361dbc3b58099072a010c45585a5025a03da090c03f00b2018c3cd87050ede1dac04c8395024222044558dc11b8a20e447780031b6d048601f805900c61c1c3b7876b0086048445c87fb1b2d04863b787610ece1fec090406380b2010c3d7806282432b6c56e805e81f7180488240d780061bea040c0030bb1018e02c803f0ede1dac3b3802b09d205540cc806311721b7c2c282e1195a2b347e382690f621ecc1374063807e00ac27481e90332055402c876f0086035c3b0876702e6017c2168481158100fe02c8043085e018c014808109ce07a401f87af0322306a01fc05901021dac0318205042e1c1416c82e7007e16442d9403f80c600a404084e703d200fc34e84f1085e016402186551c6620e43b0805e8103018c278808101f62d6c0e4806309e210bc02c8043007e142c07d82d9226a1ec40e387af0242)) (q (ReplayFast.packedGroup 6 0xdc2022c06300ca018401f80d5002200bc2c5801702b201144ce85870006010c46a860f028203e40e08f5f0819018601f80d500862be400b81590f1e00bc37687190efe1e0c4118c7505b23f340308dec80cb004401788470fa5018e0178e6b002e2d6202fc847000602d40b985e080b7211c3dc87f080b31ed47e682ba808b000c46d815f0a0e1922017c059007e00d4008800300860b84174802f0f1e27e428289bd0b1a083c57c805a805f0ba4170803f006a10bc01788b90022000c0218711062627e428289bd0b1a083c24d849d008a0b5c20f805f11c221d435d86cf04360a1c18e405f9c6e390441988fb114a390a017c0170022000c01f8043042e00bc3c787af00b200d44fc85050b1a0b84107805b05fe26741d982590381016e45c8e3d1c6238e447088fb10da38ea02cc8b90ab100be45c8559007e00d40178505041d00be01780458022000c01f89f90b1a0b8417488b9008a38dc70089091c810116470886d10ea153c4198e331bfa240c71f402f9172005c008803f08260c0c17f89f921161634170802f11c221b443b81cf106637ba017d08b0a0a0c4c81d83291be5005e0088003007e010c32d8017005e085c3d7804508460c1c17f805b0b0e016441986cb114a0b2202dc02f008a0bfc183804308460c0c00b82170f5e1c4432d83f10022000c01f805b00be018c7e682d903c1018e131806312aa25943ad406389023d7c7798dd90f963bd202fc6cb0f720a4a02dc02f008a0bfc18380430846005c10b87af0cb6004400180591066016c2408f5f05b6381202dc8a512aa0b2202cc2db1c6501160218017005e085c3d7804501aa01647af8ad080b300fc0228043002e00bc10b87af0cb60fc4008800300b100be00b865b07e20044001803f0086109402280d515f200bc02cc0350b0e27e410788b90b1a3ac475a88e11066199a017c03f0086004400183f10cb6109402280d500a6005c57c8707162e2c6401788b91d6a1db402c897d05c237ea017c043002e00fc02280d515f2004400183f10cb62a0c0298707162e2c6456884b1005e194c025876d003e452c02d811f0bfe0ccc7e68e4a80b30354329805880b71bb43888003162e2c643c4814f19ae028c054805a80b312c44b287e0808b196c008800307e2005c01f85070ed61dbc75a818d07420eac7258cd7024605aa00bc0110006196c0218059084a0bfc183805f0846011401f8711002e035413186111066161c7af895512ca1d5a00bc0110006196c0218059084a0bfc00b803f00c6053c04f81bc80c7010c02c842505fe196c008800300c60b645d040638022000c32d804300b2109418382ff00be108c022803f04c6175a02fc2d91c6501660a7865b07e20044001803f16322c5c66b80590a0e02ac052805b9fba05aa02cc14f19ae2c5c58c8eaf1d2e147c5dc8097013a024c00f83fd023e05aa022c65b07e2004400180430f1e3abc21282ff002f0b6471840118086195402284e701aa00443c78af9002e0b4c89b401780b600fc02284e701aa014c4ce801718ea2d6c05a8035096a008e37e8748802f00fc4ce8053008a139c00b8023229604f408a4023807e011427380d500b21c1c4ce805300221e3c32a802280b300fc4ce805300b600443c7804509ce035432a80430f5e12d43388023804601c200bc03f133a014c02d80110f1e011427380d5026a1954021801707de087413287af096a12dc0e18209006a27e433887e1083e190426f86851d5d005e01f899d00b6010c02284e70022005c3c780d50caa265c02f82170e061c1c03180651f5e01640db4065932e267402981ad06da22b48a540639efa122c41c883706da056c881405f932e2674029878f01aa19543d784b5006a27e433880b50c8229fc37787592129016e021803f008a139c008878f01aa195410c802f00961ebc02985c30ca6057c01180730dde1d640e04023834e09640d28eae802f035400e87090afa27e425a802f06a1004601f804509ce0354008801d0afa16044fc40118caa016c02f80110336160c7b5863f211a166a008c02300b61db401f804509ce03543838011030612da008c05f0046016c3b687650e22255401f804509ce035409a865505b2004435d881d103e437c2c08e2a8023004400b8fd3017602d416981aa80bf008c02d876d007e011427380d50e0e04d432a8839106e306c00c88db0ca612dc25a819d0fbe083202dc04509ce03540118707026a016c41c88371836006485687b90dda0714405882b1a6220dc41c87b9007e011427380d50086017c8a5804b05ae0bf417a405f838a20e432a8641033a0b9c5aa82ff11e22c5a02dc03f008a139c06a80230e0e1c4409a865500be1bb481d8789050e018c25684b512aa0854017804b1f9a019402d82e71055016e169803f008a139c02d815f0dde31da02dc7bf2296016c1998e77199a0ea41738dee80cb2d4473786bb10f20ccc09181272295018e388804509ce017c3768789007e40ec06a80230e0e04d432a89f91fca018c0328b5100da2fa42898f230e861aec16c806a80db2d4409a804b013a12dc685895507521aec035c8211c65019601f8fe5008a139c06a80230e0e1a1437785f70bf2187430d80650d961f8a032c065096e012c029807280cb25543318fcd0666399a031c65516ae3e1460d86ef0c263d9a02fc655007e) (ReplayFast.packedGroup 6 0xcea093c71d02aa00a41708a73021615f42704123817a0222090c57d0211047e163855c823b0b642c08664822f1e0c3c286d90dda22dc16d857f1ba903e624f906481ef052c83e40cf8da201aa052c31309e61e0a04ec79f1a7101d64aa84d50d02127c224406b8dda44d2030c4310e321aea021c95b13f500be4b18414802f437c7f285930c1d004600b806b013a0914187888507de0c8c052805300220334035809d06520c3c1f7806101aa11fc017801700861ee402f8a97098a01d47d7826508461b4c0e68c25021a4262052c01700d60274122830f110a0fbc052904513a6115204ed04b0d2a0272054c82b026620c42be85cc813b10d400b86bf1102004403080a9047e01ac38787b5018e42dc3278ae680d7018400880570156027400b801100860fbc442806b0846033c45a81890aad033e04e801100c2035425584a9005e1ee442380cf01ee1b4c16887f081ef03545ad80570dda1b5422888d519261e0c59f87d10655033e021802f013a40e40358003108e053c21183ef002e0b2c3e181cf0bb604e4067858f02d6331a067c62303f1027602b806100220274055c95f0153412c3ca80d4813b01840178011013a033458140a38f4a12ca04fc8db0c8216ca04ecb5b00c200bc3768017002203540358659013a051c09c809f079e0a4204fc0430846054444283ef1d66335c45885ff02d902760088017005e01845ad83ef01aa010c0358423013a015c376879500e608e42b18783045e0f2a04ec8850dda13642a985551d661dfc46a88b080d7018406a8b5b00ae0044266802f0dda010c06f813d00e613642a9855503821dfc20f830311b6235487e4061802e004427c84f300c2027c44280a301be04f4035805700e201cc81c8e5280d7028c09e801101be027c04e84f90052139c00b804300d6081c0a5864d036e31ac88c40a58e1e091425140a3813e0fbc04e8061002213cc27b80170086108c32c8885014622d488b8e7d0c361a22051ceb30a86116a04fc09d002237e400b8061013e196400884f9013a13cc24180a309ce00a40a885ed00fa412c03b823906f6338a051c09f002213e40a884e7002e151c03e409f802213e4273801701be055403e409d80c2004427c802909ce05cc04d854d0a821524250809d013e265c03c85ed029606e204fc0110a9a150404d806102e61524250809d191a152c27c802909ee139c00b81510cb205b42f68d0919d61cb464c409d802e220402183ef116a027432c84231d65027600b83ef082a20e40088043225604f408b807900ae099410481cd083e1f146e84061802217ac03040978d2e3efc39884c50f1615ba030c0610d32004427c80810afa025681c809385b2199203ec02900f90186030808080fb13043f7406b848a072a030c01109f200a427984e70afa09c4232405f92c6133a01fc5790ded00be008802f07e2037c1f783eb091600fc001402f805e00fe35790390ae900be81c802f012a000c008815101be0472017cfcd005e27748929060805f004406688b9005e099c17083b1029613e405b402f917201aa00bc01109b6017c06689cf007e01b402f80530022033401780171172136c3cf84f901aa25bc23f8003106e01cc095806100d6099c613858506dd01ae17083ae80c31e7c38884db13b617144e08a9506a6018443e81f6807f00fc02fc06d00bd01a626d80df21a1017e00b82db005e005c45c8063075e004426d87b700be019603585e6805f00441f880df005d017e02880110f3e1c444ee89df13e6443c4bf82250d2e08fc4f086cb0ead005e008801700c6017c05e80df07e20544014806900da059c16c8c9f198e32cc03581dd00c901b618583150bcd01ae3cf84db00ae0954313887313de2cfc03b4069802e00a4008805f01be05441f880bd00c6010c21284230402019413184db0bce0d7c3cf862680cb0044021805105160c543e488b70dda1c443cf878080bf005c031815500bd018e133823480bf00443cf87110dda00bc00b84db00be00ac03188b70efe139c27b84c300f221ac2da861d0136000c34484830366069c6674063805e0a9400b805f0056004426d89df0b8a075c54a806309ce18a2031c0110f3e1c44376802f002e136c02187830ad215ac0df800300c21b2c60d89d921b60a2a030c0030c96134c41c891080bf00443cf87110dda00bc00b84db008610bc279877f0f0615a42b588b7037e125432582a5183620e42e284d3152a244201fc01102dd00be00884db049d005e00880cd09b61bb454187110f3e13e486b896f0c72000c00b84cb04c6052434440178022136c4b7800300863ebc344842300d10046017801111060fbc01f8017133a014c18690b5058244f44e982b51fd9004600b803f133a004400189970382104c02f802f00a6010c173820500e21fac131835b02b60c543c788810f5e39ca02fc2d9007e005c4ce805f132e004400181c100a600bc030899700e21fac131835b062a22046f8406186e601c202fc03f002e267400880030086017c20f87c680bf00fc00b899d0022000c3e3805f002e0c0c0d280f480bf00fc00b899d0022011600188c8805f00fc00b899d0022000c464802f002200fc00b899d00a6011405780ab00bd0116031878f005e1bb400888470f7200fc00b899d0006010c06a8af9008a20ac0f983e70fe23fe41d982fd083e))) (q (q (ReplayFast.packedGroup 6 0xc603893a83670a2427c80cd016906c611f82630d7e1c3c3c78730835f29340398071098a08fc1318fbf20c505de05e80bf0269056e82d87d682b3196c3cb863d0c8a33fc22c8ce2829316cc50584ec81c7000c2028860812f000c04b814b029a439204bc481012e015611990750f3e13bc27b826309b605140af8627002a015435288a92179025e39e87b50052120438786ed02860144361800308fe13340718975149e022405e8567012e13dc11f8159022a0fe40a486a30d621acc35a8a6281c700a4240814300a21b0c214847f04a2253c21e80d501c61f5427b823f10621c3c02884810f6a1b0c214802902b625d44b9815704a211a44a79023149a116421d843d02161cbc3ee8fa10f160ac435889e30459056e26686ed005202240ac80bd0d461ac435986b50bd204541fc81490b160a620acc0910112099c05e8ff700f1050e001887d1102233422b40e388fe049c240812301aa139c01480e30e7a050a091c003029605340ac40e380a21c3c0ad812301c5056e361842912ea25cc234894f149a10ec7df41479566266a0a1c00310fa22046038ab31275038e38784810f6a1b0c21480971496293c86c83a5128e094422c843d02161f7415880e2812f000c23f87370e62025c262843b086e1e2c38d4135800609e2093c591010103b63358037001e16443c9904b000610142ef80ed0916214442982cd16c1044e001847f024e04f440886c3000611fc24080df03822ffc4868112824f11fc06a84e7024a015c3618cc316b6102c4e2827f139622241a5878b0182294421b9072824b053416087b50052014418882b91396443c0eb8a510f22074404881470e22278a08bc6990fad044e00181130ca1033e2028997091606ec05e900e81631a841fd4061819e049408b80b1085e004442187b900660c34093857d0b2a04d40a180610052055487d8c8313160af43cc910f02060bd469b84c71f5a1fe407381cf02e2222c1968cc880c3045c05880110f72210c01981430346237409381350b2616541868125137a01746af817702b61e2c3d181a109e2210c3dc806083431c3c36084c7161a1cca030c42f0da2133c17a84931ff2267c16582d7111601840e9415b8162141400881170f72210c0d188cb03e61e140ee8f248287045c05881270b261654278801110861ee401988cb03462acc2798143035623743c287170e3207746fb82e70516213c161413588de11cc06a4125822e02c40088124819f004408b80c99086076a058c1270afa004408b88430162000c16c81db004e0c34064817913fe281c61981e30566042c15e814f147503260088699057627342f7810b029e0322058c135019e445c008811710861ee40ad83150afa004416c802d0e46266408686ed0d3242dc4e6813d0bde453c0858599016203220adc0cf062a15f4008811710861ee416c8a0703c627fc619802d0e46042c159810d02960af417a84ad02b5033e08b80cf026b00b488b857d0022045c42180d509ce18f422f859913fe30cc0ed8b49057a0a52067c17302861ee409a84ad019d049e08b801113f9045e16d87b70066049c18981a108521b0481c9061035e02cc5438a79022e14144fc903b0afa427208bc2db0f6e0044332857d0b06045a0d7c1a1024e0ba416d8033036206bc21a41b1802215f43ff85830ffa27e442a8e411bde055446783df198106be83089cd0bde272c88787990d820b6c3db8665006a311c2828d5f08fe1e9c02980b5133a033481581ad898e20120d0c12706260b6c3db803300221b444c684cf0e1a2fe40b984c5003a076c18690610cca272c6af910f14a21e9c0d086910d2e3efc399887d0f163fe43588782834300443688bf9131a049c386801d03b60c3483080b314f21edc16d866513f231840b9831305d2203440488b7207618140d085bf1bcd049e3db80110dbe049c4c6847f1ffe16bc186883103b5049e016842b035a11fc241848108a6428c09341ad8dbe40e47ff41ab89e616c2013c027005a19aa0d4c3eb0375069e185830f0bcd00ce00888970d9626ac0d3803313960b6483082b30f72210c15e87ec834f0c541868252825b034c0e74117800628fa019c12d062a004401988550006443c44b86cb13561e74388894b047e251445b88cb022e0fac3db82db034e0c4c28290b70f0630cc13389db075d069e0088033000621544a588cb20020e6a0d2c8550313000c2f0412d8022225c3658255135500ce8878011112e1b2c01989ab047e095438880110f3a0c5408b850520320b6c3db8313062a41840598a79022e00d428291130efe1e0c45b8267101a1a5c113411780a22bea019c011112e1b2c4d5879d0e2208fc0968117006504b624184850259045e36f857f2002443c22e84630312139c0038fcd022e099c1128c7480671ee400888430065068e37688cb1055066e23f8483090e066a0cec4290d861114638819b89ea03520ccc05321e905e6232817908c5064e23f8487089906464ea87d902df21f4441816e831b15bc0b9856a83131b7c015846282bf1c440af418395121e7449d417788fe12144de416f8e221e7419d416d9512098c7d2416b84ce08920afc4db0ead056e341815981be23220a3c78b0f3e1f44387836482831bb40a087f482871bb45ad869f02830044716413996b616c43c4801104fd04b63cf871109aa) (ReplayFast.packedGroup 6 0x3dc43098f1b0a4e171a047c31300123fba03ac0d509ce019400587b30056011c02882df00ea07444ba912519863e5415d904b04c62a2415e834480eb0b7c03a800300161134361806520d61e7409e8bff08d6425c418887d122901d6005844d0d8620d42bc8074810b02144bd901303a102162bc86c3005204f488c82bd0fb629845338a6921061e6426b90150b8e192c294826f011101d6032800b00fe0af4160904b04c6219a032c00b0056019403a807b800611fc419802905be08ec004849b093a0214075865b017e05346858be91c6601ec1904085906611fc11d8c610d860b7c3d9813d16b2003c873857d197224544e688830bde038c0a5850c80eb11fc32a8583106601d412981eb011d01d62c1813d00ea259430984152052446451182bd066d01d62c188330d8615e4814807f14460b0486c913d04c60d9c0ba406580ea0354273802b008e01440148065029a15ec0e8406585be0354015800b00ca000c22686c309ce20cc3d9804700a200a409e8cb9122a272c44181d7019d01fe3d9807e80eb00ac00580d700cb11340c985790505002e015804700a200a40c78075080e1e74835889709a208bc2c1819300ca002c04184ad01aa142431b8ee68017063c21480050016046203ac02902d600ac05b81730e22063c21486cb008e014401483130232272c4e680b3221e197c2f78a7903ba0074286814b029a04f403a80030936127402287c303761f4c07a80dd08de0b4410d828503ca0f143c440758f6e10bc36582df008e014441b8655000a202403a866d0d2e021438a822c83bb0c4c16f80290afa160c8739011001e2d640a683c9038902de01480b702d7161436f817901f327fc6198118816f035427387110d96011c028842f062604644e581d7016e074409e81891bd22d6205bc04700a200a40c784290232272c32f80b701aa139c0c980f9017a02fc0028b9c82331edc16f80d305760c2c201904b04c622941c140f98caa10a44e589cd109a197c26b8537087e40a205bc57d0b06020204ec57d0b0609f203acf3b16720a0479d90a91e8500ae02380510052136c3cf802b08fe059c04e87b302d610ac36f817913fe281c54c8231144601d40c8800301f215ac361824f0232099c1108223208e20cc05b419189b61a0441a85c70b96192c08680df0ad501d63d9802b02ce11fc3cf871109b615242a6809b0ef203e4017807504c620d42e58191021a44aa0b5c09d0f66059c23f879f0e22136c0ee849500120c4c05286c30d0220d47f7826709a61f545308a692106135c1278254813b11fc3cf871109b6011c16f86cb013a057c11f87b708060aec11b89cb014a443c0b5402b8f3e136c023805101aa419427384f30b0a1b7c0ef81f70006048c01541f7906a120c11d41df8052035427985850dbe05e44ff8c3309ee139c832879f099a1c4426d804700a2101c15f81f701a622448509119029a081c015c02b017a077a0d3c011076e0ed40d383eb13250b2602984ae854b2d6c3c5878f05490abe202825704ea03743d482ae80270a14009419b88fe066c22642c5953243641cd8107006a14147d342b58e0e12d2158c6ad0f7a166c7f442ad819a19c41e98c26855708f43878405132e0df41bf823f10fa388c44d42a9a0d61fa2078c0f105963eda0f6c93d03da24fa153c5fb0c06142214dd0ed04350a0e41a885d1dc506a609581a8816f05e44ff9001204629d411290551005008e06a80b70096008c258427b87ea05e20a8c151131909ce1698c3683b70c44330415182a2076a12ad1070b8d08a616085a90451085605e87f71339071e54484bc82cf160c2af4151803a160c421411b8e221e74177408f8b06254a03bc28304e6086a032c64b0cae1322023c0470066102a023c04708162a0c01481c6808f015c12a8047027a01dc26884e3081600443ce8a8300ca139c274831321ae233c463875c808f350413d840b15060a6c03280bf02a2011c3f783ed05c2059c5b48b6d05fe0bb2023c26b08162a0c2f3830b1a82099c14d87b300ca03940258047042a023c08d8974854b41ac27e429b88160a6c01480110542071e16c806512ba071c13289ed08350a86273901885371c840088c7504250196032840a853310b439242958dda43e2054c1e101510a4e24387f8851f100c19141a1848a0682146c5810ce90a1e86680cc805700ac20442798fce2a22138c29b00c109be0a682dc84d3078419e426598da018212fc0291905096680b8bc284a700a444f424f8de603320e8c02903a106fe00881be83570c4c0d5416f911205ba0afc79f02bd092e395828884930b3c35b41c98dce07220cac1950005091e33487b884771edc2d7423983c243ba11bc6df1ffd08d62739090845f000c50e42298d7e1972113c003142108760f08fc280f701ec0f04219a16a01820dac1e10369040e88b8102842f11fc3fd421589ce092a109c7110ef5084632980d4841b078417941c383862882099c1e10265082e0f0882e8413078441542078d12000a102c1e1101502c60f080b084071a742a1420183c20d320ffc1e10b6507e60f085e883d31b0c41f41e19196004439e41df8ade026c2b541dd891a11320e9c7c11c5d073602984f5019a309c1ee86708397412c3268a4281a312ac06841bd837a042a0e2c0031576042a0dfc003037b052c0a7896c836b)) (q (ReplayFast.packedGroup 6 0x7c011802521d229cc6a7402580c2008e00f904b000200b42c286df02f227fc215800b1f3a43a46ab401f85be000401685850dbe05e44ff8c330f6e100c15d40018016000400882e1004600d44de850513f211fc2be87b700c23f3415d86bf1396273489e8799221e17bc4e980250062007c0018c61035a06f200fc0230a0a00d400080611f9a0b843db82bb13961e64887800b085e44f44e980250062083c82589cd09ae0ba402989f90afa26f423f883515fe37bc4bd801f133a03d41b083f88063412c02989bd0e1a12543ca8693033900960298d5f058222243d3834f221a02d2011c03f004600043db8025012a1fbc135857d21ce003c0188186807f008c00084f300da009600587b7018d008e012800b0046222435f87b30002055401482e119860b044e6913d0bde29843a881c4804b000401187b30b060252011c0610003002c0118035051226f428289f908fe15f416f802500a6060405d87b7029600fc35f806318c2131c65c89cb139a1e642f7844300021432031c10d0cae20d41628bc6807f10d40118505137a0a24189800b1abe00940bd803f0d7e222403a83bb0e1e307a01fc02305121414005802502f626f423f803506260b7c33b8075069200fc0d089cb18c2133c42684c5042900fe3db8349057500960118035019a19da011c065001600fc00980632096008c06a80250006127403d906b027e01fc19085e3041e24fc07a837708e101fe24e849b20960abc037c11f01e9009601180d508fe018c027904b05be0194005803f002600a42c18835003a01bc2498491004a371c0f5897a804b20d47ce904b05be101401280f5058e0b34175821b04ae34ba037c8350b0600a400584c7202e079c4f8864b0caa4364137850c8047018c027904b007e139c004807f02ee035c03780230296038a03fc5010012139c0318f9d009e412c16f800b00ca1afc01f80130052160c41a806f080a020c01280f5057a0b1c3728f9500fe0bac4c38a6f12e6272c0848fb5019e443c227844b0b7a22dc125817d032a381a012c58320960b7c005823f048609040ba89cb139a02cc2f78a79021240b408781110d361b8436d81fb004a197a041c8350b0600a400584c7202e121c0f389f10c96420c067406385be019401f83130016330c87f913d04fe015c5ad82a50182298411f813100c620d42638c610719019600582df0f6e0c4c01f806501aa01d421a8077880628643c8407584fe09ac5ad87890f062be48354065886a01940058009131a1b0401f90f10f6e0b7c18984030576272c8878a510f2209fc02b8b5b054a030411f8739110a0692032c009131a00fc00590f10a02139c3db82df0b06040c03282bb01a60c2c201804f00de0aac1248a53143600f2037c14d017e008a032c5830016272c4e687990bde0a4c6e38ec7027a414201fc00b09e61c3406a86c1092a059c032803f106a1ecc00582df069601fc825806f057a261c61989d50576185c3ea406585be019421a406fa09600a46e3850d06ce35b2036c057015501963db84f301aa059c24a80290626002c20182bb1396273488785ef0f22371c286823d027204f406f814b077e06da031c00b0d7e2224160873920da3e52011c0290bc9002e023800b00661ecc011802d0b0a1b7c0bc813b13fd008e00580110f3a1c4418980230a0a01b43bf8783116e099c138802b8296053c7f340238626002c008879d0e2200cc3d982e1008e018c0aa802300121dfc3c188b7119e350c01590e700ca083c0378003034e39644ee406f8016055401982e1106a166c660860702e1019600582e100221e743888313004600243c1877f119e011c6a1802b21ce15f445b847f006612547da89a30321008e00580330f66011c01180d480570554023800d006e0a2c12d829f053a01c4825813d049a0fb4659402389ce283a005cad10016008c015806507363e3c27c89ff1866120411d883107764212032c02300160a24345402b80de0194015406f8046002c36c8289023501960c78023112e002c1cd89ff140e30cc0f180d300de066c03284ad09b63ebc08689f480df21540e740658b0a020c7768dd713ea08dc086830b067e0922015c18f0016014c011889705be00d43db802b02e6060403280750006215424d849d00de073c0968fe905960b44059857d00ee29e405d80b5101a032c45b821b127e0f0c0f24075806a10bc024810d0cae12dc3758aa51fd22ac4610801f0c6a40c2032c173006a014c44b80cd0f5a3e9424b8499039a066405a8261078e01dc42b893c8057008c0d2800b01aa140c011809d112e1b2c16f82b10fe5008e005802b08fe008c3d9883305121c44032823b0512014c01a83130012083c0c082df0f1202ec169865b07b638ca032c71109f2059c3cf83f7014a1b7c25340238056002c16f817300a6063c144871100ea084405b82270cb6019401685850736008c503814b033d019600187110512014c0b98035062602ec3c483d507b622dc6f5834900c902de25684b706261d2203ac71100160a2401581730f3e0fdc2ac80a480cb229416780b9039e1754123402b80160354273802b10660a5c4de402b801626f407c839a8017011c028802b001601943ce906b00ea11fc047840f09d2281c11881d1016e16145ff8003003a417205bc47f081e2a645118583106a0074256808312ca) (ReplayFast.packedGroup 6 0x22242f789d3038a0d541a7814b029e06a2003c001004a00c484580231abe086403082d905821ed41a589cb139a44f444486bf221e17bc4e98a61069e08a43eb85bf0e460424083805d000e054a022c0d50f0a084415a4031800200940088031180e0554014806a8063008c012821900c20b043da913d11121afc12f8a610451008e5688001004a004402286c100ee357c84580310006301c2c3805f098e120403d870f161a008a03dc00100ee00c42c3805f004a004411a800100ee00c42c3805f0902011426380252116357c10c806105821ed44e5888911a229447df405f8002009403b908b008a357c0088b4b00be1e9a03bc025005205540188001004a0044603806b84320b64031c09d139900c6018804480bf018c4db40458016000437680250022084c3ce901d00d6028405380ad04ee02bc28384ff00be000c60381b520ba223444e90a1008a158420e82ff0345017e000800b004a0044376901d00d6141404d871d0902139c02f843880d7002c000802500221bb480e84e7008e00a40aa8c4912ea018e892821880bf27fc6198218806300c42bc834a80630184012c00b0062000c0318025048a1c3c02f86bf11120b043da8cc3051e272c89e83eb14a2298439887d70f1620c41de905c80bf000401880630dda083400f805f051201ac10b807b02e6040403b407b8002002c018858b0b1e009418886ed00c605ec3c482f903421c5c38c8fbb209101de0008031003e085c4238003004a0c4403182450e1e05cc878898d161a2a5c011406b8002002c02986ed0f72211c10482e503aa1c740d980d10952003c078405f80021bb4018820d0afa0a8c00f8027004a018c3c88077136e1a6413d403d805a0fd4128811702f100c60058063004a091438780310d7e22241a58cc31396443c528824b20661cc4262878b02fa198a018c001004a0c4403187b9020600f42c0803100d6017c421801d068226348608b0c80bf0004376838b040a1c8c086813d133a453c4eb8f590b3100c6005803d00be00c402982890e3a13e43c28211014500c6000805f007a160408187b9004a0c440318791136e055c1fa8a9b082204f406f80d50062210c0778a97098a193201ec00b0002040c01283110dda018c01e806b00a60a24282885b1fca00d405d878905f205ec0b186b50e32068414c406b80021ee401280630f2226dc822815714960d04421838b1f46023c52e403d8002002c08187b9004a0c4403182450e1e1bb4266870d09e6025421486c101aa00a43c88051092e12644db89bb208a253c5138979149600c441888431092221454b8731098a10fc3c587850efe099c13a82850e2e0a1c10d818d05a2192c2e785c7021a15f433c8d3d223100c6000802500c61e444db815700521bb41c582051f46023c2be82bd027a037c08591190c9a052c2a981b8804b000403189c50d3e015c5ad827f08061e2c27380c1047e00c401286bf11120b043da8cc3139644f452889d30e621ce41aa8697098a04ac03d84c7071a123c23f88d0806300045ad805704fe030411f869f09ce27143c5840300c600f435f888905821ed41a58cc30af2272c89e80312002294453087390b760d5c1c6403d80021a7c27389c50f1608f413580570dda040c0b9898d00d600b42c0843913fe281c54c89c303c6284c01e84f900f6094c09e403d80021ee42638259007a14d442185b900e901ee2a2908080d7000400587b9064e0c9434f89c5085e017427984fb00d600a436387af108627f40d1807f077222640e7893f057a19ec086807a813b17bc0e240958002033402984f1006a13d46138181055a066408683d7078e082c1f98c24811f043418d4083892e126410d407f8002164c2ca860e80f70004376838b00ea417c15940758002082410282d50241018e000806315a228e403a906f0136062203ac00100c62b4451c8047062201d46618113139640040eb807b00fe13a402087d280ff000402380510e22009c3cf90750246278c2ee407b801600040318047062201d4661913d14c227342f7802715a21b0c51c85910cd6052400782d516b205340e2407580021bb401386cb054639ac106805b16b215f415e814d14d60aca031c0010e2a018c16087b50572272c800807520de066c27384390a0901d603182c10e2a1ed415c89cb20021e64032803f00ea131480a896480eb000403182c10e2a1ed415c89cb2002019489e8a61008e184c03d81e900ea0a84092407b80c6184c16087150f6a0ae489e8a61089a05bc04788390fb101d6005806305821c543da82b9227a298436181e903ea1f6c3ce8bff10fa20c449e40658cfa0a32031c001003242b40818063051241bc0d98213059205cc32a810d04e5018e0008103031e42b488087110d961c54023806300ea035403280fb068e02640ed8c1a80cb000438890ad2202063c365810300c601d473586ed085e439c60d85951602019410983cd041501d600580010dda1ee40b9801d1ab6072410484b707820f5c024804b09d5019632a8103164a15c407740638002011c028871102be1e7c83a803f047e278c2088ff1044900fe00084f320e900c6000800b16b609fc34f89c50dda3fdc2a5844a804b000442381730311008e00587370e6621f44fb401f800213c42c8820c80170784000c00b000210ac01685850dbe05e44ff8a0703c6)))) (q (q (q (ReplayFast.packedGroup 6 0x160427486f9003a27fc61982b9056e0c2c16a838b0552027c0f84025800e1244249811e800b00e400c80d508fe005401080310052131c02589f11386420c50a8025000e005401c804b1386285421480211f3a00a44f882f1208a0014263813f00321c3c8258b1d0076010c05e90931051010e000800b000e008406a84ad08fe010c06c84b7109608e40e481ed0e2e1c64450807e8087001c8258b6300f22ecc09786928077002c0038001000a008400a84c7007204fc00c904b190a3c342b28e868073001c00c8015209600ec07a8039057a0b3c4ba883911021ed435f8a368077002c010865501aa043405f843305a62d7a01cc00700160054010878f1f3a1c3c018904b0052101407a82bd059e20e444087b50d7e1f5c5308a67227a294415c82b70e5e1cc40d8830b05aa131410f807901ee0f8a002c021002a131c00c80d5095a10a40188293000a010a00cc007000200540108f9d0e1e00c401484e7003225d44b99083118a055c1fa8a4d14261be428080090076012c01c810d0cae023c12982d50afa02c47dd84490316001455b894e8073001c0048501163a41dc01c404b800e00040109017019100ee010878f0046263444086bf071a1cba011c655090e00ea00cc00709ce008400a8031209600bc0e88637163a006433d8023017a012c01c879701320a9c87080728073000400384fb1fae00e2025c02100620054273802f03a2006433d809b090e131c52b800b000e0004202904b1da231f42b28e788047002c0038001004200c400a84e7005e074400c867b163a101432586ed0026412c014808b0112099c0a58ffd043a0f940db82d506160c7c06e80d9004600fc73887b503860aec10d89cb10961e8c800870b0df20022011c00109ce121c26385371426285c54c88c50872405c27d807f13f9006600380210c6e080c39a839500120e34225886f090e15e476240158002008401880290e22261400c8d5b04ce0a14011804f12ea0fd4032801512ca0014214894e802b002c003871103920354131904b004201e44f784330096005408f9118809f001c131904b004200a40438acf01dd008e0058001000e1c4400c8d5b050a072406a89852096052c0a68405036e012c0374019800e1c440108193006200a4273801912ea0fd451386f900121134214894f000a27bc336800d002a008c3da85792202271c0424019800e000427382630042064c018904b005e192c31b804f017a045403880792202006426289650046079a027c00b0002001c010803103a2101401789850e221bb41318047209600a4045808904ce278c0a5811b1ffa1e6c0db873505ca0364454811f070900fe0038151004100be0038021005207440674021800e0084008806102da00bc03687b5018d00be0038021002205b40aa802909ce130402e4021801600040038021032e00fc25484ab013600bc3e880e103e61e140e18285023e086c171885308020c22017c001000e002c0108197007e026c25584a900aa00bc02f806709a6048c0018f9d009e412c03580690b1e03d4077847101ce19341b6837702d2155443d8d1880d7001c005870f0f6a412c41880ef01ea11c432682bd047e0db41b084c50e4e442a034c007000208042ce81f90386050201fc0070002002c7ce802100aa1c3c02f806709a6065c36181230006013c01f842b209600a406a84e7012e01a403580bd0a8e02244ba8973129e293421f872f1d9223cc768406b8002001c01f805f0042065c8258f9d01aa139c04b87b500ce134c215806b00420202034c0070002017c010819720963e7401f80d509ce025c03384d30d86048c3da804f005201a405e80db01c202244ba83f504a201043ea883103fe08042ce82e503861e3410d40698002001c01f805f0042065c8258f9d01aa139c04b87b500ce134c215806900d701044ff883b035d01a6000800700be00840cb904b1f3a00fc06a84e7012e13dc017806709a6048c0348c8d00f205a4035837719cd01ae00381ca80d3001c000805f0042065c8258f9d007e139c04b806709a61b0c09187b5009e00a42628545088227c43cc908314ce02443ea89e3106207e202ac0070002015201ec1d30c1d00be003904b01be04d2010c00700be1ed401f904b00521604010814d1536262c86c90011446019401e847f00d215e401780ee80d3001c005810d0b9607bc03d88310c96051a01ec03f00422a6c4c590010b02035420884831bf10086003800b007e160402f87b51f3a013c215904b0052101403480df00d6263c51586bf0e1e06dc15e883902961f5c01e8a6112ea436489e82f1206a041408582b900421b8c36e811105aa0c2c1f0872704ce090c1208087018a26040fd406b800e412c20280df00d6446424580d50a86193201fc001007e1254093403f8e1a002c003800109e213cc01f80d508fe017c3da857900ee01ec0d590470d461ac413a8285038643b4041407b821a20e432c855b209a173a03bc0070016000427980d5092e1334278904b080a2c7406f806b131e07043178679052209a438b807e80d7001c82584052232037c0e085530c99017e003843480bb001c3f7895f00ae151c0a24031800e013a012c657017e053429f808704ce05ea011c007106220e484240078002001c0128011180e009c00180312116008c6af821900c20b6416089cd227a) (ReplayFast.packedGroup 5 0x13144b284e309a202f44ce8657002612b406a84e7214e1be2009c0050002005a007c005000e039c094400d942200160008007004200340098007002a003c00285a502aa22f403e4015801e001416c897512e644948118014801f002c0038001000a00440068c070006060a006c007001600142d281550042003405f800f03fa023402884e70fde10cc06a400f801a043400282d912ea055c634400d800e00840068019000a004401f82d920721ed404980c7023a0aec2be910112be015c40a8b5b04d6272c00780370182075c88c8335004a013200cc007000a004413181c6801b001416c8011001a012c4f89045227a005669b8b5b04c9003600080070042001416c8155002200a4023803304c60a846248975118a055c80a84c5028a19fc08540058016001c0008021006200140018f9d001a04fc603908520ba24fc387878b10fa0054017897512e60fd452682791f5213141c6848f18ee11fc0208200802b000400380050042004e2748818801b0014010800d0026139c2748c6101a9004e0038021000a0034568878f209605dc0018031005e25cc8418a4d1426004c32d853b0a7a11fc1c64013800e00040108005001a2b443c78f9d0e1e05fc43784c50286380a006c0071f3a412c010800502ee0034387878f098e004c32d801509ce13a406a801f08fe42fc09b853e802b001c01080130cb60034825800502ee000c018802f211209b2009c00700160004010800d098e1e3c37680052096038c09a80dd0026035457c87850efe0f5c35881330baa0822009c0070002412c010800502ee000c01884e7013600bc0769083090214e2006c007001600048258021000a05dc00182630026196c00680d508662f5c08a8184801b001c00080210026196c4c28263209600140bb80030062139c017897521060fd4509800d13de01c426280e50a6e12043c9400d8002026c273814d00060084014800d0cd612040ac8460802700040058007130a1c44131800520961014071813501b2004c6ad81c9050a0f4c08f837c80270004003800501c60584010809b01da14243cb80c2800b000400580210dda006406a847f0076043432b80bf0086131400289752106055c5138a13011e14fc16a878b15da02a2002c0070016000400c80d5000a010c22381c3004200ec02480bf029a00e400a86ed002600c401481d1010e13a413384911ab61e1435887a90535010e00580070002008400c80d50076012400a84330cae05340868039000a00fc23f904b005201e4039825d001a44040f786630d920a5201dc007000200e4002803f0f6a008400a8019094a0354009904b163a0abc07a82bd004a)) (q (ReplayFast.packedGroup 4 0x2400f904b001e1bb401081d9088e008c28381f1040a162c077801b0531008e0028001003e008426f81d9001e0a240048d5b062e1c5c4d44021800e007c82589b0802b002c0008007000a007c00b87b500261afc0048143051200648258ad3089e0e34364817d0f161cbc5278251002a20c4603815b0f5e095c06583f8803f000400580050512006402980090b0e007c04d878504221c1c258401f800a000414480190012000c006801f0cb6301c002800b000e000409f80d509fe003c0048003127e223c4508f90803f001c000800501aa13fc14480190026131c00485870902005c0a180031dea3e7c76440178002002c003800520960a243768009059e211c106805b01e6073c2c782f91126229c27f90a0802b0624004c0050002004c0078053001200b42c086ed05121c7c00c801509ce141c27f86f913fe281c54c89c303c6284c511801f03e20084086801712f500860038005209610140ae8af0803f000400390170046032200cc007000a002c57384f90e3a15543c24009801600140008053001e26f442d8fe5006a002414481b30f0a08446ad8707096e0f6200bc83100e9005600580050089004e0038005000208cc007801300a627bc27184d120de141c850803c802700040038005001e08cc029819b2096098c4f780710586) (ReplayFast.packedGroup 3 0xc004800b000a0004031800e800700140018007037d002616c8002800300140008009180d002e0028001004d00160038009000600140058581005a0b647e6800f0e46273408685ef132e1064085814b15e1002e0008009001600340018007000a141481d901d0e1e437c2be82d91f9a003c82589cb139a443c2f78011020e3f64086822b133a08fc238401180060014015400f8006001402c805e801b000437640098022000e0038001000a004c0048003001a1bb4144800f2096006400b81430d7e007c00a80211062301c00e80ef0cb6006c074841506c624540ec80fd01fe0a640b28c048043001c0028001002a))) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529996 : (runProg 6 (evenMask 217) (nextS,get4 nextS 0) p529996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z992 := (m.upC 19 0 [18, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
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
  intro h6 h10 h11 h25 h55 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u11 (R u1 Z420 1) 11) 25)
  have u75 := (R u11 Z512 11)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s529996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3018,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1009 84),Z3645,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1633,(R Z4926 u76 76),Z1633,Z1633⟩,⟨(R u109 Z2321 109),Z5607,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z309,Z3169,Z309,Z309⟩,⟨(R u119 Z1171 119),Z3863,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1819,Z5151,Z1819,Z1819⟩,⟨Z2480,Z5714,Z2480,Z2480⟩⟩,⟨⟨(R u11 Z532 11),Z3279,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u84 Z1429 84),Z4474,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u119 Z2020 119),Z5299,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u84 Z2669 84),Z5787,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z784,Z3397,Z784,Z784⟩,⟨Z1550,Z4784,Z1550,Z1550⟩,⟨(R u11 Z2198 11),Z5456,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R u119 Z2835 119),Z5865,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3041,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z3719,Z1027,Z1027⟩,⟨Z1655,(R Z4986 u76 76),Z1655,Z1655⟩,⟨(R u109 Z2364 109),(R Z5633 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z336,Z3200,Z336,Z336⟩,⟨(R u84 Z1215 84),Z3990,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1856,Z5213,Z1856,Z1856⟩,⟨(R u113 Z2506 113),(R Z5732 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3297,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1481,Z4560,Z1481,Z1481⟩,⟨Z2041,Z5319,Z2041,Z2041⟩,⟨Z2734,Z5807,Z2734,Z2734⟩⟩,⟨⟨Z802,Z3469,Z802,Z802⟩,⟨Z1568,Z4833,Z1568,Z1568⟩,⟨(R Z2241 u75 75),Z5484,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u119 Z2870 119),Z5886,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3078,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1080,Z3771,Z1080,Z1080⟩,⟨Z1733,(R Z5031 u76 76),Z1733,Z1733⟩,⟨(R u109 Z2421 109),Z5651,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z363,(R Z3236 u55 55),Z363,Z363⟩,⟨(R u25 Z1295 25),Z4216,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨(R u109 Z1912 109),Z5244,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u49 Z2528 49),Z5752,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z712 70),Z3314,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1509,Z4674,Z1509,Z1509⟩,⟨Z2057,Z5368,Z2057,Z2057⟩,⟨Z2771,Z5828,Z2771,Z2771⟩⟩,⟨⟨(R Z829 u76 76),Z3536,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1584,Z4859,Z1584,Z1584⟩,⟨Z2260,Z5506,Z2260,Z2260⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3101,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1121 70),Z3842,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1788,Z5091,Z1788,Z1788⟩,⟨Z2458,Z5681,Z2458,Z2458⟩⟩,⟨⟨(R u70 Z395 70),Z3260,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u11 Z1360 11),Z4340,(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨(R u70 Z1969 70),Z5268,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u49 Z2590 49),(R Z5770 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z760,Z3330,Z760,Z760⟩,⟨Z1531,Z4751,Z1531,Z1531⟩,⟨Z2074,Z5410,Z2074,Z2074⟩,⟨(R u119 Z2816 119),(R Z5844 u106 106),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u84 Z970 84),Z3612,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1601,Z4890,Z1601,Z1601⟩,⟨(R (R Z2294 u76 76) u106 106),Z5574,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z2976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3023,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),Z3654,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1638,(R Z4941 u76 76),Z1638,Z1638⟩,⟨(R u109 Z2325 109),Z5619,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z322,Z3176,Z322,Z322⟩,⟨(R u119 Z1175 119),Z3875,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1843,(R Z5172 u106 106),Z1843,Z1843⟩,⟨Z2484,Z5720,Z2484,Z2484⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z3283,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R Z1443 u76 76),Z4498,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2025,Z5303,Z2025,Z2025⟩,⟨(R u84 Z2674 84),Z5793,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z790,Z3425,Z790,Z790⟩,⟨Z1554,Z4802,Z1554,Z1554⟩,⟨Z2217,Z5462,Z2217,Z2217⟩,⟨(R u119 Z2839 119),Z5869,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3048,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1046 u17 17),Z3729,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4997 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z5639,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z343,Z3204,Z343,Z343⟩,⟨(R u84 Z1225 84),Z4030,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1861,Z5218,Z1861,Z1861⟩,⟨(R u113 Z2510 113),Z5740,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z665,Z3301,Z665,Z665⟩,⟨(R Z1494 u89 89),Z4580,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨Z2045,Z5329,Z2045,Z2045⟩,⟨Z2748,Z5811,Z2748,Z2748⟩⟩,⟨⟨Z811,Z3498,Z811,Z811⟩,⟨Z1572,Z4839,Z1572,Z1572⟩,⟨Z2245,(R Z5488 u106 106),Z2245,Z2245⟩,(R u119 Z2875 119)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3082,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1104,Z3789,Z1104,Z1104⟩,⟨(R Z1759 u106 106),(R (R Z5038 u76 76) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2433,(R Z5656 u106 106),Z2433,Z2433⟩⟩,⟨⟨(R u70 Z381 70),Z3241,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1327,Z4238,Z1327,Z1327⟩,⟨(R Z1946 u6 6),Z5249,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2551 113),Z5756,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3318,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1516,Z4682,Z1516,Z1516⟩,⟨Z2061,Z5372,Z2061,Z2061⟩,⟨Z2775,Z5832,Z2775,Z2775⟩⟩,⟨⟨(R u20 Z895 20),Z3557,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1588,Z4868,Z1588,Z1588⟩,⟨Z2264,(R Z5514 u106 106),Z2264,Z2264⟩,Z2958⟩⟩,⟨⟨⟨(R u70 Z287 70),(R u45 Z3108 45),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1143,Z3848,Z1143,Z1143⟩,⟨Z1797,Z5113,Z1797,Z1797⟩,⟨Z2467,Z5693,Z2467,Z2467⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3267,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1390 u75 75) u89 89),Z4384,(R (R Z1390 u75 75) u89 89),(R (R Z1390 u75 75) u89 89)⟩,⟨Z1984,Z5277,Z1984,Z1984⟩,⟨(R u113 Z2603 113),Z5775,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z772 u75 75),Z3335,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1535,Z4771,Z1535,Z1535⟩,⟨Z2079,Z5434,Z2079,Z2079⟩,⟨(R u119 Z2820 119),Z5853,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u20 Z993 20),Z3617,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1605,Z4895,Z1605,Z1605⟩,⟨(R u45 Z2301 45),Z5592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3028,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z3686,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1642,(R Z4962 u76 76),Z1642,Z1642⟩,⟨(R u45 Z2330 45),Z5623,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z326,Z3189,Z326,Z326⟩,⟨(R u20 Z1189 20),Z3885,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1847,Z5189,Z1847,Z1847⟩,⟨(R u49 Z2490 49),Z5724,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u11 Z575 11),Z3287,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨(R u25 Z1452 25),Z4520,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨Z2033,Z5307,Z2033,Z2033⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z5798 u106 106),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z794,Z3434,Z794,Z794⟩,⟨Z1558,Z4810,Z1558,Z1558⟩,⟨Z2223,Z5467,Z2223,Z2223⟩,⟨Z2856,Z5877,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1058,Z3760,Z1058,Z1058⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2396 45),Z5643,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z347,Z3208,Z347,Z347⟩,⟨(R u25 Z1236 25),(R Z4070 u76 76),(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1867,Z5223,Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z5744,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z3306,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R Z1498 u89 89),Z4618,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2049,Z5352,Z2049,Z2049⟩,⟨Z2756,Z5815,Z2756,Z2756⟩⟩,⟨⟨Z818,Z3514,Z818,Z818⟩,⟨Z1576,Z4845,Z1576,Z1576⟩,⟨Z2250,Z5496,Z2250,Z2250⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3086,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1110 70),Z3814,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5046 u76 76),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2446,Z5661,Z2446,Z2446⟩⟩,⟨⟨Z386,(R u119 Z3246 119),Z386,Z386⟩,⟨(R u74 Z1334 74),Z4271,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u70 Z1960 70),Z5260,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2556 113),Z5760,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z732,Z3322,Z732,Z732⟩,⟨Z1523,Z4698,Z1523,Z1523⟩,⟨Z2066,(R Z5383 u106 106),Z2066,Z2066⟩,⟨Z2780,Z5836,Z2780,Z2780⟩⟩,⟨⟨(R u84 Z924 84),Z3566,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1592,Z4873,Z1592,Z1592⟩,⟨Z2273,Z5539,Z2273,Z2273⟩,Z2963⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),(R u109 Z3139 109),(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u119 Z1159 119),Z3853,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨Z1808,Z5140,Z1808,Z1808⟩,⟨Z2471,Z5700,Z2471,Z2471⟩⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),Z3271,(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106)⟩,⟨(R u20 Z1399 20),Z4430,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2007,Z5284,Z2007,Z2007⟩,⟨(R u119 (R u113 Z2614 113) 119),Z5779,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z776 u75 75),Z3382,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1539,Z4776,Z1539,Z1539⟩,⟨(R u45 Z2084 45),Z5441,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u119 Z2827 119),Z5857,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u20 Z1001 20),Z3632,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1616,Z4899,Z1616,Z1616⟩,⟨(R u109 Z2313 109),Z5596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3033,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1021 84),Z3692,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1648,(R Z4974 u76 76),Z1648,Z1648⟩,⟨(R u109 Z2357 109),Z5628,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z332,Z3196,Z332,Z332⟩,⟨(R u20 Z1201 20),Z3891,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1851,Z5203,Z1851,Z1851⟩,⟨(R u49 Z2496 49),Z5728,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z639 u9 9),Z3291,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1464 25),Z4536,(R u25 Z1464 25),(R u25 Z1464 25)⟩,⟨Z2037,Z5312,Z2037,Z2037⟩,⟨(R u119 (R u113 Z2719 113) 119),Z5803,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z798,Z3452,Z798,Z798⟩,⟨Z1563,Z4824,Z1563,Z1563⟩,⟨(R Z2237 u75 75),Z5476,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z2865 u55 55),Z5882,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3064,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1072,Z3764,Z1072,Z1072⟩,⟨Z1724,(R Z5023 u76 76),Z1724,Z1724⟩,⟨(R u109 Z2411 109),Z5647,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z351,Z3218,Z351,Z351⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),Z4194,(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨(R u45 Z1873 45),(R Z5240 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2519 113),Z5748,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z3310,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1502,Z4638,Z1502,Z1502⟩,⟨Z2053,Z5364,Z2053,Z2053⟩,⟨Z2760,Z5824,Z2760,Z2760⟩⟩,⟨⟨(R Z825 u76 76),Z3522,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1580,Z4854,Z1580,Z1580⟩,⟨Z2255,Z5502,Z2255,Z2255⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3094,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1117,Z3826,Z1117,Z1117⟩,⟨Z1773,(R Z5052 u76 76),Z1773,Z1773⟩,⟨Z2454,Z5670,Z2454,Z2454⟩⟩,⟨⟨(R u70 Z390 70),(R u119 Z3252 119),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u25 (R u11 Z1353 11) 25),Z4328,(R u25 (R u11 Z1353 11) 25),(R u25 (R u11 Z1353 11) 25)⟩,⟨(R u70 Z1965 70),Z5264,(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨Z2575,Z5764,Z2575,Z2575⟩⟩,⟨⟨Z752,Z3326,Z752,Z752⟩,⟨Z1527,(R Z4734 u76 76),Z1527,Z1527⟩,⟨Z2070,Z5403,Z2070,Z2070⟩,⟨Z2784,(R Z5840 u106 106),Z2784,Z2784⟩⟩,⟨⟨(R u20 Z945 20),Z3606,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1597,Z4879,Z1597,Z1597⟩,⟨(R (R Z2290 u76 76) u106 106),Z5546,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z2969⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),(R u109 Z3150 109),(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1166,Z3857,Z1166,Z1166⟩,⟨Z1814,Z5146,Z1814,Z1814⟩,⟨Z2476,Z5708,Z2476,Z2476⟩⟩,⟨⟨(R u11 Z519 11),Z3275,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u20 Z1412 20),Z4446,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u119 Z2013 119),Z5289,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u20 Z2647 20),Z5783,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z780,Z3388,Z780,Z780⟩,⟨Z1545,Z4780,Z1545,Z1545⟩,⟨Z2150,Z5446,Z2150,Z2150⟩,⟨(R u119 Z2831 119),Z5861,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u20 Z1005 20),Z3639,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1629,(R Z4913 u76 76),Z1629,Z1629⟩,⟨(R u109 Z2317 109),Z5602,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1010 84),Z3647,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1634,(R Z4931 u76 76),Z1634,Z1634⟩,⟨(R u109 Z2322 109),Z5609,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3171,Z310,Z310⟩,⟨Z1172,Z3864,Z1172,Z1172⟩,⟨Z1820,Z5152,Z1820,Z1820⟩,⟨Z2481,Z5715,Z2481,Z2481⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z3280,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u84 Z1431 84),Z4476,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2021,Z5300,Z2021,Z2021⟩,⟨(R u84 Z2670 84),Z5790,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z787,Z3399,Z787,Z787⟩,⟨Z1551,Z4788,Z1551,Z1551⟩,⟨(R u11 Z2199 11),Z5459,(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨(R u119 Z2836 119),Z5866,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z3725,Z1038,Z1038⟩,⟨Z1656,(R Z4989 u76 76),Z1656,Z1656⟩,⟨(R u109 Z2365 109),(R Z5635 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z340,Z3201,Z340,Z340⟩,⟨(R u84 Z1219 84),Z3992,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1857,Z5214,Z1857,Z1857⟩,⟨(R u113 Z2507 113),(R Z5736 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3298,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1482,Z4568,Z1482,Z1482⟩,⟨Z2042,Z5322,Z2042,Z2042⟩,⟨Z2736,Z5808,Z2736,Z2736⟩⟩,⟨⟨Z805,Z3472,Z805,Z805⟩,⟨Z1569,Z4836,Z1569,Z1569⟩,⟨Z2242,Z5485,Z2242,Z2242⟩,⟨(R u119 Z2871 119),Z5888,(R u119 Z2871 119),(R u119 Z2871 119)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3079,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1083,Z3773,Z1083,Z1083⟩,⟨Z1735,(R Z5032 u76 76),Z1735,Z1735⟩,⟨(R u109 Z2422 109),Z5652,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z378,(R Z3237 u55 55),Z378,Z378⟩,⟨(R u25 Z1297 25),Z4224,(R u25 Z1297 25),(R u25 Z1297 25)⟩,⟨Z1920,Z5245,Z1920,Z1920⟩,⟨(R u49 Z2530 49),Z5753,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z713,Z3315,Z713,Z713⟩,⟨Z1511,Z4675,Z1511,Z1511⟩,⟨Z2058,Z5369,Z2058,Z2058⟩,⟨Z2772,Z5829,Z2772,Z2772⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3540,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1585,Z4860,Z1585,Z1585⟩,⟨Z2261,Z5507,Z2261,Z2261⟩,(R Z2942 u89 89)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3102,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1122 70),Z3843,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z1789,Z5097,Z1789,Z1789⟩,⟨Z2460,Z5682,Z2460,Z2460⟩⟩,⟨⟨Z399,Z3264,Z399,Z399⟩,⟨Z1374,Z4350,Z1374,Z1374⟩,⟨(R u70 Z1970 70),Z5272,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u49 Z2591 49),(R Z5771 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z764,Z3331,Z764,Z764⟩,⟨Z1532,Z4759,Z1532,Z1532⟩,⟨Z2075,Z5413,Z2075,Z2075⟩,⟨(R u119 Z2817 119),(R Z5847 u106 106),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u84 Z971 84),Z3613,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1602,Z4892,Z1602,Z1602⟩,⟨(R u45 Z2297 45),Z5577,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),Z3024,(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,⟨(R u84 Z1014 84),Z3675,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1639,(R Z4946 u76 76),Z1639,Z1639⟩,⟨(R u109 Z2326 109),Z5620,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z323,Z3185,Z323,Z323⟩,⟨Z1176,Z3880,Z1176,Z1176⟩,⟨Z1844,Z5178,Z1844,Z1844⟩,⟨Z2485,Z5721,Z2485,Z2485⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z3284,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨Z1447,Z4514,Z1447,Z1447⟩,⟨Z2030,Z5304,Z2030,Z2030⟩,⟨Z2675,Z5794,Z2675,Z2675⟩⟩,⟨⟨Z791,Z3427,Z791,Z791⟩,⟨Z1555,Z4807,Z1555,Z1555⟩,⟨Z2218,Z5463,Z2218,Z2218⟩,⟨Z2840,Z5870,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3049,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1048 u17 17),Z3730,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),Z5640,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z344,Z3205,Z344,Z344⟩,⟨(R u84 Z1226 84),Z4032,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1862,Z5220,Z1862,Z1862⟩,⟨(R u113 Z2511 113),Z5741,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z671,Z3302,Z671,Z671⟩,⟨(R Z1495 u89 89),Z4584,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2046,Z5341,Z2046,Z2046⟩,⟨Z2749,Z5812,Z2749,Z2749⟩⟩,⟨⟨Z812,Z3508,Z812,Z812⟩,⟨Z1573,Z4841,Z1573,Z1573⟩,⟨Z2246,(R Z5491 u106 106),Z2246,Z2246⟩,(R u119 Z2876 119)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3083,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1105 70),Z3810,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z5042 u76 76),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2435,Z5658,Z2435,Z2435⟩⟩,⟨⟨(R u70 Z382 70),(R u119 Z3242 119),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u74 Z1330 74),Z4242,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z1951,Z5254,Z1951,Z1951⟩,⟨(R u113 Z2553 113),Z5757,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z724,Z3319,Z724,Z724⟩,⟨Z1517,Z4683,Z1517,Z1517⟩,⟨Z2062,Z5373,Z2062,Z2062⟩,⟨Z2776,Z5833,Z2776,Z2776⟩⟩,⟨⟨(R u20 Z897 20),Z3559,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1589,Z4870,Z1589,Z1589⟩,⟨Z2266,Z5515,Z2266,Z2266⟩,Z2959⟩⟩,⟨⟨⟨(R u70 Z288 70),(R u45 Z3121 45),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R Z1151 u55 55),Z3849,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1798,Z5123,Z1798,Z1798⟩,⟨Z2468,Z5695,Z2468,Z2468⟩⟩,⟨⟨(R u74 Z491 74),Z3268,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1391 u75 75) u89 89),Z4402,(R (R Z1391 u75 75) u89 89),(R (R Z1391 u75 75) u89 89)⟩,⟨(R Z1998 u55 55),Z5280,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2604 113),Z5776,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z773 u75 75),Z3336,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1536,Z4772,Z1536,Z1536⟩,⟨Z2080,Z5435,Z2080,Z2080⟩,⟨(R u119 Z2821 119),Z5854,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u20 Z994 20),Z3618,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,Z4896,Z1606,Z1606⟩,⟨(R u45 Z2304 45),Z5593,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3029,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z3689,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1644,(R Z4964 u76 76),Z1644,Z1644⟩,⟨(R u45 Z2331 45),Z5624,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z328,Z3191,Z328,Z328⟩,⟨(R u20 Z1193 20),Z3886,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1848,Z5191,Z1848,Z1848⟩,⟨(R u49 Z2491 49),(R Z5725 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z591 u10 10),Z3288,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u25 Z1453 25),Z4530,(R u25 Z1453 25),(R u25 Z1453 25)⟩,⟨Z2034,Z5308,Z2034,Z2034⟩,⟨(R u113 Z2712 113),(R Z5799 u106 106),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z795,Z3439,Z795,Z795⟩,⟨Z1560,Z4811,Z1560,Z1560⟩,⟨Z2229,Z5468,Z2229,Z2229⟩,⟨(R Z2861 u55 55),Z5878,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z3761,Z1063,Z1063⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),Z5644,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z348,Z3209,Z348,Z348⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R Z4074 u76 76),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨Z1868,Z5236,Z1868,Z1868⟩,⟨(R u113 Z2516 113),Z5745,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),Z3307,(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨(R Z1499 u89 89),Z4626,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2050,Z5359,Z2050,Z2050⟩,⟨Z2757,(R Z5817 u106 106),Z2757,Z2757⟩⟩,⟨⟨Z819,Z3517,Z819,Z819⟩,⟨Z1577,Z4850,Z1577,Z1577⟩,⟨Z2251,Z5499,Z2251,Z2251⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3088,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1111,Z3816,Z1111,Z1111⟩,⟨Z1765,(R Z5047 u76 76),Z1765,Z1765⟩,⟨Z2449,Z5664,Z2449,Z2449⟩⟩,⟨⟨Z387,Z3247,Z387,Z387⟩,⟨(R Z1336 u89 89),Z4272,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z1961,(R Z5261 u106 106),Z1961,Z1961⟩,⟨(R u113 Z2557 113),(R Z5761 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u11 Z735 11),Z3323,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1524,Z4702,Z1524,Z1524⟩,⟨Z2067,Z5391,Z2067,Z2067⟩,⟨Z2781,Z5837,Z2781,Z2781⟩⟩,⟨⟨(R Z934 u66 66),Z3598,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1593,Z4874,Z1593,Z1593⟩,⟨Z2274,Z5542,Z2274,Z2274⟩,Z2965⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),(R u109 Z3141 109),(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1163,Z3854,Z1163,Z1163⟩,⟨Z1809,Z5143,Z1809,Z1809⟩,⟨Z2472,Z5703,Z2472,Z2472⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z3272,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨(R u20 Z1402 20),Z4432,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u119 Z2009 119),Z5286,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2615 113),Z5780,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z777,Z3384,Z777,Z777⟩,⟨Z1541,(R Z4777 u106 106),Z1541,Z1541⟩,⟨(R u109 Z2121 109),Z5442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u119 Z2828 119),Z5858,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u20 Z1002 20),Z3633,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1622,Z4900,Z1622,Z1622⟩,⟨(R u109 Z2314 109),Z5597,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3035,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1022 84),Z3694,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1651,(R Z4982 u76 76),Z1651,Z1651⟩,⟨(R u109 Z2358 109),Z5629,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z333,Z3197,Z333,Z333⟩,⟨(R u84 Z1209 84),(R Z3974 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1852,Z5206,Z1852,Z1852⟩,⟨(R u49 Z2497 49),Z5729,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u109 Z648 109),Z3293,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1475,Z4540,Z1475,Z1475⟩,⟨Z2038,Z5315,Z2038,Z2038⟩,⟨(R u119 (R u113 Z2720 113) 119),Z5804,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z799,Z3454,Z799,Z799⟩,⟨Z1564,Z4826,Z1564,Z1564⟩,⟨(R Z2238 u75 75),Z5477,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u119 Z2867 119),Z5883,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩⟩,⟨⟨⟨Z141,Z3066,Z141,Z141⟩,⟨Z1074,Z3765,Z1074,Z1074⟩,⟨Z1725,(R Z5024 u76 76),Z1725,Z1725⟩,⟨(R u109 Z2412 109),Z5648,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z352,(R Z3233 u55 55),Z352,Z352⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),Z4202,(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨(R u109 Z1899 109),Z5241,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2521 113),Z5749,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z705 70),Z3311,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1504,Z4640,Z1504,Z1504⟩,⟨Z2054,Z5365,Z2054,Z2054⟩,⟨Z2763,Z5825,Z2763,Z2763⟩⟩,⟨⟨(R Z826 u76 76),Z3524,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1581,Z4855,Z1581,Z1581⟩,⟨Z2256,Z5503,Z2256,Z2256⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3097,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u70 Z1118 70),Z3828,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z1782,Z5064,Z1782,Z1782⟩,⟨Z2455,Z5675,Z2455,Z2455⟩⟩,⟨⟨(R u70 Z392 70),(R u119 Z3254 119),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u25 Z1354 25),Z4330,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨(R u70 Z1966 70),Z5265,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u49 Z2577 49),Z5765,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z753,Z3327,Z753,Z753⟩,⟨Z1528,(R Z4741 u76 76),Z1528,Z1528⟩,⟨Z2071,Z5405,Z2071,Z2071⟩,⟨Z2785,(R Z5841 u106 106),Z2785,Z2785⟩⟩,⟨⟨(R Z962 u17 17),Z3608,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1598,Z4880,Z1598,Z1598⟩,⟨(R (R Z2291 u76 76) u106 106),Z5560,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z2970⟩⟩,⟨⟨⟨Z300,Z3153,Z300,Z300⟩,⟨(R u119 Z1168 119),Z3858,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1815,Z5147,Z1815,Z1815⟩,⟨Z2477,Z5709,Z2477,Z2477⟩⟩,⟨⟨(R u11 Z520 11),Z3276,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u20 Z1414 20),Z4447,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u119 Z2015 119),Z5290,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u20 Z2648 20),Z5784,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z781,Z3390,Z781,Z781⟩,⟨Z1546,Z4781,Z1546,Z1546⟩,⟨(R Z2159 u10 10),Z5449,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u119 Z2832 119),Z5862,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u20 Z1006 20),Z3641,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1630,(R Z4915 u76 76),Z1630,Z1630⟩,⟨(R u109 Z2318 109),Z5603,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3021,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1011 84),Z3649,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1635,(R Z4932 u76 76),Z1635,Z1635⟩,⟨(R u109 Z2323 109),Z5612,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z320,Z3173,Z320,Z320⟩,⟨(R u119 Z1173 119),Z3866,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z1823,Z5157,Z1823,Z1823⟩,⟨Z2482,Z5716,Z2482,Z2482⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z3281,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u84 Z1435 84),Z4490,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u119 Z2022 119),Z5301,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u84 Z2672 84),Z5791,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z788,Z3422,Z788,Z788⟩,⟨Z1552,Z4794,Z1552,Z1552⟩,⟨(R u11 Z2209 11),Z5460,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨(R u119 Z2837 119),Z5867,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩⟩,⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3046,(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,⟨(R Z1044 u17 17),Z3726,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1657,(R Z4991 u76 76),Z1657,Z1657⟩,⟨(R Z2381 u106 106),(R Z5636 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z341,Z3202,Z341,Z341⟩,⟨(R u84 Z1220 84),Z3998,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1858,(R Z5215 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z5738,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3299,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1487,Z4570,Z1487,Z1487⟩,⟨Z2043,Z5323,Z2043,Z2043⟩,⟨Z2737,Z5809,Z2737,Z2737⟩⟩,⟨⟨Z806,Z3473,Z806,Z806⟩,⟨Z1570,Z4837,Z1570,Z1570⟩,⟨Z2243,Z5486,Z2243,Z2243⟩,⟨(R u119 Z2872 119),Z5889,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3080,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1085,Z3774,Z1085,Z1085⟩,⟨Z1736,(R (R Z5036 u76 76) u106 106),Z1736,Z1736⟩,⟨(R u109 Z2423 109),Z5653,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨(R Z379 u6 6),Z3238,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R Z1314 u10 10),Z4234,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z1924,Z5246,Z1924,Z1924⟩,⟨(R u113 Z2549 113),(R Z5754 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z3316,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1512,Z4676,Z1512,Z1512⟩,⟨Z2059,Z5370,Z2059,Z2059⟩,⟨Z2773,Z5830,Z2773,Z2773⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3553,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1586,Z4864,Z1586,Z1586⟩,⟨Z2262,Z5508,Z2262,Z2262⟩,Z2946⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3103,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1124,Z3845,Z1124,Z1124⟩,⟨Z1791,Z5100,Z1791,Z1791⟩,⟨Z2461,Z5683,Z2461,Z2461⟩⟩,⟨⟨Z404,Z3265,Z404,Z404⟩,⟨Z1385,Z4352,Z1385,Z1385⟩,⟨Z1971,Z5273,Z1971,Z1971⟩,⟨(R Z2600 u55 55),(R Z5772 u106 106),(R Z2600 u55 55),(R Z2600 u55 55)⟩⟩,⟨⟨Z770,Z3332,Z770,Z770⟩,⟨Z1533,Z4769,Z1533,Z1533⟩,⟨Z2077,Z5415,Z2077,Z2077⟩,⟨(R u119 Z2818 119),(R Z5848 u106 106),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z988,Z3614,Z988,Z988⟩,⟨Z1603,Z4893,Z1603,Z1603⟩,⟨(R u45 Z2299 45),Z5579,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3025,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1015 84),Z3677,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1640,(R Z4947 u76 76),Z1640,Z1640⟩,⟨(R u109 Z2327 109),Z5621,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z324,Z3186,Z324,Z324⟩,⟨(R u20 Z1187 20),Z3881,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1845,Z5180,Z1845,Z1845⟩,⟨Z2486,Z5722,Z2486,Z2486⟩⟩,⟨⟨(R u11 Z572 11),Z3285,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨(R u25 Z1448 25),Z4516,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2031,Z5305,Z2031,Z2031⟩,⟨Z2681,Z5795,Z2681,Z2681⟩⟩,⟨⟨Z792,Z3428,Z792,Z792⟩,⟨Z1556,Z4808,Z1556,Z1556⟩,⟨Z2220,Z5464,Z2220,Z2220⟩,⟨Z2852,Z5871,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3050,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R Z1049 u17 17),Z3732,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),Z5641,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z345,Z3206,Z345,Z345⟩,⟨(R u84 Z1227 84),Z4034,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1865,Z5221,Z1865,Z1865⟩,⟨(R u113 Z2512 113),Z5742,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z674,Z3303,Z674,Z674⟩,⟨(R Z1496 u89 89),Z4598,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2047,Z5346,Z2047,Z2047⟩,⟨Z2750,Z5813,Z2750,Z2750⟩⟩,⟨⟨Z813,Z3509,Z813,Z813⟩,⟨Z1574,Z4843,Z1574,Z1574⟩,⟨Z2248,Z5494,Z2248,Z2248⟩,Z2880⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3084,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R u70 Z1108 70),Z3811,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R Z1761 u66 66),(R Z5043 u76 76),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2440,Z5659,Z2440,Z2440⟩⟩,⟨⟨(R u70 Z383 70),Z3244,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u74 Z1331 74),Z4252,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u70 Z1954 70),Z5255,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2554 113),Z5758,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u11 Z729 11),Z3320,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1521,Z4694,Z1521,Z1521⟩,⟨Z2063,Z5374,Z2063,Z2063⟩,⟨Z2777,Z5834,Z2777,Z2777⟩⟩,⟨⟨(R u84 Z920 84),Z3560,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1590,Z4871,Z1590,Z1590⟩,⟨Z2267,Z5516,Z2267,Z2267⟩,Z2960⟩⟩,⟨⟨⟨(R u70 Z289 70),(R u109 Z3134 109),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1154 u55 55),Z3850,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1799,Z5125,Z1799,Z1799⟩,⟨Z2469,Z5698,Z2469,Z2469⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3269,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R Z1392 u75 75),Z4422,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2001 u55 55),Z5281,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5777,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z774,Z3337,Z774,Z774⟩,⟨Z1537,Z4773,Z1537,Z1537⟩,⟨Z2081,Z5437,Z2081,Z2081⟩,⟨(R u119 Z2822 119),Z5855,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u20 Z998 20),Z3619,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1609,Z4897,Z1609,Z1609⟩,⟨(R u45 Z2305 45),Z5594,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3031,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z3690,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1645,(R Z4966 u76 76),Z1645,Z1645⟩,⟨(R u45 Z2335 45),Z5626,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z330,Z3193,Z330,Z330⟩,⟨(R u20 Z1199 20),Z3887,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1849,Z5195,Z1849,Z1849⟩,⟨(R u49 Z2492 49),Z5726,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z618,Z3289,Z618,Z618⟩,⟨(R u25 Z1458 25),Z4532,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨Z2035,Z5309,Z2035,Z2035⟩,⟨(R u113 Z2714 113),(R Z5801 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z796,Z3443,Z796,Z796⟩,⟨Z1561,Z4812,Z1561,Z1561⟩,⟨Z2232,Z5469,Z2232,Z2232⟩,⟨(R Z2862 u55 55),Z5880,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3055,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1070,Z3762,Z1070,Z1070⟩,⟨Z1712,(R Z5012 u76 76),Z1712,Z1712⟩,⟨(R u109 Z2409 109),Z5645,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z349,Z3210,Z349,Z349⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z4102 u76 76),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z1869,Z5238,Z1869,Z1869⟩,⟨(R u113 Z2517 113),Z5746,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3308,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1500,Z4630,Z1500,Z1500⟩,⟨Z2051,Z5361,Z2051,Z2051⟩,⟨Z2758,(R Z5820 u106 106),Z2758,Z2758⟩⟩,⟨⟨Z823,Z3519,Z823,Z823⟩,⟨Z1578,Z4851,Z1578,Z1578⟩,⟨Z2252,Z5500,Z2252,Z2252⟩,(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3090,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1112 70),Z3817,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z1770,(R Z5049 u76 76),Z1770,Z1770⟩,⟨Z2452,Z5667,Z2452,Z2452⟩⟩,⟨⟨Z388,(R u119 Z3248 119),Z388,Z388⟩,⟨Z1341,Z4322,Z1341,Z1341⟩,⟨Z1962,Z5262,Z1962,Z1962⟩,⟨(R u113 Z2558 113),Z5762,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u11 Z741 11),Z3324,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1525,Z4706,Z1525,Z1525⟩,⟨Z2068,Z5393,Z2068,Z2068⟩,⟨Z2782,(R Z5838 u106 106),Z2782,Z2782⟩⟩,⟨⟨Z936,Z3599,Z936,Z936⟩,⟨Z1595,Z4877,Z1595,Z1595⟩,⟨Z2276,Z5543,Z2276,Z2276⟩,Z2967⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),(R u109 Z3143 109),(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u119 Z1164 119),Z3855,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1812,Z5144,Z1812,Z1812⟩,⟨Z2473,Z5704,Z2473,Z2473⟩⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),Z3273,(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106)⟩,⟨(R u20 Z1408 20),Z4434,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2010,Z5287,Z2010,Z2010⟩,⟨(R u113 Z2617 113),Z5781,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z778,Z3385,Z778,Z778⟩,⟨Z1542,Z4778,Z1542,Z1542⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u119 Z2829 119),Z5859,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u20 Z1003 20),Z3635,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1627,Z4901,Z1627,Z1627⟩,⟨(R u109 Z2315 109),Z5600,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3037,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z3696,Z1023,Z1023⟩,⟨Z1653,(R (R Z4984 u76 76) u106 106),Z1653,Z1653⟩,⟨(R u109 Z2359 109),Z5631,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z334,Z3198,Z334,Z334⟩,⟨(R u84 Z1213 84),Z3982,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1853,Z5209,Z1853,Z1853⟩,⟨(R u49 Z2499 49),Z5730,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u109 Z654 109),Z3295,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1476,Z4544,Z1476,Z1476⟩,⟨Z2039,Z5316,Z2039,Z2039⟩,⟨(R u113 Z2725 113),Z5805,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z800,Z3455,Z800,Z800⟩,⟨Z1566,Z4829,Z1566,Z1566⟩,⟨(R Z2239 u75 75),Z5480,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u119 Z2868 119),Z5884,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3068,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1075,Z3767,Z1075,Z1075⟩,⟨Z1727,(R Z5025 u76 76),Z1727,Z1727⟩,⟨(R u109 Z2419 109),Z5649,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z353,Z3234,Z353,Z353⟩,⟨Z1288,Z4210,Z1288,Z1288⟩,⟨(R u109 Z1905 109),Z5242,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2522,Z5750,Z2522,Z2522⟩⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z3312,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1505,Z4648,Z1505,Z1505⟩,⟨Z2055,(R Z5366 u106 106),Z2055,Z2055⟩,⟨Z2768,Z5826,Z2768,Z2768⟩⟩,⟨⟨Z827,Z3525,Z827,Z827⟩,⟨Z1582,Z4857,Z1582,Z1582⟩,⟨Z2257,Z5504,Z2257,Z2257⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3099,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1119 70),Z3829,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z1786,Z5077,Z1786,Z1786⟩,⟨Z2456,Z5676,Z2456,Z2456⟩⟩,⟨⟨(R u70 Z393 70),(R u119 Z3255 119),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u25 (R u11 Z1355 11) 25),Z4332,(R u25 (R u11 Z1355 11) 25),(R u25 (R u11 Z1355 11) 25)⟩,⟨Z1967,Z5266,Z1967,Z1967⟩,⟨(R u49 Z2578 49),Z5766,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z758,Z3328,Z758,Z758⟩,⟨Z1529,(R Z4745 u76 76),Z1529,Z1529⟩,⟨Z2072,Z5408,Z2072,Z2072⟩,⟨Z2786,(R Z5842 u106 106),Z2786,Z2786⟩⟩,⟨⟨(R u84 Z967 84),Z3609,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1599,(R Z4883 u106 106),Z1599,Z1599⟩,⟨(R (R Z2292 u76 76) u106 106),Z5572,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z2971⟩⟩,⟨⟨⟨Z302,Z3158,Z302,Z302⟩,⟨Z1169,Z3860,Z1169,Z1169⟩,⟨Z1817,Z5148,Z1817,Z1817⟩,⟨Z2478,Z5712,Z2478,Z2478⟩⟩,⟨⟨(R u11 Z522 11),Z3277,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u84 Z1422 84),Z4450,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2016,(R Z5292 u106 106),Z2016,Z2016⟩,⟨(R u84 Z2664 84),Z5785,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z782,Z3392,Z782,Z782⟩,⟨Z1547,Z4782,Z1547,Z1547⟩,⟨Z2189,Z5450,Z2189,Z2189⟩,⟨(R u119 Z2833 119),Z5863,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u84 Z1007 84),Z3642,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1631,(R Z4916 u76 76),Z1631,Z1631⟩,⟨(R u109 Z2319 109),Z5605,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3022,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1012 84),Z3651,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1636,(R Z4935 u76 76),Z1636,Z1636⟩,⟨(R u109 Z2324 109),Z5614,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z321,Z3175,Z321,Z321⟩,⟨(R u119 Z1174 119),Z3868,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1829,Z5164,Z1829,Z1829⟩,⟨Z2483,Z5717,Z2483,Z2483⟩⟩,⟨⟨(R u11 (R Z535 u9 9) 11),Z3282,(R u11 (R Z535 u9 9) 11),(R u11 (R Z535 u9 9) 11)⟩,⟨(R u84 Z1438 84),Z4494,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u119 Z2023 119),Z5302,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u84 Z2673 84),Z5792,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z789,Z3424,Z789,Z789⟩,⟨Z1553,Z4801,Z1553,Z1553⟩,⟨Z2210,Z5461,Z2210,Z2210⟩,⟨(R u119 Z2838 119),Z5868,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩⟩,⟨⟨⟨Z88,Z3047,Z88,Z88⟩,⟨(R Z1045 u17 17),Z3727,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1658,(R Z4994 u76 76),Z1658,Z1658⟩,⟨Z2382,Z5638,Z2382,Z2382⟩⟩,⟨⟨Z342,Z3203,Z342,Z342⟩,⟨(R u84 Z1221 84),Z4026,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1859,Z5217,Z1859,Z1859⟩,⟨(R u113 Z2509 113),Z5739,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3300,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1488,Z4572,Z1488,Z1488⟩,⟨Z2044,Z5325,Z2044,Z2044⟩,⟨Z2742,Z5810,Z2742,Z2742⟩⟩,⟨⟨Z807,Z3475,Z807,Z807⟩,⟨Z1571,Z4838,Z1571,Z1571⟩,⟨Z2244,Z5487,Z2244,Z2244⟩,⟨(R u119 Z2874 119),Z5890,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3081,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1097 u6 6),Z3784,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨Z1750,(R (R Z5037 u76 76) u106 106),Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z5654,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u70 Z380 70),(R u119 Z3239 119),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u74 Z1326 74),Z4236,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z1936,Z5247,Z1936,Z1936⟩,⟨(R u113 Z2550 113),Z5755,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z3317,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1515,Z4678,Z1515,Z1515⟩,⟨Z2060,Z5371,Z2060,Z2060⟩,⟨Z2774,Z5831,Z2774,Z2774⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3555,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1587,Z4866,Z1587,Z1587⟩,⟨Z2263,Z5512,Z2263,Z2263⟩,Z2949⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3104,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1129,Z3847,Z1129,Z1129⟩,⟨Z1796,Z5109,Z1796,Z1796⟩,⟨Z2466,(R Z5690 u106 106),Z2466,Z2466⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3266,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1388 u75 75) u89 89),Z4382,(R (R Z1388 u75 75) u89 89),(R (R Z1388 u75 75) u89 89)⟩,⟨Z1977,Z5275,Z1977,Z1977⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5774,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z771 u75 75),Z3333,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1534,Z4770,Z1534,Z1534⟩,⟨Z2078,Z5416,Z2078,Z2078⟩,⟨(R u119 Z2819 119),(R Z5851 u106 106),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u20 Z992 20),Z3615,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1604,Z4894,Z1604,Z1604⟩,⟨(R u45 Z2300 45),(R Z5591 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3026,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z3680,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1641,(R Z4961 u76 76),Z1641,Z1641⟩,⟨(R u109 Z2328 109),Z5622,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z325,Z3188,Z325,Z325⟩,⟨(R u20 Z1188 20),Z3884,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1846,Z5186,Z1846,Z1846⟩,⟨Z2487,Z5723,Z2487,Z2487⟩⟩,⟨⟨(R u11 Z574 11),Z3286,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨Z1449,Z4518,Z1449,Z1449⟩,⟨Z2032,Z5306,Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z5796 u106 106),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z793,Z3430,Z793,Z793⟩,⟨Z1557,Z4809,Z1557,Z1557⟩,⟨Z2221,Z5465,Z2221,Z2221⟩,⟨Z2854,Z5874,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3051,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z3756,Z1051,Z1051⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z5642,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z346,Z3207,Z346,Z346⟩,⟨Z1232,Z4036,Z1232,Z1232⟩,⟨Z1866,Z5222,Z1866,Z1866⟩,⟨(R u113 Z2514 113),Z5743,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z3304,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1497,Z4606,Z1497,Z1497⟩,⟨Z2048,Z5349,Z2048,Z2048⟩,⟨Z2755,Z5814,Z2755,Z2755⟩⟩,⟨⟨Z817,Z3510,Z817,Z817⟩,⟨Z1575,Z4844,Z1575,Z1575⟩,⟨Z2249,Z5495,Z2249,Z2249⟩,Z2892⟩⟩,⟨⟨⟨Z194,Z3085,Z194,Z194⟩,⟨Z1109,Z3813,Z1109,Z1109⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5045 u76 76),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2443,Z5660,Z2443,Z2443⟩⟩,⟨⟨Z384,(R u119 Z3245 119),Z384,Z384⟩,⟨(R u74 Z1333 74),Z4270,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u70 Z1957 70),Z5258,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2555 113),Z5759,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u11 Z730 11),Z3321,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1522,Z4696,Z1522,Z1522⟩,⟨Z2065,Z5380,Z2065,Z2065⟩,⟨Z2779,Z5835,Z2779,Z2779⟩⟩,⟨⟨(R u84 Z922 84),Z3561,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1591,Z4872,Z1591,Z1591⟩,⟨Z2268,Z5520,Z2268,Z2268⟩,Z2962⟩⟩,⟨⟨⟨(R u70 Z293 70),(R u109 Z3137 109),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1157,Z3852,Z1157,Z1157⟩,⟨Z1800,Z5129,Z1800,Z1800⟩,⟨Z2470,Z5699,Z2470,Z2470⟩⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),Z3270,(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106)⟩,⟨(R (R Z1393 u75 75) u89 89),Z4426,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨(R u119 Z2006 119),Z5283,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5778,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z775 u75 75),Z3341,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1538,Z4775,Z1538,Z1538⟩,⟨Z2082,Z5438,Z2082,Z2082⟩,⟨(R u119 Z2823 119),Z5856,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u20 Z1000 20),Z3620,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1610,Z4898,Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z5595,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3032,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1020 84),Z3691,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1646,(R Z4973 u76 76),Z1646,Z1646⟩,⟨(R u45 Z2339 45),Z5627,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z331,Z3195,Z331,Z331⟩,⟨(R u20 Z1200 20),Z3888,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1850,Z5197,Z1850,Z1850⟩,⟨(R u49 Z2495 49),Z5727,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u45 Z628 45),Z3290,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u25 Z1459 25),Z4534,(R u25 Z1459 25),(R u25 Z1459 25)⟩,⟨Z2036,Z5311,Z2036,Z2036⟩,⟨(R u119 (R u113 Z2718 113) 119),Z5802,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z797,Z3451,Z797,Z797⟩,⟨Z1562,Z4820,Z1562,Z1562⟩,⟨Z2236,Z5472,Z2236,Z2236⟩,⟨(R Z2864 u55 55),Z5881,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3058,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,Z3763,Z1071,Z1071⟩,⟨Z1723,(R Z5016 u76 76),Z1723,Z1723⟩,⟨(R u109 Z2410 109),Z5646,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z350,Z3211,Z350,Z350⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),(R Z4103 u76 76),(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨Z1870,Z5239,Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z5747,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u74 Z698 74),Z3309,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1501,Z4632,Z1501,Z1501⟩,⟨Z2052,Z5363,Z2052,Z2052⟩,⟨Z2759,Z5823,Z2759,Z2759⟩⟩,⟨⟨(R Z824 u76 76),Z3521,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1579,Z4853,Z1579,Z1579⟩,⟨Z2253,Z5501,Z2253,Z2253⟩,(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3091,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1116 70),Z3823,(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z1771,(R Z5050 u76 76),Z1771,Z1771⟩,⟨Z2453,Z5668,Z2453,Z2453⟩⟩,⟨⟨Z389,Z3250,Z389,Z389⟩,⟨(R u25 (R u11 Z1344 11) 25),Z4326,(R u25 (R u11 Z1344 11) 25),(R u25 (R u11 Z1344 11) 25)⟩,⟨(R u70 Z1963 70),Z5263,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2574,Z5763,Z2574,Z2574⟩⟩,⟨⟨(R u11 Z742 11),Z3325,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1526,Z4726,Z1526,Z1526⟩,⟨Z2069,Z5395,Z2069,Z2069⟩,⟨Z2783,(R Z5839 u106 106),Z2783,Z2783⟩⟩,⟨⟨(R u20 Z943 20),Z3604,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1596,Z4878,Z1596,Z1596⟩,⟨Z2285,Z5545,Z2285,Z2285⟩,Z2968⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),(R u109 Z3147 109),(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u119 Z1165 119),Z3856,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z1813,Z5145,Z1813,Z1813⟩,⟨Z2474,Z5706,Z2474,Z2474⟩⟩,⟨⟨(R u11 Z518 11),Z3274,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u20 Z1411 20),(R Z4442 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u119 Z2011 119),Z5288,(R u119 Z2011 119),(R u119 Z2011 119)⟩,⟨(R u20 Z2646 20),Z5782,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z779,Z3386,Z779,Z779⟩,⟨Z1544,Z4779,Z1544,Z1544⟩,⟨(R Z2133 u106 106),Z5445,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u119 Z2830 119),Z5860,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u20 Z1004 20),Z3637,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1628,Z4902,Z1628,Z1628⟩,⟨(R u109 Z2316 109),(R Z5601 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3038,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1025,Z3713,Z1025,Z1025⟩,⟨Z1654,(R Z4985 u76 76),Z1654,Z1654⟩,⟨(R u109 Z2363 109),(R Z5632 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z335,Z3199,Z335,Z335⟩,⟨(R u84 Z1214 84),Z3984,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1855,Z5211,Z1855,Z1855⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5731,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3296,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,Z4558,Z1477,Z1477⟩,⟨Z2040,Z5318,Z2040,Z2040⟩,⟨(R u113 Z2726 113),Z5806,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z801,Z3456,Z801,Z801⟩,⟨Z1567,Z4832,Z1567,Z1567⟩,⟨(R Z2240 u75 75),Z5483,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u119 Z2869 119),Z5885,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3077,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1076,Z3769,Z1076,Z1076⟩,⟨Z1730,(R Z5030 u76 76),Z1730,Z1730⟩,⟨(R u109 Z2420 109),Z5650,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z362,(R Z3235 u55 55),Z362,Z362⟩,⟨(R u25 Z1292 25),Z4212,(R u25 Z1292 25),(R u25 Z1292 25)⟩,⟨(R u109 Z1911 109),Z5243,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u49 Z2527 49),Z5751,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u74 Z709 74),Z3313,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1507,(R Z4654 u106 106),Z1507,Z1507⟩,⟨Z2056,Z5367,Z2056,Z2056⟩,⟨Z2770,Z5827,Z2770,Z2770⟩⟩,⟨⟨(R Z828 u76 76),Z3530,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1583,Z4858,Z1583,Z1583⟩,⟨Z2258,Z5505,Z2258,Z2258⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,Z3830,Z1120,Z1120⟩,⟨Z1787,Z5090,Z1787,Z1787⟩,⟨Z2457,Z5679,Z2457,Z2457⟩⟩,⟨⟨(R u70 Z394 70),(R u119 Z3257 119),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u25 (R u11 Z1357 11) 25),Z4338,(R u25 (R u11 Z1357 11) 25),(R u25 (R u11 Z1357 11) 25)⟩,⟨(R u70 Z1968 70),Z5267,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u49 Z2589 49),Z5767,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z759,Z3329,Z759,Z759⟩,⟨Z1530,(R Z4746 u76 76),Z1530,Z1530⟩,⟨Z2073,Z5409,Z2073,Z2073⟩,⟨(R u119 Z2815 119),(R Z5843 u106 106),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u84 Z968 84),Z3610,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1600,Z4889,Z1600,Z1600⟩,⟨(R Z2293 u76 76),Z5573,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2973⟩⟩,⟨⟨⟨Z308,Z3163,Z308,Z308⟩,⟨(R u119 Z1170 119),Z3861,(R u119 Z1170 119),(R u119 Z1170 119)⟩,⟨Z1818,Z5149,Z1818,Z1818⟩,⟨Z2479,Z5713,Z2479,Z2479⟩⟩,⟨⟨(R u11 Z531 11),Z3278,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u84 Z1425 84),Z4458,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u119 Z2019 119),Z5298,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u84 Z2667 84),Z5786,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z783,Z3395,Z783,Z783⟩,⟨Z1549,Z4783,Z1549,Z1549⟩,⟨Z2197,Z5452,Z2197,Z2197⟩,⟨(R u119 Z2834 119),Z5864,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u84 Z1008 84),Z3644,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1632,(R Z4924 u76 76),Z1632,Z1632⟩,⟨(R u109 Z2320 109),Z5606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=fstP) (a:=cutA) (depth:=6) (init4 good) fstOK) p529996 ok529996)
