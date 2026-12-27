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
private def s486340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896071249239915102252) (lf 57349) (lf 57349)) (lf 1613893) (lf 7986798663) (lf 3162411)) (node (node (lf 6420178585566483398790) (lf 9150485886046581620800) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1679437) (lf 1144042963649282222) (lf 3285391)) (node (node (lf 10994520702001000833034) (lf 9371954909019137376334) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 132506252353737) (lf 9372063017957968363702) (lf 107215269298240)) (node (lf 2039993) (lf 8523604055) (lf 17114816759) (lf 8855446040869469945872))) (node (node (node (lf 1122439) (lf 8265006131814288850990) (lf 1122439) (lf 1122439)) (lf 47834058006599) (lf 16712016073) (lf 3162431)) (node (node (lf 14429905055) (lf 1116998268757901376) (lf 14429905055) (lf 14429905055)) (lf 14027448523) (lf 16174948529) (lf 3342711)) (node (node (lf 15906218149) (lf 9372063014101892137072) (lf 15906218149) (lf 15906218149)) (lf 12618104422856315822162) (lf 136905775554745) (lf 1008919577168183374)) (node (lf 173731159162924) (lf 6510288977) (lf 70926889525345) (lf 1135012667535654936))) (node (node (node (lf 1663115) (lf 9372062977818008420398) (lf 1663115) (lf 1663115)) (lf 8486466157489704943750) (lf 62129722466349) (lf 3424585)) (node (node (lf 6509813785) (lf 9298077857433082495048) (lf 6509813785) (lf 6509813785)) (lf 44535523123217) (lf 112434676557187077582389332) (lf 1008913528579162128)) (node (lf 12953460911) (lf 48934106603545) (lf 17114833147) (lf 7084324422609508073488)) (node (lf 96114251522628260181950494) (lf 876647) (lf 141304224751857) (lf 7084333437505344225310))) (node (node (node (lf 81604190059559036492267526) (lf 9371810782835944980538) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 128107132035269) (lf 9298240007367613317292) (lf 3244383)) (node (node (lf 1515687) (lf 8265105227498765598796) (lf 1515687) (lf 1515687)) (lf 101553901350691461164236816) (lf 69826975031351) (lf 900819991971561526)) (node (lf 2007205) (lf 136354476007638) (lf 141304224719085) (lf 8265042144118633463824)) (node (lf 532543) (lf 1990819) (lf 3318163) (lf 8855401012569777553438)))) (node (node (node (node (lf 155655) (lf 9298023798844391161900) (lf 155655) (lf 155655)) (lf 55531042086981) (lf 1892551) (lf 3309867)) (node (node (lf 1187857) (lf 8265060184905422045248) (lf 1187857) (lf 1187857)) (lf 14027432139) (lf 13577312604388730732592) (lf 3482023)) (node (node (lf 10994736881380318601226) (lf 9298276019115222040654) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 8855378520966094717072) (lf 9372058511608756486326) (lf 1135014321366990912)) (node (lf 4228341803) (lf 15101321423) (lf 9445881521099733975230) (lf 9372062961325334003728))) (node (node (node (lf 1630343) (lf 9371846805035894243374) (lf 1630343) (lf 1630343)) (lf 98531217785703672605851654) (lf 1941739) (lf 3350935)) (node (node (lf 14362787998) (lf 8855401031261475225664) (lf 14362787998) (lf 14362787998)) (lf 13893198023) (lf 7986913395) (lf 3506553)) (node (node (lf 11879702699) (lf 1605700) (lf 11879702699) (lf 11879702699)) (lf 14564384967) (lf 141303956283609) (lf 123156241842260)) (node (lf 35738356211759) (lf 123710025179345) (lf 70926620958785) (lf 1144026463994478616))) (node (node (node (lf 1679499) (lf 9150503894947532996662) (lf 1679499) (lf 1679499)) (lf 48933703852103) (lf 110016824881924623630434348) (lf 3490127)) (node (node (lf 6510092313) (lf 9150512912042392404040) (lf 6510092313) (lf 6510092313)) (lf 53331750395977) (lf 13724936101522781798484) (lf 927831144039825438)) (node (lf 16174686381) (lf 53332287332377) (lf 17114816755) (lf 7084387473004291375120)) (node (lf 140200686117023) (lf 1925349) (lf 141304224555201) (lf 7600923336363444011038))) (node (node (node (lf 81605370723245044590043142) (lf 8265042167208377647162) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 119311039013001) (lf 17114734799) (lf 3490145)) (node (node (lf 1351817) (lf 8855446073854818779212) (lf 1351817) (lf 1351817)) (lf 114912858316945) (lf 113038991888536552793096246) (lf 878307492936286266)) (node (lf 12819308727) (lf 104576584825608356753915930) (lf 139105000128748) (lf 9150503874056812068880)) (node (lf 141300197744825) (lf 7852630117) (lf 3383707) (lf 9298167906335885885470)))) (node (node (node (node (lf 1138823) (lf 8855446056262632734764) (lf 1138823) (lf 1138823)) (lf 97926681115941660810297348) (lf 8121098345) (lf 3227955)) (node (node (lf 14026940559) (lf 9371864829330008408128) (lf 14026940559) (lf 14026940559)) (lf 14027432133) (lf 16175177961) (lf 3277173)) (node (node (lf 8633913990596238000266) (lf 9150593984532266614870) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5839167571) (lf 70926621139033) (lf 927851487487967304)) (node (lf 12752216234) (lf 17114587351) (lf 70927023841377) (lf 102260219002904))) (node (node (node (lf 9731907719) (lf 1116988373153251374) (lf 9731907719) (lf 9731907719)) (lf 127007486189767) (lf 1925291) (lf 3260741)) (node (node (lf 1302559) (lf 9150666030031676768320) (lf 1302559) (lf 1302559)) (lf 13893165199) (lf 16846332147) (lf 3383707)) (node (node (lf 105015105904783) (lf 1933420) (lf 105015105904783) (lf 105015105904783)) (lf 135804653068487) (lf 9445854497302812360920) (lf 1117015863829921888)) (node (lf 34638307647519) (lf 1153045214564909264) (lf 141304359002361) (lf 136347495596056))) (node (node (node (lf 1679533) (lf 7379562422871689527354) (lf 1679533) (lf 1679533)) (lf 114912455614661) (lf 132507057823917) (lf 3293521)) (node (node (lf 1368227) (lf 8855446071655795523656) (lf 1368227) (lf 1368227)) (lf 62128917192777) (lf 16980582645) (lf 864785690951942188)) (node (lf 8855301943827497320592) (lf 66526963769369) (lf 2072701) (lf 864770298930003984)) (node (lf 105015911243935) (lf 1925351) (lf 9482770506747171700928) (lf 9150449838557864919070))) (node (node (node (lf 96217938927759) (lf 9150503897146556252218) (lf 96217938927759) (lf 96217938927759)) (lf 8560262138234951729288) (lf 17114652879) (lf 3228003)) (node (node (lf 1908913) (lf 9372062994310682837068) (lf 1908913) (lf 1908913)) (lf 132506252353743) (lf 136905775538359) (lf 1080966176089964602)) (node (lf 16577454263) (lf 2056395) (lf 70927023792191) (lf 9298086833846011674640)) (node (lf 140750441922736) (lf 16443580645) (lf 3260687) (lf 9297942734051098345516)))) (node (node (node (node (lf 1597579) (lf 7379535394676855488558) (lf 1597579) (lf 1597579)) (lf 1026932878649893058) (lf 16712016101) (lf 3195197)) (node (node (lf 221203) (lf 9371873836529263165504) (lf 221203) (lf 221203)) (lf 1695823) (lf 17248952553) (lf 3211639)) (node (node (lf 11879686315) (lf 9372026976508780085344) (lf 11879686315) (lf 11879686315)) (lf 64327672045637) (lf 113643749955257345633878072) (lf 1117002671837872200)) (node (lf 173727132631084) (lf 17114587295) (lf 70927023743073) (lf 963875879145439256))) (node (node (node (lf 1138699) (lf 9150593962542034059310) (lf 1138699) (lf 1138699)) (lf 8486466157489772093634) (lf 68726792478797) (lf 3227975)) (node (node (lf 14966579343) (lf 7896125307828606435400) (lf 14966579343) (lf 14966579343)) (lf 53331750412365) (lf 1126035163149394130) (lf 3342721)) (node (lf 12819226767) (lf 9076798002144061571270) (lf 9445854497302006923448) (lf 1008885487810838544)) (node (lf 96114251527134608856891438) (lf 140752589619408) (lf 141304358969569) (lf 1080981565829988376))) (node (node (node (lf 43432789811215) (lf 8265006138411358617658) (lf 43432789811215) (lf 43432789811215)) (lf 119311039013063) (lf 9298240007368016167084) (lf 3178841)) (node (node (lf 8486322024707295297670) (lf 9150666034429723279432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 101553901350691461298487368) (lf 69827109511223) (lf 1008901984982138926)) (node (lf 168232929902610) (lf 136904298930391) (lf 8389566573) (lf 9298023783451228373008)) (node (lf 140200551768223) (lf 1990891) (lf 3187075) (lf 9150503881753393463326))) (node (node (node (lf 113810124955787) (lf 7600959383852160712768) (lf 113810124955787) (lf 113810124955787)) (lf 7181279307) (lf 1144046262452797614) (lf 3178861)) (node (node (lf 8560118009300832780424) (lf 9298122896727891165262) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 114912724066449) (lf 136905775308983) (lf 1144016570873266234)) (node (lf 1515703) (lf 8389369941) (lf 17249067255) (lf 1116971880478834704)) (node (lf 1614019) (lf 15906676901) (lf 3424537) (lf 7379562415175108132908))))) (node (node (node (node (node (lf 90117) (lf 8265006130714777223212) (lf 90117) (lf 90117)) (lf 46734412161093) (lf 1908967) (lf 3195179)) (node (node (lf 7600770206283894702214) (lf 9298059838636526469184) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 59928820162629) (lf 1974385) (lf 3375473)) (node (node (lf 10994736881380318609451) (lf 9150666037728258162766) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 123709085524113) (lf 9372063017957968232630) (lf 1008911880586788928)) (node (lf 16711688377) (lf 8523604047) (lf 17114816703) (lf 9150593946049359642640))) (node (node (node (lf 1171591) (lf 8855301942174068244526) (lf 1171591) (lf 1171591)) (lf 56630687948871) (lf 9150666052579048063176) (lf 3211583)) (node (node (lf 14429905031) (lf 1135012667535818816) (lf 14429905031) (lf 14429905031)) (lf 14027448519) (lf 141303419347153) (lf 3375481)) (node (node (lf 1062946280693907620) (lf 1163278) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14564384979) (lf 141303956299993) (lf 1008919579315667022)) (node (lf 1564735) (lf 8657838169) (lf 70926889525313) (lf 1008918473160097816))) (node (node (node (lf 11476787339) (lf 7527136373262611120182) (lf 11476787339) (lf 11476787339)) (lf 1646665) (lf 110016824881924623630630988) (lf 3457357)) (node (node (lf 6510092319) (lf 9371864833728054919240) (lf 6510092319) (lf 6510092319)) (lf 62128917192783) (lf 13724936103172250681444) (lf 109964249595928)) (node (lf 11879702673) (lf 53332287348761) (lf 16980599027) (lf 6862972500923845558288)) (node (lf 140200686117051) (lf 942183) (lf 141304224751841) (lf 7379535385880762466334))) (node (node (node (lf 81605370651179753903570950) (lf 7600959380553625829434) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 128107668906181) (lf 16175161551) (lf 3318163)) (node (node (lf 1368201) (lf 8855401037858544992332) (lf 1368201) (lf 1368201)) (lf 114912858317001) (lf 113039213253971786519593046) (lf 900827140072210486)) (node (lf 16376070308) (lf 136354006221000) (lf 1153060609606975724) (lf 7600977371862391160848)) (node (lf 8657575999) (lf 8929278100447367282850) (lf 3350935) (lf 9298122870339612098590)))) (node (node (node (node (lf 155659) (lf 9371810775139363586092) (lf 155659) (lf 155659)) (lf 46734412128261) (lf 1892519) (lf 3326251)) (node (node (lf 5435957263) (lf 8855355995265201438784) (lf 5435957263) (lf 5435957263)) (lf 13758980293) (lf 13577380161132188794928) (lf 3178869)) (node (node (lf 6862972516324592599178) (lf 9372062995410194464846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8855446076609906966672) (lf 2039929) (lf 918844286085726280)) (node (lf 483371) (lf 17114603743) (lf 2105473) (lf 963857187447488536))) (node (node (node (lf 13356032135) (lf 8265060175009817395246) (lf 13356032135) (lf 13356032135)) (lf 98531217821732469624815622) (lf 15906726059) (lf 3178821)) (node (node (lf 14362787974) (lf 8855446067257749012544) (lf 14362787974) (lf 14362787974)) (lf 13893197967) (lf 958579) (lf 3187075)) (node (node (lf 12819243183) (lf 1622086) (lf 12819243183) (lf 12819243183)) (lf 16577667287) (lf 136905641238745) (lf 1008923975214694486)) (node (lf 69823350956087) (lf 141302345490649) (lf 70926084087873) (lf 963883575726948376))) (node (node (node (lf 1417361) (lf 9371864823832450269238) (lf 1417361) (lf 1417361)) (lf 48933703852101) (lf 110016824868412175078228012) (lf 3178833)) (node (node (lf 6510092305) (lf 9298086864632337252424) (lf 6510092305) (lf 6510092305)) (lf 62127843418185) (lf 139104933028083) (lf 1008895937332641822)) (node (lf 12953460881) (lf 48933972287513) (lf 17114816699) (lf 8264979093723850162192)) (node (lf 105015911309487) (lf 1990885) (lf 141303956250817) (lf 864777995511398430))) (node (node (node (lf 81605370723245044522893318) (lf 9298059835337991585850) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8560262142083443769540) (lf 17114734767) (lf 3514795)) (node (node (lf 1908901) (lf 9150593979034708475980) (lf 1908901) (lf 1908901)) (lf 123709085573321) (lf 113039213253971785714155574) (lf 900822190994817082)) (node (lf 135802505339063) (lf 1827019) (lf 140754468897004) (lf 7896134284241535614992)) (node (lf 106115624272048) (lf 7315693637) (lf 3162383) (lf 9371954882630858309662)))) (node (node (node (node (lf 1335431) (lf 9298239971626505338924) (lf 1335431) (lf 1335431)) (lf 125907840344261) (lf 7584161865) (lf 3277107)) (node (node (lf 14026940553) (lf 7896134310629814681664) (lf 14026940553) (lf 14026940553)) (lf 15906513101) (lf 17248952557) (lf 3309941)) (node (node (lf 8633913991695749628042) (lf 9298167937122211463254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16309215443) (lf 70926621122649) (lf 109964249694280)) (node (lf 16778772667) (lf 14967038111) (lf 70927023808625) (lf 900825483422728216))) (node (node (node (lf 13490004103) (lf 8265105211006091182126) (lf 13490004103) (lf 13490004103)) (lf 113812943986823) (lf 1941613) (lf 3293509)) (node (node (lf 4228112399) (lf 9298239982621621616704) (lf 4228112399) (lf 4228112399)) (lf 14966972559) (lf 16443662547) (lf 3506559)) (node (node (lf 12819226795) (lf 1998964) (lf 12819226795) (lf 12819226795)) (lf 14967038151) (lf 9445854497302812360888) (lf 1144037461594194016)) (node (lf 69823216672815) (lf 123709958062288) (lf 141304359002353) (lf 138546787287064))) (node (node (node (lf 112161729937546) (lf 7527136375461634375738) (lf 112161729937546) (lf 112161729937546)) (lf 119310502125765) (lf 139104396091565) (lf 3375445)) (node (node (lf 1400995) (lf 9150593976835685220424) (lf 1400995) (lf 1400995)) (lf 53331750363153) (lf 1135043461982863588) (lf 878307491996762156)) (node (lf 3959873555) (lf 66526426767385) (lf 70926889558125) (lf 7896071233846752313360)) (node (lf 140200551866527) (lf 1990887) (lf 9482770506746634698944) (lf 9298023791147809767454))) (node (node (node (lf 113810124972175) (lf 8265069188806141919290) (lf 113810124972175) (lf 113810124972175)) (lf 8560262142083443769480) (lf 17114652847) (lf 3260771)) (node (node (lf 1515657) (lf 963883575726997582) (lf 1515657) (lf 1515657)) (lf 123709085573265) (lf 140204444672215) (lf 1116994973108994106)) (node (lf 16577388711) (lf 137453853360330) (lf 14093889002893577273406) (lf 9371873810140984098832)) (node (lf 140750441873584) (lf 15638241477) (lf 3293455) (lf 7084369473998944649260)))) (node (node (node (node (lf 106663500660870) (lf 7600896323561772761134) (lf 106663500660870) (lf 106663500660870)) (lf 125357748953282) (lf 15638241481) (lf 3244349)) (node (node (lf 679955) (lf 963875879145603136) (lf 679955) (lf 679955)) (lf 44535523106831) (lf 16175145169) (lf 3228023)) (node (node (lf 11611234469) (lf 9298276029010826690656) (lf 11611234469) (lf 11611234469)) (lf 12544308438262711230546) (lf 141303956300021) (lf 1008918477656555596)) (node (lf 1423205656265441324) (lf 1843297) (lf 70927023743041) (lf 1008911876090232856))) (node (node (node (lf 2885804043) (lf 9298167915131978907694) (lf 2885804043) (lf 2885804043)) (lf 7896134315035445444742) (lf 59930564993069) (lf 3260743)) (node (node (lf 122058542669966) (lf 8265060189303468556360) (lf 122058542669966) (lf 122058542669966)) (lf 62127843434573) (lf 2007157) (lf 837759150552727568)) (node (lf 7010555477762724118670) (lf 1777753) (lf 9445854496202495295672) (lf 7084261372214724771856)) (node (lf 96114251527134608856891422) (lf 843877) (lf 141304358969537) (lf 1135024762163740696))) (node (node (node (lf 43433863553039) (lf 8855301948771138011194) (lf 43433863553039) (lf 43433863553039)) (lf 128107132035271) (lf 8855504637150434525356) (lf 3211609)) (node (node (lf 401417) (lf 9298239987019668127816) (lf 401417) (lf 401417)) (lf 101553310987325458780586000) (lf 66528440148023) (lf 1008913530592428078)) (node (lf 168232929935378) (lf 136903762043081) (lf 141304224768245) (lf 9371810759746200797200)) (node (lf 9371810785588483047582) (lf 1925315) (lf 3219847) (lf 8265069173412979130398))) (node (node (node (lf 96217938911367) (lf 900825484228100160) (lf 96217938911367) (lf 96217938911367)) (lf 13893214411) (lf 1080992568866095278) (lf 3195245)) (node (node (lf 1400875) (lf 9371909873022863589454) (lf 1400875) (lf 1400875)) (lf 132506252353741) (lf 140204310421719) (lf 900825489529700416)) (node (lf 12953526455) (lf 6510338127) (lf 141304358953151) (lf 8265105194513416765456)) (node (lf 1630403) (lf 16443547845) (lf 3490073) (lf 7527136367765052981292))))) (node (node (node (node (node (lf 155653) (lf 8855301941074556616748) (lf 155653) (lf 155653)) (lf 55530505183301) (lf 16577798375) (lf 3244331)) (node (node (lf 7600842263877932630150) (lf 918839882737614912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12249052440094493458500) (lf 70926084186193) (lf 3441009)) (node (node (lf 10994736874783114616842) (lf 9298239990318203011150) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 132505178546321) (lf 9150697582724241866934) (lf 1008913531800387648)) (node (lf 1531963) (lf 105785658228184424395685918) (lf 17114783967) (lf 9371954874934276915216))) (node (node (node (lf 13355835527) (lf 9298023799943902789678) (lf 13355835527) (lf 13355835527)) (lf 98531217821735768226848834) (lf 1925227) (lf 3244351)) (node (node (lf 12215107718) (lf 1144019866924777536) (lf 12215107718) (lf 12215107718)) (lf 14966989007) (lf 132507057660081) (lf 3424633)) (node (node (lf 1433647) (lf 1392682) (lf 1433647) (lf 1433647)) (lf 14967054551) (lf 141303956299961) (lf 1117005968225271886)) (node (lf 35738356244527) (lf 8657838161) (lf 70926621089889) (lf 1080976068271767576))) (node (node (node (lf 1187979) (lf 864791189650931766) (lf 1187979) (lf 1187979)) (lf 44535120453701) (lf 110016824881924623630630956) (lf 3490125)) (node (node (lf 4362280977) (lf 7896134315027861192776) (lf 4362280977) (lf 4362280977)) (lf 53331750412305) (lf 13724936103172250681428) (lf 123156241842200)) (node (lf 12953460909) (lf 66526426882073) (lf 16980599019) (lf 8264925050528321617936)) (node (lf 106115691372719) (lf 13060808272824844976194) (lf 141304224751809) (lf 7379562407478526738462))) (node (node (node (lf 81605370723237347941498886) (lf 900822185693216826) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 119310502109321) (lf 17114734823) (lf 3440993)) (node (node (lf 1908903) (lf 9150548943038434689100) (lf 1908903) (lf 1908903)) (lf 123709085573325) (lf 113039213253971786519593014) (lf 1008906383028650038)) (node (lf 1499191) (lf 1117015867454570696) (lf 140754468946164) (lf 7896125277042280857616)) (node (lf 8657575999) (lf 1876069) (lf 3449251) (lf 8855446048566051340318)))) (node (node (node (node (lf 548883) (lf 7600959372857044434988) (lf 548883) (lf 548883)) (lf 97926681115943860034904130) (lf 16577781959) (lf 3162419)) (node (node (lf 9731956873) (lf 9150503900445091135552) (lf 9731956873) (lf 9731956873)) (lf 15906480331) (lf 13577380161131920359472) (lf 3195253)) (node (node (lf 8633913991695816810658) (lf 1008923970718318676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8855446076609906933904) (lf 70926621139061) (lf 918844288233209928)) (node (lf 4228341803) (lf 15101321375) (lf 70927023841401) (lf 864785690750451736))) (node (node (node (lf 1677860873) (lf 9371864819434403758126) (lf 1677860873) (lf 1677860873)) (lf 98531217821735768159698950) (lf 2056427) (lf 3195205)) (node (node (lf 117659959279750) (lf 9150593972437638709312) (lf 117659959279750) (lf 117659959279750)) (lf 14966972615) (lf 974963) (lf 3219847)) (node (node (lf 11879702671) (lf 1704016) (lf 11879702671) (lf 11879702671)) (lf 14430134471) (lf 136905641107641) (lf 1008923977362178134)) (node (lf 69823350956079) (lf 141302345490641) (lf 116061638510497148659695680) (lf 123151745450008))) (node (node (node (lf 1679505) (lf 8855446061760190873654) (lf 1679505) (lf 1679505)) (lf 99135754527527676485877768) (lf 132507057873101) (lf 3211601)) (node (node (lf 1297089473536049168) (lf 9371873840927309676616) (lf 1297089473536049168) (lf 1297089473536049168)) (lf 62128917192781) (lf 16980549875) (lf 819749701120606252)) (node (lf 16174817457) (lf 66526426865689) (lf 16846315707) (lf 7527136352371890192400)) (node (lf 105015911309471) (lf 1876163) (lf 141303419248833) (lf 7896071241543333707806))) (node (node (node (lf 87420906365063) (lf 7896125300132025040954) (lf 87420906365063) (lf 87420906365063)) (lf 7969930299079227113608) (lf 16174932143) (lf 3162467)) (node (node (lf 1515697) (lf 9298239989218691383372) (lf 1515697) (lf 1515697)) (lf 132505178595529) (lf 113039213249465437307715638) (lf 900827140340645946)) (node (lf 16577405111) (lf 2056415) (lf 2089087) (lf 8265069165716397735952)) (node (lf 1153027620231119024) (lf 7852564549) (lf 3211535) (lf 9372062969021915398174)))) (node (node (node (node (lf 1597575) (lf 9298276000423524368428) (lf 1597575) (lf 1597575)) (lf 1026932878649893058) (lf 15638257865) (lf 3326259)) (node (node (lf 14027202705) (lf 8265069192104676802624) (lf 14027202705) (lf 14027202705)) (lf 15906480325) (lf 16175177937) (lf 3342709)) (node (node (lf 1417261) (lf 9150666047623862812768) (lf 1417261) (lf 1417261)) (lf 133055269986498) (lf 113643491687329514818043960) (lf 1008916278633300040)) (node (lf 16778748074) (lf 17114587343) (lf 70927023808609) (lf 918839882200645656))) (node (node (node (lf 13490069641) (lf 9150548926545760272430) (lf 13490069641) (lf 13490069641)) (lf 127008023060679) (lf 68727060930667) (lf 3162439)) (node (node (lf 6375596047) (lf 9298276011418640646208) (lf 6375596047) (lf 6375596047)) (lf 8191291231262545068174) (lf 16846348531) (lf 3178881)) (node (node (lf 11745452175) (lf 2015350) (lf 11745452175) (lf 11745452175)) (lf 16577716439) (lf 9445854497302812229816) (lf 927820693310210064)) (node (lf 69823216672799) (lf 140752589668568) (lf 141304359002337) (lf 139646433132568))) (node (node (node (lf 1171471) (lf 864793388674187322) (lf 1171471) (lf 1171471)) (lf 128106595147973) (lf 132507057627309) (lf 3490133)) (node (node (lf 1417381) (lf 9298167929425630068808) (lf 1417381) (lf 1417381)) (lf 62127843385361) (lf 2023543) (lf 1008900885470511148)) (node (lf 168229171806226) (lf 103972048137830297584173128) (lf 8658067573) (lf 8265006115321614434320)) (node (lf 105015642808479) (lf 1892547) (lf 9482770504547611443392) (lf 7527172388865490616350))) (node (node (node (lf 113811198713999) (lf 9150593969139103825978) (lf 113811198713999) (lf 113811198713999)) (lf 8560262142083443753096) (lf 17114456239) (lf 3309923)) (node (node (lf 1908921) (lf 8265105228598277226574) (lf 1908921) (lf 1908921)) (lf 132505178595473) (lf 140204444672183) (lf 1135009371618508858)) (node (lf 1107989974287311014) (lf 6510321749) (lf 14093889002893308837950) (lf 1008885487811330064)) (node (lf 565315) (lf 16443613413) (lf 3326223) (lf 7084387488397454164012)))) (node (node (node (node (lf 1105927) (lf 8855274920576303972398) (lf 1105927) (lf 1105927)) (lf 125358017388738) (lf 16712081641) (lf 3309885)) (node (node (lf 12282224775) (lf 1008911876090396736) (lf 12282224775) (lf 12282224775)) (lf 12322848423588720623686) (lf 17248952529) (lf 3252619)) (node (node (lf 15906218155) (lf 9372063005305799114848) (lf 15906218155) (lf 15906218155)) (lf 1761367) (lf 136905775554793) (lf 1117004868713644108)) (node (lf 173731159212090) (lf 8657838175) (lf 70927023611969) (lf 1080969471201902616))) (node (node (node (lf 1171595) (lf 9371954891426951331886) (lf 1171595) (lf 1171595)) (lf 8486430125394151096454) (lf 68727060930637) (lf 3293511)) (node (node (lf 2080579601) (lf 8855355999663247949896) (lf 2080579601) (lf 2080579601)) (lf 44535523155985) (lf 68727597867093) (lf 900827137522073616)) (node (lf 7583703057) (lf 53332287348821) (lf 2056315) (lf 8264852992934283558928)) (node (lf 96114251527134608856825886) (lf 942181) (lf 141304358904033) (lf 7084324430306089467934))) (node (node (node (lf 43433863536651) (lf 9150449853951027707962) (lf 43433863536651) (lf 43433863536651)) (lf 114912455614601) (lf 9298240007368015970476) (lf 3293529)) (node (node (lf 860209) (lf 9372062992111659581512) (lf 860209) (lf 860209)) (lf 101553901283135817486237712) (lf 65428660084791) (lf 1116988373153112110)) (node (lf 1378164162030911506) (lf 136904298930377) (lf 141304224768237) (lf 7527172381168909221904)) (node (lf 9371806279240076607646) (lf 1925283) (lf 3285391) (lf 1116979577060229150))) (node (node (node (lf 113810124955783) (lf 8265042170506912530496) (lf 113810124955783) (lf 113810124955783)) (lf 13893197963) (lf 1144046262452601006) (lf 3244397)) (node (node (lf 58827026571307) (lf 8855446074954330406990) (lf 58827026571307) (lf 58827026571307)) (lf 123709085556881) (lf 140204310421687) (lf 900827140743299136)) (node (lf 16711622839) (lf 8523620447) (lf 17249067231) (lf 8855401004873196158992)) (node (lf 1663171) (lf 15369543845) (lf 3178785) (lf 7600923344060025405484))))) (node (node (node (node (node (lf 90119) (lf 9150449846254446313516) (lf 90119) (lf 90119)) (lf 55531042054213) (lf 2023655) (lf 3260715)) (node (node (lf 7600842271574514024582) (lf 7896125303430559924288) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12249124504285802504266) (lf 13577380161132188991568) (lf 3457393)) (node (node (lf 10994736881380184383498) (lf 9372026966613175435342) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 8855446076609906966728) (lf 9372063017957162926262) (lf 1116999922857476160)) (node (lf 516155) (lf 15101321431) (lf 17114783935) (lf 9298275985030361579536))) (node (node (node (lf 1368199) (lf 8265042160611307880494) (lf 1368199) (lf 1368199)) (lf 98530627489893313900199942) (lf 7315742763) (lf 3277119)) (node (node (lf 14362591366) (lf 8265105220901695832128) (lf 14362591366) (lf 14362591366)) (lf 14027448463) (lf 9445818463007429755056) (lf 3449251)) (node (node (lf 34637770743823) (lf 1556542) (lf 34637770743823) (lf 34637770743823)) (lf 135804250415303) (lf 136905775325369) (lf 1117005970372755534)) (node (lf 35738356244511) (lf 106390194929471084095537232) (lf 70926621089857) (lf 1117004865827602456))) (node (node (node (lf 13758505099) (lf 8265042165009354391606) (lf 13758505099) (lf 13758505099)) (lf 48933166964805) (lf 110016382146554406048989228) (lf 3359055)) (node (node (lf 6509764625) (lf 8265069196502723313736) (lf 6509764625) (lf 6509764625)) (lf 62127843434513) (lf 13724918087124272316500) (lf 900827138461597726)) (node (lf 11879686289) (lf 66526963769429) (lf 16980598971) (lf 8264961079325340647440)) (node (lf 140200686117047) (lf 1892581) (lf 141304224686305) (lf 7527136360068471586846))) (node (node (node (lf 81605370723245044590043146) (lf 7896107285733515526202) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (lf 128107668971721) (lf 16175128783) (lf 3473761)) (node (node (lf 1450149) (lf 9371909871923351961676) (lf 1450149) (lf 1450149)) (lf 132505178595533) (lf 113039213253971786519461942) (lf 864793393975787578)) (node (lf 7986470967) (lf 136354476007624) (lf 140754468946156) (lf 8265060158517142978576)) (node (lf 1056833) (lf 7047258181) (lf 3514795) (lf 9150593953745941037086)))) (node (node (node (node (lf 9518817189505810874372) (lf 8265105209906579554348) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 97926681079912863791333380) (lf 15503777959) (lf 3195187)) (node (node (lf 11879456911) (lf 9298077853035035983936) (lf 11879456911) (lf 11879456911)) (lf 130306155323589) (lf 111225898279994892218925104) (lf 3228021)) (node (node (lf 8633859947400709554314) (lf 8855446079352376918102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8855446076609772716176) (lf 66528440393817) (lf 927851485340483656)) (node (lf 138001528610987) (lf 14967038159) (lf 70927023841393) (lf 918836583665713176))) (node (node (node (lf 4899151881) (lf 8265069182209072152622) (lf 4899151881) (lf 4899151881)) (lf 118211393167559) (lf 1925323) (lf 3227973)) (node (node (lf 1261056277933662216) (lf 9298167925027583557696) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 122609439662223) (lf 16577896691) (lf 3359103)) (node (node (lf 11745452199) (lf 1769560) (lf 11745452199) (lf 11745452199)) (lf 16577650899) (lf 141303956054201) (lf 1080987066810892384)) (node (lf 34638576082975) (lf 141302345441489) (lf 116061638510497148659564608) (lf 131948912214040))) (node (node (node (lf 13758734481) (lf 9150593966940080570422) (lf 13758734481) (lf 13758734481)) (lf 99135754527527676485861384) (lf 132507057823949) (lf 3244369)) (node (node (lf 1351843) (lf 8265105225299742343240) (lf 1351843) (lf 1351843)) (lf 62127843418129) (lf 139104933028069) (lf 864785697394393132)) (node (lf 16174686353) (lf 53332287234073) (lf 9372081034555501134010) (lf 7600923328666862616592)) (node (lf 140200551866551) (lf 1876131) (lf 9482770506747171700960) (lf 8265006123018195828766))) (node (node (node (lf 96216999387271) (lf 8265060181606887161914) (lf 96216999387271) (lf 96216999387271)) (lf 8560226109437932765320) (lf 17114685647) (lf 3195235)) (node (node (lf 1450121) (lf 9298276018015710412876) (lf 1450121) (lf 1450121)) (lf 114912858284177) (lf 140204444672243) (lf 1008908582051905594)) (node (lf 12819292327) (lf 1728715) (lf 70927023792223) (lf 9150512881256066826256)) (node (lf 140750441922744) (lf 15906709733) (lf 3244303) (lf 7084333445201925619756)))) (node (node (node (node (lf 1335435) (lf 7084387489496965791790) (lf 1335435) (lf 1335435)) (lf 112163609419970) (lf 16175145189) (lf 3178813)) (node (node (lf 936845489248256136) (lf 8855365002464456196160) (lf 936845489248256136) (lf 936845489248256136)) (lf 1062963875027697860) (lf 16175177905) (lf 3162487)) (node (node (lf 7315234859) (lf 9298240000213807661152) (lf 7315234859) (lf 7315234859)) (lf 64327403610181) (lf 113643749955258445145505848) (lf 1008916280780783688)) (node (lf 137451705688234) (lf 14966972575) (lf 70927023808577) (lf 105558753935384))) (node (node (node (lf 109960827576454) (lf 8855446057362144362542) (lf 109960827576454) (lf 109960827576454)) (lf 118210990497927) (lf 62129722712141) (lf 3211591)) (node (node (lf 12819095695) (lf 7600977402648716738632) (lf 12819095695) (lf 12819095695)) (lf 1712209) (lf 16577880275) (lf 3211649)) (node (node (lf 12819226791) (lf 2097280) (lf 12819226791) (lf 12819226791)) (lf 16577650887) (lf 9187586568371679461560) (lf 963849490866044944)) (node (lf 69823216607263) (lf 140752589668560) (lf 141304358969585) (lf 1008923970718318616))) (node (node (node (lf 43431850270731) (lf 7896071256936496496698) (lf 43431850270731) (lf 43431850270731)) (lf 110514274869385) (lf 9298240007368016167116) (lf 3359063)) (node (node (lf 12282355879) (lf 9371954905720602493000) (lf 12282355879) (lf 12282355879)) (lf 62128917192721) (lf 69827109511255) (lf 837765199141748782)) (node (lf 168232929935414) (lf 123709622509769) (lf 8658067565) (lf 8855301925681393827856)) (node (lf 140200551833759) (lf 1892515) (lf 9482761497348356702400) (lf 8265042151815214858270))) (node (node (node (lf 96217938911371) (lf 7527172407557188288576) (lf 96217938911371) (lf 96217938911371)) (lf 5302231115) (lf 1144046262452797646) (lf 3342691)) (node (node (lf 1908873) (lf 8855401038958056620110) (lf 1908873) (lf 1908873)) (lf 123709085556937) (lf 136905775440087) (lf 1135014320964337722)) (node (lf 8120639513) (lf 6510321741) (lf 17249067259) (lf 1080943082922999824)) (node (lf 581699) (lf 15906676933) (lf 3375385) (lf 8855274919476792344620)))) (node (node (node (node (lf 4764852231) (lf 9150422825756193669166) (lf 4764852231) (lf 4764852231)) (lf 1630279) (lf 16175145161) (lf 3326269)) (node (node (lf 14429708423) (lf 1080969471202066496) (lf 14429708423) (lf 14429708423)) (lf 12322848423588720623630) (lf 17248952497) (lf 3277175)) (node (node (lf 15906250925) (lf 9298276037806919712880) (lf 15906250925) (lf 15906250925)) (lf 65426915254343) (lf 136905775554777) (lf 1144026466477916236)) (node (lf 1423205656265441324) (lf 70925010280529) (lf 70926889590897) (lf 1116998268757737496))) (node (node (node (lf 1400971) (lf 9298276001523035996206) (lf 1400971) (lf 1400971)) (lf 8486466154191170060422) (lf 68727060930605) (lf 3342663)) (node (node (lf 4362330137) (lf 9150503904843137646664) (lf 4362330137) (lf 4362330137)) (lf 62127843434569) (lf 68727329300565) (lf 1008895936393117712)) (node (lf 11879702701) (lf 66526426882133) (lf 8523833403) (lf 9297870661063897497616)) (node (lf 96114251527134608588390430) (lf 827459) (lf 141304358772929) (lf 6862972508620426952734))) (node (node (node (lf 43433863667727) (lf 9298023806540972556346) (lf 43433863667727) (lf 43433863667727)) (lf 119311039013061) (lf 9298226494919463764140) (lf 3473755)) (node (node (lf 1450151) (lf 7896134317226884448332) (lf 1450151) (lf 1450151)) (lf 101553901350691461298454544) (lf 69826975162455) (lf 837769597188259894)) (node (lf 2007225) (lf 123159866687688) (lf 139105067245805) (lf 7600959357463881646096)) (node (lf 1581121) (lf 1990851) (lf 3293443) (lf 8265105202209998159902))) (node (node (node (lf 113811198828687) (lf 8855337980866691924032) (lf 113811198828687) (lf 113811198828687)) (lf 8634004080183119200394) (lf 1144046262184165550) (lf 3342701)) (node (node (lf 58827831894059) (lf 9150593980134220103758) (lf 58827831894059) (lf 58827831894059)) (lf 132505178579089) (lf 9372063017957968363734) (lf 918841539252813888)) (node (lf 1581241) (lf 6376054863) (lf 17249067199) (lf 9298122862643030704144)) (node (lf 1728707) (lf 1892455) (lf 3293473) (lf 864785692092792876))))))
set_option maxRecDepth 524288 in
private def p486340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134422b41c9839e24a41f58931052607220e5c3bd07760d7c1b3831d0a1614a426885db09c624dc24a81cb11aa166446d41cb8b22163c46841c9839e24a4104820707d624c40af83bd0776072c45c85db03920d9c45d850b0a52134427189370b2223020e4c3af06b224dc45f81e710ee07bc28f81f30eba129405e88bd0faa164c0e488c2877f12240e789290412081c1f5893102be0f942ee81cb092a17ec49b83bf06ae0d74472874d11c610ac0f3859310da221c0e188e6877f0f940e7892907d624c412c892b092a17ec49b83bf0776179418582990856089431a85d90c2e079c0cc819d022a154423045e5926e147c0f388871112222c1ad85a5111917760e786848bb70efc1dd86990d3e176c2ee860f0c76179411541cf84be25220e5c15f063a1d340e584d1134e24a41f5893108520fac49883e5092a115a0e5c31d06c60d8412f83af05d60c0449483eb041224c421581cb02ca138426d80a910e2074c47841cb87ca073c2b684d710e2212421481cb08f9073e49b81e70a2a210c44881cf10a51d361de892702ce061c0ab860f0bb6188c34c876306c60d843a8825f075e0c0c49481ef126e08240f38571037602f43a64763877a0eec2858529135e13923a8c36305ee0d82244c4890ea2097c342c685125117961de8009003a007c0ad81591246061c0b289bb124d134e1f283bd0776158429485d70b9e134c1b0856d07b20c744a884ed0bca059c4934751929224a4244868587d60a4c49845e783fe0c8c25983148bcb071c0a28021004e03e20e3c1c9038e0292251c3a9064a0d7a244c15f07ca12244a4892907d624c425185fb126e079c28a85e489470fac49884a3094a24dc0f981e70bcb21ec1028884806f008401b448982be0f9412f892907d624c42448303060a17ec49b81e70a3e227444f85a50b42228426888a28a3f052c0f9448982be147c24a85fb126e179c0f384890bc917ee2b085290bd325ac22b45e7926e07cc0f385e58ea2031c44e451f89aa0ebc1ab83a906ba0c0449b81e70a3e14543a8889f113602f42c9859f09b61f2c45288a3108a15040eb85888a3f24dc0f388a10a2b07cc244c1450852116a1f3c33b09760adc49a84af0a3e0cac1b08363075e097c17b830305d60c0449b892903ce0f9c28a820911421de40f780bd02e212243ee4515926e079c446876903de02f40b887d90913072428143e787ce0fac0bb85150d461a9435485e90bca179c32b86850bf602bc06d802d091208243b18764891312243bb476384120c443b1837f064118562f685db0c0604122f1c5e30c29196e1aa862d0d5a196a4eec24304962524494468f8d3a1a3a145c28b125117d62f185f493b717742f8499393261832305c5e30c15161e2c38926909f0e2c1d8453589de13f442745318a6203d429a40838106248a218c92501a610c41f149d98bb21832204c409092610a423c49d78d3a18424eac5f10d02189a4e9c003084e045c08343318006109c08b818b13020cc408349d18bba181a198c6110d3a1812157c923004a10340fd8331055e09024e7c18b020d10ae0c2818b124a034c01f842b023a0442087c92501a6043a4e6c4af0a3614024e0c1fb004a27024e5c5570897045c225420d862e0fb41064971895225c222ac2a7093a272a226c0d308aa113408749cb880e11fa4e4c6010d5619e24bec97d022e04d609a892492fb045408b8925007a034c4be49c7824a049c23d89c5886224924e1c39f0cbb121416c45e18bc219724e0c2b10481174e2e989368bab175449b49bf92aa19ba4dec6ab0c69258e4b182da937702dc05249b9892a24c24dbc51f125d26d60c2818d124a04d44c549b38d5617aa4d8c0d3007e006a4d7c571126d15fe49b857f124d26b61fb893093570f2423c425383f2094c194823e935318f41e285e10ce9269e0fc83fb04390cde19b892a934b24a41e48944934712d425b8372934307e4145804104fd0bd617a8096933f107c1768272933b17bc31cc69d0c71266e08e893107d215642614999926e12744964295852a24c24cbc18b1321262606989888a13142449a4991800a2642154c2a9125526561f983fd01f1264e355868a932312ac0ad498f83f2014410e493987d224e24bcc935080e25e2148c2911259263617a892c9317034c089444983f21124140821c822700fc2188112931300fc0894987881224aa4c2c4a907d2260e2ed866f07890ffe1ff840d045224aa4c0c005095a05724bfc6ad0c1d25f6218810e92f71aac30045f38c1201942f085f292f3161c2404977807604744924975830e055a4b9c6030d5a17b24b8c50f09d125be014892a92db0444492496b87b2134a4b4c6ad0c05148e291893492cf10a4249845892cb008c49149638c6a1aac325496189da257e34f895d8d0218ea4adc10f1249076e0ed892692b310a4249847c92af134c49945d18ba60d742e849558d5a18da4a9c113124925461fa84a30ac211624a7c4a31261253625783f507c513ae215893089cf139c1e184ea929707e410d83f70ad125261fd81f90435251e200829b003e08a24a2c1f90439250e121825104be24ac49781f70802007c18f822a928300940fd82b1081208f249fc3ff080224ac15881fb004a08f249ec92b04a624ba49dc091061524e625583c4845307dc11440698166019e033800700d1) (ReplayFast.packedGroup 6 0xfe01f8924807b00f4491449f893e24da24bc497126104a60948924826b04d449142a1854224b23bcc9b9125908d611a892a846f08dc495440f881e24aa194c92b065224ba12bc92904ae24aa12ec92d04ba24aa3bbc93d12510946494892d04a224aa015c02b125508f611e892a84b324ac4978259125907ee0fd892a832b03ec0ca4769927e248a130c92904c224b212fc92f125a097c49445638b1610cc25d8562885310a449841f38b1607ca2e5c5cb126d07b62c581a303d907a649381e9126d16fe2df89368b7716ec49b41eb834607aa0f7c58b034607ba0f8c58b034607c22e6c5cd126d17262e489368b8b171449b430f861e24b2183c3071259175e2eb89368af324dc2bc89348933126449b45b78b6e24da2e0c5c1126d146e49b89350a3624ca2b0c937126215844994529926e24bc29489328af7249c49b857b1269148e49b8523125d124e49b849312611d9649b894f12590ebe49b892f075e24b2043c087124515f62be89368b0b161449a4333866624aa192c325125d02e605c8922866b0cd449a42a5854a24b21d6c937075a24b21d5c937075624ba1d4c92f075224b22b5c58b097610cc2b545678b1610cc2b34569886612ec2b4407180e2248a036c06d124501be0378922812f0adc02a809685e70bcc49642ef85de24b2182c3051259024649180911259024e049892c8ba324dc2e8892e83bb07744934197834603ec0cb419181f6068c0c844b989aa12ec25c41938346064a155c2ab12450ace1598922846308c4495407f80fe248a156c2ad12550ad602a821f056e0ad203ec07d124501ce039892280f301e4491407580ea248a117c22f12550a8e49582a3125908ce119892a856324ac1588922810b02144914763926e2564498410b82162492086c10d124912262448934847f08fc49544f189e224d227ac4f5126913f627e893482db05b449a41d783ae249a0bac4d5034605d20b5c93502d6249a0b4c169124d07360e6892683ab075449341c5838a249a3aec92b1282248a046c08d124504e6493813912450a9e49182a7125900964918025125508ee11d892a825b04b4491412b8256249a250c4a11259023e0478922812b02544964751926e259c498445988b224c222fc45f1261114e229893082330464492411f823e24c2090c1211261048e21980fb02451336266893282c712ec0b1436186c224ba29bc33b0976135429b427386760adc10f827284df087c10082b704dd09c619d821f040209c2135c33b056e080410f826a84eb0cec10082b704e908e611c892a8e9b24a44a4893286bf0d7c4974685925212ec4a5430d861a24b21b3c367125d0d8e1b1892e842f085c494421b843624a2202c4051269101e203893487cf0f9c49544af926612bc49a45878b0e24d2195c935065624ba19bc337126905c649381711269197649989b712690c9e4958327125d115e22b893080f701ec498445b88b624c2185c30b125917ee491893b12590c26184892c85cf0b9c49642e585ca24b2174c2e912590b8e171892c85fb0bf449642fb85f624b217fc2ff12590a3e494892d051e24c217cc2f912590a36146893085130a2449642978866080415b8296852724c4149892c852b0a544944213842624a2148c29112510bde17b892c84db0cec10f82b7040209b2098c9270262249208ec925023a24c2099c9270266249208dc11b124913ae27589248087248c021892481a7034c49245e5935a24a21fdc93307f624a20fcc1f912511776123831f0bb102060408922864f0c9c49a45d983ea08442ec83be8bb7075c05d45cf8b9e24da2ecc9bd0c550d961b2892e8b530a0c32e444f889e129a2cbc9cd1269145621389ca8a0f05bc0b480f88a03140449a41c7838e249a27fc4ff1269141628289348a07100411444d384e20a8c13a4103884e040a120c2411255129625683c4893b0f241e38571081b103449b41d183a2249a230c41b083e116a1fbc1fb072a0e4411c421987ee086210ac2151251117620a841f08f101ee23083c908b901de03d80770035008e011803d003512561e883d909fd122628183d30a0d103624e847687cf103449a43bf83ee0a64113801f054e248a1dec03f0329081e07480ef0245072e0e589210b3a24520e5c5a90b2e2462088c92501a604420e4c19b038718343558616826304c44914029839e24a41f5893102c2057c01481c904860964133892b0396070c1d7852906c20c7419585db09a624d20e1c15f039e24a401481c903960fac4988937040e1ebc0e184d106ba1ecc2d087ac83871ebc49b87b10b4e164c3cb87b503de10ac0e18790840f24dc0af81cf125200a40e481cb07d624c41048207077a0d7417b81ef08561e9c3d2878f0b26070c3d443bd805207240af81cf1252072c49b8209040e07cc0a283eb12620f942ee87a50f4611842d284d10f4d081e0f387950f3a0bdc3cd85a10b4a1e84268879e83970fac4dc41c9839e24a41f5893103920d7c1b3832b065214a42688935125624dc0e582070f661eb42d084950f5d07260e7892907d624c40af83af126e079c1de81f3094a07221dec797040e1e4a0e4c1cf12520fac498815f05260ebc49b81e707d624c41f285150f2a08143c94029839e24a41f5893102be0f941f38489077e072449581fb00520ca411d823f06be0d8c17883d105ca)) (q (ReplayFast.packedGroup 6 0xebc401802f0ff203761778222805f01b41d788030f1a0b9c01780dd05d2088a06ec8050826148c29484a900da0ebc401850b0da21fec07f83770aa216c4405837d074e199433386a70d121904343824f049a080c102840109821a2c355866d078a10dc06e42e780da0bb417387b288ff0c741af447d818e1e32160c4d90fe509b625982c084d709ac07b826c80db01b43c643d18ff21aa43c64379930e090215bc417056d0d0e400822104750b263fc87fd0da616d440042c189620dca12cc7f910060be4111c0c70e8108260ec805b0fdd037624380dd091501b6104874100da00d43d987b50413003c36786d3011600f400d406d80da1b3c369802280fb0ecc1c3838d014d01b60078097029e050c40287ef00da200c160838d06f21b3c3698047003501b616685dc801f01f4401800f04121fe401980c701821d043de806d012e01340a787fb059a2012105c27b05690826007807d10060b4c16485e683a70dd43ff415386921ffa007c07d100603043de800f0686027c400400f80fa200c0638741009a003a085c47f07a211f2007c07d1006031c3a0800f0ffa0bbc3d940ff900a1fec404843d00f5003e03e880301821ef406387410532003c04e8999060d0276036830500ba202c2ea852306b62004270809d0fe501762be80bb0afd003e3fd807d100603043de80c70e8201b400e80110da21b3c3ff87b304b20c1412f88050412082c2cc85a51016201c1cc835b0176200404e858703b2074c11187f30fde1fd408584dd00ba03fc1e286750cc6177c0a9800e80fb01f42ed830305fa1eca2edc96500fa00c404b814f028620143f782c1071a01341bcc3b30ff60de416587f885831ef4059805f0ffa0e241db85da80fb1d0405e87bd071a1ec404583b300fa0de43fe82c10ff11ec63d888010022014c17b82e50ff21ff4110896e8f631ec41ab87b3013e1ef405e87b5809a1d023d9c7f90ffe1b4c3fd8203042d1ec61c386d312de259404f87bd016602f43a083b3076a0bcc18182fd0ff2091c2bf8215078e0f2420646a986961ffa351c2e51005195601f896c85eb053c17a45b5844208e21bcc35706ba1ffc40383790b6a195440484bd07021a8a32ac3b706da0e2c2b286a286f30d74403878d06ae20141bc859310160e061c583b686f3201c402841102ee20043ff831107021464354866b0caa1a8c2c1880906f20c6a351c8071002202c26b84070a2f12bc27f4381900e20142088801062212f4404858310160e0426b85170d461ac432b83208b6b201c40087ff0b8e16d4404880b097a135c25784ff078e255a2f4c2430502080c10345db87121e343de83b3017a15fc40585e705961fe41ab835d1002176c40345e78e82177602687fa8bb7135c2ecc1710151162e2ee892c8a3f1764496405580aa176a014c92f126600a449645078b16147a24ac4951269134e4c78928894724cc2f3892e893b24b4251892e839f24bc499892d039e24a2230c933134e24a2219c9330bd224c21fbc3f7125508662308930840f24a410c893081f703ec2198206889f141c49342b78b160adc22743bf893a24b203bc0771245008e011892286770efc496420186760804269440d881a24b22cbc9330b2e24da204c92b1262102449b4455926e24d4496845512451136498844d12491ebe49589c112450abe49a82af12551eb62c5833b056e213a29ac535126910ae21589308f53277449947a7936a248a3d2c9771261094e497892904a624aa17ac05505e90ffe1ff8934843f087c19d899e8f472684494479f934624d2224c44912511e764d889248f372654494479792fa248a3cac979124d044e08989248b7b262c49245899312249226ac99b12490ee619d858b056e0ee205bc927016e248a1dbc58b056e0eda1d8c33b0b160adc1d843b58b160cec1da41a38b1613540d1858887670cec15b83b28b6b16f449b45838b6a24da0e9c1d3124d15de2bb89368b03160449a453b8b06249a0c7c925031e249a0ecc1d9124d0cbe197893489f713ec49a44f389e624d21acc359125d0d5e1ab892e865b0cb44954323864624ba19cc33b043e135419c44bb867612ec2c5853a8a67162c26a84bb0a6514e62c584d5067614e22dcc5b9126d170e2e1893689ef13dc49a44f989f224d2298c33b097613542c5853089df13bc49a435d86ba24ba1adc35b125d12c62588932896712cc49944d189a224ca297c9370a5e24ba293c92f0a4e24d2292c9350a4a24da0afc15f1265148649a8521126514b6499852d125d05860b089328277068c02a80fb027516c62d889368b8f171c49b45b38b6624da2aec9370aba24c22b2c58b097615922adc9370ab624ca2afc9330abe24c2265c4cb126502ee02a81a3017504be097892482df05bc493417382e624d209bc137124d14ae497852b12651476499851d1269096e495825b12590956494825512550bae175892c86070c0c4964265925e09944944269925e09a44964267925e099c4964263925e098c4944301860224b23c9c92d128624a23c8c9311266253449a44b7896e24d225ac4b5126912462488930894f162c15b8433094d0bb6176892c85e30bc4496449b893624b2267c4cf12650fc61f8893287eb24cc1fa893088a3114449843ef87de24c21fcc3f912610ff61fe892887e70fcc494478f928a24a210ec21d1251) (ReplayFast.packedGroup 6 0x7d40c6834b0c0a1a74308862f1302083a12cc1fb04b10d0e07280f502e908262bf847883af082423881fb045e08cc11887af055a0aa410481d7015610a41fa834304da0f8c2158379006a029c0e6808b0d750de62148275083e13720ebc209085208c415482ad045e1ebc119837903a6128c053837303ae07342af84b10a9d0bf60c282fc86f302ec053420984120de229fc42102fa14da28cc125024e00fc4ad44dd814e133e0eb84b383aa11e2104c209045e0d2411980ab02ca029c25981d703aa1022104c349045e08c43d78233053208240e9410d81a60432104c1fb0412132c3ce420982ce07ec3ce8127031a029c05884b3081215b40e086270d0217c410444cb81ae04ec076817489670fb4017c50d005d123e0be8532891b04144e48444891710a43c844878b0e10a43c880cf01f2125c095c12b08f111f60cb86f088e30a5423044138cc61942208c18d06950f46257851b0af213fa1a1c233045e0d0a1d6c127032e1b5a1d3c4ab12e90dfe01d837e870700e401f837f824e01aa1bec33f09850dee06780f886f307ec1a743778c0a275c0ae43758286025a1a9c29905b6022c1584351807a014a1a4c1d3069205c21a7c5e5052a08721a4c233045e0d221a5c427053d0d261588343814e0e5c05d433d8a8e065a190c3a103ea0a0c106862d0d5a193416d808b0f5d0c6e2a8807a805f12ac2aa802e8623034c021801a840b00fc4ad811904090bf6099811285f7047c09080f885cf0dcc25b8314859302dc056429f8076049c084429d8d3a18ba142c54b032d09de1cb80bb00f1096618a83728447034c1fa84eb07c508260458066840b046c07c41d3845e08cc05541d1826611e20bbc04f08b104f6340863081ff0c5c3c740db87ea115a05ec5e50f1d02be2bc8488813b03540b1402f89861a2c21586ab0c1a055a016c50b06cd003e04e806d01b600b4401800f100e16940e8400f801e00b440180db0ffe0d6c1a4878c801f00b440180db04861ffc04e8059005e1ff40368801067a0c4413380af100e1e3400782590ff609dc05e80ff06ea0dec18d80a70156194c1cc81d70d62191c05d829e81ff14cc0be80aa817b13d405540af8ffe00b44018801067a142c1b0402d81b61ffc02c802f0ffa01b41c582f706020c0c07f87410a8204f41ab835d10021e34403837f062200b405e81770f7a074c19086570d6217dc05741d3813a01640d184db03ae1fca09ec0db00da0bdc18080ff00b21ffc04e878d069a0d04403880109e614c426840db8f1a1fe43ff809d00da003c1a5829d065604f440481d3100e0d9c2cf850d100a0bec06d41d38ffe003c14e87f906960274036835910061684402841d03a6036c17f822283a702740c08532827b003c14e87f90ffe0d2c194832b08020c74036849d013a01642b6802f0aa215040d1813d100e0d640e984a909c61a5c35586b50b5a120c18385630525074e3ff87f90696003c14e809d065601b424e80590a82068c09e84d1100d04f6007829d0ff21ffc1a5832b013a016401787fd00da142c286836701b60bf43a080bd0f7a082405b40db8ff21ffc3fd82c90409027602c809d0b0616c4401880701b60d443c640db80b202742d888070b662014208878d02ee04f433286a70d4a146403686670d121a1c2fc8541015e036c2b4848e827b00bc3fe8059013a160c401837b00da074c1d3409d80da04f41d7809d1332175a09ec09d100e01b43c6835306a21fe440182f7060203fa04ec05900da16dc2dc80ff027a01642db80ff0b7200bc0368243009a0c3202cc09d0ff21e3402c8803069e0d9c1738059050a01b44cc85d285cf0a1404e8059005e01b42e0830d05830134183429d8ff200bc3fe86d306850a1640580591006165440385911012134402c880310161664402806d0ef2202c02c88030b2215ac40442218d5619b41e2409d80b2200c405806d013a16640e8c805060a11f43a0409d84860164036809d027b09643c6409d80b2200c04e87bd01821e3204ec02f00da266402c830b006a042c3fd85d50842054c40187fd10160e0c3698071008a04f433586b303a202ec1c9809d044225bc1bc409d80da1b3c369809d0035088621082710439074601787fd070607442b9853f0fe904f613b83770cd2191432483a7050a09c414e4059805e1ff4405838300da08841d682e705ee0c0418187fb01fe20143a082770b8604f4403810b0822123434186b10c8e1abc14f80590f7a02ec0ea82c10ae90b9e036822107a20eba110c06d0442201417d83010f650b2610183fa8443202c0368593100e0b9c17b822107a20d62110c7f9005e1ff440082c90442261a173c80b0b1e20242c9880709a200bc241880b02a6163c4048593100e08141ae8531080e093e23b85450ac610a20a9c3c7079211da017c06d05ce201401781531016166440182e505d61eca0a9c153005e0b9c402806d101203fc2d086a282a7150401781531006159401782e7100a169440386cf0da6133c265824d88e211bc1f142058ff61ffc36987f9040608520a9c7ff005e01b436982e505d61fec3fc82030bd208542b183fa81bb19dc1e2402f8f1a00bc403815300da0ebc1b3806d0f1a00bc4038153075e0374401415380da0d441a9880305d61fe2017c2e700da00bc0a9880305ca170c07f415382a61e32017c78d00da))) (q (q (ReplayFast.packedGroup 6 0x454213820b07d607fc0d080050872083a105c0d305f908062148258838f090c0e982990226007c20082290c6e1ab433780fb03ee071c1f584a5084a109c10082eb05c60bbc17682a50542099c134803f00a6046c08c815f0416102c07c420b807e014c08c811b0a52057c07c8361025e0c8c23c857706e508060e981f70802090c14c8113003e08a431b86ad0cde0fac25284270c6a1aac315860f0506083c00281ff81a612b42a78158838f03ec29481d3022610a42b0849301b6137c10582e281f70c542ab81d303fe09ac17682eb0b6215f40e3832f0842080407d89c50a72078c0f6850509a21c2207dc11701f60e8c0f381f310050cbe18a81d303fe09ac17685b10afa071c257811304860cbc4e2853903c607b40e9826b05d614143838705068e1c02282c9c501a612bc26e820100661e72197c4070076109c0c58117020e180c35686370c460cec18e850509fe05940b8856d024e078c0dc431583fe071c21481d304d60bb417180db0abe0a8415284af06e60cbc18a42238c1e184c35686810c6e181c11483c1020d07fe0e38407095e044c32e852d03fe088c17585e88c5f101c0b2832b0a0917a632e84868b53185c0cf4539880e161c0e844cd8b0e1402111c55703a611f41418485056a0dc413d856711da107c25341ff838e044c21484cd05c60bb4133826901b6157c11181ff054212bc203865d0a5a0dca243c32b06c1088e21483f508b6036c2af815f080e12bc111818b08520fd41f180cf01a203e4243813f075913360e384cc8a5b0e3c1ca84fe899b1974195836109be0eda0e3c1d3038e09ac17582ed04860a64089801f080208a431d86810d3e12b4288831f09c616c40e681cb05c618d435586170a5a0fac26685b48a5b10a41fa80db08b6154408a842b033507362108538839715b42cd81ca838f16a40e681c703fe07f41ef83f512ae157c26f8372839b16a421481cd05c60bb426880da839b14b4210835b0486074c14c8113003e100411486370d5a183c25685f904de00cc05580a702ca05d40ea84b1039a16f22d4c24303a60a64089801f080208a431b86ad0cde18d435581f707d61294266c4270486034c30b82990aae133417182ef0ba6079c0cf82fd830e0bf22a7c15b02ce0bf2266c64b074a16a20e3c429038e0b8c17682a50542036c2af843389460dca0e3c1c703a6044c2f481d304f609f41f083f5099a10cc20f854e8c43034c32a41c783a6044c0e385e9856a137e1c484de838f074c13e81c707ae10542a7c26f0066006a0e3c37103a60fd421482430532044c00f8401045218dc356860f095a0f8c111801303160654379815702ce136437c81c703ce1b9a23ec0ef0bd1044e15381130c4218bc3198407095e07e41fd84310566074c3cb847d0842146c139839f090a03bc07d84a70762204223ec113080e12bc31081f907f610c40c5862f0f2e109c15381d30532090c23e831d0a9e1aac30b818b12ae19162a881a08a9f07dc31a86010a9e089a320c5470acd18ce1fd81f90cba0cac23e46318b660794381447d880e12bc218818b07a213fc242858708d2160423e824c8c5f11c4310c113080e12bc15382b30556074c135865d065613fc2c085748c2302c4053460d81e603d413745f981c6039413745f783f2008a2f8c57109c917ae1f0801a8bd303c413745e783ee029c052831d02ca08942efc5b902ad134e068840b01b1044e089834f03f200f4230896500361e5c02685dd02ce03441fd815f09a605d4366434f83f20d3a2eec965016e04e40404113854e074c135803d08020acc15581f704861774141896509460dcc0af8297085a177c0698311026a044c4ad818f023207840f586fe8bbf0fac213818b094a19d433886630d3a18cc30289d3041d177615381d304d60acc15583f512ca128c1b9815f04da157c4ab835b0842029c055826f016e176e07181748baf15ec29f45d3822a045c01f8052807300e43d2805286ef13ac1bb45c18d5a19ea154c2a9078916e64aa860e8b6b07dc18f84a5137e08921a4c11d069116ce0f680b68b6303cc07a82708afb03bc07882708aeb0dcc18ac1ff06290b9e1b981ff05cd15ce06b81748a9f001c0834545822a0d4229fc1710911137e1c7836089bb106c20283e2899f059427444cb8ac214a42e743798ac2173a1bbc11d08b5074e0e982a286a71aac34b434981a604c4275804312b50cc63558620864314441cf891485531a7433842598ac2036a119c0d312a508c61f1842d06e508be0c683770695075e093883083a7074c1a482a904b2075c11782310f5e08cc1218165095a0c84230828103f61e7414c808b06f20cc2190c1fb05060c8431686ad0c9a0cc61d0835286430fac0fa879d0662083a154c23303f61e74121822f0462075c12c83490466074c29f87af0952143c15487af01160e8414c8321055a0de41a982df0502120c242857f134a11e40e283b30ba90de632586ab06f2029a258c18b02ad0de62f5860d02ca00ec058806300120562154c427024e063426586dd069620d440f86050d3a0a14338884109be24e2034c08b00d1096615482ad045e0de41ec842d04b10de614c81fb045e08cc11883490f5e075c3bb81d302ca0fac1418243014e1e7401d8379016207d4267848301160b74325864f0d561a742f5862f00c60004107437987d6) (ReplayFast.packedGroup 6 0x10a43bc84768cbf101c2c384290272120232bc36d032d19562b684e28c17271409982328623259418840dd8c160372329c5e5051e0852328c56d024a042a324c57f1332042a2dcc31f0b7102d63458691137a04f405a822a8c0f0cac2eb42398166101c11c85e70c92148c2bc89990c0e0ebc2ea809503d519262ac81e10ad607bc3e945ad80820962260c55503ce130429686b70b5a16bc241839b060d191e21382208897109c225464583da220a321c1fd052e0a0c386463d8a8e159211cc3270471179e122829b0bcd141e0f382450536022c43c85070ebd18ee2148407092615e423b423b92de0ca411d4635849608321e4c3c9090118ce21484930afe11da318c03d010518b614085d28a9f0d9c1af850b063a130c2a7822c8c531d9430fc3af060d18664e286208a9f153c34942c193320ebc16086068c1f0ebc1b3460793320ebc18646038096116a300c1390bdb15fc3b145e7850622dc2ac88cb052e0dc42b445b9863a25bc11d45b18af210322c5c483090a15e40a9456f852a081a29ec4ab0416056a28fc40701f2071c0b9802701b113562bc84788967049c08040eb895603aa243c115021d09e64ec8617033102be04c80fb062e0fb4057827908bb082c1118993132109e612180fb07da02640578317042204f434882238956156426440af83a6026413582ed05c603ec18b83ed04860a6424382a70856088c22e851f04220c74057422389562764111868b04f201ea057c13d0d2218ac4ec84ab0856132426381570aaa142c0b280ae890f03ec04c831703a609ac1f682430b160c7c22e85b90675117607d8385885626421b4c5790a4613fa146c5ef0bda18e44b4822907820a7a13bc37f12e6040210cc035012d03ae2aa84c281d30a841b9409981f60fb4255821901321564105832b01d20bbc17182a50542174c17381a10632186c285868f098503a607d81d30c1a058c07480ea843303ec2148099080e0cac10c82ef05c60bb417582a505420a34029807b00220b9c2a080a7015609dc259428d813a149c243421981320cac07d83690852074c2fc860d08fa027410c828d056a0db41ca83970226029c054826f002205c422e81930276044210cc1d301f6183404e84290431088e00f87a504450da604c80fb070a0da21cec1f7135208a21c2c4ab0ab21e5c105832b12ca029c05580b702ca07840e4815686d3074c153847d0c1a0264215832b12ca029c03f80b7094a07ac0f081910dce1ba4011432382c603ae075826e8633101c25a858109fd088e08a822302390a1e213898284f3154426440b58002084204cc09903a6100407d82430532156410580b505de0a9c17185d3003e08a40d081598afa18fa05ac3ed048617e430682830b62251c31b897f0a0a2644107409b895210040fb898304420f1431b868b0c2608a411284c30012136c0ac4099885203ec25481d308020fb40fb82430532082c2f382a7054a0a8417182ed05d6007c11486370c7225fc26f85051306056c4c881570422026c04c820f02ce0c6413c828709aa17fc1fc816302fe06041b0831d06460dcc29e853b06d2175405a856f073a0e122ffc45b08ae045432245e784860fb42fc860d0b62251c31b897f0a0a26441078281013a08660b1821901d209ba2d8c243095210044b285b1063a08942f38637016e25fc2dac167074d16c64b280a7015605d405b457d8c52187a2afc6630bfd153e331863c878b1a041e245398d3a1a6a296c6ad0d191416356862c89bf1ab430c44d58d12190a1e2c67307890e16330838486d3197c1b444a5807e13ac08e810e88ab25bc11f443987ce08fe11f81d304810f4631880b6840b034c10243bf80820dca1c1c383007901561cc805486f312ac26a4347880e122a197c57908a90c562b683be841b07d4106421183ea0842107c1f5041d08b60fb822c845707dc115422783ee089a112c1f70449082e0c5820a85fb271429c42d9880e0f4213fc1f90f39087e10f81d2842f07e410b420783f2081a10ac1f90429094e4b78252847f07ec11f424183f6090211dc1fb0475086e0fc821a81b3034406c425983fa09fa11ec1fb047908e60fd8238843b261c3d741c7825e04a407c41138066029a07dc0fb02260b8c2304113838e03ec1fd81f903a6044c00f81f70532090c16c84af080e10c410e857907a2165c18e82270c6e1ab40b886030821087607d83fb03f20b642578407086208740e3811303a60a641218259050209ec4e182b50c960e3c1ca86ab0a121804208817085b3074c089825904f60ad41c783890486251c10e863b0d021a7c16c83a1063e2434488834d0f6d0b6618f84ad0802142c21084e904e6059401980aa84b303ec230421d838e03ec0e981130486097c1fd81f9043a09ec15a838f072a096425784070cba13fa12cc1f907f6087413d82b505020a644a386350d56192c12c852909bd096624283a505b1080608b831483bf124c10041c7869e03ee0e98113003e07dc14c824301f6071c20385790a360f4418e82270c6a18dc35586ad0c2e180c12c82fd065609ac17182ef05da173c2ea855103be174c18a820b033d0c5601d8427139d0bf6249837884b3074c1ab826b05d5071e07d81d30226007c0fb82990486100411486350c6e1aac35686170c56183c0e3826b05c60bbc176820107d616d4213803f00a6)) (q (ReplayFast.packedGroup 6 0x1274160858d06c60784059815f017607bc2ab84d10fa5063e22e802f060e1d34105823b031e141c34e418f805e0c1c11d84010946082c256874d03ea1274160802903ce16342ab819d0c2e191c01f89c50266182c0c7810f06e6014412c458d805e0fd421487790526180c1844507805e0c1c0af823b08ba1d34122829b0a0e14a42bf88c909b2233222fc02f060e08ec200820b08ba12b43a6869d02ae0b044ec897f03ce185c34c819d09da1634274445d805e12b401e86a5030e059c4b281e102ae27644bf86170c4606640ce81150f2e15441fa84290ea2117c2b8804d037204940424307895a00bc3a685b9060e061c0b3845d0ce2091c00f84010bbe08aa22ec30702ce061c2dc84ad005e1d340fa876908ba13b42b685710eba091c24d867307d6198c14384270c6e0f1411586130bcd198e4e286628ce710a4249847689370f54351445d805e1d34339824709810c1e2dc84ad005e1d3422e86a50ce2091c00f8401045618dc4ae89690d3e0c1c10089c50266192428884e30ada042c240849b07aa102c3ce80210cab057c10243078b721a94338801f080200bc3a682470456257434f863712d2082c22e84ad0ef20a4c32a83070a2213a41da8165070e0e34054445d8b7212b4017874d0f52082c35286710802044422e829b0c6e25744b4869f0d5219541008283007e2714099810f00a222da32ac3f50852124c2f6856108b2195409281150f4a0402354c02f0f520e7c463838707611a9e4c3823c8d4b00f4043c13912ca021a339c1fb0ce51a8e1eb80228d3b12b42ef86828d3708b44af84e28d2f2584116468d82c203e2343c4ad0d0d183e294860e8a4f101c0c5802f0a4e10a414d862b0ef211dc2c081970dd61bb41a3445388a60c2232ac1330bda042c28886548d130cac1b1468789da130634f869912ba25fc26045e780120572266c40702e21332293c7110e1e0d1a164c96502e20b22260c15d07fb00241154239880e07ec11e8013068d058e1f38025047900be260802f0ce2058c1fe81310bce1a1c19580b5093a0d8c29380bb04711a1e3388163005e13041fe81310bce15641f484ab0d0e16d44ec868b098614341604687841600fc4e281330c92043c286811501d61a542be862983ce066a098c559138a010c09a81310f2e08cc0c3819303c2152c0cd84810c2e101c4ec85b488bb091414d88c487fb058c338802f05ff0fa418b822308ba1a4409e866682c719c401783e909820bfc10d83c707fa085c2ac8675003e058c0c08363063a0cac20086290c6e08b414d82908c532714255897f0a5a16d426181330a1a15fc24043538252081217fc6710982271401785590cea0bfc20380b5030e0d4c2d8862903c6199634a857d03390d4e2ac82490536199443185470d090bfe00f8559138a0fa425584010b72143c261868b137a0d4c4ec8111045a138c2da86490ada04cc2b585310216120441f83c700b6085417f878689a705cc26946298982271420385b10a2600bc2a983e90956130a088c01f04920a6c11340b5938a04cc3ca402f898213ac3388681094a047401f856f025204cc08880b5005e18ec203862905261de403d84770a82064a314c1e3048a0a6c0f88878805f15bc1f685b502ce184c017895d0d060a4c3144683848a251a05ac56f09560c5c12380b50422155431d464982661922340c135094919ee0fd896f0f3919de4ea81bc826325940218131010f02dc043466787da199a308c31d0c2119d60fc831089831304338467392de008c1eb823c8ce3261c4b7823c8b4f0a4410a44c1895607dc26083e90b4e100432386170ab2062c08b81a087930f1c1e4461f8afe042a300c0b70105169e260842707d2169c2ac81170c0219e4225844505020a0c33845a78cda130421383e90956062c08b86010d16169c18b82228c03062c30045a7822e156421383e90c2e19e4345819b0896111426182810906169c30f46718b160852336c291042d19ae0f0819a8c0325ec4ec8107001614f2260c4c10cda15bc1f68601095619b42b7866b048a0fb4200801f00760a6c4a3839d0c7e17d4045875f00ca012c07e880c8c03180401781650cdf02dc4b280a48cdb19ac260856f048a062c32f863b05361554431863d119519ae260818b03ee12ac32983ed0c56100405a82930c5214342aa80eb0d161a5429682210afa1adc2128779060e0e6c0f3819b0b5e04542b6815308b502d620083ed0b72143c18b8247016a131a264c31d015113060c584c10992059c2da861312ba15bc1f68245128e10a401784930cc2008c1ea86ed08ee15dc0cb4661819e1b840bc8162899313042b782450c761554330829b099119860c58863067a232a264c63b03c61554214818b0992125c0f888830c7a2142264c1e3080e062c23d8477025a16040f88385832e2142108c3ed09561324345869113b204f41c2821089831de426085b50c26276c14983090112024400f803b024e02cc03044c18956194c1f68661062e0a4c20384290c761de423b85130ada1302330c2930c52078c2aa818b080e10a43bc830908ee02542c081f1032e159442f462b880e1982267c62b0002083a0eac31d099d015605380ab00aa075408545f18a1a17c2334c63f0bea0192333c317048e08420e0c47708f615b409281c08ccb092414d88ca8cc704d424046618b0e) (ReplayFast.packedGroup 6 0x1e9c0c9885c839b261c0c5c32908a9033e3ae83570439030e1898339095d01de1ee807680fb03441bd4079806a1ce2020c1770842030c17a807d046e01e41d0804104e609d411a83fb08c20a2c027808b06660cb413683b30462013435f404f807a118414a83a1066619ec2fb83b3019e045c36a804f024604fc042404181860e8421082f500fa08dc03c80350082095c0e683b3057200f4042818b026907361c98387057218c2020c0c300fa09ac199807d018609ac11a803501e60e8421082f5046e01e4229832d0cf607341d9818b008200f4024837301161d9c14184348317006c0c586bf0dde022c0c8860082ef10840618177087f060429b44358aee19ca1adc4450c5a110a17ac1fb04d607e211bc237006609ca106c3170cb608320bbc07d09e613dc27c8421018601e4229833504e609ac0798033006a07e425d80a5076605dc15cc29b034b0e84045876c82ef02dc1d0803d00360f74372873308ee06ac2e5870280f301f406184210a16090c07d81d3015e09cc0fc80f3006614dc27c84f302ee0694052807900fe02dc00d83a10dca1ccc0d986d8834b07e41c78111056a26f413e827b0cb2006c1e780ff07420d520bbc07d01860e3c1d940c984e60b3203ec2cd018610841398033019201f406140c981920e8406140c9818610841668273006a1dec04580c3059a09ac39585f681870d6c06182cc818b00f404240c381860d741ad8243018a007c14d808b044e23d43bd89bd015e00d417a864b012e243c1a782db028e110440740c586ba0d6c0618421018a1dec01a826f0192229c0f3835b06ba030c062877b0f6e108401a826f0192229c05f87df00e201cc28585290a4612a40bb85b7079201343c74177880220cc121810b0ada15fc27181a9034a1302064c14b069e05dc2e285cb1226243c21f843d101e013c47040c586ba0d6c06187b7018a229c0c182b9121e0b1c16788f511c203ec057805101920d3c40785c5087e244a15cc1830b9605340f94177890a129c48740c986b6030c1ae890f0e561cb421084850a6610a42f2840707c613bc2f940c3897e07dc0bb80c306b610841d2860b086a14a4291852f006a0a6c16182b90952100406485b709260fa42dd84270c8e19e430ac559088516ee4e281350cc6102c10240c9915203243dc44bf86b60b3221ac7ab0192224a0bbc35b02ee0b364b7849c82ef030c1ad82430c2a0e9429485bb0b8a172c085815302ee04d416682c505861df43dc807101821f82166c40103ee089447b8637059a0b5c25188df0ed6013c3a84177895210040fb829b128e23cc47b88f90c6e0b3416b84bf1306237c3b58425086a05da30ac3a50a45032e0b280b10151030e1ad80c3074a031c06582d70f32172c3dc40c383a60e94291840101f612a42858299048608944ae869f09c615b4057835b0c3e1cdc06185c50c2a1eea061c3a5015e09940e980fb0f32030c33e878a8c3f074c1d28523080203ec254850b0532090c112895d0d3e138c2b68637015e09940fb835b0182032430f86210f9a19f61cb8073056a0bd41b885d10cbf15a41a746218b8a172c0a5809700e60d3c3f187e1086a261230fc0c9074a1d4c2e2877f0c2b15641a7460b8c160b1406387aa8c170e943b58737058603243be85cb0ea5180e05782948be710a423b80af069d04ae24b8429080e161c09545e78486091c3a64439863a0c7c24e4337866e10e22efc171014916e601d85f30201114e0e984528b1b0ccc24e458b806a025c0788272820b049c082457b884e049c01d861506fd041601d81048a4f10bc3d14321890a129c190450780760192273c0910105134607d801482d705ac2bd85250a01128e2138984893b261c11f445f8802251c1128299010d08860fb8401044109c61f387ae81c707e40fd80e301ca09c222ec42908ed114e1f3833712de0902154c4ab05510b0608e8620820704940818134802b0a0c1fd82c08027004c00a83468897142c1b244478906121430f4369863a0da2219c65d06560c642194019816225940414017802e00641a343518ae214442734107884e041a0aec4ad02ce05720eac0a703aa0292160c2810429096628684a909c508e620381350cc616f40c7c5810325058e1f5845f0a2900be0c7802f04720b64195802f031e08e416c84070af2165c28d8163041612bc3a68671048e133405980a101461f0c36381910f3908e6017818f08ba08e42ab81e7041600bc3a6825903de19c4123845284b308e42ab81e702c6082c0c780b50402045c11dc97b0b5108e6017818f0e9a08e411d824708b908ee0c7863b03ce00bc11c81630582149c0f780b482c7063c017835105b20cac0c78407005e0d442bc85970cc6146c11d879702c6082c257874d048e13340f084470b620cbc216812d032e09644284447884e146c1f584af0506117c22584470aa2162c4ab445f87d619e433e897b053a274c1074351805e063c1a8845d8cba1a221a8c23b0aae079c0c78163041600bc3a6824706a207bc229c8830c8221421a8c5570f2e0fac05a85870272109c0858483088a19fc2be819a8477063c0b1802f095e1d341fa863b0cbe079c0f782c1048e091432e823b12ad07be0f780ed03e10b0637d86fd068d09660bd81ea84770244149845306a1063e017874d060e11740c7818702ce117c11d869d063a)))) (q (q (q (ReplayFast.packedGroup 6 0xa8421785ac80ab0734000832900aa0a6c0458237076e0c941c6838903ce0d8c23e860d0226025c0f9874e80ab0ca400083a903ce03340658055016602ec0f787cb00ae0d5c05782f704d2099c05380a90f920044013817900b6014c3e080d5027e03e202bc02f0f8a0b9410187c680ab033400081e7039a015417582f105ca0c6c01b8359041609e430b89d900ae02ac0b28171095a055a02bc18103ee0044013805301aa027432e80290a56100425682fb01f2191c08c40558196033400081e7039a0c4c1cd802f04860d5c1ae82f706020dec02a801100a60454200820b095a066430b857d137a25ec4ec86b90a0608ac0ab805700b6136c27081010b5e155c11340cb819a0ea400083830195033618182f3005d032e0ff800103ce0e6c18d802f06ae0bdc180837b00aa00440298115041612b40cc86170c3a27642af81570196033218dc00103ce0734189829905d60bc417283630d120c74200822d0c6e137c10582798332067408a85d3063507fe00081e707520c4c1cd835d06b200bc14c82f105ca0bcc1c181ff0162029c054801102ca05c4029820b095a045413c815683ff03342fe89d91366018c005803b03fe0bf21c1c1e7016602ec0f7873a86f7161c29f4329839a0da4000834f06520edc04582370aae0db4192838d07120e2c2b38363022604a43b8436985320a6c12f802e8653097c33643198406085a074c3a9080e0c6427f8495096e0b84074802e85c30bac1808476852f197428b4277822a04743d28127031209da11bc00106ba00bc11ac389076d089e09984a483d7018c03387a50a3107864a38683048615ba0aac3c7135503161f483eb0e99026618e822508020caa000c3af013203140578155019e0aac122800105060a5c3218245015e1c2c0114001885200042bf81550272124c24d847882ab031404c800107560ebc1cd808b062605540f081cd063a0a6412282b5044e07f413d827d0c7e17d40f581250a0e04ca0f5c493085215fc23c84a5078e0f5c01d845700c61724058801b0146076a0f0c31d0626022c14c8283039a09144b1822682ab0c4c1d7808b018a0a6404c800102aa07ac09281330076078403241eb875e0eac0008099018a02bc2bf81eb0852124c2048479056a0f1c13d84570b860d8a0f5c3af0002031414c8099073605540458283039a09144b1868283c317bc31c86830399055629185d6818b0004017835706ba175c0628313075e022c000809902aa0494099803b039a0a6c334868282ab0ebc062808b000200bc1ae8243013215fc1cd85ed02160f2422382830b8e0b84325864d137a1704341898709020f64212823712ad0316000802f013215fc1d780cf0272042c24c826f013700cc01a80c4813300041d583af073605541ab835d0eee099404d8098839312543ca40998afe181c04c808b053604a43b9876b09ae1dba04dc77704860a6407d86070132022c11a894704f626f43c7864b07ca179416d82df087a10dc04d409992ca02620aac1cd075e086c1e78217005e09ec1d582b50bed026605b80a680bb126c0c540518a46181a000c05d00020eac3a683570e9a03ec1fd85290a4e09b44ab855b0ae900060e6805d0002014414c83af053600bc1ab860d0bf205d404c405185320b641ab802e80030ebc00082450399000602e800100070fd42b081df00a21d42000c3af0736000400186170f4e07843cb819880070e6c1d7800113b2000c00483270f4e0552001c9bd07360ebc000805d03920ffc00141c98a06033a001c4af03d60da4113400185060fac04580b305b6192c32789b3053a083c000800300c5017602e81c9065207e410d83cf00450ca602e81c9005e0aac3ae81e1075e09141948283052e21dc2e4855911810ca602e81c90eba0ebc12281e10d02061c19485c90aba0e12194c1c9064e01740f083290df61bf40114329892610a43308023079a1b8c22c817b01390c9e0b2816712ca0cac055427185020a0c10b423787d218520e4c0b3075e022c13881e1062608dc033806306fe0e0c092800b138a129408785890ab204540c281c90a7908de2f789d7030e16d42918579065608da189c01f039909c602e8253853200ba11ac2b5130e094a10cc4010442133c1ce41eb864e09c20e1c5e508ad02664b280aa80bb0d740f080990b7e160c02e87a7038615dc0c941c390be215425e885c80bb02642c185bf03c20d74059805d0fa21f2c25e87d2813302640e64129812e050c0a7810a81330ebc04c808b03c20a6c09480af08fa07ac10c874e8253026405983af01160eac1328235038604541898559022e00fc4e2810f0252025c05d873e862717943a8423583c2172432f829b01660dc415a80bb0f91070e13283af0132022c0f0824303861734249849f0ab2025c3ac41c3803e0a6c059808b03c20d3c2ac857b138a070c30b81870335070e14d89bd1366251c0338407024a11e204cc35d06ae1e9c04c85cd0b920c4c0e141eb8c1a07aa0e1c237038608d2189c79708521e5c08a8459069e02bc0a94237895616d40ab8165091108d60f0819883d711f40f540998f4e0d5c0f0835d013216d44ec8617046a064c0c8842d0a8e010c09a85d1021e124c08a8559033508d642e885709ae218204cc35706ba07843d384070632125411a819310aa12f442f85c70ad211dc04c834e846b) (ReplayFast.packedGroup 6 0x45c02c412d894204b4153810a801f003c09281550632049c01e808f01bf2594042400f828e01ac07880ef01da039c0f280df038e050408b800e82ab0a8423a80df828e01ac06f8557060e05543f842a185420a9c0938318854301ac242814708d20c642ab811702aa204a0a3c06b028e05240a281e302a20b1418c81270aae062415082a7090a055445942a1851e0c2c150830c858b05440f1813f028a05240358823104216840aa8824851f12143ab8897058a22aa0aac5410acd05461c5814b876a00020a1c3b9000101ae035812d092e07bc08f808f02a101ae24b831903c60624035814b0286050409f8155051e0cf442982cf10b50a3e18c818903c603c4077829505a60a3c00083b704ea092c32b885085a70b1416b82d3112e02bc43f428f91560b54163887d015e22520aac18903c60d143a483530cae0eda0a5c0f101de03b406f82fb00d60c6424b814b0312049c0c8881d0e860b5c1638327046a206a0a5c3190312078c09384970296055440b406b812a0d5c0a0813f052610a424b828f00f6116c1fa806b0a82054c19f82a3015e0d04000433d867a01ea1abc3190312078c09381ef0322205a19fc293067d0d4e1a985990b361d521a9c7810b3a1d5a1a2c75b0eae11d43a782c307021d520e5c1cb068a22c42cc88ac868b16542c988aa868303c407685130976091c44088dd0b362362147c28f0bca116a19fc30f08b602bc2f24337815e097a194c1a305710c9e252818902aa0c963a582c7059e0b54439886f0c0621a20aac429032e151c2a5815508b10c664e280df01da03bc18c431b890a07b407a817b094e213218cc0f106a5033e14d80ce860f03c407780ed022e08164e28204860b11e409389c485f3078c2ab80f503da209409381930b7905ce0b984ad02de0594208818d05d31814160c9d702ad085620b8214857325bc19b428b8056103c11e423f848a1d3210dc3e90ab20d6a10bc00106c1071600080af06bd069600088af0eb2031c3d0417782ee053c17c804b111e22cc404844100f5053e4c6814e82ef00bc1748112829f0c1401741139146220c18c888e80c319dc03040c98766000203cc96f008a011c13a8415047e0e1c1d9405f808e022c04b8048809b0114023804108420c7413981d307660e340264049808e01240208421063a0322024c04500be0a6c1d98389070e012202fc05f008901d64b7858c80bf25bc2c683b2809b029c4b7896504e60a6c045858b084201263b7876b068a1cd2023c04507660e341c38112808b0114023858b002a053a023c045006a0bd41d0849b00460f740238273083e1084398804d01f601d4287851309a9011e17a8023093625940228035074200540238337047e09d418e804f0082143c3984045808a022c17a802307421ca4022808b05ea008c1d080490e6201041a086c480930d34362404587421b0435f8049008a006c019896f12ca09cc13582b9083610843c1878f05161dd415a833f071e1dea024c3a1005e1d841248014808b0124135804480930e8402281770f06108413980790092017c3ba417787421dd41a6873880bf0d341a081770f0501260248460808f25bc19b8015060e107c07b80f103f60e840238045012e008c026c7210e5e0aec026871a808f022c0118721058e1cba022c01503f60e843b686bf00be008a00ac1fb0742074c00a80f101ee011c38a80230116025c3b04015802a074c4b7833703f60e840d2824b0e2a006c011808b008a1d820d2c43f0e99011e12583f303a6086a00ac1d312de0cdc0fd83a1034a006c1d0896f066e074c0d281fb002a234c125802301161e0c0238216802b25bc19b81fb0742144428787a90046074c0458761008e22ec00a81de834b1cc438a850f0f51053e4b783370872017c0fd83a10ce21c8401a8041034a006a02fc96f066e07ec1d0808b053219c421c89870b1a1274020832d00be00d404b8143029e11ec1ee842d077e006a02fc7830a220b0405087390e7a02cc05f805f0eaa07143a242c18e8e059c26c857f0f0906961d081a511fe025c023850f01e20b02181c5590a9d0c06203849309a90bde20f847a85e3144c25d88b5028a2052160c27508c10a86121828102c60a42144c02f083e11da13cc2430f52094e151802e84a3090c12482a7005d08de1518251005d080e18b85e5051e03fa0ffc243048e092432941c98eee15ba0ccc033006a0212035c45b00f615941fa4039807201aa08cc32b0bb103a627582c0819f007c032405b864e0e9a02ac3e309ba09bc109400180aa000407480cf00aa016c01e80fb010d033e02d8055007a033c1a78119015e021a08cc05501d20002067c0550002033c074c02f046a0a9a067c05500b604e4000835706ba033c2c381c9046a03a2067c35d00b6015401e80010a1a04642ee8087011e02bc13180ce823300f404885dc819f154c24284a7123e0edc1b68562819b1e6c10d40cb8486094a02dc055019e000402d84ab019610040b385f10d3225fc1d340cb865601544b2840700b61e9c01e8001064e029c0f280b101720e9c4bf8623037615b406584ff06ba00bc1db82a681970f7c2f5405b80aa1e9c06780010196101c257865d0656016c1c084fe819710042b884ad064e25940f281570bc625fc350862309da18440dd405b880e12bc32e832b09fe0e2c21980578512)) (q (ReplayFast.packedGroup 6 0x15240d1839107ee090420f8011094e1132072c57101ca261c0e68455066619c41db80f081cb00ac0078055056e261c07081fb086215c413d8235055a07341cf8511123a14c413640e1824e15c4015898712de073422a8333073e14441db80e1107a2474236806a81c311ac234806b107101564c3818b0572003c015810501ca11ac20f805501c215c428881d312de01ac48582bd0f1200d413a834e81e314441cf81d301e22472072c00f0056015407081050852261c0e981fb090207341cf82b90f5a039408681a307220b32086c5110a9615241f1845107ea17940868531062e075a082c00f0056015407082b9005e15c44c3846908da062c10384a50496049c41440e18506129c12a821480ab00ac007805501c2129c073c41f005d038602a802f01c20ae42148987020a039c288818a820b0154078c96f00d5039e2b881fb11e21c741f1854908aa0ccc0d140e184860ae41fa85e50a1a25bc0e6839f0872083202ac0550056261c23482b90ae21434478853103150156015846908c611b402a8571057101564c381fb0056003c38f882d024e015407084a7094903861a1816710950156257834707c6105c253402b80aa0e9401540d786da0dc415a405580020ec4000838b0712039a015c02b001e015406b812703c603c408281ed01c204ec41782bb1055041644a82bb111103c60f18127001e20dc455813b01c207b2076c29b0d4d035e02a802b01ae12140828377023a03a41fa807b0a96159206bc1e3001e07c445540558056015424280d706ee047407483f50c7a01ea06bc18901ae015424281910649035e02a848508520a64015808901ae17942b7837708b6074c0938115003e06242dc40d780aa121405780d7059603b446b8475094a049c41340ed801e166c2c9887d01e2234a06bc0af005604b445d405580aa15c448c8475027d0156007813f08ea246402a813b01ae21340da80ed0fca0dac05d4055805601541bb85e5015e0ae412288d080ab0154474413f805623a441b8127094a01562ab84d10ad6245a015c02b04f608d41d28055027e11d41ca846f106e0ad409385890a960ca209fc055074a00ac11a89190ae2101c09f8305106d04fe02a802b046a0e9413d857101da213400780d7027604fc15c82b506da064a09fc00f01d2078c18d88aa81db06d43f28397056a0ae202ac3a50056015409f80ec825b0914096413f88ea15c411a813f072e02cc3f5413f88ea15c4242823504f60ad40e988d7052a04b612581cc81db0154242800f005608d41d280e501da03be09384a481db15c436d883d072a068c2a48541049a20ec1fa83ef0b46167c4108839030614ca072c0d101a6049c09d86d880ab121421483a5005608d413d800f080e0ae415a839508f2019c02a806d81a204ec069406783f202bc122871680ab12141a3802b046a0e9415c827b056a0db41ca839701661fac2c785650fd100ae01580ef01ca01b420389c701da04b402a818710e501562038485085215b41cf85a50b420b5c2d582d10626015403385ef13b618e43478627037e04fc257865d0c5d04fe15c822909560eec261405581620ae419580a909ea13f4392872711921dbc01a8054825b01b40c7802a81db0a6c15c406d81ca1214214802b01de0a0409f806d05360b0c15f81fb130e07344b784390a2201ac2c68731034615241f18295041a0fd2036c0ed017604b4242842900da0502096c1cd12de0e7c288806b11fd01b607681a30a82152424284290ada007c200806d063a08b44ae869f04b20fd409685a50b420b444848041119504b6390872310e60f8c0d78473105d01b600f84850ada003c0968873035e02a441780d700d903b624284290ada0e641c882cd003e05040968873035e069c054882f01da2252096c2cd080204b20a0c01f0d921f6c16b82d103d62674281413f81ca00ac2b680ef0a96068c1cc8391059a0a6c09f80b30fb504fe200801f025b169416880a90a0605944ae869f095a1392072c0ef01ca0e9447e40ed82f615ca072c0ef053603941cf82b912de1444035891481cb0a6c0e6406d827603a2015c0ef001e042c082802b063a01b414d898708ba11dc1ec89c50276039406b828b0082140419081cc80db23f4483839f0ae216442ca8407120a240c22e8477025a1972015c0ef00da003c0858105005604fc14d80ec827f241c2b88591080e0a5c1278904825b10b42b14105801e121422e8407130e15c414d89010b4a16ac485889901e3060c0f6406d873e00ac242845d080e261c14d806c8057042c007891911fa15c414d8407005503be00083b70702039e1c3800f0216039c076c9870057127423b802b02762712073c10b001e0a6c036840708ba11dc1ec89c50a1205cc09d406d8ae20c7c47d406b930e127411e8059863a0102007c31900b200ec093806b084e003c2428557022e123408283e507d625ec33c844880b3003c0358059029a05240f1879700d9016602c814500d6003c24285570f2e1e9c40986410fed0166035800f090a078c2ab87a710b61904459400f801e04b402c80e705c601ac18c8281084e045c082897b0cf2031428a40e7812a128402c80e7061e02bc07d825f01da03c425d851300d6154c0f1856b05e223bc220891e81cf0164152814a80b3003c250806b01e203bc07680e70216071c0a0813f03ca) (ReplayFast.packedGroup 6 0x2a00cc4010399002e0c3800b095a02cc0b3857103760b04312400b8f4e00f4008809100260094312862713ae274400c8125026a109c084800b02b900964b280250ae2059c0dc4025802215c4048803d024a02040588167037500664b282a70109004e0088293007202442a2802b007200f4008809103ca004c2b882930ef20a9c2fd80250032049406f4019803206f2012c77908520a4c311833109be1ad40cf80250aa2036a01cc02b0026059c0f280130ae200e40dc8011052612b40268043808603a2026c03b00221de421486250c4e14e44e8829f02020f0408a85f107ea116a015c185031a03a2009c1ef00260104008802b016607940448039080e10a43bc8187009a03a442d803b00c215b42cc847705e62162026c0110322010e3bc8293023a01ec2a381928083007c15c402b802600e4059802a80730494077402b80221de4214840700260ae400f802b0ada11dc14c82a504ee052c19f402b83ca00ac0c381bc8057004c15c801f00220a4c313833113b61ad40158299007100ae00887790852101c0f280130526003c23d8309061601b4000802507ea0d1c1bb80e302750096000839b0aaa144c2d7401380220a4c2038779054e11742fd838b00220a4c0a585fa8023003c0f883a5002600040f287030e0a00440114017882a0bda009c017001e004c07b84a7004a0a64017803501e607940a181ed051d005e00780250532004c00b802f028600ac19080828057009414c802f083e03d40098485073e003c0f2814303da22aa00bc04d005d004e0088025053200bc17a839f001e005c020831d043a00ac18f83470026148405383d101720ec200bc011073e01c400b80430f5a259421c8911072202a2021c06b00e211ac0088025053200bc20f8043013609d2021c01700d601c423584650022009414c802f083e10a417a839f0bca1e9c15c82730332030c021401780d601c42358011004a0a64017841f0a26144400b8199010709cc15c4071804a0a64017806b083e0bd403885130a220d1c00b8013095e101c27f85010022009414c802f001e0284041803502f201f2038c011004a0a64017842905ea0e7c03884070cc602f413585e50f4e030e0a1873110ea0f8c2a68196817b0ae4038c39f0ae2050c48e406b8852009414c802f00d611dc2038987080615c42888273124200d4163878880d71eb40358429004a0a641cf8011122a0b1c15d878311d601c405e8391043a0c7c48840bd873e0044054c0a9034501c601780350e62101c23d806f00e202f427d84fd015902f617a84dd07c609d410940a98a960502035c011004a0a6401782f5073e144c28883f5095e101c1a3858508621e9c1d881910ddd00960548105002202f401282b100d6030a054c5110286004405e82b1017a0f9c07381fb073e003c0178721048602a4072848a820b039c00880bd03f60e7c007857105621d74157824307621c8405480e5068d039e00880bd004a0e7c28980e70ae20ac403582af076223fa073c0bd0572144c05e80110a620ac4061c39f11fe1eb448540bd849202f428980c30ae21004254831f09c6257c11240c3801e050c05e8513073e09240738011018609ac01588ff025a09cc079813f123a04142368839036e06b409341418f4e21d209fc01105560acc398858108d2245424285e5049a13ec173412d8e62004400780f5083e2454242842909ba041448e84750a6a20e40d881a9024f1f9c2d988ac820b003c0f681ca8187101c289839f01ce004401788d30e2a030c46884850852041425d841907c613bc27888d708f2211c03f81b50fad04160be8183108e21f40d581a911ae11d441340c38a26234c20e846908da12ec46b882702fa06cc42340bd873e09240a180e7001e02f406180e5068e1c8407d871481cf0bd438b40e5890a129c46880fb11f9030e1248401063e08944ae869f02ce0d4205ec14304920e7c1f880bd0a3a10842b8831f005e1c5438b88d7119e0e54061824c817b09241cf80bd0a2223fc07d88d2817b0fc4124839f095e1014054802f0e2a1c5c211846307c502a6257839f05ea03ec20f872111fa137424284288057108425d80f304e50046007802b017a129c1a780e5017a0044137860d006a02a4008829b001e079404581ed0e9d0396054802e817b02a4073802a81530044015800f01ae02a407a841f092202f411f81e30aae159c32240bd802200ac054849108da035c007856305f102a6059800f0056129c008846d003e0a6c24180a9073e0924252837f1366192c04582de815302f4007802b094e0044236818701ae02a41cb84a5024e065c3df40a988da118c15a827d015206140c68232815311b406b80e5015103c601384d281cb0eb406940a988ce118c15a80e103fa0cac07283e309e202ec05440e584fa11b423180d708a2179408780af048a14640cb881881c30cac10b40bd80220a6c00f802b001e129c2b880e509521004286869b08d20c740788105072e0ad413d80e1015e02f2070c0110536007c2b880e50952100428680e10d350436000847e820b14343f6853302fa02a2078c01f095210042b8850d0d360c7c000831d016202a40b285f10d3e25742818243091e0d92072c0fb0802007c14d8167095a1a5c070c31d063e0156000835e80230ae4015800f00aa0adc0fd80e1130e10c4072846b08d2))) (q (q (ReplayFast.packedGroup 6 0x48c00c81670066139400884ec80bb0734006800b0926048c00c81670066001c2a8810d0986090c2858217063a026427682990ada126c22e405b8bc61a844ec868b0c2625740e6800d024600640b3801d031a00cc00380d900c61a0c08a8293022500e6019812302ce00740c681568063048c00c8167003a063401983c50c26055a006c1230032059c00e8033000e0fa4213800d00ba07dc1e2861300b50036213800707d20634019822f069600341548604803b002c01c8003039a00740348033000e00c434c80db015e04c2018c97f00b500760b380df003e0074034801902ce000c019800b0c26178c4bf895d00da1a8431180c30d06109406d831d133202bc053879d030e02c41ea81c0803b00640b380070062000c019801d12de037c2ac861313b2257434580c30022130a034c167007e034c0fc8675003625bc06f80638066184c2f1895d0d4202ec06d40438852124c104404181ba080201ac4ad08020a6c00f85030c7e26f44ae85f50c961a7c03182db05ba02c42cc85a509c6010427240338956001a018c3e90061000e0188003044d00c62528033044e1a04092803f023a0394021803100a60a0401a8069053619ea01ac5ef053a18e431a81e1039900c618c82270d02129409280e50086025c01a803101ce01a42f7863903c207ec3ce4033807e0474252804301a60a542b7810500a600cc1ba806e824f143425c8543076e246a074c57f03a1039611382b900160394048804301d2101c33980d70325039607283488247002c01c40e5801604d407240438086089a086c4ab01b7059c086850b01b50436200810d09d1044e005876507da116c03d85510986142c10b80db063a02bc18a84ec817b02f405b410b88021a6a03cc26b00f1038e4c380e281031de404041098d3e25740614107896a0352082c1f90035040e201828880b7016c00340f78002132a079c4070b6103c61f4822281df179c13c40ed848608fa033c06703f5039e14c80ec81cb10a418040e181220a5a06fc3a7000d0356048850881a302442cb402782de009a051c489012315e40058586810b0c3c057830a81070cac164404182ca132201cc52301c100b609c82a701220212007c001005a03aa004c009048600e2004c2b90486091c124866c800f001c15c8041000e0cac00485e7001e020c0c6819101431bb4375802281070024005800701f6259419a80d5014200f403584e6801f0024005800701aa02844b280d30bce002c28d8023001e1c64361834d0e25003e07d800f018d002600380030016002431b89690822010419580d50146028404185e70f3a02cc3634083800e0024020832b000618dc4b4841101f601c4007c4af05ea09ac0074041800e002c16c4009800e000c00489c5082218144eb800b05b20c74257851b0196059402080c3078612c2004c00b000e0b6419582d9063a101c2f38111067616c2003c1670006002c00480010a52073400c836706c2061c12180fb063a1a1c2b6800707d6020c21380df0c262574056849b0cc5020e0fb84ad078a260c309863707fa0572003c019039a12b40fc81cf02ae184c4e8895d128e08ac1888797000e041a036c1f507d60f12004c167095a000c004840103f6061c0af81570c26274433d84110322008c36f80d102e9013e151867b059a25bc0fd800b0046031c1ee80a101c60a1436f400982ce12b4001800b02be061c0ab861313a2257400485e7063e0894056868705321e5c2b6802f0206042c4cc849900da176c1394009895a059c0c381570c262744004800303f6261c4b782cd01060fec3a68237086203ec208804e8107000c0fa83eb0cf6109c1e240098012057430989d101ce0f4c041895d13a20f841ef802301ca007c077400987a6020c0b384ad0012055c30989d112ba039c07280ef8bce08aa073c40101cb0f841ef80030046104433d40e38546103206fc4ad02ce055a001c00b0005036e000836681b300ec25940d5895e146c065c4070af21402063c03d09cd030e11680cb04550306121824b0add02f6058808b00c5009e2058026813714b404d84c48177090c4a38792813715442aa809a8173000431c868f045a130c18e844a815b100400f822a810310a40404083863a020a054c24304921d7204dc4290926070a041c31f08a9009e013813701b100de049803681030a4c22d407389061de40a78427043501c620389c5016a002c2d8406d92ca0114035838d070e02b2035c3b300890126045804880c300bc000802300ba019c12286c30182031c36380730d79013609780f08057097c329400f87f6003a009c987054611ea008c50b063a085a007c4070861002e009800b0312155c0c8804d001e15ac37a86f70045003e026803d002202440058189005600bc1218013001e00940b1828100a60354091404d8026002c08b81890aae078c11d8410801701340098011001e078c2ab81f1001615ac0bb81a48017002c02680010bd10136015800b04722714015800b080e004c008802f074601340a882e0809b003c0f880b30aae078c45787cf0ace0db405d402b83c60134015801105460a94009800f03e20e8c2ab80610ad6179c1da887c80c322bc1728112809b00ac00880fb05d6004c2a9800f03c615ac1d181f1115d00ae0088337005500e6195805480570154005832a804b0a44230400b83ca) (ReplayFast.packedGroup 6 0xdc19d863712d2080409982048003002c00c8313039a12b40018007004e082c00283690002099413180bb0c6e25a426f82010266271401f8319021e004408a8559034100060e6800100060314181874c800b082c00581cd095a000c1f5800f05060914002400f80060fac00a8319001607340038027001e090c1348267015e00440098648802b002c0e681f7003212b400184270081004e001855907d6082c25681e70a1a03ac34586910d2a2764110813d0afa2644107843b033500460af868c801f002c00c8313039a00042568003005e0a64181820b039a000c30780550aae079c18e819d02b2030a005c003000e003c005801f08020c7c061863712d214b41008133138a09fc010800d004a1d3413980fb002d003601f89c5000e04cc087850f06f1002e007820b0006001c11b867b0402045c4bd8617001a095c0e98049001615fc094400d80ea003411b400f841612b400183eb001e0a0c1258011000b1a0c31b850512fe083c002815a8023003c1258003050625bc33d82010c12104c1d0808b00f2039c16d400f80060fac0fa820b095a001c013800f003e100418f82ff018618dc26f82870266271401f810f022a002c4cc864901d202bc20180370ca9003e02b80030416001c0fd896f054601d424e8987065a19ec100811712f6185c005857f1332038c0a983d907ba08c2005c5570c51000e0038003001605c4203812b001e0044000832b00a2020c1d2808b020e02ac0108097085606543a54011800e002c0b8866f001e001c005812b00be004400780c100160ae4017856f01ae0c5c001842b032a2192008c00f0182002c20382b9000e05c421480d108e20e7c13581430e2e1c543c8400f800e002c007832b0c560714015400f869e003c101800b057207fc14980070c561de409584070852009c0578211006e15442aa807b08ae04841e583ef02d603e2007c00b000e18ac095802707ea12bc07d8081099a00dc09085210a3a03e2005c007001602dc4b28139007a126c01680870bba010c04783a50286019c01186cb014a1b140b480bf03e61c0a005c013001600440e681e10c7e17d4001803b000e0a6c18980bd0116033c09286370a5a25fc256842b02ae05940528021001e0d3c3068322801f073400180070ade00bc1f680d7001e06542bf81dc8027002c00880030076001c0e6829b0626078431f85f5017a022c31b84df12fe12b421483f501da057c0b084b1085605940528021002a00c42ff82810069002e008877900020a4c0158085000e0074057800b0afe054c009400b803610ac015800b0aaa143407581e70cc90076215801100361de400082930056021404980950112002c0018007004e00bc14c801d0afe00a41fc83ef01f214bc0f485d480530044015877900020a4c0098084803b0c4c00c81cd007612b42aa850d01d6079c05c868b0bde186c110806501fa066a00dc77900020a4c015808507ea004e025808080230044009801d063e006c1a7401d8852001c0fd896f00ea12744c38439065a006c2b785e503a60074319401b8a1e0304256831707da131c34983a100350046009802908e209ac060800308560c7c01780d7032a219c1c78011056900a60098029130e001c07d863302860112014c075002600360068670802712b414980130a1e080c014831f03fe02b431b897f0a0a000c4cb8667013500a602b8779000e25bc1518075093a261c196845d0a760dca009c2930ef2000c01d84ad0852001c01383f501de077c0408511085604540098401063e007c05680290c6e0a6407d8969021600dc080856d024a11e4201815f05f5004e08f8121002500c6003857f01ed00a6061863712ba25a434f81010ca2138a00ec50f073e1554298812707c60edc398401b8bc20d52009c7790852001c4b782530546261c12d825d0026117422781d9014900560038027092e124407c401186de0ce2006c0c90029002e1f68028800f002c006801d030e00444b28251007a00c404880070072013417a8047003609cc1ee8102809b031c079832f07b601da01cc007001a004415382b300d5001e006801d030e004412880a1002200e400e800d000e064417f86748023013402789c5001a007400f8011012200e400382ff04fe00840298071020609ca029c04f000e003400e803905fe09fc010804d00a6035c139819301ea027430c4053809e09fc010804d063200fc006801d003e00440058057054a0a4413082ef00a6046c28f879f00b501360178039030e007400680070ab20bfc026824901ae064c342886a809b013c18c800d003a007c008804d001600dc2d383cb0f36016e292816d0195013e01c841112f6185c0c380070ab2045c335403980060644005800d003a061c0ff80310c760a6401c801f01660a341bf40398016003400e818703fe00c431d82a7056601ac050403386fa03c2008c401063e042400840318066059c200831f0982004200ec1870cf60ae40b380df000e003415c896f0872261c03a81670c26178c4e886a112e20f0414f875d00d6013a008c00702ce0c7c4b8400d800e003400883ed069d00460918167003a063401982e9001a00e40088030807307dc0fa81c88023109401c861313b2178c4ae868b0d42016c02e8965001a002c249812300320004019849b002215b42e7845d08f2142c03f81d48023)) (q (ReplayFast.packedGroup 4 0x259405b80a502d2000c057826300fa17da001c007000202dc4b280a502d200f42ee808d011e009c066800112ca001c01e802d000609c400280c5095a021c1588299048a018410c842701a50016000800712ca02dc2ef80070002259401e802d0bba0e840548087056207dc14c8089000610040028637137a14b432582db09a2128c00640058002001c4b2803d005a02a404382b10872117a000c001080e001c0b8800304160014195805103ce028c07080d50aae142c25583e907b2130c345869512f615f4100819b026600fc243400580020ae400180050012002c25583e90ab2003c00882010c0a18e434780330221004600382fd016a09fc010821e801f000c00080050012002c2ac82b90492082c0038171012200bc06b856910d606541de8133138a09fc087809d030205fc1bd809f03b5002e203800702e212bc3a680d500b21332004c00500020ae404880030522009425583e900121564336800b040218144bd86390d1e19e4078803300e603fc19d81528017001c17e82ed0169001600084070572001c0b88003048e0bfc25780d101aa13342ab831d066a1474290800b005e001406b82b509a2159c13d88c08017000415c800305fe001c203817101a2155c10580af016a080408b897b03ce16a2002c0010572000c0038027005e) (ReplayFast.packedGroup 0 0xe000405b8005023200140008007007a1774046808f010e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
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
  intro h6 h10 h11 h25 h55 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u74 := (R Z5875 u10 10)
  have u75 := (R Z5876 u11 11)
  have u119 := (R Z5887 u55 55)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u78 := (R (R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76) u106 106)
  have u90 := (R (R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76) u106 106)
  have u14 := (R u78 Z671 78)
  have u77 := (R u78 (R u74 (R u70 Z702 70) 74) 78)
  have u80 := (R u78 (R u74 (R u70 Z708 70) 74) 78)
  have u94 := (R u78 (R u74 (R u70 Z714 70) 74) 78)
  have u110 := (R u78 (R u74 (R u70 Z715 70) 74) 78)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u26 := (R u90 Z1288 90)
  have u16 := (R Z5877 u80 80)
  have u30 := (R Z5880 u94 94)
  have good : Claims4 f s486340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5367,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1712,(R u49 Z2589 49),Z3517⟩,⟨⟨Z347,Z5714,Z347,Z347⟩,Z1924,(R u119 Z2839 119),Z3823⟩,⟨⟨(R Z1044 u17 17),Z5831,(R Z1044 u17 17),(R Z1044 u17 17)⟩,Z2073,Z3047,(R Z4528 u106 106)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R u45 Z2394 45),(R u119 Z3248 119),Z4894⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5459,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1770,(R u84 Z2674 84),Z3606⟩,⟨⟨(R u75 Z557 75),(R Z5735 u106 106),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u119 Z2006 119),(R u119 Z2876 119),Z3857⟩,⟨⟨(R u70 Z1121 70),Z5870,(R u70 Z1121 70),(R u70 Z1121 70)⟩,(R Z2212 u11 11),Z3082,Z4630⟩,⟨(R u30 (R (R Z1525 u14 14) u26 26) 30),(R u16 Z2453 16),Z3278,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5507,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1817,Z2750,Z3654⟩,⟨⟨(R u16 Z784 16),Z5759,(R u16 Z784 16),(R u16 Z784 16)⟩,Z2037,Z2967,Z4032⟩,⟨(R u84 Z1213 84),Z2246,(R u109 Z3134 109),Z4788⟩,⟨Z1579,(R u49 Z2495 49),Z3301,Z5211⟩⟩,⟨⟨⟨Z321,Z5662,Z321,Z321⟩,Z1856,Z2786,Z3753⟩,⟨⟨(R u84 Z1009 84),Z5802,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2056,Z3018,Z4430⟩,⟨(R u90 (R u74 Z1334 74) 90),(R (R Z2291 u76 76) u106 106),Z3195,Z4863⟩,⟨(R u30 (R u16 Z1609 16) 30),(R u113 Z2519 113),Z3326,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5371,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1729,(R u119 (R u113 Z2613 113) 119),Z3524⟩,⟨⟨Z353,Z5720,Z353,Z353⟩,(R u70 Z1954 70),(R Z2863 u55 55),Z3830⟩,⟨⟨(R Z1049 u17 17),Z5835,(R Z1049 u17 17),(R Z1049 u17 17)⟩,Z2079,Z3051,Z4548⟩,⟨(R u30 Z1449 30),(R u109 Z2410 109),Z3260,Z4902⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5472,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1788,(R u119 (R u113 Z2708 113) 119),Z3613⟩,⟨⟨(R (R u75 (R Z561 u73 73) 75) u76 76),Z5739,(R (R u75 (R Z561 u73 73) 75) u76 76),(R (R u75 (R Z561 u73 73) 75) u76 76)⟩,(R u119 Z2015 119),(R u49 Z2895 49),Z3863⟩,⟨⟨(R u119 Z1159 119),Z5882,(R u119 Z1159 119),(R u119 Z1159 119)⟩,(R u75 Z2224 75),Z3090,(R Z4654 u106 106)⟩,⟨Z1558,Z2466,Z3283,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5622,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1823,Z2758,Z3686⟩,⟨⟨(R u16 Z796 16),Z5765,(R u16 Z796 16),(R u16 Z796 16)⟩,Z2041,(R Z2971 u26 26),Z4222⟩,⟨(R u84 Z1221 84),Z2255,(R u109 Z3143 109),Z4838⟩,⟨Z1589,(R u113 Z2507 113),Z3306,Z5260⟩⟩,⟨⟨⟨Z325,Z5667,Z325,Z325⟩,Z1862,(R u119 Z2821 119),Z3762⟩,⟨⟨(R u84 Z1014 84),Z5807,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2060,Z3023,Z4472⟩,⟨(R u75 Z1373 75),(R u45 Z2312 45),(R (R Z3209 u94 94) u110 110),Z4873⟩,⟨Z1639,(R u49 Z2527 49),Z3341,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5408,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1736,(R u20 Z2646 20),Z3557⟩,⟨⟨(R u70 Z383 70),Z5724,(R u70 Z383 70),(R u70 Z383 70)⟩,(R u70 Z1963 70),(R u119 Z2867 119),Z3847⟩,⟨⟨Z1074,Z5854,Z1074,Z1074⟩,(R u45 Z2084 45),Z3058,Z4560⟩,⟨(R (R (R Z1494 u77 77) u89 89) u94 94),(R u109 Z2420 109),Z3267,(R (R Z4995 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5491 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,Z1797,(R u119 (R u113 Z2720 113) 119),Z3637⟩,⟨⟨Z724,Z5747,Z724,Z724⟩,(R u119 Z2022 119),(R u113 Z2924 113),Z3881⟩,⟨⟨Z1169,Z5886,Z1169,Z1169⟩,Z2232,Z3099,Z4698⟩,⟨Z1570,(R Z2482 u110 110),Z3291,(R (R Z5039 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5653,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1845,Z2773,Z3694⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5779,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2047,(R u90 Z2985 90),Z4271⟩,⟨Z1232,Z2261,Z3158,(R Z4852 u106 106)⟩,⟨Z1593,(R u113 Z2511 113),Z3312,Z5265⟩⟩,⟨⟨⟨Z334,Z5677,Z334,Z334⟩,Z1868,(R u119 Z2830 119),Z3769⟩,⟨⟨(R u84 Z1018 84),Z5815,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2064,Z3029,Z4498⟩,⟨(R u75 Z1386 75),(R u109 Z2325 109),Z3218,Z4881⟩,⟨(R (R Z1656 u80 80) u94 94),(R u113 Z2550 113),Z3386,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5444,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1761 u66 66),(R u84 Z2669 84),Z3599⟩,⟨⟨(R u25 (R u1 Z423 1) 25),Z5731,(R u25 (R u1 Z423 1) 25),(R u25 (R u1 Z423 1) 25)⟩,Z1977,(R u119 Z2871 119),Z3852⟩,⟨⟨(R u70 Z1105 70),Z5865,(R u70 Z1105 70),(R u70 Z1105 70)⟩,Z2153,Z3078,Z4580⟩,⟨(R u30 (R (R Z1521 u14 14) u26 26) 30),(R u109 Z2424 109),Z3272,(R Z5006 u76 76)⟩⟩,⟨⟨⟨Z194,Z5500,Z194,Z194⟩,Z1812,Z2742,Z3645⟩,⟨⟨(R u75 Z768 75),Z5755,(R u75 Z768 75),(R u75 Z768 75)⟩,Z2032,(R Z2942 u89 89),Z3892⟩,⟨(R u119 Z1175 119),Z2236,Z3103,(R Z4746 u76 76)⟩,⟨Z1575,(R (R Z2487 u80 80) u110 110),Z3296,(R Z5043 u76 76)⟩⟩,⟨⟨⟨Z309,Z5658,Z309,Z309⟩,Z1849,Z2782,Z3725⟩,⟨⟨Z988,Z5783,Z988,Z988⟩,Z2051,Z3006,Z4350⟩,⟨(R (R u25 (R Z1259 u17 17) 25) u26 26),Z2274,(R u30 Z3176 30),Z4857⟩,⟨Z1599,(R u113 Z2515 113),Z3318,Z5282⟩⟩,⟨⟨⟨Z341,Z5709,Z341,Z341⟩,(R u45 Z1879 45),(R u119 Z2835 119),Z3810⟩,⟨⟨(R u84 Z1022 84),Z5826,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2069,Z3035,Z4510⟩,⟨(R u90 (R u84 Z1422 84) 90),(R u45 Z2335 45),(R u119 Z3242 119),(R Z4886 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u113 Z2555 113),Z3434,Z5363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5368,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1723,(R u119 (R u113 Z2602 113) 119),Z3519⟩,⟨⟨Z348,Z5715,Z348,Z348⟩,Z1936,Z2840,Z3826⟩,⟨⟨(R Z1045 u17 17),Z5832,(R Z1045 u17 17),(R Z1045 u17 17)⟩,Z2074,Z3048,Z4534⟩,⟨(R u84 Z1438 84),(R u45 Z2396 45),(R u119 Z3252 119),Z4895⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5460,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1782,Z2675,Z3608⟩,⟨⟨(R u75 Z558 75),(R Z5736 u106 106),(R u75 Z558 75),(R u75 Z558 75)⟩,(R u119 Z2009 119),Z2880,Z3858⟩,⟨⟨(R Z1124 u94 94),Z5874,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u75 Z2219 75),Z3084,Z4632⟩,⟨Z1553,(R u16 Z2454 16),Z3279,(R Z5024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5599,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1818,Z2755,Z3675⟩,⟨⟨(R u16 Z787 16),Z5760,(R u16 Z787 16),(R u16 Z787 16)⟩,Z2038,(R Z2968 u26 26),(R Z4084 u76 76)⟩,⟨(R u84 Z1214 84),Z2249,(R u109 Z3137 109),Z4801⟩,⟨Z1583,(R u49 Z2496 49),Z3302,Z5248⟩⟩,⟨⟨⟨Z322,Z5664,Z322,Z322⟩,Z1858,(R u119 Z2816 119),Z3756⟩,⟨⟨(R u84 Z1010 84),Z5803,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2057,Z3020,Z4432⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u94 94),(R (R Z2292 u76 76) u106 106),(R Z3205 u110 110),Z4868⟩,⟨(R u30 Z1610 30),(R u113 Z2521 113),Z3328,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5372,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1730,(R u119 (R u113 Z2614 113) 119),Z3525⟩,⟨⟨(R u16 Z362 16),Z5721,(R u16 Z362 16),(R u16 Z362 16)⟩,(R u70 Z1957 70),(R Z2864 u55 55),Z3842⟩,⟨⟨Z1070,Z5836,Z1070,Z1070⟩,Z2080,Z3052,Z4554⟩,⟨(R u30 (R u25 Z1452 25) 30),(R u109 Z2411 109),Z3264,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5476,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1789,(R u113 Z2714 113),Z3632⟩,⟨⟨(R (R u75 (R Z562 u73 73) 75) u76 76),Z5743,(R (R u75 (R Z562 u73 73) 75) u76 76),(R (R u75 (R Z562 u73 73) 75) u76 76)⟩,(R u119 Z2019 119),(R u49 (R u25 Z2902 25) 49),Z3866⟩,⟨⟨(R u119 Z1164 119),Z5883,(R u119 Z1164 119),(R u119 Z1164 119)⟩,(R u75 Z2225 75),Z3092,Z4674⟩,⟨Z1560,Z2467,Z3284,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5624,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,Z1829,Z2759,Z3689⟩,⟨⟨(R u16 Z797 16),Z5766,(R u16 Z797 16),(R u16 Z797 16)⟩,Z2042,Z2973,Z4234⟩,⟨(R u84 Z1225 84),Z2257,(R u109 Z3147 109),Z4844⟩,⟨Z1590,(R u113 Z2508 113),Z3308,(R Z5261 u106 106)⟩⟩,⟨⟨⟨Z326,Z5670,Z326,Z326⟩,Z1865,(R u119 Z2822 119),Z3763⟩,⟨⟨(R u84 Z1015 84),Z5808,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2061,Z3024,Z4474⟩,⟨Z1374,(R u109 Z2319 109),(R (R Z3210 u94 94) u110 110),Z4877⟩,⟨(R (R Z1653 u80 80) u94 94),(R u49 Z2528 49),Z3382,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5413,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1750,(R u20 Z2647 20),Z3559⟩,⟨⟨(R u70 Z392 70),Z5726,(R u70 Z392 70),(R u70 Z392 70)⟩,(R u70 Z1966 70),(R u119 Z2868 119),Z3848⟩,⟨⟨Z1075,Z5855,Z1075,Z1075⟩,(R u109 Z2121 109),Z3064,(R Z4564 u106 106)⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),(R u109 Z2421 109),Z3269,(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5494,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1798,Z2734,Z3639⟩,⟨⟨(R u16 Z732 16),Z5748,(R u16 Z732 16),(R u16 Z732 16)⟩,(R u119 Z2023 119),(R u113 Z2927 113),Z3885⟩,⟨⟨(R u119 Z1170 119),Z5888,(R u119 Z1170 119),(R u119 Z1170 119)⟩,(R u75 Z2233 75),Z3100,Z4706⟩,⟨Z1571,(R (R Z2483 u80 80) u110 110),Z3292,(R (R Z5040 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5654,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,Z1846,Z2775,Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5780,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2048,(R Z2993 u106 106),Z4272⟩,⟨(R u25 Z1247 25),Z2262,Z3169,Z4853⟩,⟨Z1595,(R u113 Z2512 113),Z3314,Z5266⟩⟩,⟨⟨⟨Z335,Z5682,Z335,Z335⟩,Z1869,(R u119 Z2831 119),Z3771⟩,⟨⟨(R u84 Z1019 84),(R Z5817 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2065,Z3031,Z4502⟩,⟨(R u75 Z1387 75),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z3235 u55 55),Z4882⟩,⟨(R (R Z1658 u80 80) u94 94),(R u113 Z2551 113),Z3388,Z5341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5446,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R (R Z1762 u66 66) u106 106),(R u84 Z2670 84),Z3601⟩,⟨⟨(R u25 (R u1 Z426 1) 25),(R Z5732 u106 106),(R u25 (R u1 Z426 1) 25),(R u25 (R u1 Z426 1) 25)⟩,Z1984,(R u119 Z2872 119),Z3853⟩,⟨⟨(R u70 Z1108 70),Z5866,(R u70 Z1108 70),(R u70 Z1108 70)⟩,(R Z2159 u10 10),Z3079,Z4602⟩,⟨(R u30 (R Z1522 u26 26) 30),Z2435,Z3273,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5501,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1813,Z2744,Z3647⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5756,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2033,Z2946,Z4002⟩,⟨Z1176,Z2242,Z3104,Z4773⟩,⟨Z1576,(R u49 Z2490 49),Z3297,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z310,Z5659,Z310,Z310⟩,Z1850,Z2783,Z3726⟩,⟨⟨(R u20 Z1001 20),Z5784,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z2052,Z3009,Z4352⟩,⟨(R (R u25 (R Z1260 u17 17) 25) u26 26),Z2276,Z3185,Z4858⟩,⟨Z1604,(R u113 Z2516 113),Z3320,Z5287⟩⟩,⟨⟨⟨Z343,(R Z5710 u106 106),Z343,Z343⟩,(R u109 Z1899 109),(R u119 Z2836 119),Z3811⟩,⟨⟨Z1023,Z5827,Z1023,Z1023⟩,Z2070,Z3037,Z4514⟩,⟨(R u84 Z1425 84),(R u45 Z2384 45),Z3244,Z4889⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u113 Z2556 113),Z3437,Z5364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5369,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1724,(R u113 Z2603 113),Z3521⟩,⟨⟨Z349,(R Z5718 u106 106),Z349,Z349⟩,(R Z1946 u6 6),Z2854,Z3828⟩,⟨⟨(R Z1046 u17 17),Z5833,(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2075,Z3049,Z4536⟩,⟨Z1447,Z2407,(R u119 Z3254 119),Z4897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5462,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1786,Z2681,Z3609⟩,⟨⟨(R (R u75 (R Z559 u73 73) 75) u76 76),(R Z5737 u106 106),(R (R u75 (R Z559 u73 73) 75) u76 76),(R (R u75 (R Z559 u73 73) 75) u76 76)⟩,(R u119 Z2011 119),Z2882,Z3860⟩,⟨⟨Z1129,Z5878,Z1129,Z1129⟩,(R u75 Z2222 75),Z3085,Z4638⟩,⟨Z1555,(R u16 Z2455 16),Z3281,(R Z5025 u76 76)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),(R Z5601 u106 106),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,Z1819,Z2756,Z3677⟩,⟨⟨(R u16 Z794 16),Z5762,(R u16 Z794 16),(R u16 Z794 16)⟩,Z2039,(R Z2969 u26 26),(R Z4102 u76 76)⟩,⟨(R u84 Z1219 84),Z2252,(R u109 Z3139 109),Z4808⟩,⟨Z1584,(R u49 (R Z2505 u17 17) 49),Z3303,Z5258⟩⟩,⟨⟨⟨Z323,(R Z5665 u106 106),Z323,Z323⟩,Z1859,(R u119 Z2818 119),Z3760⟩,⟨⟨(R u84 Z1011 84),Z5804,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2058,Z3021,Z4450⟩,⟨Z1341,(R Z2293 u76 76),(R (R Z3207 u94 94) u110 110),Z4870⟩,⟨(R u16 Z1616 16),Z2522,Z3333,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5374,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1733,(R u113 Z2615 113),Z3553⟩,⟨⟨(R u70 Z380 70),Z5722,(R u70 Z380 70),(R u70 Z380 70)⟩,(R u70 Z1960 70),(R Z2865 u55 55),Z3843⟩,⟨⟨Z1071,(R Z5838 u106 106),Z1071,Z1071⟩,Z2081,Z3053,Z4556⟩,⟨(R u25 Z1458 25),(R u109 Z2412 109),Z3265,(R Z4941 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5480,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1791,(R u119 (R u113 Z2718 113) 119),Z3633⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5744,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,(R u119 Z2020 119),(R u49 (R u25 Z2908 25) 49),Z3868⟩,⟨⟨(R u119 Z1165 119),Z5884,(R u119 Z1165 119),(R u119 Z1165 119)⟩,(R u75 Z2230 75),Z3094,Z4676⟩,⟨Z1562,Z2469,Z3286,(R (R Z5037 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z5643,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,Z1843,Z2763,Z3690⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z5767,(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,Z2044,(R u90 Z2979 90),Z4262⟩,⟨(R u84 Z1226 84),Z2258,(R u109 Z3150 109),Z4850⟩,⟨Z1591,(R u113 Z2509 113),Z3310,Z5262⟩⟩,⟨⟨⟨Z331,Z5674,Z331,Z331⟩,Z1866,(R u119 Z2823 119),Z3765⟩,⟨⟨(R u84 Z1016 84),Z5812,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2062,Z3025,Z4476⟩,⟨(R u75 Z1377 75),(R u109 Z2320 109),Z3211,Z4878⟩,⟨(R Z1654 u94 94),(R u49 Z2530 49),Z3384,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5415,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1759 u106 106),(R u84 Z2664 84),Z3561⟩,⟨⟨(R u70 Z395 70),Z5727,(R u70 Z395 70),(R u70 Z395 70)⟩,(R u70 Z1969 70),(R u119 Z2869 119),Z3849⟩,⟨⟨Z1076,Z5863,Z1076,Z1076⟩,(R (R Z2133 u73 73) u106 106),Z3076,Z4570⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),(R u109 Z2422 109),Z3270,(R Z5003 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5496,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1799,Z2736,Z3642⟩,⟨⟨(R u16 Z733 16),Z5750,(R u16 Z733 16),(R u16 Z733 16)⟩,Z2025,(R u113 Z2930 113),Z3887⟩,⟨⟨(R u119 Z1171 119),Z5889,(R u119 Z1171 119),(R u119 Z1171 119)⟩,(R u75 Z2234 75),Z3101,(R Z4743 u76 76)⟩,⟨Z1572,(R (R Z2484 u80 80) u110 110),Z3293,(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨Z300,(R Z5656 u106 106),Z300,Z300⟩,Z1847,Z2776,Z3713⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5781,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2049,Z2999,Z4294⟩,⟨(R (R u25 (R Z1256 u17 17) 25) u26 26),Z2263,(R u30 Z3171 30),Z4854⟩,⟨Z1596,(R u113 Z2513 113),Z3315,Z5268⟩⟩,⟨⟨⟨Z336,Z5699,Z336,Z336⟩,Z1870,(R u119 Z2833 119),Z3773⟩,⟨⟨(R u84 Z1020 84),Z5823,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2066,Z3032,Z4506⟩,⟨(R Z1389 u89 89),(R u45 Z2330 45),(R Z3236 u55 55),(R Z4884 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u113 Z2553 113),Z3390,Z5352⟩⟩⟩,⟨⟨⟨⟨Z88,Z5450,Z88,Z88⟩,(R (R Z1763 u66 66) u106 106),(R u84 Z2672 84),Z3603⟩,⟨⟨(R u75 Z555 75),(R Z5733 u106 106),(R u75 Z555 75),(R u75 Z555 75)⟩,(R Z1998 u55 55),(R u119 Z2874 119),Z3854⟩,⟨⟨(R u70 Z1112 70),Z5867,(R u70 Z1112 70),(R u70 Z1112 70)⟩,Z2189,Z3080,Z4610⟩,⟨(R u30 (R (R Z1523 u14 14) u26 26) 30),(R u16 Z2445 16),Z3274,(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5502,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1814,Z2748,Z3649⟩,⟨⟨(R u16 Z782 16),Z5757,(R u16 Z782 16),(R u16 Z782 16)⟩,Z2034,Z2958,Z4012⟩,⟨(R u20 Z1201 20),Z2243,Z3105,Z4779⟩,⟨Z1577,(R u49 Z2492 49),Z3298,Z5197⟩⟩,⟨⟨⟨Z316,Z5660,Z316,Z316⟩,Z1851,Z2784,Z3730⟩,⟨⟨(R u20 Z1002 20),Z5787,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2053,Z3015,Z4359⟩,⟨(R u25 (R Z1261 u17 17) 25),Z2285,Z3186,Z4859⟩,⟨Z1605,(R u113 Z2517 113),Z3324,(R Z5295 u106 106)⟩⟩,⟨⟨⟨Z344,Z5712,Z344,Z344⟩,(R u109 Z1912 109),(R u119 Z2837 119),Z3813⟩,⟨⟨Z1027,Z5828,Z1027,Z1027⟩,Z2071,Z3038,Z4516⟩,⟨(R u84 Z1429 84),(R u45 Z2385 45),(R u119 Z3245 119),Z4890⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u113 Z2558 113),Z3469,Z5365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5370,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1726,(R u119 (R u113 Z2612 113) 119),Z3522⟩,⟨⟨Z352,Z5719,Z352,Z352⟩,(R Z1948 u6 6),(R Z2861 u55 55),Z3829⟩,⟨⟨(R Z1048 u17 17),Z5834,(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2077,Z3050,Z4544⟩,⟨(R u30 (R u25 Z1448 25) 30),(R u109 Z2409 109),(R u119 Z3255 119),Z4901⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5468,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1787,(R u49 Z2688 49),Z3610⟩,⟨⟨(R (R u75 (R Z560 u73 73) 75) u76 76),Z5738,(R (R u75 (R Z560 u73 73) 75) u76 76),(R (R u75 (R Z560 u73 73) 75) u76 76)⟩,(R u119 Z2013 119),Z2892,Z3861⟩,⟨⟨Z1143,Z5881,Z1143,Z1143⟩,Z2223,Z3088,Z4640⟩,⟨Z1556,Z2456,Z3282,(R Z5026 u76 76)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5612,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1820,Z2757,Z3680⟩,⟨⟨(R u16 Z795 16),Z5763,(R u16 Z795 16),(R u16 Z795 16)⟩,Z2040,(R Z2970 u26 26),Z4216⟩,⟨(R u84 Z1220 84),Z2254,(R u109 Z3141 109),Z4833⟩,⟨Z1586,(R u113 Z2506 113),Z3304,Z5259⟩⟩,⟨⟨⟨Z324,Z5666,Z324,Z324⟩,Z1861,(R u119 Z2819 119),Z3761⟩,⟨⟨(R u84 Z1012 84),Z5806,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2059,Z3022,Z4470⟩,⟨(R u25 Z1354 25),(R (R Z2294 u76 76) u106 106),(R (R Z3208 u94 94) u110 110),Z4871⟩,⟨(R u30 (R u16 Z1622 16) 30),(R u49 Z2525 49),Z3337,Z5304⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5403,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,Z1735,(R u113 Z2617 113),Z3555⟩,⟨⟨(R u70 Z382 70),Z5723,(R u70 Z382 70),(R u70 Z382 70)⟩,Z1962,Z2866,Z3845⟩,⟨⟨Z1072,Z5853,Z1072,Z1072⟩,Z2082,Z3055,Z4558⟩,⟨Z1488,(R u109 Z2419 109),Z3266,(R Z4993 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5483,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1796,(R u119 (R u113 Z2719 113) 119),Z3635⟩,⟨⟨(R (R Z589 u10 10) u11 11),Z5745,(R (R Z589 u10 10) u11 11),(R (R Z589 u10 10) u11 11)⟩,Z2021,(R u113 Z2921 113),Z3880⟩,⟨⟨(R u119 Z1168 119),Z5885,(R u119 Z1168 119),(R u119 Z1168 119)⟩,(R u75 Z2231 75),Z3097,Z4694⟩,⟨Z1567,Z2478,Z3287,(R (R Z5038 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5644,(R u70 Z289 70),(R u70 Z289 70)⟩,Z1844,Z2772,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2046,Z2983,Z4270⟩,⟨(R u84 Z1227 84),Z2260,Z3153,Z4851⟩,⟨Z1592,(R u113 Z2510 113),Z3311,Z5263⟩⟩,⟨⟨⟨Z332,Z5675,Z332,Z332⟩,Z1867,(R u119 Z2827 119),Z3767⟩,⟨⟨(R u84 Z1017 84),Z5814,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2063,Z3026,Z4494⟩,⟨(R u75 Z1384 75),(R u109 Z2322 109),Z3217,Z4880⟩,⟨(R (R Z1655 u80 80) u94 94),(R u113 Z2549 113),Z3385,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5443,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1760 u66 66) u106 106),(R u84 Z2667 84),Z3598⟩,⟨⟨(R Z404 u80 80),Z5728,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1971 u110 110),(R u119 Z2870 119),Z3850⟩,⟨⟨(R u30 Z1085 30),Z5864,(R u30 Z1085 30),(R u30 Z1085 30)⟩,Z2150,Z3077,Z4572⟩,⟨(R (R Z1499 u77 77) u89 89),(R u109 Z2423 109),Z3271,(R (R Z5005 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z5499,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1800,Z2737,Z3644⟩,⟨⟨(R u75 Z767 75),Z5753,(R u75 Z767 75),(R u75 Z767 75)⟩,Z2030,(R u113 Z2933 113),Z3888⟩,⟨⟨(R u119 Z1173 119),Z5890,(R u119 Z1173 119),(R u119 Z1173 119)⟩,(R u75 Z2235 75),Z3102,(R Z4745 u76 76)⟩,⟨Z1573,(R (R Z2485 u80 80) u110 110),Z3295,(R Z5042 u76 76)⟩⟩,⟨⟨⟨Z304,Z5657,Z304,Z304⟩,Z1848,Z2781,Z3716⟩,⟨⟨(R u84 Z967 84),Z5782,(R u84 Z967 84),(R u84 Z967 84)⟩,Z2050,Z3005,Z4322⟩,⟨(R (R u25 (R Z1257 u17 17) 25) u26 26),Z2273,(R u30 Z3173 30),Z4855⟩,⟨Z1598,(R u113 Z2514 113),Z3316,Z5272⟩⟩,⟨⟨⟨Z340,Z5708,Z340,Z340⟩,(R u45 Z1873 45),(R u119 Z2834 119),Z3774⟩,⟨⟨(R u84 Z1021 84),Z5824,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2067,Z3033,Z4508⟩,⟨(R u20 Z1414 20),(R u45 Z2331 45),(R u119 Z3239 119),(R Z4885 u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u113 Z2554 113),Z3432,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5451,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1765,(R u84 Z2673 84),Z3604⟩,⟨⟨(R u75 Z556 75),(R Z5734 u106 106),(R u75 Z556 75),(R u75 Z556 75)⟩,(R Z2001 u55 55),(R u119 Z2875 119),Z3855⟩,⟨⟨(R u70 Z1118 70),Z5869,(R u70 Z1118 70),(R u70 Z1118 70)⟩,Z2197,Z3081,Z4618⟩,⟨(R u30 (R Z1524 u14 14) 30),Z2452,Z3275,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5506,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1815,Z2749,Z3651⟩,⟨⟨(R u16 Z783 16),Z5758,(R u16 Z783 16),(R u16 Z783 16)⟩,Z2036,Z2963,Z4030⟩,⟨(R u84 Z1209 84),Z2245,(R u45 Z3121 45),Z4782⟩,⟨Z1578,(R u49 Z2493 49),Z3300,Z5210⟩⟩,⟨⟨⟨Z320,Z5661,Z320,Z320⟩,Z1855,Z2785,Z3738⟩,⟨⟨(R u84 Z1008 84),Z5790,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2055,Z3016,Z4422⟩,⟨(R u90 (R u74 Z1330 74) 90),(R (R Z2290 u76 76) u106 106),Z3189,Z4860⟩,⟨Z1606,(R u113 Z2518 113),Z3325,Z5298⟩⟩,⟨⟨⟨Z346,Z5713,Z346,Z346⟩,Z1920,(R u119 Z2838 119),Z3817⟩,⟨⟨Z1038,Z5829,Z1038,Z1038⟩,Z2072,Z3046,Z4520⟩,⟨(R u90 (R u84 Z1431 84) 90),(R u45 Z2393 45),(R u119 Z3246 119),Z4892⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2575,Z3473,(R Z5366 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486340 ok486340)
