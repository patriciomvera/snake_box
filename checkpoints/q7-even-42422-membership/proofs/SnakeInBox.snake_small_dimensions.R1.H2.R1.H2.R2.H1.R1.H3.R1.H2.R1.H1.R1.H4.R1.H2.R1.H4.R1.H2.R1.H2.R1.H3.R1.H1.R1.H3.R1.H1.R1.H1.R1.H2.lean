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
private def p529996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e47e484d71f3a13a47cd85930b2a183a83cc42d09be114283bc07b00ee01c426b84df055a3e7407284e9080a3e6c1f085930b2a0c74307507591ba1bb40108f99007a01040018001208e20bc27386b10f621ee4044878105723e8c4b8878b057a0b044a48f95142641bc838907380ee00540765071898a135c29c8f9ca0df000c11f8263045641b63878fa0a07323743768317129a271c01e803f000600040e3871b047a1e2418d84e71f2a02244ba8951131240e4082506b8b0a160c7cd8f9f091e113a11ec0570e3608f24cac05704790c5e0108f99007a00fc001800112e6261c044810509ce15f48238fa50b0a412c189c6ef1f35054e3d986bf0233253451e869e822b04540a98003069625344ca811906160c5c18983191f2e3e547c98251038e015c13f8234869700f401f8003000225cc4c38089010e040c08284e704ce0b5416f82d90afa04b67d290471f2d045601f8153000200f40018115010e25d44a88989020a15f408182d512e2252450980211f3204ac0968f9106963e4c02b81171f3a010416f82d91f4a3e5c13f871b0dda411c46e84e70f0220bc3c585ed098a14e2831c6d90de611847cd45ed885a1a94228411781be135c039411582a6045c1a58f930bda3e941338057038e00f401f800300021c6c376823d047209447ca811511ba1e24273808912e625d44a68951138e2624081810505aa40e62be882f0f621ee481c82b8822b054c08a803d007e000c0008f97065a0b6443b81030f12262482cc4e712a225d404445ed807e000483145e98f061e243c588b70e620d241d8434b822e054c0108f99085a00f400180010696021c4b9894d136a08b438790591f410d2e096811702a617a401e803f0006000413382691f2e17b416a8103130e26244a68951136a271c4ba808909ce0d2c7d290698f6e0aea1a5c2d503ea07b400186ed11ba1e2438682b3057608ac3da834b058a04d44e88a7f1335419e0108f9920cb1c3c82d8fa08bdb045c0a9803f000217b4831c2df0f6e040c830c2bb20bf261c619ca87138d17b6134812d022e054c0108f99007e07d40f88003000217b47ca905b1f421c3c122822b186641764dd85ef0205416e21690598d9a415e2708450a0ab25344da89c70456414e34e82baa09710b42be85830b0a3e7c7cd848f08e930ce1348f9704ce04b408b8153007a00fc0fa81f10006000416f8fa50dda23742f68f9511861e24273808912e625d44a68951136a271c4c4822b020a1a742be82b9105e0b043dc8fa29187000c00086b10e1a20bc115857d137604142f7c959131917b67cb8fa511ba3e442f785ed0bd20cd42028135132e26644b789631516279c46183f5186504b6095807b00423e6401d8173025a3e548258f93038e094402b807700e2135c072829f20a31c6c11c504f85b23272825c12d1f2a045c0a9803d007e000c000904b047e098c7d0870f045626d44a68973130e02240438103020a139c133826905aa15f47cb9047209b0b7c7d2504b82e6045c095815300f600847cc803d0076000c000904b010e25cc4a689b5045a1c343878fa10d9a13843ab80790f3e1e84072504b84ce09a47cb812d1f2a045c0a9803d007e000c000904b057a0b3c7d187b50572271c4a68973130e0224081810509ce0b5416f857d1f4a411e37688dd208d412e09580f4a0931bb40b486410c8a411e41786b10f11411654289b2a08726ec045897992b225e2820c8dd0f1140fe02882551f25093e1278f929fef3fdc7c9503d8e7a1aea81dc30d056940e61608fa2a06f1a541868ff2a06b0b84085503385820ae2818c9b5205f2a1c4b9502d906a2022815c2291f253fde008800d1fed40a632a88370b8d409e11d8f92a04b1ac43f55023950e26d2810c00d09c201da80fc2bd203b0c2c15c501b863e22541c05019819205740df50178d2a0c4415c501588223e42809c84d1f494046388879d0ea9403e0a5808892b725744ad500d88c214d4805c9fd150a284a804d00920163d0c4838e96a01724144858e9aa0133d247a089091d31401e00780eea00b2034801ca752003295c5014fff84723e4a7fec3e71f2d3fee388879d0f093fe63f58fa29fef1c5411c46818d023e4220dc85b0d02106c4a14ff59282175c49e4ff385b20aea7f8c9b51fdf2a1c4ff4fed87de220c1a74feb847a3e4a23bc47f09ce15f422a8f9b085e00d423b4fe98dda13e43cf87829fcf00b4215898513fa041422f814b09ce02ea7f2c31b04693f8e16c8f969fc31a0c20c81c08f5b1eb47d04fdf8f721b2c35d4fdd823e007a7edc7151f413f66003810a9faf13d402e8fc50dde0a0438d8fad0ac61e0a7eac30b05753f4e1db89dd12a226240834807900e1a644054fd1885a112c227861f0d9a22ca7e7cfa1113e3e527e6c6d1085a113a7e5c6df09d200ac2304fc9885a11427e3c47f091a127c7cd8f9f08561b7c015857f08c53f1601a842f0a0a1bbc23c4fc38db21b7c7cd8505085e00d423c4fc19f36123c7cf4fbf8d221a5c39b4fbd8d2a1a7439b4fbb8fae3ee615e80f29f6f10b436c86df1f36141401a848f08f13ed63d988350b06201a7d9c0cd0ad53ec63da869e80c3071c190806104753ebe23f848d092a3e647cf85790889118621584609f5b00d427a80b49f5704f4038408f82a202360468007011d3ea636084c70e5d) (q (ReplayFast.packedGroup 6 0x271c4a68987021215f42c185851f3e3e6c847c48f08f541ae208840d080a0bfc37682e50f0241ac61590758d921b5410d4c2b885a41e461586baa0d7070c5808707043530ae7d38f950f721efc7d188af110630aa7f2c13d00423e642168041116e234446e8fa71f4a1edc5058fe50afa160c2c28f9f1f36123c077800f08f53f960108f99007e010400280010212262c4c6895512b2280c53b845f100e3e6c41988371f463e7c2478fcc97f310b48354a0b8db21bbc81b8f9b140616144aa8a7510192746280860e93332a14530496980ae09447f241f58e1a1a8c099814d1f2205547cb80850296099c0108f99007a0104001871b0e223e4c7d081f50622091411589b31292284c16282d505be3e9446e83e71f92104426b90711f4e0fd63c78f9c858b1c6c7c980030e1a0c443888fa1048a08ac4db8951139226d44a689871366252452583350e2e00847cc86a320f21ac4355803f0002042415990690d2a15f415e82c11f4a1dc47d188250fe6210c45841f5826605347c881551f2e02140ab814b04ce04547ca840512d207b416a82df07ce23747d241ed9f2e3e5401f8f91080a282c18e871b1f261c6438b80211f321a8c83c86b1027a00040f6812f03ea1d843b883e7058a25344c381090afa4124819860e858b101435a86b10d4600ec4da89c720de0acc15d9069057a1ed47d281d31f460b9417187f1108a086c06e82ae83eb3e4409e803f17f107b67cb8f95007e00f47c8840514160c7438c87170e2200847cc86a320f21ac4355813d008207d40f88001132e26644cd896f12c6259c54589e713a20fd40f689c7129a261c084857d2066183c82488df0589412631b81baa06710b40748576984f10b422785d703750b1674f8e7b176a1e1c82588c1055a037c38388e30f5d07b60fa81ed05660aec3da82c494170f943b88c2692d31c447d0871b1f261c3435586a3026605347c8813d02aa3e5c0a5826700423e6401f80010616087c1ef83e505aa23743b88fa5209604244c28987131625244a689551496271c501896886971ed48194317885a01bc2284199910a3e52099c13304ce01ec01e803f062e0d2c09e813903323e5c0b382691f26071c02b823900d22d620ccd08d05aa41347c8807b007a00fc001800111ba410482484e707ce02241f58977033225544d1434b862e282c13388c31f2e09a47c981c700ae08e41288f9500423e64216834b05b225344e382b3057641a416087b11f4a3e8c37690598da21aea461c8c321190c5e5058267007e000c00086a30d561ac4386871b0e223e4c7d082691f2e41640a28f95048a08ac4da894d130e0c5c16a8102a0b33e8401e803f000600041a588c3129a040c4e38a4d1312416434a4a0b84ce0c2c83e8f9304d2088c10f8f97141641d4841908d807a00fc0018001020626244c5898d12a225544ac8975140629dc04484e72111282e185907d1f26282c83ac1451f8f0c447ca4a0ba1061c447d086a3061641f47c980211f3200f401f80030002040c4c289871312262c4a4894d12a2255452589c712ea280c04484e712d3267483d830b062225a47ca499d8e223e8435586a3085a1e2c3c388d111ba3e9c7d2878f1f3a135c7e3844c92d321f48468fa30f6a185c2f4c2bd056d04ce1338115007a00fc001800120ea040c4c289871312262c4c68949129a25444aa89591496271c51e8975140629dc04484e70bd20c2c83e8f9304d2088c10f8f9721121c447d086b10d460c2c83e8f93025600847cc83111f2a04cc3db82b7057a25a47d18fcd0fe63f1c43e889b1f3a41ec3c78fa692d310b435f86170e6e41ec2628511089a3f1c7ce461790fa22041bf84071f4d04ce7ca87111f421aac35184e700423e640fc81eb000a3e9446e87870f1641ec43e86170266265c4ce896f12d2291c505908d1f461afc7d887330dca12e427484c8a11b1ac435182cf0fe53ec635f8fb0a11300847cc804120823e9481b904b0f1222dc46888071f4e20cc41b8fa31f3e3f34247849f1f363f2c7ce45e9800200fc83a8103130a2524525803d000626244a889750112139c4c3894d138e099c2f48f9304d23e5c84486a30d561ac438687111f421a560108f99085a41a415982bb1f4a0af434a87b511ba3e8c3c387f30f16114443e908b898a1cba81bc00500021b643778f9b0b0a118a2f4c001007e41d408189851292292c01e8003131225444ba808909ce27744c3894d138e099c0e380570e3608e411f825504a23e847ca908b1f2e41a415d90371f4a1a7437685e8a1171c6c844d069210f3e94820c6ed208141d6095826720ea0e6c7cb9083861641f47c982d500f600847cc803d007e000416f83111f4a3e5437688dd07c20fa41f58407080a41247d38f9100aa420c35186b1105e15f40828985129226840d08fc90cb6421626b8f9ca10700847cc803d007e010400180010f021e243c584e7011225c44a489a114260684838865b210301cc83fc5511f3941f60e3823ca0f710b439a9077898a114283acfe30256099c46143458f661e243c188b711a21e2c7d388331106200c4878691068a1f5a81cc70f0d3d230e16a8317129a271c4da80211f3200f401f803b0006000416f8fa50dda237481c8f9320ea15f4082898912a225d404484e70f121e1c35187110e2e1c644618fa1047e09147ca907700aa) (ReplayFast.packedGroup 6 0x3e440f583d9116e04f40108f99007e00043bc88d111ba237c3be8fa71f4a412c084898d12b229dc4038833106e3e8c7cf8fcd01de123c07485a1183d07ae0f8814d1f22052c08a81eb1f4a230c4ce83e30616282c4a689c720d1282e09880211f3200f401f8041000600044b9898713fe022c084903709ce412a4cec11503e205347c881eb1f4a09fc7c9828504ea04c40108f99007e00ec000840508123e5483a8bf90212261c4a689b506222672461c285027a0bac2f6c2fd01e907ae08a827f1f260a1413a88c303e205347c8814b026200847cc803f00761bb40f585ed06161bb4098803f000226744da89b7129a25444c389c902120aec2be87b1105d26760108f9900062656832822c8bdb0f8c202840908223e5483a831115da30aa0f5c6ed04fe3e4c1428275027a00847cc803d0076000c00083c1079a0b8c83a85ed136626d44db8949129a254452589731392022c273877f0f1607ac16282bb056e0c4415e8f9506fe0df443e823f04c63e84387907a8bdb1bb409e80211f3200f40018001133a1dfc273808b0bda25cc188894d1f2a271c4ca87b5058a3e8c00d82cf01e5267601d80211f3241d409e81eb132f1bb40108f99085a41e435d87b90f7e419401d8003045208b411f83111f2a0df41c082cd04361e6c3d188aa858b10b43d887b50589265600182bb056e0c4415e8f9506fa08fc131906d0451230e0f8814d1f22052c08a81310e1a1a8c09e80211f3200fc001800104fe0a143888f931f42230c7d28bf90212261c4a689b5045208b411f824506163e54202837d07c60bf417548c38e223e8413f8f930e1a1ac4355803f00060004461882f0afa04244c3894d136a08a4116824506163e5420283e291871c447d0827f1f261c6438b8775050a09d40108f990d4641e438686b10d5604f401f803b000600041e083cd05c620040848987129a26d44e38229047e09147ca837d057a0b3c15b87b51f452006216857d206620946138f9f0b023e6c23a847d0e120034007821b0252183c324867110ce0b4407946959f4e196c32c8f9d1f3e135c24f844c8bdb00847cc842d007a01040018001011625cc4ba894d12a226d44e38a010576418c34e87b10f6a08b47d18f930da2071c35d43e9838e26520f8c131007a00fc0018001010e040c4ba815794e6262208ac157022a07b646e904c822b07b409e8157022a0b7c7d2904109ce07c40a59083118507b60ab82d5022a04c403d80211f3200f401f80410076000c0008f91029a021c4b88975129225445098989140204142be81ed1f4a200481b8b951b2e1e042b182ad01c907b621686ed20821e0441784e70f161a94838845083c725744c7415782ae23747d288b7022a42340a68f9100423e6401f804100023f943db84e71416412c084898b131a25544ac8a0314ee42220abc115211a05347c8814b026200847cc842d007a0104001800103c60c2c0f68fa50dda41040ab878109ce07ac7ca878b011625c44b98949129a284c4e39071069617b4162d0591f4507b6020909520d2139c4e38789129a27fc81b4157a082139c8354115822a23747d282df00423e64355811511ba3e943b8904b0ebe04c401f80010212262c4aa8a03133a304208ac7111f4200847cc86a320f21c5c35886ab026200fc0fa814b029a3e4408a82d507ce10142088f951f4e22c44428c12822b1aac35881f5029a055c0a58131022a07b41628f9483db3e443888fa10e363e4c38686b10d561a8c1c38003066a10141f2830b03da08b427389b3136e25244a88a4b13921a520fac131007a00fc0018001010e25d44a889890206041416a857d05be04ce4178fa48263045403d813302aa053404281f51f223e5c0a58267026207c616a80211f3210b416f8fa50dda2374820878107d20f9c0f5830b080a103420881f10d921b343d784d70a96112a0f8cf950f161bb40108f99085a00f402086bb0f621ee47d182c1057227144a48a1320e2113482d87070a961eba098cf911f2e099c0108f99007e00047f281e3061642547d286ed208241ac3c08f950f16426c0f581310d4a1af436686d11f423e8c44487b505820aec4e289c71292253453089870fae0424418857d104907ae09e9090826300847cc90791f2a0c2c7c8813d04ce10b401e804103e207ac35d90970f621ee43df821d00ae08e415d8fa304d6045c12a824d138a0b044e08f9d1f4222cc169894912de1afc4448a1314c2265c3ee8c690a7a1844098509b85c610241f3509981ba0a9c0385097861604f40108f99085a00f402086bb0f621efc15d8331138a18043058055024a252408b801f14261424838846b089942560108f99085a00f401f8041000241a44e289c712922534509898713fe042481b85830b0a1e047cf8f9b0f16123c838844aa0d73f9420283e703c60c6c7c9831d063e0c2c09e80211f3200f4020803b0dda410417282e30f021e2c83586c90d9a1b4436a821b1f423e8c12b80dd0f5201e47d384df088e22044558bc6a0d71bb409e80211f3210b483c906b21271aec848c01b01dd41262be90490b0240cc30784fb89f63e6a835c13d00423e6401e80410f621f0415d89c5139225244a88a13136e41c4837904900ee016430741e380423e64216803f008200ec000907d1f260fa41f282ff080a3e54188906b1f4a0bac83481e103c6))) (q (ReplayFast.packedGroup 6 0x3e4401d8f97029e3e6c01e803f20ba026604c80a916b100ee37681151f1e2a6c01980111f36014c0108f99085a00ec144884d206e139c04d850709fe13e40398075027207c461590a90d761e0438286cd0daa0a9c10d884f0f5d213608a8f8f05121bb47c880211f3200f401f84c509ae133c26f8f9d20ba139c04d8507215a3e7c85590a9109a3e9c345865b16bd42ae85581f0a15b00f402080050002160432b845f214f402c29b505d80423e6426f84cf09c2135c37681151f1e10b401e803f0f121e1c35186b10e2e1e2c82e8f9f089e129485388250b1e162c30790ab8272401a82ec0211f32135c7ce84c5007a00fc02080010b02195c29f8a13142e25244a88985144e04242e682d51062209a5adc8cb11b63e447d38f9d0d16196c55a4a9b80423e6421681151f1e014c7cd803d007e42947d28b5b20ba235446d8f91019204f403984cf09be2a6c00f90a181d23f9e073860e96b73e6c0108f99085a04547c78053214a3e94376803d007e01047f380c9027a01cc03884cf047e3f9400d80e901ce425c28381f107b21aec2238b5aa12f00847cc81151f1e014c01f80030002427405a80b31f2e099c140814b05b2427c7c98103212a089282ec8b7022a3e3c01f8001214a3e9446e88cb1f2e3e9c0a782d9213e0fc408183b1131229cc4ee4fe79f223e6c08a8f8f00423e64216803d007e00ec7f3905d0036039c8528fa50dda4284273850709fe13e40f88c2b0d761b243669097089642a442985d5214e20bc3c081dd05120b9a854c03f008200140008825104e15f416a845f21460422853cf9d109a175c7d387af0cb6032c5af5097885a12d4225505d9f363e447f381151f1e014c0108f99085a007c35484508f3f1e7c7d04fe7822a3e3c0108f99085a131426b84e1099e3e747d09097003603a407390a51f4a1bb485084e70a0e07c41ec86bb0d7a1b447d18fe705023e4c387905c9fcf1bb408a8f8f00a600f401f804100021e043c58539142628544a4894d13fa3f9c52684610afa160434b88251f3e1cbc42688811f4d429601f8041000a000436f858505be042423190a3a002262a850c1151f1e00847cc803f0082001400086ed213a3e5c0a782d90206261c4c5894d12aa271c501909f05761a643d887b508c63e8c2be8581104a211e4238f9ea13f0c2c18a8f93050241f284ec0e701d2014c1449041017605941ec509780423e642708fa109ae3e7426281151f1e014c216803d007e01040009077003e3e4c0e286a90d5e1ad435c870f20ba1e243c084e70f1614e45098a15129225344e289fd1fce2934230857d17f2160434886991f4a3e7c3978733105e209412282d50602211c7ca82b705760b9c7d18145057a0c2c30b505d822a3e3c01f80030002099c1448f97062a053c16c905d045942564da8a87130d423604590899426420e5428970a0ef071c02b801ea0e7099c043506d950a288a835cfa720cf23447cb50658d9a3e8282dcf95057a051407950598d461e02521d04b01e52816502869f12b2290a82bc079209705147ca5037885a1e2435184509fcb04f40774fc7885a1b442284c699f3230ae3518fc8984f015409c812895db1ac43bf41f18d4a1efc3e081f0940310b42678059098515462a880e4932b1c1c2a584b4881325d41faca7314010f6635187170e3207c683c860e822b04547cb815505b207c20fac3e3029604120f6c30b063607ae1a58f94826309541288fa11f2a1afc44482c10fad04560f581ed03d6413408a828504ea07ac16a80211f3200ec37683d9027a04c435290751186209a098c1eb022a09fc7c983d908120c2c1e983bb03ea1ee47d1813100060fd47ca899d139225444db906704590fd60f5811504fe3e4c1ec83f508120c2c1e983bb03ea1ee47d187b100423e6409e86ed026200f40018001132a26cc4da89b7129225344a88a4b12e6272404582b909ce0af43bf878b15da309c7d0870f1825309e09e84e104c641ca609c6bf14152bb6216907695673e9c3d38f9c94171ccc397823f10fa0e124cac13d14161a5600a80ee83eb04f437682d5026200847cc800303ea209c07f8831184e3e7c4ca813d007e010434a4a0b80423e64001822d20de1c3c03b899789c23e82204c3d90dda0454142827503d60b540108f990076265c352907503ea10240a583e2932f07ac16a83f507b21bb408a827f1f2600847cc803f132e0f8c20284111f8e2acc615499780423e6483c83d90dda10b40a5816102b607d43df87c10c1e133c22843f587b204f4376811504fe3e4c0f582d5026200847cc803f0082000c35186b10e1a1c440fa88271f42052c07f883107ea309c1f18f9f061608b434ac9b31292288c2e6864b03750fd60108f99000610142088f951f4e09144428229136625245258fc920f6135c1fa43d98dda045413f8f93050a09d40f582d5026201ec0108f99085a00f401f800300023e440a6808703ea25c44b989750d4a1ac435c87b9129225344a88fa3134226d44e38989020a15f4416899d1f2a051434a83d9061608b438790571f410f6637680211f3210b401d83d907c61dfc4cb8a0a8d2b10b41f584070d2a0682505c64502d201547ee4997885a00e4235844e87b300ec1ec8996933b0c441a54997932e230e18280f487b31c141838935084e086c12e82cd03a507ae08a81f1029a) (q (ReplayFast.packedGroup 6 0x20c416c8f9721de43b44a489c5147602647c9827f20fa25a418581eaa1db1afc16a8a1314c2438c7c8813d082243947c9870f013228fc520895112aa26dc4e590eca1df10bc00790a10a0211f2876c99d1f2a000c7dd80f310fa0af415c830b07020f8411f82670451439602b813104fe08e2871c657017e14fc29b878b09ce1dfa05cc4df099e1bcc05c87b90da2210c3f58825111616542c99049a142183c09c80ee9003043421780010f8e04247c7857d006a11ea05ccfa309c23e8440080b89f6305547cb47c7800204342d9c14d020502e67cf8f9d01723e8c53085b28b7716ec3ee45b388fe3f147c784e11f421afc26f84cf00021ed4870894d130e16c4084810b021a17142de81551f221f6c3ea8f97027a0af4160887d082242fc8728f948b631ed423f8fc51f1e1afc379842f000215f42d885b30b4e11d43ed81030faa140415e82c1029605340aa8f951f223e5c0a284190c2e0c7c18e81f1209102e62708fa11f4602e440084c509c23e843e38f91027a137c26786f30002284c871810b029643a42ca859321d63ec47c750eb80a6032401a850501653ec6000810b029604f40028003217e055405e8f97082206ec325853f0a6e1e2c27380850efe1c3438b871b07b23ec48508f93184e28fc1858951136e08b2874c0010216052c21784c5213a3e3c85f8155017a3e5c20881bb0c9614dc27390dfa00e11f205cc4e11f423e8c05c8801929216d651d89c521bd02e67d184c509c23e843e38f9121c6298409e84df099e1ed48738fa30f6a29843e38f91027a1afc05c85ab0b6a03d415e87da8173284c379857d213a3e3c7d187c71f2204f40008103029605547cb8411036e15f409e86f3085e02f406c80dd0a7e14dc3c584e70efe11f405c86a30d621c5c01b882f05c60f3440050e78d7e000432585ad0b5e16943ea81030fb621f4444814b057a3e5420c81bd21cb01b41c250e389c23e844c3894d21c328f44e390df800a3ec43da870d0e1e0adc15d8f9305820c2c0e38057047643761288f948f8f0004086865721b615f40848985130e25244a68a23138e17242e687cf0f8e0ada86dc6f3000242747c7814d20e6040c50990d9950a261284ec42f006a4272839c0030002053405f81030a6e14fc4c484e70f16254405c897520e5435e000810b029605540dc90d581923e3a869c6190d09434644290cf848a1cda866c7890a8a1e02865c10d0cb21732864c0530e42139425d90070165431e2bc86c3088143163f5883121871edc404502d8f6640b2860c0f5057a1edc15b50bf8002042c0a581551f2e10440db50bd89f21e9c05c50bb80a6099c001828105123e4c7cb870f216e261c4a689b5045208fc81590b9a09601c239dc1c70e961cec11c40b98dda1e1a05bc0b7001a02e285bc001021a053c08250b5861a0d2a859c89f08322502858c70f000608a439990af936642b65428a4aa15712f425d8788a1530004828c2d9021540ae8158245206f0a047c9502b847e09147c98053038e41427e9c001021a195c08289851292284c29b853f09ce1e2c3c34bf597ea20545f14c2b84ce09a43c18b5b8e363e4a515c88111123e9c7ca813f1fc100fe001877f0f0e1c3438d8267205500f632a803b8f1e14d2010c0211f3200ec01e803f091f10b4247844a808301047d044d792b228aa08acfa10d9a1142020c7130d7500fe01e81151f1e00ec01a805300423e64216803f1f8a1414377848d08fa01047cb82890176059461590410b3628043c485f316b5010601d86ef022a3e3c01a80211f3210b4282847d0afa00f47e38fa30f6a00fc00082d9213e4184084403d808200f40108f9909be133c26b842d022a3e3c01d803f16b722dc02980350a0a1bbc23e857d16b6032485280b50166099c144814b1f2e0b647e94b5b8c7e3e7c7ce8f910d0e195c5ad859b0aea2ad400f4b5b8c7e2d6c46a85931fce007a01ec041007a3e7a020c0211f3204547c7803b091e3f1201ed0371f4a00847cc81151f1e00ec16f84d71f3a131401e803f008200042c18109130a261c4a4894d1426271c83490a90cae3e4406490a5806a014c282909f214a02d2854c53f0a6e1e2c27386ef213e1e1c852c2891f2d40de0108f99022a3e3c01d8035211e40da84ec50508f9423e379842d0b22423a84bc9411f4d40de01d86f300423e6426f84d7098a10b408a8f8f00a600d401e803f00820004282847d0afa165481b8f9705b2427c0848985130e25244a689a11426288c4e382b3057a4274064813d00e203cc11f9096a13b3e7c7ce8f910d0e195c0a781a10a7e17341f583f10f1620c482ec9431f4d40de029842d051242743c486b5003d3f9602980c9027a01ca54dcfef14792a6654289fc80773e6c54d800f214a3e9401d88dd119622dc7cb8fa715322d667f28f90953300847cc842d007a00fc020814f07e22d647e38fa3206e3e7c228844b0d9a127c7d08f9d1102196c0d0878f122626945178a98a06f00f401f80010b02196408281a1130a2a144d04b59898a135c2708f9d1f42196c3c781a10a7e268c426ca57143100ee7cd8a9b214a3e9401d800f1fc9026600286bf207100ee7c881151f1e2a6c0108f99007a00fc376803b1f2e053c426809916b240da426c1151f1e2a6c7c8803b1f2e053c01e803f109a2d6604d80ab16b1213608a8f8f1536) (ReplayFast.packedGroup 6 0x3e7432a842f098a444c7c8813d226e0b443f3821b01ba09d42068e71079e06f434286370bfe18043c4871b066139c67cf8f9d1f4e195483e83e51f26058418890d31ce144de3f980f3116221c400d86baa26b221435f90bb058220e43da9133939e1f5c4ae8a6a8173008c7d38f9d1f421e3c7cf8655098a051405c9127873e3e8a889c10d21b50e7e167814501e902e635f80b90b6a20e444087b51292292c5308a950e721f5c48b823f057a0fac1be40239f3a3e7c011839f22263e947cb82e11f3e160c00091271f2a0c3483489c7129a261c85b810b22633e440a5815521d743ac7c75127898a3e7c0028fa50b063e5c17084e11f32121c8938fa3225f225c36582632021444e7cf8023073e3e947ce82df2225056e0ad8f90a25b001426284e11f32121c2bc86c3218e27cc4fb894d12aa289453385c70fb6195c895c2bd223144a6377879d0e221e02893d02d218e29b454289f0a24b29cc4e451138b0644947ca91131f46225c3db8001098a1c5427090691f3227144e3848712922534509898714de042c0848809029604342e188311f22104409e893d036e1e2c05e853ea24b101c44f87b721c240b44048fa310621b2c16787f4a1c31edc537894d138e0adc83482bd061605141bf439f9f4a160c7d090e11f2e0e7c88fd11f1f29448e4bb8a5713bd4486001870f048a08aa88fc2e100022ffe186911720d23e4c4e3894d130e042c0a581551f1e00d4282805d050202ea1cfcfa51f2e160c1cf8fa3059e226c88e84159f261c6c0e38fa51f2e0b840a2825100ae01841c28239083210541408f9102ce0ba4086814f17fd44763db82e100060004387831520d2271c4e4894d12a2261c53789b7021620341d5822c873f1edc1708583000240b45378a77129a25644e38a3d131a41a404c90b702163e4c7c88155073e0e8c1c684191f1e0a046c550ada15a261288dca750e7229464aa8a50a2333e4409e80eca1c33e848708f9521f30b7c88b8f9300ae071c16f85830dde1c6c13f907d0f1208e4185850500de01b48348f8f138e25344c390bf21f1445e001870f048a0c448349115a21a08aa889d02d217644466198a6ea1c30514203858300060b7c8708fa3059e226c1bf838506160c6c11f90691f26272c387822b221f25544dc50e1a05a43845438a6ea21b272453989b6a2171afc5258a611f7a1f5a884c8311f75441e39b87390e1a1c3c3c58f9304fe1e02389c7bf0e2621ea882cf8f220700d4379842f0b2a140c23e51018f82164c81950ff86363e4a87ed0a101e543ee09f8f90a1f31f1c7c850f1862208aa872c22b1f25068620c81a1029e3e4285dc7b505820ada839c23f0e7106861f584191f22043432b81a09fa704fc07a45bb8b761f5a522c94d130e04220f6c78b0c9614fa05cc7b506160c6c15d8f93139e02644ae8a4480471bcc0028f9d1f3e131405c8f99090e008c16a90ed1f4615e486389f113e625244a68971138a28ec50a8a2503da3e8400180010f3a1c443c0877f04ce139c2828f8f21c602447c880ff01ee05542e585c91f2e20c43258411128526be3dc88430d96225c3f5471586160c447c981c700ae1c5412a823a907b015c11c40c19f26071c11c402381723e64379842f1f3a3e7c26280231f461ee442190ed104a16540608fa10d96138c3ce88970e221aec3f6893b127a0714165868708220b9a060c6f30f72210c412857d21da3e640008f9f0e421b040608949130a0424085810d02963e44875813d1f1e055485f8f9700da10440dd867b09ca12f425d90ab03d61dfc1e68f95125e0e02060cf990de61ee442188250afa43b47cf8f9d090e13144d08a1303b63e540608f97107a3e4409e81db0e4226bc7c78053019200d42828fab016a0a6c0ee828104ca082417349af83b63e547cb830d000205540858987129a271c15989a9857a03d241ec10d0cae0fb40a7907303423e3c05e8053006a141485d80b481833e6436087211f3a121c37984c501823e4420881eb09ca186430f893e83d7131425e84bb21561dfc133827f0f163e4c12290b083b70b3c44d87ee81831bcc086865720e63e3c02980350a0a0a2405a80bb017a052c7e94023890e008c37988e30042001400180010af2431c4f889f3129225344b889851352285451285b51f421e7438887810efe099c273850503b63e3c3e3808b01223e4405e80c10296055409e90bf1f2e03e420881bd0c96173c29a883d10761e540fd8a5b14fe26ba05cc6f31f3a3e7c27084cf09be3e8405c82d521da3e8c0f590e51292271451d81ed85b21ed47cb80991f2609fc0f6907ca1cb11fc5308fc51f1e1bcc16a90ed1f46000487c857d0b2a164c87290f11f2228f4086814d129a261c08250f98de60b54217882f0d4a113a876c7b91086209a0f5c4e11f42137c26784c51f4607ac2ca859321da252451d90f185b21ed47cb80991f2609fc83e8325064e183a876c1eb05aa288c53090f11f2243962c9859505aa1bcc21782d91f2e43b43da8827106243e400d80e721420f648728f93013229044aa89cb133a3e5444790f6a1f304f435f8fbb10fa22247ca90f50c1e0f6487bc31f10f543d60ad90f3863a309a878c5950afa1bcc217810d0cae1734418882721db1a9435c87bf03e2113c850805508de007a0f5c2d50de64274417882d1f1e1ac435c87b10f7e)))) (q (q (ReplayFast.packedGroup 6 0x1954217882f0b2a206c869909122a21cf43a387e71fbe449c5a68aeb16aa0b6447a82b11f2e2c5c58383bb0f0142467ca8fa70e223f7c0e38afd16aa3e4c16c88eb06223e5c58b8b07077a2b1407b8ab4905f1ee4379882f05aa3e7c7ce8fa70caa10bc26284e11f32121c848813d22263e42848c71121223f7a7dcc6cb1f3e3e747d38655114a0b3c7dc8fa50b0620dc16f915522b63dac7c28f830fda38cc8ab88b911d61ab4358859b1f2e3ac431e83c10f11456e7cf8fb91f4a3e9c16f9155059e22947ce865522b63e64243814504c60e0c1c2830710ca08143848e0507720bb28adcfa505be3e7c1678fcd01ea124409f88651f220c048acc10d1841455e3de87f2a2ab0b3c30c8fd30d1d454e7d38f6f1c4e3db447383011ed21c144324fb9859e229436587b90fe521867cf8f9d00463e9c32a8fa310723ee47d2858310ba21848a985f10be618642cd8f6aa2a73e8c7d38f95110621747cf88391f3a19548a991550bfe18d44578f82a2ab3e8c7d38f95110621747cf88391f3a1954869859b1f06181445751539f463e9c7ca88831f3e20e47ce86551ed63ddc34285ff115d21867dc8fa505be008c7dc885d1f3e3e942c18fa71f4620e404c8f9d0caa00048168a7712b22634084810b021a052c7c8813f10c2453c2cd863503763e1420288b91f2d453e07480ee90c33e7c7ce8fa70caa38ac7bc8f6b1172186434286371f2e1bbc388877f0f1210143a58747079a0e0242ec85d042e21827dcc0230132453c7dc515196a61c4435d514f898a3e7c7ce80051f4e19547d18839229b413489dc4e11f3141362438579218e27cc4a68a250b8e03f42e7503d9042206c5a8903d1f053ee67d180231f4e3ee47ca888301323e747cf8fa71f4620e400284c509c23e6436187b522913ee601180991f723e72820c31f112a1c4a7dcc6f31f3e3e9c7d188390caa001426284e109a2138c0a282631f32121c2bc86c3218e27c44f989f7129225344aa89c5144a299c2e385cf0afa04347c890411f7220bc82688249f731bcc3d887bf0fb643bc7dc504d8602219c10282e6a0831bcc202901b0f6a43bc7dc82b68133008c04c82d5209a0b7c7d2839f07cf0b647cb8fa71f423e5444286f30f7220bc2ca90d3104e21147ce8f9f0caa44ec7d38fa11f2a221437987b9104e211441785930b2a10bc7e686d109be119c1f388b110e241021f3cfa71f3a3e843c78f7f16a61ebc35d827505560f641f3812307c1452e0598f8ea09b02647f18023013241347d38fa11f463e7c41c8f9d0f1e195426286f322963e5444086bf0f6a0b043eb8a6114c629944a4894d12a2271454b8a4f0696245c19c9106a2973e9c7d08fa311023e7c41c86bf000a3e7426287b521be3e648a4c4870af2431c3ea914793ee295c53350df828a1bcc7d38fa11f4622047cf88391f3a195421784df21be165486991470f7e20444558f82a28f3e9c7d08fa311020b547ce878f1f3e19544139147169a3dfc455887310e239b435d82b10e02378c1638866a28f1c143d7820f10cd437e3798fa71f423e8c44082d51f3a3e7c32a842f105e1efc45580b90d0a202e31b90de81733db407e8c548133008c7d38f9d1f421e3c7cf8655000202647cb80b91f4a160c41b88b9101629b45378a77129225344ac8a95138e263448a810b071a41a205cc099004639c405c5141856641b689e8a4a9ce31bcc7cb8fa11f3e3e747d38655085e0e7c7ca888507de4504738859521a641b430f91390d8e452a836cf971f4e3e541f78fa1110a3e743c784e50c1222c48368f7f1d660b2c155841ea28b00c425b51419f2a1ee43798fa11f3e3e747d38655085e131436891410b2a434c8a65141910a1bcc3c78655085e20944188917152e25345269141048a44d67c981c70e361aea893c7b90fca4512836cfa71f3a3e843c79149097a42ac8a382a10d8e1eba738c7b90de620bc4128849108a0b9c2dac42f0406078425b847a8173008c7d38fa11f3e3e8c05c91351f2902e641c8fa1028a220435f85b50f6a252453089a90fad02660118fa71f3e02e47d28e7101323e52738c8370b063e747d0878f0caa22143db880914da29bc4a4894d152a271c48b82b7066e41a204cc4c51f3e3e9c7ce86551f421e3c7d285830132449a1a1cf9f1f4e3e9441b8ee71c4e3da47b58707060221920f5d06d1309026641b87b3205a1afc4408a6d14de25244a68a4b14c22a5451e87390e5e1f5c48b8099047e1c341a18f931f2a071c18d827f046d02e67cf8f9d00463e9c7d080b91f2a44d47d186f30caa10bc738859521a645340f5861f1162182427241eb9f423e643608f9f1f3a121c7d388850f1e19548a48ef50e0e07aa8a6c7b91f4e3e847ca888509be1b448a588b110e221cc35d81c7160e0c447c950418efe410413a87aea2971ee471a881b0fd545267188f7f1f02206c4728f7ca28f1ee43f691458d76206c57e5143859e051426784df0da21fcc07988932141450639c869320f544fe35d801108f944f64a489c49ce31bcc0118fa71f423e7c05c8f95110a44d47d187b9104a2114738913b9f321b040f5d13903d6139289ccf9f1f3a3e642438fa71f421e3c32a86190c3e3bd47bf84b704221eba89bc10d18a539c67cf8fa71f423e5489a8fa31f9a124c23f86d109be1bcc3dc882f05ca20944228849110a) (q (ReplayFast.packedGroup 6 0x3e741618f9704623e544448651149620f44a485ad0b86261408446519112195c7c8864b00060004262872f0e6e14cc28d902b027a3e3c0aa808912e225d44a4895114c2262487390d684633e7432b8f910c963e8436c86990d2e1a447cd80030002131409f8419131e20bc11883ff10fa187c447883d0e5e1e2c299877f0f0212ec280850504ce42847c78fbb02aa021c8418a6087ff1a6434b869112820dfc3c5830b1416292c4a489c51fe508c62628fa11f3a195c7c88419131e0cd4328864b11c61a6434b869100420014118887d229220f439787370f1a1e4428d81c9004a257c4b0896512de258c4b38a4713ce266c372813503d2075c1ff8c610eea31c2417c2bd121908c61c2837f122a08c47c942c39f3a195c7c88fa10d2e1a442628411131e0b0c7ca8889107a1cdc11f82451f26071c38d882e858713147d08f9d0cae3e44208898f0c961fdc36c86990d2e1a44002813f121a0b0c15e89bd10fa187c44791491f32440441e872f0e6e1e2c11f837d0efe0c7425d89d0907b1a6434880011496293c4a48951130a299441e49bd86fe245487f498f8c961a5c3488001106216b42e18943127e04243c5887d131e1cbc4ae8a548587243415e82c3057e26f241ec83d0fa926f619a8f9d0cae3e4420883870ca2193432588e31f421a643488021000a131438d8f93122a21f48a4802512be25844b2896f12c6259c54589e7133623041fc813518f524564a0878b0bd1243634c869100020adc4e289c71292253453089870fb620f62dc85a5021117a634b869100060e141bf8a0b047e0c2c52a822b12ba26f2011c0011f3a3e7c01188b70bd23e9c32a883d121a24547d28583106e0b7c4038a6f14ee25344ac89c7131a04240868f91066e3e5c860813f2079430616f90c0866f29bc4a689c714da252454a88b70f6e41a415b91391f2a0cdc19f8910a273229420290e0922b20f448680230bd242447cf8f9d1f4e195421786f30fd7026416c873d91ba3e5a04cc7b91f4e245488e8f950e7a3e5c1f787111fbe071457e8099162d1cf63dc8915223a3e5439e8fdf038e2bf47c983d106222c1a39ec6cb0e7a1faa88ec6cb114a0b3c3f649159062444c3888fde921b008c2f490911f3e3e747d38655116e00047d0878f223a3e942c1883705be201c5368a771292256454a898d121a24540858109110a0fac0a5810d10c33e544308f90a23b20f401185e9047323747cb82d91f4e3e747d0878f21223e7c32a88b7098a0e7c7ca888507de244c54a8a97129225344e28a4d223e447435186a90d7a1b44363872f0e7244e4272870f047e182402c8f93116208e43b68f7ea23f0af418682b2a23b1ee4379842f223a20c43f8511d9f4e3e747d0878f22261aec3af911d1c6120f601185e921223e7c7ce8fa70caa00147d18839107a356c88f8fa510ba160c7b5863f0b361814470511f9f2e20e432a88b7223e3e5444183ef12222a544a489c5216944b624390c6a23f3e5c16c86f3107219542178005098a234c88987110d761af43668f99090e15e446a88db218e1344271814513ee42844aa8a6701da0af43da87daa23b205c7be511396a2205c57e4d5b9f3e3e9c7d1883921223e7432a88b7098a3e843c786bf1102243454b894d149a1cbc39c869d0e1a1c3c11f91491f263e640e380570472137c11d876d10ee22ac7bf483d9f3e17a47d38fa31072008c8488f9d0caa22dc41e8d5b1f4a21742c187b31ed618fc2cd80e92259424631c90d29ab7237401148d3901e207c719483d9f3e3e9c7d188391f3a19542628fa10f1e1afc440890d152e2534526872f0e721c34387823f1f26071c417c27f107917a601188b71f3e17a441786cb112e234c7cb88cb1f4a160c16f8d5b207b3e543db830d101a44447f94d5b859e0b7c2c188970f6e20345378263028a25341c189c7061641a2469c8b700023e7c46688d31f4a160c16f87b71ab620347ca8a6f14ee25344ac89c7131a41a415b8109067e0cdc0868f9108223aac81e859a905f17a40118f9f105e3e747d08fa50b0623447cb88b7223e226c16f85830f6e44744068f9314da43840a2805704a2252403889a1017a06826adc40711361edc870880c933f187c3f545e9905e3e9416f8fa3105e3e943d98023116e3e7c2c18835100629dc4ac898d14de25344e380010bd2042a4b6c41910c304fc0dd46ef92da267a2f4c6ef119e23447cb81551f1e42742cd80e90bd203c2417c8cb0045026617f82e680473e747cf80231f4e026443086cb1f723e541dd8fa50b0620dc16f882f212218dc31a8711222638ac7bc88b91f2e1bbc3bf87890e961d1c1e68d5b1eee0d047355113885e1bbc23e90c5001e1f8407850c5885e44fa848cf9f1f4e3e9441b86cb0caa1c448a88f9f1f4e3e9441b842f222610bc84890c4a2a31ec44048a6f129a271c893c71520d142460e28afd06020baa417cf9f1f4e3e9441b86cb1f3a195421790d3105e166c07487bd207a1cf4848911396a2431637786baa1231f9c078503d8f7a455c86282bd14de25343db89c7056d20be7cf8fa71f4a20dc365842f1ed6389c5a0915306021cf43ef88650dd61aea1ddc6cb1f3e3e747d38655085e1bcc3dc83bb104e20942ca90d3105e21f439e8747207a3f7c5a688ed16a920be3dc86cb0fd50eee3dc86f31f721b2c7cf8f9d1f4e) (ReplayFast.packedGroup 6 0x250449f878b10621cbc3eb8a4f04a329cc53241c99f3e3e44086865718a904fe01f82d51f463e6c01186d905b23e5c0e48619027e223c495892f105a165463d868683b3133c7cc413f8c323e7c01182d505b23e5c19184071f421b6434c8691000a3e7426281d90bfa1a1c09f84cf1f32121c82690c7106227c449e89490f1627144e8901f04a108c64ae897a83b318640a281d90ce20b0c63841d98c3210bc3438595101507267cf8f9b00463e8c01f82d91f2e0c8c20380051f3a13140e4813f03b2187c447823118e2133c7cc8487209a431c41889f30382250c4a680bd0f16285429f41d985b23e5c1918407000a3e74262893f1062413418d41c99f3e3e6c0118fa3007e0b647cb83231f2204342d881c9099e3e8c7cf8f990af2311a0e4c88f0c3e21f40868fa11f3a131427282d505b23e5c16b81d90fee1b6434c86970d223e6c01085e90e5e1cdc3c6879103921b940fd8a47151a26aa2f4c1452202292c527894912a2261453285e9105a43bc88445e9800215f42ca81052142183c0a590f28b633e7c01182d505b23e5c1918407000a3e74262893f106241347cc9101099e137c20389410f163e8434884c5028a094418f831d0c1e1654280904707a61922128c38107c208fc128826721623e4a191c4070db23e7432586571f220c8c3c589410c3e223c4f3823118e10c8e7ce86571f22192c7d086970d220014262832310fa187c447872f149e25444fa912d1f32440411885b086473e7432b8f91027e192c2038fa1000a13144e8893f057a20c4190831b9f32133c26f831a86431a6434884870af2431c8a387da86371394880823106360b0e3df871721ed08c62ca81610a02192201fcfa31f423e6c0118f9f007e3e540f3c8890d321a4400082c12176258c4e289c71292253453089870fba16fc2d4810883af25544bb403f9f3e3e6c01182311f421b6434c86970d2213141618619107a04fc338803f1f2e075c43e888f125e279c27290a12202183c02a832103ce01c44e2823f1292292c39b4321827e06ac613836501d9079e307805500e23fcc128880083af3e6c118803f1f2e1064338813f0c321fdc7d086d90d321a5c0018f9d03ae1e2c49e883113ce139488081e706163fcc4e48951136e091c7c9906f04560e14395898e848f0c8c190860e83cf0dfc1c082bd04a23e4c15b83151396443c83741d7883204fc0b983350d321a5c3488005098a17a415e82b7138a27244a4895113e2292c4db912d0e5e1ccc443823f07020c2c0e486970042000c01281d712ca24cc4b3899b137e04d463a8fe71921075e0e486970042000c012895f12ca25bc4b38a47133626fc09a8c7710761b940f381d7048d31de0e4800318ee324c7f3c293072e091e11682468bd30e142f482511f2500fe33886190db200fc447892f18f7279c638c4e522020c6a4f3c4bd09761dfa2d8c4cf0637428487a860e807f101c09f8fa10db21a6434b8691000a000c7ce84c513ce1e2c49e883118c20af415b8963138a271c4e4872b129225344a889f1142629844c389b7225a1f6c01f8f9909ce12ec2828f8f0b620e04185831b21c916c60018001098a01b409890bf1f2616c42d582290a6e01fc0814c618d321a5c001838506fe08fc185831b057644547c949e78d321a5c3488005098a274415e82b7138a25244f88a4b225a1ccc7cc823f22020e0418f831d099e183a4e8c37f0bd243fa41ec42f1f3a3e7c7c88687021a165431b847508fe436a161cfa100463e747cf84c505863e5c0a285a7107a10641b98f910f8e26144a489a1034202f405f89999f1e014c038483d898a3e747d08f97028a169c43e86510f8e3e440e080bd107a1e2c4a1883101ea263e15e8962917b05547c7483d8db21a6434b8691085e00043978a4d149e25344a88a1514ca14fc29d847f09ce11d423c857d001e04242e28fba8ca31a6434b8691130a25245258a610e5e1e2c4a188310fae0af432845a78d32169c20c8f910f8e26144c38949129a26844e381a1017a02fc7c7805300e2094415d8801862a3e4a2d3c6990d2200044a0893f07fe1e2c41882bd056e27144e38949129a284c53089870fb61f1c7c881c1017a14fc2de85a702111f1e000810d029e040a161cfa100461a6434b86911f3a3e7c2628407058621f430f888f028a20f441889430f161cbc5258949138a0adc15d82bd06160df47d084c51f3a1f1c7c8806d03811f1e34c86970d221cbc5258949138a0aec4c288010f8e02f48528f8e907b1b6434c86970d22258c15e883c90031b6434b86910e5e292c5268949129a261450a880108fe14fa41ec4c5000a45247cc91010c4e1e2c41e88bc92c71a643488915a2660ada486c999138922f626291071496293c4a489511366299401f8fbb097614047f3483da20208fc1be830b063a0aec4e2894914c2133c7dd860f0b2a43ba328c6990d2e1a444c289871292253452589c70e6e0aec11f830b06f9189e3978a4b129227142d6c9a9056d0b0e7d080231f3a3e7c0a2840712821e2c1c3833511c61fdc34c86970d22008400284c5137a0af415b89c5138e25244a689f11496261c896872f0e663e6443f823f039244041c0831b063e0c747c98241004a137c267895f12c2183c4b789630c4e440c54589e71f1e22f43e383fb1d6908c63fb8fa10d321a5c3488f9b0002))) (q (ReplayFast.packedGroup 6 0xafe7cf8f9d0046066404c8f95000a3e9c32a86d9085e0eec84887ea800b1b2c7cf81c90db21a5c3488897135e3e942c182df20220afc45b88d11f2e08fc2c180050006000426284e104aa3e647c9830f045626cc4da8949129a27c44c38a6f088204242df8806857f08fc3ce871100061314894877f04ce1414037825500da3e3c7c98229136626d44a4894d1426261c87190bf1f2102667cf8f9d0332072401186d9085e0b3c8978fa71f72195445b909101323e942c182df106e201c53689491446432c7e98f9081330b3c452809905b2098c0a28f97070a0efc1c142818ae61aea11cc08b039725cc4a689b5045106667d180230d321a440028f9d1f3e13140cc8fa71072072c7ca8883229244ea0e5cf9f1f4606647d388391f3a195400284c5229a3e7c7d181991f4e3e7401188390d321a4400284c509c2098c0a28f99090e431c190914913e20af443e8949070627147ea41999f3e06647ca80051f3a13142708f99090e431c4f88715129227141a541998332008c34c8f9d1f3e227c16c8f97080e001426284e104c605147cc83850702121c86382bd061627ec05982b883333e747cf81991f2a001426284e11f32121c86389fb016642ea0ccc0230d323e747cf81cb1f2e227c00284c509c23e6424390c713e225244c287c71f2210640cc41cb913e008c34c8f9d1f3e101c0ccc005098a138413181451f320e1424390c7057a27ec15b80b392ba273a01fcf9b00461a5c3488f9d1f3e13147d0803f039202cc45b82391f4a160c16f81cb1f4e424432a878f106e0d0c403863f0b3629b42f986030f7a25242728a4b2286066439741cb84723e9416f8f9f0b0602cc7d0800111a23e5c0e58bff1f29072e01182391f4a02cc46882df1f3e1a6444d81ca847302cc11c88cb01673e7c7ce81c91f42008c34b8691000213141cf8f9505023e9c32a878f110a1cbc5258a4d129225344c28a15007a14fc27380bd057e3e942c182df0216052c0408f8f006a014c05942bf8502008c1cf82bf05aa0f9a15fce71098a3e747d08fa70f1e1a5c3488f95110a1cbc5258949138a1a6415d830b06223e4c13f907c85030e7c7ca8fa100461b640008f9f057e3e942c182df05863e5c186911720d23e4c4e3871b129a261c08581551f1e1414140878885870afc7d28f9f073e3e5487c8fa0857f0e7c7ca8fa1057e3e5c3dc80230db2210c41290ed05aa1a647cf857d00020c3415d89c7139225344a88987136e1f1c08591211f22052c0aa8f93027a3e3c02e90d7006a032430c80b32192119c7e642bf9f3e000401186d921da0b543dc8843104a15f426282c3021204347c8813d057d0b0e34c8985130e25244a68a4b138e0c6c15b833f05750afe01186d921da1ee442188250afa0b547cf8f9d03921a6400084c501ea0af415b89c5138e25244a68a131496261c18d8109021621f4086814b1f2210440db893f127a02f40f641f58f1614fa0f3c5c713e62a1c51241cb9f2e3e942c182bf20be0b0a0e4c47f090e3f347cc41a18da21fca09fc4071f2d00fe7d08f9b004600147cf8fa3007e356c09f8f9503ce06847d282e120cd06864668fe2827f00146ad88b71f463e7c0d08fa50b0620d416f880714ee25644c6813f1236249c87041a1800a232c6ad403f9f463e847cd80231f3e00fc7d281a11f2a0b7c0f341a19f463e947d080230d321a5c3488f9d098a0b7c0d08fa70f1e22040a2862683433e8c7cf8fa5106a3e840118f9d098a07247cb81a10c32188430f81f483433e5c0118fa51f3e20d42c186d9085e06840e585fd0c0612ec4f3859b126611f4715803705dd072e7ce8f97028a3e942c18fa10d3213142728435057e261c4a689c7039621f4161cf971f4a0adc83482bd062a105215fd0b7226242a20d0c0231f4a3e7c41a85831f423e74262813f130a252453089a10d321a440a281f510fa19447dd83730342005405e807083eb169c32b882f1f2210641ff41c99f42008c26282bf03ea186431081c8857f1b6421785fd0c0612ec4f3859b0f4611f423a84cf228907d60118fa51f463e7c7d08f9d098a139421a8145039207d40e5c6db0dc220d434c86970d2200844b1862703960afc3c8802503f6258454489ac83eb21f42038fa51f3e20d42c186d90d321a440008c61057a0adc4e289c7129225345098a61130e1f6c08485bd021a03bc7c880e90ce2166c87441c9880e3e947cf85831f4604fc328887d137a250449f82c70f46218a09fc0010212042c086814b12da3e4201fcfa31f423e6c01186990d2e1a447ce8f9f098a00fc7d3878f107222043978a4f12a229943eb813f05823e5209fc4c51f3e3e740028fa31f423e9c44080230d321a4441c91490d2e1e3c7cc814521be189a01fcfa31f3600fc09f8f95039218647d082d5004613147f188891f3e0c6c0fa841112620b0a18dc6d90d2e1a4439787370f1609147c9827f0e361e020fac2c10d321a440008a4b149e25244a88985138a29941a587dd0fae0c2c2df85a903e90b0e7cf8f910d0e0434881863b1f1e053460341c985aa3f8c7d080231f3a1314161861f03910b0e7d18fa11f2a222401186d90d321a5c3488f9d098a0b040e488b30f7e21c4439882710621f5c5308a65129225444e28a4f133a1cdc7c9823f038e015c11d41c99f463e5416088890d321a5c34881c90822) (q (ReplayFast.packedGroup 6 0x3e3a11ac2351f2508de11b8f92937f3fdc7d045b38b663e9223dc47b1f35208e4118fa4904320847d2481390263e9240bc8171f49207e40f8fa485d31fdc1c382e887b70f6c7cb42eb8fee0baa177c3870fee0bba1dcc3b91f2d0f461e88f9685c73e941718f96879f0f3c7cb42e59f4a0b947cb43d787ae3e5a1e6c3cd1f2d0f061e08f96927b24f47d349bd9f363f147c740c7818e3e3a4d7cf911f1e40647cb415d9f2e3e440ae8f8e89fb3e6c27e8f8e85133e5c1448f8e89f33e3c27c8f9c806700cc7c7402f805e3e3a01acf8f006a3e6a176c3870fee0bb2173c38705cd103e7d3840f1f2d10367c8840d1f2d105e7ca84171f2109de13b8f8e81a73e440698f8e88073e542018f9684eb09d47cb426f9f2e09bc7c947ab8f563e7206ec0dd1f21038e7c880e31f39035e7ce80d71f1d032e0658f8e81c303847ce42739f2e09cc7c749ad9f4240847cc493f927e3e9a3f6c7ed1f451fce3f98fa28feb1fd47d147ef8fde3e8a4d5cfa720223e821c0c3811f290dfe1bf8f948eab1d547d0475b8eb63e823a4c7491f411d463a88fa08e971d2c7d0422f845e3e4a127c24f1f41095e12b8f9484933e4c1248f9484bf3e5412f8fa084b33e8412c8f948497092c7c9425b84b63e8212ec25d1f2909861308fa084c7098c7d042658e420cd410e82648fc71f8c7d142d38f8a0cd4169436586ca3e521bbc3771f290de61bc8f9486df0dbc7ca436386c63e52167cfa3059e3e52163c2c71f290b361668f9486db0db47ca436186c23e520b0cf9702c23e420adc15b1f2d104e7c884131f2904f609e8f90933b43547c841a383463e424cbd0fb1f2919e67ce86791f211a0e7d38f910d063e7233fcf911f3a19fc7cf40d59f223e3c06a8f9c8bb7176c7cf498f9f2a3e9c7ce8fe11f21218e2d187c50fee218a25ac5a30a16114c25a44b188a610d428584b08daf1f1439084350dad12ce2d18453086a12ca256c5a30a1610d422984ac896f168c21a850b096d11d623a8f9a931b3e647e68fa28bb317647cf4977866a3e643e28fd08adb15b47ce45e18bc23e7a2eec5dd1f3d112e2258f98889f113c7cc46e98dd23e92376c6ed1f4913c62788f9a8dd71bac7cd47b99f461ee47d2473d8e7a3e92423cfa3108e3e922c8cf9b0b223e7a20dcf911f4e106c7cf47538ea63e82313c6271f411d5e3ab8fa08ad715ac7ce496f9f1e3ecc7ce45698ad23e724b3cfab1f211cfe39f8fa08a8b15147ce45438a863e722a3c5471f3915062a08f9c8ab7156c7ce45598ab23e722aec55d1f39137e26f8f9889bb3e6426e8fa089a73e642698f9c89ab3e647ce84d51f411d0e3a18fa089c7138c7d0474f8e9e3e823a6c74d1f41155e2ab8f9c89a313447d044cd899a3e72272c721086a142c27244db9f42136c7ce4965932e3e62223c4471f31258e8428f988aab15547ce45538aa63e7201cc07b08a600e2257c5a308a6142c21a84ae80c33e540308f9284a73e847ca82531f2525867ca90ff1f2d1c7638e8f9284fb3e5c13e8f9292bf43747c942559f2609547d0427f9f2e09fc7c9424d849a3e4a4aecfdb1f2525667cd8f931f1e3f5c7ce423384663e4a02ecf8f00ba3e4a0e3c1c71f2525568328f988da33e8c3688f9892a33e3c7cc8fb71f3d10b62168f98929b3e847c78fa51fd23e7246bc56f0ad611fc24a84e711ae3e6a4a4c4e709e63e6c36f858508c902c60588f8e91bb24343ee45918b223e92413c63d0b422374413494387b62384306816c928323cc4768f230e5a357a49dc93b1f4d235e214844508c22a644f848d192ba281a2efc5df1f3d22f605e808c913f0534082483d84ce09fc7d8808c8077131c01d483b8e861eba417d0ed1f490e161c28f94905b1c3c868482b904e3e921dfc3bf1f2d20a602880830451209628d850f1d95202e4128fa4900320ac7d247eb8dbe11823e3c4b309e612da3d3c70f044d11f623e8f9a8f231edc34f475d8d461a8445c85b18b623e9a1e9c3d31f2d0e0e1c18f948eb33e9446b8f96828b051403b471b8e061c1c3ab46cd885e190c31f8474889b1b3422646f38692098e1318f94889311247cc46518dfa1c1c3c046278eba1a8c3ac43f9802a01c20f7c3f903de0fea2d3c5810b4e3e6a2f4c6ab0d6220922d9c8290d5a20b22d8c7a70efd169e217857d0b0611f4278c6f31f49104621584e708be00ac27c8f8e8193052c09e81bb0372104406488bd1f2d138625d86430c1d133e2fb85f10dda2382265c42d099613c42614477841a084c13244158416084413244078ec21d9c35d43bb8bae0eea1ffc3ff1e52242479043ff920e242c79143e7877a3e2c47b8f7c877b24244788f8087771524342439f81f203dc70f433786160c4411dcf93038e08ea191c34f0643271454289d2863700a42d942c38d2a01da13ec27d1f1d0afe151842683330ef47cb409988ee3e3a01fc2a9084d008e8128752800b3e6c7ce8f9f004600fc0cc81c901323e540028fa70caa0afc7d2858305be20dc16188b7100e29b45378949129a288c4e390cb20d23e4418683371f2d0b0e01186d903320afc7d28f9f1f3a02647ca80051f4e20dc16f858309c2134427191270e223e7c7ce86cb039210bc00089c5138e25244a68a23130e432c0858f91029604f4077800f00361aec3dd90a121de140431a877f08f206e43cd80d9096d) (ReplayFast.packedGroup 6 0x3e5a433cfa11f2e406c7ca405f80be3e3a02dc05b1f1d0c9e7c983271f2d0c967cb83251f250c767cb831d1f290c7e7cb831f1f2902a60548f8e87bb0f747cb40a381463e3a053c0a71f1d162e7cf858b1f49207640e8fa4902b20547d245a188a61fdc2d045d38ba63e7a2e8c5d11f3d165e2d184530fee165a2cdc7f70b46166a2ccc5a308a616622c4cf9b0b123e7a2cfc5a308a61fdc2cf45939f36164c7d243e187c23e5a3e2c5a30f8a238c433485f91c61fdc3e2885e90cb238c3fb85a310c9247e48f8fa6925724ac7d3493392663e9a40cc8191f49206e40d8fa490bb168c3e287f711c62172408c8111f49203e4078fa48baf175c7cf45d58baa3e7a3ddc7bb1f451ef63de8fa28fcf1f9c7d147e18fc23e8a42dcfa710b63e7a429cf9f10a63e92427cfa5109e3e9a165c2cb1f450b267ca82c91f45215e7d188571f4d21267d288491f4521667d188591f3d0b461688fa285170e1c03d821d051504de09b8f9086cf0d9c7ca41439f2a050c7c8414182823e420a4c1491f2904ee09d8f94923324647d3492f925e3e9a447cf95111e3e9a446cfa7111a3e82457c8e30f8a0cd445748939f2a224c7d1488b9f4e222c7d148919f4622447d048a39f42228c7d147df8fbe3e8a1b5c36b1f29226e7ca8fa711363e8a453cfa3114e3e52454cf9511523e821bdc37b1f2922967ca8fa1114a3e8a44acf95112a3e821b4c3691f290df61be8f948fe31fc47d1416d82e601ec1c3816c82cf05cc03d838702cd09ee13d8f92850f0a1c7c74285850a3e5a428cf9f10a23e92422cfa3108a3e9224bcf9b092e3e72248cf9909223e6a2a4c5491f3915862b08f9c894f3e7c2538f9889573e7c2558f9c89373e6c24d8f9e89533e7c2548f9c894b3e7c2528f988abf157c7ce44a39f3a128c7cc4c7b9f423e8c7ef8fa48f831f047d247bf8f7e3e923cdc79b1f411d1e3a38fa08f5f238c28587210f5d152e2a58f9c8f4b1e947ce47e58fca3e8a3f4c7e91f451d063a08fa08d8f1b1c7d146d38da63e8a365cfa30d963e823a2c7451f411b163628fa08d9f1b3c7d046d58daa3e62364c6c91f3131de7e48f9888a311447cc44d989b23e7202bc0571f25014e0298f8e8f531ea47d347a18f423e82138c2711f2531d681b8f8e89df13bc7ce479f8f3e3e72236c46d1f3511be2378f9a8deb1bd47cd44939f32124c7cd449d9f3e12747cd44999f3a12647cd4c719f363ebc7ce4c619f823e62246cf991f3a12347cd4037806e3e6a018c0311f3511e623c8f9a892b3e6c7cf84951f3910be2178f9a8663087419a83308657087419a83870655311e7e18f8e84f33e4c13c8f9685073e5c1418f8e89433e642508f9c893f3e7c7ce849f1f31309e7cd8f8f1f5a3e72455c8e30e421f1445548ad91c60cd43e2872111591c463888fa08e3f1c7c7c9442791c60cd40b9842687870f0c7cb437386e63e521adc35b1f2910964718173070e109249ac9351f4d24de49b8fa686e30dc47ca435986b23e521e5c3cb1f2d107e4718387066a107a0d2c1a51f2106b60d68f90878b0f147cb440b9f2e102c7d344019f2a10047cb4927924e3e9a490c9211f4d0d7e1af8f94883b05cc1c38335083910864718173070e0cd4210442391c60e1c19a817308450dd61ba8f94836706cc7c844059f2a3e442028f96836b06d47c8435d86ba3e52492c9251f4d0f1e1e38f96927324e47d3493192623e9a496c92d1f4d0f261e48f96837706ec7c841bf837e3e420dec1bd1f2107060e08f90837306e47c8456f8ade3e722b2c5651f39159e2b38f9c928b25147d348cb9f4e232c7d248a19f4e22847ca489d9f4222747d347a38f463e9a48ec91d1f4d1a067d386811f3d24a64948fa688333e9c7c884191f29210e7d38fa510863e8a44bcfa71f42225c7d148559f4e3e7c42a8fa291333e9c44c8fa290973e9c4258fa4919b3e5c7d388cd1f49301e7d390131f3d1e767d3879d1f412ffe7d390151f2d04fe7d3813f1f292a267e78fa68f5b3e9c3d68f9c8cfb3e9c7cf867d1f390f7e1ef8f96817702ec7c746719f4e19c47c8458f9f4a163c7cf45959f3616547d248cf919e3e9a46dc8db1f49237e46f8f9682cb3e5c0b28f8e8cdf3e443378f9c8cd73e7c3358f9082bf3e440af8f8e8b1b3e6c2c68f9e89ef13dc7ce466d9f4e19b47ce46699f4e19a47cf46679f3e199c7ce459d8fee168c229859c916b238c3e283350e4222d2458c8e30e420cd445848b38e420cd43e288b2835f06bc7c841b183623e4204ec09d1f1d025e04b8f8e835306a47c840e582e6142c03d80e48a9f153c7ce40d981b23e42067cf91019e3e3a2a6c54d1f39024e0498f8e8ac7158c7ce40df9f22037c7ce40cd9f1e03347ce40db81b63e7204ac0951f1d03467ce80d11f1d291e7d38ff51f3d0f8e1f18f96865f0cd41c3821d065d0cce1c3821d06650ca610e8387066a0ca23e1c7f70f8a1f0a196c387066a0cb2238c4711f3513fe27f8f8e8a0f141c7c7446988d23e6a057c0af1f1d14062808f9a8a1301ec229850b0a1102ae0558f8e813f027c7c7409b81363e3a052c0a51f1d02860508f8e815b02b47c7447388e63e6a233c4671f3513ce7cd84f31f3911ae2358f9a8a0b3e6c2828f8e89eb3e6c7ce84f51f1d140e7cd85031f1d02d605a8f8e87cb0f947cb49d19f4e3fec7d040b7816e))))) (q (q (q (ReplayFast.packedGroup 6 0x2644504848903ee044a7cfc0990f0e037c0df4f9d8132350441dc5b91a791e1e08680991a82062462e8193170601ac41d47858f0e1aac3c2483b813235040c98b83107634ec2a68a809f37350c69c8d470e52189a41dc0991a82060464b818918ba046c0c98b8309ce20ec7cd8ab30ac93e6e04b84950ac6287c82e8c071f3317542c28d3e943f233c0b6906a907702646a08181192e062462e811b03262e0c04b8a810ac6350c4798d490c8e05a204cc099107615842ad8a809077287c04c804710760394156829f1a863474413863b200e187403586871a7215ec2918d36904f325c04288271a75287e04c8a1f1a7e025c7cbc0f9192d026641d8b83030a05f462e8c970c3a18ec04c80bf0d0e02ac2bd8d3b0a3234da04cc83b1706061462e817d192e046c50f8d3f001a01d431d85530a8634dc69d81690131287e41d8635143e174c2e890071a8a34dc540806b170605f464b811b02d205ac0558d3b0a3219f42ac8d4311da352439e8f9587b63e4e16f8d2a950334dc69e8ad31a7210dc2254a1f821a20ee540883b006a3e4c69f8635143e16642cf914f1a7a069c7c78c96943f3e4c69f8a81107600d456986810cfe19dc2e985d11a7a401c6a28d370902287c4aa86d10f92351c45a89969f2703e464b81a7200d2a060d89006943f1744227483b801a2e0c50f8a81192e01d40408d3b0c6e12ec28484731075287e5c1800d143e34ec0408c97034e01c27c8c5bd1a79287e33f8a1f15a6150c2a48d370906112a7c7c0f70b7e34ac40d8d44950300340d381ab00e1287e50f80351812043480381b1034e2e0c64b80f9010229ee69f84731a75287e6a08a1f1a7e16bc6044a1f9a8211bc69b85c1181125262a18d4091af015c813462f886e34f22a8c2ad0aa1185622a84748af717442eb8d3d181235142bd88d70c2a351c3e489490c721d7c34586191a72133c26386cb0eb518566a2861b0d1617fc31c863b1292325c3e788af02ea34a41bc8c5c8af7175c6a28c090ba2350c2bd878f11da238c6a4861b0c721a2a2bdcd451a861bdc17d8d3f1a7a15c43178841150228dc50f89491236351c30a857a9293351469f8d490ff21bb44a1c7b9101518be6a28d430dee34fc3e487cf1a8e34a448d8d490c5e1fe42d986ed0bd220fc17e878114f607745468a8b05ce2302471cd451a7a351c3e486cb0eaa1ac47fc48d79a8a34fc69e892f1246351c6a487c90ff21ee440586a11ff11bee64b863702ea209c62e8d430c3a1a1c37d483d88fe131421b844c8df724cc6a282fb192e248c6a48633125e351c434876f0f3a22fc1f28a8b151a29ec41e8d370df621043e5888906c634a2413c6371812325c0ba8c5d0c3a1a1c0be88270a4634dc41ec5d1107703e469f482798ba2e0c3fbc06b1a711f1e2968d3708ce31843aec5af1a7d1c8637789ea8e373e7c46b8f9c88a725247ce417388a6209c7cb407b91c605cc3fb807b12850cd641e8f9281933e440648fa6807f238c19a8173007d17a62f48fa4862f0c5c7cc44cb9f3a3e3c2658f98899f3e8c7e38f98870f238c1c384ce80473e8c0118fa08d9b1b347cd44778e363e8208ac1151f310afe4718173066a0afa226cf99089a3e820a2c1451f2908763908335043a11da20ac21d066a1c8420a450b91c6142c41d46f38eba3e722d1c6f31f4110462088f9c886b168c21a87c68777238c1dd45b18b623e72809d0ef1f3540468628f9a8687238c2d187f7068520be7d1882f1f4d25b67c88fa712da3e527fdcf9b1f4244a47d34ff7a19a3e727facfa71f4a3e7485e8f8e8e773e8439d8f929fd33e6c84e8f8e9fcf3e6c8758f909fcb3e948828f9a83433e640d08fa29fc73e5c7d08f9520823e92389cfa50e263e827f0c8e30b46142c8484fdf8b46238c28590d2933f267c7d14fdb9f223e5487a8f9691a7234c7d24fd79f363e648808fa49fa7444c7d241db9f2a3e9c0ed8fa29fa33e547d191431f313f3e7ca8fa3223a3e822dac50b0b463e6c21a85b48e2b1c547d042479f26091c7ca40058b46142c00241c983923e8a515cf9114563e727e6d09f1f1d3f2681f8fa09f8b40cc7cc4bf997f23e62247cf9f1f32123c7cd455182e601ec2a84fc39f4a3e5c84d8f909f83418c7d2499588a6168c4ca4a0194023e627ddd0791f313ee67d38f951f4242cc7c84fb7a0e23e620f8cfa503e23e621ecc3d91f313ece83d8f989f6342647c841179f3a3e4408b8f989f5f3e447f28f8e9f5b41dc7c94bf597ea3e927d5cf9f1f4a3e6c8478f989ce341d47cc4d5fa0563e3a1a2c3451f2d356e8438f96847b08f47c94c93a0fa3e4a1f4c3e91f2525a67ca8f9312d23e5a162c2c51f31282e5058f949827304c7ca46179f2e185c7ca4c91a0de3e52098c1311f251a3e2d1817311c6142c34741a7834e3e420d5c1ab1f211a2e471850b02e61a2a342c5a311c6142c342468991c605cc2d186888d1b05cc2d188e30a161a32470c8e30fee0e1c470416b82e60e1c0b546878b4605cc285868682e30e1c03d817082d305cc03d816882df05cc1c3807b02dd19ee7d3867b1f2119de7cf86771f2119d67cf86751f4d19ce7cf86731f3906de0db8f909247248c7d3491b92363e9a1eac3d51f2d058e7cb81631f1d05667c881591f1d23267d388c91f2d23167d288c51f4d231e4638fa691ab23547d248d991b2) (q (ReplayFast.packedGroup 6 0x30c287851d1a721fa60fc8b82813330242be80990fd235044918d39130614a45c147e99812030c3f482348133302406180991a76264469c8965132a1a043c78d4311c62e0c28c8d3718c2129427487af00a60a8405a48e39812030c47149959812030c6a085d90a3a31847d08b82932330240618d3b0a1e350428988e31705260e60480c3022a34fc16181a31f2d238e6048d3f0fd306ac7cb47cd822a34fc60484af8b5634f2256c4ad043212ba08ac115046b08d4315c13d08e30fe40774115822a08d60618c08822b045423887cd0b2218ac11a8d370ec21dac6a487e91a82148469c892318111fa65678ad303621a042e98d451066239407a8d470fd21f8c35d462b8f9a08d469b8acf15a6350c315852303621a042e98d39022a1e3c6a2859108e2238c38888330e9a1aec3f180f48f9b08d43c3cd371f22302211ac467022b18f45698c090f0e35043158235055a34e42908d3700961c1c4ca84b10baa267428486090bea130408a876b00ee11443d7893f132e22cc36847878c7a1e1c54084bb0a1226723c3cc09009617444c184b48c5735046a185271a7214cc5c1823518110bee258809915a618ac6a086190ba21a042eb8d450f0e0bec25d84e50f411e1e56987af06261d1c23e8d470ed623946a4462b81322b4c4918d3b0a3a2e0c0fc82fb862611f20fccc0901be18a423f8d3b1f1e3504315851b1a860ab4383883b0baa351469e82fb0f0e18443308a3114fe264453e8fa118c2044c6a184c515a207e401088410f921f346a384430e8e27e439c8a2f14a53e86274899c9f1f302406f8629036206ac2e886351f1e325a4c1c70913053e3e6048d3d229e166c7c74f9d9266260e4c18d448c5334ec04c8d370a2e14546a18d41055a18a44de8d3715a612142408681089e142e37f850a8c2b34dc69d8ad30c2a34fa2dbc5430a8a3e742a08d371a8212ec30785731a7a16dc2ec4f9d9a86350443788751a8e23fc84b49238c9608d45c187f783261f1e09e81c08df71eec30742358a8e1bec29682348df7151c05e84bb09ce192c2628acf1a861f1c37d87f70a1234dc29c876f0ec21dac50a8d4910762a1c4918c6100ce29343608fff0e1e1cca3e3c63d0c8a3e5c69f42359a6e139c7ce8d3f046a19147cb42358f1634dc32584e71f3a34fc25d80c30fee14243e3846900d606ec04c8acf15a6019c00f811f01fa05c469583cf07b60f5c6988781046a0c4438883811f3f187c2724f9d9a7612ec31e84670a121fda7cacd371a8215042ab85551a762e0c6a18193008620ec3158f9514be28cc7d14f95853225fe4bf80c48f2f29cc4fa84428f2721b445741f38f2607cc3cb49838b7e34f24bec03305d9248e3a3879d11d2351a3fbc0c313391bee061899d1a8214b46a185151a7612ec2e0847f017a030c04c8acf15a6142418987610ede11ec2be8591005201ac03381bb1ffe052c02885e5811215ee4ba8a731312143616f810a818714345c180c3009634dc2f28d410302148428a8c971a7234ec04f86450af5179604c850d1706030c02585e5018e18a669d8ad309d20c4c23c45e58a1a2e0c061804b0c6e18a4540857b8a1a2e0c04c8acf15a601ac0338c5d003e05d42f28c968a1b02645678ad3030a05f40c980bf18ba325c6a080530c3a18ec086868b0af634dc29285310a3234e46a18d3b126624bc25d801f1a8e351407590a11a7a1f243dd87ee8187030c2868d410302062464b8c5d013e34ec28787f68a1b030c4be8d390c5234ec2868d37021a15ea314c6290c6e027c0508c971a3a05d462e861d0d161bec49183ab1a9125f6314861900d6043462e857b02ea34dc64b863b0d1624cc4978d451a8e26f469e84810f922632314cd430c5204342bd8d370a2e34ec04f8c9702ea209e0358c5c8c53350c69c8f9b0a22148c30d8d3b1a6e18dc4be40c381320394156829f1a8634740618d41104e18ec3148d391f36148c30d8d3712fb1a1c2bd46298c762b3c5698067003e179608f81688187062429387f718b9026604c8d410186179469b80490c52064c0c081891706325c62e809701ca01ac1568d390a4e350a314c5e51a6e030c04c8d410c5234ac07e80f71a7e325c320846f200e068c5c1851d0a5234ec69c80ab129712ec28446298bca34dc024809903c218a464b81bf01f234fc2378039133918a60f085e51a6e030c04c8d410c5234ec28e8b830346401a3c3c7af0e8e23ec6a34629809202ac01c846a8bcb030c04c8d410a5e14845c18d39051f01ac80340c39f3e3e743c380991a820a3c06a80ab170634ec02180c30c5625f44c18a8d13de283c51c865f0bca13b2147cf9d051e34dc25584951f3e1e1c006803903be347480381a31706020c69d854100e90bce4a5800a851f3e7404c847f0bb23e84314804508fe3e7c7ce87870132350469e90071502184408d81a317063e9432f8a31146629fc52f899112fe2974061828f103634ac1798112851f19040b88b8308fe35042d086051f2a35241478d1d07ae3e4a147c28f010634ec2a28d430df223cc3cc40c38152030c1478d1c9f2b3e540b888e109f23e9e559856c9f4b1904316862b1a9234ec40a80ab02e23e527d0c47f1f3a02642f04a7b94fe29f2314c0991a823e84315862914f53e867ce8787013235047d08fa38cbe184469e4fa1808a3e743c38a3114fe) (ReplayFast.packedGroup 6 0x1224716874d1c11184e2d98e2f0bae214c71388f711d223cc6fc8e2d1c520aac20f859f86e20dd407a40618f821efc3588643101e38ac7f484fb0efa1dac6b68e2904d2241c48288f91bf2389c716861b115e183c1b980608527119c14983fb919616ca149c8cb109e210c603846908ce04cc71786b10d4a1efc3e0829303ee0fec31b8937125624cc6fc859f071e0e6425d86191bd232ec091860e87f738bc713865707f6184c49a8df9072e1dbc6b646139c5a425c20c82c11112372c3aa8611839a0b4a1fdc92d125237e4714838f0732149c6f48cbb1c12191409184bb0c3e183a149c467091a15e470f41f788d2119c280873d0b6604cc71787090f621ee43088613109e07dc713864d0cae23045ff8a8b1bf22a344f281ef0582372c16981cd1a5a0a4c1fe82f7183d07de3dc873d1c5e16cc49b892b126637e47168e2910d20a5c45d8a8b151a279452c859f0c321a1c1fd83fd111207dc3ca459f9c5238b435286b10b3e3822309c6550f8a389c18386851bf2186c4758e2c8c231c244188c6109da175c3618e270cb623dc47988e91bf238a420684050f5e0b042e2c7d714c21c5454289c50569170625b89648b6f2a34545459f8e521d4a276cc07119a16ca275c13d036d13260868c1e89732ffc7fe443988561604016845e85eb1b443f8429986021c243e2411390621782022c39b1a6e302414c8d410b8217840898299008a0264559909682270114604839b053235040218099125215b42b280df0312209a022cd49053235044778d4511d2351c4798d43073634dc60480450b82010c69d8631013234f430884b90fce1f94694843905ea15745c181930cbe1f3408944b9853235046a488f31a8602643cf839b1502352414c8d4111d2351c4798d43181202642ae861f170622d40c9848b932e070222ac5fb0b3d0e965428a3b0d3d0e6e14c8d411a9202641cd88f31a8615542b18b8300f218bc09e439b88fe0a6404c839b1f2a30221cdc09900862acc14c856b01be0a646a0845518ba0e6c08d83a488ab0a646a0818918110e6e14c8d4107360e9664b818118110e6e021809915660a642b5804b0f0a34e482e87091a8234ec6a48631013a0e6c51b8a9102ce010c69d863107a622fc4358d30873712e43098a35141a284432e84c9096613aa14cc0431a763524318809907361a0c33683a50aa6157c2b08d391f36350c5c18079097224ac14c8d450f0a1bdc3cc8a59151a283c54584ed0102325c08d816d07ae18a446043a581320e6c3c3867c873702641cd8d430ab2157c540439b9a9202644768d450736154c1d287870ba50e9669b80431a7634fc30a845506250e6e021878b1a9207cc4738d470c3623b46a28099073610e42b087090bae0e9443286ed0efe21c438888b120ad0e961808f9310910e6e021878b1a9207cc4738d470c3623b46a284390bae2174376877f10e20de6455871083e71a84351877e808702643ae8d43008607cc6a488f31a82150c2a48a8083e70e6c021875d1a860264321886d06f207cc6a0890509163514180881711c2217c27c877d07b61c243808d1d192e10e403f854717050e6e021875d1a8602646a38f9b11fe25221bccd2b0c86026443681f31a82122c1bc84f90efa34741cd83a51a62325c1efc12302e10de61bc804310da07cc1ef85b71502187c455874c8b6f31746a080990b6d0f7e43681f31a822b3c56983df091116de2a68b83031a07020f9c61b03e50f7e1bc8c5d10da190c02180990efa17142a3861f0b6e2e0c457831d031a056c1ef45c5813210e42a6807886f321b469580430c4607cc6a0848b115e0dac1bc8d31056234a2245c0430eba350c4828d45159e2b4c3f287df09131ddc3b886ba887334e469e8ad31a6e10dc22441f39a7a010c04c8ad30a86152469c8d37086e20f422488ab0da1010e60481f31a8a10e404c867d0bc2026460481f31a8a10e433e8d410eba350c2a68b830532064c02184891466297c4bf44398132170c2e28d410a9234da0f9c75d013207cc21c8d410a8624ac7cd4439907630220f9c099180e07cc69b8f99092907ce04c867d1a8230243ae8d43008a07cc2a38b83032610e4244c6650bc6198a21cc2990df228cc52f8a5d0f3107ce6a186f9180e21543d980990cfa35044188ad11a723e6c309887d12323524316865d146228cc53f8a5f141229742458489086e10e436f87d514c22a1451d869f0e4a07ca3e6c99313de28e23aec0990a96151454046fb8afa1762317c193181118a63fd8d2a85f700b4232423583ba0b9a04ac09b012a007a0fcc7bd0df50456006807081871ab47fc4099846a0bec6a08099022a238a04cc09905f6350460480c3046a07e447144af82ba02c204cc0991a7212bc3178d36895f026469c82fb1a82302406184af1a76264428885130ba2350c5c1870701b212da257c98304690bee60489950fd22e0c4fc8c09132a34fc2d787e91706026406189231a7618a428d804b1a861c1c17d4099981202642578d41132a1d72257c0991812030c3e68b8314fa12bc69f811503f129f660480c301321f345c181b105851f3653e8d390a261f3469d4a7d895e34fc08a86351a763f7c28f8f9d1a8527e669c898313211fa6294851d1a72248c69d40999812030c04c8d3f022a34ec4ca8d410ba234dc54085190fd1265608a8d3b1812))) (q (ReplayFast.packedGroup 6 0x119c183833a84df071c365895d0d7502e603082d9001211a423380b9079616cc18381368173191403082d9001211a4233826f0172069c39e85b3118604da05cc06105b20024322826f02b611a423382790caa0d041cd80b90e7a20ea05cc6090bea12ec2678883115e02e21cdc13d096e012c0e04341842e0cee39e813684f315343e3426f8cb20fcc0868c2f049f1a342a441378b6604cc38487c50f71002603084670012040616c84ec8013119c23486f905821ed4030846b09ce11fc09b84e110621c2442782d9119a04cc35886a50d721a4c462824f07c62ffc086826f0fb629845318a85150e271451282b90b960c4407f8101001209f2137cbff126e1b0c435848d0c5e0a0a127c26705821ed4273814b015e0f1c01480090d7e1b0c2468493123225d453989c914ca0ae480b87d904de0cec1a0839b049e09e410d4919811a024405e80bf009e3f244b3400984ce0b043da847f0fb629845338a8514ae27144b889f70572024418880030012013c1378279088a0cdc24988e3849a086a462c8cd109e20c416087b503ca0f8443587db14c22a144e282b906220fa2435c92d0e121afc361848d0926238a349c6b90d4a1ac4384883105821ed4234846b06160ae44e589cf14ae278c4dc8a6b0fb61f6434986bf0d8621f42468493118a0794471886b1ff9238e49a893717fe103c3aa810d0cae086c0e68c18918b1a944d58267061608fc113822e90d70f4c7fd44e188ce1384030483d82460cb209bc46708d21be4030846b08fe15e42468493092220f409b44e189c216ca41ec5f50bf217c437c857905b2233441dc1f1026513f613f878087f71a9409942338582070c1698aea826f1be42bc8fd70ca610bc09b83fb046604cc270c2d9119908ce42785791fae0b043da842f0d4a1ae44078c77098a12ec27e801f09c20b64119860f0242049c31787e997fe0f8a119c6010c8a18bc5ff83e31ffa0cc411944fd89ce42843228fe505b213f45ff862f8cae04342c3c14d180913f607383e31ffa0c2c198822f057209e413789c704362a1c0e98a1501d606ec32b80bf0a6d04de1fd86370df215e4329891f126e04cc35286b918ee20ec25d801f0c1e048409382d907c5018631787e908d610bc27e801f08ce11a409b80610c6e161a3f4c46708d204dc32987e909fa018448f81330d4a10bc22885af8c6e16ba41dc63718ee16be25d86192141018609b87e9180e01842d78c210b4a30722d7c5ab0b5e388227ec1370fd2301c384883108ce11a437c86530c5e13cc235847f0d8615e425b804b119604cc35886a50f620a4c15e82c1107620f427e84190cae2e8461080bf02fa02bc65e483d885224cc49b892b107a131c22089f1150a271415d830b20960dfa41dc83b12661e0241ec2630ea920ee27e89350f0113f641d84fd0916195c05f8ba089fb191421784fd014a007c8508149104e070241dc1bf104f195c8ac47e988ce04dc1fd47cd91ba0ada3c9c06d0ea91be63dc88431001197e4a9800a8ca723143df81328b0f1304465813300aa07c22b8d125056d1386260850300b6183a09bc4e118c215c43dc87b1026e13cc23385870ca60adc15e82c10cc9194e23f87b90d861efc3d886a50d62139c4e389cf150e278c50a8a6b0076176c418880f10a638dc32f8653110622bc71a46538ca6199682580f48ca70af43eb887d11ce23ac29a8dfb098a0db43ad458788ce11ac2b884e118c2126c24e81370c5e13cc234865b0f721ec42ed8831101e214c2c382bd0582193e4cb80f48b0f1b0c15b89cf13c629ac3eb890311d223fc4418e011b9e38f416682ab04361dbc0f2457189c2318409b84f300c211a4233847f02662004332865b0c9e194c42386c3106204f407a82bd05261ed42b882b70b0e273c51089e314fe29ac4cd87d711fe220c09a876b18d5199642988470cbe1be43da84e7209603d407782bd002a0adc4e38a87142a00ec3328263097601da37cc8830f2638d2332c643209623543ae465f8cbe187c71a888109c5197e0a3865f1c16189426388a901de005403b826105a5197e7108dcd01ea1f4c3118e3489c313cc32a813700c230842d58e20826f11a42338637026e16cc09987090bae0eec3dc87c506f7187446141378c6e13cc32f86b10d4a1efc3dc87c1101e1994630849d0df21a2c1bd84bb09c204dc3ae479994ae27da3aed0a101dd0dee3ae88ab115e1e641bd837701e91e663b587568f0f265c03c475d8ed61c963a984c70f1e220479546f98c6e199430d86190cee187437c87250f9623f444088830f9237243ad836d1bed1c966118e1118da131c0c281750ea61d6c5d18cc3054e039404f46f99c1e38fc26388830cdb098c3ad46659fbe20e471186638af231da32fc63709e611a423388010bae0eec7ef861d0e12230c3e284cf096e012c32ec0ef0c9b0054039462f89e6018423484670d7204cc40088cb0c5e2bf42eb8af70b562ac2317c1c30036195432d884710a618a607880ef05a6265a149c7b50d861f6c5308a85138a0ada0fbc6cb0ea50186279829308ce2be4234842f00c2195471386371fbe1a14704861b1c5a387c0fb86159102184e2bc895518ed07de3dc81330ee2122463d84c70da10186234846700c2211c3dc880080c307dc149846715f211a4217861300c220042eb8e270ed638a43c788ff0a4e) (q (ReplayFast.packedGroup 6 0x3d417e82e703ba2d6c7ff48dd8d7e0b0444488dd0b7e24523acc2ff046908ce3ac8fe28337063c086865700120b54234846708fe08cc0cd84c51346284c542898515d5268e2738537017e14120cdcb6b029e1ed42738c0903363fa45b08a0f2096015c57b419b942628645428a57130a268c18d819b00a604ac03b4c09817a02fc5d1c05300e92dae3da84e716c2257c507850496c31ed416082b7138e2a1c4c38aeb86361412119c47f0012063c3da810d0cae0b54235842f09ce0b8c57582c1056e271c5438987142a0c6c281805304662bdc30880f484670b0432b81470d0e08cc60c80eb003d2bde03b8071098a02f429b4aeb841a124c0c7800905c60b943da810d09220b5482580ef01ea005415e82cd056e086c4e38257150e01c44c3831b01952b4e12b821a95a325544b28450959f02f44cb83f884bf096412f821a95031e843ab4a7f8e1e25fa46ec6bf0f6a0c3444488dd056929f630c868694cb21cc19547cd8cae10a426390c713e62a1c50a8537017e3fa2106c009031e299453f8205041a085c38487070f9a0b9c466905d027e2ffc16082d30cae043460c47cd8c6e2a043da85790d860b5417388cd17fe24f443e8a7d057a1f32540c6870c36187407a82d305ce04fc466893c94ff063c00482d508fe12dc105821500962a0453f8a7c9503119c2348009031e299425b85b500963fa410a8a80951710642454a8185ce2a0432b810d017e2d7a540cbff0f8d29fe3da8429057a0b4c15b89cb14ae27dc86384c5098e412c131807894fb18dc07a861d0d0e04f2532c00905aa063c41c857905260b0415e82990caa03d47b089970c6e1a320c7c00905aa11a4273847f092a318424e849b0d86063c4188c070bae13ec53284c711022454825813d028e22d432d84e51e4924563da80f5057a2452532c2d5180e0c0440b88310d861c442e28a6504c6412c3c5847101ea1e0414f82cd03ba086a532c7b5180e20c436185c5209603bc5328015098a27ba2e2c7b50582220c2e24a6581de03d400a82bd14720adc13189c700e22a1c05e8a150a71297615e8a3b827a03d251ccc070e2a0e6a519d04b08e128464ce813d02ba06e20c7cc6109360024234846b08ce063c5088504946308fc262807694231ed416a842f09ce283c7d680e716b628440ee82e705fa140427d877d10161efc4fc80f49423071c02b83e91ffe093412a895f0dae0cb43df86ba941f0554014831500a209a415d809113db40bc4e3418f88fe002416a8c610936127424a846908ce10bc27382e505c627b47f4850109f61cf401485e910161a9435c89f9141e1e044718a111442086c15682a708061e8403c84e50c3e18641c083cf031d2886166825d03a528463da82c1056e271c4e589cf150e295c4f18a1512a626e45358a1091c7015c7ff824b11c52846160878b0f6a1b0c21480510622002c89087a11ff6086c44182610fba10fc29c80bd08e1283e01487b505aa099c1e0827f04ea0f5c1e680510436283c16082b7138e2a1c4b980910116053405e81b6941f0b3412e837c847b09fc11e418f941a06e40a68b7716c2196c0c78b6d07820ee409f83e906222daa506c0bd017e06e2504c25b04c2086a4fcc139028e428430787c10aed27be825826300ed27b63df87591015266e09f905c932b05740df4971862a25744b84993951225124c8c2630c4d260e4f789ec92ff0144134822c92e30c2c18a830d04a6409a26ec4dd08a1231653989f490d7195420c472592ca095403b46939922257a030c8770665002603082d900110dee32280a5024205b21b1c37b0d090026233846900121cf40994137949a2a1c50a40098e7a1ee43d8846708d21a4c279800908d6139c23f85b310621c2409b8c61180e175c36183630e4a131425d904b01ea0af41e584e320250f2e3c788810fae298c5438a150a6a14e432d80bd07951c9600a86a50d62412c039807701ea0a9413183770f5e1c921b1c7c10d7210bc1b14587880a05740dd4363803e03bc07884c102920dbc09d83630c1e19141f1413788ce16cc38486a508d21a4c2798009085e21ac09b862f042a12dc22884bb118603c40a485af214219142c3486b8d720024235842f10d620ec00f486b90d612ec004813f08ce11a434985af118a3ff44a488a1202525263b790968b0f05244cb90a10cae04342c38fe4918b119c234869310d616bc07384bb098a002409f84f30f721ec4273847f0c8a42840a4861f212e1e2c462879d0ede0f8418589610e1e252429c80bd038125265098a15150a2a1c4e28a4d05720af460948c58c8a05a4282486b8012119c2d984f308d21a4c43588c492470da403b48c58d7211ac2178709003e1a94234846709f6404c0a48451096e012c039486b801220ee00a86f9a09603ba349c7bf0eb204ca317c2cf058e1f12270d04b00e50f2e4cb8279880a070205cc8a50fe50026030846908ce002416c80b918c21cf413c439b9062211c3da82c111061b0c89982b884f316cc0998831108e1ac43d882c111061b0c3eb8a61150a271415c830b062209fc1f440b980c20b6423380b90e7a16ca05cc0b900c20b64004846908ce20c413c839b02660f8c35287b10f720c2c16088830572273c4f18a6b0fb21f5c2bc86bf12ca31da1cdc06105b21cf21a0c4c5099d0cee2bb860e84f3018416c800908d2) (ReplayFast.packedGroup 6 0x7446574d45840a085c1764d39914a07da177d06b0f010ba6174820105dd2aee5588abb01f22be2149c8a50fd900fe149803f031d2bbe452875491470bf4078403f885e0a4c23484fb0a02119c7f4800909ce00fc45185b5954a12dc2da821505d52a96102821705d5228e38886cb0f6e0b7c2c18d3915f21aec3dd87bd1bee1f8c715883720d61e7444b893b127a0afc3438bfe8fc71f8407a42bf9146138c0fb403f885e0a4c38884690d9613ec2808009007e0afc3f186bb0fe2071416582ea8fc710bc23480090a0213ec38882930d9600fc2338fe9057e12743f1486b857a0df23f1c7bb0f7a37dc2ed80f501de1d7416580150b5e19dc1758dcf00e50afe18082eb038a1aec3dd87e10f7a37dc07a403f89ce119c00484691fd21c44149842f0d9621ac24e84fb05be351401f813d0bb603bc33b801b20261eec35d403f8d961c447f4842f017e0afc35d8ff90fe23f3c552889705960fcc01f8aee88070c2c11e42bf8a0213ec3dd87bd1bee3fa40a686cb0e22176c07780f50eba039c20185af05961f8c33a816907e61d6c15f8cb29bef04e40a3860e9a8b1b2c38888550bae351409e80ef1bd303d400d87e10d7535163658711017e196c5d08afd01ca1aec3d0825b0fbe1d52435c7b71a890a4e149886a9adb0e041be887d057a1f726a4c14d021a05a46014d3f8e120c04431441b84ce09a402b8ffe85330f6c1eb87808527352427d846708d200242738d3f05aa106c41a857905260af416082632096160c14c8867827e2a241c2429985323d6220dcfe910ce41ac3ce8ffb1ada07741eb83cd05821c5417582fd083605346584867893a0b544334dcf83fe0392201d04b04c6100a69fc2df1fd237a469f8dcf20d6014413f8ffa9bd320d42c18e2b0e12218c10a84b69b9f3fa401487b31a7e41ac3ce8ffb04ce35b416082b7138e2a1c4b989190116052c0a686811b9704f45064d6d827e2a245234d3f893a219e36188330b8a098c8258d3f080700544f784e31ada404c20188669adb412c1318fe907f2404c072840510cd352600487b30e22119c2348fe909ce351616d8d38846f071c11b4d4383ba0a2c10782ec9a7f1b0c41985c50df134e60148155141e071c02b8971057609547ff89c704ce2a1c4b98918801300242794b3f823a0cb2575c05700e52b5611490af0e612a063888c7a93eb1cf43888c7b0386086c3d0898584ea1e02004c0090a0916961958b088777225c7fc418f92ca133a004c00915aa063c3dc82d508d2119c21784e708fe140439e8d3d10161c24423865507761e3c4fa86d1150213147ef803d14262a144c28aeb1ed23d7c2d585a495d7195401487610ede1ebc35d8ae3055a2d045548b3f00fe16ac0814a8193ea063c26749f588ce11a40c78d3d0f1e195428084e708fe10a401d84b7098e1b0450b821114e634e457589f51fbe110462985ab1ed10eee0c784670f7211a456a873d1016211c3848d3d0a02002417182e5085e1b2c3888c7b03860eec25b8a090436259454043bb8036195402583bb1fbe2aa4695c0bf16b10eee00b807500e6098c38a83bb160e0f3469543bb8c3a0eea695cae315522c1c03f83cf15892cbe31b8fde92cf02f411f8966943728bc50d4ad59a56063c3dc800908d2119c21784e708fe140469e8655165e13147ef8ad509221b444b2878f007a284c54289b31a7e2d3435d870d16b60c544bf4d3f8ed61d843b787af05561aec58b8ae3072e2d5256ac4c51a7a195423f842915aa1b0401d8a1714e627d400284429a6f0c5453f4ad59a7a19543dc842f04de1c4456a826918f612dc2da8ae304220a2a597c18f085e2cbc3688450965f119c234818f1a7a34ac69b84c7165e12dc1088d3915d534f63dc88431196202a575c78f1e322bac61e4d398f721dac3d7884310152cbe0c787b908d2119c21787090e0e1c0c40588cb09121e3c5974d379a56063c3dc800908d2119c21786cb0e221aec0e28ad51a6312dc10a82e695ab1c443dc86cb0d76071413782130e121c1c145880b11aa2b52695c18f08d2119c63087b9108e202c321842f09f6232c3b587710efa23546988ad509ca18642ed4ad58f721b2c1378c7b1a560c54134875515aa0cac4524d319a621b2c69587569a630554263878f1b3633b41348d2d82e2048c1f44d2b8f7209bc63d8263062a34a6134832b15a932ee4528626831f063c2794c6d8f6a0b0481d4c6b90721f52634c02902aa040a624c051189131760278057189309a40484c1fa0da1cc260ec405182614e429a80bd0c9606f2609ca13142a2a1454389c5149a0adc15e8a0a8b5316a43eb4b6b87b21aea569ca2115a52d8606e821a95ef070c10d420d8a6e066e8448088831f066c09e820d1fae11a4217818f0976111c077801b01ce1404392c3d90e49063e0cd813d041a00240c782e305ca124c234842f0a0213ec5ac80150036039c0398c6903e2037473886ba90d710bc568472583e21aea0c7c4e700120b540c7819b0e4a21ac28245a5989231342d28c52943326dc89282ba90d71ed423f8029141e0554081898b130e295c5438a19138e0adc15d82bd05820c2c4cb805712be2bdc435837c8e4b00240cd820d0e4a063a575c5ab1e2123760ff820f05cd13764aa84dd0083006c85087bf00811c962738505027a1ed416a8a0f038e015c39288dd12be)))) (q (q (ReplayFast.packedGroup 6 0x1edc36f82df005a234415d4dcf82aa40d26e3c14d020d36c611f824500ae01d26d5c04f1f9201d24ecc95d13b135263db858505be2032681c99d00e532e6095807281731b2c05c495b92b6002a526ca87149911a6234869e995f3fbc4e34a9b885615fc3c88a9b08b9324609d807289c3014c270472184aa1c82646c215042e12ca60ecdf700e5306e108821309652d2e85080f08aef10cc2bb4b49861a0b641594afb9bee10cc4fc4af9940e02cc1594abb8afa176a4e7c23f174523464e788d108c129b631e85da8f2f1b04263842b0076403450b80010f2d291638186e90d7528fe42a85da943b225c42a893a93ef225c49d49d984aa1d5a4d9c8970fe9002600484f2919304f40dc487b919221ea4d1ca8514d926265ff81ba895f2674257497b8cae254e08685cc8fe71edc7fc87f310620af44049111056d0b2642c82c90fe921be167864e8e43071c13e895d00ba3ffa2e2ca8513b10c7636588a5059e1fcc0fcc2cf01e203d4073814903f104a6029816302760c7409445b590661712264cbff212d12e641b86551ef911ae5ff905c88d329cc51f4467a24a2772203c89703ed0d0e0e38fea86331b4407c8299803e1aec02a87170c1d040e18a8a1914fd03e636884df08a100fe1348daa80130c6416a80090f6e040c07c803f09f6140423384691fd211ac21785830b6a1b447dd8343027a0a6400d84068687195c086868718950c6608180f9007e119c234800908d611fc3db84fb0a023fa421780290b060b7c57c83190da23eec1a1813d0532101e07380e903f22daa14ccfad01e6014414c43438cae1a1c713431995f6131c3608e0909ca18640028e1f1c4e110c2dc8a4513e5066e83584b8820711fc273846708d23fa401f80f900121ecc41a81030922140418c81c716b6015c2c182df080e34fc174834304fe08f483589691ffe0f3c160819b1bc1101e16f8583106a101a18cc47f09ce119c2348fe9007e03e400487b3106a040c280805109920b5469f80290b060ba45a5834320d621bc00a80e701d235241ec813d17fe3234754812f1cd60aec1e783cd138e272c6818db10f022a1c52b807f0f1628544a989b91f6e002c03b9117192104be1888319025e1c840f7486f801203e4233846b08d23fa441a84c91a7e160c2808b49085e007c02a8d4916b10d0e41a878f0caa22041a18f770f9b186c34244c988fe139c23384691fd200fc07c80090f6620d408184910b060b7c203ce2b10c6132409e88c282071afc21484c70f9a15e4863813d13e227cc4fb8a85150e295c4d98a1514ce00f43ea87db10fa222415e8419070a0dfc11f895f06161c3c028822a81f300fc2338469001211ac23f8c61093a126c07c81028677048c0b641db859e226c0ed81cf8d4a1fd2081c4c709f614047f4842f039e13ec280842f0f6e0ba408181c716b6015c7d6827f047a039c0748fff07a20ee4193824b0f02183c3d78855113219d449f410385aa13ec2808fe900a20a6419d80f501e204f40a381030e2e404a0e7c2df0f6e073c20381c71f5a09fc11e80e903ca0c9c6fb87c316b6238a3e1c2cb01e9101e0288299067603d4263813d028e05342728cb48677093407a42998e1e0af416782b7048a0c4488a424d827a04e40b441cf898e139c5078155038e2d6c02b8fad01ce05c465a84e50c42186430f8a0d19862da40368c951ffe1cac3b78cbe811f02fc04740f981f200fc63086c1093613ec280846708d23fa4004846b09ce093435886b50e2e2d6c3b08771039e01440a3802905aa1ecc174833b017e0534044897514e627242d6424d885e11ac2348009007e318424d80f905d20a640e380571f5a09fc11e8fff01d20f44193824d0f021f0c36b84068533139c23484671fd200fc24d8c61098e03e42178009093a00a4174829908fe0144081813d0e1e0ba416a87b30d82131c23f80ef003603a407a82fd05d607f436b82d30d76307420287c310de1e2c3c788d9148d066e17482fd05d618440ee836d06c20f92081c02905aa139c05f814d0112066c4ba897b0f161e3c53989e320d6262450e87810206268c1e08275032a03945b6429988fe052c1e183d7079e0a641f4878b00a2066c05e80bf027a0704238868112930a9c3d7419b833614e207cc4e708ce11ac00484691fd2318401f86c101f21ac435a8b5b0ee21d8438b87750936127427d8501039e051c2fc87b305be283c19d80bf029a05a45b48cbf1ffa03943c7840e867719dc07a85db10620c1448a885f10fa2ffc52341cf885e404c00f8055067503e60e780f883a302fc0a6808881f300fc630849b09f6119c2348009085e0b7c2638abb01f2139431080f50bee17cc3e186bb03a21b5a07cce09196a03e460d41cf88d6002401f8c61098e126c27d842f05be252435486d703a2073c65784e50c4203d2657cdc70582412c03c8077002a32e24a4c00908d210bc4a485f70be6051c3e190929293119c235800908d23fa401f8c6105be32bc26384fb085e139457a86bb129202f405f8b9d827a19724a4caf5085e2e7465c84fb0a023fa4073901302d223644378879035606a470983e11c22382c47489489973007c03180ee995f119c235800908d23fa4280803f18c20b840aa87b3098e126c27d842f09ce283c0e38fad01ce03a40b88cb509ca32e42fb861f0f86330c35d87d30dae) (q (ReplayFast.packedGroup 6 0x1dee1ab800909ce11fc36f877b095a15042a6854b080e1b0454d870f00ae01d44af8de10807071c20144078e22101a3bdc47f0012139c0b9802b0dbe11844ff8a87147a271c1ab842b12961b043c8870f00ae1dec2a0854d09ee13bc4fa80730f761ef46fb49f580ae01cc0a389f510aa1fbc4458b4a93eb0af44fa477b801205cc7548f5f098e2c6c3bd87bd05be161417589f90c7a38224fcc2df0b0a0bac2d08e0893eb071c3db8f99056d1dee0048173163610ac23f84e700561b7c23086c113fe2a1c51e87910e1e0d5c42a8a0314ae262c4e387b713f227d4350877b0fe2407c6494b1b897613942f8850893f31edc35387f1057a3e524fac057005644d438184b1009601cc09e82df0b0a26d60a6810a92970d5c42a800902e61c4444b879d03ee29b44a585408feb09d410d435786ae10d6167866486af27d40048357095a152c2a685410a92323460d87f502e600ac273847f136a1c2421a8b1b16b6271416c89f89637091420a8079027a19641f984271a8126d64fa800906ae12b42a5854d0a821fd43dc81730056139c23f89b516b627147d089f9887232bc4fc49b589ce01441888245136927d60048357095a152c2a087f50e2239ac0fb8f9b00120d5c256854b0a92323460d87f513ea1c4437687b904de27141f7841f16362c744828b1893eb05cc3888009095a152c2a086cb0eae3f2411f87b909ce11fc18889b49393183c02a8c1c9373271c4e58a8714ae27fc4dc84610d2e08aa4dacfa1087241544ff43578fea1bb43dc800902e611fc4238f5913ea34a42a0854d0a96211c3dc802b09ce3e844da8b5b138a0d5c4fc82bd13921a9c3f849f9910a0c341f782bb0d32118402b89fd1b6201cc542812b13a60d4a4e2c6ed1389272627786ed1eb2271c54389ff082215f402b880b00e623544fc49b5805601443878311048a08ac4da89b7150e29cc4ff89c908c23e9634c82ba86af1bb47d183571692271639e84fc86af271454289d306ad3e8e028870f06220914115910d05653e8637682d505b21cf44154d29910a00242d284c70f1e142430485f5097622c47958af98e0e1eba4fac7f502e61c4457c85410a9612a425581f7112227d400c843309de15342a087b90dda211c7ac8c1c93eb1c44365875703ee224473589f5059603c24fac6ed0f7209bc18887110d961aec0e181c5043627d414d8d2895f31fd43dc86ed108e3d640048173005611fc754850908622be27acc63d0c86202a57cc6cb108e1ee43f882bd0dda139c13783111eb23e8439e86991056118416a8af89f430af4376842b1eb20ae439e89c710162a1c2be89ff08bd3e760e3827f12d134e63888d388feb00243fa847f09ce05cc01586df08c2280c52b8a750f6e20dc2bf8f9785be20224b3c8b711ea0f9a3fac9670fea259c3888f97114a3e742a0854b03ed3e7638480090962012c7cb85d70baa05cc43780bf0cb616145ef4f9792ce3e5a7cdc7e701e1259e23f800909ce05cc01586df08c227fc5438a3d13fa2a1421586c10f221c3438781c700ae259c4af9027061637824b3c47f00ae071c4e984e7110a259c2a0854d1b6201cc095813d07e60d4c201c30d08050d5e02b83569f330ae416d840286af22146d88073025604f41f9835692cf1b045258a13098e1e3c01d85390e72196c4b347f58d963e5c45282cf0fe93e5e23f800909ce37e27cac2df056d235e0e388d69f271424536c63714d93c466af8e11910a1ce22d2c2111c2107e643988b082e73c44368842d03f213e400484e708fe3e4c0b98f95087227f45428a130b4a210c01e84c508a116963dc85a49f2b05cc78886d103f21ee442385a5859e1fc20b9c1f90dda1ee4788842d0da244d47c984f90012139c23f831102e610e44fe89ff150a2a1c50989c708a2131401e88cb108620ac3f882d5057a0aca0b9c6ed0f7210b43689135062200b421584e7108e1fc415e85a50afa162c22f89ff150e271c5a482b305aa05ca2d2c6ed0f7244d41888d3d10161e3c39e876b11aa16942444f939e22063a7c8c73d0f013e3e39e82890f013c4600484f91ebe3aa40fc84ad108e1bb43dc84ff1e223e3c2638f6105b20b9c41588010ed6232c2e8878f1c1a38c471c84e511f6229c71d4f8f895a211c3dc8fce9e23002427c8f5f1d5207e425688470dda1ee4273847f1e22131c7b082d91eb20b9c415876b11aa232c3c787ef1c1a3dde30f88b09ec313e42638009005a12b4376842b09ce11fc39e882b10160b542be85d108be27f45018a8514ae284c4c5810b021228440c0817d0a6d3c4600484f91d5207e425688470dda1ee4273847f0d963c447ac87f09ebf085410b84b09eb300b421582bd1692271c54389ff08be15f44008f2585fa0b9a788c6cb0e2212b442386ed0f721cf414487810ca212c47fc804b0e8e1d245d14ea9840608142584e6b8dda006c00e8a809c5f22e44024e2d910a388e3c787349c4320c442a88b9100d382e0e38b5b1c15387e35c801e9c23084c25845ad8f6e1b7c16f802d08c227fc54389c70b59382e63a8fea863b071437881e483f311fc004831d0a0e13fc27384cf1bc20c2c7e6828919260c440fc8fd095a310b4568431d8012139c23f831d0d821edc36f842b005a3784230830b1f9a27fc1448a87192628f481c431d8012141c27f84e708fe0c746fcc7151bc3) (ReplayFast.packedGroup 6 0x5cc3da8041005628d411c854d0a8212ac25489e300e608fc12b825d12be013c00a8a43057a0b1c1b683610436194418a873d05ca0a141f0465193720ae211cca41209628340208009098e2c6c52f80bd009612c4384823900ee01647c942398e120024273847f02e61ed40158a35047e257c387805114da142438c8a71062a1cf43288267047129c6028802b045626e44db89bb05760fd44bc845f01fe022252fc00900e6005402c8b590a1202fc0a6864516dd2906020809b141928de12887d6813705cc3da840311120b0404d82b90a9a15044e5913d1b62443c4e9879106aa015c65c409b82e6222416087b5001211fc27384c71636100c04d82b9047e09146d889cb16b6015c06080bd03ae0cd2506ca372096098c4f18a3704c6412c0208711001200ac51a847f09ce3aa47af85a51482131426885090c7a190c3228637141a012c07284b103761c2420282e70b6528368258a0d04c601c4464804f029a07445bb90830cb6284c6038a89153528de0b982c10e2a1ed40208009005628d423f84e714720ae44e5900108be15f46588a71146e15342a084f709de2bec03c4a3780821c4400484e7146e13447c94a3788fe29c452f8477146d29c60158fc91519297e4e581d7005636ac0e88a8d079704f403c404189ce11fc0048173146a010427c84c714be3d7c75484ff14e2139430f83cb018e027c036899d1a9212c40a782e705b21c1c64a8cbf0e56330a1e5ca350082139c23f800902e613e42638a5f14e213fc27286190bf217dc8258f5f1d52014c3da86c300e208fc4af870f07963f3417382d906660aec5cd8deb139614cc52887328797412c27c8a3502e6139c39e82890796175407a8f6106da0d8441083e08797131c361847f01ea176c15e88310796301a502c42b140a1182538c4f9098e00247af8ea909c23ebc04f8d4905ce0b645384d4989f2002406384b10e12028439e8f610d62194252fc7b5058222246af84030137234415c906d1f7d010600484f90b4a3d7c51a86ed0a0e13fc029871114be412c13189ef00e2138c06380a1133a026c25887030ca2010439e88cb0cb61a2c21283f1162e2c6400f4a5f82e60b0438a80090a0e13fc3da8a3508fe139c0168a390572272c800845f0afa297c2718cb115f61d72658c6ed0f7e23544054a8d847e26e412a4a5f82e60b0438a87b5057244f44e989cb221e139c23f800911a21a5c38884f91ebe3aa40298a351f5e297c11f82550c22089c1338a8d025601cc07980c7013e039c50486510e7a01840a78cb0951b0d541a6887d11060fac465879d148d2a1e34f89ca91a300b446882b8950b1c3c08c4a73805616146e74a71829e32d2531c14b029a232252fc4771746031c2584a5789761392524c001088928d6004847f09ce28d482585ac948311dc03c8a37809612c251ac00908fe139c2018de0945f0b6c63649e38a9a150403c49e193c627824ebc9e313ad269e4f189a6801728bc00549a5945e269234fca570d3d197e52b865e929f29cc4a74a2794e6289a4f9ca7314e10bce54382f293ab2a1c53149c3950e27ca4e0ca8713a9251e5428946804b28dc0124981946e26024d8ca3714691b9652f86e492d7297c4e14957951a2702372ca490dc91a7e520869e83f726c40fd402592d60092005c9570015253e4a7800a928f251c0054d4180ae257412a80c089bb13c423dc47b001211f21a2c3451ab50c662168318803b007426e4041803a0102097c315025d238e0e388e287370e6c6034d3d8626404a69dce21108d040616a810098bb31740294335866a31d203dc64700f5008e36580229a53447c16746179112185a098c7b5026127d601689f48cdb1b2c3364c918dbe3522646c0551921093e31b824e959f02fc5674c1b8dda2a0217dc42b05f52536388894c9697232c7fa4b1d81ce3f6a379c8b70de50ef648383bc904b14544124a038852431a012c021004911162148444888710a4221444188521102232c42b08c9118e215846288bf10ac22f445d88561172201c311080527165ad89c493fb1bb469e4969885a3eb211ec1c70479132e0e3896880bf017c265444b885a112a226c42d08991126216844888f710bc23d447d885e11f2227c42d089d010e0218d3a83a7070c0e941e5838a0792261c431098511e6217847888eb10bc23a40f9885a03e24fcc3131fd11dee50381e30215114613d827104350d5e1228e2c82e70d5c0b98541099d05ce228800902e6280c3dc86ed0ef6210c69e8f590a12180c2cc477b88a21dec00484e708fe27e4262803d14262a144fe8438953724ec49f878b083202fc29c4a03801205cc4fc84bb0a1218f431b847f1f9611442738a0314ae29d454d8b1d0cae04f42d64b1d8afe3d547b585bf18952a6e2bf8a3d8f6e1b7c4188f9693f30d5c26749c78caa171a228c77b06ae00240b9847f093e1b4421684510976142431e8643138e1ee437688471015271e21686d108a212ec28486450c6e13142738fcb13fa2a1450989c710aa29b24fbc78b127527d616f85850211271e3c785350a72196c6e54791848a271a203c79d080d19b6452866c8ef72b441abc17306ae1dec3dc86ed1196210c69e882b05aa1e424e3c0510e1e43c23c8c47f001200ac273842b0afa117c3c88a0314ae262c085814d0191252e3ce89f68f2300242e884ad0a91))) (q (ReplayFast.packedGroup 6 0x131411f8a0313e2231482283a5149e089c7df826711022d2a6fcc3150e1e1ed46fc902592fe26dc72cd125216d37e6825870f0d7e1ed402980cd09c201c47c884c5047e220439b8af194962b9e89e90b694d71a8c227417591021cda063c0c702ea2b9c22686c315e2031c573844d14d612042748df895e33e3c16f85b495cf29ac0ba80c7089a1204188906f203213a44418e531dba21cc45785f9066129ae0ba80c706220b0421587b520ca1b0c83a86df02de136c7e38833110619445308a6b13aa0e944eb8a970e1a1e7c2b2864b0cfe0fcc1a78911047e22dc0f9875682df1b7c3618583106a15e4241816f0fb51d46419865082eb1ed40ba875121921132532c2c103862bc457382fd05a51d460ba80c7089a120480c888314ca13a43a84a658622394c5328edc8ea340644418311204a04f45ac8faf133a039c1fc83290ea23962812d01907de220c38883110cb640ec3d084231d0639f48128e44a0770fbc37683110f061dfc13b88d5084629b61958e4483eb1b0c16087b50fba298489e8a6c82eb031c3cf8175145e272c0eb84db0ad202f406680df005601441348151010d05d63da80c720ca1b0c0ba857909b61bb438890190f3e1dfc41c8569116e40ec06f4175818e136c7e383ef11060c4437687110f3e15942b4877f0ce619fc07088d508460cac4578e50818f113485f817503ea412c063848109d216b2063c44d09021b7c361904b04c6014c7c789ef00e220cc26280bd133a196c063878b0a7e284c50b8a99118a110c00086af8b0a118a063cf8f04c6412c0298071133a196c06380cb13de138c14487110f0a1e0c46f86a10d5e1bc4373868b1442086c4618ef2a17f07d4131904b09b601e407080db13de0054388879f0eae1a8436286cf0f060a1452182c7043505d60fa844d217e15e4241817520eb1bb483a50bf83ea1134825826308561ed485f848120de00ac02884e90dda1c4480c873d1ab61dfc76f82670f16432c866874700ce3b745e188eb017e101473d50cd8d8601e476180bd011625d48418251129e284c21f853d11de23a43ea50cba096098c4f78071098a02f484685389da727c4402c001088507d622687b503ea120c863844d03ea120c2bc880502eb05d4641c4e91da505d622684830af2412c131805313de01c426284e3017a2674501865713862854512853f0f161bb438890190f0620e4347809d0b9e320c0ba8ce2900b412c13184db00f2037c376871120321e7c3bf86270aca236c454868883eb0c54226904b04c61ed40fa86df05b6432c4f7807900a609a4402848109d2363c6a18e02900b3f1c06f81511009432e26d90c98902431e36f802d216e1614862c9cb2002118a0fac7b503ea42fc860c4e9141f0b6450750bf8e221bb4131879f09b61dfc4f787570aca236c46a801500b201543528673217b183c717c58b0aed07d68258263089a014c4f78071098a136c05e899d09021bb438890190cb60c5416c90b7029e272c619884d13b607d209dc13b0292183a4f0c8331c5d201641988b907e2278440250bb940e08c404544458af2120c22241f583ea427285bc2d9062a0aea859c9db075942a631a859aa14b04ac077509f898a112a816c58320590346068804d805e013284ec77f0f0622dc13383b6a137053c1f883b0a133211c3f85093890a13a476e509189d21bb45ad88cb211f31d43c45087980e421634085e0a0fb02f4043507b8c8205aa83cc155010d41de2ec881b0bc141d639e87110f3e1dfa838c2671ab541be376873d0e220a243c450698bfe180419749e194f227841d8506796b609fc1a14c7f890a13a463f506592aa135422450638d7e2a1282ac8b704ce1e12204c46508120222826c8b70761411e8358ab30f0941065ad91350f121b4c36384509b8f04346e3503f898e3b3a524c157153505be5308a6715321e64524846282cf05bc3008166a07b0164261503b91060fcc3ea89d5152e243c488878b0c96159281ccb5b206f015c4af823aa06b1c3c1d250338e1e433a817c41f1d0540ae170814f0215409e30681709f4f1a0c7d3502590e6186c457502189e2164423a4f61890213a47b0501f85121e1280dc8af19b9406638886ed0f3a232c3bf5017898e40562438a02a027289c4ba4fff8d461e227fac8b70f113fbe388879d20d61dfa7f5c14d1fc7014c8a54fdba00211926d8c4c51b613f3e80184629f8f1eb47dbc67d0ac93e6e14480b69f332d6c46b4f938bfe18142d048b5916a17dc4564f91956619f42b64f8f8512274683589d09ec3131c76188891dba187c2728609116538b646585b09c43091456a4dcf84e203026e5c78905421dfa6a4c78b0f1e232c0f9444d92ca1132661c7b50582100c15c4cb985760adc20182bd0cc932563768f8e973704ac4d44b77801a0d0a5b7c5770c1d278e37689e29637232c3c04afb84d20892328c7b50582194213ec30b061a09f41a14a9b8056160444fc10d113d278e13382691f210d2e201865d121a0d2a32ec7b5058222243ee409b8012010425685410a9a11fc273843913fe30cc4f184f90136412c32e4a8d85aa0f82538c87d212d278e0b98a6d2096098c4f14a6d8e2a0d2a52fc5810dbe0b7c8164a418f1e3ea251ac8cb180e202a506cc49206208924dcc04b01c9194644187d6847313bc4e440419482412c273847f0012) (q (ReplayFast.packedGroup 6 0x27c452589ff14de05d401c420d851202ea0bac1750ab241ac144820c8ab31b7c01584e90b0a1192106c7850f16083422782f98d423ffa106c6bf08561ed436f869f139612042638fa908821f4c7ca417ba0d61e1201cc0c70e1e10ac3da86bf00661b7c34f89cb00720b047ca40398f6a031c35f842b00661b7c5428a6f14be031c01986bf08561ed436f9035150a29bc0ba866512e6292c3878039005601448238f9104ce43320bac6df0f6a20cc16f8585101100e682586bf05122b9c1619047098a08fc0ba4033818e1c3c35f8033007222241229025149640cc39884c5098e430201cc0c70e1e1994019803902f61214825873d0dda0be4015805109d231fc76f820d098a112435186c91a9207cc6ad8dcb0f5e099c09f8e7b0aca195c05f908d0a79083639e8edf0ab204fc73d85650cae02fc0bc820c8acb07bc4f289eb0b6e1bbc46085e30269156635f88810f1e00f422dc1370e5d0be60bd828914d6356a0bdc485098e15e480b89f1118a44f452790bf0e7a04fc641904b0d7e1ed414487850f161cbc3998a0b10fa08fc15e901d070100e682580330cca031c38786bf0f6a00e422786c90896131435286a30d421cf46a481f31ab6372c3d78289027e301c84384e91f4220ac05f8c1320ee192c29d40398066031c26384812096199438782f9007213a46a68ec300da2f0c05f84050382192c340803b110204dc52040398e7a131c240904b0d7e10ac3da828900a600e43c2878b0e66292c5278a5321b20e944628a1b088600042ac80bd133a01b429c853f18fa116c0bd81890209156680380b485f300cc240904b0cca031c38786bf0f6a08fc1208039005613a450286dd0ab202f42b2813f180e39ec76d82f9107e0fdc4c18a828acb131c440878f148204dc29c455987f234ac5e140398e7a0a240298d5b00e201dc38c899d09ca186430f803908af04fc51840399102196c77a40339bf2031c35f87b500660b04188902514c200e42bc865c80730914444870f0d7e274c5258a61069e40cc39887d7098a1e2c4838fb68067115c24180390cca031c21587b50e7a00cc02885650ab2292406f45658e1e1afc4db8a4f0452099c823878511021e2c39845598af223141288a030ab61314559856880671cf4144903b00660c2c20082e307c1115e33285650072412c063870f0e7a00cc01584570ab2036c4cc82671ab61e1435186b50f4a26a22acc559098a115c12e86650aca00cc02880c700ce2204376803920961c3c35f856900e6159c3c587a5001a005400b801900b219cc3338ad50dae099c6ad86b114c738bc14c455988ae19942b2803300a2031c03388810e7a00e4825870f0d7e1cdc52590450452099c6ad87850d461ad438b87a50ab2036c4d4cad305ca03bc007831c8ab300ac028842b018e1c3c35f88810e6e292c3da8a4f04a2251c822822b118a0e9486c89a909b215644558a6318d610f476e8829178d31ae3da84410fba1164158810a9353220464685670ce619fc33388ab029a05a467744578cca1594019802b0e7a00e482580c70e1e115c262807700f2003400b80db01c226641338d5b0f0a1a8c3d28a2104360b9418e499980a208a481890cc88af19942b2803300a200ac0638067110200e438786bf08561ed439b8a4b208a0e9411482671ab6251c38b8457115613646a8843d1a95115e6a784571aad00ce39e904b0512033402982c31ab61e1405a86a30d6a1e94017803315a51596429840105c60b1c1844039a09608fc16180510cca031c3da80390af2120c2b28a03098a1cb403c80df13322acc77049998ab6298486c8a9a8acb1c3c35f89f10f324114533855b027e411c133822d061635b22adc6bf18d500e682586650f6a019c01c8a4b227a420c11f82c300a2156c10f89a90571156e161802b219a11c2161c0cd1331019e39e813f156619f4603905c807308fc8258039047e13141614039818e220437686650e7a412c38786bf0e5e1e2c3c2877f04ce0a2414286b30d6a1c6438b802b00a243448668973204608b418580df01b6412c01c856509b2019c2ad88ab003e0e0485083c70c93163c3244565829a220403b856500aa19cc3338169115633ba868c0790ada1364333875ca19b02f406f814d010d28c6603893e8ccb031c38786bf08561ed433286df0d3e272c85b4665818e1c3c35f8665219a28c44448245204a292c8198731098a43066a48448946343343da90c10f6a031c866904b21a2014c51890d2a1ab0b1c07650d3805a0b6485b8581139a17bc084810b021a052c20c8af1933a06da518c70f0d7e22043c78af10e5e28c43984af18f6a2bc2868d0cd0cca031c38786bf0f6a113c35086a50896131401682d9216e272c4e68a510bde35243978881210e28d40a790cf8afa042a866c6651bf3258c2254c6b910231aa573c0cd09c1199606386bf1bf2131c33288892066409452546659bf2120406384c70f6a19945018ae713e119968258df9018e131c38786bf0f6a2bc485f8c071196199486090cd047e0ddc1b687330f1624f2866c05300e2267401682d9216e053c4e685ef2197042c864c57d0bb942fe4408a409bf30c5406386bf1bf20b044448245204a274c530834f1fda19741f68579210d409689e8cc29bf30c54063870f08561ed46fc8483204a40ee825870f0d7e014c06684e100e2) (ReplayFast.packedGroup 6 0x33405b82df0b0a00b46a846658052199281dcb5b211d4076388879d0efd19be81d8e25080640742c187b705be00a415d89cd186617bc537889f021604f406f814b1f4e06e441b866f10121b6436f847520a3453c2cd503b806626344de8483200940c6074859aa03b00cc0e4901d200940961898478a03b389420180330b061edc4c682df00520aec4e589cd200217bc609889f02070c4c09e8102a00b38942018c47137a3ffe16f8fc49feb20c43f84fd5a006200a7e3d00508c9035616d87b7137a00b42c282bb139a30cc2f78a6f2056324406a88b91f4d3f163db802d0b0a431415d4b9b97360d4a7dbc2d104353e464d485dc9bab1edc6ea4f61805a002c85b4b038dda38941888033163e1c4427490750f3e1dfc46a832b16022c0c60d4ee18c721a2276ec7490ad1389601984348feb356c14287f492b700a44ad4539942614e26eac80d1b9f29bc61982ba963f2c8458f8c1a9adb037c0a581b69aaf0b3c07a4bc7944617325e1c6c10392131c22046f38dda10bc23c8011183516d6466882e86cf00a452f889f0809017e278805e868b0c2c1c1416f89b62b9a02fc03508f100ce019816f068a017c2da86f306cd1d4641887d68de71afc5e18f610ea21bb43794751805a0b043da85851f2a320c89e8bc714c21d425e1c02d11120b045ad86bf0f6a017463a8d5f06860c2c15c89cd227a17bc4e98a61069e1f5c41886f30dda161416f89f51066042c0bf908486cf0d1401983668abb0b3410d436796b6071c3da83670dda1a7c16c8d4f02aa015c4af904b083608ec0388077061602f415d89cb1866075c4ed808d213a13a42ae4367805a161416f836700ae2f0a6a8c2bb029629aa6a7cb5b00ba2b4e63a897792be030202fc34502de00cc2da844f0d42017c379c88905821afc3da802d0de61a7c1868b49227a274c53087d7106225dc8648c8292ef1a7c5ad8c751abe1e247f688ca8de72d6c3da86df0b0a3e544e5913d186640045308a6f05f61f5c6488833116e16c43c484e918e9091e42982e6827704ec3ae405f8f6a00cc2da844f08960d14016816f098a1bcc02f86c912c61a7c26286a50d422d6c2748d49048e15f451a84d30a1607fc107821110d709c447144d391021dfc7a588d50c3e22aa123c2d9005a1afc3da8a5f1316261c8008a511866119415b86970e5e22043e587d3180e3cd202fc6a50d422d6c02e8c7506ce31fc3c48783068615f446d88cb0a163f1402f84d3048d1bce01686a116b61afc3da86df0b0a0b7c1b3886b08ca13a4379827f15a62f1c3c1823f110220cc3c5911b10111bce53986f30bde29dc648486b8b0a00b45ad8a072002078c53a8a5f192209fc7fa45b5868a00cc0b785b5058200b42c0886b0d3e0c345a48c83139644f46af900113a63fb44bb486b8dbe21aa6a6c02b090a13a422f4c7f96b609246e745b5868a00cc5ad87b5005a16041b385b50d3e0b6452f898718660aec185903692ef1bb45ad8e2d2122121422f45b5868a1b7c2da436796b6017463a89610686030416c830b06c20d9c15d89cd0bde042c0a580bb115b003c076434580662d6c0b787b5062626f423a84790afa00340138977115a408416f8bc3058222246418f9504fe419c89e8c3301820c2c4e98a61152a29bc11f834497872d6c5e18960915b0c4c23c8027001a11d42be89bd16b615e463f827f20ce1a7c4b08789064e0b7c444906b07a222b47124c7f8af21ed416c8a5f1316261c2f7879913aa29dc80b855b1c5a16c445b8fb492ef0c4c23c8027001e003423a857d137a00cc5ad8977091e03bc82582c1190609fc03780c092ef0c4c23c8027001a11d42be89bd00662d6c0b78c7f05822224641827f20ce1a7c3c48327106a0b7c83583d112ee217471f4c839692417c52f4c7f862611e4013800d08ea15f44de803316b61ed44b082d91787297c4c3895f18663f5411d496192c2419a34fcb5b04fe356a327c4c51396294439b45b58b060b7c435902d057a29dc2f78dc70c9d05be019895d0d3e2a0c5e182c11a82095402b844d04e209fc11d816f0b6a40643768c7f09b61e7c03b86270efe21b459f4c7f87de12042748e7b1baa31ae181841e8b6b11343618a2f05b6272c2da90011826136c7e34c1389023f2a0b7c44d05821ed42bc816f03ea220c80c4bc784fe411a5e1c03312ba094c569869f150600ac0e387b505b2055402b89ef083625c426d82bb09d227b448c4ad392c209fc11b4a8398ea350234fc0330f6a0c4c4de847508f215f412a8027001a25744df823b04fe0c2c34f466582aa1992535d05f0215297e0aa905094930244518d1230765282e41886509353162c2c7860e933300b42c0846284fb017413e88d090f73e54005c00b139921ae3da8583106a3e5416f8c3314de2022222c6c308891be624284388d3f055416c8665a0c2042a2f1c00f0df100e60f8860f07b2223c01c417585760adc185886a806700cc33285e3209605d230bc30b0c2d1996019831308f2009c23a857d137a11343618665198644f4530869f2042406441fc8390ca11a7e66189cd0bde0b7c2da810b02aa3fba332d04b006605d21a2c34506a9178e4de8791136e4494661455981be4334086814d12ea055c08241758626040e8038478818f0b640814039863e21ea019c7b50856031c35f870f0cca00cc36f9035150a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ae13a90eb0f0143ee00790e70aea0c4c568844b18ee1234004849309221a8c36a90f90b36237c17c8dcb050a0a24738827f05be43ec87fc2c11f4543ee82582c701e943e635286a30e7a1fd46e581f30f5e43b21a5c6bf069524364868cc2a1ef014404550c385be430a87ac0cd229543ce23f87b5140943c60b990c0a1df4024466905ca1db0b8c466884f105543ae15382ad00e94216835813f15124212874c70f02a5439e189847aa1cb10140dd50e388561b7c1d250e189be076430750df89e23fa21ffc3ff1d15437612980c0a1b710b42178203040a12ca792cf250fe1435e388877ea1a725c433244698f6a11a246bc25511ad43461318786a1931afc39845898b12183a862c05712be01c23d3c2670f4e31d2860c4c70da23fd2857c6410b353e563db8f94a15b00440098c1aa13b22dc4065095837602740e0508b86160c3c705417b8f161e3c0bd45678ada159c3c5908aa12708fc03c508f8afa28d2846c60511c12b4e029870d0e1e2b4a00cc0170032306a543c7b7062a1c3c54390608a2f1afc016870f0856311c3d9858502a640d44ff8a4b08ca118c28b8732a10f22e441b88069347268c51150858f3a24f283bc4df089541863db82db0575382e02e8e0a88cf119c15d505380ba31d405d50058c3a1a1a2bbc7c10aed3fd626284489f4f052c05d4fa589b61eb43134e038d7e1cba6a4c7af0f0505d63db82df02e919be41987b31005170e029899d229503560198e2501aa1bb402f813d020635240158edd1c0619bc46589fd105e15f416a8ec309d2353450381e30b853b0e0198e2501aa017c09e8d49020600ac76e8e030cde037c7d34e03908e177407a857d057a320a337c9b500ae389476e866f110a352402f8103027a100c70180df00e601c4729c4c5047e00ac2c082d90cca297c8568fbc9c07389433788851a9200cc06a805f0206380c201898d09d2131c8498e531d863e6e4398f76936b3b746a4866f1a6e42bc4da4edd82063524015803301aa017c701866f1c4a100c376869f0f2226dc82283f5224a292c4da89fd0b6a15f416a8fa508c5352601980d500be040c701898d0cde1b0471284030dda1ee47d7899d1abe13144eb8b030e1e2a5c586884311963e9c399878b1a92279c4cf84e49c0726342418481108e4012581c6ed18ea40ec64980b711aa20f254bc6c1161a20b24ebc15d1f35040e02f8102936b389433782450e1e00cc4c686c100be22144168731148213143c580df0ad119be02f80d5006639ac5ac405f81aa1bb47128033131a017c33789b5119627f4417857d05aa275c810802b029a042c4c5910f0f222d6c34f8e2d09022c0a4ebc03301aa26d44fe857d0dda232c417866f00be38944c689d70056120c54b8b0382a20fb40b388dd1c06333a54bc69f0f22425444f49d7806603544da89fd0afa1bb4465882f0cde017c3dc8e25085e11e4014889f0062262c88787910d3e41041f682ff13ad26d6019898d0cde1b0402f8e250806035437687b907e622144da9021108e3e84015814d2196262c4c38157221e294461989dd0f220aec5ad869f0d3a427421081670f16333c66984370e5d26d671283f3136a10844ebc05f02a204340b38c00936b3894337888500662634360805f01aa1a7c39e80510f221c3c12289bb208a25e45258a41105a1cc4262878b0ad21e1413386f380524332337c05f1c4a100c01980d50f72263436586f320320fcc33784830902211c3cf84db20ea3fe44ec815502ce1084448832b198d19be71280d520320fcc01986f300be2c2c58184210d3d017e712840301aa1bb4019898d00be26d43608d5f0cde210c46589fd207620bc2be870f05aa275c0168a97029e432c4c589872002443c6198227216e099c34c8b4b0902118a54bc7b905122a5c6ad887d0d463fe24ebc0d50dda00cc33788cb105e0b544fe857d207638944da8d5f00be100c4c6848313ae0fb476e8e2d16961c5c13b832b1c06391276ec70f10861b043dc84c7161a40cc399887d1a923fe2586c6c11496293c82288c52242110a4ebc6ed119640ec38786c105122d2c3c2802d021a131c3c58109215a1cca337ce25136a357c019898d0d82035402f84030f7222144eb88471f4200b454b8421029e19bc06690cb1316261c5868a5118661e2c15d8569098a3ef2586c98b130e294461990530e6119be44283f30902196c3374a978f72211c7d0869f0e7a0a243878d5b0f0a1a8c3c590990e620af48a049d79c4a26d444283f301aa017c2018033131a196424189d7084219be7418e450cde39f252ac61b1161275e4428d5f0d821ee434f873d05121c3c6ad87850d461e2c3988a55149a275c54b834f122e0af47fa49b581aa017c01987b91c4a2634365901920de0fcc2108b0b0906120442389b51ff11086210820f08452c2e5858b0d1835380e17f841c936b033426d8edd174519be30d81f88b8700cc4c684830b023b5406a8e030212206c76d914f0b86166431a8ed681ab389420180d5006619bc3db898d05be00a415d89cb139a30cc80085ef14de26d436f8585182620240858831029a401633f85e0936b389420187b705be0aec4e685ef01aa00a4189847908ea003c2be89b516b1354613380b481ab26f47128d51061a311c019898d01aa12047ff4d518f6e3894019898d080626f414490050902) (q (ReplayFast.packedGroup 6 0x24273847f0cde301c36f845d200229d451e41978c5a0e4c1788297032e0ff251eca3d180d1d0641890c28cdf198404d800902e6139c2ea870908fe2fd444187410dbe11748008a750cde22dc47988f70b3e3aac75389551e3d1d06004817317ea060c04d842d0bae175438486ed168e291c0a581bb0e8223cc3c7890b1d5a1c444aa8b13172f203c35d4b478306175c2ea81c10e8214cc4858bb68e8305cc330888300122fd42ea87090e821ebc45a8f728e83198404d842d001205cc2eb85d50e1225543a0876b101e2d1c24446618306175c33080bd091619842948533017a060c04d842d001205cc2ea870908320c1c78e885f0ed6203c5a38f19088e1222330c183013600240b984e70bae1754384847f0cc22fd4601840506de2e5a487c78f1102167c45b890e972f03d415e802d05b21ed415b8caf08bd0dbe1b781af06ea2e5c5ee87d317c5300e2458a4702962182523ca47121623dc4818c031a0e1dac6804c038c8a027c28486090bea2b443d788ab1ee5291e66a81a30c8a027c28484bb1363105407746619062301c36f87b308ba400453a8f968bcf18b41c981ef032f27944f585b7136222fc2f386608307026c2538009085605cc27385d5106211fc32d8c070dbe1ecc22e89ff200229d44048803032e291c6338d05030606040ca8c7f19a9060e2738c2d0306300c63fc645013e00ac28480e5081201640288c7e9a0b04fc1d48d04832f196c0c981970a6630b449a8c4c948f002432d8c070dbe05cc3d9883109ce11fc22e900114ea200c45b809b0baa447c5ae8a47125a44746274a478cb6026c253800902e630b40c18a471805447e004865b180e1b7c0b987b31062139c23f845d200229d440188b713fe026c253842b0baa06040ca911f1a0a3354523c645013e14242a886090bea291c890c8b315a1341649689350552039404f8ad11a0a34043918152a23f065432d8bb7125a2f8c88ec88915a1319e32d911d16ba2f740ca8bb7125a04fc5f1839d175a06243e9835d06b2319a88ec0bf15a22b4c0a94b15932e2c16582851d032630fa582c65b17aa2d7428d819517c224d45db47418dda1c4432d88831d56188c45787bf10e604cc582809b09621dfc3c4804b0e8206fc1eb83ef162a2c4c35d4b058dda1c442168955226a1aec1888b049e3b1c242ea8bf50b3e0c1c42f8f1d15a2196c4cb8f7b8e120c1c42f8a389e3f1d1c63b4f1d8dda36bc7bd8f1d11d22f9428e85291e7e446c78f4f1d97c614742948f3d1e3a446e04d89649ef71d243a380789b5f1c443bf809b15a1167e3c788810f5e3dcc7ba88b511ee167c7534bf58cb6175c2ea87091062083c2d2885f15a21e3c4408daf05560ab40e08bf51d5622d44cb4eab9ef623dc7554bf5910223543b5911b17ea147479e511b8c4622aa6d7c8811ee622d420b8ea711ee3dd440b873d11aa38a445583910c4636bc14f81c0930b1e8438886ed0e7a26127dec05d18ea02d20d0c4cf098a259488d898b130e294461984350622091415d82b31f7a1ec415e887d0341446e4c681730212041c01380290296014c2e180bb029e0a2288bc47f09062632889c57d0afe439a883c64b0ad5413626b8a68a087014482182249ec300b40aa84e9220e118422f86970afa28d4440878f0e6208fc03a841b117929fe4cb8d02882b31dc36486d10d4a1a8c35086bd15a2112c23f8415002a0b643da8c6d139a44f461985ef13a629844ed911b005a445c24f8a7f20720b0444487d710623d840aa910714be15f451a880b07de41327b0cfaf1abe0fb41a74a7f85b231b44e59001139a17bc88787b51402444c21582d9209601dc03982a50d26257c7b08a7f1f5e053c7ec857d01ea28d41b0836d07e21ebc3c78e4ca22f105463b86a30da20b6463689cd0bde445a88dc41518ee1a8c36882d918da27342f7844b222e3182636c7b518d9445e0079101082a43ec7d7814f021a041a88ad13d14c21f6a889c42b0dbe3f2c5438d4ea21b0fb44ce503986160c541869038a2131aec89a81cb0e21441e53990a31f9520063768800a20b182c28451038f721fb2636cc6d14020aea880c57d0b06160426e50fb8052297a875cd0919da14846724a0186160c5481b44a384d243ca0e5c70f04d201440e58c48882b112c63b8a01082a1bb439e86a502660b9400a86a321d60b8c738880b10620b5487d84cf0f6a11fc02584a3094e01cc2c09101144625ec09e5101a27a32e2879c051045143be37687090e0e17a43bf4a01a1f600b42158ad10b0a1b7c225847f08c627fc26788df9866005435f87b3150a330c4b0457588562a6481a82fb04fe139c3c44559a00229d464844a58e32280220ad0fb0aea105439e88df0b4110562ba857d21f600b4568801b082a112c23f849f094a129c2ea8c770d421a8c35286d10daa1564273863d08be16844ff8c33058a3e8465c45598d421af417c90f904fe0a2436f870f09d243ca20ac44b0aea43ec2ce85990c7a1a7c320820d00a22b4438786350afa00542ac878b0e0e31dc20a86bd0da20be42b18ab31102099c03a823f15a9156634f80510dda00b400a87850efe099c358855909d21054384882b078243ba2acc5590ad51056028802d09d2353425a8a07009608c4039807503a210544cb50fba1f6133a106c015001e083225cc78f0f5e12e287dd0fb091d) (ReplayFast.packedGroup 6 0x836429821b01e2073416683370735065e078830505be0bac713408381062f7c156818781ca2d620c1c0530169060679b8f690a223c5c28f8bdf051e439a0bfc0d30bae175423f818102fe00ac27480bf08be3cdc5ef8a990136012c2a88a1301ca3da45688537054a1cb46ac417f8302175c2ea80d318961c240c18bdf009612c40cb8ea5030e322c0bf83f3209505fe2ea85d701a6060c5ef818118961c2402584b1032e3a940bf8cff013a027c0c38c8b1062215460387b3041a247417c806b18ed083636f8dad0f0a22dc835880307220e2c6e7419785522b442f3892d126a3db47b4872b0e5235640368f16830706042eb85d501a6312c0c881851d4a322c18381831ed2147c2958f371e2e05cc04d806f032e2b446ac892d0e563db20c1c307126a0aac213904a830317542eb80d31eaa1c24418847f0302139c2748183060e19841068bdf13ae147c289859f1ed23c5c42382ab0bce107c3a38fcd1eda39a43e983591bb9083662581a9035e33fc07b8e2701de401c00a820d01760a1c173466189ce2154490892d126a10640f98f6d1ed2222428f87110ea626ac0368bde8307060427485d50bae034c23f8183133a13a45ef851f0e463da20c1c0d30baa175c752818109d2139c38481830962012c0e089d70c5b0fbc4cb41838bae0604274883108fe060c423859f135d179e3c787af1ed1060e0c084e90bae17540698c4b0e1220c423f85e70b3e217c0ae83010305179e06985d50bae3a940c084e909ce1c2442981970bce22043d78f6d055a22d424545e78dda2d045a2871112aa41bc35d880f10263dbc1c98e268303034c2eb85d50e1220c423f8f3702e6026c0c085e7180e214c0cb45e78dbe117414bd00114ea430a0cbc5d501a6175c7b48b41168a1c243c7885f0e22255437686bb101e36ba0c1ce2701ee33fa0c0cf37032e06041558182832f1e2c5a18c0712521e7436f8f6d08ba27fc54c815314261c9c29a41818ede36b43b58f6f1d4a0e5c4758f6d03022f7c0cac2ad03071ebc5684181817a07040df89950c4619142848ad10c1222aa069c5d70baa1c2423f818303020a5c0ca80d30422012402584a703822c543168e9517aa065c2f385291e721ebc4818f030e8e3cf2316c4e90a3a146c287899517c22edc1f7908b10aa1e743e88fbc81a7065414b81810306175c2ea862d0cc213a428e851b01a626540e08be1176e2c541f787a88cc318b43848297096210b40ca81810306175423f8b331d2a065c2f38f39120619845fa8f3d0ebe1d9436887df0d7518b63848297096206540c081830baa11fc3168e95032e3ce43a485e78bce21523a4ce950f5e240c4aa8f1f1e79179e0cb8f391062301c48e89290f3a1b7c3d98f3f1e7a117444490010bce29d440441979062242c42a8c070dbe1ecc22e900114ea20240cb88028c5b1c2414b84b1032a06040c185d70baa13a428e851b0c5a26745f0462d8a3614742748ad10c5a267442a892903822f8c4448b148e4710ac42a8c070f3a1ecc36f86bf0e462a14705830b1ffd1c8e36f8792832b0a5c215818103061754384847f0cb62c143a48855180e216c02584e90a361ecc36f8195123a1e7435f8723150a1e4e4ff802d08c51c8e5ad8c7520761bc447142978302060c2ea849d052e1c8c3f087490f2627e20cacea7032a31323c9c51b160a196c07287a90f2638a4170906a8fc30cf487347d18d86222458690328e470a5c2ea87228f272c1407287a9053e1e123a4cc3f032a3a52391c3010cdf439c01b82ea8cc33cfc47b8e94852f1754330418183061754384847f0302318424e82970cc3301c26e865b067b003c5ac4297852e27e4183885f21ce0c4c006800f006e0cf4155821b0f5e1b4c388901107931f84078433d8cb60cf41e482e105da385428d8e28881b107c43743c9880a0f241df878320ce1c442638311152d0cf632d877f0f0a1c343888b5b04ce0a743c786c1051601447ba840511d2388214bc921126a27e487383130f0a00dc3bf829d16b60a2c5ff80e51609060618381830baa1c2423f8297067a2154490892d126a1e140f9829d081a31d414386610a3a146c5f08c4d1eae3dcc025809d0fa6086c6808ddf039a06044d588890831198636f842b08ba3ce44ff85270a6643a47818bd500da26aa206c7b30dbe10ac2748fcb1e663ce479e89ff0a4e14cc3e881191e062f5438687230f250cf614b883108fe196c19e859f08190cf63848307052e217c0c185d508fe19842748fcb200229d419e82db1a750cf616f865b080a0c1c42f88311c2a201c1dc83c5078223a473087851e7a1ebc3f387491bb60cf46a94661852e196c0c1883108fe167c4eb815d035e0834077459f91720dbe36f802d05c2118c8018806852f0c1c0c185d50e12211c603865b17ea0a5c274851d0b3e107c1b786610962012c07a83591f9a2eb2330c7090baa211c6038bf5052e13a428d851d0cb618b6568899d0f5e2f822cfc73d0b3e41ba14bc47f052e0bc6016845e852f17544238c0717ea196c1f5870910622a6454a890f05e23dec14b42f190621c242ea8847180e0fac5fa8a99152a243c56842978962012c4cb826308e1060e2ea870908fe05cc004809b0306198414b830705e2301c5fa841f0e7a167c56842f1860e139c41886df10be1ecc22e8bff200229d41708808852f))) (q (ReplayFast.packedGroup 6 0x205440c88110e1204d41a480d310621aec16b82dd12da19041c5871f0e3a3eec850896887170a3c04180fb0cae0074418870900d6034c40c8815026a204435d834910360b5c16e84190916012c3da884f0716272c85b896d02b6265c320914f07b10e2e4b6814b0832122c0eb80bd133a0374510802900a2086c043826703c90b763da870d06920b0416e8b5b06220ae44e58c33221e276c064813d03820fac5ff82d912fe0eb40298d5086cb1cc46d8872e85bb0b043da8b5b06220ae44e5910f133a1e4480e42d7896e012c54582958d8615e43da82c10fb62984533913d0f320ae480b8714826b10bc256842c81f7020c035881b051e034c40c8815003a03ec4948935052a1ed4427901d0f520b7416b813505b2209c71b89971bf60e5c1c78d6f0cca425216bc3651e8904d6443887f02690a5616b8111184104d61c588bb18ae3ad40868295132e27ac64786ef02690e2e5488a930dde260c14a8c2f021a265c09a8c72852b07bc1fb810d051a0a546078b5f13720a221b2cc551c6a3e1c759810d05b218c40f788c10b6e279216ec2c1111238d46f282d90c221a7c1228d6081f70074147806b102a206440d80d301061c24418847f0f6a03ec2e68c4118a6308462b8ab71446147c16e82d90c6223045af901d0f0a09fc547804b0d7e1e3481a84b50dc903ee3da801d109e0a3c035881510361c2404180d3106211fc086838b0af22b4435f839f0832122c4cb896d212e02f402580f5029621f41b282bd059a1f5c48a8a6105b203ec841858707c2099c14f80870436014413d439f8d7e1ed416088890fae298489e8b4905720c4434f438b8f6a171c5118a25227a27541c58fb905822d243ec8bff14e10e2e3da86bf0cba1f5420c8a70803b0a3c035881910221c2404186550f8a083c10a8305096a12dc2178595066e03c400d836318ee1aec25e90a1003a21c43c787af11023dfa1b1c44708290cde0a388c2851f01ac04187090c6a0a3c1b187c4851f020c0358635068e0cdc1c5839f0d0e0a3a1cfc61d01dd0e2e1c58709010601ac31a8347066e012c25b8414871701ac04187090c6a0d1c19b804b096a164c25b8819102218642238687036203bc00d80e716d50d26237804909690d1e2198599085d0cde03586350c9620644088083106211fc19b80150036039c0748347027a01cc26281e7088e438438b86ba83cf15e40f38a02868f03a400a86870bee17d430c8c1c866f01ac31a8083066e24dc275806b0c6a020c0779005034d065632b80bf17ad034e03580830e1220c423f8173001212d410582150c7a139c21c8599153203a4511897b0c5101ae0418709106211fc03580d309ce05cc00484b50406082c10a87c510c624cc0ca84391532288c4bd867b0c6e05cc27f86ed0c52428438b865305ce325219bd00501dd0656035808301a6002404d86370a1217d425d868702ff10545ac40d380d6020c38480d3009612d425b842f21ce27e4189817f123e24cc3c2877f053e1c5c38c80e50cf619c40d8875c82ff003c19b819502fe1e3c6264337821a0a3e0d880ee82ff00444aa87110d761dfc407863910ba0afc34240d381061c240bf84b7095a034a0c0c15d0b8505fe0c0817f00d6020c87389f9001e34ac5ae810d051e069c4cb8b7501ee02140aa8b9f17160f3413f831117590a3e0bf8197a00e439a0c0c17f17aa439c4fc800f1a5505fe216806b01061c2425a8211042a06040cb8b3302fe3c0c295828f1e7105fe0cb8c3f166606040418709096a08541018211085a01ac23f810d02fe0cdc4328c1b0f5e1e3c79c4337925624dc48f893310863cf474a8f3f0dbe21a417b829508ba281c1188785066e0e4c1768e14866f099c1fe89d704fe279401580510b6e024431988be832f06040418709096a012410a8203085a01ac274851f0a260cdc0cb87c5126e24cc7538c4d032205fa0cbc197126e247c49988431d4e1e147ba828907260bb471441978c323f7c3478196866f08541088f19165a0a3a0c0c0830e1212d410a8211085a01ac5ea8aa709d206045e5851117c20a3e49987af10ca1f1460d418196ba012410a806b01061c2430c810d13ae05fc0c08685032f18ec2e14181842a080c49b891f10862edc5f2839305da2e7a0bfc6190f8a218c48f89330ce21bb43bf89e70e2e04f43ae406b81061c240bf806b096a012c0cb83370a3a06020cbc0830e1201ac25a804b02fe195432b8173030214cc294828f09760d1c7ab891d126a065c0df8ea10c8a14244ca80af072e36a21a3c5b9189a2a2c4948935189e30b444483470e96302a035c06b0012020c0bf8337987e16e4799406b80d605fa147cc390b723c3a0cbcc510b723d72035c0830a1e146c28e81810e12020c32a8657051e16e46268c39125224d40cb8c4f185a0cdc431886f069201ac5fd4337860a215c3e98c16851f1c2404186550cae3d5c7878c45125224d47ad8ea1032e0a3c4318d3f11860e7c0d18cfc851f21bc1a4806b1911065e19e84dc83032d742dc8bdc82ff020c625810d027a1c24041817f096a08442568ad10bce012c5ef82150416080c0e08bff126a106407a8f6905a60b64173851f02e6385a0bfcc4b0106439c007810d16b1034e01890e681071c242ea85d701a605fc630849d00123cdc0c089f921ce00340078037010636b41508763032e) (q (ReplayFast.packedGroup 6 0x1a8c354904b070201c405080950f0204940304631898a131c7fa8415085a1aa404a8ba2856b0fb41f58151005616940478975224a17b415a904b0701054e21586df02a50ad61f683eb056a0af482583848c53131429b42b586161ed416c82b48bdb08fc4af81cb04c5179e1a480290d0219f405f83ed07d616942f382bd20960dfc1c2830b047e410c4af45e78cfa1a041a483ed0b4a023c4ba912507d618a42f3879d0bda18c449e46298cfa1a041a483ed0b4a023c4ba91250bda18a4318cf95119518a68418a130d0219f405f83eb0c9624f43c5853b098a123a2f3c67d0d020d241f685a5011e420c5098975224a02fc1c583eb008219d432584c70a761e2c2f3893d0bdb3e5460345e7898e05442f384e509f638922f3cce90efa32822c4c00d00b201542c490e68b4b099c1348b5b00ae25da2ceca011fe5161e2c890de8ae7131c29d434d8d421a94405433b92aa1d4a09dcc33216d01062eb85d10cd21a0433a804106760d3409d89f908fe11b636f802d0b0a118c851902a82771bb451a8cb10bd216cc3e0813b0f120a1c173904b0bd904ee27f813a869b0cec02085d70ba211fc334867d0d02192c05f8151069a1bb451a85e90b661a941fb84e908da142404d84bb18ed11b63bf87890f16099c29e908901190fde873800f006e228c173434d8d02054433e80bf0bae174423f834d0716002424e832116ea2dfc3fc8b7a867701042e8847f0cfa1a04465833b069a178c873434d82a202fc274802b1f96281c118808d1892099c62e8b5b12ed0cee46587b3116e11fc4fc86df005a16141708fcf10190106340814f0bae1a041f68041124e246c19d908b069a231c41e8270869b394472487c91c9d0cee020891b124e1a041f685d70cd219f40a882710716287c274860b0a120fda138ccdb19a61f2466e40418d020fb433e8041017e054413883130716002424e901d11120c845be893116d90c86072829f055a1e12138c67d0d02010405f83ed09d209c404d85a5069a26e45da42718d0201040a8867d017e19a433a84a708da0c8411f84bd1112091402b8b5b018208ec13880e506762df225ec955135511b61f68931224213a40a886090c1a14240b68cd08643129c33e8681008202fc1f6847f064224e43ce87a9111203945de4321805613a40a880bf07da2b4444481cb16b60c844e9830d08a90c862748a9921063f2c04686ed04ce1e02020c6810bae174433e89f92116010449c8931097a0c8222acb9b069d0d367af8454864311b4190834c897b357c3888d5f047e1d54568809b03e511b63da82c1145e0ad416a85b2869b0b041f6834f069a222409580f515a20c0c22ac5a50839010684585d113f211fc02084338dbe0b6c7e240418cea17442eb868107da422c3768cb10bd211542198e490f92394449788b30efe01045684455a116393c219cb3f065a039c07743f79d263a6c3e48e9c81871a84061438b82ce0d264de85d113f10ce62b985970f710cde89e8f9485bb052c0aa898885af071457b419d8da23f7c63b41959fbe24ca069c2bd1f29020e22a859c80d7012c5af401d803a1c24041813500d60d24069883108fe0b5c0ca84b5096e11b40ce897b0052288c86c889e833b133c0ec80f90da220c44bd8a2914a206747d680e9066e166c3209052833b043426784c512ca1c3c19c81a105aa0b7c2da88110b2a0d5c7e8419581060b5c00e870900d60d24069804b033a03e424982dd0d0e065402980b5051231d419cc10d05b2068216ec6410c6a3f8c0cac4e903290676025808305ae195c384806b0692034c0ce86410c6a04347f58c04833b01ac04184ad00960b5c00e87090692034c23f8657106204344bd8a29145a1e644d382dd0256412c09c900516be310405f851300a6452c05a8c3b029605ac1e9806f033a30a419c8c0c85bb453c077859b002a0fe442180731fbe13140028b5f1882110c28f86c10e96314a16bc01d0e12020c09a806b069211fc09e82d71f5a015c074838b00960fe4039823f04aa257c26282dd095a1b040028443118a293c1cf859b10861e3c708439f8be217f427242dd8096124c16e85990c8206e21c5c709010601ac1a4813505ae3eb4074813d003a034c25a84b708da1b4426780f903b2230c19b859b0c7e1f8c8204337838e20442ca86bb0e3a428216bc13d003a1c24041806b0692034c8a780ef066e12d425b84cf12ca0764461886f01ea0af416b88430b360b7c3208fa30b850b5e23681350e1221942ca82d6866f020c00e813d01de006c00a806b229e0cdc09a847f009606e41fc80730c8213142cd859910862064249886f06222a5c39f8c7a866f04f400e8709010601ac31a914f05ba12dc07780150b36210c0258fdf00e50b768a78635099e3f7c2cd884285af006c07383630e49074e850829881f7086c12f82cd03a50076384808300d6007442e88631a7e0cdc18280fb052a166c31a82df058237346e485b918290a5607480f081f703ec31a86870b36265c8a740fb85be209c4cb896d229e42ba00ec709010601ac418828f003a213c07d8657052a0b740e281c305ae1064245804b16c10b5e0e1801b05a603c214ac65705ae0e2c35e87b5052a0b04188895505722224899438b8832122c4cb804b096e0d8c07742d78cae04d41a48fad05ae0d8a16ec08301f6195c00e828f00d6) (ReplayFast.packedGroup 6 0x99c65c89ed010d09c60c880290cfa1a0405f80031dba1744080827104ce09fc028827d09d242ec609427d8052439c0a6800f010e03c44ba82bd0f6e0b7c2b842718cfa1a040c880bf00063b742eb85d108fe0404835864b13a21e1417c817b098e24bc29f8a13142a2a645268c1306261274873878906420034358870d056a3fe20c8c0031dba0404835867d06920a243c287a30962060e024804b03050406001906b0cd219f4340864b032211fc2e885d718c2129c080802d04e20a247c782f902f631dc262827d062e161423189ff153230cc509853f017a014c05a800f072f034c07843178bd2356a13ec6d90dbe17a43c44271817e13a40a6832116e205a4073811b01dd04060b984e718c210ac253847f20d600b4138828902021a8435586d90dda11843d989ff15a2237c02986bf01de2a1418b80c082030a2483581010e221e743c0410198c200b40b984e708fe41ac35f8101142609f438685e90f662544502427d851205cc2738c6108fe41ac3c0878b0f5214d429e84c5017a31dc604836309c21b541a680f104ca1ecc4a882bd04f90406630802d08fe2a6489e84610fd61a640808cb884e310ac05f8509029a182c25f84bb098205a463b8955069a16147e586df16ea27fc87480e5054a09fc0604191800641ac33e86810c96263476e844b089e113427384c50d421a8c352827106921ed405f8029029a06443c0878b126614ec50990d921960e2e16f8fa08323099c13f808d0e1e01444ba8973224a408c1168229061608fc122813f20960df415e819084e319f44c6844d089e1a9435186a10d7a112c26280031dba12ec273906b0cd2192c284828900a61e043c582711426292c29d80bd056a2b4c4448d5f0e7109c6001906b05121e04499913d04e220ac16a87b5197109c63d98c470b0a15d20c8cf95056e164408040c389a227ba037c897018500ce36583ba800700cc42a81db0066000c368867d0d02192c037898d08fe17444fe8191017e13a47e58a9918ee284c314419193fa1b7c4c6847f21163ffa037c0030066017e630898c8007000c273803300de0644340834902a219f405f803310aa192c02f81db0ba20fb4873800f01de03c409580d3033e26944e641918066000c03788550cfa13a424081db211610ca037c4e713fa174406a4003806619f4001848100de04962c889fc80df19f4001848105c21a0423f89bd02a20e2c03784c70cea017c27d84e505d232d2037c67d0006120423f803300de1a0204acc3313b60ec2037c8970d9621544d589bd02a200a47e482d903a201064ba81572195000e01988550cd219d400186cb112e3fe43dd840713561344037875c800700cc33e86810c961b042638003069202544f884430002053c23689fd11961bb42be882f00820b543bd40958c961a0433e8003069200b454c864b0d0219f40018033012a3f0402040958fd60d22020c7b90b0e423c22f4003898e1b0405f81510a6e284c50b9083118a110c0008003011100ce020809501aa064401986690d0219d4092842d089e1a8435186a9072e145c3c08933127224bc2ce80e7029e05ac138459d80a6007c055814f04e1145e02980d509fe26f445b88cb118e1ecc62390a1003e009c17083998b0a3f1a1cbc2670f6a3f3416c8ff31866053c85941258082025406a84ff137a00cc33e86750902049426384e51cf224dc49c89311d9a3b2c76787cb11121cac6e9836d1a9504960208095137a19f42408033150640e40928a89126222345364125812a0b643da8a830f3a01044de81910cd21a0433a8397218e04921cbc7b520722a0c029879d0e22035427f89bd126e249c1cc859d072e4284073851708da1c4c19489ee8b3b1a9c5958b2915e61d543e582ff04c6184457445179fe616bc23689cb196200b4800857d08bd0e663548b0114ca0d6c3aa439780a6007c0568de10dda1e021cad0a11f590e3626284c708950ad635f872f0e66222411f90b8812b1a040a8867d017e06440198029012a0ad40468c4918ba099c5ad8d4101820fa4444823f06160c8e160832319850ad6340867d0066064404a8975224a42d204ac151012a16940eb89df20720b641d64191808205e2019c041006605e627380d4812b02fc0a885a5011900ce34083ed012a2a2448d888f008219a433e86750c9600cc825817909761d720bcc3ed2096112c26382b5031605e40c885a5011e420c50985370902162403b80290bd90ad61f68c8707320e3c62d8c6f06f6248a0c8c9bd09022f0404f8ce082a70e541c68224812b1a0433e80410bce0ad41f683eb1a9e02543ce844d090204943d990c6824b301c465893c812b192c340867d0082179c15a83ed01aa13fc1f586750d7e2b4c04a823f02a6049435086a5072e301c465880b127a20ac0a7857d0f160b5422584c50e66292c52990d91436041c0c8853a872f353c22584c50a2d054e35f8481098e13940a987b30dbe438c7698a0482a70fac60388cb127a3b443b783971b190496020844e812b1a0433e85e7056a0fb404a80bd00a642e204ac67d00821a042f382b501aa0fb4569805309fe0fac33a80951426285454c913d02a6301c465893d0ec20494227834d005a15f423286990b3904962728144812b19f4020864b0d02179c15a80d50c6214ec29b878b0902113c21683ed1a9e014c06a83eb0d42)))) (q (q (ReplayFast.packedGroup 6 0x116c004849b1b961ebc3bf445b80061e3c32584e9072e116c2628c7687ef000c136840f11020a442eb85d10f1e192c45b873d02aa0fdc40086b105b240e4636913d18662a544ed8913076e0fbc2d243f78e7a000c136840f11021afc01482910ba211fc3c7864b094e0fdc22dc4e9201a14d434b845a894f207c39e815504da103c35f8029052211fc001878f0dda192c26284c718c213a463b81e90d46129c29e8a13142a2a648418a4d18ba3d82253c26d098e131420a8d2a881f09b414885d70ba21bb43dc880b100222dc39e82d5081e1314236c4c7099d103e2e8847f00061e3c325840f0a6a14fc27480bf0fc1103e0b98029142644f420784e921ce003c69480f0881f1714841815503d231245ad840f20720eda207cc2b08361c1c4a442f3908e250a148c2f3009a000c136878f0dda103c4c6844f08961a8c236902109a60a4428588db1b9511b6207844b03b2000c83b86370a121a2c19e8faa881f09b4179804d02020e5c8738031001e003481084fb098e000c3c7863700062d640a6868b0bee17e42f98619183a05a42a88cec872f131c001878f0c9612043cb803b0d2e2854526872f217e21f444288470f720b3c3f742f384da00a4001864b0afa163c2c884e90522120422f900b00750a46274878f0dda41dc4c6844f1102112c35186a90daa1b240ec850909a61ebc10782111b960a9c15087f511aa106c4558da484db0bcc13685d10b2211342748481052109b61cb866b05e600a420780bd08da113402681e9094e09b2261c23f04aa3f241318269061e283225fc0150b5e01ca253c13d0bba11c407a885304c20b4c131446d827a19ac33b85d716b232c400a90a109a201ca207c39705e605540148003094e0fbc236840e894f00a44cb840e88db06c40d981a716d90e5e1cb8197017e0bcc0148003081e1874345858f0c6e236c2ee843380960c82207c1550e2203d407782bd001e005400d8e6b05b225c43da82b70cca272c2be81d709ba13a40c841978006175c2e980d50c6e1a2c2fa861d0a12065a1cbc2f302ce000c1f880bf02aa1c443768b6d153e2a745b9842118f60e5c5bd8853084a096c51943978f921f3c5be837116cd0bce014871105e6102c0288397210626844ba9125029a02fc4c280030c96103c825823301de098c825801507f227bc07285af009626d2207c3f31986067c73590a4872f053405f81d1010e139c83842f38cd62b4417985d10b223b7427484810a12010425d84c113fe2d644f78c33198639aa179cad10cd619dc1798396881709fc6a043978bba2d6451c801501d2039c4f7823309a2183a179cad10cd619dc38885d7013632c45ac80152142134426142f180a2251a148c5910afa0104138ca0703c643ea136c7110dda42b463d90e7086212042848b1e83d305540e38315141e312434e8973204625fa0c8c089011a3f2420d417d8d424162080c6bf0d822632026c4e709d20c4c23a40418afa0bc2001c00320d619f434086750c9604040c8809b00820d2427f8481009a131c2728ed103d2174c61a80530902026c766857d09fe139c016845f140e2a640f18a130a6e02f40be8073021604e43fd89a90f7e3e820f4c1010322010427f867d0cea013427284c70692120404d800320d619a47638585180e27f43768a3519621f042f48c952142183c4978ecf111204a2026c1010cfa01041a484810006064404d84e70e221e7464a8c47009a00b42c287eb13fe400453a874118661e7404d8ee9051236441488711192a421477586f70f2a296452d895714f609b40f483bb10810136388800320d60104144879d0f021b9c37886a10202064404d8c95188e19f41a4848109fe139c33486750afa174c22e89ff1866013444682f2809b1d4c49e87550816103c130806d009a086a020c19109ce0404001906b0cd219f434086750c9602fc01480410ba609c48428397029a3fec2c88267011a25d489283bb01a61b2c4d943bb85823e521cbc57d09ce1204284845f0c06281c118839704ce43dc13f43978f3a1c4483587810b421bb2138c57d005202fc27384c704e21204853845e84e3131c2be8029017e139c835831309f605342c88271072e2d6c3c0878b0a76284c86c908303a20b7c7ec4397898e02fc02881d112ea420c8928a130a761e2c3c0871705e742841cb427184ce09fc04680510e1e25d44b99125204608a411f8245027e412c0ba4041805219f434080bf0322139c08080030c960104138826704fe01440458975224a0fd460990e7001e04040c8809b0bba21540778cc320950ad6095807084e319f433480030202064404d906b04e21c443ce8ffb0f02142435084bb0ea624ac2ee42718d0219f4001819109ce040404d864b0cea010405f827104fa00a426382b5062613ec87381d109ca00c4028906b16b61e044978551099622245e942b58902429c609427d90aa1772138c02909ce41ac4ba8973210644941fa8a1318260c4c27d8ffb09ca131c29d85370f161e0435186b116b60144138885501a61fc2138c42921d209c421e82f284e33c3c3ff8f14808300a405f809b09ce41ac60386ed0b6617a416a814d00821e043c5879d098e14ec50990d92195010616a80290136139c133804101190646001906b0cfa1a0476e85d10bae064405f802904e227f434f85b3062e1ed402882d5029a) (q (ReplayFast.packedGroup 6 0x41ac7fd440f805a103a340c57912aa1354331441b82aa130c20d89188cff0034880467d88fe120c2429064868f05cc591863d068d19de02982890a0a02d233ac0290872353420784e720e919ce630844c8ce300d47f1466b8b221372334c6ad0ab23fa2333c8751122153a330c3311601194e024804b016918ce05e895f0f0d18c63ab8627115e1b2a314cdab0121179e4ae88d68bbb139c04845d786ea01e22e9c88304c5174670680fd1e3116b612986268ab315641cd44a79faa0e6a1fbc8b71172407a1cdc585005a1b7c207817905f50e5e35d8a450962111a1a4c30b0622382a14bc6df0b0a0a5c17d433d8dda0e6a03ec30301e9000e19e807d0692000c1fb84a701aa263427384f90c6e1204345861b0c3a16b44c688470f720e5c2a7c6cb1ff1129e1fb807d0a9e0a241a4847f0ba2175c0b984a7062f1cf418b44a7805a1edc16f840f094e27fa1fbc54f00fa0d2400187b507ee2b442ee847f0136174c83745dd87ee0cf403e80530006035427c86370d16187430c85dd110627ba2eec9ef00ee0fcc201823f06450fde19e807d0692000c44083f701aa13e431b868b0c36186483b8481207d0fde03e854f05120cf400185d10bae177439e831707ee0d3431b809b0d16186463b45dd88fe1ed403e83490006174e41985af8dbe00b42c282df081e400c404459d8e7a0b8c2d9439782020e5a19ec07d0b3a2674029854f02ba0cf4058459d80fa153c144457380e23ec43d78a0882f311fc0bc454f80fa0d240018fcd0a9e1ed42b986df05b627842baca6f186641822b9c54f0f6a01f47e6800305b20aec61989db0ae619fc27c909b01aa22dc2e885d707ed15ce03e8fcd0a9e1ed416c82bb1866276c89e89d313962944426910f0f321bb40298349000615cc36184810aea26747d7813d098a01c4221823f0d2615de1608fec8aeb0fc40a7909b075a22dc13385750f161e3c38887808aeb014c32585750e221e2427386370a6a14f42b884c5017a01ca2bac6c3098e42fc7888ad28ae701f47e6854f0f6a0b6415d8c3313b644f454a89cd0bde272c5288349005a1bb4001864b15a21e3c44086bf0ae60fc40a7909b122e042c1d688b7106215f413385b30bd21e0486588dd15f115ce4ce8faf027a11c426290728ac31adc70f454f800601f41a48fcd0ae6211c3dc86ed05b200b42a7814f0aee15d434c89dd0576426c4e688b70bde433c405454f800601f41a48fcd0ae619fc5ac8561001e153a2bbc07d069200b40018fcd0ae6211c3dc86ed05b2053c2ba89dd213622dc405857d0ba2042c06a898b09ce3f6a2bac07d069200b442387b9000644940ab82b302160af42be80f50fde1fc4658861d209622c43654561908e1ee43658ad100fa0d24240856101aa139c2ba80411ff21fc44ff88a5057a30cc5a44575908e17722b0c07d0ac20d222b9c8b920c24444648454f80fa267442387b900fa0d242a786c1072e139c06a85618ba23aa47af82e71001153e42387b900fa014c4c686d10ba205cc3f88801016a0bf411a409585b622e404a9060899b13342778719207908e62b0854f1d8501f6001823900fa15cc6308103089e11344c6863709e61af441988810ae20b7c48a457380fa08e436f85850ae60bec4ff8c330f6e0b7c65c457389ce13a424f80d489970bec503819f83c614320cbc49f1bf101f611c8029085201f433f8453029a281c0f1819f01aa065c24a419f805208e4214807d08a6281c0f1867f029a13cc0cbc5850a1901fe88a8f9480fb067c0cb86770006035431b857109ce08e416f87b70052192c5ac8cb901ea003c00a89cb139a0af48879001109a075c2f78c13062613ec873875d0afa1c5c87d810b11b2052c26580bd00fe01f41fc8073036e08fc27284050816100c11244cb8f6e10a4136840b00a2022c43d82670f021e2c29e843b0a75065e11c82df0f6e00a40a681970996432a0cfc23905be1edc001864b0ba232e44e589cd2002269460990e7001e2d64077814d017e04ac82583f3033d15c630e868b0279114e22980d508fe103c24a455f8b0a1252270c31309e611d2207c6df0d5d09b63c78572847300a4376826d0cfe053411c88470f72103c39e880b1f4215f42e885912196262c4c3900118661382027c04f00a22582270cedd1972139c34c82fa881f08e4136867f029a19cc00183f102ce10d42108abd157e306c4428cdd03f240e4663423984da19fc11c873d02ce23540a686730cce000c26984e1081e15462a185178aa63b0a270c3f10842406a207c4d30e7a059c46a814d0b4a103c3cf876d115632aa207c5a509a6059c1f8814d09c222ac66e8cef1956344c207829d0e5a0804145895f1935138638882630eae1a944f784e100b201544d444e193de005402c805516dd08e613680030472134e43e888111061e7c26d8990873717a4148423984da19fc0a686730cce00a41cd857d0ba2174c2c584d31f421efc11c44d38f6a042c265c987094f30cc65c439b84da0fdc2eb8ec304da0fdc2eb86730cce150c2a784ef0736112a22dc4370895103e14e842487371b0c41886ed081e1efc09982d5122a412c201839a881f2724850857687ef19cc33386ed1962202c2f487c1052208e606a85430a9e08e2148c5490abe1dfa136c6ed0052000c136829108fe17442eb840f0d7e22041fb834d0bd2) (ReplayFast.packedGroup 6 0xd0c060895f079e00345ad83430c12182c19643958be217d428442fb837e0bec0aa8269209d0bee07b81bf063a00dc37881fd040a07fc0cd878f0f5e0bec3c08ffd0e321c5c202850904ca091444285f11162358a17dc4e90856190c39e85090b0a1b7c30184bb05f616844ff8f1921d243c207bc1bf063a00dc274820503fe0e541e8819b02f61ebc70c8cf701ee310a1e8c15504d2328a1cac1bf063a00dc27486f1040207f4102820303fe2d6c3c386d50f0605543d78925194633441c88cb6837f00a40df84e9072a05541e884c1989225cc8118d3687a32d6c1f48b5b072a06fc26082d50de208140ff830b05d20f4446d88cb0a1235221e8cb5b0de208040fe8205040607fc36a87810a1218f43d7863713fa1ed43328581180e176a1e7c5090bfe18041964395837e13a401482d505ca1b7c2c287b705f627fc50390011866078c15d810b0616052c0a6869d192506fe260802903c20b5421790e70afa17f417287b70dde2d6c3c3850107a2324c18583cf064e0ee415d89cd0bde042c0a68057018206fc33d8394837f06fc03481ba87a31bbc5ad85fd0de208140ff87af0f020f4411e478796b61bc410081fd040a080c0ff86d50f061ebc83547358d0a000a377c5fd05ca078487382d50f0e262c887879120960b540f090e70bfa0b943c3898b221e1e444c38c331f2a0af43db82bb0e6a00542be870f14a2078c53c886903ae00a437780bf22311bbe18580510e1e0b943db82d5040a07fc0438089043e139c0bd88710f5e1e141e286ef100d1cd62fe82e505aa078487387871316443c3c8904b05aa0784873857d0bfa0b943878787131629444c38c3303c629e4887879110d21edc15d830b1f2a0af40eb8051085e130401481c5040a080c0ff8735017e03940e8808709ce087c0bd88710f5e1e1403d8b7890e304fc1bf887d2192226a39ac7b705760c2c7ca82bd080a05d41bf823f10fa201c1f2816102b61cd4450888f0c1e03a488c47358f1e290439a84c50fc1201e45b880720d521a63db82bb06163e5415e814b029a10144cb83e502ea0dfc45b906b047e21f4403c80d0f1e1a4439847878afa00a4085814b029a1a748878791080a265c0dd80030c6a414234ec7b7139629d415d830b062210141f288b720d6201c41b800310c117f62fe81e121ce15f421782d50de208040fe8205040643ec174898b1042208c8878a511a6e2d6c89a86d501821e041a186bd001208fc3c5830b071a199434e87328bfb0784873857d21f6262c8878d3700ad13060f086f1040a07fc38c8869098219ac27d87830f121ebc174906a89831c64301860b0bfa1bc410281ff09d213043c187890f5e41ac465815502e216842c28cf2898313a4301860b086217f401481e105aa071425d84c110e21e1c2be85a110460b940aa817121f633c4650898b07424004332869908c91e1e26084bb086207840e287e10976182c2fe809b09023b1c2c2878705c921c626387e090d3180c2fe81e10de20814101910110d213a425a84850b323b5425d838d1d8d21a638c86030bfa439c27d859b10461e22431c2d9197d216e2c990de909f082413248418dfe1122413c38d1d96121c225481b82e233b237ac0370dea11e240cc5e30cd5205605f80bd0fd520462c885d89003412c08a47fb890226323acc15d05b21d6471847f98d82001422147f78cae14fa1a8c5a700390ad61a8823f05691fbe82590c486cb1afc44483648fd7265c86247e790fa380c44d47e38f723fe23f0c415003d1f7e41190de8e7f29f4001405d806a2564278805d16b631d44de85050f061e2405a8707055a1cfa3e9c0030bb5155e0018eb3177a1fdc61841898fa61f442ab87df04723acc06f806918f2062461847df9d1e3ae46a3872d0c4d1f4683f87d08fa703542a3845a8fa3158c06a41cf839e1fba22dcea31d06116c74747cf8c3a1a223e4ca31010d1a1e2a6809b0f1e255230cc63f11c22052213c42717722eec47f8bbc884f109c485890317e1109e5f3890117d5082e5f6890b17e5062e343800282ef17dc2fc833281d714b428d8bc101362f22035c4ad096a1c0c63b40498092012c09a8657021a44040bb818b00d62ad462580bf00a6412c09c801f01d630641608173016a452c83d82888317440408690050f9218d4105417780924404086804b01de03d400a80e902ee062c31b863b0c6a452c105c0bf16b9062e07780150d0e1864039417780924404086804b042a082c108865700d62ff4625818b02ee01c46178c0506da19041698427083a166c2cc88cd078613c441747c9a00a18dc31d8fe2860b0c14078479789821424029479580e2155c03b4793806219aa3c6c6ed10a21e94254870a8f0f05540b88ce08ef71bb43ce8b1a8e931c1c3c1474190721f1475e82a31ac91cfe3d788ca8e57099c13f870f21e51ca623f84c5152e258a393d045227a08a415b826715190d5e21c800886831c3c442835714820d020e4c0d50e0e1dfa081c47f039213cc08147238b0200b4084898b130e400461982bb0d321ed488b89988e3f11fc242871d89f20352389c13505b219943d882c5148a12da195c55500e50ca6194860d06551816834859b0c0a181c197470d89e61bde24680d48ddf21f41bf46e59866034a36acb5b08a21e2235bc9970832226c1bf46af8b061aae17090868d17))) (q (ReplayFast.packedGroup 6 0x25540be878310da141404d86310902186c72b8ba90a6639522fec2770f42093a213c2130422109c74585130a52149474c8eaf1cfe141425a8002884f084c10885330a6214ac28f8e891cf23a1c00184b50011093e12d80cb055d082e3d0871104d6082c1f7830f049e17f414f829d0536109c39f85d71c8e14ac726473f84d60c3c1f78213042225943c3873f00061bbc25b848720d239123c3c51d0a6614bc74c809b1cfd1cfe75785310a3e39f404d8e96884f0c3c1f7871111462e9c21390690bae1bbe7ef80028bfb084c108820f03fe2824127820b04d61e842fe830f04d20ca46be8b870a6614ac28f83cf1aee1a746bc45fd849e09ac105830f07de09a43d082a91aea41a417d85f90bf9093e070820b049e0a7414d84db0e221e8443586270eae1b2c03c86230c6221b40f985b509e6026c43880028baf189c439832f0bf218c2127c26b04160c3c1f78269049e0ca46ba424f84161e8421082a30e22136c3ab80790d4206cc377420b8f420964105824f09b603842eb8626849f082c38882590f42184413582690f0e093c3138757115205f432185fd0baf175c15745fd81ba0aa432d83f10e7d093e38887a104d609a412c861104161e1c12784e30bfa02f406e82a9100e196c1f88d8b11b61cfe0c58d828bfb0abc20b81510cb602fc5b28b8d07fa1cfa105c24f0e2209643d0861104d609a4109820f053e17f400188390f8a21fc10580bf21a225947f085791ecd21fe26d90568bfb0a7c12c87a10e2217f426d87798b6a15aa2fec29d053e1c4412c87a10c2217f4105424f8e2209643d088b711721bb43c08dcb053e0a7412784270b6a17f605f848a8b6b136c2fe424f8e2209643d08611000618dc265868d049e21ac43884f2884f109c47988f51771109e5f388f71775082e14e829f0f421c44109820f114616d4213820b0efa1de44598be717b22abc55689090a1e2fbc5e7885f101e21fa459c213041e241c4858aa915562fa45eb885f101e144435d874d179916d614f8213041e000c41c87c50b6a2fbc3be8fe117b614445e848a3977e2eec3be8bb50a3614445dc8bb3110f3f84001487f8e9a1aea43dc96710f63adc4798eb090f723bc4768eae90e3084c10788390f8a120c7408f0111ea3be2435c4d512aa1d5a434c315076520f641e8d83120a361241ec909120e36ca403c213041e22e442f8833172236ec6e182a90c86361c470890110da37023c3c213041e1e0c376831310be20cc2748da281c7038c20b82ae8ddf17f43c1469d965e000a308c6cb15dd17f62b787570beb026c4aa45eb8136127a2dbccd119ea242c67b420b8b6e0a7c14e82a104162efa2dbcdb9172a0ab41548dbf1216362a2dac213041e1f1441c8bf7053e370a2d0c62706d601e2265c00321a23f7c26d43fd8c8e19143c243cb861a392a169c3ef1a820b4c2108d83055e0bde13480ca85a70b4c06e84db07950b4e06e82d31a820bdc1e7cd41061e0cc438882fb0c1a17e402a8123023a18c408a8965016209a45c6851f0a62367c04d8d9286632ebc28f852b0a62398c72d911b1ca90bee388832f10e621dc0be875485ef0c3c1948e6c85a707fc3c781d51ab909ae5ad81ff041e0844135428d8f1e107c10b82ff0f5e38c2135c21310d507f6014907883ab084c108820f048a07520f7c4e709d20c4c61541d596b6238a0dfc7170c1217fc3c287810a120c4a0adc78104d22d6a096c3ef110a085c20f8d8904d20eac649883d19b903de1f788850f1e3b047c687af042e107a009c1ff040606fc00980bf029a039407b816705b22da207bc1ff0406004c07281bf063a053405f803709d2009c00686f1040207f410281d50e7a03dc5ad8787068625844e28395064e1ebc417888905a60b044598b9881ef06fc18e8027006e13a400980bf029a075439e81ff04060394102805103a225d44b9815720461e4454d800301ee04fc2768ffd07c2163c091816881ef1e3c3d7865b17cd004e0df831d006e13a401380f70296075409681bf063a004c0ad840501ee058401b800f0de208040fe820504061fd439e850921560f840cd8361223104b6009815b080a03dc0b0814b037e0c7401b84e9004e08140ff86b10e3214240bd812d1c3237d43d7875f03de38744f285b703aa23042f588ba83ab161436f84ca825b0b7c0968fa10afa007406a415b81ee06fc18e803709d206640ad8b5b04d20b646b541998c8a1424305817082b706fc18e803709d21bc410281ff04d5004e07b814b037e0c7401b84e9004e004c37881c5040a07fc0cc815b03aa09ae3c487830c8e1ebc0b888cb0c0e161417085a11c29075635186b116b60914884415b833203dc0df831d006e13a437881fd040a07fc0bd878702b609941228d550f5e41ac5ff878907c21c5c198419981ee06fc18e8037001e0034378820103fa075410281ff072a191428486090c16180c38c84bb02e206620cdc00d00ea068c03b41998c8a09ac0cc88b11166066a135c8851112066e2da81730b0a0b7c2d090c11c1106660cc8265048a0c441988d348333324c060819907aa1e043d7819b1bfe35c4611828d05ee09ac1fe896b13d1066e16f882f0c22446207bc1bf063a00dc006820503fe03dc17d8b5b06860e541e7896103360c9c3c787af110a22c44e282df1c750f3e0df831d006e03dc00682fb16b6) (q (ReplayFast.packedGroup 6 0x1eac02180d70426084410782070f0a114414e829b04be0fbc122804484bf082c3d580430f0a0a6c51982498f560a7c2a38784841703843d5804301ae084c107820b049215bc04d8173093e20e43e2825f0552259c1f3890b1f090aa615482fb06ba3afc1518d6686bb2504151887a86b33c8c4798f3085f708fc39689411e610aa67be8eb70cb2105a12fc20f04261f1441c80d711020fbc45a87411e5e1cb47c44249841613dc02181d501ae000c12483ef110a097c0a88689084217e430d816d19b9097e02181d50cf2035c44283ef04d61c3c1348245061e128c82289d306a604ac1b482a3053635d40fc8d8884930924125c99704510926001820b09ee1a2430e822984ae01e2105c0430f56035c1098211041e081c3c28451053a0a6c03c8259008a091482541d58f5609dc27c8784830b13a433540e3a08a08aa021c04304ce092c12480d704d609a402980cb016e02d41ae811500ea096408d862102d6265c12f81a5110a0aa46a340438496092406b81ff030a010c114836904d6037408a80e30f1e221c28b81d5082e082c15781bd0eca1d7c32388e106b20bec1c043598c3e22ac3dc835915462a845c48b8d0d7624243f28b9086b31ee4109821106b22b945718d9f0d7614643688d93096212dc33543598caa1474297866b15be2b841cb8d8e81c707fc26c80e3110a07541ac45179a42349469182ad0a3a2e021b4c0dd00f108a602181850492035c12f82290c42265c44283599a4e0aa643688b084bf07fc0ea89968453010c0c2824b0492348468f82591a3a0aa415581b31702144c2b540e38f56038a105c87704bd010e02183ef053a0a7c0c2824b0492096403c81b70c8e035424586ef0aa5064e81388e0808708441038213041e114413b805101ae1c3c14e829f049222dc0c98043170608a4040902313b621a20c9c2a1053a0a7c10882070426083c22881850496092406b8245132e01e40c985170381064e44383b2830b092c12480d704260844107820707e20614228829f053a0a8413b820b048a064c16983b2832705441f8824902920f3c1ac8cd716da064c600435981ae0924323816d0c1a048c08d838106fa22ac167420b82a2059c64b418587e2092406b8185031a1eac1ac82ae831b196c1698d82830b0614210904a830b0aa4155842101ae0bdc1248149079e0da4105818511fe0632105c2490552108406b82ab05ee05241e7820a831b2e4c0c68c64830b0f3c5c68c63030a303a105c35f2072082a1e7cee10005052626c814900f10da65c78db303263042125c24901ae1dac3be824b06d20abc13583cf082e0bdc1f584e7116e13e4279805102a200ac81c8a48879f09ac125877d0492035c0ff888503aa0c3c6938d1b10da22c42fc832e86d3092c3be876b01ae0d6607080dd05ef1e3c32d82d31b65092e12582f704d5092e12584f904d209aa125c249054a221c12542a584d609a45d1424b81ae1e3c124877d0ed60abc135826900a6092c20b865b06b1092e44282450a56358a124c0d7054a0a9c15183cf04960924135825704d22214187836909f21e3c5dd8eb9084e14ae4368f7686d30ecc2b587290ad9092612583cf05360a8c15382a501ae084c10782071b0a2b646c18ad7107a1e3c47f8d871b1221b429585510ad6187c458824906d20c546ba455189ee1224470880e8a571f9436b87c51156127c30f856e87671e3c5dd8e990a3a3aba125c24b079e0a6c15182a701ae0ecc12b88850a56362475c82690f1e13e2295c86d14a90ece06b870f079e0a6c15182a5047e22dc29584a304d2408c6c08b8913b602041d9830f04ad14ae31c800305360a941098211016e035402980b5006a12d42a880730f9e069a1e7c3ef04ad0d763238643016d0bee091833284bf21b41c0425987e218b2127c3f107de4342105cd7b1afa2e1c47f818d1afe0dd462f411d90da22bc0b940d784d6084c108820f03fe1c443d0820b04ee047406b84f9129a1e143c180b70d420ff4470887710da1d543a9825f054615441f7830f1c9a392c47f8e50823b082c13b87a10e2209ac1098211041e047412c8611049e0aa420b865b05a60bec1ae87c517d23df429585311e461704779435d84d61e841058277023a096412782a9082e0bec169865b0e2218441098211041e0d745f38b85171a2fa410f885f175e161c1e785a1090225921aec26b0f42082c13b811d04b2093c154841705f60b4c32d87110c22084c108820f00a60d7429585310a3e0f3c42f8ef31e46446c7a143cf8e221bb42c383cf0f021d5431386a50d4e1aa41cb8ef3102e0b64702435d855236cc1accd5d043e39b41ae807085f70b4c32d87110c2220cc376878305f6175c6d98d5d043e39b41af83591efe1f2c6f145d78e2223e429883cf0eaa17d477a43cf86be3f3419842fb97ce2e145c688f9043e2fac1af8bae849f1e841058277049d0b4e001868f0be21a3208ec20b04ee1e8412785d704d6082c13b87a108420a8c15485fd05a60bec1878965079e0474296851b1752026c5d542fb861e04745d842d385520a8c2eb826b061e082c13b87a105a61474299852f12ca0474732809b1cad047602982fb0246047408a80b085a7082c13b85d708420aa42fe82a30f420b4a2fec1ad0dde141c05b45d784d60c3c10582770f421c442fe82a30552189c3ab85d70d42) (ReplayFast.packedGroup 6 0x7fe1ef834304d240e46be41e18caa00a406b84e7097606f4321850903d210bc3b8877d03c22384335800d03fe0f7c1a1826912e235f20ffc1550efa32a4109826909121d3c4df41e182aa1dc4321877d0c1a21dc43a8171091232a43a78269046d06f606b84bb09ce06f41338269038e2d6c3c086d90dda0c4c45c85090c8a0784014878f0a6614b42308a07046205540c841bd837a035c2738155037f242c29988f3054d06f632a81bd037e36fc45c88e911de1bb46de8dbb0f02187c1bc8846837b195406b869d097606f445c81ff0c8a1424004866b0b220f7c01b823505b240e46f6423585ce214c2ef41ff837a23bc47488f711721954021815519b2344c6888853083e0d7c665839d046a32fa0dec0d7097606f4284864503c3055468a41bd81ae1dd432d80430a02002477e81550a5e34545f983df035239d475d83ef071238f40ee828b206d035e06b81ff037a1e3c38881e10dda30ac3c1824905420aa481c8e62855322dc299890b02aa0a9e04681d713be0a9616c83b485471ee44238fa0854307fc06b81bd03c21bb4615878f0e221e0c12488db116e0c2c0aa802903d20f7c56182a08493236c376878f0e2222dc274851b085e0554124830b07be2b14150cc7b05370b643da825f88ce0eda125c12112e1092621780430452439c107866b1046082c41c8c1b041b0b6457e420ba07239ba0f0c1bd01ae07fc105815505c2083412486470c7e16dc65b8cf305fe161417681e121cd09260aa88e10c1a21b40b88cfb11fe33d2106c2e102aa1e3c38884e90a360c4c3c1824911c218340b8820c84930b840aa8647041b32f46a185e6841706f406b81ff10ee2384323815505c2082c28d82e91979082e0218cf50b6e32dc47f82ff083e0d7c67d41bd81ae06f4105820d02aa161467b8f390c8e3e4c470420d81ae06f446d815519ee05c409190391cc9082e0ff81bd1e82195406b8043062630ac0aa8da119ee191c0b8860d0bf2182c09188e10cd6408401b8c61051613942f341bd81ae07fc0de865502aa34243238171024640e473641bd89d20c4c06b81ff008606f43c1820b041a191c0b8860d024623843358229806e0a2c2f3420d841613a418981ff01ae06f40aa842f0086342456485150a3a33945bc849b093a01b41068d130e9a1aec10982e105d232fa109c81f10c5083643e890311f61d5466c8d110d9e0c1c10780370435082e274831303fe035c0de878302aa010c10586cd20421bd4470828b0c1a21dc4368171206e2214689420b89d205540ff8c61073e082c68481710bf2182c272420b89d231841cf81ff01ae06f40aa851d041617dc2fc861f11c205c4689888111f6211c688420b98c20e7c24e849b06261e0c0aa80d700861394304860b00b223840b8866b16f2003c01b806d05163e64105820d1a21082e48488fb19b2344c458835e837b13a40aa81ef0e321dcc3888ca91b66191c0b885150bf236542728c6081af07fc02187850422035c2be81bd09d20c4c3bf86b116b60a2c0ee86f5003a20ac45c82e11c7906f67a08f4d0caa22e447488ef0dda3d2c7a490d70efe187c109884681af07fc10580430f0a084406b822909d206f2114cf4d117223a437682f31e96435c3bf861f04271c5c455421180861e3c86b86ed06261b9c45c84e91e8e241447f890b1ea23d4c74f830710be107c452420b8caa035c3c790d70dda0c4c274804481af1e140218f811e8222e427486ed01ad07fe00186ef110e026631d863500861e1404c81bd8626035e873877f006e0a2c5ad409989d2011437690d70f1e02060aa8cf6808b22e42bf8f3e8087084410980d7008601143c7809903fe095c04083f104b203741148115037a082c12480030dde18d487384e9090a12d476c424987ce083c2748f4111ee3d32107c31321ce11e42be801c837b02041f880dd03fe095c12c8115045209ac04c8269008a0a840de820b8d3a0a6a0dec21304220a6c00186ef0c6a439c2748485096a363a040c1ff04ae09ac04c8269008a010c06b808105560a84156818d1b162e244cb88b90452045437690ab037a3604274851d21ce360c31a86ee837b063434e8d83037a195432285090cd502063c7820b1b0a0a7c5dd80bf132e08a4040869d038102063c78bbb1d320ecc04086ef0c763362105c29d05ee105a0ffc26b0132014413480d70e1e01143c78885048a2b5425186bd0d8241145258fb28133011406b820b05560a9c0ff83ef1abe02620ffc20b00a6032c02282130422083c0ff8249132e15ca124c0cb04ee014c12580b10492082c15382ab04d601141f8865b05a6063404c8eb3043e392c09188730665092e10582a701962002124c20b054e0aac02980cb04ee011402180d71102092440080b48493032c283850502e61fec12f82490dde0b4c125425f91d2240c74242499dee23ac73e420b84ee09ac06b80450f1e010c1058249082e196c16982f71f0222e41d083ab0dda39b4684878102461c5c199424984160a8c13b80cb01ae01143c788851abe422c6b18d251a6607e430f82a48417032c13b80d7008a1e3c157825707de22148458e4d17763ae47cd8426808b097c02181d5008a13cc015820b0a86139c12480d705360544260826a8537105c245425f80860754022820b0a82035c1358207898a1c3c12284a3208a292c080882c808b))))) (q (q (q (ReplayFast.packedGroup 6 0x19602f806300b2149c479890511fe242c296851b00ca01f43c787110a66225404c8e79161e2c447468e9117663a1c321877711c21a1c5cb40998f1e017c03180590a4e23cc48288ff121614b428d806500fa1c44299865b06be0dcc3ab895501d606a404c815519c1026602f806300b2149c482852d0a3614cc3c7895501d6026436286a10e22010c025868709621e0c06bc229041d026676686871e1101f6021807d083e0c1c1ac8f2f1d9a0474784407d9d1e39e4748811d1d0d01963c7806300b2146c296890b0a6623fc293865b00be019404c862300fa39e40c88e8680fb010c03e841e813318945e981af1d1d019645481430c49018e02f800301321a1430d806300ca1e3c4c8406580c6000c04c86850c360b4c02f80650b5a21bc44088391eca3cac62c8f890af2427c2d5885d051d0196031800301321a1430d861d05a6017c134806501ae084403c90d1049208fc387888108fe128c07c89b7098e1b0446290b10885092641390d084233cac5f885130a4a3d2c77d8191872a002206bc2690006010c0d580d71eca36f462c828b0b7e355c10282010f8a3e2206bc26901ae055465440d791fa010c14582050402055468887c51aad019602f82d30006026434285f70c3a186c03180651d72035c0d5815519b1035e7458bbb0a26434474c888121e101960da806506b601e2032c1b5062a39745d885131cca12fc077406380060264342861b0c3a17e42fb805f00860fbc03280d704d20c3c1978d7d00c6393206bc0030322257406b419185a6221475c81b515d5035e0fb833b110615e47b2406580060264342861b00be1e3c03282550c4d026600186390c6e0262032c78f0e22000c02f804304d2019414582010de2107c03486850c7218dc86b4069861e0fbc2fb85f90c360cbc0fb88831ca10196187878f0e22000c03286370d0a17dc2fc861b065e07dc4418d7e80cb1e3c38880030f0a1e0c31c83870d09016602f804301ae0924134805907de0194034841f04020a2c6cf85111b3101a674b85111d1101961f78269008636cc75780638516080420f4059849209a4021805f01ae07fc02c82630f1e3d045a78f211b66144c263828b032210540ef8065003d016602f80d700d2003402c8f211e0a1e3c10884e90c4e32ec43690e7041e22a431f828d1e45016602180d700d2016400a800d049209a40ff80630f1e131c7a08db309d2092c145831321ce083c2488c6103ba3df425c88390f7220ac46d85930631018e034800d00be010c06b806300f209241348627197622a444a82a10a22148c3888d9f1dae1d5c145804b08ee25540ee84b1096e385c170866a854300347a084e90e220c4c873820f0efe18fc7be828d90721622034c06300be01da031c04300be035c4cb80bf03220394034806305190926021805f01ae092402b895f051a01d403b80e5132d0a36021821500ea01dc02380d9009609642128e97049713a4812424981ae017c02b82490f1e08444ec82550bce1b2c3138877115e188c03b424980be035c12483ef00863abc21181a902aa3422124c191051a1e3c7a085131e4106465f38bd70a222f3206bc05f01ae1e3c0c8824b04920a364ec82550bce1b2c313807910e6188c457424984960c3c124424b8322035c3c7805f04c64344313807907e202fc1ba8bb88493064406b878f00be0cc419482630b41064606b878f0e22139c02f80bd0322255422689d90eae0024109c269047e098c015830f2085064606b878f0136064429182131dee1df46a082691b25084e02188f511da239c73e8ef31dea0c1c212841f03520d7c67183a31ca9064604d80d70f1e139c02f8ec909021404014815519d6130c0b881670346048403b415b8086107c1b940d78086035c3be87751f02056c14581dd049238c20adc05f02b6084c2f3415b80ae3c8487888811efe22d44af903706d601da06bc05f1e4236cc13485a51a82221487888b51efd017e06b869d00be06440ad877d0ee236cc134821307d1056e0c8805f01ae1a747c088b90dda092c0ad8db28497064406b869d00be092471880430eea0774145824b042705541098d088497010c2f3903707de0a34757424987520e746848e6d042719141ef419180be035c34e8043032222e4109877d04920a2c0ee82e11c6d09263be88b90d3a092432281551a1d09263be88b90f1e1a742f3815507be343a109c1910f1e010c06b869d00be07fc109823584d23502109c8b915ca36e432188e110ea21b42448db70d961b1448088f91b0636d4183885e83ff07140e3826905162b8a0dfc1c50516071a0c8c78f01ae1a7402f87110dda064425d85090c861914273802b037d07866f5835f1bf506fe0aa81e9158e343c47688e71a1634343a686bb102606f616c8cbc83231e3c388805f01ae1a74273842f0a0200240aa802903d2306c0de8531032225d489282d918d906f60aa8ce307be05c41258e5480db255416c88d30911017e06b84bb09ce195401481bd0efa190c3b88509085e00240aa81e900be1e3c47f85330a5a06444b989c100da238460d866b037e00341348343137e4374185823f0aed01b60aa860d10da05c4673405f8caa035c25d81bd0c8614240aa80090ee21df40f0806d11c217dc306886d09ca05c4689888100bd01b60aa866b001a07fc6548ce504d214bc060806d16f1) (q (ReplayFast.packedGroup 6 0x2d6c07d878900b200fc45c82e102aa099c021850b085e44d43d88705041e1ebc006874b04760c2c12f411ba24a3fca07dc05900c62d6c280876f117205541708d2d05d23312031c26900b2055417080630eda064c1748c9c80c70b8413488b900b200fc04080630ede0ba46b9408182aa22e400186ef0422160c31a8d0680c70c4c13488b900b2010c03187891b4e36e438885150f5e1c1c6cb406385c222e401f805900860a2c6a1820503be38dc3d7820f0e8e390447d8e42807f01640318081001200fc3b680fb0006046c45c82e10242350c71b850f1c39048608d88b900c6020407d804300b2055424e803f0eda019412a8057008601dc03a825901ca068c0d78cde8237018c04080fb008601640aa849d000600fc00480650cd6003401b828b04aa01dc03a825901ca068c0d78cd70a1e334207dc043007e06fc133805900c60194040871106260024383811b02aa06c413d8121220200340078031096e255416282d912e20aec4e68c330bde276c63483ad021a0fbc07d899721a90486217811b00860164040806300ca00fc0df8c1b1072055432a876d001200740908d0b1ed616541ef820a836306fc388828b0406077c2d383150e25048610882d302aa01643838121159633e460d851316f6012c0da81b1096e336c1f7838f07261ed41318665135a4402108c63b0d0a17e40b841219ea2345c28981ab17ed046e02c8081007e1db4133800900c622e441b815500521abc170858314ea29dc00e81d70bde3d447ec8513010d00fe021805900c60194040871106260024217878902361954090819b03fe00fc470863f0c8e05542c18cfe807f20dc43b88750d761d143658955046e21742bc803e833718e434285f711c1048608d804300b20204189806300ca1c440048789085e236c0aa81210d0a17e40b88d4104d2329455c86131835048632a87110f1204840cd8d408243010c0ff88db0e2205c41ef8121068609a44b88d7a8237010c02c80810626018c032871100121e24001802902aa35040cd81670c8e05c41ef811b024201dc0398263098606a41f784030a1e392a0cdc26902aa0f442878ca68327191c0c9408181aa139c01481e906260164031804300ca066c06a842f0e221aec3d8876f09ce02020f7c5c903d604120cdc0d50086016403180650d96139c0c8c76f01ad019626387af09222102031c0590086018c03281438f5e047638380d480cb018c06a814308fe019445c805900c61c443cd8313085e0b6c08e815505d2384c57a8cb50d76191c3dd88e0828711fc032805900c61e6c365811d90660b6c07582e91c1d03ae107885f001e0c12032c0630e22019445b80eb0d962554352831305b21ed481c8c6d0cca272c2be879908fa0d340998a03006e091a075c04300c60c4c3888065116e1e2421780eb0d7644d40e2828a81d70b6403187b901d619ac873820f1072208470740eb8f621ae416c804300b2018c189871100ca22dc3c4826702aa1e2c006803712e20a2c15d89cb186621344ed83ad07e20fbc47b86330a7d01960aa804300b2018c3888313085e01943c48b3104ce017c07586bb05b20a6c70989711042003423e40eb80860164031831300ca0554678879b0d9e03ac31d86411e4e11f41a68655006e00c4429821a81d705546788b3102e20f7c09089711cbd01960aa871106261db446d80650d521d1436580eb104611f400689bf04d225c414d40eb85b205546b48cb504d20f7c11b406591b61c44189842f05b2019480886bb10462bd2032c155103e20746b48cb508fa09a41ef8b7680c7019402c876b01d622e44198f310e0a217c180806281d701643b7876b00ca139c02180d700261ebc10b870505b20b9c70785b31072164206bc7b50103283c6a0406589ce10bc02c804306261dac3b0876f00ca22e402f802903d10196189842f00b2010c5988d9d04d2017c032807d8f5e3502032cd4500c70b6c709405f8f72306c35d86ff0f5d016602f80650102018c02c807d1d9620947838655089612042f085d90b2222e479686190c7a18340aa881a8103018c02c805f00fa209403285290a422f1476c808102aa0664875408180fa0194031805900be209476c86550cb614040aa90eb035205c473f85e10bb2183447b86191df901f603180590cb6017c03e8081098e05fa040c07d00be018c02c8065010203ac06b811d116a1afc32d8f070a3a2f3c0aa8ced132e06a41ff8c3d1062007407e8914823b020403e806500c6016432d805f08da3c1c28e8bcf02aa33b40d481a31d160fbc6ab40eb8caa196c48188fb110a22042368f071d163ca427484130baa211c33785d11879035e7a5850f1e55020603180590cb6017c04d817e80fb1c44032806300b2196c02f804300fa02040758f0709d207bc28e83131b362f3c86b815519da06a432383ff07be035a040c05f00c60164032807d010203ae04d8173001225541ca8757013222bc13140998bfe1824284408180c60164287852900ca195402f8bd901022554339875704262762040c04b00ca018c02c86550cb6017c04082630eae11dc35084b102aa33dc0d4819b2012175423d408180ca018c02c865b07de3a640d4808080fb189c0fb833b013601f4287826311063d2a03ec6270ba63caa032c06300b2017c3c7852711fe14b428d871100ca0cec767809b1e15) (ReplayFast.packedGroup 6 0x11401a842f0caa010c45c8505137a083c7f2847f00ca23b4472806d166a017c0678c1a80db1ee4342861b1e9604843d7854e80cb10bc7a18b390dde306c784878f00ca3d22035c03f008a00d432a883900d622e4282820f1fca3d0c34286ef0c363d3c30a8f3480d720e401f8045006a01ac880806d001200747a887df05b2386a036c03f137901ae41c8045007e217428280638caa3d0c0cd8f50808b12140318839008a22e436f87b30afe200c801845c808b011403188390caa121407b806b095a01f47a18143096a080c10a806d1f0a04b43b78db5074e0b9c719412d807e04b40c8cfcd1cdd01b65a8876b1efa1e3c036414396a200fc10b87071efa1e3c7e68e6f025a01b47c2412d9efa010c473887b1f06107c1af406b8dda20e432a80f7007e03547798b2500d63bc43c78711025a1f1438086bb101e204c77b87811c0a02bc1d48ce2825b0c041838e051cfa0e4c1c88ef70efa364a035c8391de61c143b5876f0f8a3bdc6c98301074e3812031c655090a011407b804300c601ac0678c1b166a05cc59240f7826a2c9a067c78f0f5e3bc40b98f4080d7121436f857f08ba400453a86aa80c7011424286550d8e018c4228709117215fc06a8b25164e3bdc773864306721222031c4850caa018c41b8f4302e63bca031c6c7090a19543dc86e900be03545928b270e161d8435d405f8f72195409a81730e0e2cd47a08a450f1e1c42022c03f0086018c03580d5095a1b4402284b50e121bf402f88370f7202c4342861b1ff102c631c86351015011601f804300c601ac06a84ad005e067431c8635008a1ee42d386ed003a202a035c485007e010c34e863702e61a142fb85f30c3603dc3dc81210162153c067806a82431ee436388451ff103de45c88e10afe165c77740cf906221242bf859e80d7121434e8173016218dc342861b0c3a17cc1698865215a267403540b18f1e1ebc8608eca80d705cc31b86cb0e2200643a9875b0ede02c40d691010b322c2c77685a31901018e242806300fa01ac06a407d8e120482035c6370d0a186c169806b0af23b944408883133a132a035c69d0895018e41c848500be1a7431b86850c36018c77f86151dc5018e41c84ad00d6086463b89550f1e1ebc4408f8880bf0354256805f096a1c1c37e8f490f1e1c4486b88870c721f3419d405f96722cec16980cf005e014c7f187e100b3057c377403f8086016401f84e900c6017c03e87af01ee000c41c8485025a3b6c2568ad0825b1f1410a84b501a904863e28215096903de021805900fa1ebc56880f70086016403e87af007e00ac27484b11ebe012c090811d098618aa090c063007e13a402183f1017e10945da411d8296054446440f780c6035203ec063023a016202fc063007e13a402c804300fa017c3d780f70e0e04843b68763037e050c590812d1dbd050e021803f00b2017c3d787070ff5048627487fb1b1d017e03e8063007e00ac27480590e22017c45b876d15be2b8460d86df05b61edc1cc405f80b200fc274806300fa03dc0218789037e048402f842d167a120459081350006211c59b88ef16750486031803f005613a445c86df05b61edc70e8fc703ba15f42bf82ed000621642ed40f78dda1da43b288b91b4d01f613482670086016403e80590e0e085c031803f09d2010c3fd85a507de107c73d4063807e016402183950132018c10b87070f36048407b87fb0b4a0fbc44288b1205d04b645c805e81ef048401f805900c61e6c3b7876b01320e5402188ab0b4a04b407b4121807e0164031879b0e0a1dbc3b58099072a048444088ab1b82371441c88ef000636da090c03f00b2018c383876f0ed6010c09088b90ff6365a090c76f0ec21d9c3fd812080c7016402187af00c5048656d8add00bd03ee300910481af000c37d408180061762031c059007e1dbc3b58767005613a40aa819900c622e436f858505c232b45668fc704d21ec43d9826e80c700fc01584e903d206640aa80590ede010c06b87610ece05cc02f842d09022b0201fc059008610bc03180290102139c0f4803f0f5e064460d403f80b202043b58063040a085c38282d905ce00fc2c885b2807f018c014808109ce07a401f869d09e210bc02c80430caa38cc41c876100bd020603184f1010203ec5ad81c900c613c42178059008600fc28580fb05b244d43d881c70f5e048423c8475001a15f48694121808601643d7806309e210bc01f850b01f62d6c16c9135038e017c09086551072050c26e820f0b2a20843778e32828700c42e0412180c613c40218059010203ec5ad878904ce10bc16c81c700be0554630866b0d8600344b88c6d053630cc4ed83ad11e223ac12c891481f70204021806309e203ec35887b10f12031c14581df0dea06c433540fb8086016403184f1007e142c07d847520221c1c3d7871081f7010c02c806309e200fc285842f0b22165432a86ef03fe1aec0a187108103010c02c806300520554278803f0a1622dc3af82d9010209a418a83b7053627743dc8157202215f452f40818eda13c4285842f226a207407d847480c70164021803f0a1610bc0318313226a02043b6876b10ea238431f86cd01f711f4383800d0f5e1cea040c8b9007e03ec0aa82e1010204841748e37198a387432d851d12122e940d48e00824322e4170812105d23902090c0630626))) (q (ReplayFast.packedGroup 6 0x3902022c8e110da21d42a788331c6637f44818e3e805f22e400b8011007e104c18182ff13f2422c2c682e1005e23844368877039e20cc6f7402fa1161414189903b065237ca00bc011000600fc021865b002e00bc10b87af008a108c18382ff00b6161c02c88330d962294164405b805e011417f83070086108c1818017042e1ebc388865b07e20044001803f00b6017c0318fcd05b20782031c26300c625544b2875a80c712047af8ef31bb21f2c77a405f8d961ee4149405b805e011417f83070086108c00b82170f5e196c008800300b220cc02d84811ebe0b6c702405b914a2554164405985b638ca022c043002e00bc10b87af008a035402c8f5f15a1016601f80450086005c01782170f5e196c1f8801100060162017c0170cb60fc40088003007e010c212804501aa2be40178059806a161c4fc820f117216347588eb511c220cc333402f807e010c008800307e2196c212804501aa014c00b8af90e0e2c5c58c802f11723ad43b6805912fa0b846fd402f8086005c01f804501aa2be4008800307e2196c54180530e0e2c5c58c8ad1096200bc329804b0eda007c8a5805b023e17fc1998fcd1c95016606a865300b1016e376871100062c5c58c8789029e335c05180a900b5016625889650fc1011632d801100060fc400b803f0a0e1dac3b78eb5031a0e841d58e4b19ae048c0b540178022000c32d804300b2109417f830700be108c022803f0e22005c06a82630c2220cc2c38f5f12aa25943ab40178022000c32d804300b2109417f8017007e018c0a7809f0379018e0218059084a0bfc32d80110006018c16c8ba080c70044001865b00860164212830705fe017c2118045007e098c2eb405f85b238ca02cc14f0cb60fc40088003007e2c6458b8cd700b2141c05580a500b73f740b54059829e335c58b8b191d5e3a5c28f8bb9012e0274049801f07fa047c0b540458cb60fc4008800300861e3c757842505fe005e16c8e308023010c32a804509ce0354008878f15f2005c1699136802f016c01f804509ce0354029899d002e31d45ad80b5006a12d4011c6fd0e91005e01f899d00a6011427380170046452c09e8114804700fc02284e701aa0164383899d00a600443c786550045016601f899d00a6016c008878f008a139c06a865500861ebc25a86710047008c0384017807e2674029805b00221e3c02284e701aa04d432a8043002e0fbc10e82650f5e12d425b81c3041200d44fc86710fc2107c32084df0d0a3aba00bc03f133a016c021804509ce004400b878f01aa19544cb805f042e1c0c383806300ca3ebc02c81b680cb265c4ce8053035a0db4456914a80c73df42458839106e0db40ad910280bf265c4ce80530f1e035432a87af096a00d44fc8671016a190453f86ef0eb2425202dc043007e011427380110f1e035432a8219005e012c3d780530b86194c0af802300e61bbc3ac81c08047069c12c81a51d5d005e06a801d0e1215f44fc84b5005e0d42008c03f008a139c06a8011003a15f42c089f88023195402d805f0022066c2c18f6b0c7e42342cd40118046016c3b6803f008a139c06a87070022060c25b401180be008c02d876d0eca1c444aa803f008a139c06a81350caa0b6400886bb103a207c86f85811c55004600880171fa602ec05a82d30355017e011805b0eda00fc02284e701aa1c1c09a8655107220dc60d801911b6194c25b84b5033a1f7c106405b808a139c06a80230e0e04d402d8839106e306c00c90ad0f721bb40e2880b105634c441b88390f7200fc02284e701aa010c02f914b00960b5c17e82f480bf071441c86550c8206741738b5505fe23c458b405b807e011427380d500461c1c38881350caa017c376903b0f120a1c03184ad096a255410a802f00963f34032805b05ce20aa02dc2d3007e0114273805b02be1bbc63b405b8f7e452c02d83331cee33341d482e71bdd01965a88e6f0d7621e41998123024e452a031c711008a139c02f86ed0f1200fc81d80d500461c1c09a865513f23f94031806516a201b45f485131e461d0c35d82d900d501b65a881350096027425b8d0b12aa0ea435d806b904238ca032c03f1fca011427380d500461c1c34286ef0bee17e430e861b00ca1b2c3f1406580ca12dc025805300e501964aa86631f9a0ccc73340638caa2d5c7c28c1b0dde184c7b3405f8caa00fc45c8f8500be18d434285f30b35017e4fc857f1ef1008e388804509ce0354011877f0dda0c4c37388b9106e12d47c5804b0a3e2fda011c711008a017c03188870c72008c342861b067615e47b185111e25018e02f8711008a139c32a803f1efa147c2888be91e460194031863f13f215fc7b540638caa00fc03188e080cb03540258b510dda019416c88d280cb04d452286bb096e111a031c8770321017e01f804509ce035409a8655107220dc36587b90dda306c46d91351f9a017c48388f900462c1c58b8b5306520d7a011c6850dde008a02fc655169a2c240bb86848047186c011404580be01b4032803f008a00d4282820f00c5017e036806b007e011401a80430f723f9402f91010d0a186c090807d0a9e00744de407d806a1e3c3d78505041e3d22036c045007e20dc7f2805f05a61a14377861d00a6340a02fc03f008a141402284f100d610bc32a804301aa2cd423f805f019e2a02032c06b007e) (q (ReplayFast.packedGroup 6 0x324c3c18b3f0fa20caa067c043005e027481c806b0006211c0a7842307de005c16587c3039e176c09c80cf0b1e05ac66340cf8c4607e204ec05700c2004404e80ab92be02a6825879501a90276030802f002202740668b0281471e94259409f91b619042d9409d96b6018401786ed002e004406a806b0cb202740a38139013e0f3c148409f8086108c0a8888507de3acc66b88b10bfe05b204ec011002e00bc0308b5b07de0354021806b0846027402b86ed0f2a01cc11c85630f0608bc1e5409d910a1bb426c85530aaa3acc3bf88d5116101ae03080d516b6015c00884cd005e1bb402180df027a01cc26c85530aaa07043bf841f0606236c46a90fc80c3005c00884f909e6018404f88850146037c09e806b00ae01c403990391ca501ae051813d0022037c04f809d09f200a42738017008601ac103814b0c9a06dc6359118814b1c3c12284a28147027c1f7809d00c2004427984f7002e010c2118659110a028c45a91171cfa186c34440a39d66150c22d409f813a00446fc801700c2027c32c801109f2027427984830146139c01481510bda01f4825807704720dec67140a3813e004427c815109ce005c2a3807c813f004427c84e7002e037c0aa807c813b018400884f90052139c0b9809b0a9a15042a484a1013a027c4cb80790bda052c0dc409f802215342a0809b00c205cc2a484a1013a32342a584f9005213dc273801702a219640b685ed1a1233ac3968c98813b005c440804307de22d404e865908463aca04ec01707de105441c8011008644ac09e811700f2015c1328209039a107c3e28dd080c300442f58060812f1a5c7df8731098a1e2c2b7406180c21a6400884f9010215f404ad03901270b64332407d805201f2030c061010101f626087ee80d709140e54061802213e401484f309ce15f4138846480bf258c267403f8af21bda017c011005e0fc406f83ef07d6122c01f8002805f00bc01fc6af207215d2017d039005e0254001801102a2037c08e402f9f9a00bc4ee912520c100be00880cd117200bc13382e10762052c27c80b6805f22e403540178022136c02f80cd139e00fc036805f00a60044066802f002e22e426d879f09f203544b7847f000620dc039812b00c201ac1338c270b0a0dba035c2e1075d01863cf871109b6276c2e289c1152a0d4c030887d03ed00fe01f805f80da017a034c4db01be434202fc01705b600bc00b88b900c60ebc00884db0f6e017c032c06b0bcd00be00883f101be00ba02fc05100221e7c38889dd13be27cc887897f044a1a5c11f89e10d961d5a00bc011002e018c02f80bd01be0fc40a8802900d201b40b382d9193e331c659806b03ba0192036c30b062a179a035c79f09b6015c12a862710e627bc59f807680d3005c014801100be037c0a883f1017a018c021842508460804032826309b6179c1af879f0c4d0196008804300a20a2c18a87c9116e1bb4388879f0f01017e00b806302aa017a031c2670469017e008879f0e221bb4017801709b6017c0158063116e1dfc27384f7098601e443585b50c3a026c0018689090606cc0d38cce80c700bc152801700be00ac00884db13be17140eb8a9500c6139c314406380221e7c38886ed005e005c26d80430f0615a42b581bf000601843658c1b13b2436c14540618006192c26988391221017e008879f0e221bb4017801709b6010c21784f30efe1e0c2b4856b116e06fc24a864b054a306c41c85c509a62a54488403f802205ba017c01109b6093a00bc011019a136c3768a830e221e7c27c90d712de18e400180170996098c0a48688802f004426d896f0006010c7d78689084601a2008c02f0022220c1f7803f002e2674029830d216a0b0489e89d3056a3fb2008c017007e26740088003132e0704209805f005e014c02182e7040a01c43f5826306b6056c18a878f11021ebc739405f85b200fc00b899d00be265c00880030382014c0178061132e01c43f5826306b60c544408df080c30dcc038405f807e005c4ce80110006010c02f841f0f8d017e01f8017133a004400187c700be005c18181a501e9017e01f8017133a0044022c003119100be01f8017133a004400188c9005e004401f8017133a014c02280af0156017a022c0630f1e00bc3768011108e1ee401f8017133a000c02180d515f2011441581f307ce1fc47fc83b305fa107c1b8404580c60194030803f01aa0044017858b002e0564022899d0b0e000c02188d50c1e050407c81c11ebe1032030c03f01aa010c57c801702b21e3c01786ed0e321dfc3c1882318ea0b647e680611bd90196008802f108e1f4a031c02f1cd6005c5ac405f908e000c05a81730bc1016e42387b90fe101663da8fcd0575011600188db02be141c324402f80b200fc01a80110006010c17082e9005e1e3c4fc8505137a16341078af900b500be17482e1007e00d4217802f1172004400180430e220c4c4fc8505137a1634107849b093a011416b841f00be238443a86bb0d9e086c143831c80bf38dc720883311f62294721402f802e0044001803f0086085c017878f0f5e016401a89f90a0a1634170820f00b60bfc4ce83b304b2070202dc8b91c7a38c471c88e111f621b471d405991721562017c8b90ab200fc01a802f0a0a083a017c02f008b0044001803f13f2163417082e91172011471b8e011212) (ReplayFast.packedGroup 6 0x1cf40a141238006052c0a6815881c70144387815b0246038a0adc6c3085225d44b98469129e293421d8fbe828f2acc4cd4143800621f44408c07156624ea071c70f09021ed43618429012e292c52790d9074a251c1288459087a042c3ee82b101c5025e001847f0e6e1cc404b84c5087610dc3c5871a826b000c13c41278b220202076c66b006e003c2c887932096000c20285df01da122c4288853059a2d82089c00308fe049c09e88110d86000c23f848101be07045ff890d0225049e23f80d509ce049402b86c319862d6c20589c504fe272c444834b0f160304528843720e504960a682c10f6a00a402883110572272c88781d714a21e440e88091028e1c444f141178d321f5a089c00302261942067c405132e122c0dd80bd201d02c635083fa80c3033c0928117016210bc00888430f7200cc18681270afa165409a814300c200a40aa90fb1906262c15e8799221e040c17a8d37098e3eb43fc80e7039e05c4445832d1991018608b80b100221ee442180330286068c46e8127026a164c2ca830d024a26f402e8d5f02ee056c3c587a3034213c442187b900c1068638786c1098e2c343994061885e1b4426782f509263fe44cf82cb05ae222c03081d282b702c42828011022e1ee442181a3119607cc3c281dd1e49050e08b80b1024e164c2ca84f10022210c3dc80331196068c55984f3028606ac46e87850e2e1c640ee8df705ce0a2c42782c2826b11bc23980d4824b045c05880110249033e00881170193210c0ed40b1824e15f40088117108602c400182d903b6009c18680c902f227fc5038c3303c60acc08582bd029e28ea064c0110d320aec4e685ef0216053c06440b1826a033c88b8011022e210c3dc815b062a15f400882d9005a1c8c4cc810d0dda1a6485b89cd027a17bc8a7810b0b3202c4064415b819e0c542be8011022e210c3dc82d9140e078c4ff8c33005a1c8c08582b3021a052c15e82f5095a056a067c117019e04d601691170afa004408b884301aa139c31e845f0b3227fc61981db16920af414a40cf82e6050c3dc8135095a033a093c117002227f208bc2db0f6e00cc0938313034210a4360903920c206bc0598a8714f2045c28289f9207615f484e411785b61edc00886650afa160c08b41af8342049c17482db006606c40d78434836300442be87ff0b061ff44fc88551c8237bc0aa88cf07be33020d7d061139a17bc4e5910f0f321b0416d87b70cca00d462385051abe11fc3d38053016a2674066902b035b131c40241a1824e0c4c16d87b700660044368898d099e1c345fc8173098a00740ed830d20c219944e58d5f221e29443d381a10d221a5c7df873310fa1e2c7fc86b10f05068600886d117f22634093870d003a076c1869061016629e43db82db0cca27e4630817306260ba44068809116e40ec30281a10b7e379a093c7b700221b7c093898d08fe3ffc2d7830d1062076a093c02d085606b423f84830902114c8518126835b1b7c81c8ffe835713cc2d84027804e00b433541a987d606ea0d3c30b061e179a019c011112e1b2c4d581a70066272c16c906105661ee442182bd0fd9069e18a830d04a504b606981ce822f000c51f4033825a0c54008803310aa000c88788970d9626ac3ce8711129608fc4a288b71196045c1f587b705b6069c1898505216e1e0c619826713b60eba0d3c0110066000c42a894b119640041cd41a590aa062600185e0825b004444b86cb04aa26aa019d10f0022225c3658033135608fc12a871100221e7418a81170a0a406416d87b706260c5483080b314f2045c01a850522261dfc3c188b704ce203434b8226822f014457d40338022225c36589ab0f3a1c4411f812d022e00ca096c483090a04b208bc6df0afe4004887845d08c6062427380071f9a045c133822518e900ce3dc8011108600ca0d1c6ed119620aa0cdc47f0906121c0cd419d88521b0c2228c71033713d406a419980a643d20bcc46502f2118a0c9c47f090e11320c8c9d50fb205be43e888302dd06362b781730ad5062636f802b08c5057e388815e83072a243ce893a82ef11fc24289bc82df1c443ce833a82db2a241318fa482d7099c112415f89b61d5a0adc68302b3037c46441478f161e7c3e8870f06c9050637681410fe9050e3768b5b0d3e05060088e2c82732d6c2d88789002209fa096c79f0e22135419d41278e3a055401482e114e6042c2be84e0824702f404441218afa042208fc2c70ab9047616c85810cc9045e3c187850db21bb445b82db0afe375207cc49f20c903de0a5907c819f1b4403540a5862613cc3c1409d8f3e34e203ac95509aa1a0424f844880d71bb489a406188621c6435d404392b627ea017c9630829005e86f8fe50b26183a008c01700d60274122830f110a0fbc19180a500a60044066806b013a0ca418783ef00c2035423f802f002e010c3dc805f152e131403a8faf04ca108c36981cd184a043484c40a5802e01ac04e8245061e22141f780a5208a274c22a409da0961a5404e40a9905604cc418857d0b99027621a80170d7e22040088061015208fc035870f0f6a031c85b864f15cd01ae030801100ae02ac04e80170022010c1f7888500d6108c06788b50312155a067c09d0022018406a84ab095200bc3dc8847019e03dc36982d10fe103de06a8b5b00ae1bb436a845111aa)))) (q (q (ReplayFast.packedGroup 6 0x194001844d0d86139c41987b3008e0144014813d197224544e5888303ae033a03fc7b300fd01d6015800b01ae019622681930af20a0a005c02b008e0144014818f00ea101c3ce906b112e13441178583032601940058083095a035428486371dcd002e0c78429000a002c08c4075805205ac01580b702e61c440c784290d96011c0288029062604644e589cd0166443c32f85ef14f2077400e850d0296053409e80750006126c24e80450f8606ec3e980f501ba11bc168821b050a07941e2878880eb1edc21786cb05be011c02888370caa001440480750cda1a5c04287150459077618982df005215f42c190e72022003c5ac814d0792071205bc029016e05ae2c286df02f203e64ff8c33023102de06a84e70e221b2c0238051085e0c4c08c89cb03ae02dc0e8813d031237a45ac40b7808e0144014818f085204644e5865f016e0354273819301f202f405f8005173904663db82df01a60aec18584032096098c452838281f3195421489cb139a213432f84d70a6e10fc81440b78afa160c040409d8afa160c13e40759e762ce41408f3b21523d0a015c04700a200a426d879f005611fc0b3809d0f6605ac21586df02f227fc5038a990462288c03a8191000603e42b586c3049e046413382210446411c41980b68323136c34088350b8e172c325810d01be15aa03ac7b30056059c23f879f0e22136c2a4854d01361de407c802f00ea098c41a85cb03220434895416b813a1ecc0b3847f0f3e1c4426d81dd092a002418980a50d861a0441a8fef04ce134c3ea8a6114d2420c26b824f04a9027623f879f0e22136c02382df0d9602740af823f0f6e100c15d823713960294887816a80571e7c26d804700a2035483284e709e6161436f81df03ee000c091802a83ef20d4241823a83bf00a406a84f30b0a1b7c0bc89ff186613dc27390650f3e133438884db008e014420382bf03ee034c44890a122320534103802b805602f40ef41a780220edc1da81a707d6264a164c053095d0a965ad878b0f1e0a92157c40504ae09d406e87a9055d004e1428012833711fc0cd844c858b2a6486c839b020e00d42828fa6856b1c1c25a42b18d5a1ef42cd8fe8855b033433883d3184d0aae11e870f080a265c1be837f047e21f4711889a855341ac3f440f181e20b2c7db41ed927a07b449f42a78bf6180c284429ba1da086a141c83510ba3b8a0d4c12b035102de0bc89ff2002408c53a822520aa200a011c0d5016e012c01184b084f70fd40bc415182a22632139c2d3186d076e188866082a305440ed4255a20e171a114c2c10b5208a210ac0bd0fee26720e3ca890979059e2c1855e82a300742c1884282371c443ce82ee811f160c4a94077850609cc10d40658c96195c2644047808e00cc2054047808e102c5418029038d011e02b8255008e04f403b84d109c6102c008879d1506019427384e90626435c46788c70eb9011e6a0827b08162a0c14d8065017e054402387ef07da0b840b38b6916da0bfc176404784d6102c54185e706163504133829b0f660194072804b008e0854047811b12e90a9683584fc8537102c14d802900220a840e3c2d900ca25740e3826513da106a150c4e720310a6e390801118ea084a032c06508150a662168724852b1bb487c40a983c202a2149c4870ff10a3e2018322834309140d0428d8b0219d2143d0cd019900ae015840884f31f9c544427185360182137c14d05b909a60f0833c84cb31b4030425f8052320a12cd0171785094e014889e849f1bcc06641d1805207420dfc011037d06ae18981aa82df22240b7415f8f3e057a125c72b0511092616786b683931b9c0e44195832a000a123c6690f7108ee3db85ae8473078487742378dbe3ffa11ac4e7212108be0018a1c84531afc32e42278006284210ec1e11f8501ee03d81e0843342d403041b583c206d2081d1170205085e23f87fa842b139c12542138e221dea108c65301a908360f082f28387070c510413383c204ca105c1e1105d08260f0882a840f1a24001420583c2202a058c1e10161080e34e8542840307841a641ff83c216ca0fcc1e10bd107a6361883e83c3232c008873c83bf15bc04d856a83bb123422641d38f8238ba0e6c05309ea033461383dd0ce1072e825864d1485034625580d0837b06f408541c580062aec08541bf800606f60a5814f12d906d60018c07127506ce14484f9019a02d20d8c23f04c61afc387878f0e6106be526807300e2131411f82631f7e418a0bbc0bd017e04d20add05b0fad056632d87970c7a191467f845919c505262d98a0b09d9038e001840510c1025e00180970296053487240978902025c02ac23320ea1e7c27784f704c6136c0a2815f0c4e005402a86a5115242f204bc73d0f6a00a4240870f0dda050c02886c3000611fc26680e312ea293c04480bd0ace025c27b823f02b204541fc81490d461ac435986b514c5038e014848102860144361842908fe09444a7843d01aa038c3ea84f7047e20c4387805109021ed436184290052056c4ba897302ae0944234894f2046293422c843b087a042c39787dd1f421e2c15886b113c608b20adc4cd0dda00a40448159017a1a8c35886b30d6a17a408a83f90292162c14c41598122022413380bd1fee01e20a1c00310fa2204466845681c711fc093848102460354273802901c6) (q (ReplayFast.packedGroup 6 0x52c01f86bf00c631842638cb9139627343cc85ef088600042864063821a195c41a82c5178d00fe21a80230a0a26f414483130016357c012817b007e1afc444807507761c3c60f403f80460a24282800b004a05ec4de847f006a0c4c16f867700ea0d2401f81a113963184267884d098a085201fc7b706920aea012c023006a033433b402380ca002c01f801300c6412c01180d5004a000c24e807b20d604fc03f83210bc6083c49f80f506ee11c203fc49d0936412c157806f823e03d2012c02301aa11fc031804f20960b7c032800b007e004c0148583106a00740378493092200946e381eb12f5009641a8f9d20960b7c202802501ea0b1c16682eb0436095c697406f906a160c014800b098e405c0f389f10c96195486c826f0a19008e031804f209600fc273800900fe05dc06b806f0046052c071407f8a02002427380631f3a013c82582df0016019435f803f002600a42c1883500de1014041802501ea0af416386e51f2a01fc175898714de25cc4e581091f6a033c887844f089616f445b824b02fa065470340258b06412c16f800b047e090c12081751396273405985ef14f20424816810f02221a6c37086db03f6009432f4083906a160c014800b098e405c24381e713e2192c84180ce80c70b7c032803f0626002c66190ff227a09fc02b8b5b054a0304530823f0262018c41a84c718c20e32032c00b05be1edc189803f00ca035403a843500ef100c50c879080eb09fc1358b5b0f121e0c57c906a80cb10d4032800b00122634360803f21e21edc16f831308060aec4e5910f14a21e4413f805716b60a94060823f0e7222140d240658012263401f800b21e2140427387b705be160c08180650576034c1858403009e01bc155824914a6286c01e406f829a02fc01140658b06002c4e589cd0f3217bc1498dc71d8e04f4828403f801613cc38680d50d8212540b38065007e20d43d9800b05be0d2c03f904b00de0af44c38c3313aa0aec30b87d480cb0b7c032843480df412c0148dc70a1a0d9c6b6406d80ae02aa032c7b709e603540b3849500520c4c00584030576272c4e6910f0bde1e446e3850d047a04e409e80df02960efc0db406380161afc44482c10e7241b47ca402380521792005c047001600cc3d98023005a161436f8179027627fa011c00b00221e74388831300461414036877f0f0622dc13382710057052c0a78fe680470c4c00580110f3a1c4401987b305c2011c0318155004600243bf8783116e233c6a1802b21ce0194107806f0006069c72c89dc80df002c0aa803305c220d42cd8cc10c0e05c2032c00b05c200443ce87110626008c00487830efe233c0238d430056439c2be88b708fe00cc24a8fb513460642011c00b00661ecc023802301a900ae0aa8047001a00dc145825b053e0a74038904b027a09341f68cb28047139c507400b95a2002c011802b00ca0e6c7c784f913fe30cc240823b10620eec84240658046002c144868a805701bc032802a80df008c00586d90512046a032c18f0046225c005839b13fe281c61981e301a601bc0cd8065095a136c7d7810d13e901be42a81ce80cb16140418eed1bae27d411b810d06160cfc124402b831e002c0298023112e0b7c01a87b7005605cc0c0806500ea000c42a849b093a01bc0e7812d1fd20b2c16880b30afa01dc53c80bb016a203406588b7043624fc1e181e480eb00d42178049021a195c25b86eb154a3fa45588c21003e18d4818406582e600d40298897019a1eb47d28497093207340cc80b504c20f1c03b8857127900ae01181a5001603542818023013a225c36582df05621fca011c00b005611fc01187b310660a24388806504760a24029803506260024107818105be1e2405d82d30cb60f6c71940658e2213e40b3879f07ee029436f84a6804700ac00582df02e6014c0c782890e2201d410880b7044e196c032802d0b0a0e6c0118a070296067a032c0030e220a240298173006a0c4c05d878907aa0f6c45b8deb0692019205bc4ad096e0c4c3a440758e22002c144802b02e61e7c1fb85590149019645282cf0172073c2ea82468057002c06a84e7005620cc14b89bc8057002c4de80f90735002e02380510056002c032879d20d601d423f808f081e13a4503823103a202dc2c28bff0006007482e40b788fe103c54c8a230b0620d400e84ad010625947b886131e36149c2e3408f862600247f7407581aa139c032800b0f6600ac023805105be01d40e88975224a330c7ca82bb2096098c54482bd068901d616f80750006002c22686c300ca41ac3ce813d17fe11ac84b883110fa245203ac00b089a1b0c41a857900e90216042897b20260742042c5790d8600a409e9119057a1f6c5308a6714d2420c3cc84d7202a171c325852904de022203ac065001601fc15e82c12096098c4334065801600ac032807500f7000c23f883300520b7c11d80090936127404280eb0cb602fc0a68d0b17d238cc03d8320810b20cc23f823b18c21b0c16f87b3027a2d6400790e70afa32e448a89cd110617bc071814b0a1901d623f86550b0620cc03a825303d6023a03ac583027a01d44b28613082a40a488c8a23057a0cda03ac58310661b0c2bc902900fe288c16090d9227a098c1b3817480cb01d406a84e70056011c028802900ca05342bd81d080cb0b7c06a802b0016) (ReplayFast.packedGroup 6 0x1ac282809b0e3a1204273805f087101ae0058001004a0044376901d09ce011c0148155189225d4031d1250431017e4ff8c33043100c60188579069500c60308025801600c40018063004a0914387805f0d7e222416087b519860a3c4e5913d07d6294453087310fae1e2c41883bd20b9017e000803100c61bb4106801f00be0a24035821700f605cc080807680f7000400580310b16163c01283110dda018c0bd878905f2068438b87191f76412203bc0010062007c10b8847000600941888063048a1c3c0b990f1131a2c3454b802280d7000400580530dda1ee4423820905ca075438e81b301a212a400780f080bf00043768031041a15f4151801f004e0094031879100ee26dc34c827a807b00b41fa8251022e05e2018c00b00c60094122870f00621afc444834b1986272c8878a51049640cc39884c50f1605f433140318002009418880630f72040c01e8581006201ac02f8843003a0d044c690c11619017e00086ed07160814391810d027a26748a789d71eb21662018c00b007a017c018805305121c7427c87850422028a018c00100be00f42c081030f72009418880630f2226dc0ab83f51536104409e80df01aa00c442180ef152e1314326403d80160004081802506221bb4031803d00d6014c144850510b63f9401a80bb0f120be40bd81630d6a1c640d0829880d700043dc802500c61e444db904502ae292c1a0884307163e8c0478a5c807b000400581030f7200941888063048a1c3c37684cd0e1a13cc04a84290d820354014879100a2125c24c89b7137641144a78a2712f2292c0188831108621244428a970e62131421f878b0f0a1dfc1338275050a1c5c143821b031a0b4432585cf0b8e04342be86791a7a4462018c001004a018c3c889b702ae00a4376838b040a3e8c047857d057a04f406f810b223219340a58553037100960008063138a1a7c02b8b5b04fe100c3c584e7018208fc01880250d7e222416087b51986272c89e8a5113a61cc439c83550d2e1314095807b098e0e34247847f11a100c60008b5b00ae09fc060823f0d3e139c4e2878b0806018c01e86bf11120b043da834b198615e44e5913d006240045288a610e7216ec1ab838c807b000434f84e7138a1e2c11e826b00ae1bb40818173131a01ac0168581087227fc5038a991386078c509803d09f201ec129813c807b00043dc84c704b200f429a88430b7201d203dc545210101ae000800b0f720c9c192869f138a10bc02e84f309f601ac01486c70f5e210c4fe81a300fe0ee444c81cf127e0af433d810d00f502762f781c4812b0004066805309e200d427a8c2703020ab40cc810d07ae0f1c10583f31849023e086831a8107125c24c821a80ff00042c985950c1d01ee00086ed071601d482f82b280eb0004104820505aa0482031c00100c62b4451c807520de026c0c440758002018c5688a39008e0c4403a8cc30226272c80081d700f601fc27480410fa501fe000804700a21c44013879f20ea048c4f185dc80f7002c0008063008e0c4403a8cc3227a29844e685ef004e2b443618a390b2219ac0a4800f05aa2d640a681c480eb000437680270d960a8c735820d00b62d642be82bd029a29ac159406380021c5403182c10f6a0ae44e5900100ea41bc0cd84e70872141203ac06305821c543da82b9139640043cc8065007e01d4262901512c901d6000806305821c543da82b913964004032913d14c2011c309807b03d201d4150812480f7018c30982c10e2a1ed415c913d14c211340b7808f10721f6203ac00b00c60b0438a87b5057244f453086c303d207d43ed879d17fe21f4418893c80cb19f4146406380020064856810300c60a2483781b304260b240b98655021a09ca031c0010206063c85691010e221b2c38a804700c601d406a806501f60d1c04c81db183501960008711215a44040c786cb0206018c03a8e6b0dda10bc8738c1b0b2a2c040328213079a082a03ac00b00021bb43dc8173003a356c0e48209096e0f041eb8049009613aa032c65502062c942b880ee80c7000402380510e22057c3cf9075007e08fc4f184111fe2089201fc00109e641d2018c00100162d6c13f869f138a1bb47fb854b08950096000884702e60622011c00b0e6e1ccc43e89f6803f000427885910419002e0f0800180160004215802d0b0a1b7c0bc89ff140e078c00f8023004a43a45398d4e804b0184011c01f2096000401685850dbe05e44ff842b00163e748748d56803f0b7c000802d0b0a1b7c0bc89ff18661edc20182ba8003002c000801105c2008c01a89bd0a0a27e423f857d0f6e01847e682bb0d7e272c4e6913d0f32443c2f789d3004a00c400f800318c206b40de401f8046141401a800100c23f3417087b70576272c3cc910f001610bc89e89d3004a00c4107904b139a135c174805313f215f44de847f106a2bfc6f7897b003e267407a836107f100c68258053137a1c3424a87950d260672012c0531abe0b0444487a7069e443405a4023807e008c00087b7004a02543f7826b0afa439c0078031030d00fe011800109e601b4012c00b0f6e031a011c0250016008c44486bf0f6600040aa802905c2330c16089cd227a17bc53087510389009600080230f66160c04a402380c200060058023006a0a244de850513f211fc2be82df004a014c0c080bb0f6e))) (q (ReplayFast.packedGroup 6 0x644ba8973210623140ab83f5149a284c37c8501001200ec0258039021a195c047825305aa15f40588fbb0892062c0028ab7129d00e600380090a022c7483b80388097001c0008021202e032201dc0210f1e008c4c688810d7e0e3439740238caa121c01d4019800e139c01080150062412c01781d10c6e2c7400c867b004602f402580390f2e026415390e100e500e6000800709f63f5c01c404b804200c400a84e7005e074400c867b0136121c2638a570016001c000840520963b4463e85651cf1008e005800700020084018801509ce00bc0e880190cf62c74202864b0dda004c825802901160224133814b1ffa08741f281b705aa0c2c18f80dd01b2008c01f8e710f6a070c15d821b1396212c3d190010e161be400440238002139c24384c70a6e284c50b8a99118a10e480b84fb00fe27f200cc007004218dc1018735072a00241c6844b10de121c2bc8ec4802b0004010803100521c444c280191ab6099c1428023009e25d41fa8065002a25940028429129d005600580070e22072406a82632096008403c89ef0866012c00a811f2231013e0038263209600840148087159e03ba011c00b0002001c38880191ab60a140e480d5130a412c0a5814d080a06dc025806e8033001c3888021032600c401484e7003225d41fa8a270df200242268429129e00144f7866d001a005401187b50af244044e380848033001c00084e704c600840c98031209600bc3258637009e02f408a807100f2440400c84c512ca008c0f3404f80160004003802100620744202802f130a1c443768263008e412c014808b0112099c4f1814b02363ff43cd81b70e6a0b9406c88a9023e0e1201fc00702a20082017c007004200a40e880ce8043001c010801100c205b4017806d0f6a031a017c007004200440b681550052139c260805c8043002c00080070042065c01f84a90956026c01787d101c207cc3c281c3050a047c10d82e310a61004184402f8002001c0058021032e00fc04d84ab09520154017805f00ce134c09180031f3a013c825806b00d2163c07a80ef08e2039c326836d06ee05a42aa887b1a3101ae003800b0e1e1ed4825883101de03d4238864d057a08fc1b68361098a1c9c8854069800e0004100859d03f2070c0a0403f800e00040058f9d00420154387805f00ce134c0cb86c30246000c027803f0856412c01480d509ce025c034806b017a151c044897512e6253c526843f0e5e3b244798ed080d70004003803f00be00840cb904b1f3a035427380970f6a019c269842b00d600840404069800e000402f8021032e412c7ce803f01aa139c04b806709a61b0c09187b5009e00a403480bd01b60384044897507ea094402087d5106207fc100859d05ca070c3c6821a80d30004003803f00be00840cb904b1f3a035427380970f6a019c269842b00d201ae02089ff107606ba034c001000e017c010819720963e7401f80d509ce025c27b802f00ce134c0918069191a01e40b4806b06ee339a035c007039501a6003800100be00840cb904b1f3a00fc273809700ce134c36181230f6a013c01484c50a8a11044f887992106299c04887d513c620c40fc4055800e000402a403d83a6183a017c0072096037c09a4021800e017c3da803f209600a42c08021029a2a6c4c590d92002288c032803d08fe01a42bc802f01dd01a6003800b021a172c0f7807b1062192c0a3403d807e008454d898b2002160406a8411090637e2010c007001600fc2c0805f0f6a3e74027842b209600a4202806901be01ac4c78a2b0d7e1c3c0db82bd1072052c3eb803d14c225d486c913d05e240d4082810b0572008437186dd02220b5418583e10e4e099c1218241010e03144c081fa80d7001c825840501be01ac88c848b01aa150c326403f800200fc24a8126807f1c340058007000213c4279803f01aa11fc02f87b50af201dc03d81ab208e1a8c3588275050a070c876808280f7043441c86590ab641342e74077800e002c00084f301aa125c26684f12096101458e80df00d6263c0e0862f0cf20a44134871700fd01ae003904b080a446406f81c10aa6193202fc0070869017600387ef12be015c2a381448063001c02740258cae02fc0a6853f010e099c0bd4023800e20c441c9084800f000400380250022301c01380030062422c0118d5f0432018416c82c1139a44f444485ef13a607141aa834f0296053c0d4400780020094018908b0046357c10c806105b20b043da834b1396273489e88890d7e443c2f789d314c20d3c11487d70b7e1c8c084810700ba001c0a9404581aa1e1410882b48063000401280110062301c0aa802900d500c601180250432018416087b5227a222435f825f14c208a2011cad10002009400880450d8201dc6af908b0062000c603858700be131c240807b0e1e2c34011407b800201dc018858700be00940088235000201dc018858700be120402284c7004a422c6af821900c20b043da89cb111223445288fbe80bf00040128077211601146af80111696017c3d34077804a00a40aa8031000200940088c0700d7086416c8063813a2732018c0310089017e03189b6808b002c00086ed004a0044109879d203a01ac05080a7015a09dc057850709fe017c0018c07036a4174446889d214201142b0841d05fe068a02fc0010016009400886ed203a) (q (ReplayFast.packedGroup 6 0x3f34007904b1396273488785ef0022041c7ec810d0456267411f84708023000c002802a801f000c002805900bd003600086ec80130044001c007000200140098009000600343768289001e412c00c801702861afc00f8015004220c4603801d01de196c00d80e9082a0d8c48a81d901fa03fc14c816518090086003800500020054004801f2096003c376802103b2111c011850703e208142c580ef00360a62011c0050002007c01084df03b2003c14480091ab60c5c38b89a88043001c00f904b136100560058001000e001400f80170f6a004c35f800902860a2400c904b15a6113c1c686c902fa1e2c3978a4f04a200544188c0702b61ebc12b80cb07f1007e000800b000a0a2400c80530012161c00f809b0f0a084438384b0803f0014000828900320024001800d003e196c60380050016001c000813f01aa13fc0078009000624fc44788a11f21007e0038001000a035427f82890032004c26380090b0e120400b814300063bd47cf8ec8802f00040058007000a412c14486ed00120b3c423820d00b603cc0e7858f05f2224c45384ff214100560c48009800a0004009800f00a6002401685810dda0a2438f8019002a139c28384ff0df227fc5038a991386078c5098a23003e07c4010810d002e25ea010c007000a412c202815d15e1007e0008007202e008c0644019800e00140058ae709f21c742aa87848013002c002800100a6003c4de885b1fca00d4004828903661e141088d5b0e0e12dc1ec4017906201d200ac00b000a0112009c007000a0004119800f0026014c4f784e309a241bc28390a10079004e0008007000a003c11980530336412c13189ef00e20b0c262896509c6134405e899d0cae004c25680d509ce429c37c4013800a000400b400f800a001c0738128801b2844002c001000e00840068013000e005400780050b4a055445e807c802b003c00282d912ea25cc89290230029003e005800700020014008800d180e000c0c1400d800e002c00285a502aa008400680bf001e07f4046805109ce1fbc21980d4801f0034086800505b225d40ab8c68801b001c010800d00320014008803f05b240e43da8093018e047415d857d2202257c02b881516b609ac4e5800f006e03040eb9119066a00940264019800e00140088263038d003600282d90022003402589f1208a44f400acd3716b60992006c001000e008400282d902aa004401480470066098c1508c4912ea23140ab9015098a051433f810a800b002c0038001004200c400280031f3a003409f8c07210a417449f870f0f1621f400a802f12ea25cc1fa8a4d04f23ea4262838d091e31dc23f8041040100560008007000a0084009c4e9103100360028021001a004c27384e918c20352009c007004200140068ad10f1e412c0bb8003006200bc4b99083149a284c009865b0a7614f423f838c8027001c0008021000a0034568878f1f3a1c3c0bf886f098a050c701400d800e3e748258021000a05dc006870f0f1e131c009865b002a139c27480d5003e11fc85f81370a7d005600380210026196c006904b000a05dc0018031005e42241364013800e002c0008021001a131c3c786ed000a412c071813501ba004c06a8af90f0a1dfc1eb86b1026617541044013800e00048258021000a05dc001803109ce026c01780ed2106120429c400d800e002c000904b004200140bb800304c6004c32d800d01aa10cc5eb81150309003600380010042004c32d898504c6412c0028177000600c4273802f12ea420c1fa8a13001a27bc03884c501ca14dc2408792801b000404d84e7029a000c0108029001a19ac240815908c1004e000800b000e26143888263000a412c20280e3026a03640098d5b03920a141e9811f06f9004e0008007000a038c0b08021013603b4284879701850016000800b00421bb400c80d508fe00ec0868657017e010c262800512ea420c0ab8a271426023c29f82d50f162bb40544005800e002c000801901aa001402184470386008401d8049017e053401c80150dda004c018802903a2021c27482670922356c3c286b10f520a6a021c00b000e0004010801901aa00ec02480150866195c0a6810d0072001401f847f209600a403c807304ba003488081ef0cc61b2414a403b800e000401c8005007e1ed401080150032129406a801320962c7415780f5057a00942c084e90df200744ff8c3305720adc18582d507160aa404f81f0804b001c2488493023d001601c801901aa11fc00a8021006200a4263804b13e2270c8418a15004a001c00a80390096270c50a842900423e7401489f105e2411400284c7027e0064387904b163a00ec02180bd212620a2021c0010016001c01080d5095a11fc02180d9096e212c11c81c903da1c5c38c88a100fd010e003904b16c601e45d9812f0d2500ee0058007000200140108015098e00e409f80192096321478685651d0d00e60038019002a412c01d80f500720af41678975107222043da86bf146d00ee00580210caa035408680bf08660b4c5af4039800e002c00a80210f1e3e743878031209600a420280f5057a0b3c41c88810f6a1afc3eb8a6114ce44f452882b9056e1cbc39881b106160b54262821f00f203dc1f1400580420054263801901aa12b42148031052600140214019800e000400a80211f3a1c3c018802909ce) (ReplayFast.packedGroup 2 0x18009001600140008063001d000e0028003000e06fa004c2d90005000600280010012301a005c0050002009a002c0070012000c002800b0b0200b416c8fcd001e1c8c4e6810d0bde265c20c810b02962bc2005c0010012002c0068003000e0014282903b203a1c3c86f857d05b2)))))))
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
  exact refute (finish_target 6 217 (init4 good) p529996 ok529996)
