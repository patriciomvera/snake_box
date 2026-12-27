import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s529840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927820694518611984) (lf 57349) (lf 57349)) (lf 8560118009300832780424) (lf 44535523106831) (lf 141304224768189)) (node (node (lf 95117487743115) (lf 1134993975838244894) (lf 95117487743115) (lf 95117487743115)) (lf 133603213598867) (lf 2056395) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 1135002771931267118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1126004373065261210) (lf 7449976939) (lf 3244351)) (node (node (lf 17044242358287) (lf 9372026958916594040896) (lf 17044242358287) (lf 17044242358287)) (lf 7084410014100092207262) (lf 132507192107185) (lf 3309953))) (node (node (node (lf 1204363) (lf 7600833263271384809500) (lf 1204363) (lf 1204363)) (lf 130304812884133) (lf 131406606491847) (lf 141304358985975)) (node (node (lf 81604190059559036492267526) (lf 837764095133827116) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1499191) (lf 12987084341976450596896) (lf 3293453)) (node (node (lf 1237015) (lf 8855364995867386429492) (lf 1237015) (lf 1237015)) (lf 139101174472891) (lf 110016824868412175078228012) (lf 3375457)) (node (node (lf 122608365592719) (lf 927853679867445324) (lf 122608365592719) (lf 122608365592719)) (lf 141300197744801) (lf 9445818463007429755056) (lf 1144009973803499566))) (node (node (node (lf 10134610055) (lf 864776896805077020) (lf 10134610055) (lf 10134610055)) (lf 131403519221903) (lf 62127843434569) (lf 9445881521099733975230)) (node (node (lf 113811198697607) (lf 9298086849239174463532) (lf 113811198697607) (lf 113811198697607)) (lf 135801968418967) (lf 1876131) (lf 3211543)) (node (node (lf 1319049) (lf 1144014369366933558) (lf 1319049) (lf 1319049)) (lf 139100905906333) (lf 110621361578709332567834670) (lf 3342701)) (node (node (lf 10625756967207516225552) (lf 131949449314400) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 47833655336967) (lf 1675407238753976372) (lf 711647910793822224))) (node (node (node (lf 10403029131) (lf 819742000042917918) (lf 10403029131) (lf 10403029131)) (lf 11879686289) (lf 132505178595533) (lf 70926889525313)) (node (node (lf 97316511015053) (lf 864786794020339758) (lf 97316511015053) (lf 97316511015053)) (lf 1581241) (lf 7449927751) (lf 3260715)) (node (node (lf 4093911069) (lf 9372026955618059157562) (lf 4093911069) (lf 4093911069)) (lf 34638576082975) (lf 140203773255855) (lf 3162487)) (node (node (lf 12282290311) (lf 1933420) (lf 12282290311) (lf 12282290311)) (lf 13893197963) (lf 139654554599606) (lf 9371729694952907980816)))) (node (node (node (node (lf 90119) (lf 9371873810140984098832) (lf 90119) (lf 90119)) (lf 1342130966160048138) (lf 61029271330831) (lf 140754468946108)) (node (node (lf 112710479126669) (lf 9372026940224896368670) (lf 112710479126669) (lf 112710479126669)) (lf 8929061900174174208146) (lf 6510321741) (lf 3227907)) (node (node (lf 417811) (lf 9372026949020989390894) (lf 417811) (lf 417811)) (lf 33539064438813) (lf 16846266603) (lf 3547567)) (node (node (lf 88521357615255) (lf 1080976068271767624) (lf 88521357615255) (lf 88521357615255)) (lf 9371810785588483047582) (lf 141303419347177) (lf 1080949679992627228))) (node (node (node (lf 1089541) (lf 6862972507520915324956) (lf 1089541) (lf 1089541)) (lf 1062952877965025444) (lf 8781650092566125297862) (lf 141304358953183)) (node (node (lf 81605370723245044590043142) (lf 7600923344060025405484) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 65425170161687) (lf 942181) (lf 3244303)) (node (node (lf 10256777044238822162438) (lf 864791190456238134) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103916399599773) (lf 132507057823917) (lf 3539297)) (node (node (lf 8191210140627843104910) (lf 1144026463994839116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197728417) (lf 7986896947) (lf 112156629106755))) (node (node (node (lf 13355901063) (lf 1080949679992864796) (lf 13355901063) (lf 13355901063)) (lf 855780697969049742) (lf 53331750395977) (lf 2105473)) (node (node (lf 7600842263877932630150) (lf 1135001672419835948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 135801968320663) (lf 1990891) (lf 3326231)) (node (node (lf 3959676955) (lf 8855301948771138011194) (lf 3959676955) (lf 3959676955)) (lf 9298023808194401632412) (lf 110621361574202983892762670) (lf 3260783)) (node (node (lf 12953329823) (lf 139646433427552) (lf 12953329823) (lf 12953329823)) (lf 98531217821735768159698950) (lf 69827109511223) (lf 7527046280379342618640))) (node (node (node (lf 1155085) (lf 864777997927317534) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 114912791199888) (lf 70926620958785)) (node (node (lf 114910844559503) (lf 1080959575597318190) (lf 114910844559503) (lf 114910844559503)) (lf 4094124083) (lf 15638257863) (lf 3195187)) (node (node (lf 88521223397517) (lf 918839883542921280) (lf 88521223397517) (lf 88521223397517)) (lf 69823216672815) (lf 9372026984762365821102) (lf 3277175)) (node (lf 1450151) (lf 59929625468941) (lf 8658034807) (lf 7527136352371890192400)))) (node (node (node (node (lf 548883) (lf 1143993478645809168) (lf 548883) (lf 548883)) (lf 4094009357) (lf 122609573945543) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 7600842279266732589100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094074931) (lf 17114587343) (lf 3293443)) (node (node (lf 12013756563) (lf 837768493180338228) (lf 12013756563) (lf 12013756563)) (lf 95509714830349899919687724) (lf 62129722712141) (lf 3260743)) (node (node (lf 105014166282391) (lf 113257751363656) (lf 105014166282391) (lf 105014166282391)) (lf 70922862583869) (lf 132507057660081) (lf 1080950779504255006))) (node (node (node (lf 1155205) (lf 9371729701549977747484) (lf 1155205) (lf 1155205)) (lf 1433647) (lf 8781650092566125265038) (lf 141304358756543)) (node (node (lf 96217938927759) (lf 864785694508711980) (lf 96217938927759) (lf 96217938927759)) (lf 135802102669491) (lf 843843) (lf 3457297)) (node (node (lf 10671546503) (lf 927841584568451126) (lf 10671546503) (lf 10671546503)) (lf 106115557138589) (lf 9298240007368016167116) (lf 3260771)) (node (node (lf 35736342749213) (lf 1135020364117311566) (lf 35736342749213) (lf 35736342749213)) (lf 9445602264933327044768) (lf 8389599347) (lf 1080977167783411779))) (node (node (node (lf 9731907719) (lf 7084333437505344225310) (lf 9731907719) (lf 9731907719)) (lf 8781505959783715618958) (lf 53331750395921) (lf 70927023808609)) (node (node (lf 1187857) (lf 837765194645454894) (lf 1187857) (lf 1187857)) (lf 9076653869361651826838) (lf 893029) (lf 3178785)) (node (node (lf 10671579283) (lf 102261024423994) (lf 10671579283) (lf 10671579283)) (lf 35738356244527) (lf 140203907735759) (lf 3457393)) (node (node (lf 864779649745649808) (lf 1163278) (lf 864779649745649808) (lf 864779649745649808)) (lf 15436669062) (lf 113039213253971786519593046) (lf 774698308798349328))) (node (node (node (lf 42334217707533) (lf 1144001175227007006) (lf 42334217707533) (lf 42334217707533)) (lf 11289920815357227335731) (lf 131955422757008) (lf 116061638510497148122693696)) (node (node (lf 114909770817677) (lf 9371864819434403758126) (lf 114909770817677) (lf 114909770817677)) (lf 138001528627387) (lf 16577781959) (lf 3326259)) (node (node (lf 87971467575436) (lf 927847084408291392) (lf 87971467575436) (lf 87971467575436)) (lf 96114251527134608856891438) (lf 70926084202605) (lf 3187075)) (node (lf 1450149) (lf 13758980237) (lf 17114816699) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204357) (lf 9371657643955939688476) (lf 1204357) (lf 1204357)) (lf 103915728511117) (lf 122609573945487) (lf 69827243729007)) (node (node (lf 1171471) (lf 9371729710346070769708) (lf 1171471) (lf 1171471)) (lf 103915996995749) (lf 70925010214945) (lf 3178765)) (node (node (lf 151736094523410) (lf 9371810779537410097204) (lf 151736094523410) (lf 151736094523410)) (lf 95509714830349899516968988) (lf 110016824881924623630630988) (lf 3211601)) (node (node (lf 87421577519247) (lf 138546787385416) (lf 87421577519247) (lf 87421577519247)) (lf 96718788228421268288176160) (lf 9445818464107210014896) (lf 918829992434565166))) (node (node (node (lf 4764852231) (lf 810733700605444124) (lf 4764852231) (lf 4764852231)) (lf 7449468943) (lf 53331750412365) (lf 140204310388927)) (node (node (lf 113810124955787) (lf 94564443029548) (lf 113810124955787) (lf 113810124955787)) (lf 105015642841239) (lf 13060808272824844976194) (lf 3277077)) (node (node (lf 12416458903) (lf 1080963973644025910) (lf 12416458903) (lf 12416458903)) (lf 139101174472861) (lf 9298226494919463764140) (lf 3195245)) (node (node (lf 53328528777233) (lf 9372026966613175435342) (lf 53328528777233) (lf 53328528777233)) (lf 1679493) (lf 1675407239156744292) (lf 7600761199080276983824))) (node (node (node (lf 1006739467) (lf 8855220868584682405918) (lf 1006739467) (lf 1006739467)) (lf 12953460911) (lf 62127843385361) (lf 70927023611969)) (node (node (lf 44532435656717) (lf 7527136368864564609070) (lf 44532435656717) (lf 44532435656717)) (lf 12953526455) (lf 15906676901) (lf 3293473)) (node (node (lf 6862900449933387776138) (lf 9371873833230728282170) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 69823350956079) (lf 140203773485231) (lf 3228021)) (node (node (lf 1368103) (lf 1540156) (lf 1368103) (lf 1368103)) (lf 13893214411) (lf 113039213249465437307715638) (lf 783705506442493968))) (node (node (node (lf 81000834017453136398098442) (lf 8855364983772758523934) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 102816619602099) (lf 104576584825608356753915930) (lf 141304291885248)) (node (node (lf 6493974569610265067656) (lf 9298086850338686091310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 138001528610995) (lf 8121032777) (lf 3277117)) (node (node (lf 1302559) (lf 1135012667535917120) (lf 1302559) (lf 1302559)) (lf 105015642808479) (lf 111225898279995991730552880) (lf 3383707)) (node (lf 1908913) (lf 15906480269) (lf 8658067517) (lf 1143993478645612560))))) (node (node (node (node (node (lf 90117) (lf 8855364976076177129488) (lf 90117) (lf 90117)) (lf 3959808045) (lf 61028331806735) (lf 139105067180221)) (node (node (lf 112709673787531) (lf 1144001175227203614) (lf 112709673787531) (lf 112709673787531)) (lf 6863008549520194945170) (lf 1663131) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 1144009971320225838) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126003273486450842) (lf 893035) (lf 3277119)) (node (node (lf 34636696838159) (lf 1135012667536113728) (lf 34636696838159) (lf 34636696838159)) (lf 9371810785588751548590) (lf 141303419363561) (lf 927820693310562320))) (node (node (node (lf 1335435) (lf 774704905868115996) (lf 1335435) (lf 1335435)) (lf 130303739076749) (lf 122609439662223) (lf 141304358985967)) (node (node (lf 81605370651179753903570950) (lf 8855274919476792344620) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 34638307680279) (lf 12987084341976316379168) (lf 3326221)) (node (node (lf 47832447049751) (lf 1080962874132398132) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665325) (lf 110016824881924623227781164) (lf 3408225)) (node (node (lf 7010483411371519295630) (lf 8855365009061525962828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197728441) (lf 1990771) (lf 1144009971319988270))) (node (node (node (lf 11208351879) (lf 8855301932278463594524) (lf 11208351879) (lf 11208351879)) (lf 131404458746023) (lf 44535523123217) (lf 9445881521099197104318)) (node (node (lf 113811198828687) (lf 1080958476085887020) (lf 113811198828687) (lf 113811198828687)) (lf 105015642742935) (lf 1925351) (lf 3227927)) (node (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (lf 7084401006900703232156) (lf 110620845065368920025317422) (lf 3162479)) (node (node (lf 10625756967207516209168) (lf 1135039055815114848) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 98531217821735768226848834) (lf 1675407239156629556) (lf 7526983229984559317008))) (node (node (node (lf 13624254603) (lf 7600923336363444011038) (lf 13624254603) (lf 13624254603)) (lf 16174686381) (lf 114912858316945) (lf 70926889394241)) (node (node (lf 114908697059469) (lf 9298023799943902789678) (lf 114908697059469) (lf 114908697059469)) (lf 1531963) (lf 7986798663) (lf 3309867)) (node (node (lf 33537319477261) (lf 927847081589669952) (lf 33537319477261) (lf 33537319477261)) (lf 69823216705583) (lf 9372026984762366017742) (lf 3211639)) (node (node (lf 8486322024707295297670) (lf 1949806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1053955576194228362) (lf 135805928259766) (lf 6862999522521609830416)))) (node (node (node (node (lf 548871) (lf 1080943082923098128) (lf 548871) (lf 548871)) (lf 1342130966965354506) (lf 114912858300615) (lf 1153060609606910140)) (node (node (lf 112711552868493) (lf 6862972516317008347180) (lf 112711552868493) (lf 112711552868493)) (lf 8929061901273685835922) (lf 6510321693) (lf 3252619)) (node (node (lf 3422740499) (lf 1135002771931463726) (lf 3422740499) (lf 3422740499)) (lf 33538661785629) (lf 16846282987) (lf 3162439)) (node (node (lf 88521357615247) (lf 112158239719496) (lf 88521357615247) (lf 88521357615247)) (lf 9371806279240076607646) (lf 132507057856721) (lf 783713201077731358))) (node (node (node (lf 106501) (lf 783712103512260636) (lf 106501) (lf 106501)) (lf 1062952877965025420) (lf 8191291231262545068174) (lf 141304358953151)) (node (node (lf 81605370723245044522893318) (lf 864785692227010604) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 93696104730989123407855654) (lf 827459) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 100062001168438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021037) (lf 139104396091597) (lf 3162467)) (node (node (lf 8191210140627843072142) (lf 1080977167783477326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9445602264933595545776) (lf 16846348531) (lf 1080976068271767619))) (node (node (node (lf 13356032135) (lf 1144000075715772444) (lf 13356032135) (lf 13356032135)) (lf 1071961176731410598) (lf 62127843418185) (lf 70927023841393)) (node (node (lf 7600842271574581174410) (lf 7600878309163263246382) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7010591510958326464662) (lf 1990819) (lf 3391773)) (node (node (lf 10671595675) (lf 864793391090106426) (lf 10671595675) (lf 10671595675)) (lf 9298023808193998979228) (lf 140203907735787) (lf 3285391)) (node (node (lf 106113677910161) (lf 1144052852273938528) (lf 106113677910161) (lf 106113677910161)) (lf 15436726471) (lf 66528440148023) (lf 7600833256674315042832))) (node (node (node (lf 42334217674763) (lf 86867861635102) (lf 42334217674763) (lf 42334217674763)) (lf 8855301943827497320592) (lf 1080978823360118928) (lf 70926084087873)) (node (node (lf 88520417976457) (lf 1144009971320029230) (lf 88520417976457) (lf 88520417976457)) (lf 4228341811) (lf 16577847527) (lf 3227955)) (node (node (lf 103914654638235) (lf 8855355995265201438784) (lf 103914654638235) (lf 103914654638235)) (lf 69823216672799) (lf 9372026984762097385646) (lf 3309943)) (node (lf 1515687) (lf 14027432139) (lf 17114833147) (lf 7600923328666862616592)))) (node (node (node (node (lf 9518817189505810874372) (lf 1080943083460100112) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 7315365933) (lf 131405666967751) (lf 70927023792239)) (node (node (lf 7527046286980976582794) (lf 783720899605282860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 434227) (lf 14966972575) (lf 3318163)) (node (node (lf 97866870866067) (lf 8855274923874838855732) (lf 97866870866067) (lf 97866870866067)) (lf 95509714830349899919687708) (lf 62129722662989) (lf 3293511)) (node (node (lf 105014166282383) (lf 1135020364117164104) (lf 105014166282383) (lf 105014166282383)) (lf 70922862583841) (lf 141303419314385) (lf 864785697394393132))) (node (node (node (lf 1351813) (lf 6715425576528734748700) (lf 1351813) (lf 1351813)) (lf 3288719375) (lf 8781650092016033906830) (lf 140204578889967)) (node (node (lf 113810124972175) (lf 9298023798844391161900) (lf 113810124972175) (lf 113810124972175)) (lf 105015777091735) (lf 942187) (lf 3178773)) (node (node (lf 12282224791) (lf 927841585239539766) (lf 12282224791) (lf 12282224791)) (lf 139101174472885) (lf 9298240007368016167084) (lf 3309923)) (node (node (lf 53328528793629) (lf 1144027563506270286) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 8389550133) (lf 1144027565989544014))) (node (node (node (lf 9731907717) (lf 783713201413275678) (lf 9731907717) (lf 9731907717)) (lf 1071961176664227982) (lf 62127843418129) (lf 70927023808577)) (node (node (lf 18143082831885) (lf 8855274920576303972398) (lf 18143082831885) (lf 18143082831885)) (lf 9076653868811560468630) (lf 15906709733) (lf 3211553)) (node (node (lf 10671579275) (lf 918836585008037946) (lf 10671579275) (lf 10671579275)) (lf 35738356244511) (lf 140203907735727) (lf 3482023)) (node (node (lf 1368227) (lf 1228822) (lf 1368227) (lf 1368227)) (lf 126457663250566) (lf 113039213253971786519593014) (lf 9371720687753653223440))) (node (node (node (lf 80999653353768227677749252) (lf 8855355976573503766558) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11289920813158069854226) (lf 65426780905495) (lf 116061638510494949099438144)) (node (node (lf 114910844559501) (lf 927837187193028654) (lf 114910844559501) (lf 114910844559501)) (lf 103916399648923) (lf 16577781927) (lf 3359031)) (node (node (lf 103364831715482) (lf 9298086860234290741312) (lf 103364831715482) (lf 103364831715482)) (lf 96114251527134608856825886) (lf 62129856946257) (lf 3219847)) (node (lf 1351817) (lf 15906513101) (lf 9372081034555501134010) (lf 9371810759746200797200)))) (node (node (node (node (lf 1138823) (lf 6420241642551826022428) (lf 1138823) (lf 1138823)) (lf 130304812916909) (lf 131405666967695) (lf 69826975227967)) (node (node (lf 25840603766799) (lf 7084369473998944649260) (lf 25840603766799) (lf 25840603766799)) (lf 103366442524850) (lf 12987084341976450695248) (lf 3195149)) (node (node (lf 151736094441476) (lf 927840484519903284) (lf 151736094441476) (lf 151736094441476)) (lf 106115557187765) (lf 110016824881924623630630956) (lf 3293521)) (node (node (lf 105014032031887) (lf 139646433230920) (lf 105014032031887) (lf 105014032031887)) (lf 96718788228421268019740704) (lf 8892402629997261095088) (lf 918829986596020270))) (node (node (node (lf 4764917767) (lf 810733701276532764) (lf 4764917767) (lf 4764917767)) (lf 61027123585039) (lf 62127843434573) (lf 140204310257855)) (node (node (lf 113811198697611) (lf 1080958476085690412) (lf 113811198697611) (lf 113811198697611)) (lf 135802505322675) (lf 1892581) (lf 3293461)) (node (node (lf 1319063) (lf 1144014369366736950) (lf 1319063) (lf 1319063)) (lf 103915996946589) (lf 9298240007367613317292) (lf 3244397)) (node (node (lf 10625612834976808796176) (lf 1135020364117508174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15302492292) (lf 13724936103172049240116) (lf 702640713149677584))) (node (node (node (lf 106507) (lf 783713204634501150) (lf 106507) (lf 106507)) (lf 11879702673) (lf 62128917192721) (lf 70926889590897)) (node (node (lf 82209907429036952849072136) (lf 7600923345159537033262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515703) (lf 1876133) (lf 3162411)) (node (node (lf 1286173) (lf 1080966172667281466) (lf 1286173) (lf 1286173)) (lf 34638576148527) (lf 140203773452495) (lf 3277173)) (node (node (lf 12282355879) (lf 1556542) (lf 12282355879) (lf 12282355879)) (lf 15772262603) (lf 140204310421687) (lf 8855220860888101011472))) (node (node (node (lf 81000834017453136196747268) (lf 9298086841542593069086) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 100617462112403) (lf 1827019) (lf 1157564759124345024)) (node (node (lf 7674566190327676371080) (lf 9371873826633658515502) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855787295844221082) (lf 16175145191) (lf 3309885)) (node (node (lf 18144022421519) (lf 1144019866924875840) (lf 18144022421519) (lf 18144022421519)) (lf 140200551833775) (lf 132507192107241) (lf 3178881)) (node (lf 1515657) (lf 1062963875027697804) (lf 70926889492541) (lf 7600977371862391160848))))) (node (node (node (node (node (lf 155653) (lf 927820696129224720) (lf 155653) (lf 155653)) (lf 1342104577880981514) (lf 61028197556239) (lf 141304224653501)) (node (node (lf 112709673787525) (lf 1080950780041494558) (lf 112709673787525) (lf 112709673787525)) (lf 8929061901273753084066) (lf 2056347) (lf 3195139)) (node (node (lf 1204243) (lf 1080959576134516782) (lf 1204243) (lf 1204243)) (lf 1126004372998078618) (lf 909419) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 1144019866925072448) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9371810785588751548574) (lf 141303419363537) (lf 783712101566103580))) (node (node (node (lf 1335443) (lf 9297933718055750565916) (lf 1335443) (lf 1335443)) (lf 130304812884109) (lf 131405532684431) (lf 141304358985919)) (node (node (lf 81605370723237347941498886) (lf 864785691287486508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 65425170161715) (lf 843877) (lf 3162383)) (node (node (lf 10256632915856606773254) (lf 8855274924974350483510) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103916399665309) (lf 132507057873069) (lf 3440993)) (node (node (lf 8191075032088930599054) (lf 1080976068271931468) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557105825) (lf 974963) (lf 105564055797824))) (node (node (node (lf 13355835527) (lf 9371810766343270563868) (lf 13355835527) (lf 13355835527)) (lf 131403384938639) (lf 62128917192783) (lf 9445881518900173848766)) (node (node (lf 6420178585566483398790) (lf 1135001672419639340) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 135802505322663) (lf 1990887) (lf 3277079)) (node (node (lf 101165808402568) (lf 7527136375461634375738) (lf 101165808402568) (lf 101165808402568)) (lf 9298023808194401697964) (lf 110621361578709332567638062) (lf 3211631)) (node (node (lf 88521357631633) (lf 1144046255204073568) (lf 88521357631633) (lf 88521357631633)) (lf 98531217785703672605851654) (lf 2023543) (lf 6420241635954756255760))) (node (node (node (lf 10403045515) (lf 864777996316704798) (lf 10403045515) (lf 10403045515)) (lf 12953460881) (lf 132505178595473) (lf 70926621089889)) (node (node (lf 97317584773263) (lf 9371810776238875213870) (lf 97317584773263) (lf 97317584773263)) (lf 34638710399027) (lf 16040927463) (lf 3326251)) (node (node (lf 4093878285) (lf 105559559307328) (lf 4093878285) (lf 4093878285)) (lf 69823216705567) (lf 9372026984762366017710) (lf 3228023)) (node (node (lf 466993) (lf 2015350) (lf 466993) (lf 466993)) (lf 1679437) (lf 139654554501302) (lf 837748701971038224)))) (node (node (node (node (lf 155659) (lf 79172891050000) (lf 155659) (lf 155659)) (lf 1342130966965370890) (lf 131405666967755) (lf 139105000063164)) (node (node (lf 6346382602072256233604) (lf 7084333445201925619756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1482805) (lf 6510338135) (lf 3260675)) (node (node (lf 10403111059) (lf 1144009971320422446) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 16040943819) (lf 3211591)) (node (node (lf 105014166282395) (lf 113256140750920) (lf 105014166282395) (lf 105014166282395)) (lf 1581121) (lf 141303419347153) (lf 918821190502998046))) (node (node (node (lf 9463472261) (lf 8855220867485170778140) (lf 9463472261) (lf 9463472261)) (lf 1062952877763625100) (lf 8781587041621250719886) (lf 141304358887647)) (node (node (lf 113809185431691) (lf 864785692898099244) (lf 113809185431691) (lf 113809185431691)) (lf 105015777091763) (lf 876647) (lf 3293455)) (node (node (lf 10671546515) (lf 1144014369366540342) (lf 10671546515) (lf 10671546515)) (lf 139100906021021) (lf 139104127590605) (lf 3195235)) (node (node (lf 8191210140077751713934) (lf 1080977167783559246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9445602264933595545760) (lf 16577880243) (lf 113260637192270))) (node (node (node (lf 7305658333200028598407) (lf 7084324430306089467934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1071953480082833550) (lf 44535388905489) (lf 70927023841377)) (node (node (lf 7600842271574581174406) (lf 9371765740242601426990) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 9076653869361651925142) (lf 1089999768121016482) (lf 3359007)) (node (node (lf 10537361555) (lf 9298023806540972556346) (lf 10537361555) (lf 10537361555)) (lf 1564735) (lf 132507192090831) (lf 3309935)) (node (node (lf 10805813393) (lf 1144046255204139120) (lf 10805813393) (lf 10805813393)) (lf 13826056326) (lf 69826975260759) (lf 774698307187736592))) (node (node (node (lf 24740957921293) (lf 1080950779504295966) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 1080978823360118928) (lf 116061638510497148659695712)) (node (node (lf 114908697043081) (lf 918829987938271278) (lf 114908697043081) (lf 114908697043081)) (lf 105016045559987) (lf 16040911047) (lf 3277107)) (node (node (lf 103914386186381) (lf 927847082797678656) (lf 103914386186381) (lf 103914386186381)) (lf 69823216607263) (lf 9372022478413690945710) (lf 3342711)) (node (lf 1368201) (lf 130306155323595) (lf 16980598971) (lf 864770299735310352)))) (node (node (node (node (lf 1106053) (lf 9298239956233342550032) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 114912858267791) (lf 70927023792191)) (node (node (lf 7527046286980775231620) (lf 8855220876281263800364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 499765) (lf 17114587295) (lf 3326211)) (node (node (lf 1243022086335774724) (lf 864790090944610356) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 95509714830349899919622172) (lf 62129722662957) (lf 3342663)) (node (node (lf 122606352326799) (lf 131948912312392) (lf 122606352326799) (lf 122606352326799)) (lf 70922862567457) (lf 141303419117745) (lf 864785690951942188))) (node (node (node (lf 1105927) (lf 810733699665920028) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 1712209) (lf 140204578889919)) (node (node (lf 113811198713999) (lf 9371810775139363586092) (lf 113811198713999) (lf 113811198713999)) (lf 135802505339063) (lf 876611) (lf 3195157)) (node (node (lf 100615985488019) (lf 8855364996966898057270) (lf 100615985488019) (lf 100615985488019)) (lf 106115557073053) (lf 8855504637150434525356) (lf 3342691)) (node (node (lf 53328528793617) (lf 1080977168320561230) (lf 53328528793617) (lf 53328528793617)) (lf 680003) (lf 8389599285) (lf 6346382602065745772560))) (node (node (node (lf 1187977) (lf 7600842271570151194654) (lf 1187977) (lf 1187977)) (lf 7583703057) (lf 62128917192777) (lf 70927023743073)) (node (node (lf 44531361898509) (lf 9297996778346138517550) (lf 44531361898509) (lf 44531361898509)) (lf 4362543159) (lf 1908965) (lf 3244321)) (node (node (lf 12550660251) (lf 927843784262795322) (lf 12550660251) (lf 12550660251)) (lf 35738356211743) (lf 132507191861423) (lf 3178869)) (node (node (lf 1466531) (lf 1310752) (lf 1466531) (lf 1466531)) (lf 12101532530700077023240) (lf 113039213253971786519461942) (lf 6862972500923845558288))) (node (node (node (lf 81000833945388945089052676) (lf 927828390428917790) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11289920815357093109778) (lf 778333) (lf 141304359002353)) (node (node (lf 114909770817673) (lf 8855364992568851546158) (lf 114909770817673) (lf 114909770817673)) (lf 138001394393267) (lf 15503777959) (lf 3178813)) (node (node (lf 103364630364300) (lf 1080969471202164800) (lf 103364630364300) (lf 103364630364300)) (lf 96114251527134608588390430) (lf 70926084202577) (lf 3416479)) (node (lf 1515697) (lf 14027432077) (lf 2072701) (lf 79171280240656)))) (node (node (node (node (lf 1204359) (lf 6715389547731715719196) (lf 1204359) (lf 1204359)) (lf 130304007577741) (lf 113813078204559) (lf 115457138711704186634747966)) (node (node (lf 43432789811215) (lf 7600878308063751618604) (lf 43432789811215) (lf 43432789811215)) (lf 101167217918116) (lf 12986944728738600452128) (lf 3244301)) (node (node (lf 1243022086335774724) (lf 8855355988668131672116) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 106115557187757) (lf 110016382146554406048989228) (lf 3359067)) (node (node (lf 105014031999119) (lf 1135039055815114824) (lf 105014031999119) (lf 105014031999119)) (lf 106115691421857) (lf 9445818464107209818288) (lf 927837185984978990))) (node (node (node (lf 9597689991) (lf 9297969746852769595420) (lf 9597689991) (lf 9597689991)) (lf 105015240155279) (lf 44535523155985) (lf 140203773386943)) (node (node (lf 96217938911367) (lf 8855355984270085161004) (lf 96217938911367) (lf 96217938911367)) (lf 100617327796375) (lf 1925349) (lf 3326229)) (node (node (lf 1237129) (lf 9298239977124063477814) (lf 1237129) (lf 1237129)) (lf 139100905971885) (lf 1957999) (lf 3260781)) (node (node (lf 10625756967207516225564) (lf 1144027563506466894) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1630279) (lf 1675407239156744244) (lf 8855139796094808195088))) (node (node (node (lf 122891) (lf 9371729702649489375262) (lf 122891) (lf 122891)) (lf 16174686383) (lf 101553901350691461298487312) (lf 70926889590881)) (node (node (lf 79724190736521) (lf 864786792409727022) (lf 79724190736521) (lf 79724190736521)) (lf 12953526453) (lf 1892455) (lf 3195179)) (node (node (lf 1946378253) (lf 102262635233338) (lf 1946378253) (lf 1946378253)) (lf 34638576148511) (lf 140203773452463) (lf 3309941)) (node (node (lf 11745419399) (lf 1622086) (lf 11745419399) (lf 11745419399)) (lf 13758980235) (lf 140204310323383) (lf 783705508053106704))) (node (node (node (lf 81000834017453136398098436) (lf 1080950779504492574) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 133602945179827) (lf 2056415) (lf 141304291786944)) (node (node (lf 7674638247921714299016) (lf 1080959575597514798) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1126004373065261234) (lf 16175145189) (lf 3326269)) (node (node (lf 34636831121431) (lf 1080969471739166784) (lf 34636831121431) (lf 34636831121431)) (lf 140200551833759) (lf 141303419363565) (lf 3211649)) (node (lf 1908921) (lf 1695823) (lf 8389500989) (lf 918813495263854608))))) (node (node (node (node (node (lf 548869) (lf 9298086833846011674640) (lf 548869) (lf 548869)) (lf 1342130966965370924) (lf 61028197523471) (lf 140754468946156)) (node (node (lf 95118293082253) (lf 9298239963929923944478) (lf 95118293082253) (lf 95118293082253)) (lf 8929043885775664726162) (lf 137453853294746) (lf 3219847)) (node (node (lf 188435) (lf 9298239972726016966702) (lf 188435) (lf 188435)) (lf 1548349) (lf 16040960235) (lf 3375425)) (node (node (lf 86441664369572064459407374) (lf 9372081002112122585152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 9371810785588751483038) (lf 132507191877809) (lf 85768349966364))) (node (node (node (lf 729663413244969092) (lf 9371720694350722990108) (lf 729663413244969092) (lf 729663413244969092)) (lf 846773498580074636) (lf 131406606491791) (lf 141304358953199)) (node (node (lf 81605370723245044590043146) (lf 7527136367765052981292) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (lf 65424633258007) (lf 876645) (lf 3211535)) (node (node (lf 10256777031044682629126) (lf 7600923349557583544374) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100906021045) (lf 132507057823949) (lf 3473761)) (node (node (lf 8191210140627843104918) (lf 9372026965513663807564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 942131) (lf 105559559266368))) (node (node (node (lf 11208417415) (lf 927827290380369948) (lf 11208417415) (lf 11208417415)) (lf 131404458745999) (lf 53331750412305) (lf 9408965512754617893054)) (node (node (lf 7600770206283894702214) (lf 9298239971626505338924) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 135802505322647) (lf 1892515) (lf 3293463)) (node (node (lf 2080612379) (lf 864793389479493690) (lf 2080612379) (lf 2080612379)) (lf 9298023808194401697948) (lf 110621361578709332299202606) (lf 3244399)) (node (node (lf 10805829777) (lf 138546787582048) (lf 10805829777) (lf 10805829777)) (lf 98531217821732469624815622) (lf 69827109511255) (lf 7084324422609508073488))) (node (node (node (lf 13624270987) (lf 8855301933377975222302) (lf 13624270987) (lf 13624270987)) (lf 16174817457) (lf 131955422773452) (lf 70926621089857)) (node (node (lf 114909770817679) (lf 95663954657326) (lf 114909770817679) (lf 114909770817679)) (lf 4228358203) (lf 16577798375) (lf 3162419)) (node (node (lf 85837127663781805736280076) (lf 1144019866924679232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 34638307647519) (lf 8855513644349823500462) (lf 3252619)) (node (node (lf 1368229) (lf 2097280) (lf 1368229) (lf 1368229)) (lf 59928820162573) (lf 1144050111280365750) (lf 8855274904083629555728)))) (node (node (node (node (lf 548875) (lf 1134986279256850448) (lf 548875) (lf 548875)) (lf 1417261) (lf 114912858300559) (lf 140754468831420)) (node (node (lf 7526974222789667537028) (lf 7527055302971760164908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4094074931) (lf 6510338079) (lf 3285391)) (node (node (lf 12013723795) (lf 9372080992216517935150) (lf 12013723795) (lf 12013723795)) (lf 95507501207548606221221916) (lf 1941613) (lf 3227975)) (node (node (lf 88521357582479) (lf 1080977167783411784) (lf 88521357582479) (lf 88521357582479)) (lf 35738356260897) (lf 141303419347121) (lf 86867861594142))) (node (node (node (lf 1122437) (lf 9297942725255005323292) (lf 1122437) (lf 1122437)) (lf 8707709976289488437388) (lf 8781650092566125297806) (lf 141304358887615)) (node (node (lf 113809185431687) (lf 8855301941074556616748) (lf 113809185431687) (lf 113809185431687)) (lf 101717107957911) (lf 942183) (lf 3326223)) (node (node (lf 12282159251) (lf 9371864823832450269238) (lf 12282159251) (lf 12282159251)) (lf 106115557138605) (lf 139104127393965) (lf 3228003)) (node (node (lf 1318945) (lf 113257751511118) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 16846315699) (lf 1080977171206242382))) (node (node (node (lf 4899086345) (lf 6715398556030482104350) (lf 4899086345) (lf 4899086345)) (lf 1071961176731410574) (lf 62128917192781) (lf 70927023808625)) (node (node (lf 7600842271574514024582) (lf 7084387489496965791790) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 9076626847213796245654) (lf 1876069) (lf 3522847)) (node (node (lf 12550643867) (lf 9371810782835944980538) (lf 12550643867) (lf 12550643867)) (lf 35738356244535) (lf 132507192058063) (lf 3342703)) (node (node (lf 12953329809) (lf 1146892) (lf 12953329809) (lf 12953329809)) (lf 126457663250566) (lf 69826975031351) (lf 8855211853688846254096))) (node (node (node (lf 42333143965709) (lf 1134993975838048286) (lf 42333143965709) (lf 42333143965709)) (lf 32439284441139) (lf 131955422773392) (lf 116061638510497148659695680)) (node (node (lf 97317584773261) (lf 8855355985369596788782) (lf 97317584773261) (lf 97317584773261)) (lf 105016045559963) (lf 16040911015) (lf 3309875)) (node (node (lf 103914654638221) (lf 8855365002464456196160) (lf 103914654638221) (lf 103914654638221)) (lf 96111964126363120197550110) (lf 1974385) (lf 3449251)) (node (lf 1908903) (lf 15906480331) (lf 17114816755) (lf 8855301925681393827856)))) (node (node (node (node (lf 1138821) (lf 9372026932528314974224) (lf 1138821) (lf 1138821)) (lf 59927477723149) (lf 131406606508239) (lf 70927023726655)) (node (node (lf 7527046286980976582788) (lf 9297942734051098345516) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 103916265447603) (lf 139652943691934) (lf 3350935)) (node (node (lf 151734483828740) (lf 9298023803242437673012) (lf 151734483828740) (lf 151734483828740)) (lf 95509714816837451367415836) (lf 62129722466349) (lf 3424585)) (node (node (lf 122608365609119) (lf 8053850184) (lf 122608365609119) (lf 122608365609119)) (lf 96718788228421268288241696) (lf 9445818464107210014928) (lf 837765199141748782))) (node (node (node (lf 1543626759) (lf 7527082315773431414812) (lf 1543626759) (lf 1543626759)) (lf 7449600047) (lf 44535523156041) (lf 140204310388959)) (node (node (lf 96217938911371) (lf 927836086473392172) (lf 96217938911371) (lf 96217938911371)) (lf 105015642841255) (lf 942147) (lf 3227925)) (node (node (lf 819742003734659206) (lf 9371873831031705026614) (lf 819742003734659206) (lf 819742003734659206)) (lf 139101174472877) (lf 9298240007368015970476) (lf 3178861)) (node (node (lf 53330676293663) (lf 9298239990318203011150) (lf 53330676293663) (lf 53330676293663)) (lf 1876173) (lf 8120999989) (lf 702640711539064848))) (node (node (node (lf 1138699) (lf 783713203023888414) (lf 1138699) (lf 1138699)) (lf 11879702701) (lf 53331750363153) (lf 70927023743041)) (node (node (lf 44532435656719) (lf 9371783754641110941742) (lf 44532435656719) (lf 44532435656719)) (lf 12416639157) (lf 1941733) (lf 3277089)) (node (node (lf 12550627475) (lf 8855364999165921312826) (lf 12550627475) (lf 12550627475)) (lf 69823350956087) (lf 140203773485263) (lf 3195253)) (node (node (lf 12148121765) (lf 1458226) (lf 12148121765) (lf 12148121765)) (lf 1477237857751474184) (lf 113039213253971785714155574) (lf 7084333429808762830864))) (node (node (node (lf 81000834017446539126980612) (lf 927828391100006430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11289920815357227327506) (lf 1007711) (lf 141304291885296)) (node (node (lf 114910844690577) (lf 927837188803641390) (lf 114910844690577) (lf 114910844690577)) (lf 105015911276699) (lf 7584161865) (lf 3244349)) (node (node (lf 103364831715468) (lf 105561170116672) (lf 103364831715468) (lf 103364831715468)) (lf 96114251522628260181950494) (lf 70926084186193) (lf 3359103)) (node (lf 1450121) (lf 130306155323533) (lf 8658067565) (lf 1080943082922901520)))) (node (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 1335431) (lf 1335431)) (lf 103915460010125) (lf 131405532717199) (lf 115457138711701987074490430)) (node (node (lf 43433863667727) (lf 7084387488397454164012) (lf 43433863667727) (lf 43433863667727)) (lf 103366442524836) (lf 12987084341976450695200) (lf 3260685)) (node (node (lf 151736094523396) (lf 927840485727911988) (lf 151736094523396) (lf 151736094523396)) (lf 106115557187741) (lf 110016824881924623630434348) (lf 3318163)) (node (node (lf 122606218043535) (lf 1144046255204073544) (lf 122606218043535) (lf 122606218043535)) (lf 141300197744829) (lf 9445818464106941382832) (lf 95668451147822))) (node (node (node (lf 13355786375) (lf 9371756723147742019612) (lf 13355786375) (lf 13355786375)) (lf 131404458762415) (lf 53331750412361) (lf 9445881521099734106302)) (node (node (lf 113810124955783) (lf 8855364991469339918380) (lf 113810124955783) (lf 113810124955783)) (lf 135801968418983) (lf 1990885) (lf 3162391)) (node (node (lf 1515671) (lf 9372026953419035902006) (lf 1515671) (lf 1515671)) (lf 139100905971869) (lf 110621361578709332567834702) (lf 3309933)) (node (node (lf 87046201075363972919820304) (lf 9372081009808703979598) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 47834058006599) (lf 1675405039730720820) (lf 6420178585559972954128))) (node (node (node (lf 9597722763) (lf 7600878300367170224158) (lf 9597722763) (lf 9597722763)) (lf 12953460909) (lf 101553901350691461298454544) (lf 70926889525345)) (node (node (lf 88520417992845) (lf 8855301942174068244526) (lf 88520417992845) (lf 88520417992845)) (lf 1515701) (lf 7986864231) (lf 3244331)) (node (node (lf 2214830093) (lf 1144016568389992506) (lf 2214830093) (lf 2214830093)) (lf 69823216705591) (lf 131407143362735) (lf 3342709)) (node (node (lf 15503581351) (lf 1704016) (lf 15503581351) (lf 15503581351)) (lf 15772278987) (lf 139654554599654) (lf 9297942718657935556624))) (node (node (node (lf 86321394720907) (lf 86869472444446) (lf 86321394720907) (lf 86321394720907)) (lf 102816485367955) (lf 1826971) (lf 141304157569216)) (node (node (lf 7674638256168252850316) (lf 95665565466670) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9224227824150620029082) (lf 131957033582820) (lf 3211583)) (node (node (lf 34636831121423) (lf 9298239982621621616704) (lf 34636831121423) (lf 34636831121423)) (lf 140200551768223) (lf 132507192107217) (lf 3277185)) (node (lf 1908873) (lf 61028331806791) (lf 141304224768237) (lf 8855355968876922372112))))))
set_option maxRecDepth 524288 in
private def p529840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4615889d6961f149c2d04ab1820e00ec2398ab095570ffc5554b0d8bf6084c291434b8696276255ec50315792c2e083803b02fa04940eac2a103a90ace16182b304012c2628085710a312c1e2d381090526170453d8274960b004c3aa87710d0110e622284391311177e2ef89e4960714042b885fb0a35178e2f189e49603138c1e24aff8a06081a144c28913ad2a6626f8a12941f1384507456393c6158c4f34a0f880e283a528c6130a910abe1578a3f857a080231ac50309be15cc52845e593ca18d44ed453b82b6045a29bc107006e004a26bc03109ae0eea1ccc05d0472141454c422593b208944e740ff81fe07dc07d43978a7612f429b41e58032008404640bd872e07941cc40b7817a02dc01340418082017c013428385720a0a2f0c4c30992177a2c2c5e1098a17922b1c5850ac513c627889e483ab0a8c15489d713ca075451f4afd87d6103c1f149cd85760a12329c1d50222053c144409f813e273432c89c0813f19a432989c4813705e406589d101361f6c04f88028137027404d88f495f705e406589d115f6201404f87dc95f7026c04e88f6812b02544e74af98dce1dc437a4af7806a00ec4ee84f107a710541e94ac5806e2b124cac64d0c96265257ac179033a06444e889d500b2034c05149fb8222121a002c007000a169c14989fa8dbb0294343c6a70d0e1b7410446f18d2e1bc2579c20f0a390e7e1cf89da8c5f18bc4f14ae58aee2b923acc73b0d171a2c3ac85c095e31cec577c7670eb12bb634b86ae8b07160c4f14a818dce1a0c540468f8d1e1aaa1edc3db07b2158a569cad304ed0fc61f889ce95d7273c4e8805f01192ba60be812495cf158c4f14a7b94f61b9a572c5190e762b8e34587590b712b8610586e58d2e1b9256fc6dd0ee61d1256ec1d513ad13b627689e295a30bc43018ad0818f031c4e8459d87f6120430345978b3a07e42cb45e78d061b9a2d6c5ad0bcd06360c689d495b71d9c3754ad98d561d2c3814ad780062b56281821304152a8e55187608e7b1a3c39e4ad395a6082a370c68f0dc12b4e37587670dbd2b1e2fe84d10b4e2b1a568c5ab0a1217ca567c215041128660ea8a1895870b8c10549fb93f62b0c1394acd8a0608541054acb846e0832564c5fd158f0a442e04ac582f60492561c6ed0e961cc2560c18302492afe11a80aa8d7f1dc435f40df81be274255ec5fb1577084c2904ab9800204a255bc5730a0214fa066c41b0b0a13ac2b540cb8196006c0664ab589a217f410b81630a4201e4559c73f0d431c7c3504ab182fa049a33dc50504220822302c605075219ea557c6db0ee21cda556c3db07b215b2543ca8701452aae27085010ae6150a363c6c70e3e1daa554c67b13cd19f633e89e694f314fc387ca790e1d1c2e3b8870a8d871b0c3b38700954f2a94094457f8afe2782552c7110d892a4e53b84bb15251a963b886a48c5f18bc4ed43cf89ae2782024c049079d1a4e38984b90d261cca551c68315431d542dc4a9f87e2018c1f14a9d8d522a6e3b3870e953302942a28a978d5a1c7c3a64a9582f2049a549c3fd080e2a461e789dc951f16b44eb4a8d8b0a277a545c51d0a32083c2fa834a8bcf0aec2f34a8987fa101c53b83cb93ba12ec1e54a878d522a163b386c28d931a5c3644a838bce2792540c7550b8129fe0778263011929f626a84db040129ee3b8875494f31d9c3a34a778806277c1fa83ba94eb16942e04a7387ca1462529c4eb14a5119623289de94e3140c25c4a6f8b4a1344536c6870e5a12e2535c0f107ea023a534c7730dd1299e2398a6587962772531c6930d8d29864f284eb0c72179c264856c94bf082c52ec69914b71dc436d4a598472223252bca570dc528c61748a3094af029452ac6930d59294e31c856c94a308e42a14a4f846a293602e80aa803f007c00e82a105520a1c2d689e494970aa40954a4984c203f2523c6dd148b1dcc3534a4393ba01244e94a399472274a520c7730db928fe2d68286947b08d4050411f85d209d208cc11f000a0462218c10702310e861d089d4885b10b423d84309477141c2be8532947301044e84a378d2e1a5251ac26901f925c651a8971135e199c4b649718cca19ac4b84a35936a26b4334896e94670a0c4eb4a318422082a514ca2913c528be083811c945b1764515c7690e231d2c38843898712276a514c5070afa15a2023c04713a5289e06a80a4944b007c2758a1887f30fe44e74a23872217e41884a2185d609da50fc01507e60eea351c6970d452876275841b0afe159a50dc15f022d16362c689e0943316b42664a178bea1482236c3f70b1a11b250ac163021600ac14781149427141425c45d78062057c4e745d58baa12bc2eb4a1193c218144ec4a0f80720f12506c045084a13b41e74a0b89ba137c27189e313ba109402283ce895312a4259852087870ecc1e14a098572043c09b4a078a0a08dc1738211040d28162d681d505160afc2d6828b05120ac414c82009407038c2364a01806227ac04749ff939e00c404a49fd8a0a08dc2a449fb8b4e12e24fcc03513ef13c41e843c587660f124fac045082a03224f9c38f02fe0dca4f8c04101ce063c06349ef85c60b944eb82c1021e0a2a4f6c23705ce081a03ec21702ca01e603c800300f927ae06880e301e227444ea823b015305fc053c0a7001202a24f4c0e3139d) (q (ReplayFast.packedGroup 6 0xea44ec459393ce164c4ef458993ce16244f0462b93b6279c31589e48afb279c4f1857d13c10e864f383a113b50e7e4f3839f13b1284650889e688db277c4f089cf08da279a2c6c9e70b1a277a51ac9e7151a278a1c0c38113b5033e06789d08c53279c31489e48c5b279c31689e28c6f278c31b89e4833f274c0cf89d08c7b278c31e89da8c77276c31d89e48343276c0d089d08c63276c31889e6832b27540ca89d0882f278c20b89de8c1f1924183850f0c1d182e324850f060e182a306c50f060e1832058c0b113a1072e0e589d4838f071c4ea41cf839e275207cc09900d206bc07c4101835e10d404c8100820701a421a81af020503fe0d78069086a026407f40fb813210d403481af01f503f604c843500d203f24f4c09900d210d451a40eb93aa03ac4e740f593be03d44ea408b8116273a040c081139d03c64ea89df01e2273a2b0c9d113d2277a076c9cf01da277a041c083139d02b605689d0870b0e144ed438b8716276a180c307069a0c02182c34d04da0c1217dc26d069a0c1c17d417580d20c1c0ba4173860e06bc0b942ff869a0c1c13682fe8ab7156c4f145518aa2278a2a7c54f13c5107e4f1841f13a1109e4f1842713a1157e2b089e28187030c4e845558aaa278a215c55f13c510864f1842113b90ef604c83bd086a10aa219c3bd0a7a0264219442f813214f421a842e817f02fc4e84429877a14f421a8428816702cc4e840af815e274205cc0b913a102d605a89d0818303044e8441393ba278c20989de884b27744f1842513a1103e4e8840f13bd102e4ee840b13bd10564ee89df082a2742208c9dd0822277a211c9dd0846274220cc9df08322742064c0c913a10a2e14589d6850b0a144eb4387870e276a514c9e7145227822b2c56513c515a62b489e28adb15b44f1456b8ad6278a065c0cb13a127ae4ef89eb139d16162c289e487a30f444ee45db8bb627922eec5dd13c90b362e2812104da0d34166437d86fa276a588cb1113c90b3e2e2812104da0b3a169c121069a171413682d284f309e44eb42b593ca0ad44ed42b993b6274c15c89d6856f276c15b89d6857f279415f89d6858b279416289da86f30de44ed437b86f6276a097c12f13a528364ee89e3141a274206ec9d101ba273a0c9c9db13aa064c4e8441d93ba10744e8424793b6278c12389d08837278c4e8841b13bd010e02189d0807b00f44e8404593a201144ee43cd879a2772168c34d0b8a048416842cb82420d3413682ca853b09b414e4145835e04840a2429b84da0c1c14d422780d20c1c113459593ce16544ef458f93ce163c4f043a593b20e944ea424193c609044e840e593aa03944e8423f93b608fc4f1458793c6161c4ef459193c216444ef40ef93aa03bc4e740f793aa03dc4ef40e993be03a44e840e1939e03844e843a793ce0e9c4ec40f3939e03cc4ef423d93b608f44e84a0193be28044e746798cf2279a51dc9e713c628ec4f04349869227621a3c34713b10d161a289d88a6714cc4f045398a722782292c52513c114be29789e09493026421a80691491021e04389ce8433276410c89ce8443276411089e08437278410d89d8843b278410e89ce843f276410f89ce8447273c11189e0844b08944f042298a1e0c1c114429993ae0a644ec427d84fa275a193c32713b10cf619e89d8867f0cfc4ec43318662276214fc307053d0c9619289d886770cec4ec432f865e2762191c32313b109ee13d89d684ff09fc4eb419793b6065c4ea418d831a276a0a1c14313a9037e4ea80df139d07160e289d4839b07344ea416f93b2273c0b789d481cf27544e880e713bd27c64ea89d313a227c44ef4a0593ca276450289d688df11bc4ef44e789ce2792275c9e309d62792279c4f313c913c627889dc89d313a44ee44ed89da2772277c4ef13c527e64f289f913b90b0616089e4951f2a3c4f2463993ca276c31c89e2944b278c4f28a2513ad0b1e4e989db058e2792179c9d905e6275a14bc9d9052e275a15dc9e513b60aec4eb42ed93b2275c17689da9413276c4e98a0913ad159e2b389e28a6314c44f04397872e278229ac53513c1280e4e889cf1406277a235c46b13bd118623089de88c7118c4ef43ef87de27821f5c3eb13bd0fce4ef83f313c1149e29389e087db277c1f689e08a5b14b44f043fb80d2143c21a83fa810b02144e743f793c2273c1fb89de87f30fe44f043f593be0fd44e7422f8a1e01a4183822e845b143c0348307045908ae034850f060e08aa322c6490a7a17141a68644885b026429e8435077a10b2026c12101320ef40264a1f93be287c4f04a1d93c227444f289df143a278a4f7c9e513de274a596c4df0c3627f253ac5fd14e92c5e0838125162e045a071c61b01c6274411d84e3080e152454b89ea95d3041c574424b83b6092a562c10715892cae1fe841313ba138c23983c8965315bc58f846707fa27aa593c4df0c361502156c2b7055a0802062c0c513a10ac615882bf04012c9608482930d7a2c8e58d811c947f0b5c14f46e785b628fc0a246bd8212169c14982728d2f1a5c35e468384e61b9c34186b302352c861468293050d0b064e982c113ad04de09b89d28cef19dc4f34b1f8ade11c258ec5fd160d2c6e2f386b29633017410442f993ae0be44ed4b178d7e1aca143c28713ad2c5601b810702f6049a589c4df156d) (ReplayFast.packedGroup 6 0x51e4588083003a22ac4f281c702762134091889b076e0f640a38183030222ac1e8818509e20dec2e388b4830311cc1de8181057506161e88a5909d9051e1db89e10ade0ff44f281c7109a073440f81470916020c00e80d107ca037c05a89df0056223421283d1030a13c21dbc8a9087e22920c0c47f0225020e04188ac82cf070c34d87730da5020e3c989e5114a10fc45483d90772021402a8455115e09a408081c7109a04ec0c081cd103e27a4455848d11620fe404181670ca2165c4f141678916127c2c18723085e1dd423e84910d9619e43068166810727944528455115e09a421f88a91162276c2cd80830aa219e2042c0af015a009a041c3d913ca09a445888ab0f2614ac31783fb0b3622d40418085076e15342e38027091e0a4c51249e58f8e22b422b88a493bf0f6445689e50852154445a83fb13bd279645883d9115a12441fd88b50a56194433c472980620102384c01500360232367c1930189153e248842e891f22c445688ab0f26153c2a68551099a22d42d185c70ca21614287857d0cf20a84084827309a217d45404185891e137c02d82370a0a01dc0c286990d9e1dc438487430e5214fc309849e93c7154445a49e1915e22b422a88a4886b13f421a434d914a22a41a688aa93bf14ac2be864d1165276e2d0852b0cba22ca4ebc685002515ae51a846e8ad315ac2618568939f273c2788407115210b40ef825104ba275c248843307b211c24ebc8b50c2e19f24e7c4f1080e22a421681df04b6094426184bb09e2101c454846508c622bc29a85710c5619f229ec14f02e60cb21a6c3bf14c9038e4ef80e3139d0ac64f282b113ad092e29e834d0495274e4f18b2b13bd1b9e4ef8b29139d0ab64ed82ad13ad0c1e1838a3e855f275c15789d2835f06bc37389d693bb2c7c4ef46538ca6275a141c9db13a60a0c4eb49cd93ca276c4e689d68bc317844f249d193be2bf44e8464993a62bd44ed44d7939e135c4f042b393b60acc4e944358c9210d4587459d93be274457b89e4816f02dc4e8404193a6274402089ce87a7277c4e883d313b907960f289ce8ac7158c4ef450f93ae28644f240cd93ce27944f189df019a2742034c069086a143c324859c87b70f6c4f149d993b627844ec8ad113c927ee4fd89d68b5b27944ed85ad13ad29fe55689e294ef2a7c4e74a6b9512273a530c9db14c2278a4eaca93139d18164f389d913c218144ea4a5393aa29fc4e749f794ee273a33ac9df13aa29ac4e7464193ca27dc4ee45c593b6279452989e2835b2a2c4ec404993a601244ee419193aa276c0c889d2833b274c4ed819d13a104d609a89d2831f27544e9818f13a1069e32485c5069a1902090c1af02420d340d3409982420d3404c81ac834b06bc0908099034906ae0d78121069a02640d5463f8c9214f41a685c50c7d191e29e834d0b8a191a321c6490a7a0d34321419993a606644e8419b93b6066c4e8418993aa06244e9418b93aa062c4e8462593ce18944ed462193ca18844f3462393ce188c4f1463393c618cc4f2406180c2273a033c06713a1019603289d080c7018c4e742f593b20bd44eb42f793b60bdc4eb42ef93b60bbc4ec42f193b60bc44ec45538aa6278a2aec55d13c50dfe1bf89da817702ec4e843838706276a124c34d013209222cfc6490a7a10d42cf42518a7a02641a68250849b14f404c824c849f14f41a68099049d05a64ea8169139d05ae4ec816b13a90ca619489d882db27640b689ce80ff01fc4e7462f8cea279a300c9d90c02279a2ffc9e70bfe2782304c649060e1822196c32d13b10d061a089d88c07276430189e086570cac4ec4097812e273a049c093139d023604689ce812302444e741118222275a096c12d13a5043608689d2821f274c08789d686870d0c4ec41a9835e02641a681a8834706bc0908099069a068a0b8c069035e05c20bbc069060e06bc0bb41338266274a09cc9d30272275209fc13f13a504ee4ea813b13a504c609889d2857b274c15e89d68587276c16189d28593279416489d2848b278c12289d08487276c12189e2828305044ea402d805a273a09ec13d13a516ae2d589e48b5f16bc4eb42818502275a2bdc9e30af62782295c52b13c11666324853d0a1e16622cbc6490a1e10d429e85968b43192421a850f0b41162e4f0858b13bd14a629489e089a7134c4f044d989b22782047c08f139d022604489ce806300c44e7405f93a2017c4e744e589ca278a2c0c9e30b0227822bfc62f13cd10364f1840d13bd15362a689e28a97152c4f144f593c615fc4ef430389ea2772025c04b13b900fe01f89dc84a70d3404c853d04a509b6136830706050bf61368307069a0bf2505ca0b13a1007e00f89d682270484136811293eb27744e889f513bd166e287853d086a166a303c6490a1e181a2acc55913c5155e2ab89e28a1b14344f145098a122782285c50b13c5141e4f1850713c10cd619a89d8866f0cdc4ec431d863a27621d8c649035e0d341d843338666276218dc31b13b10eae324834d060e0eaa0e4c1c913a90c8619089d8875b19240d7834d060e0eb21d7c649069a0c1c0d783ae86730ce44ec439d93b227541ce89da8747279c1d189d8863f0c7c4ec41d183a22752238c47113bd119e23389de88d311a44ef467f8cfe279a313c9e713c6189c4f245838b06279a1d4c9e713aa))) (q (ReplayFast.packedGroup 6 0x27de01889f687930ecc1e443c787660f1a5adca8f16b50a2e56e828a94672b74519428595ba0a12143cadd050d274603389d0803f0a8c00f4b6794860f422cec0370b3922a602788a885132b741444a1f879e287a5adc4eb05762d6a5b2c10b054e2d8e239812896c308fc1004b5f92fe25e4332898296bb13ac15085e296b718e45414b598c22195c04f4b57872a0c625aac5ed0c152d4e31c82470ac92d4630a85d2969f14d41308226952b041c54a4ad38a06016c1758ad2969b132c013469f8e961a7a5a5c16314e3036403c41e383a613bc0f1472b8ee21cac5384b498d8a04a2568c50100ba08e45688209042605ba525c18314952d1e2808571161d2d16171848980ba12225a1c62b165d2b46047809300ae083c5684b418ae214fa59fc5a908e60a9c2ec4b3d95ba0a1c145828d05c60c5a59dc0df011d2ce615d834c8bff28e42ff4a37946e004a39cc7730e712cde3a3872f8e5e12e259ac6b902352cce0c581d0966305b40474371831e0742172c2a1058e185c1c882e506e12cbe1638584963b042458e4b2b8e861cda594c4290902190a591c3d90851284e24c813a8e5b1dcc3968a12953300c40134a218c36137c54c8a2113f928263b387650ba517fe0ce8a0885f314242d782f90bfe1d8631285f28e4f1dc43b0468580261a1411c87268e4b1dbc1748724963f017c0cd816d05de056258ec28f02c22c8c1394b1b89be15d4587c6130a7d2c261ce8386829305243a74afd821200ac50d411f851e047a57bc39f15512bd62828ad184720822560c0730d32141411c86da957f0ba4557c6df155b2b6c13a4a9f851a046a549c3a10cf928863a3872f8ece1cba375c2a50b522cb43a387670dd628823d0cadb0e011abe35787050e9e27f2356c71f0d5a029a317c23705d618bc3d0469b8ee61a6a546c5a9054a2a2e17587250d751b6e3b886db04112a2612482590cf92a1e1c0855f070909562bf825494b3296c3aa4a4782c206ea522c0d702f62a1a51fc13b0153035c0544a3181ae28960bd80a285a715fc2b242cd859a07ac1694a19851a0d0a4f3c28d0b81279656e828d052a0bb451949e381de0ab24f0cadd05f216bc14549df82be04ea4edc1db049207d416849d98276273e06b817f116122d60af8074916308d405348ad84122abc28d47438ee21d0a455c05f01be05a404748a784ba0932452c05d05d6122238dc71f0e35226e17586ba903f08d447e4797843e0864158479582fe034c0534793806e2b023bbc10700560a5408d46ab8d8a1d2c3558a4e8eeb015c55f476f8a0a1cd23a9c02b02351d4610a87c88e6b016c51847278ee61a9c05247258dbe2b6c13b47238bca276238cc0d101ae1c5e02f80908dd3284451d46cd81a203540b781e48d97086c11082008d77140c27c427189a2169c17285fd150209c2358c02b16491a5602d81cc8d1b08d43df45478bee2c222a2c23b0aea185c256c545095a151a24dc155093518be24d87968b8f0b6c1654579830600dc08582eb00ba08d413b80ab148a1ba2111c21d0446080222fc5750932117a29ec19d026d14de1498a8f164114461a685110bc5144e11283968a230a8c54744f980ba08d410643d787ae1d7227bc2eb04e9128e58d82748943134458e449f8002046a24dc5f10609123e39c87730e31123652380aa89170b8c244c5050472083223ac2670b3d11962b7854288c308c4171820f040d109625f8a8287af046c1eac71f0d750efe3468012876f2844298437d82de024a1bdc7790eed0d36315858484ab0e841c441cd8a0a08dc175820c834b141c2848642830f013c45488ab114a0efc0c2ca43079904c609888b51162171c455418181ce032a0a4c6e50411051e3b8872b097104ce0a783008263229402788a911560d341df84f0825b13b454840fb897612f457340978ab6155c266404f915a013c07d88af0cca22c2049c093002e025a061cb250581013e45680fb009e19f4248812d0c4e18ac0a380c302fe08ec426888d026206a44e7813307a1030e45680c3109a06d43e380b50291030e0618149846e22320a3c17d109a06ac09080b302961f1c0dc881e825b04b44554133890610ca096c05501f619f433f85eb092222c402788ad091a172c44d812d0f8e118c453848909361c843bc86cd028e04cc42681b3103e14f40a4817f0c8e106a0a4c133109a227c0a4857f06f629640c34147892201542398415082605ec323837d109904b60dc81b5103e21340a5813302420df2027c13b114a015407d88af0f2a19f433f8491009e229c23880e701e2071c0e680590056213440f85370306059434a862b0afe284438284df0b4a144428980db8e6a12e2027c055115a04b407d88af08c60f643e3804f01b504b625184750941036e12a84f70e4a1c9c3b787530e2e1ac43a883d501b610cc2bc40fb916222ac02a88ad091a229427c8461114e122423287c7009e03ec096849a81f70154456848d114a13e423088a7091211943e3804f0ca2197445a88b30bd6181c07d849d025b1c943b7871707ad03ee02a88ad08ca1f1c23081b9036a207c426814b02e2135a041c03b079101564568055114e11244524055915a020c4f2814700aa03ec40f81b3109a02cc1db40fb811205340b840558106279402a80fb02020224134881f115e06cc222884d1152054424981a50259) (q (ReplayFast.packedGroup 6 0x34403a8a391782308c62180cf002e30da621c05b058e067451c8505046208f46218c459762006409b4c43805613841ff85750206150c029874d186e1a8445a4c41984630bc5bc4c3f951e0a2a617c1070056057c61c8c2e987b0bb4616ca8f05092cc66118a0b1662091c616839d03262e0c06880df01ce30d409d4c3b85da0ae41c04c3580b600ac1d98107007611cc61c86890e621bb43b4869d0e1a020c1e3843700ea01dc0ad820f14320bb41c386110ba128662d482a7143130b65988247186a28e40ce80cf0196015c00b805f01a200ac0af8c3b0d3a1adc61685fe987700ac03a8c37879e2f8261acc23007611cc61a8a9518761b1261acc2314162cc41238c3505da11cc06580d1186e184461d87690ba130ee5bc8c398056016c6154c378076041c2b48387071613d41c682a1093204a435f86d10386057c5bc4c35854e2d1c614c6c114d21af2598cc231852064c59885050bfe184c5058473186a17462f485a50ba130d63098a0b0ed21d2461880e7019608c42a0856f18670fcc2354b319846184c6148b31027530c61ff8b1a96632cc43638b46985f1ae408b4c2d8212045a614cc231416184c2f485a5185230b43b485d108e617fa616cb790056016c2ff8c2b8766041c01d83be985316945058c290ba62cc41508a39033a04dc09e80190042033c063823d16f2040c5d84c29852604243b583d516f200ac613c15f0229309628281490a8106de2fb85e90b4a13442e887690ed61c9c25c8a630ef6002c336866f036e049a611c04507992f660878bd89843017c06f80c6983f15bc2994b8383262e0a1d6c3ad03ea0eba60ec20f07ca1c5a60dc5070afa2b9a60cc4c7008128ae1e48a2b0ba1305e38f856f0ce528b651683c8982b163c29947258b52042c153872496c317141218b609827017411c8543152e02aa608c5710a81303e2788c0d808a2a425f2c05901a62f92605c623090d01a61f385730bee165c4db806913450b7616e83aa9803042c6004c098ac21c5a603c0ab180b2b641b94c038c5619e2600cb7117ff004c37747618c021d8250cc27704e60b8c50c4bfd8a0a150c453c7730e891ec611c879d114e1ec21edc3db097a14345fdc3fb07752fe60c6815897ef0fd41dd476185e21d825fac24d070d2fce2398082971b12ec5c646db8a06134402d821507ce148428e82090db617dc2b7823117e315fc2b44bef8ac2017c5f6ca39033a031a5f5c56f08dd2e5e1cf867895d7158457546db8a060ecc2708573172d0f6e10a805b0a060f6c2e2873704621b6a5f4c26304510f6e27583e70a3a15bc07d85770776189c1ed83fa97cf03440654be582fe02822bcc2a30af12d462f48b5097c70b1c51c853c97c30f941dd4bdf8ade08c44564bdd80ee2f6e52e820897b30ae41454bd78d4a1a62525c5e914952dee2b68b7b04912f560bd80d301412f4e26885f70ae2146a5e8c2e3159b016c5664bcf95ce159c308823106ed2f361d983ff14412f2e18e8aa8979305f41c98374978713ac5e14bc781a202825e2c18301412f0e283850e978313ac31c8507048e15b25dfc47d08fe0c0252fc05b0a06297c03d4bbd847612b25ddc6a30ebd2ee602c82e7042208d40398a5d04091bee35086fa976f16342374bb58dca036a5d9c72b15412ec61e783f307752ebe0688072975b0f2454e80a2975715fc51a8568975313c45484ba78ac2023a5d2c2c115052e8e07880929743051c3aa4b9f8e921dfa0d5c0f108d1068e0d5847f03452e1e2818b8715752e762698b7e973712143214b998dfa1d025cbc72f0e7614725cac48501312e4e2788a649723141c275857d0c4e2b9a5c7c6e109112e3625e856c9717141c2be857f15cd2e2602f80c68d27138c239869307912e1e0a38736970b16342334b83848e032a5c0c2470afe28a25bfc57b09fd29de1f88a77097a0eea5bec2130a350e8e1d186789577140c55d4b7b8ada097457340fb8ade15dc31380fa96f30fe426b411f8b4e047a5a9c4eb16a522d606c88b496ef286c09d4b75830604ea512c05901a628925b9c6270ac92dc608582a704e52dbe37a830e9593169c5644b6d8bea2aa25b5c5010a912da631385de94db041c29d4a4b8bf216ea4ebc4eb0b5618cc2ef477989721bb23b9c50314d91d9630d87648ee313241454767807211cc5254765855217623abc4730e1a020a3a5c5fb167a1d2c1c882b88e3f01cc38f80748e970c5418c82e3051a0a2238fc20f07ca14d2382c2e30d760bb237ec7050df9004e38f80128db31c7c36c47138e3e1c4a25cc74b09710efe3a583be8e931d2c3a446898ece1a2235bc7670d6d1cce3b387648e631dcc4eb471d8ee61d5a35ac7730d691a063b886808de71de437944b98e6212e2348c7330971004e34880128d131a2400946818d02004a253c20f044a016c253820888f31de438e847894030fd45004ad3842a2b4a172c2e505811a0e084868296cb041c08b4b5f96be19fa54aca950339144615085108eeb1dd402f49dd8ae6277231ac4030c692d1e01d8b64967f137c5a34b3189c62cfa030c0611661279614989e48a8b100c2a2471981b21c622a3c4d10a8d18be3178adc8d9b035c36649cd95ba2732141c10f050519d6018867481070ecc0414a1d8a0e2872066c627019927b628289ec887310fc21c4a6b806229aa4eac03113a9) (ReplayFast.packedGroup 6 0x2ede26a8a7d0b360b7c16d89e512412bf62688031073e0eec24383e50c6214641c483870e6e0a8417685e70d7910de26883ff0ae613841d9843717fa11cc52ec5a716711d8626284c30ec127c60668b788db70fdc2c683968b332f6c03d43dd8526169c0848c530239060661c86b916c903360158067073e2edc51c819d18de085428180cd18ba06041ee8017036e31344f8823101a231620c0c19d099e12f425f8c350b4e060427084e3048e17120c0c3b30a06085402d81470e5e1cdc36f86db03020822066cbb718de140c10a805b033a00ac0af8be701990f6e52e8072819b1664637806715fa129427084e3048e0f6c0664afd8b320ecc0af8bb718de140c10a805b033a00ac033839f15fa01cc03d80d107ca032c1dd8231099e12fc1048c350b4e2ed257ec503042a016c34c869d14b61adc104823115fa30ea2cccbb718de140c0ce8c0d098a30d4084859898df019c5db8a1118de04ea638c39f0c4a0bc41c34c6f9702141402d819d0056057c058802f036e3134118823d01a2040c2c683f3072e2cc61078b30816302c408485fe98db28e41e64c6382720802630c3cf07760fbc2434c3585da2f625dbc02b00ce041c5db8a0d048e2e041d9803b17560f9c63080d101b22e0a5dbc107005630d40c98bb70a0231741d9803b18ce032c06880e707ce318602d82150d02317e34c807698bb064c0158067073e303402284bb042a0f740db8c4d046203440738c5987ce2f721eec21500b600ac1dd83e507ba032c11882090dc61a840e8815b00f50f761f2821501a2039c5ee83fb04620f740674bb7986a041c015806700b6308c1d9803b187228dc37687151886039c5db4c4389c20ffc04184731672310c1a64bdd80b62f72628c2ed05de044a620c02b18c201d261acc2f18452ace0158c508b33016c25d815f0056166410a8ab317cf31340db80d104622cc65ed8072956700ac1dd83e5022e317c03d459980b6019c50880b1005e31341bc81b7047a040a1bcc4c3097616341f985308163057c0158bb118c2311a033cb310162166451c837900cd0606118818080cf064c610802b00b608541238b83036e033c06880e700ce0f9c62e8ab300ed0de65988c2309c202c40c98599147230841bc89f101ce00840658c5917c516660588193073a16640b780df03a11666058819318460ecc598803b020e00ac63381b70196039407380d1073a0de463183bb07f614342e28a0b18690de61ff8068836f005400b80ce81632cc46118be700be02c451c819d17de033c2bb849906f2091a058c1b7016216646204c6b8342066c2434af3811e02341f28af29883171431c85e08b3302c46118b3117ce017c62080c9002a166261fc2bb05da30fa629c69701b52d1e176828a8b332d1c2cc83f504321c5a5a3c571168d31062b88561168f12641bcc3ff0b2e26b2058c1b701620de41bf85848b3300c42cc40b198462cc45f381b70162091c11e805f189a031c01e8b470b3215c41ff859710f2048c0a282b512692d1e5f38c23166206dc0588c4d048e08f411884370b330fd423583bb09aa166221bc4e107fe310455540b1848e15c427082310ac2037405883ff0b2e2aac43c8747028a2a6c15a8083024624d20dbcc2300762cc45f38503141611cc0db8a950d8a1d245a38c5300be032400a873d086e0fd438b846b0776083c2b784cf0bee146a21bc03b0e220f1c21b808298a700ec2398a0b0e220f1c0418561086f10dc6354b478462091c3098c10836f308c2398a0b020e2f9c5988503168e032c12386130ae206da5a3cc2308e6282c01d810700be2cc42b080e11896091c0678015003a2c7c53b8c6307760f9463586c5168e04a417682a118a531ae2bb873d0bee31a6268851898c712ec25e84d50b42159a629c38b13c218f42434be7966200ac0af8c5317ce0674281821500b6318c06880cb0462091c1048a5b0e6e2f4a631c05b033a28e4039869914b6082411880cf00422f8a5f3cc5302be2cc4611810700762f9c0bc8c2d8076041c01583b30a06085402d8c3900261ae436286e3022a0494105828d05420b8c1378c2c97cf308c1d98b310056319c5f38c6298cf08c4123850118cb085402d80130dc60822631c02b1662308c1d98c5098c3045c62fc6b70d39314e0af802b1662308c1d98a0b18b2314c0ce8503042a016c06580d100e61a6434e86a114b61adc10582e315fa2f642d184d10d21317610a850307ce15dc28e84cf17f5314e5988a0b18b2308c01d847318a6032c54a8c5b98721b1262cc231048e184c2b88c57842a315602d8c2498a7308c59883b30056057c083803b01a2314610a8c4f80b61a0434c8072989715dc23986130a020ffc29f8c418e1e020a598cc4103262cc402f822502de037c626808c9663310409d805b005631040c9839d16622f042828c2309c20ecc083803b00261d3462582bb05da2a3c1c2838105161844118801d0042152406383ff01cd312e0158c2300b630e43768c4103260e745988bc10a0a312c0738bb1189b005400b80c698970ecc083803b00261d3427083ff0aea150c29f82310c220e24621c2a10d7931065988c411892310c5bc4c4985da2a3c5ec4c4380b6057c0158c41033a28e408481170d721a7c62180c7002e2ec4623c02b186e22d2621c05b0056057c59881091882067408b86b90d3e)))) (q (q (ReplayFast.packedGroup 6 0x13d400c802f006611ac298853501d21714195833d0a6e28cc14482af098a2dfa081c7a104ed02de5bc80d902be0f3c0348507184600142e2882115ba2f0c02d810f02ce28442be86e90a62088410d83ef0dae06640cf8171016e00bc08187b90f7a11043db40b7816e302c51446d7821e28e409b813d035e13945ce416796f203640af802b079e0e4c24c85e90c2a059c0bc81bf0dae1b6434f8781182d059e5bc80d902be212c0b38c46909700bc62681b704b6040a410cb790947169c14980050212057c01584a28b8b0f3c5bc803b01862f0c62d8ab081870a8c6148ae880d301a4061813a89cf1884314848687bb06ec06884688387185c071c5710b89030e06180e300d2308c00281c3163e140427083b302be00ac26883dd15ba0b04547810f09ce0a2c3598a5b17a1070e1ff81c305822a3c087828b15ba0a1c3948325064608540af882083870ffc268850109c20ecc2d380db0e5e1bc43a386bd156e0da455540c396f2057c01580e300d228e400280c317620fcc00c81c30a6e0b0454781370516067c17a86430b0914de08485a70526128e17584a30239139e08b811902120b0429b41c3805628442c6846b072e08dc282805b01a22cc2061cb7902be0f3c07180691846138400283ff0186070c508884b05822a3c08785e305160a1c26184e709e60c8c14b8299027a14cc2c7820090972de40158293021204743bdc6b30e8627f20e1c0d9072612644da874d0db2070a061c61102be00ac2c282a101850fae1ff8b2c81c701a409d8c23000a0fac3bd85011096038c16b492189721bb435e484b8ef60fac002861b184613840af884b0056140411b805b042a1714104856f0dc611ac3508bae909700ac0af877f87ca140411b805b042a16623bdc3eb000a186c0348a39184613845bc8bb107e6057c00c8b850bd216943bd85d3054204dc0cc819f02e21914425477b8ed21d240cd86738ade119a1f5c00518460ecc1ff83eb09a2169451043eb9846001403484e107fe0fac1e78b790b4a19cc1dd8019005e00cc50883ff046e141402d8b2d179a1d1452081cd041a129c17183970a72163c2c484c9055e0a2a339c02b07ca19cc34c805b116919ce3a18b2c87d7186c2ba8393093226d43a1877b0bd219ca034cc2300762484034877f0a022e34073846908de0f941fa83eb0ade00ac5f683a909a22ccc08385850cf20a842fa85190e6e1cec35f86b7024a045c0bc815b03a12fb60348c23171a039c237856f08d20fd43bf84e1000a185c2e24b8d80d2308c6178b1f8ac20b5a579c21901211dfe6118b7907e630bc58f41ad98721ae2034cc23124200ec08384e1076600141ff8bed0efe14042b98069075213445c68ab70e8e1d1435b8739035a017c018816f01be2bca0d6c02b07ce046c08b828d02b606b25c6c5730a0218442c28679054217d45c687370a32146c1f283e7041e00c406f8716971b00ec3a186bf15560db40924069800a308c1d984e100760ffc5f6877f0a02185c55b87450e7201a42a38bd30062037c60e477f820e2de4015877f14220ea45fb86788eff00ac0838617146d19c633885110bbe2ba430886c50e922ada338c5730c2e0e4c24c8b8d0bee1dfc3384bed800a308c1d984e1007624841ff8bed020e2ff46068ab70e8e1d1454286b714822ba415082a30b0a2a3c310862918a600c453b848713f60bcc1454c538056057c5e88115051a0a12606c03b0c2216141508ae90d8a1d2411b8aaa97fb15cc2cb849913592fb60838b790056057c5f682a10b0a2fde3088a3780b627f451b874e97db05f458b4b338c4218a4243816b16652f6e02d821511592ede0188bf6971b15c430b85010e9208dc2a04b1f81ce11a257ec3ff09c226d450883a913fa27c63088678936b185c4fe492198460014239803b020e13844908a630ed616943b24921855204a2387c4e107fe020c3878ab68b8b08dc62b443787ca0f9c0d0c0310775066e11b8505164d033610a8bdc800b0334002819301be30845c18a39086e0112033c4e107fe0f12002c0cd00be00145f68005019a00c453b80670b8a091c2bf80cb0342066c243850b0ec215b22e2c005019a00c461183b313e2140c02f806709c210dc0bc81270d8a1b042e2873d0d6a0fd438b83bb08d6023c10784cf0ade056c28d84b90b660462093c03b020e049c092847305420d322e2c6c50d821c445348c42886f03344f88067019608c421b82d787ea11a2002c0cd18460ecc4f8805f0ac2001451c819d019e08c412384e10ae60ffc167c4d117fa168c045c5a718690016066803114ee27c402f8067073e0014123857f0ad215bc5c683bb01160224490834b06920bb417882ef090e0684067838900860b5c16784eb0b8a13245b449218a06180463586010bea0e7c1c382ef15f9001606680dd01c215840188a77184627c4033839f0ae60ffc5ed80050342066c58f84d50b3626dc0a282df124216d44da4b1f80620eec243808b01120bc41a4400580ce03344f88c230ac22f6c21b823107fe15cc06e80e1006229dc281805f019e00740218b1f176e31c42708031073e0eec243808b011218c41a5834907120a3417682a10b4e1344002868297b703340188a7700ce18046358067019a27c46118561086e08c430085f507fe15cc06e80e1006229dc281805f019e00740218b1f15fa) (q (ReplayFast.packedGroup 6 0xa545bc802b02ca084402d822d17822e045c185a50bd217e406880730d3a2bbc2de422d800a2de4108816501620f7434e40b1800a0594015805b0a0a01ec31f8c3680cf0014058838f00ce058414a822d0bfa084c18c86f514b6179c18786d384260e56173805b0dad08b611680b1000a2de41e783f3176200cc1ca850709ea2d3c2354395871e058414a839489471bdc1eec6b702310e5650382e70422296c5b7422d800a02c41c7806702c20a5411685fd04260c6437a86f90bce1a7c0cf830f84ee042408f422d800a02c41c78161052a2de401580d905ce016c10881bd80e61bec18740b180ce067451c800502c20a541168247019e032c0db805700be0344015821100e61a7c37c80b1175606f45d840b180ce067411682470196034451c80cf00be0014058850307ce2ad2058c067016108b6033819d072a0ecc0028161052a138428283dd17de00ac0bb82110c7e2ec42fe84a3021e0ae44f0860d104a20f40eb822c8947134410885a705d2128a31fc05b17cd0f760338505072a13841d9800502c20a5405885fd09a2084c2b9851b0e6e1d0439586fd0b46169c18b82e317b102c60ce8b7900b6212c058439580ce31b20dec5fd16ad019e611803b076600140b082950f7a17f42688067042606f41c78319108e1bda0dec0050426041c0b08503048e06f428d85210ade049c1f2846b01a22acc2b041bd82c22202093c56f0aee2fc2033c005052a308c3de84d10bfa05842808127071e05f403384310d721ad439e86d30376034431f4067807610c435986b50e161b4c03381bd08ae06ea093c005052a308c3de84d10bfa26d409380290056017c2b08bb707ea024423581ad89b62fa2093c005052a308c0d687bd0bfa134441089b505762a3c01d83b3020e058408a86b30d721ad435f873d0da628540bc81270a8e0e541f283dc942b1adc37b86b3000a17f43408057142a00c42b08bb707ea032c04884db047b08f41144a1598ce085c067801d167926d628081610ae62df4440c73b108f1adc21847bd800a05843de4821984600140b082950b4a1ef421884d1000a17f414a83d50eba17023dec10716f200ac3c0cc39048b1ae408a41ad9846041c0028161052a169c0618245035a169c5e085fd04260ba418b8af904e906b661185a7076600140b0829509c206b4268850109721ae421841ad96f206b450a477985be0a6a122c473020e2dc415386ef163a298c55c4043848a010c0f147658a02185c60846458c2e1384071463f88de11a42b78a7288c3041c01d868088832ac43638764878f1b1c09543618b4a17dc2f48bb286b71cac3aa41bf88e604ea0cac5a516a20aa409d418b8c8a11f431f41678286087c10040b78b520bac281877902cd01a6252851c800b02dc002816f0062017c06f808d041e023c1f2867500d206fc5bc827718460d6c2758a8f03160ea4313867d1506160c0a087968317308c05b81bf000a2de413b80690a06017c0b786750062037c04783e5011a083c1ad84d1043229dc2fb85210e6e296c1b081950316121c275850b0c66143c21a8ae686c3308c05b81bf000a2de413b850300be05bc33a803101be023c1f2808d041e0d6c5478c21019600742308289065e07421adc4d10076140c1d98a0b0b4a11cc537872b0e1a1cdc1e483c708821472002c069037e02dc61180050f021edc10a835b1472043c0c782c1026d0d6e281805b00560ecc083803b18721a2436286df041608241b0835b02491ede1e78bc28f03308c0028781016e04ea3c0c107007630e41548473169106fe05b80691846001417581bf00be2de4018816f01be023c04683e5041e1e023d0ca39031e30823c0c50302120ecc2d3829309a209d437686e10e7a12e410385210a3a138c11885f70ade189c2b446d78a06082a0dfc0b7000a308c09d812f8b4e0bac084829304ea30e437640b7837e2c7c0978005184601a405b850309a206fc13b85c5151e13ac0be803b020e00c436b82f505e62da424c85f70db2181c09282a1150618dc09088808daf06fc611812f04ee00140be8069016e140c26885c5151e13ac01d803114ee1b5c36c8b688e33142c30085f28db31afc36886c50e7a13442bb8393093217dc28d85190382083c1f287188daf2a3c275817d020e04941508a83051618dc31989fa8b8b0ecc50585a515621b2406d427795ba043c39441bf816e1344034812f18460ecc002815f042a06fc13b84eb151e171408782c105160a1c5b48323064a0c9c2fb88248b8b057c0be8c2c84ef08542688503141616943b980db09461df435182768947140c02d8ae101b509de2d28a0b042a00ac268850300b6036c03d80730dca0f94068820908d615ac1b183510ade17dc2f4866e837f08540af802b000a067c1f380d90d361a84369873f0a06297c5ee851d06a20d840df844508aa211c4b18335116d088617083b082cf16a41528276825f00141758109016e308c2d3829304ea1bb437080c3147204bc251805f006215841fa80c90e2e08c41078afe825f001461180c30526169c084806905d609d4376869f016e059c0cf84eb09a22c1c2fb862716d21614265812f0e51030e01d80c2833f057c10a83e714e1059e2d380b709a2308c1d9800514160a9435e86ed0a0612e203cc3e700f102de0348c23000a141c5bc83cf0056057c05b8bb107e6) (ReplayFast.packedGroup 6 0x2cdc2a1469b81ae04ea23cc0050a2e08e404580f50a021274203803909c20174052847914aa0fd43a6846508d5145e002851701a6033409d408b81ea1404002849d080e00e427083b3019a034434d823900ba029423c86a9176e133c25f808b0e5d212e2d3872e8d37034428bc0cd0276001401580f5093a057c11c80590a02101c01c84e1014a1a9c52a869b0e9a01cc03a85170a8511e6203803915562a5c05240f581ea11e41f984688f070424398447996f2001424e840700720ecc066813b01aa016401583cf02be1bf423c87830212312223cc2390a0a1e0c052810914aa30d43a684c908f103d60028b79093a101c01c83b3019a212c5d8813b005e034401583cf01f207a40fc878301ea04242648c34909700145bc80cd01fe04ea390ca5b0df7140402e8239042608221edc05904220f6c33d40f5805e0fcc07a80f904d2098429a437d844a0df224ec0cd030903d607a80330939186602c850104722b3a24ec0f718c511e626f8b1b0a86284460f44098422313a1e5c5cf0249033637d80cd07ea06ac1e584e10df6212c06683f50a0210243398005006e05ec60943cb8df603341e58bb6881329ac00240cd819a05944258217000a016401586fb08120f9423480d1001201ca204c005019a0594425821700b200ac004807a880b169c1f4c0130d21057635387450a02057400243b580b200ac01b815f01a60ed4512416b82d62fe21dacbd700e9033642585010df6001401b8239019a0ed40188bb707ea12ec53284e10ce6150c609874502f629040788ad0876b001411c805d0a0200dc083802b042a082436f86e314821a2452a87450962057605288810a850336002884b080e10242028b9314d6137c002823900ba140437d8037020e00ac10a82090dbe1b8c520868914aa1a843a284ab076a2f541ce80cd07ca0fa4234846701a215bc039854102ba186430984790e0e1c8405e849d0f4d033600282390a02017410a820914b61cdc01580cd0a3a22060688bea8cf7016411c867a90971bec1f9800516f201640158037020e08e4282884b000a11a423380d10ade1ef2425c0051762005420383cc908f083c61247cb800a1ec611c82130f951bee00282390df51e760b080d70f7101f62b9850115561d142fe84d100f91bee00286fb0f62083c3e5879c80d301a42a147cb8ae61404201805d041229043a28543094a17f445647b1908e1e7437d85730a020014201805d0472084c10487cb116e22fc4488a41089a09743a287b1049a012c4254847800a08e40688005080600dc440805d01491e760028403006e1e74001884704722204518839d014a03440b780ab02f20742440c6fb0ae61404002840314aa1d34555854309ba29923cec005108e08e401886fb00ba1e723d8caab0e8e1d1454d8adb0e72151c621479d8ae614040028403006e041c3de80d702de00140838037080614042b987bd01a21e7400d8709011e083c1f282090dbe296c3448737095614723cec573000a100c01b810710961d1c34483b30f621e740ef8a909097001455586351751211e37d8005005603541f380cc904312ac34047bd814a1d7c52a84b10e9a150a066c501047203323c1c05d0d091bee37d8b7902ca00ac002800916f2035402c821100e51bee0028b7901aa01640158403006e041c37d87830d091bee0028b7901fe0e7437d815b005620843de483d9482122a410cb7901aa083c52482390a0a00bc61b8bdc8f7b001406a80590056100c01b8239014a1aa435b818f0f430a3414982ed06851bee0028b79005600dc08386fb04721e061d980d500b2100c3afc0a50d121aa237dc00516f200ac06a86fb0dfb01641078ac08df700145bc80d500b200ac1e7840304720294353869b00ea0f9461b8015005e2a444f484c30a691be62bb8b0c8da713ac5b4469796561d922b5c37506e60a84171828a895300ec1548b6287bb296c50341818b522dc2058c3b300b6118405840fb80560602058c69900f5019e087828680131a7435b8b64800b019c00480e705ae0014033800901ce03ec5c182e70162084c14a856b14461bd452d86d281f7019c00480e705ae001405885fd0a021344004821300ce039c5f5851b000a059439d86b7052a0462004c0670012037c3d08005016217f426883dd00620b9c109829501f60c5c0ad805f011e0f940838abb0e6e1cec52d86b715ae046a07dc00501621a5c10984d10bfa0a5437b86f915de1cf42e084d109661694254851b01f610da34bc00500ce02c42fe84d100120f7414a85010ae61a5c28d87370e821d0c37e8c2309c20ffc5558ab706b20d8c18846d7862e0d4418c46978162084c00243dd81be064c5c18c21019614042b9804504622aac109874500fb1ce428d40098162134400285fd00ce00ac0b283e7042e00241738a5e801b1adc08e400987ce064c00486a10e7e2aea004c21702ca00ac03e807b01a20034004800f18ce032a116c6970ebd06de1ee86de831f041c08d40b196f2016c00280b1042208b41738a0d02ca00ac03382950dae063c37d86b30d72296c34f820500f608c40db8c368df7001414a8b7902ca046236bc02b0c7f041c3c0430f80561bdc37c86b70d3e0474006807281630c3c0028b7902ca00ac1168067052a281c36f86e30d6e1a840588a2f031d0c3e002821116f108b60338193000a))) (q (ReplayFast.packedGroup 6 0x19c6015878288bf036422f45c5873a0e1227bc15b02c22cea226c6ef07aa0462220c4cd029a141a1b0c4eb0bc506ee24183bc835f01745d641a18d7a169c149835d04e9044611d80a681bb21f4439844910d901f601883bb0976133c5bc80cd020a0374280807d021e2d9c2d382930766138406d86f109ed01f65bc80dd0a0200c41dd84bb019a008400e81a10c82138401d807d000a27540c1823b022219cc2a187470e9a1adc52a8a010156056c0018b64822300145bc857314522aac4c789a30e9a1134356407d803a03345bc8031077612ec06e81a10c8200ec2708501097e133c01083fd022215cc216867101be023c048815b02de083c2fe829500fa146c5cc86d682230ff400e80cd16f200c41dd84bb01ba0684320803b09c2140426a84db097e00840d780c302fa04441b084410b8a02441078219037605341258419024203122e2c9eb0ac203cc0768aed04760ac43a785490c222a0a220c095011e083c0a6856086c30a540b98161140210c416dc6b70d5106be08280cd16f2008433a88a502b6084c0d741a18552137c30d85a507a200ec23984410e1e28b407883fd08d1037600e8a1500620eec2678b79019a04141d980dd021e0bac58385f70342138c05b41a1897e12ec5b440dd80620eec25f84bb019a037408881a105420aa45bc803116d22a0c2fb86330c6e181c2438a77083e10342a88183013215dc44341bb86520cec14241a180620374088803b077612fc2678b79019a008408281a1011e02440ad820f0a0606bc0b7817d15d21b143708360835f0b9c2fe8295062e1bd437b8a5b0d6e2b5c08e41a18062037408883bb097e133c5bc80cd035e034401d85030376084c0b980df034203c20ddc15b007605bc0be8ae9162e1b1435f80030d1e1b440dd8393147a001420f84270b8a0b6a0d7c0d100620374088803b077612fc2678b79019a008404a820f035e05f457486c50d7e1b84368823f0a060d8615a85c5000a106c20f84270db20b6e243862705ea1c6215ac235163108fe1c78a46835f083c01d8b790042037c33a81a18802060c0a6c503046a01743438a4e81bb00c45bc80cd004204140a685a70546030c0478a8b01bd033601080310f02033411f803b05b618e427585ad034212f425f81af15060a8416282b514fa053404780eb01da037402e840114621aa456d86bc85b70b6c11f84e30f0211cc1d98b79019a00c41dd84cf097612f42d283610ee61c3404183fd000a10042b142db847e138c3c0847316f2033401886110afe0eec26785a50bee17a455185d0847f033400e8a14835f08fc5138564823f13445648a7b023d05360a68112819b2de40d78031077612fc25d84cf0f0203341fe8501003a0f441d984e105b611cc2d280830e5a1c3216dca830b5a0a842d38920835f00c40d783bb09761e0406683fd0a02007430883d109c21a6c16d808313ba29e234dc3bb097600741e884e10766184426780cd07fa1404239862b0d561d1c39785a705761a6a16dc0d101e2158458a817b047b1b143478239014d06be07a802114521e0400e8031077612ec25f84db09aa0f44216823d035e023c06e80b3016a051416d82e10d360e2423986110e1d06be216823d004205340b9811318a2273404880dd01c202cc05a8145035e0b841c049cd89c20cd419d8341139a312c33f423d804200740c980df011e0244062823d02dd28a60188a2909aa0eea514c59b144f098c1348090944b140c5374a1589da0f424dac3fd07fe2fba460c5c115921f2e2fa85f70f9522de2bf8678914b05bc33a48818766138c0a34781821e00c41dd82930976169c2678b79020a00743c083d10766138c44080f50a020ff4348879d09720f5438987550dda16fc13985cb093e0f22440c10f05262de439587550b7e2b242e085e90bea1f2e2bf8b968f730ecc271872a8f3b0ecc27081468f030b1c018869a8d5714045a0469b877612ec25f85e287e30fc4243462f89e2183602283d08b171844317847f1735122e2838ae684a7094c0f4824e879b001423c80f5079a2de42038039076608ec01580590b9a1a9c5208783151e162c160810f09160a2a2c5c02b007208ec0838780879b001423c840701ea08ec1e6858b147d173602c8a268b1729543a683ea879b101c08383cd0ecd145e06a8bb888f311e40c2449d8ade12b223cc00501ea060c01b82af04762e4c5268a550e9a2cb21e6c183006e1aaa16bc6e111490abe0028403176200541e6420184020abc14b828682bb1404203803909c20ecc11c82130df61b7c52d8a4115361cbc39b874507922c0c2a485cd167103d607a849d01160574066813b16f2001420382d70bfa001406b879d100e05cc242860c82bb03d45bc85010116001424e840709c20ecc06684d102ba2edc07680f309aa136c15984790b4e2e8456444798bfa043c4f0860d042608a44604405821210120aec0f516f21f2c04540f5811603d40028239000a127423c80d500b2101c01c84e10a2e057223cc165000a00ac1ed40f5800a033407a847901aa034c1f98bb1032211ac00a8019005e00cc2c8858b056604da28bca410cf511e607a808b02ca001424e8407019a1ee40bb813a81eb022c0b28005005603441ed408b800a127420384e10766033407a85010116145c11c84790d362edc1fa84cf097e11ac61a856f0b4e) (q (ReplayFast.packedGroup 6 0x21602b823b080615cc28087430d7e1a945558b270a8a02a4278813b020e14443c94057816200141fe85730a02015c00a801b1472011405783b30112134405683e5010a10dc514808f0976030439b870b0e86051c5678543156e169c11b86110b59030610785010a362f4c5b485f5066a19fa056c08909a2015c0228005015e00f451c80150ae61404056851d0a32083c10985f50e121c5c0b783d9085212442a380bb87460512056c4d100ae01141d98005017e28e401a801d01620ff42b985010e6e1c2c3a1814707922b3c2a185a7046e2ce461f82bb0b2e17dc307893d0246221a044c057008a0ecc00280c1017e02c41fe85730a020f9c10a805b00d2134411b851d0e6e2d2c3a18a5b028e2adc105861105c60e2c2d382ba80af00142b9850100ae034405683cb0112085405d805b042a1cfc350802b00ed02ee268851c811302ec11b800500ae02b41e580b301a20ff42b984d101c2037c0b68113036209cc044827b0f2206cc3c4427b8766166c27d860c84e715cc51487aa836303443d4878f091e02242fe8787073e06c43d3416d89a200141fe84990bee123a089c11309a202c42808737028e02ec11b82728227015c26880bb046e001405683cb01620ff42b985010a3a146410985f5073e19e4308862b162628943a240bb800a015c05683cb016a02cc06880b107fa15cc280811300d21d1c3a6874509a2037c35b871b0e72117428c80bb0e5e169c2d985b110b609dc0d9843081771e2c3cd81b301121e1202bc0b1000a0ff42b9850100ae08c405d83cb00d2134408987470e8a1adc52087390a3a083c109816d0c5e108c54a80310a8e2894046800f000e0834536827716ce0bac3b0862282db1adc26883cb016215cc28083b30e5e134428e820f0a3200c42d385b3011a09dc0ad8430816313840584113800a0ff42b985010a862aac058ca0b0c5d01a6280821500b6082452d86e50e6e1d3c034405789a2001402b80c5092614042b983cb01622a541ec84290c5e0ff428e8519041e085410985f50062151c2d2808d02de05b40898a21024200443758276822700c4002849307b210a40ce839f16de009c1f8862505e2044c1a2827b07052a56268851d041e0854545c0310e2d02c602b80b101890f2e1f283e7086e00c403e8a8a81631cdc05884d1079502c63a183b3155602c411b80290062067402d846087971cdc3a1800507fa140431784df16262cb439b86bf0796002c2d2814687970674083817907962a525b7c4c70c1902c6002849308522aac240848307b208dc1dd8193033a1304058802680af00141fe85730a02015c01080b900be0f9c10a84d10a3a1cdc5a58a5b0c5e08241d9823717c62dae0158460969708541f385010e6e1cfc3a18a5b0d422cfc5898b2d041618441718387073e2d2c1d04b6989a217f45be4111830604425b1c5f518d12d5e018807d004d2d3e0158bdc917b085445e4b4988062a5a5a1c21500b61cac62f4b0789a22c1c25085f50bee0e74601481580760ecc5678ac90e191fc640a87ed0fde197c3f84815968619ac33188149687202c330880e968320443358816952f08ec0538a97095901060bf817d008100fe01f8640967713ac2be8b72963308c42818b18966f0fd42354b31951e0a22597ca7d0a1d2cae1f2846a85fb13ac285863316f50bee17d848505f92b561718ad505d92c8e2e68b78963f01145c442af87fa0aba58ec4df0c3608ec5b54af580ba2bd258bc50515921d1429f4b0d876600ec398400180021b72584c609072d1236246848895ff00e40524af980ba08e4203803901552b862fb8571120d2b6e203885495b30ccc190828895af17c43214ad1851a0a541498c3c834304240d04a2b807611cc5154acf88e6138c55a80829593016c398c02b020e1cc2560c1931611148e2bb821507ce13442fb852295732a3c2ef4a53811a294c2d08222956b0ff400242918522288a559c5f7156313442e04aa191361b7c56d878185261e0253dc51309a229ea206c3f500f90f8e20683e28d230ecc27185a90d212a2e260802694f7168c54785e911022a8253cc5a516a129de1608a8f06c129ce31c8b2e93c30ae44f0412b82160a9c0954a7182aa026252fc4ed14bb104c5324a5782d6121a526c3e7186d292628185190a360f94107821302de0252523cbe515b22f22289c5f50bee17e427a83f70a250bbe360871d0b8105ae177816a948b017434044f983062b741758579149e12cc3538a4109f128f6552808294771dcc3534a2f873e30ea516c4bb097a1592513ca45162928661fe8401140313b453249dd939a1c2c35f8b150da22d0c20089d589c60f22058c01900fa31840af802b07ce085405849cf81ea2c8c1dd46238062306408683f084e7169452e41818216060413984f10a2118060858a1885eb142c31186010b5e0bd42f9431d863a14ca4e6c039006e1b462768b66838305fc06b81c10da21a944e7448f8ae6140428c848f08b921b62d3872d85261cb2042c3e5086e01f401884c1010a1c5a3e4c3b309c629ba3c0c5a705d61cb608482748e33083c0a682248e1f14c429c856f041e08dc62a46f7885a2aac1e646d9897612fc2ef46ad87de1a6e1e78530816f134405b4687879e28ea33ac5a70af114a602e850514ae0832117c22f07ce084c3e445258a4a14a4266467380b2) (ReplayFast.packedGroup 6 0xb0a155c27b047a0e4411a8265111a0844185427b847a0e4411a827b04ca03cc12d82610422223213dc2ab04ae141c13d42c3872e17b458442ab847a0b9c1c8823500ba16040fc81f703ea07a4155826b0fae083c111820514b61bd416188d900de17e418a42c38b02237c29788e30cbe2372155c23d05ce08d42c0825f055608444458169029e059440d42ab8a0e0aaa11ec581043608f416182d507ee03cc1cb826b0672024a16ac581046a086c161823d05aa0c2e077826509320e4c46e42d584d60e9424c80d70fb10b0e16a823d0436160428382ab04b60b0c06b830187f20df2178c9cd0c82100452742d58a0e1604308861509d6159412c827885570fdc117423d8b0208f412d82590556035416182c5858a195432b87ec858b202c32c87ee8587096412d8581056e0b0c405866910250b0e333866b10190ade3f987ef0abe1fac22287ec8557141c10d827b8b02095213ccb5904f225f432a897684f31944327897484ab0fcc117423d8a0e086c2c0823504aa08cc0bf823d0ad2159c25d84eb0a6617a42f5885b092a069a11ec39301a605fc11a85810a0e0ff411e879509d61a3c2b287030c220dcc139c2eb0f6d09562c0823501aa09541368265074a12643ec426d84da237433288de84db19a433388fc84ab1f74482826511c219ac47f423d8c2a17a43ee8905121a099424888e1034e19842f5890a846703dc1d2826a845f0f3c29a4229885a10cc1f6847083cf218c43b866b10f1078e0f1825b04b209745a087f283c7240c3f0826904ca242433588e4838b0e5c19680928367124432141b1892a124c2b4412b872204ac1d688dd04d606be11a80e082570b9c07781af0256065c47e895b046e0d9c0b4815510f906be077814787ee11c2095c0ef0256051c0cbc57505ce06340b4848507f22c220c6c7e508a60fe44a941698a0e0c042f685f1145a14ca0a3c2e7118624e44ad82fb04f2248c186830b138621242f68169060104ae2bb8213118502f62008afe810700dc5e2404780ae07a40f6814703c6011c04180d702f6040405e81a30d1902f602b814703c600d4023804b0802020c06b817b017a07a40f6810103de0d342bb85a10932202a093ca8f15aa0a2a05ec47309c606ba041c057028e078c0258401008e140c05e847309c6020c3e4870c817b02f402b814703c606340d9805d073a06c40cb804b008e007427781eb03ce07bc0f681e916c218e461f83bd14fe0e0c0858127038a0f9c06a80fd0ea1049e2d382e30a06083c10586df13ca2ab205ec18d03660e740d8819702f2015c0a381e3009610040238035003a07bc0f484c90a1a0ef40938b47045224d449385a10a9602f449b870706f604ac30f84770c3904ae23984e3147a04aa114cb47054e015c53041b3831a06c40bc8057028e078c0258401008e00d400e81ef03da07a40ec8235149e232c0d986a683b3124c1de8483013106360d8817900ae051c0f1804b0802011c01a84ef03a607bc0f4822f031a07642b685670b42189c23982a91261076625e84c9042611020c6c22f0362015c0a381e300961004023803509de079c0ec81ef03d2049c0c6805d0452084c448889d117e08cc2d0857f074215b41c181310a1609b456a82d50dbe0e6c54d87070de60aac23989d4845f06c402b814703c6012c0f381ed03d2124c1de83d90452071406a80fd045d071600d80150122071404a41b180ae051c0f1804b0802011c01a801d03de07b40f481b1030608d4527814d109e1a9c10981b385520a8c5208705140906c602b814703c6012c02384ef03ce07bc0f482550aee16840d885650712142c1ce8229042617ec30588c6836310041d980570c7211cc271808302db28943864147828e0af416482c302122a320a3c037028e10040b68183149e1aa43538a9b1482226c15f84e317e505b60a38401006e0a8415b82c50216138c2398aa7010505160a2816e828f078402b8a14818300c404640bb87ce2d5a057c2eb124902b645d84570f9d02a611c85288117124c04c8483085d02265218640810b12443238481085d01a602583031521015e2b9850100ae100c04480af00d2022c5c9823b09c202a437b406980ae10b4042806900ae030404480af085a190400e8085187e051c21784910926012c056839d02de07440778b0705c62fd2056c05704720f94057842d09e21904521840301ae05ec05680a70a221a9c39c8546810b02bc02b842d028e10bc2488641148600fc04485730a02021439b816d07ca151c5b1867901760ea20b6c16d00ae10b405786411486060c0a3842f0926006c2b98a2901b905b602b842d015e190452181830476051c2178493006a100c1f3805901aa0304015878d020e1d7a0a3c057085a02bc3208a43003600fc2b9847b09060f6403481830132037451483e701aa27a43e1406980ae02240578641003608e400a83bb09b6012c00e84030ae630fc0348a29028e05b447e844911d105b6126825b15e5051e14988ef123a09340fa829c80d315cc1f3806882271244249838681830f641fd40af815e137c0448057080615cc280805d047218d43a6874514aa290430c8a6f0022002c00380ab0f7a05e406880d7073a05bc0e840af89be015c20185730a0208ec58e80a98e9a2954054813b080600dc0c18c12815b100c06b817b047a2b12044c7b100ad))))) (q (q (q (ReplayFast.packedGroup 6 0x26c036826104c6097c056814f01d2086411a85fb0362106c2bb818c836304cc59b414f815a095c12f826304da23820a3c235000903a611a806d015a097c131809b01d20012099c5770fde25bc223897481d3106c20f83e70aee0fec4b540cb961a1b02056c20f00da0e44281821900b602b41a8820b14b61cdc11a809b000a148c20d40ad815a199c335825711fd02b603683910a06083c10c805b0412296c39b825704c609843ed80ad041e17d41a0851f00de20b2056c06d04c6095c2fb8906813701b4056809b04c2098c12b80cb028e190c11b85eb15c1032e04d825704be098c0368571046e237a04dc0ad00da015c2b88133029e06c424a8491013608ec07480ca813706d41328267013621620dac8df10a2236c13480cb013a1f5a0d8c14f026602b403685710c8617ac11b85f711c6099c4834197842a05ba0a7c133015a01b402b838d072603dc0a781470c8617ac11b82150bee225a0a3c4950922032c11d81470cd22bec42d414781961f6442b809d11e504ce056825b04b2065c1c98391028e01b4056825b04b20974099815b005606c432185eb036906e64638663118506d62b882150bee231a0d8c25d04b6015c248877f08d5065e03680ad04b6096412e81330ae2085445741338ae2053c3f78133032e05bc0d885f712fd06c62f589750c8606d424a8866832f17ec0c6c97f02d317ac3054133829e22bc421870902d22b5c0998309129105a624a849110ce07440bf8b88829f0e4c1c880c7028f04cc24a81d082672b5c321812b8bd60d22067c2371211031e1c9839102dd02b611b861700da15c4056890904ce23944818669121902b630b825900da15c412e809f130101b60568617046e01b4063857503c6033c22b89c504ba240a067c8eb04ba267a063c12b015a031c06781a50c8617ac1e78538825702b40fc81f703ea07a4365825f04ae053a067c491015a0f3403640c7815a01b406384910799031e0568ad7034a190c2f580c7019e095c0c640cf815a01b42ba823711a623f448382e70932198c1d288de818f02b432185eb0bde12040d2806d031608dc0fc847504ba149c2c580c7099a13c421483ff11ee19a447940c791ba238c32e88e080db164405682370c2e031c12c825f04ca01b40f189031132242432f890f019e0b9c108813311ad033e12c83a5067206e4418406d818e099412f82590b2202b411b812b074a033c0a3806d05d6065c44940cf95ae033c24a84910196034c0bf87be80db031c09583a5015a062c132825f04b2164411b814705d62a3c0cb87d902d20fdc03681c51055065e0c58a8f032e0e5c1fb81b1038b0cc432981708363057c416865f105d065e0c58a8f0c2e180c19c833315b2190c142801d0042043c0f2849505421904062803b148d051e46888d30faa197c0dc88d5067220a2095c0c704ca097c12c8591015a08dc173812b111608440a340c7815a185c063819707220b9c4bd812b128d065e06383f302d3086c2c880ad046e185c1cb81690c06190c24a849108d603a412d80f702fe215a063c591015a08dc063819715ae125424883f308d603a412d80f702fe0e4c4284197815a08dc30b83f302d3078c068859108e1033e1fb81c4818f16440568617018e033c4c086651309033e2c8866b013d031e0b4821b0b22065c24880c7072603dc61940c7815a16440b4821b032e124411b80c711be096c61940c7815a16440b4821b032e125424880c7031608dc332865f1306033c175894a819f2a3c145828905820cfc470886904b605f40e840c7846e007401080c7046621440bf80ce818f008400e825b04a6031a0cbc1a504a905a62c880ad0c2e0e44173814f04b6095c1298169129e252444f865f042225341fb8a030bd6106432141698722185c5df8ad7130204c432f8211130e04ce1fb85ed0266024a0a7c2e7072208dc30b88e5119e04ae5df8ad6815b07e40fb81f503d2141c2c08197048202b4074841b143a15a42b380cb097606c40d385f10bd614cc365825f07220b9c4a489470cbe2532056c581032e0904056821b025609941d2814f093220342c08197048202b410d812b04ca0e940a78499138211644cb414f8932053c06c816911fa230c101895b06420c6c4e185b5124505a628385e902d206361e7853282d30c8419c818d01260bac2968bc2829f202c3e687d90cb6080c40783210fc904ae056821b0b02065c120821d04d6039424c839300aa25d446e8203128e25dc32d8b5f065a057c42040ad832e09042c08391044602b410e821100aa0984297812b0bf225fa095c7f108b611644b240ad8446065c120858104be0994056812b07f208443e686650fa104ae17387cf0fce08440a740ad84ca097c11185810256116c056821107f1053e02f816902aa053c38480c48257065c120825f0b0204ac10888c308b2065c12085810256084445c42238722065c2c085070446097c11742238482160410e821100aa098411187ef0fd2113c3f64223844625ac22889748447116c2298968843b0874070826a832f160411e839105ce09ec0cb825b04b2095c02a821104460fe4161894508a62522111c391058a0ada0cbc27b047a0e4411a81f903ee07d40f481970446098412f80d50fad065e13d823d046a16041558197042203543e2419785ce08d416a88d30faa116c0cb42d587f2) (q (ReplayFast.packedGroup 6 0xc404dc3fb04e501360ee804d00a2200c22b898e809f01bc03680250da208d40c188f510f2125404c8485009d01be20084ed00da01bc2b3802500d20922027c1a7009e1902037c2350ab223f421f88e880db01b40128569013e01bc04d89b90c2a193427589b709162b9c2858606813f15dc24584eb09da185420089b30cca26f2037c06f0ad200944d6809b88020152037c6170aea2712036c6170aea100c4dc4055942a013e0258248804b01b4012804f0aee038404f80ad01c20e4c07780c10432031c384806f071a026c02a8235009e009412e80e507b2074424983bd1429039607488fb0cb223ca070c0ad0182086404d8055046a013c012806d01c2099c12e8269035e23940b7861500de1c242758a7f01ca236c074c401142903960d781d109260ef432040e18aee038413c898081c3096407283a48183015402e823500da140c02785770bf6084c26888ac80ab013c03680c104ce098c070839104260152070c0c1015a017c070804f03f207dc0fa81e901d205bc0188a5281d3026c05680e10482017c07980c9084e031407480c104c6099c0278025072612640d7805512f625e4101861506d2251c49481550bda048418282c081e7030413180ad01c207dc0fa8709028a28e2074c5f700d9030604d824100da013c2bb8025018203a41d2849901ca27141b1895b064217dc4e140e98182097c036804f0aee17ec10982e7118e2d5445140c1815a038404d824100da013c2bb826b04320e442fd82e712922d544bf40ad80da08540278577004a02b406c80c114b61cdc29140c180b6140c1ca820b04120e941a8836300aa098c4c040ad81e6026c03680ad042a09040278025018203a42b48a2d083e2fea079c05b00da085402783e7005201dc35187410a4503a6133826304d201541ac87d2818301b42818215009e0f9c5a740ad80da013c1f380d5013b140c11a8215169d013e012809b00da013c04e83e5015a03041fe8413007203a41fa80590a0608d410a86dd029a034c0bc83a502ae0742074c09b004a013c04e806d07ca140c10982b514b61cdc2688abc8183026c012804f0b0e15a4036850304ae096404e83e507ea085409882b514b61cdc268851d0cc21482056c58704b6118c2b4409d81360094027806d013a099413080f301ee0e4c10a81a2813b026c2c3847080df0864049404f8b0e090420d8568804b00940278146804b013c056809b00da0304012809d02d203bc03785770256084c1d280e90c0e17dc47c87df088e2402037c18d00dd05a6036809b015a0304012818700de17ec10b8168830f01b4056804f004a15dc10a812b912222544498269088e1f1204ec025018202b40368503025602741f281570bf605a20abc15b02de016c01585988257084c0cb409d804a030402780ad1122223c04e888d04ca099c3e2843d08d5027604d806d0722031c1f3806f8b0e08ca012c04f015a026c036825b04ba0904281805d013a0e44037802502b6031c10a802b04121b8c350807300f61b34595402580de02741c8809b0482017403685030aba156412e825904b6013c05681e5042a08243718a5b14aa1cdc07480250256055c182810f01061b34235412b87220d2426885f50a06017410a88ad0aee11aa074c5f1025500961f280250a0603a40ab8305050209fc266834b099e285a037c09d072201b404d850304820964056806f0d760ad41718215018e0d240a7c5eb0c0d01be04e80c100da1b8c52a806f042a031c04d825b04b202b4049870903a209041fa849502f20bc409d8133972a069a037c09d0136090412e825904b6030403786e30d42017402781d102b6031c015807300f60354595406f813a0974056849500de069c2f581b90cd61984462406f892a05e452086ff013a0e4404d824100ba01b4281855d0ab2097412c825b0182013c056863300de0bac5e782a303120c14451866b114101be0bc8a5b0e6e1b8c52a8a8f02660264160808905160a1c01c84d10bee0c9c1928521104a0f94049806f014104ce0aa814b01d3181c1a4409d8136090402e806d0a06096412d80ad0c2203a445481870f8e082404e8a41109a1bfc24a809906e60dd40a882eb05522a3c2b540e984ba096412d80c1009e02b40368213042a05bc049813307e9030602780ad013601b41c980e904b6096412e8241029e04cc06041a382fe061c0d1884c829f085406987c681d30e4c056809b00da053c44681af0b0e09ac10a80e8835f126446e414f80da099c0728265009e11ba060cb37009f02b404d806d0aa2157c060804f04d6053c0d783a501ca0e3424883fd0c22106c209805d02fe00e45278c070d1e0b8c1758703036216bc0d38a8e83630e341ba82a10ad60a1419881e4835f026c060855f015a01b40c6c5fb042605a60b48896829f02b404d855f0aa2013c13580c100da06340a783a50bf6085c3078896831b085420d85771129053e06982150f89013e060809b0abe1544056806d01d20854132806d112a013c2bb839301ed03a607980ef01cb15dc24c88fc818303040d780c104ca02b40368215046a013c1c980e48183026c06082350835030604d8551015a01b42bb80c101d208d454540e987ce22f2060c06d07b20fec0368577015a026c2af855104d608d402f80e9074a1264461820312b60c7c06040e98bf6084c0b488c6815b) (ReplayFast.packedGroup 6 0x13a412888f10f3212440c581a5099a16ac321404d805a154402686150bd226a2026c02d0aaa15342a884ed07fa0094044804d008e16840fe84fd00a7143c1658584809b022401fc6750f6d00b6016803f0872013424c805313460154037813a80ab0134016803f0872014c4d180550da2022430b8085134d015601f804d00a600b44c484570ffe126402a405380da014a037c18303b20372036c04d005a00fc21c8449131e114430b842d1692267c0c1818b0111014e0168449009a00fc029899d0bee141c34d4053805a114402684490fee00fc012806d00a62de2036c04d005a00fc21c8449131e10dc30384bb08fa12140288b670132060c06e40558306071c439405188fa12041de404d807e00b4227866508aa262a016c03f004a013411a802d0722014402a83ab03d60924479843b11d901564b6843b12d101461c88235004a23f44ba824903d60eaa016c235004a00fc026806f013600b41128577135a269447e843d04920154018807d03ba0204013402d809a00b400d806d0aee0142036c02d007e013403685750a0e08ba036c01b00a326b420180e8805b00b4012803f009a01bc4ff402d804a00fc026806f02de035c02a8101010e01fc01281fb005a024404a805101d6031c1d8806d12d901be06a805501fa014403689a1135a112c4c6406d8806100409640559016200421d87fc809b0154026857716f101560268577007e009406a80550ffa014e1e7805280ab03540268577004a00fc22583cf00a61fd2026c03f004a269402683e701aa0f3c405805381fa014c1dd404d809a18544e2808501c10136012804d0476093c47e404d807e2694012809b103e157c4e2824903d6076c0ee893906d60d5c057887d12ea11ec24183e103520eac0e580bb06f900fe026805500de00fc03680e18abe207a036c03f00de271440f803f009a01bc1ec8615015e24e4012806c815f0dac1af887d12b6124c53883bd011100fe0378055009a00942bb803f0c2a02bc2af824903da0fe406a80fd102102be01f804d00de08d430a89030922069c2f589010cb623fa04dc1d3046a09243cf403f80aa01bc02683d909d600fc1de8491092602bc04d80c1951e2e9204dc04d00de15dc02a850709d600fc1ec83bd08fa1244249809b08fe0304150836b06ba0d54541895f12f612fc17f83210639030602683d9007e0ef4248806f01820384325865b139103864e5864f138d0306026806f0aee015428384eb007e0f641de847d0922124c04d8565004a1824060806d1275030632b864f06ca25dc190895c815f060c04dc8830c9e21fa01fc05509d615dc283806f009a0ff42108089030600dc01f809b08b222c43548a850f6e0a8c08581248137060c4cd886b132a29c44cc89510a5a0bac287403f8abe15dc012803f0136116411a87d901fa2de204dc23511cd01be02a804d07b20ff40378491077a1b440c1809b0cbe115406081a7046a02ba060c183090a17ac04c886e8137015402683d900de12441de86d10306155c2ad855f004a026c06081a7090a17ac04c85f7110d03063688183007e190400e80c1008e29c411a88d305d62a3c1458b11165d026e02a804d07b201bc24883bd0da2157c07081a701ca29c411a88d301362de2072c1830abe0302070c1830922157c2428099018308d442c406f846a01bc22a866b08b6195424c87f912ce072c5ba8870815f1154335845b0cbe199432a8577139a039405382e301c101be03789090ca22412037c055009a0f64215806f0c2a030424983bd0da21904538804b1572171c15180ae818301bc32884990276060c442406f809a12641ec806f077a124c5ba888880df01540268499004a1084368899f0306115c444881714e2072c4b08981069e24fc036c1db0491015602683d9004a185c2ba823b085a10bc248849312122224128818303be2d9a026c02500da013402b8575080608ec2a2818b11ea1d341288a5503ba190401c8b22809b01b402685770a0e01bc2758633046a159c02a80c101de25543d68971135e196c4d886090a5a0ccc266850f123e176c137893281df15dc30884990cca197c22d866b08aa27345ba80e5014e0386354868f15362bbc381837501c20a8c3db40e18112027c1e285a704de12942dd40c180da013403784eb046a15dc283856700aa18dc30880c1009e0b8c036804d00de13ac11a85770a0e159c02a861101c2039622d866b180a029a070c04d0aee141c03784eb00da08d42b380550c2218dc06080e1093621da070c5770a1e2a3c160852d00ce284c4d886610bf20c6c4b640c185c6060c5388877015a197c287852d10f501562008054815b0a8c08585a702060dda02ac02500a901be026806d00de02b420086d0815b03040d384850bd602b40d480e10cbe116c3358807039625ca070c9b10cc207244b640c1892a02b6368804f007221dc22d845511622a74580406f83060aa403780ad092a079c42f887505b211cc16881e1142902b60c181a7090a17ac04c887b0cbe21da037c2a9030615dc2838401088a13b42b380ad034e121404c806e815b0aa40c1849500df276c430404f82fe04ea026c06f135a1264027804d027611cc4d5404d80de26b424c804d0275027e54782c1021e0a2a026c06d00de08d447a8637009e1ebc4d6818310f20264241815502a605444ab804d004e))) (q (ReplayFast.packedGroup 6 0x2a845278a7b0d522a1402040c9809a02cc010802d08362a8453b404186c20a843c940238c662a0a010c04d0a02008401187450e72084c5e940238046013430b802d00821d94355823104760ff42b0805f019200541fa8716808301342b88617005a1384070841507fa2ef2011c021009a13441078b030e6e296c4f64021809a14040778021041e2f4c11b8696804303bc018804d004203741fe804d016600b43a287390a8e0f945c984071811008607780310c2e02cc026802d0d561d343a28a550e7227ac2a383e50e2e0244049808d0042008c3ba804102dd03be018804d0ae2185c059802d09c2022407083fd082a02340c18719152e03445de804d0e9a1d1452a87390eea151c1f2809081c313840598b9281bb185c3b286ab04762ad2063c02d0726031c5d140b3809a00b405980c701c215c406e80310a0208dc0cd8adf01dd037607084df016601341a8834f01ba1d1c3998a7881df1aec103820f15d50386059804d005a17a42d285f709a203842dc834f0eaa1c9c2818b511102137452e40e1809a00b42fb84d10a0616942f485b90eaa296c44086bb01bd02ce0708235009a038407780b306ba13442fb85a50bd216e43aa8a5b0d7502ce02686150bd2169407780f306e60b8c02680e1016617a42d284d10bee0aa4152810f054228cc14685bb0eaa1ee436840f389a217dc571870081df013407080b30b4a185401680ef030600dc1ba870115361ccc5a884dd0962138c4e98a6481df013407080b309a217dc2d285e901d32a8c072c5a516a2138c36840b3847602ca070c02d009a17a42d285f709a2037c1d984e3176502ce2fb85e90c2a15c405980dc81bf105400240dd89be1d92067c41b000902fe1458307051102ee1fb80f106f902e630a802d099212fc29a85390bd215bc27a85f5033602ce5cf866e815f0a54188409b971e1c0a046c039006e0222045ca8f00cd02060bf8b74809b00b401f40438d5e02aa01fc3f709ad00b6016803f015e020406f8301007e02bc040816f005a037c02f81430282013401280570aee17dc2688031011a292410f87370bce1e0456e8a8f0086022c002404389aa29f41588042811713ac26680970bc1020604d80af007e0204016804d0c5e022c01d83b315921d1457e87b6815f0204016804d015e059407d862e815f00b4173803f01be017c14a80af02b600c427b808d07ca0fe410784d114462e6437c40af852a17e4173839106260a54251409b805a148c39b8081009a18bc1d9805b16d5022e016804d010204bc3174087884e125a026c04d09c600fc0168081159e1c443b48194810300fc09d404d807e04ec016804d00a7015c506404d80a60aa402686150aea062c49d893f125a2504224865d125e14ac4a1405380a6185401282d103de076c02685750b3e062c0674053807e050a026c02d141900fe02682e1007d01461fc8538807f00b401f404d805a00941d8803f800a12641c987a5009a00fc01684270aa215544bd81af06d20d8c1b68929128e21940aa80b302421fb409a80d90e51013601f8499072600b401286170b3e00140fe83b112f6062c2488b290c5d00fe0128221007e05f424c8393005a25d43d288650aea001421380bf016602e409087ed02a2036454c403f87261264012813f076225d42ba803f009a1edc2f48976809b141c17589470526245414d829d06460c9c26c8532807f12641c980250aee08844ba402d804a00b401f85a10b3e01340288b79007210041d980d500b200ac3db81090f0601543af86a706ce028a028c04d0802014201fc04d080200fc028c61509c617a42d28a2b00a500fe0268051005a07bc0ff803f08020094045808101fa2de402b85f7010e26c44dd8651137e154c11a88f88117013402881ef007e100406a845716f2015c2fb89b1010f0bf430340819002201432884490cba20243fd8807029e14aa028c03f03fa01342008025132217a44c684990cba19a44c9896307560c8419b833312360a4c547809f15b2060c0e481cf0d9a1f0201fc235009a10b4016803f0af615542a880510bee181c485890f0ca22402036c47f037500fe012802d0b4200fc029405596f2016401586bd02122ffa029c04d080204ec1c98499038100fe016804d085a15542a8818303b200fc30a823510b900fe0268401085a00fa026c02d004a013421a8055011201b41fe80530b42167c33a8bc280a700b4036804d07b2020402a808909e2009421a81ef03fa021c2a68052810f00b4036804d07b2020402a80890306009430b823b0116094442e40818a9e1542036cb9300ab185411a806d00aa0214129807f8bd22432036c6d1046a00b40c1807f0aa61544036885710aa10fc429407f855200dc0c184ed046a18540168025009a10d403f83fd084215342aa84f911d6240c42e88cd099a115c24c809914e20b343f084850296235c13e81cb05ce0d1c303852a80ff08d430a807f11f6240c21f88ea80ff0aa430a804d005a009412489db03de24ec2d0852b128219744a1406f8dde298c3c9406d892a04ca026c025005a013403f861500da01bc2cf823b010a07bc12888eb0892240a037c4ed009a01bc1e8801517c101fe03783bb002a1902037c025005a01341e783e70b4200c427e83ba809b0134036ca0100ab015c23c404d805a009402680570b3e185c11d81ef09a6) (q (ReplayFast.packedGroup 6 0x1694057404d8086019c07e802d009a01fc2b784df0bd2169430a80ad021e008402d8505046e066c61287470e8a083c3998a410ba60834171834f05160fcc05c407f831617a430a802500fd013603380fd031617a430a8025009a01fe11b824b1219013603f806701fa137c04080ad021e010c0168103099212fc026410381c203ea03fc06701fa062c04085e90b4a1854056810f008600b4012810304aa132411b807f04960a1c193828a8207137c30a80ad0042083c195833d00b6141411b8a3304120a8450486de81fb00b402180fd020313d428383f30d3503f6016804309ea141c04080fd066e095207ec02113be0204021802d09ea141c0338615020603f4080884482070e4c09d41018682095207ec0810086180c01684f500ce069c20b80e587e6119a040c067072217e414a808101fa039448b40fd804a0eac1d7813881cb0e4430a80e5123102062fc839100ce17a430a808113062614072c5eb0c11019e056810f00862b74547809f058202240338b210f6e0b8c0218021005a185c27080e506460c9c02d8505046e0834372874f0a8215bc07dc3f3072d03961718021072217e40b2831307ba1bd2030c21700c1038e067876714bd018608781650e95010e0108061095e070c07d80610b4a168c25985f709a200840568add01c6043c160808b1642010c5e880e1064e0c6c36f8a5b042a22cc57787370a36199c2e14043804200941c8860f0102010a071c0610b4a12dc25980210056041c071802d01c903ee03085a5096e12bc2598021005602b4016809f020e070c07180e5811a033a071c021042a016c01686890dbe0ad4067406b8a022f4a030c02100d6018407180af0ed21b845e840e380c2041c0358021005600b45e886e314b6016c28182150e6e2f4c2ce80990766004a030c0ad01c617a4044806114ed038e035802117a21b7c57785f709a216e2035c0ad00d61d6c3b480e3021e027c55986150bd20a341448a33098a0a845b380e509c2174a071c06b0d8a1d6c0838769015e13442fb80fd015a03ec150861700421e4c05880e281f72a3c07d40fd805a02b454780cf0f260a8407dc9e7050902be01686150bd20aa42ea85d308e6137c52f406b805a01ac057810701f6033c15485e90c2a00b401b818301fa13b42098a67078e175207ec2a909c61d9c3638a7881f701ac010802d18720262057c0ad013e17dc2f484d1015e16ec3ae83d5004203a609d80dd82be0462057c0ad013e17a4087806b0bee13441468a33054203a2035c73d0e92008401580ad0a02151c5e980dd00d612c426f84e1013e27e408383be815b02bc05685a705262acc3aa85e701e70bac39640ad805a033c175802d09ea141c2d387810dda1bc453487110eda1bfc05682a516a203944e684dd0962060c4e98bce815b00b427a84eb01e6104c044848b046a060c30880ac81e71e04377802100b200b408480ed00522ec2077c76b01da01262768413009103b61d980390025031e280879c815f169c010810905260bac5578694809b00b41f980210d3613d430b870e804712140114043842e17ec11588b28047010c010802d00460132040c02505b9013602d804c8047008c04484e10c2e0084016823700c20fcc1e78081140e0b9c1088a5b14821bd437f8a2305220b94146808a81031424040404d89d6142c319841b009a15b4573821509a217dc2818bde8087008c0108043018e00ac05740c78c6613ac06040af8046010c28584eb0c66031c2b2823115ce0ff40108059011a02241d980ae818f08d4016804309ea15bc01084d10bee02ce2818bda815f1e0c08486a7002602ac37781a08087008402c808d01120ecc30b823b080e010c2b784ad0e8a29040158783168a027a021c089080e11f4240843309c208ec30b802100b202341d9802d008615c43b289b90e8a2b5c338809e808716ac28483f30d3617b42f5860312b21ecc4f74023808612c40578183004202340168023013208ec03483fd172501a602c80ab0e621a9a021c0af0306008402c808d005a008c034809904762e4c1fe80428133104c5c94069805a185c209806905f9008e057818308fa02640468025016613ac2858633018e09240ed8022818f0084016856d0aca0ff427a8215029902ce11a848108fa10cc1278ada815f0084016800507fa106c20a8617076600ec27080af0ade2c5a057c02d000a106c20a80610b56001405785090d3600b41f940af805a106c20a861700c217ac2f68021005a00945d88603005605940ba8019072214dc422828b05b20eaa040c6030e1d01863228020809b13ac27a8633091501061fa803100c10086020800500422a840264021804200b405782e30a260202057c02d081a02cc547828905160afc01680af052e010401283f5176e11a40768a7c810302cc54780af0082013401680f3041e0fd403e8005018e023411a805d0d761b8c5208a550dfe03bc143828b064a02045e3809281e702cc54780af0082013401683f500fa001411a86bb0dbe290454286ff01e6031c07082a1058203de083879281e72a3c07782870516038418d8327116503be15082c103060dba070c28706460a2a057c041009a0e442fd80af01920012057c21305ce296c37a80ae804713ac2d580228193140c10982b480830324010802d0836060c08380b3011a104c1fe804d0a06) (ReplayFast.packedGroup 6 0xa541d9802d00ba013c04f8bd909c6169425f8437170d013e026821305c62b5452d86f5062e058409d404380ae1b42011c0230afa0f3c38f402d811600ac02681650a2e00b4024804d005a0ecc02784e30b4a010c053808a80f701ec03983e501a211c2021c50709a2010a053c0590056059414a80c1004228d406b84cf09a214d4298820f0bea11c423380d107fa01cc1878699062e0c6436b86a506a6029a06bc0590182008451a80e1042e17f406b40e180b203040108a35020209542fa820f01af17043ad84710d3e2eba060c3e507e6085c2fe84d100f62eec2e0408b96f2022c02785a5009a0a542fe84d10d161b54026813b02fe035c11f409d89ca160c26a84fe811700b401f804f0b4a1b441d9808109a201341ad8067852a29d2027c02d00422a3c16084eb0c4e2a0a016c04d009e186c016813a809f013417384890dc62954044804f15f10136033809d00ae01346248021013e0b04045831b064e0a64547810f0cfe178c2c9859509e603ea04ec04d1892008404f82c101160c6c1938a8f021e038417986790bc612ec261853907de139a033c04d09d6312401086270181013608182b9021e279417680ff0eaa0274033804d00ae1b4420083b3139a13442d2808114760174559839f0afe04ec1c180d704620292081c04d013a019c02b86d108020ecc26885a501021dcc35389d881ff027402680570da20ecc26885a501021caa05ec07700ea083c0ad8342813b013426885a50102019c04e8c35098a12fc5b383b3017a14045db8bb50c3102f604e8c35098a2d9c1d984bf021e0ae44f2804d09a216940408bb7017a0d6c55940bd80ce30d42628b6700720ecc26482ed0572013426885a501020e7c2bf8563070a1dcc1fe86a70c910276010804d00ce03fc51a80bd07fa119c23783e507ea034404e40bd804228d403389cd020608d405e41038da20ecc02684d10b4a020451d40bd820611c405e83f48207034405380a502fe016407840ff809a1404033823b0c36020405785490e9a1d1452a87c9015e08ec5b384bb176e02f63ca813a815f0ff4203818481371844554405194220f3c04d869b0a72100c26f8505047215bc10781490a850136033805d021e02042d28051015e2d9c02680210bd20ae417689e5186a28cc26480b90bea0cf42de82550eaa13d43a184070a0a08e452840b987e60f3c080869b0a7208e4309856f108d013602880af16ce0ecc1f98a110b1a2e1404d869b07fa13240268c34815f131461a8021015b28441bc40978542174a042c0d30275014604080510109020626e84e316cd01461e78067015a2844040861b186a025c264822500a1020650886d10102026a04bc02b00ce03540568a110c220f3c15c82ed186a0e7c26284c9070a2aa45b381910afa025c0af86fd0a7102b630880670042184c15c82ed0da22de403681910b8901b624c806c810b019c0428021186a13145b3813b09322de4036c0d70802057c07f88010f7601b40b8408580ce02b461a80af07f20fbc04b86d108f210bc042847f092604ec0bf815f02e22062057cc351422026c201823b13fa1d3452a8a3e815b28441e7806700ba13142648b67012e026c29c869b041e15bc11c8c24812f019c040842d079902061fc802b01aa0f94200803914220174343820f00ee1a6435280bd014608c411a8179145d019e03385ff0042020402b84df0c36284404b82770056016c056874d0d4202bc264870f07ca22d409d40af8bfe0204033827700b602b43a28a41015e0b8c3a386b7021e0a2414680e8815b186c26f805713fa0fac1574097899e12ec5b385a51799020603385ff0da2138c13b8021015a0204508809b0a0e15f43568687079e0bd405c8a39021e00142138097090e01941dc8b4c812f2b741448097179503f62be8a110dd214c4107822507ca02b402d8076817302e436884e30bfe0084033810f04ee02b40408a110a0e15f434386ad06760cbc0708323155216bc316848700ca06640ac40b98b4a1b4427183b30bfe008403382bd04fa02e40df80fd09a21cac34c819f04ed03f62be8a110532043c33f83a7065e1ba426980fb827a080205cc2a10b4a1b4427185ff0042019c05c85d90c22032413b80ad01010326508857d0ced02e627183b30ec62894508857d0d0e0cbc33f40af8a0a2b2a040c05701021b42056c0d90275026e283857d0d3502061d9802b0b4a0f9c2688b4280cf2ad4033407982b6057c1d480e706e101a650882250db5019e06785ff009a0ecc06f404d8b4a2cb43a28a41046e141401084df14de2884508858d094e03ea000c2390a0a084402c80d302c600041ed402580b20092021c0c90a062ed2016c23505ce026c4f94025842208d417382048047085c03c402180d201340838021005600b40128067004602b430b82370496010c1fe81b30f4601fc20a803b010101fe01b8183149e2b243534043808611e403f8004815b02b403380430f6d01a6010804d020e00ac0168069076600ec03f8005019e0ff430b808189c228da03fc04d0042016c58686a700ce010c056818315f21eda034c0ad00ce2a3c010804d008600b403f8081030608d43db8bb108f20abc1298019082201a41458a710f15020620a8c0e80ff13c401a808d07a5019e02681070086008401680670ed21dac3a48c3914c6038c1578b2c80cf)))) (q (q (ReplayFast.packedGroup 6 0x15c06f803b8006008431c804f012a033451c80030042067400085a7058e18e401d84e10766184462284d1114e1aaa070c9df0239033604a80030042022a04ac01f00b6000c01086390c2202540668090812b007c02d8095019b2c343a240958006008431c803b01ea0ff400f805b0a0a13841d986110d5614fc1f9856f005602bc23084710d66023407340918a0a08e4014407982ca1134436406998722cd201dc003004218e402b83ff003e01a4216863b0852120c2ba84e1076617943088c6100322f8c01d8b1680d3000c01080f50c71007e00180210c7200b400f406388060e62014c4e10209007e5bc8003004218e430880570ae2007c031804f019a13442fb8029047230fc25685a70e8e2bbc05785c08053000c0108639003e015c03184d1042600a2031c05f082a15844fa837f163d00a6581873714b62bd200fc003004218e4014863b003e15c430880f50866018c24184e10a0215043a287390e8e0ecc02b8031019a1344035884b041e30fc048809502e603c2014c003004218e427085010c2215c400f85410e8a1ce402b85611516083c035401f8006008431c80570472158400f820f1515007e00180210c7218442b88501003e1cdc035401f89c21d0c027853e800718443158627000600a401d8079003e01a41ff810709c20ecc51b8b7880d300ac5bc401f8c2218ac3138003003e00a403c8069007e059401582950c7d01a6083803b09c20ecc034802b156a28da03cc62b00060ecc31384e10052140426880d70c22007c00283fd0ef601e206bc5a70546248203cc62700ae007c314862100520014207810700f202343a9802d006222ac243408d8232056c2eb815f00be00b45d34079951e189c02b801f0c2218ac0018029000a0ff4270828d052a01e44fe803b0e8e1d145428a4115d22c2c150840d17a20a1203cc62700ae007c002840f01ce0ea459940298c4e141431580030c4e184400082930212169c27083b305d609d437686e10e9212e4267869513fa0ffc5db401f8c4e18ac00f800105ae00042d386ed01e5007e3158627000618a43088107003e00a403c840704761d2424e80fa803f0a4c308862b0c4e000c0c1828d020e101c046823b09c2007c02b850102161d1c3a68a8514aa1e4c05581d500b2103200fca8f051a18ac3138003080e023427c81830c22038414a80d714220a141a2867f0bba1492001c6270c56184427880890c8218bc288823b003e02243178183047600d408387930d8a1b0434786b50236000c0158a6b015501be08382a300de1af200fc01d0306041c146801f0f262a14380837705c60a4c598410b847604162038548820716341db40ff806203fa014c6270c56184411d8407020615bc25687470d6e00a2081c62b0c52189c30880fb0d7200a608385110976046c014802b01ff00b41dd40fb880e08ec27087110e921a3c5078549095a044428080d108b208a423740e9950a1e4a070c23b03060e341468293052a2a3c1d480d7050a0a8457486c306e9035e171809e8183083c11284d10a0615dc28d40af85260aec56840a9820a042c61f40a78bea17dc3158b96814b017436e409f80ba08e4246408b8116000414982c7069a169c0448b7909a22acc3aa80c714e5022e163834d01120ecc0468059011600042d38109052600ac5828ab281170b1c1a6813b01120004046809f0c72022c28380d300b20ecc084802b02be01b404284f50d3a1c7a04fc13b01a6016404483b300020234203810900561a12045c4bb0849021601580590d1101e63628792806b00d401d8640809b04245bb4049820e298c1ea849f0251010e0b28078805b0fd402b83f88003000402180cf010a01341088165009200b41738295011604ec1c780d90379022e02d8085800209da030c56108d90126000802b04ed010e021802d009a000413b80e907ba1aca021c295009900b62ff8001808600b400086d08087010c5bc402d80862de402180610092013414a810f005a278415c8add02ca021414182f7011620cc41d809f090e18f441f85cf1071027e41a8507079e0fbc41b83bb002e11241f1408b82ea0132042c04d0422059403080490086043c01689e105720b7c14f81f103e6075c0428191011605d417b8bd9098a027c2fc86090bd2232204fcb8b07422a1a045c04d053e075c15c881d104617a42e4857f104d02160b280d302ee03e43da4061805a018421680f480c308e402e84070086013403083cf0cf62eda030c0390dc62954052808516f1012601c8043005a0ae4087809f0f6e0b8c2708407091202a428282390dbe1b8c3728a9b14aa1d3c5078af90a8605e422c8bb1002a04da000c04d015e000409d4043809a0124390804d0eaa010c2d182950bfa2ac2021c6f5008600b402682130181013e1fe80f48093010c087802d0572013402785fb0426012437a875501162f641438061167a0b8c146815b02c2029c188408b8bf6168c547829509a217a42dd4049808613440458048809f010c016804d0afe28d4027805d0426140c0708bd901ae296c56a40e18766131426485a3151e159426884e3176a2c6206bc6f5008600b402680c18bfa0ae40878287051a2f64171804d167a0c440ad816502c2029e1c680f103220742045ca5b005a0ae4087805d0a062b5409388810b462f62027c0490087010c268804d0bfa) (q (ReplayFast.packedGroup 6 0xecc23984e3007e289438686c107ea274c58a81aa809b000402c802b001e169401b8107002e0ecc271812f07fa00e42688503026500e627a80e4802f297c007c001006e137c00783b308e6101c1e4870d0e2a1b2458a80170072137c51280ba802f0004007847309be00dc20383c90e1a0164586400f8002137c01b80f507fa00e400782390a0a017400b817b01561aa45768a850e9e2c5456285cf0a91005e5db84bb114a006c1e8400f800200e407a841108160ff426f80370056016411c8505001e08540268619014a0e7c37186e501a2034c52a86a10e9e02ac2a181790ade07440ad807a801f000401583f3079e2ec407d8019002e05ac24385090c06003a026c00100b2137c2d280370bd22cfc30987470e9a1d143998a550e7217442e9854700d6048c03880a2807303d41fe84df007200fc37d8a5900cd00e6015805902ca08e4282867b04221b8c37286a10e9e119403d402989522a94567400f8172040a000c04d000216a404080290da20ecc01c800f00021344149872b0eaa048201cc039009b003c027404385d201e201ccb790072010c0028039008600a40078247033a0f3c000829300b600ac283813b01b2057c08c8b250d661ae415085e70d3e21b438f82e30aa20e2a021c0290da2000400780d5139a1004042857f00da04ea01cc05b0056000408480290a0e003c27a86d1010204041f98bb104aa119c2388033005e033c1fe80d104c2089c09580f9142203bc30881bf0ba100a6007804f000216a402680570a0200e427083b3005228e4007819d0086017c0328561018a08c402882930f9213441678745110215bc2b885490eaa0e7c3088b6d0b81010e00085a9009a015c280803900520a4c26888810d661d545598043023101365bc800f009e0224045800f000214142d4804d073e28441e7805b0056024404380190072003c04d4087800200e41ff8293015a1af41508086815b00ac00081090072138437686ef0e220f541e18c27037d0246007839f0072138400080910542021c00c809b939e18c433c40918b5204241d986bd0dda1bc41df876d078227c42ec408b807202241ff802b0002042402d850509c20ecc3098c310e8e1d3439986890e3617441e0845f0275022609d815f005228e4007819d00022ec400c86b1054204da043c0291472003c29e4065807200a400789b480a30424147821305d22abc10340398072015c5bc803900ae141400080890b5200a451c800f033a01345b384bb0986131c274800508460144508876100c2019400c8033005e04dc159821b18290196013810d18c1018600b806518c10146000803900ae0a4c157802b021214140448b1b0e8e04ec35b8c26809b04241478abf0e6900e606f80298052013402b8b788053013400780f507fa000403083b309c200e45bc850100a216a4268869101b61cbc38986f10e8e0f2411c8087005101860268b6709762eda028c00f0115013602c800f01ea0ff4000804d00ae10b40448505047216a426f806116ce0c0c0488a11073e01442178631155215bc2c78543049a1d1441e8112812310b400080890a0a00ac08483fd16361d1c35b829301c101461ec83df00a1013601580010212003c07a83fd009a0ecc270803901da19cc377874d0e1a0f240278091010f173c35e404d801e03d41fe80870c32296c359802b009a0002043cb670986000404485a900c202b411c85050112137c00085a90c2615243a38aef0bd20a4c2de85f501710186084806080c7026c2a44061851e0ba4557867a8047083c374400f80020bac010886d0dda1b84007800300c600ec164802300c203c42be8a8900a9018634a8b7880ab000c14982eb004203c42be8b91019202d43bc82fb027a1f8a011c00f004200ec150800100c6000c175886d0dda1b8408485a715a6226c02b805f006228e436989d709962d345ab810d026a021c1f8400f80020424040800f076602dc00783b300020a94011803900a9008e5bc800105d621b4376800f00c2141c010857d0d3e0a4c015805b000a106c1e780fd02ca1de417d8023027b244422d891280c31d2437080210d2a2cb41fe83ff00c1003e040800105d621b437687490dc2169c3688695039a08dc282819b001e081c25c851516f103b602c80ec80c700ec15086bd0dde0f54031829302121d4c5db41398a0e15f4169413380ba0fa2098c02b006e016408388210a4212d4340405380a6037a097c4e3161a1d5a095c039010b04240158059076603b4042875f0dde1aa4118886d0d7a028c171812a825b13c45478094825705e4150838a825314ec0e840fb806e057c5b282db01f5049e2b78b0f0b19012e04486410096171c01d412189a2230205cc05d0171047602b86e680cf13440334117806e289a088c5a91801043e14a87a082170ecc230410580ae2faa07dc05917a9004601b8a30801700ac45a40078042137c30d89fd0e8a290411b85050e8e1cbc007820d05ce082410786b700221bac00082a9000e046c14682e3022e056c1a18a8500162ba41d440f3800619da078c507167503362018a18812b000c2ef406380061b62027c2c70077000c2c2401f820e05940158c2b0489000e01d8089003e000c01086390c22013c3178641006a287c2ba80d500c5013e00f8003004218e42b884d10bee013c280823917b5013e00180210c72) (ReplayFast.packedGroup 6 0x13c3918c60802f0004001800901aa00ac02c8107006e015c11c85050f7a15bc2ba8604801f001c004802b0c82005409685a705262ec426880a70002041c1eb85c08017001c2788057176e12fc0064009800e002400b8a8f001d0026000800b0011009654786d2801300040018007002e13ac004802118361edc1fe85a70af2015420d4023800e012c0964017800e005c14a802300be00c4016807d0052015c2b08bb7004a2a2c23884bb097e130426d84d504c6178c013803d056100a600b8b78804b000400482a304e1008e0008007001200d40838017005a008c28080190d521cec08e8b68804700040048183002e0b9c1e789f7013d007e2d3806a8033001c542803b0542009200bc0010012281c36f86b70eed003e275800c8013001c004800f16b5002e083811e8013002c0048057002e15841fa8bb7151606b42384017800e002c268800f02ba04b2007c00b05d21282006c0070129002e5bc8009800e0024057800b0576001c01d400b805600040c7822d158d00260038009015e010c3db4009800e000402d8009015e007c003812c801305943b7828f036d000e00180078002003c0838009000e00a4029400796f2000400485a50552003c00283fd1416041c015805b025e283430d8b2d000e1d1c39986b70ba616dc08d40098002003c50580170012015c50683b302da2b3a004cb790002005c007800900ae205450640098002005c007800507fa282c02d812f141a1074211800d00460e7c508803905f20184004800b0002057c06c805b0056041c5b28c410d720f94526869f006600bc039820f072e163c2c482ac801727ec52b400980020f3c176850500560014022815f0012057c06c805b0056002c03983e5149a083c00c87710a71011600082ed07fa041c0c983850702184411880b50a9207443a3815b13f61adc4f28114807300042d282a7052600ac3414023800200342d2800f000a0ff402d812f141a141401580171416041c2f48b1b0c261d1c39986b70ba60a84153860d05da131454f8284801b0004007800507fa016c0978a0d0a0a108c022802b002e041c0b28725052a008c17c800d0422059402d802b0d3a1b7c039820901a2036411880610d9d008e000800f000a0ff40838b1b001a1d1a00bc001001e00141fe8a0b01be033c1d98acf0e1a2a6c3a380170ac228941fb8505024e11c200bc001001e205406f400f80ba000400b800f03060aa401b823500461b1434780ab0106110c223892b13b6239a011c001001e0aa407b40178002005c007810700460ecc2718767144a1b02012c7930001008e000800f0306008401b81070046038c2098a350d8a11bc11a868f178d008e0008017001e060c01b823b0a020094354874700450096000800f0552041c0744023963a2c9c05083fd01a2041200bcb790002003c11a8021006e041c0158047002e00e406a8083079e0334353807f148212d401280230569011e000800f020e032c3b34039800200ac0078037020e005c2098038802f169426f861b055e28dc2558006801f01740238017009a003c281804900a2019c1cf8001001e013402b80670afe13442d2867d0ade146439b873b0d7e27745778ac50b9616e2023c04d0bee17d4028839f001e015c45b4017802e003c0268503009201442d280570282018c038809d073a05bc268804700da1704087821902cd01c6026800f0a06019a023c0570486011a036c0570afe1d6c39e85190ade2a4a033c4d10b4a17a45724063873a018a024c00100a2013400b800f07ca10dc03e804900ce11cc200811680cf000425f804d09a2169400780570f96019c03582ed05160a24150828d05de2b12033c001009a13442d2800f0bd215dc24c85b90eaa1c7435f877d162a2b142e7866c8093003c0668001009a140c26885a5006e01241d9869280930004028839d002e0134007843709aa136c25f84bb07ca01f426885a500ae00dc083806300ce15fc03582ed05160a24150828d0b821d543ae86bf024a01240bc8a67070e1554549406b80020a4c540818080cf00041ce816f0b4a17a42dc87550eb6179c39e80c10c02024c176828b01d6278a031c5f50bee22da028c00f002e013426885a5052a17f402887591575014600085fd052a134408383e5086e01f425f84db023e17043aa8a5b15aa02fa026cb79002f003c01580d5009a005c1f3804f89a20164281821500ee1a8c02787410a4214742fa85f70ade15fc57b404f80021a8c3a086990bfa085c0984017801e013c0008059002d013e02684ed14ca0004028803700b2003c06a804d09da013c1e785a500560ff41da839d00c61a643aa807700ea083c0ad86e9021e17a403384ab0b7d019e000803700b2003c06a804d009e0ff41da839d0056018c34c8077041e01d40ad810f079e141c56481110d4e2b7417680a3099a02f40bc827d150d018e00083fd006e016400780d5009a013c2d2802b020e1c9c2f386a5148a173405184b1046205e409c85e900c60196171886d05d9018e1c38a870c22025a028c00f009a293400a8a14809f00042d2802b020e0a540b28211081201cc25584b50d321a7452d8aef041208c45258138809b000400780d500b200ac01b810709be100c02b82390a0a17343de80a515da15bc2ba82110e9e28441cf8062802f1004097400f800200dc007804d002e))) (q (q (ReplayFast.packedGroup 4 0x3c054802b0022091c10a850300b6004c08586e30d322b0c560819f019d004600480070006003c05384d1002208c4059856f0ae20e7c33e4011800e000400580090006003c26880af0c5e1384280805700560ecc01a805b1872101435c82ed011a2b02007cb79000e002c00480030002003c123862f18721ae437680af0022005a007cb79000e002c0048003000218bc00783ff09c214141d9803518722b2435c86ed0e8a02bc0088015069a15d42a18231002f03745604015800e0a8435e82ba80230024032400f807e00240058001000e18bc054802b18721ae450d80010012002c003862f18721ae401580a9073a064c07381288017001c007802100160044012400b8002003c0c1800b020e00dc20380190d52293a008c00100de003e0038011001e2de402b8b5b000e169c008800f16f2015c05781210eaa179c35e82a1007500460048007015e002c0078b79176e103426880a7097e30fc2d385c10eaa179c0638b5d0d79003e0038001005602bc005810700d1002e003812d0096002400380010c82006c005805d001e2de405384d1019a005409685a70526007c2e085770eaa1d6c352873d00222922005c007001e190400a809900162ec2007c02300020024003802b0c82007400d8015001e03545c98a4d019a0ed40b580170842) (ReplayFast.packedGroup 3 0x240068001000e003c31783b3016200d400283fd0022015c5088b79046e141456480f30e8a1192008c00d000e0024005862f076602c400884d10a02004c56e8a8f046e005402f80ff0ac200c401684bb09aa1c5c5ab85e3007a1e5a00ac00700160004083862f076600d40158c648027003406b800080230024003800f0b1a2844079400f80420036004800700160044067800f09a2029c05784eb0a062d6c00685a7099212fc5a984370ade1464578812080230024001800b0022003c02b856100be00c45db802d00821c5c04784bd097e0014194834113a217cc20c84868023001c00080090006002c31783b3006a)) (q (ReplayFast.packedGroup 1 0x4c00a82eb0546030c35e83a90dda19f433c86e10e7a15bc2fa8acd00be00c4524401589a2004e0048003001e00140644011800e002c31740058016) (ReplayFast.packedGroup 0 0x38005001e009400680010022000c00780090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529840 : (runProg 6 (evenMask 217) (s529840,get4 s529840 0) p529840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1014 := (m.upC 19 1 [17, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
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
  intro h21 h34 h44 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u108 := (R Z5885 u44 44)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u10 := (R Z5875 u74 74)
  have u58 := (R Z5888 u122 122)
  have good : Claims4 f s529840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4878 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1022 84),Z1984,Z3188⟩,⟨⟨Z276,(R Z5305 u112 112),Z276,Z276⟩,Z1280,(R u109 Z2325 109),Z3317⟩,⟨⟨Z404,(R Z5501 u112 112),Z404,Z404⟩,(R Z1497 u85 85),(R u49 Z2682 49),Z3609⟩,⟨⟨Z735,Z5749,Z735,Z735⟩,Z1600,Z2870,Z3891⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5080,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1120,Z2020,Z3238⟩,⟨⟨Z321,(R Z5358 u112 112),Z321,Z321⟩,Z1341,(R Z2460 u44 44),Z3378⟩,⟨⟨Z512,Z5562,Z512,Z512⟩,Z1530,Z2759,Z3758⟩,⟨⟨Z770,(R Z5791 u112 112),Z770,Z770⟩,Z1642,Z2892,Z4366⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5143 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1165,Z2036,Z3260⟩,⟨⟨Z345,Z5395,Z345,Z345⟩,Z1383,(R u113 Z2510 113),Z3424⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5651 u124 124),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1546,Z2809,Z3817⟩,⟨⟨(R Z802 u12 12),(R (R Z5863 u112 112) u124 124),(R Z802 u12 12),(R Z802 u12 12)⟩,Z1774,(R u58 (R Z2971 u42 42) 58),(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5242 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u84 Z1220 84),Z2059,Z3279⟩,⟨⟨Z382,(R Z5461 u124 124),Z382,Z382⟩,(R u84 (R u76 Z1437 76) 84),(R u49 Z2587 49),Z3522⟩,⟨⟨(R u10 Z683 10),Z5704,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1567,Z2833,Z3850⟩,⟨⟨(R u84 Z970 84),Z5886,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 Z1912 109),(R (R Z3048 u107 107) u124 124),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4882,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u21 (R Z1046 u17 17) 21),Z1997,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z288,Z5309,Z288,Z288⟩,Z1286,(R u45 Z2331 45),Z3321⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z5505,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1508,(R u113 Z2712 113),Z3620⟩,⟨⟨Z751,(R Z5757 u100 100),Z751,Z751⟩,Z1604,Z2877,Z4175⟩⟩,⟨⟨⟨Z35,Z5090,Z35,Z35⟩,(R Z1124 u85 85),Z2024,Z3243⟩,⟨⟨Z325,Z5365,Z325,Z325⟩,Z1360,(R u49 Z2492 49),Z3385⟩,⟨⟨(R Z536 u12 12),(R Z5603 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1534,Z2773,Z3764⟩,⟨⟨Z774,(R Z5815 u124 124),Z774,Z774⟩,Z1648,(R u49 Z2908 49),(R Z4603 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5183 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u85 85),Z2041,Z3264⟩,⟨⟨Z349,(R Z5415 u124 124),Z349,Z349⟩,Z1387,(R u113 Z2515 113),Z3430⟩,⟨⟨(R u45 Z634 45),Z5659,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1550,Z2813,Z3822⟩,⟨⟨(R u76 Z809 76),(R (R Z5867 u112 112) u124 124),(R u76 Z809 76),(R u76 Z809 76)⟩,Z1791,Z3006,Z4790⟩⟩,⟨⟨⟨Z247,(R Z5265 u124 124),Z247,Z247⟩,(R u84 Z1227 84),(R (R Z2078 u100 100) u112 112),Z3283⟩,⟨⟨Z389,(R Z5469 u100 100),Z389,Z389⟩,(R u21 Z1452 21),(R u113 Z2604 113),Z3555⟩,⟨⟨Z699,(R Z5720 u112 112),Z699,Z699⟩,Z1571,Z2837,Z3855⟩,⟨(R u84 Z1008 84),Z1944,(R u58 Z3053 58),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4897 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1084 21),Z2008,Z3211⟩,⟨⟨Z296,Z5319,Z296,Z296⟩,(R u58 Z1295 58),(R u109 Z2422 109),Z3325⟩,⟨⟨(R u65 Z449 65),(R Z5527 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1522,Z2737,Z3647⟩,⟨⟨Z756,(R (R Z5765 u100 100) u124 124),Z756,Z756⟩,Z1610,Z2882,Z4239⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5101,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1129,Z2028,Z3247⟩,⟨⟨Z334,(R Z5370 u124 124),Z334,Z334⟩,Z1371,(R u49 Z2497 49),Z3395⟩,⟨⟨(R u76 Z543 76),(R Z5626 u107 107),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1538,Z2781,Z3771⟩,⟨⟨Z780,(R Z5830 u112 112),Z780,Z780⟩,Z1657,(R u58 Z2947 58),Z4635⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5211,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1180,Z2045,Z3270⟩,⟨⟨Z353,(R Z5449 u112 112),Z353,Z353⟩,Z1392,(R u58 (R u49 Z2527 49) 58),Z3469⟩,⟨⟨(R u109 Z657 109),(R (R Z5667 u100 100) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1555,Z2821,Z3829⟩,⟨⟨(R Z827 u112 112),Z5874,(R Z827 u112 112),(R Z827 u112 112)⟩,(R (R (R Z1815 u97 97) u100 100) u107 107),Z3020,(R Z4796 u124 124)⟩⟩,⟨⟨⟨Z263,(R Z5276 u100 100),Z263,Z263⟩,(R Z1257 u17 17),(R (R Z2082 u100 100) u112 112),Z3288⟩,⟨⟨Z394,Z5480,Z394,Z394⟩,Z1477,(R u113 Z2615 113),Z3561⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z5729 u124 124),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1575,Z2842,Z3866⟩,⟨(R u84 Z1012 84),(R u98 Z1957 98),(R u109 Z3147 109),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1116,Z2012,Z3222⟩,⟨⟨Z300,Z5326,Z300,Z300⟩,Z1319,Z2455,Z3372⟩,⟨⟨(R (R (R u10 Z482 10) u12 12) u42 42),Z5541,(R (R (R u10 Z482 10) u12 12) u42 42),(R (R (R u10 Z482 10) u12 12) u42 42)⟩,Z1526,Z2755,Z3690⟩,⟨⟨Z761,(R (R Z5781 u100 100) u112 112),Z761,Z761⟩,Z1630,Z2888,Z4334⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5109 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1145 21),Z2032,Z3255⟩,⟨⟨Z341,(R (R Z5377 u100 100) u112 112),Z341,Z341⟩,Z1379,(R u49 (R Z2505 u17 17) 49),Z3417⟩,⟨⟨(R u76 Z597 76),(R Z5643 u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1542,Z2785,Z3811⟩,⟨⟨Z792,Z5834,Z792,Z792⟩,(R u106 (R u98 Z1756 98) 106),(R u58 (R Z2967 u42 42) 58),Z4760⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5218,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u84 Z1213 84),Z2049,Z3274⟩,⟨⟨Z368,Z5455,Z368,Z368⟩,(R u84 Z1425 84),(R u113 Z2555 113),Z3473⟩,⟨⟨Z665,Z5686,Z665,Z665⟩,Z1562,Z2828,Z3845⟩,⟨⟨Z936,Z5880,Z936,Z936⟩,(R u109 Z1899 109),Z3025,(R Z4808 u112 112)⟩⟩,⟨⟨⟨Z271,Z5288,Z271,Z271⟩,Z1262,(R u45 Z2312 45),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z400,Z5486,Z400,Z400⟩,Z1486,(R u20 Z2648 20),Z3602⟩,⟨⟨Z724,(R Z5745 u112 112),Z724,Z724⟩,Z1596,Z2865,Z3881⟩,⟨(R u84 Z1018 84),(R u98 Z1969 98),(R u58 Z3171 58),(R Z4867 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4879,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u21 Z1025 21),Z1987,Z3193⟩,⟨⟨Z277,(R Z5306 u112 112),Z277,Z277⟩,Z1282,(R u109 Z2326 109),Z3318⟩,⟨⟨Z405,(R Z5502 u112 112),Z405,Z405⟩,(R Z1498 u85 85),(R u49 (R u21 Z2688 21) 49),Z3610⟩,⟨⟨Z741,(R Z5750 u124 124),Z741,Z741⟩,Z1601,Z2871,Z4019⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5085 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1121,Z2021,Z3239⟩,⟨⟨Z322,Z5359,Z322,Z322⟩,Z1353,(R Z2461 u44 44),Z3380⟩,⟨⟨Z531,(R Z5577 u112 112),Z531,Z531⟩,Z1531,Z2760,Z3759⟩,⟨⟨Z771,Z5792,Z771,Z771⟩,Z1645,Z2893,Z4367⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5144,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1173,Z2037,Z3261⟩,⟨⟨Z346,(R Z5408 u112 112),Z346,Z346⟩,Z1384,(R u113 Z2511 113),Z3425⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5652,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z1547,Z2810,Z3818⟩,⟨⟨(R Z803 u12 12),(R Z5864 u112 112),(R Z803 u12 12),(R Z803 u12 12)⟩,Z1786,(R u58 (R Z2972 u42 42) 58),Z4775⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5260,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u84 Z1221 84),Z2060,Z3280⟩,⟨⟨Z383,Z5462,Z383,Z383⟩,Z1447,(R u49 Z2589 49),Z3524⟩,⟨⟨Z685,(R Z5709 u100 100),Z685,Z685⟩,Z1568,Z2834,Z3852⟩,⟨⟨Z988,Z5887,Z988,Z988⟩,(R Z1920 u97 97),(R (R Z3049 u107 107) u124 124),Z4814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4894 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R Z1048 u17 17) 21),Z2004,(R Z3208 u110 110)⟩,⟨⟨Z289,Z5315,Z289,Z289⟩,Z1287,(R u45 Z2333 45),Z3322⟩,⟨⟨(R u1 Z420 1),(R Z5506 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1517,(R u113 Z2718 113),Z3642⟩,⟨⟨Z752,(R (R Z5758 u100 100) u124 124),Z752,Z752⟩,Z1605,Z2878,Z4195⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5097 u112 112),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R Z1126 u85 85),Z2025,Z3244⟩,⟨⟨Z326,(R Z5367 u107 107),Z326,Z326⟩,Z1363,(R u49 Z2493 49),Z3386⟩,⟨⟨Z538,(R (R Z5612 u100 100) u112 112),Z538,Z538⟩,Z1535,Z2774,Z3765⟩,⟨⟨Z775,(R Z5824 u107 107),Z775,Z775⟩,Z1654,(R u113 Z2930 113),Z4607⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5191 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1177 u85 85),Z2042,Z3266⟩,⟨⟨Z350,Z5435,Z350,Z350⟩,Z1388,(R u113 Z2519 113),Z3452⟩,⟨⟨(R u109 Z648 109),(R Z5660 u124 124),(R u109 Z648 109),(R u109 Z648 109)⟩,Z1552,Z2815,Z3823⟩,⟨⟨Z811,(R Z5868 u112 112),Z811,Z811⟩,(R (R (R Z1812 u97 97) u100 100) u107 107),Z3009,Z4791⟩⟩,⟨⟨⟨Z257,(R (R Z5272 u100 100) u112 112),Z257,Z257⟩,Z1232,(R Z2079 u100 100),Z3284⟩,⟨⟨Z390,(R Z5472 u100 100),Z390,Z390⟩,(R u21 Z1458 21),(R u113 Z2612 113),Z3557⟩,⟨⟨Z700,Z5721,Z700,Z700⟩,Z1572,Z2838,Z3856⟩,⟨(R u84 Z1009 84),(R u98 Z1951 98),(R u109 Z3134 109),Z4851⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4898 u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R u21 Z1085 21),Z2009,Z3216⟩,⟨⟨Z297,(R Z5322 u112 112),Z297,Z297⟩,(R u58 (R u10 Z1298 10) 58),(R u109 Z2423 109),Z3326⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z5528,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,Z1523,Z2746,Z3649⟩,⟨⟨Z758,(R Z5766 u100 100),Z758,Z758⟩,Z1616,Z2883,Z4270⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5102,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u21 Z1132 21),Z2029,Z3248⟩,⟨⟨Z335,Z5371,Z335,Z335⟩,Z1373,(R u49 Z2499 49),Z3412⟩,⟨⟨(R u76 Z544 76),(R Z5627 u112 112),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1539,Z2782,Z3773⟩,⟨⟨Z781,(R Z5831 u112 112),Z781,Z781⟩,(R u49 (R u1 Z1675 1) 49),(R u58 Z2953 58),Z4646⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5212 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1181 u85 85),Z2046,Z3271⟩,⟨⟨Z355,Z5450,Z355,Z355⟩,Z1393,(R u113 Z2549 113),Z3470⟩,⟨⟨(R u109 Z659 109),(R Z5675 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1556,Z2822,Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5876,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1817 u97 97) u107 107),Z3021,Z4798⟩⟩,⟨⟨⟨Z268,Z5281,Z268,Z268⟩,(R Z1259 u17 17),Z2209,Z3289⟩,⟨⟨Z395,(R Z5483 u112 112),Z395,Z395⟩,Z1479,(R u113 Z2616 113),Z3572⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5730,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1577,Z2843,Z3868⟩,⟨(R u84 Z1014 84),(R u98 Z1962 98),Z3153,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5073,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1117,Z2013,Z3229⟩,⟨⟨Z308,Z5341,Z308,Z308⟩,(R (R Z1337 u74 74) u122 122),(R Z2456 u44 44),Z3373⟩,⟨⟨(R (R (R u10 Z483 10) u12 12) u42 42),(R Z5543 u100 100),(R (R (R u10 Z483 10) u12 12) u42 42),(R (R (R u10 Z483 10) u12 12) u42 42)⟩,Z1527,Z2756,Z3694⟩,⟨⟨Z764,(R (R Z5782 u100 100) u112 112),Z764,Z764⟩,Z1631,Z2889,Z4335⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5110 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1149,Z2033,Z3256⟩,⟨⟨Z342,(R Z5378 u100 100),Z342,Z342⟩,Z1380,(R u113 Z2506 113),Z3418⟩,⟨⟨(R u108 (R u76 Z598 76) 108),(R Z5646 u112 112),(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1543,Z2786,Z3813⟩,⟨⟨(R Z798 u12 12),(R Z5835 u124 124),(R Z798 u12 12),(R Z798 u12 12)⟩,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R u58 Z2968 58),(R Z4763 u112 112)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z5219 u124 124),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u84 Z1214 84),Z2050,Z3275⟩,⟨⟨Z378,Z5456,Z378,Z378⟩,(R u84 (R u76 Z1428 76) 84),(R u113 (R u98 Z2558 98) 113),Z3517⟩,⟨⟨Z671,(R Z5698 u112 112),Z671,Z671⟩,Z1564,Z2830,Z3847⟩,⟨⟨(R u84 Z967 84),Z5881,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u109 Z1905 109),Z3038,Z4809⟩⟩,⟨⟨⟨Z272,Z5290,Z272,Z272⟩,Z1264,(R u109 Z2319 109),(R Z3314 u112 112)⟩,⟨⟨Z401,Z5487,Z401,Z401⟩,(R Z1494 u85 85),(R u84 Z2661 84),Z3603⟩,⟨⟨Z729,(R Z5746 u112 112),Z729,Z729⟩,Z1597,Z2867,Z3887⟩,⟨(R u84 Z1019 84),(R Z1974 u110 110),Z3173,Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4880 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1044 u17 17) 21),Z1993,Z3199⟩,⟨⟨Z286,(R Z5307 u124 124),Z286,Z286⟩,Z1283,(R u109 Z2327 109),Z3319⟩,⟨⟨Z406,(R Z5503 u124 124),Z406,Z406⟩,(R Z1499 u85 85),(R u49 (R u21 Z2694 21) 49),Z3613⟩,⟨⟨Z748,(R Z5751 u124 124),Z748,Z748⟩,Z1602,Z2874,Z4131⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1122,Z2022,Z3241⟩,⟨⟨Z323,(R Z5363 u100 100),Z323,Z323⟩,Z1354,(R u49 Z2490 49),Z3382⟩,⟨⟨(R Z533 u12 12),Z5594,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1532,Z2764,Z3760⟩,⟨⟨Z772,(R Z5807 u112 112),Z772,Z772⟩,Z1646,(R u58 (R u49 Z2895 49) 58),(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5147,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1174,Z2038,Z3262⟩,⟨⟨Z347,(R Z5410 u112 112),Z347,Z347⟩,Z1385,(R u113 Z2512 113),Z3427⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z5654,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,Z1548,Z2811,Z3820⟩,⟨⟨Z805,(R Z5865 u112 112),Z805,Z805⟩,Z1788,Z2999,Z4784⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5263 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u84 Z1225 84),Z2066,Z3281⟩,⟨⟨Z387,Z5463,Z387,Z387⟩,Z1448,(R u113 Z2602 113),Z3525⟩,⟨⟨(R u10 Z688 10),(R (R Z5712 u100 100) u112 112),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1569,Z2835,Z3853⟩,⟨⟨(R u20 Z1000 20),Z5889,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1924,(R (R Z3050 u107 107) u124 124),(R Z4844 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4895 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u21 (R Z1049 u17 17) 21),Z2006,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z294,Z5316,Z294,Z294⟩,Z1288,(R u45 Z2383 45),Z3323⟩,⟨⟨(R u65 Z443 65),(R Z5507 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1518,(R u113 Z2719 113),Z3644⟩,⟨⟨Z753,(R (R Z5763 u100 100) u112 112),Z753,Z753⟩,Z1606,Z2880,Z4219⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5098,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1127 u85 85),Z2026,Z3245⟩,⟨⟨Z330,(R Z5368 u112 112),Z330,Z330⟩,Z1368,(R u49 Z2495 49),Z3388⟩,⟨⟨(R u76 Z539 76),(R Z5616 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1536,Z2777,Z3767⟩,⟨⟨Z776,(R Z5828 u112 112),Z776,Z776⟩,Z1655,(R u113 Z2934 113),(R Z4630 u112 112)⟩⟩,⟨⟨⟨Z139,Z5197,Z139,Z139⟩,(R Z1178 u85 85),Z2043,Z3267⟩,⟨⟨Z351,Z5442,Z351,Z351⟩,Z1390,(R u113 (R Z2521 u97 97) 113),Z3460⟩,⟨⟨(R u109 Z651 109),Z5661,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1553,Z2816,Z3824⟩,⟨⟨(R u76 Z814 76),(R Z5870 u124 124),(R u76 Z814 76),(R u76 Z814 76)⟩,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3011,(R Z4794 u112 112)⟩⟩,⟨⟨⟨Z261,(R Z5273 u100 100),Z261,Z261⟩,Z1235,(R Z2080 u112 112),Z3285⟩,⟨⟨Z392,(R Z5476 u112 112),Z392,Z392⟩,Z1474,(R u113 Z2613 113),Z3559⟩,⟨⟨Z705,(R Z5727 u112 112),Z705,Z705⟩,Z1573,Z2839,Z3857⟩,⟨(R u84 Z1010 84),Z1953,(R u109 Z3141 109),(R Z4854 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4899,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),Z2010,Z3218⟩,⟨⟨Z298,Z5323,Z298,Z298⟩,(R u58 (R u10 Z1307 10) 58),(R u109 Z2424 109),Z3327⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R Z5537 u112 112),(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,Z1524,Z2747,Z3651⟩,⟨⟨Z759,(R (R Z5779 u100 100) u112 112),Z759,Z759⟩,Z1622,Z2886,Z4271⟩⟩,⟨⟨⟨Z88,(R Z5105 u100 100),Z88,Z88⟩,(R u21 Z1143 21),Z2030,Z3250⟩,⟨⟨Z336,Z5372,Z336,Z336⟩,Z1374,(R u49 Z2500 49),Z3413⟩,⟨⟨Z550,Z5628,Z550,Z550⟩,Z1540,Z2783,Z3774⟩,⟨⟨Z786,(R Z5832 u124 124),Z786,Z786⟩,(R u49 (R u1 Z1679 1) 49),(R u58 Z2959 58),Z4752⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5214,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u20 Z1201 20),Z2047,Z3272⟩,⟨⟨Z357,Z5452,Z357,Z357⟩,(R u20 Z1399 20),(R u113 (R u98 Z2551 98) 113),Z3471⟩,⟨⟨(R u109 Z660 109),(R Z5682 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1559,Z2823,Z3842⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5877,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1843 u44 44),Z3022,Z4801⟩⟩,⟨⟨⟨Z269,(R Z5286 u107 107),Z269,Z269⟩,(R Z1260 u17 17),(R u45 Z2297 45),Z3292⟩,⟨⟨Z397,Z5484,Z397,Z397⟩,Z1480,(R u113 Z2617 113),Z3598⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z5743 u112 112),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1578,Z2848,Z3875⟩,⟨(R u84 Z1016 84),(R u98 Z1963 98),Z3158,(R (R Z4863 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1118,Z2016,Z3233⟩,⟨⟨Z309,Z5344,Z309,Z309⟩,(R (R Z1338 u74 74) u122 122),(R Z2457 u44 44),Z3375⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z5555,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,Z1528,Z2757,Z3733⟩,⟨⟨Z767,(R Z5784 u100 100),Z767,Z767⟩,Z1635,Z2890,Z4339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5113,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1163,Z2034,Z3257⟩,⟨⟨Z343,Z5386,Z343,Z343⟩,Z1381,(R u113 Z2507 113),Z3420⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5648,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1544,Z2787,Z3814⟩,⟨⟨(R Z800 u12 12),(R Z5836 u124 124),(R Z800 u12 12),(R Z800 u12 12)⟩,Z1765,(R u58 (R Z2969 u42 42) 58),Z4764⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5221,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u84 Z1215 84),Z2054,Z3276⟩,⟨⟨Z380,(R Z5459 u112 112),Z380,Z380⟩,(R u84 Z1431 84),Z2575,Z3519⟩,⟨⟨(R u10 Z676 10),(R (R Z5699 u112 112) u124 124),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1565,Z2831,Z3848⟩,⟨⟨(R u84 Z968 84),Z5883,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u109 Z1906 109),Z3043,(R Z4810 u124 124)⟩⟩,⟨⟨⟨Z273,(R Z5303 u112 112),Z273,Z273⟩,Z1265,(R u109 Z2320 109),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z402,(R Z5499 u112 112),Z402,Z402⟩,(R Z1495 u85 85),(R u84 Z2667 84),Z3604⟩,⟨⟨Z730,(R Z5747 u124 124),Z730,Z730⟩,Z1598,Z2868,Z3888⟩,⟨(R u84 Z1020 84),Z1977,(R u58 Z3176 58),(R Z4871 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4881,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1045 u17 17) 21),Z1996,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z287,Z5308,Z287,Z287⟩,Z1285,(R (R u109 (R Z2328 u105 105) 109) u110 110),Z3320⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5504,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1500,(R u113 Z2708 113),Z3614⟩,⟨⟨Z750,Z5752,Z750,Z750⟩,Z1603,Z2876,(R Z4171 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5087,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R Z1123 u85 85),Z2023,Z3242⟩,⟨⟨Z324,Z5364,Z324,Z324⟩,Z1357,(R u49 Z2491 49),Z3384⟩,⟨⟨(R Z534 u12 12),Z5600,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1533,Z2772,Z3761⟩,⟨⟨Z773,Z5813,Z773,Z773⟩,Z1647,(R u58 (R u49 Z2902 49) 58),(R Z4535 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5149 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1175,Z2039,Z3263⟩,⟨⟨Z348,Z5413,Z348,Z348⟩,Z1386,(R u113 Z2514 113),Z3428⟩,⟨⟨(R u45 Z622 45),(R Z5658 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1549,Z2812,Z3821⟩,⟨⟨(R u76 Z808 76),(R (R Z5866 u112 112) u124 124),(R u76 Z808 76),(R u76 Z808 76)⟩,Z1789,Z3005,Z4788⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5264,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u84 Z1226 84),(R (R Z2077 u100 100) u112 112),Z3282⟩,⟨⟨Z388,(R (R Z5468 u100 100) u112 112),Z388,Z388⟩,(R u21 Z1449 21),(R u113 Z2603 113),Z3553⟩,⟨⟨Z695,(R Z5716 u100 100),Z695,Z695⟩,Z1570,Z2836,Z3854⟩,⟨⟨(R u84 Z1007 84),Z5890,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1940,(R Z3051 u107 107),Z4845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4896 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1076,Z2007,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z295,Z5318,Z295,Z295⟩,(R u10 Z1294 10),(R u45 Z2386 45),Z3324⟩,⟨⟨(R u65 Z446 65),Z5508,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1521,Z2734,Z3645⟩,⟨⟨Z755,(R Z5764 u100 100),Z755,Z755⟩,Z1609,Z2881,(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5100,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1128,Z2027,Z3246⟩,⟨⟨Z333,Z5369,Z333,Z333⟩,Z1370,(R u49 Z2496 49),Z3390⟩,⟨⟨(R u76 Z541 76),Z5624,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1537,Z2780,Z3769⟩,⟨⟨Z777,(R (R Z5829 u112 112) u124 124),Z777,Z777⟩,Z1656,(R u113 Z2937 113),Z4634⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5209,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1179 u85 85),Z2044,Z3269⟩,⟨⟨Z352,Z5443,Z352,Z352⟩,Z1391,Z2522,Z3467⟩,⟨⟨(R u109 Z654 109),Z5662,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1554,Z2819,Z3825⟩,⟨⟨(R u76 Z820 76),Z5873,(R u76 Z820 76),(R u76 Z820 76)⟩,(R (R Z1814 u97 97) u100 100),Z3018,Z4795⟩⟩,⟨⟨⟨Z262,(R Z5275 u100 100),Z262,Z262⟩,Z1236,(R (R Z2081 u100 100) u112 112),Z3286⟩,⟨⟨Z393,Z5477,Z393,Z393⟩,Z1476,(R u113 Z2614 113),Z3560⟩,⟨⟨Z711,Z5728,Z711,Z711⟩,Z1574,Z2840,Z3861⟩,⟨(R u84 Z1011 84),(R u98 Z1956 98),(R u109 Z3143 109),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4900,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1096,Z2011,Z3220⟩,⟨⟨Z299,Z5325,Z299,Z299⟩,Z1315,(R (R Z2433 u107 107) u112 112),Z3328⟩,⟨⟨(R (R (R u10 Z481 10) u12 12) u42 42),Z5540,(R (R (R u10 Z481 10) u12 12) u42 42),(R (R (R u10 Z481 10) u12 12) u42 42)⟩,Z1525,Z2750,Z3654⟩,⟨⟨Z760,(R (R (R Z5780 u100 100) u112 112) u124 124),Z760,Z760⟩,Z1629,Z2887,Z4322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5106,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1144 21),Z2031,Z3254⟩,⟨⟨Z340,(R Z5374 u100 100),Z340,Z340⟩,Z1378,(R u49 Z2502 49),Z3415⟩,⟨⟨(R Z564 u107 107),Z5631,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1541,Z2784,Z3810⟩,⟨⟨Z787,Z5833,Z787,Z787⟩,(R u106 (R u98 Z1755 98) 106),(R u58 Z2961 58),(R Z4758 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5217 u112 112),Z194,Z194⟩,(R u84 Z1209 84),Z2048,Z3273⟩,⟨⟨Z362,Z5453,Z362,Z362⟩,(R u84 Z1422 84),(R u113 (R u98 Z2554 98) 113),Z3472⟩,⟨⟨(R u109 Z663 109),Z5683,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1560,Z2827,Z3843⟩,⟨⟨(R u84 Z920 84),Z5879,(R u84 Z920 84),(R u84 Z920 84)⟩,(R (R Z1844 u34 34) u44 44),Z3024,Z4802⟩⟩,⟨⟨⟨Z270,(R Z5287 u112 112),Z270,Z270⟩,(R Z1261 u17 17),(R u45 Z2304 45),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z399,(R Z5485 u124 124),Z399,Z399⟩,Z1485,(R u20 Z2647 20),Z3601⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z5744 u112 112) u124 124),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1579,Z2854,Z3880⟩,⟨(R u84 Z1017 84),Z1966,(R u58 Z3169 58),(R Z4864 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1119,Z2019,Z3236⟩,⟨⟨Z320,Z5352,Z320,Z320⟩,(R (R Z1340 u74 74) u122 122),(R Z2458 u44 44),Z3376⟩,⟨⟨(R (R (R u10 Z485 10) u12 12) u42 42),(R Z5561 u112 112),(R (R (R u10 Z485 10) u12 12) u42 42),(R (R (R u10 Z485 10) u12 12) u42 42)⟩,Z1529,Z2758,Z3756⟩,⟨⟨Z768,(R Z5785 u100 100),Z768,Z768⟩,Z1636,Z2891,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5114,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1164,Z2035,Z3259⟩,⟨⟨Z344,Z5393,Z344,Z344⟩,Z1382,(R u113 Z2508 113),Z3422⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5649,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1545,Z2808,Z3816⟩,⟨⟨Z801,Z5837,Z801,Z801⟩,Z1770,(R u58 (R Z2970 u42 42) 58),Z4769⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5239,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1219 84),Z2055,Z3278⟩,⟨⟨Z381,Z5460,Z381,Z381⟩,(R u84 (R u76 Z1434 76) 84),(R u49 Z2586 49),Z3521⟩,⟨⟨(R u10 Z682 10),(R Z5701 u112 112),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1566,Z2832,Z3849⟩,⟨⟨(R u84 Z969 84),Z5884,(R u84 Z969 84),(R u84 Z969 84)⟩,(R u109 Z1911 109),(R (R Z3046 u107 107) u124 124),Z4811⟩⟩,⟨⟨⟨Z275,(R (R Z5304 u112 112) u124 124),Z275,Z275⟩,Z1267,(R u109 Z2321 109),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z403,(R (R Z5500 u112 112) u124 124),Z403,Z403⟩,Z1496,(R (R Z2675 u100 100) u124 124),Z3608⟩,⟨⟨Z732,Z5748,Z732,Z732⟩,Z1599,Z2869,Z3890⟩,⟨(R u84 Z1021 84),Z1983,Z3186,Z4872⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529840 ok529840)
