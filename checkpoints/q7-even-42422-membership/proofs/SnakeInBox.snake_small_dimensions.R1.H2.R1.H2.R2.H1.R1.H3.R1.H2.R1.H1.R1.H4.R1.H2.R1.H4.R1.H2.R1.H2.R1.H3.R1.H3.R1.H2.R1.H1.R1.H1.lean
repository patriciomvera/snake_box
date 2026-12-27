import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s530008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084202605) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 3260687) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 7895990176750040891422) (lf 105016045559963) (lf 105016045559963)) (lf 133055269986450)) (node (node (lf 1155085) (lf 66528440148023) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370608644) (lf 3293511) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 69823350956087) (lf 8264961095818015064110) (lf 69823350956087) (lf 69823350956087)) (lf 104576584825608356753915930)) (node (node (lf 88520417992845) (lf 2072701) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228243471) (lf 3359103) (lf 4228243471) (lf 4228243471)) (node (lf 141300197728441) (lf 8855301948771138011194) (lf 141300197728441) (lf 141300197728441)) (lf 876645)) (node (node (lf 12282159239) (lf 70927023808625) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 8855220860888101011472) (lf 99517816152213) (lf 99517816152213)) (node (lf 13758980237) (lf 1949806) (lf 13758980237) (lf 13758980237)) (lf 1126030764565946570))) (node (node (node (lf 1335431) (lf 16175177905) (lf 1335431) (lf 1335431)) (node (lf 105014166282391) (lf 3522845) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504349) (lf 9298239963929923944478) (lf 33539064504349) (lf 33539064504349)) (lf 135804116164807)) (node (node (lf 112710479093899) (lf 136905775440087) (lf 112710479093899) (lf 112710479093899)) (node (lf 466953) (lf 3440993) (lf 466953) (lf 466953)) (node (lf 96114251527134608856891422) (lf 864786791604420654) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 9224371956932425629850)) (node (node (lf 1543675923) (lf 141304224522429) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 837764099630121004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 125358017413252) (lf 9298086860234290741312) (lf 125358017413252) (lf 125358017413252)) (lf 1892515)) (node (node (lf 14563942549) (lf 116061638510497148659695712) (lf 14563942549) (lf 14563942549)) (node (lf 65424767508531) (lf 9371954874934276915216) (lf 65424767508531) (lf 65424767508531)) (lf 61029271330831) (lf 139104127639757))) (node (node (node (lf 1543626759) (lf 16577880243) (lf 1543626759) (lf 1543626759)) (node (lf 1318945) (lf 3244331) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 9297978762848117375020) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882133)) (node (node (lf 25840603750407) (lf 113643749955258445950943320) (lf 25840603750407) (lf 25840603750407)) (node (lf 1515657) (lf 3309933) (lf 1515657) (lf 1515657)) (node (lf 140200551866551) (lf 8855446057362144362542) (lf 140200551866551) (lf 140200551866551)) (lf 8523604047)) (node (node (lf 46731190509587) (lf 69826975227967) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 1008911876090257472) (lf 16174686353) (lf 16174686353)) (node (lf 118211393151111) (lf 9372081002112122585152) (lf 118211393151111) (lf 118211393151111)) (lf 1892455)) (node (node (lf 12550643867) (lf 141304224686305) (lf 12550643867) (lf 12550643867)) (node (lf 135801968418983) (lf 9150359765465805717532) (lf 135801968418983) (lf 135801968418983)) (lf 122609439662223) (lf 62129856700463))) (node (node (node (lf 13490004103) (lf 139104933028083) (lf 13490004103) (lf 13490004103)) (node (lf 123705863954589) (lf 3326269) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 9371810775139363586092) (lf 139100905971885) (lf 139100905971885)) (lf 15101272279)) (node (node (lf 113810124955787) (lf 9445854497302812360920) (lf 113810124955787) (lf 113810124955787)) (node (lf 7315234829) (lf 3228021) (lf 7315234829) (lf 7315234829)) (node (lf 70922862583869) (lf 8855446060660679245876) (lf 70922862583869) (lf 70922862583869)) (lf 106390194929471084095537184)) (node (node (lf 30238650327059) (lf 140204578824383) (lf 30238650327059) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 6715389541134645952528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13490512009) (lf 9372026976508780085344) (lf 13490512009) (lf 13490512009)) (lf 8121032777)) (node (node (lf 86322065875085) (lf 3252619) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 9298023790048298139676) (lf 12416639157) (lf 12416639157)) (lf 16175079629) (lf 140203907735759)))) (node (node (node (node (lf 90119) (lf 13577380161132323242032) (lf 90119) (lf 90119)) (node (lf 34636831121431) (lf 3178773) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276699) (lf 9297942726354516951070) (lf 105015911276699) (lf 105015911276699)) (lf 48934106488855)) (node (node (lf 24740957921293) (lf 69826975031351) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148056197) (lf 3359055) (lf 12148056197) (lf 12148056197)) (node (lf 34638576148527) (lf 7084387489496965791790) (lf 34638576148527) (lf 34638576148527)) (lf 2056413)) (node (node (lf 9731956873) (lf 70926889492541) (lf 9731956873) (lf 9731956873)) (node (lf 91277957943850287122137102) (lf 3539327) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9445602264933595545776) (lf 7600977394952135344186) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942183)) (node (node (lf 118208171532435) (lf 70927023743041) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859493557) (lf 9371783738148436525072) (lf 134702859493557) (lf 134702859493557)) (lf 1679501) (lf 62129722662989))) (node (node (node (lf 729663413244969092) (lf 1990771) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 87421577519247) (lf 3178785) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 6715398563727063498796) (lf 35738221977645) (lf 35738221977645)) (lf 122609976533143)) (node (node (lf 112711552966797) (lf 140204310192311) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368229) (lf 3539297) (lf 1368229) (lf 1368229)) (node (lf 106115691405495) (lf 9298023799943902789678) (lf 106115691405495) (lf 106115691405495)) (lf 6510321693)) (node (node (lf 10134659219) (lf 139104127525053) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 1080958479508570156) (lf 7583703087) (lf 7583703087)) (node (lf 47834058006599) (lf 9150548936441364922432) (lf 47834058006599) (lf 47834058006599)) (lf 1089999768121016482)) (node (node (lf 972878685320429716) (lf 116061638501487749844697152) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 65424633258023) (lf 9372062961325334003728) (lf 65424633258023) (lf 65424633258023)) (lf 13893198023) (lf 139104127393965))) (node (node (node (lf 9597689991) (lf 66528306159669) (lf 9597689991) (lf 9597689991)) (node (lf 53330676293663) (lf 3506479) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665309) (lf 9150422824656682041388) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332425)) (node (node (lf 81605370651179753903570950) (lf 141303956300021) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959808045) (lf 3244399) (lf 3959808045) (lf 3959808045)) (node (lf 105015642808479) (lf 9298239972726016966702) (lf 105015642808479) (lf 105015642808479)) (lf 15101321375)) (node (node (lf 10182981046450943836164) (lf 115457138711701987074490430) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30240126951443) (lf 1144027565989544014) (lf 30240126951443) (lf 30240126951443)) (node (lf 1035945575462789254) (lf 9150593979034708475980) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986798663)) (node (node (lf 12550627475) (lf 141303956250817) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322647) (lf 7084333436405832597532) (lf 135802505322647) (lf 135802505322647)) (lf 15101190349) (lf 69826438094895))) (node (node (node (lf 13490069641) (lf 139104933028021) (lf 13490069641) (lf 13490069641)) (node (lf 123708011454623) (lf 3277119) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 8265105209906579554348) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904298930377)) (node (node (lf 113811198828687) (lf 9445854497302006923448) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577741) (lf 3162487) (lf 130304007577741) (lf 130304007577741)) (node (lf 96718788228421268288241712) (lf 8855274924974350483510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15101321433)) (node (node (lf 10256632915856606773254) (lf 140203773386943) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33538661834773) (lf 7527046280379342618640) (lf 33538661834773) (lf 33538661834773)) (node (lf 15638143177) (lf 9372081028500401651824) (lf 15638143177) (lf 15638143177)) (lf 16175145161)) (node (node (lf 103914654638229) (lf 3318163) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 9372026939125384740892) (lf 12953526453) (lf 12953526453)) (lf 15101141137) (lf 140203773485231)))) (node (node (node (node (lf 548875) (lf 16175194349) (lf 548875) (lf 548875)) (node (lf 86441664369572614550798358) (lf 3293461) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004373065261210) (lf 8855301933377975222302) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 135804250415315)) (node (node (lf 42334217805837) (lf 113038991888536552793096246) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290311) (lf 3178841) (lf 12282290311) (lf 12282290311)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (lf 2056415)) (node (node (lf 9731940489) (lf 141304224768189) (lf 9731940489) (lf 9731940489)) (node (lf 105015105872015) (lf 3309953) (lf 105015105872015) (lf 105015105872015)) (node (lf 9445602263833815416992) (lf 9371954898024021098554) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 942147)) (node (node (lf 14563860629) (lf 70926889590849) (lf 14563860629) (lf 14563860629)) (node (lf 134702322458773) (lf 9298023783451228373008) (lf 134702322458773) (lf 134702322458773)) (lf 15906480269) (lf 62129722466349))) (node (node (node (lf 1122437) (lf 8255332403) (lf 1122437) (lf 1122437)) (node (lf 122608365592727) (lf 3293473) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570810909) (lf 8264925065921484406828) (lf 68723570810909) (lf 68723570810909)) (lf 8191327264458147414166)) (node (node (lf 7527046286980976582794) (lf 9150697582724241866934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1908903) (lf 3260771) (lf 1908903) (lf 1908903)) (node (lf 106115691372719) (lf 927837186387722286) (lf 106115691372719) (lf 106115691372719)) (lf 16980353229)) (node (node (lf 10403111059) (lf 9445872513899808129212) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 837769597188259894) (lf 12953460911) (lf 12953460911)) (node (lf 98531217821735768226848834) (lf 9150593972437638709312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443580645)) (node (node (lf 1269787) (lf 141304359002305) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 6420241642551826022428) (lf 101717107957911) (lf 101717107957911)) (lf 16040714439) (lf 9298240007368015970476))) (node (node (node (lf 11208351879) (lf 68727329300565) (lf 11208351879) (lf 11208351879)) (node (lf 10625612834976808796176) (lf 3277107) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139100906021021) (lf 7527136367765052981292) (lf 139100906021021) (lf 139100906021021)) (lf 103972048137830297584173128)) (node (node (lf 81605370723245044522893318) (lf 141303956300009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1342130966160048138) (lf 3342703) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 7084410014100092207262) (lf 9372080992216517935150) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114587343)) (node (node (lf 10182981059645553156100) (lf 141304358953199) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11289920813158069854226) (lf 9297861653864642740240) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933166964745) (lf 9372026966613175435342) (lf 48933166964745) (lf 48933166964745)) (lf 16577847527)) (node (node (lf 15944730714125) (lf 9482770506746634698944) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 9371729701549977747484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16174932169) (lf 110621361578709332567638062))) (node (node (node (lf 106507) (lf 1135043461982863540) (lf 106507) (lf 106507)) (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 9150666019036560490540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1117015867454570696)) (node (node (lf 7600842271574581174410) (lf 16980599027) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812884109) (lf 3277175) (lf 130304812884109) (lf 130304812884109)) (node (lf 106115691421881) (lf 7896107283534492270646) (lf 106115691421881) (lf 106115691421881)) (lf 17248821469)) (node (node (lf 10256777044239291965446) (lf 9445881521099197104318) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 64325524299797) (lf 8264916043329066860560) (lf 64325524299797) (lf 64325524299797)) (node (lf 15772278987) (lf 1228822) (lf 15772278987) (lf 15772278987)) (lf 7449976939)) (node (node (lf 103914386137229) (lf 3195149) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 7084324430306089467934) (lf 16711688377) (lf 16711688377)) (lf 1008919579920498832) (lf 140203773255855)))) (node (node (node (node (lf 1204357) (lf 16175194289) (lf 1204357) (lf 1204357)) (node (lf 88521357615255) (lf 3227927) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 8265060166213724373022) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881943)) (node (node (lf 81000834017453136398098442) (lf 136905775538359) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 860197) (lf 3342681) (lf 860197) (lf 860197)) (node (lf 69823216672799) (lf 9297996778346138517550) (lf 69823216672799) (lf 69823216672799)) (lf 1728667)) (node (node (lf 10805715081) (lf 141304224719085) (lf 10805715081) (lf 10805715081)) (node (lf 855780697969049742) (lf 864780749256523806) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758963845) (lf 9298059838636526469184) (lf 13758963845) (lf 13758963845)) (lf 1990885)) (node (node (lf 14563860617) (lf 70926621089889) (lf 14563860617) (lf 14563860617)) (node (lf 9002839869819446395028) (lf 8855364976076177129488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 61028197556239) (lf 110016382146554406048989228))) (node (node (node (lf 1220741) (lf 16443662547) (lf 1220741) (lf 1220741)) (node (lf 8191210140627843104918) (lf 3457321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 7084360466799689891884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9076798001593970114710)) (node (node (lf 43431850270727) (lf 70926621139061) (lf 43431850270727) (lf 43431850270727)) (node (lf 1908901) (lf 3178861) (lf 1908901) (lf 1908901)) (node (lf 140200686117039) (lf 9371873826633658515502) (lf 140200686117039) (lf 140200686117039)) (lf 6510338135)) (node (node (lf 14161436819) (lf 70927023792239) (lf 14161436819) (lf 14161436819)) (node (lf 11879686289) (lf 1008908582051905594) (lf 11879686289) (lf 11879686289)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676901)) (node (node (lf 3959676955) (lf 141304358904033) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 7379472334386467536924) (lf 105015642841255) (lf 105015642841255)) (lf 16040714383) (lf 62129856929871))) (node (node (node (lf 13356032135) (lf 112434676557187077582258228) (lf 13356032135) (lf 13356032135)) (node (lf 10625756967207516225552) (lf 3178813) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557073053) (lf 8265006130714777223212) (lf 106115557073053) (lf 106115557073053)) (lf 12691900407449987498056)) (node (node (lf 96217938927759) (lf 141303956283625) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315267629) (lf 3482023) (lf 7315267629) (lf 7315267629)) (node (lf 9371810785588483047582) (lf 9371810779537410097204) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1843297)) (node (node (lf 12147990677) (lf 141304358887615) (lf 12147990677) (lf 12147990677)) (node (lf 102816485367955) (lf 8855148803294062952464) (lf 102816485367955) (lf 102816485367955)) (node (lf 1477237858288345096) (lf 1144046255204073556) (lf 1477237858288345096) (lf 1477237858288345096)) (lf 16577781927)) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543159) (lf 9297969746852769595420) (lf 4362543159) (lf 4362543159)) (lf 16174932113) (lf 132507192090799))) (node (node (node (lf 13624254603) (lf 2023543) (lf 13624254603) (lf 13624254603)) (node (lf 8265006124671624773776) (lf 3162439) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244511) (lf 9372062976718496792620) (lf 35738356244511) (lf 35738356244511)) (lf 1007711)) (node (node (lf 18143082831885) (lf 17114816747) (lf 18143082831885) (lf 18143082831885)) (node (lf 1062952877965025420) (lf 3449251) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 141300197744825) (lf 9372026953419035902006) (lf 141300197744825) (lf 141300197744825)) (lf 141302345441441)) (node (node (lf 14429642899) (lf 70927023841401) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025331) (lf 9371720687753653223440) (lf 134702591025331) (lf 134702591025331)) (node (lf 59928551710733) (lf 1556542) (lf 59928551710733) (lf 59928551710733)) (lf 16846266603)) (node (node (lf 6936696433977169445004) (lf 3326221) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228358203) (lf 9371720695450234617886) (lf 4228358203) (lf 4228358203)) (lf 1080987069563076752) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 90117) (lf 70926084202601) (lf 90117) (lf 90117)) (node (lf 8117414157133615890572) (lf 3293455) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001528627387) (lf 8264925058224903012382) (lf 138001528627387) (lf 138001528627387)) (lf 64327403610133)) (node (node (lf 42332338626571) (lf 69826975260759) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148121765) (lf 3342663) (lf 12148121765) (lf 12148121765)) (node (lf 35738356146207) (lf 8855256906177794457646) (lf 35738356146207) (lf 35738356146207)) (lf 1827037)) (node (node (lf 97316511015053) (lf 68727732084845) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449600047) (lf 3383707) (lf 7449600047) (lf 7449600047)) (node (lf 106115557105825) (lf 9150449853951027707962) (lf 106115557105825) (lf 106115557105825)) (lf 942181)) (node (node (lf 14429642887) (lf 70927023808609) (lf 14429642887) (lf 14429642887)) (node (lf 134702322573477) (lf 9150368766067990708240) (lf 134702322573477) (lf 134702322573477)) (node (lf 130305886871693) (lf 1998964) (lf 130305886871693) (lf 130305886871693)) (lf 1941613))) (node (node (node (lf 1204363) (lf 17248952553) (lf 1204363) (lf 1204363)) (node (lf 122606352326807) (lf 3359007) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 9372026940224896368670) (lf 33539064438813) (lf 33539064438813)) (lf 118211661586583)) (node (node (lf 86321394720901) (lf 136905775308983) (lf 86321394720901) (lf 86321394720901)) (node (lf 860217) (lf 3473761) (lf 860217) (lf 860217)) (node (lf 96114251527134608856825886) (lf 8265006131814288850990) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510321749)) (node (node (lf 3422724115) (lf 139104664527069) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664227982) (lf 864785697394393132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15302459524) (lf 1116998268757901376) (lf 15302459524) (lf 15302459524)) (lf 1990891)) (node (node (lf 14563844233) (lf 116061638510497148659695680) (lf 14563844233) (lf 14563844233)) (node (lf 34638307680295) (lf 9298239956233342550032) (lf 34638307680295) (lf 34638307680295)) (lf 12322920488879339946054) (lf 139104396091597))) (node (node (node (lf 4764852231) (lf 16846315699) (lf 4764852231) (lf 4764852231)) (node (lf 53328528793629) (lf 3260715) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348809)) (node (node (lf 43433863536647) (lf 113643749955258445950943288) (lf 43433863536647) (lf 43433863536647)) (node (lf 1908921) (lf 3342701) (lf 1908921) (lf 1908921)) (node (lf 105015911243935) (lf 9150593962542034059310) (lf 105015911243935) (lf 105015911243935)) (lf 15101321431)) (node (node (lf 46731190509573) (lf 115457138711704186634747966) (lf 46731190509573) (lf 46731190509573)) (node (lf 8855301943827497320592) (lf 1135012670153392192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1035945575865450695) (lf 9372026963314640552008) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7986815079)) (node (node (lf 10671579283) (lf 141304224686273) (lf 10671579283) (lf 10671579283)) (node (lf 135801968418967) (lf 9297933718055750565916) (lf 135801968418967) (lf 135801968418967)) (lf 131405532684431) (lf 69826438324303))) (node (node (node (lf 1122437) (lf 136905641320629) (lf 1122437) (lf 1122437)) (node (lf 10805829777) (lf 3162431) (lf 10805829777) (lf 10805829777)) (node (lf 139100905971869) (lf 9371864818334892130348) (lf 139100905971869) (lf 139100905971869)) (lf 136903762043081)) (node (node (lf 113811198697611) (lf 9445854497302812360888) (lf 113811198697611) (lf 113811198697611)) (node (lf 59927477723149) (lf 3277173) (lf 59927477723149) (lf 59927477723149)) (node (lf 70922862583841) (lf 9298239976024551850036) (lf 70922862583841) (lf 70922862583841)) (lf 12987084341976450695200)) (node (node (lf 30238650327047) (lf 140204310388959) (lf 30238650327047) (lf 30238650327047)) (node (lf 8929061900174174208146) (lf 6862963493724590800912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777865) (lf 9372063005305799114848) (lf 1777865) (lf 1777865)) (lf 16175145191)) (node (node (lf 103914386186389) (lf 3260675) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526455) (lf 9371810766343270563868) (lf 12953526455) (lf 12953526455)) (lf 15101173905) (lf 140203907735727)))) (node (node (node (node (lf 155655) (lf 13577380161132323209264) (lf 155655) (lf 155655)) (node (lf 34636831121423) (lf 3195157) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001528610995) (lf 9371729702649489375262) (lf 138001528610995) (lf 138001528610995)) (lf 65426915254295)) (node (node (lf 42333143965709) (lf 113039213253971786519593046) (lf 42333143965709) (lf 42333143965709)) (node (lf 15369412773) (lf 3408207) (lf 15369412773) (lf 15369412773)) (node (lf 34638576148511) (lf 7379535394676855488558) (lf 34638576148511) (lf 34638576148511)) (lf 1810587)) (node (node (lf 97317584773263) (lf 68727329366077) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015240155279) (lf 3178881) (lf 105015240155279) (lf 105015240155279)) (node (lf 9445602264933595545760) (lf 9371864826031473524794) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 843843)) (node (node (lf 7896026205551422750854) (lf 70927023611969) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 8265006115321614434320) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 62129722662957))) (node (node (node (lf 1089541) (lf 7986913395) (lf 1089541) (lf 1089541)) (node (lf 105014032031887) (lf 3211553) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 6862972516317008347180) (lf 35738221977629) (lf 35738221977629)) (lf 135804653068439)) (node (node (lf 6346382602072256233604) (lf 9372063017957968363734) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450151) (lf 3162467) (lf 1450151) (lf 1450151)) (node (lf 106115691405487) (lf 9371810776238875213870) (lf 106115691405487) (lf 106115691405487)) (lf 15101305037)) (node (node (lf 10403094675) (lf 9445872513900345131228) (lf 10403094675) (lf 10403094675)) (node (lf 7583834161) (lf 837765199141748782) (lf 7583834161) (lf 7583834161)) (node (lf 56630151028807) (lf 9298122889031309770816) (lf 56630151028807) (lf 56630151028807)) (lf 1876069)) (node (node (lf 972878684649324680) (lf 141304359002361) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 65424633258007) (lf 6420178592157042720796) (lf 65424633258007) (lf 65424633258007)) (lf 16040714443) (lf 9298240007368016167116))) (node (node (node (lf 10134560903) (lf 68727597867093) (lf 10134560903) (lf 10134560903)) (node (lf 53328528777233) (lf 3162419) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021045) (lf 9297996777246626889772) (lf 139100906021045) (lf 139100906021045)) (lf 66526963769429)) (node (node (lf 81605370723237347941498886) (lf 136905775554793) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959808011) (lf 3260783) (lf 3959808011) (lf 3959808011)) (node (lf 140200551833775) (lf 9372026949020989390894) (lf 140200551833775) (lf 140200551833775)) (lf 14967038159)) (node (node (lf 10182981059645553156114) (lf 141304358985975) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 63225610018867) (lf 6346382602065745772560) (lf 63225610018867) (lf 63225610018867)) (node (lf 1035945575865442438) (lf 9372026965513663807564) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040927463)) (node (node (lf 12550627467) (lf 9482770506747171700960) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (lf 16174932173) (lf 110621361578709332567834702))) (node (node (node (lf 1646729) (lf 136905641205941) (lf 1646729) (lf 1646729)) (node (lf 10805813393) (lf 3326271) (lf 10805813393) (lf 10805813393)) (node (lf 9298023808194401697948) (lf 8855446056262632734764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101272265)) (node (node (lf 6420178585566483398790) (lf 9445854496202495295672) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 3211639) (lf 103915460010125) (lf 103915460010125)) (node (lf 96718788228421268288241696) (lf 9150422830154240180278) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17248821471)) (node (node (lf 10256777031044682629126) (lf 9445881521099734106334) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 64325524299827) (lf 7600833256674315042832) (lf 64325524299827) (lf 64325524299827)) (node (lf 5302231115) (lf 1146892) (lf 5302231115) (lf 5302231115)) (lf 16712016073)) (node (node (lf 103914654638221) (lf 3326211) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515701) (lf 9372062967922403770396) (lf 1515701) (lf 1515701)) (lf 16174882961) (lf 131407411798191)))) (node (node (node (node (lf 9518817189505810874372) (lf 132507192107185) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 86441664369572614550798350) (lf 3326229) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1126003273486450842) (lf 9150449838557864919070) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 119311441748119)) (node (node (lf 80999653353768227677749252) (lf 113039213253971785714155574) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 3211609) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705567) (lf 8264979110216524578862) (lf 69823216705567) (lf 69823216705567)) (lf 1826971)) (node (node (lf 97317584773261) (lf 139105067245805) (lf 97317584773261) (lf 97317584773261)) (node (lf 131404458746023) (lf 3342721) (lf 131404458746023) (lf 131404458746023)) (node (lf 581699) (lf 9372026955618059157562) (lf 581699) (lf 581699)) (lf 13060808272824844976194)) (node (node (lf 10805764233) (lf 70926889525345) (lf 10805764233) (lf 10805764233)) (node (lf 6936804533563976614036) (lf 9371810759746200797200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 130306960629901) (lf 68726792429645))) (node (node (node (lf 10000375941) (lf 7718199347) (lf 10000375941) (lf 10000375941)) (node (lf 122608365592719) (lf 3326241) (lf 122608365592719) (lf 122608365592719)) (node (lf 95507501207548606221221916) (lf 9297942734051098345516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9076798002144061571222)) (node (node (lf 7527046286980775231620) (lf 9372063017957162926262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450149) (lf 3309923) (lf 1450149) (lf 1450149)) (node (lf 106115691372703) (lf 8265069182209072152622) (lf 106115691372703) (lf 106115691372703)) (lf 14832738461)) (node (node (lf 12013723795) (lf 9335178535360133824700) (lf 12013723795) (lf 12013723795)) (node (lf 11879702673) (lf 900819991971561526) (lf 11879702673) (lf 11879702673)) (node (lf 98530627489893313900199942) (lf 9298167925027583557696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1908965)) (node (node (lf 2080612379) (lf 141304358969585) (lf 2080612379) (lf 2080612379)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (lf 13893165199) (lf 9298226494919463764140))) (node (node (node (lf 13355835527) (lf 68727329169461) (lf 13355835527) (lf 13355835527)) (node (lf 10625756950164884652048) (lf 3309875) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557138605) (lf 7600923344060025405484) (lf 106115557138605) (lf 106115557138605)) (lf 12691792317210438565960)) (node (node (lf 96216999387275) (lf 141303956299993) (lf 96216999387275) (lf 96216999387275)) (node (lf 1342130966965354506) (lf 3375473) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 9371810785588751548590) (lf 8264979113515059462196) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14966972575)) (node (node (lf 10537312403) (lf 141304358953183) (lf 10537312403) (lf 10537312403)) (node (lf 11289920815357093109778) (lf 6346391609265000529936) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1477237858288345158) (lf 1080981565829988436) (lf 1477237858288345158) (lf 1477237858288345158)) (lf 16040911047)) (node (node (lf 18143888187405) (lf 9482770504547611443392) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 6715425576528734748700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893181585) (lf 110621361578709332299202606))) (node (node (node (lf 122891) (lf 1117027414004498612) (lf 122891) (lf 122891)) (node (lf 12953329809) (lf 3506497) (lf 12953329809) (lf 12953329809)) (node (lf 1564735) (lf 9298239971626505338924) (lf 1564735) (lf 1564735)) (lf 778333)) (node (node (lf 7600842271574581174406) (lf 16980599019) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 846773498580074636) (lf 3309943) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 106115691421873) (lf 9150548930943806783542) (lf 106115691421873) (lf 106115691421873)) (lf 15101304993)) (node (node (lf 84023517546408279781031942) (lf 9445881518900173848766) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93091568025198314593222676) (lf 8855211853688846254096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13893197963) (lf 1310752) (lf 13893197963) (lf 13893197963)) (lf 893035)) (node (node (lf 121506572181645) (lf 3244301) (lf 121506572181645) (lf 121506572181645)) (node (lf 2039993) (lf 8264916051025648255006) (lf 2039993) (lf 2039993)) (lf 1080977173958426768) (lf 9372026984762366017742)))) (node (node (node (node (lf 1335429) (lf 141303419347177) (lf 1335429) (lf 1335429)) (node (lf 88521357615247) (lf 3277079) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 8855364983772758523934) (lf 35738222026781) (lf 35738222026781)) (lf 135804250415303)) (node (node (lf 81000834017453136196747268) (lf 140204444672231) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 466993) (lf 3359067) (lf 466993) (lf 466993)) (node (lf 69823216607263) (lf 9371783754641110941742) (lf 69823216607263) (lf 69823216607263)) (lf 2056395)) (node (node (lf 11879587985) (lf 141304224719069) (lf 11879587985) (lf 11879587985)) (node (lf 1071961176731410598) (lf 1144001175226966046) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15369576581) (lf 9298077853035035983936) (lf 15369576581) (lf 15369576581)) (lf 1876131)) (node (node (lf 14564139159) (lf 70926621089857) (lf 14564139159) (lf 14564139159)) (node (lf 9002857885867424645268) (lf 9150512881256066826256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 61029271330887) (lf 110016824881924623630434348))) (node (node (node (lf 1351813) (lf 16443662515) (lf 1351813) (lf 1351813)) (node (lf 8191210140627843104910) (lf 3522857) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714816837451367415836) (lf 8855247897879028072492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1777753)) (node (node (lf 25840603766799) (lf 66528440393817) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515697) (lf 3195245) (lf 1515697) (lf 1515697)) (node (lf 140200686117023) (lf 1144009971320127534) (lf 140200686117023) (lf 140200686117023)) (lf 6510338127)) (node (node (lf 7748434236364146507923) (lf 70927023792191) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1080966176089964602) (lf 16174686381) (lf 16174686381)) (node (lf 118211393167559) (lf 9372026958916594040896) (lf 118211393167559) (lf 118211393167559)) (lf 2007269)) (node (node (lf 10671595675) (lf 141304224751857) (lf 10671595675) (lf 10671595675)) (node (lf 105015642841239) (lf 7600833263271384809500) (lf 105015642841239) (lf 105015642841239)) (lf 131405532717255) (lf 62129856897071))) (node (node (node (lf 1122313) (lf 112434528969722038816768052) (lf 1122313) (lf 1122313)) (node (lf 10625756967207516209168) (lf 3195197) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 139101174472877) (lf 8855301941074556616748) (lf 139101174472877) (lf 139101174472877)) (lf 12691900407449987481672)) (node (node (lf 113810124972175) (lf 141303956283609) (lf 113810124972175) (lf 113810124972175)) (node (lf 7315234853) (lf 3506545) (lf 7315234853) (lf 7315234853)) (node (lf 9371806279240076607646) (lf 8855355988668131672116) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 70925010280481)) (node (node (lf 12147925125) (lf 141304358756543) (lf 12147925125) (lf 12147925125)) (node (lf 133603213598867) (lf 9297870661063897497616) (lf 133603213598867) (lf 133603213598867)) (node (lf 1646791) (lf 1135043453861691476) (lf 1646791) (lf 1646791)) (lf 15503777959)) (node (node (lf 51129237020685) (lf 3195139) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543157) (lf 9371756723147742019612) (lf 4362543157) (lf 4362543157)) (lf 15101173961) (lf 140203907735783))) (node (node (node (lf 10403045515) (lf 66528440377399) (lf 10403045515) (lf 10403045515)) (node (lf 1351843) (lf 3211591) (lf 1351843) (lf 1351843)) (node (lf 69823350956091) (lf 7084360467899201519662) (lf 69823350956091) (lf 69823350956091)) (lf 778267)) (node (node (lf 10035244966473436872712) (lf 17114816699) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1062952877763625100) (lf 3187075) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 106115691323553) (lf 9372062982216054931510) (lf 106115691323553) (lf 106115691323553)) (lf 17248821409)) (node (node (lf 10671546503) (lf 70927023841393) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995749) (lf 6862972500923845558288) (lf 103915996995749) (lf 103915996995749)) (node (lf 59929625468941) (lf 1622086) (lf 59929625468941) (lf 59929625468941)) (lf 15906726091)) (node (node (lf 8117288054694580748428) (lf 3162383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124083) (lf 7084333437505344225310) (lf 4094124083) (lf 4094124083)) (lf 5839167571) (lf 9372026984762097385646))))) (node (node (node (node (node (lf 155653) (lf 70926084202545) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 3326223) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 8855220868584682405918) (lf 103916399648923) (lf 103916399648923)) (lf 1761367)) (node (node (lf 42334217674763) (lf 69826975260727) (lf 42334217674763) (lf 42334217674763)) (node (lf 11611185285) (lf 3424585) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956079) (lf 9297978763947629002798) (lf 69823350956079) (lf 69823350956079)) (lf 1810643)) (node (node (lf 9731956877) (lf 70926889558125) (lf 9731956877) (lf 9731956877)) (node (lf 7449468943) (lf 3473791) (lf 7449468943) (lf 7449468943)) (node (lf 141300197728417) (lf 9298023806540972556346) (lf 141300197728417) (lf 141300197728417)) (lf 827459)) (node (node (lf 14429905047) (lf 70927023808577) (lf 14429905047) (lf 14429905047)) (node (lf 134702322573461) (lf 9371729694952907980816) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810637) (lf 2015350) (lf 1810637) (lf 1810637)) (lf 68727060930667))) (node (node (node (lf 1335435) (lf 17248952497) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 3490079) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 9298275992726942973982) (lf 68723570860077) (lf 68723570860077)) (lf 135804116164759)) (node (node (lf 95117487743109) (lf 140204310421719) (lf 95117487743109) (lf 95117487743109)) (node (lf 860169) (lf 3490145) (lf 860169) (lf 860169)) (node (lf 96114251527134608588390430) (lf 8855301942174068244526) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510321741)) (node (node (lf 1812127763) (lf 139104664527037) (lf 1812127763) (lf 1812127763)) (node (lf 4362477615) (lf 864785690951942188) (lf 4362477615) (lf 4362477615)) (node (lf 15302492292) (lf 1135012667535818816) (lf 15302492292) (lf 15302492292)) (lf 1925283)) (node (node (lf 828750302433935496) (lf 116061638510497148659564608) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307680279) (lf 9372026932528314974224) (lf 34638307680279) (lf 34638307680279)) (lf 12322848423038629232654) (lf 139104127590605))) (node (node (node (lf 4764917767) (lf 16309182643) (lf 4764917767) (lf 4764917767)) (node (lf 35736342749201) (lf 3309867) (lf 35736342749201) (lf 35736342749201)) (node (lf 139101174472891) (lf 8264979109117012951084) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769431)) (node (node (lf 43433863667727) (lf 113643749955258445145505848) (lf 43433863667727) (lf 43433863667727)) (node (lf 1908873) (lf 3162479) (lf 1908873) (lf 1908873)) (node (lf 140200551866543) (lf 9298167915131978907694) (lf 140200551866543) (lf 140200551866543)) (lf 15101321423)) (node (node (lf 46732801187861) (lf 115457138711704186634616894) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1135012667535679552) (lf 1466419) (lf 1466419)) (node (lf 963883583378350214) (lf 9372062992111659581512) (lf 963883583378350214) (lf 963883583378350214)) (lf 7986864231)) (node (node (lf 10671579275) (lf 141304224555201) (lf 10671579275) (lf 10671579275)) (node (lf 105015642742935) (lf 9371720694350722990108) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092016033906830) (lf 69826438291535))) (node (node (node (lf 13490004101) (lf 139104664576181) (lf 13490004101) (lf 13490004101)) (node (lf 12953329823) (lf 3211583) (lf 12953329823) (lf 12953329823)) (node (lf 139100905906333) (lf 9298086849239174463532) (lf 139100905906333) (lf 139100905906333)) (lf 14564384969)) (node (node (lf 96217938911367) (lf 9445854497302812229816) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511117) (lf 3309941) (lf 103915728511117) (lf 103915728511117)) (node (lf 70922862567457) (lf 7084387493895012302902) (lf 70922862567457) (lf 70922862567457)) (lf 12987084341976450662432)) (node (node (lf 47830836371463) (lf 140204310388927) (lf 47830836371463) (lf 47830836371463)) (node (lf 8929061901273685835922) (lf 7084324422609508073488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1908937) (lf 9298276037806919712880) (lf 1908937) (lf 1908937)) (lf 16712016101)) (node (node (lf 103914386186381) (lf 3285391) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515703) (lf 1116978477548601372) (lf 1515703) (lf 1515703)) (lf 16174915729) (lf 132507191861423)))) (node (node (node (node (lf 548871) (lf 132507192107241) (lf 548871) (lf 548871)) (node (lf 34636696838159) (lf 3227925) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295844221082) (lf 7600923336363444011038) (lf 855787295844221082) (lf 855787295844221082)) (lf 65426780905495)) (node (node (lf 42334217707533) (lf 113039213253971786519593014) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412526040113556504708) (lf 3457359) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 7527109347266800336942) (lf 69823216705591) (lf 69823216705591)) (lf 1827027)) (node (node (lf 10805715087) (lf 141304224768245) (lf 10805715087) (lf 10805715087)) (node (lf 131404458762415) (lf 3211649) (lf 131404458762415) (lf 131404458762415)) (node (lf 9445602264933595480224) (lf 9371873833230728282170) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 942187)) (node (node (lf 10805764245) (lf 70926889590897) (lf 10805764245) (lf 10805764245)) (node (lf 134702859460773) (lf 8855301925681393827856) (lf 134702859460773) (lf 134702859460773)) (lf 15906480269) (lf 68727060930637))) (node (node (node (lf 1409392645) (lf 7852679219) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 3244321) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723839311925) (lf 7084333445201925619756) (lf 68723839311925) (lf 68723839311925)) (lf 135804116066455)) (node (node (lf 7526974222789667537028) (lf 9372063017957968363702) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515687) (lf 3195235) (lf 1515687) (lf 1515687)) (node (lf 106115691405471) (lf 9371846805035894243374) (lf 106115691405471) (lf 106115691405471)) (lf 16980386013)) (node (node (lf 12013707411) (lf 9445872513900345131196) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 864786796906020910) (lf 7583703057) (lf 7583703057)) (node (lf 56630687948871) (lf 9371909865326282195008) (lf 56630687948871) (lf 56630687948871)) (lf 7852630117)) (node (node (lf 972878685320429704) (lf 141304359002353) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 65425170161687) (lf 7084261378811794538524) (lf 65425170161687) (lf 65425170161687)) (lf 13893197967) (lf 9298240007368016167084))) (node (node (node (lf 13355786375) (lf 68727597867061) (lf 13355786375) (lf 13355786375)) (node (lf 53330676293661) (lf 3195187) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 9371783753541599313964) (lf 103916399599773) (lf 103916399599773)) (lf 66526426865737)) (node (node (lf 81605370723245044590043146) (lf 136905775554777) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1342104577880981514) (lf 3285391) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 140200551833759) (lf 9298276001523035996206) (lf 140200551833759) (lf 140200551833759)) (lf 17114587351)) (node (node (lf 10182981059645083369476) (lf 141304358985967) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11289668611578937106450) (lf 7084252365015470014480) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (lf 16577798375)) (node (node (lf 6862900449933387776138) (lf 9482770506747171700928) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 8855220867485170778140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13893214353) (lf 110621361578709332567834670))) (node (node (node (lf 1138699) (lf 1135043461982863588) (lf 1138699) (lf 1138699)) (node (lf 12953329821) (lf 3350935) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16711950553)) (node (node (lf 7600770206283894702214) (lf 8523833403) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 3228023) (lf 130304812884133) (lf 130304812884133)) (node (lf 96718788228421268288176160) (lf 9298023804341949300790) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15101321377)) (node (node (lf 10256777044239291965458) (lf 9445881521099734106302) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 29140480991253) (lf 774698306382430224) (lf 29140480991253) (lf 29140480991253)) (node (lf 13893214411) (lf 1163278) (lf 13893214411) (lf 13893214411)) (lf 9150666052579048063176)) (node (node (lf 121506840682637) (lf 3350935) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 6715389548831227346974) (lf 16711622837) (lf 16711622837)) (lf 16175079569) (lf 140203773452495)))) (node (node (node (node (lf 1106053) (lf 16175194345) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614550765582) (lf 3162391) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 9298023791147809767454) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 122610110881991)) (node (node (lf 81000833945388945089052676) (lf 113039213249465437307715638) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 3227993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638307647519) (lf 8855274920576303972398) (lf 34638307647519) (lf 34638307647519)) (lf 1728715)) (node (node (lf 10805715085) (lf 139105067245757) (lf 10805715085) (lf 10805715085)) (node (lf 131403384938639) (lf 774708755769425936) (lf 131403384938639) (lf 131403384938639)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (lf 1892581)) (node (node (lf 12416458903) (lf 70926889525313) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759972) (lf 927820693713305616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1695823) (lf 110016824881924623630630988))) (node (node (node (lf 1155205) (lf 16577896691) (lf 1155205) (lf 1155205)) (node (lf 7010483411371519295630) (lf 3178789) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919687724) (lf 9371729710346070769708) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 9076770979996205891734)) (node (node (lf 7527046286980976582788) (lf 9372058511608756486326) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1515685) (lf 3342691) (lf 1515685) (lf 1515685)) (node (lf 140200686117047) (lf 8855364992568851546158) (lf 140200686117047) (lf 140200686117047)) (lf 16980353181)) (node (node (lf 14161207443) (lf 9445872510601273245884) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 963870386754863158) (lf 16174686383) (lf 16174686383)) (node (lf 98531217785703672605851654) (lf 9371954901322555981888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443613413)) (node (node (lf 3959660571) (lf 141304358969569) (lf 3959660571) (lf 3959660571)) (node (lf 135802505339063) (lf 6862963500321660567580) (lf 135802505339063) (lf 135802505339063)) (lf 16040845519) (lf 9298240007367613317292))) (node (node (node (lf 11208417415) (lf 112434676557187077582389332) (lf 11208417415) (lf 11208417415)) (node (lf 10625756967207516225564) (lf 3326259) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 864785692092792876) (lf 106115557138589) (lf 106115557138589)) (lf 12691900407449987498068)) (node (node (lf 87420906365063) (lf 141303956299961) (lf 87420906365063) (lf 87420906365063)) (node (lf 1342130966965370890) (lf 3441009) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 9371810785588751548574) (lf 9150449850652492824628) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 17114587295)) (node (node (lf 12147925139) (lf 141304358953151) (lf 12147925139) (lf 12147925139)) (node (lf 11289920815357227327506) (lf 6420178585559972954128) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 12101532535098123534344) (lf 1117010363385823316) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040911015)) (node (node (lf 33537319477269) (lf 9482761497348356702400) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361651826838) (lf 810733700471226396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175079631) (lf 110621361574202983892762670))) (node (node (node (lf 9597722763) (lf 1135041812513980596) (lf 9597722763) (lf 9597722763)) (node (lf 15100813457) (lf 3522881) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244535) (lf 9372026947921477763116) (lf 35738356244535) (lf 35738356244535)) (lf 1007709)) (node (node (lf 7600842271574514024582) (lf 16980598971) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062952877965025444) (lf 3342711) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 106115691421857) (lf 9298167919530025418806) (lf 106115691421857) (lf 106115691421857)) (lf 17248821465)) (node (node (lf 10671546515) (lf 9408965512754617893054) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447603) (lf 9150359758868735950864) (lf 103916265447603) (lf 103916265447603)) (node (lf 1053955576194228362) (lf 1458226) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 909419)) (node (node (lf 121508719730837) (lf 3260685) (lf 121508719730837) (lf 121508719730837)) (node (lf 1531963) (lf 8855211861385427648542) (lf 1531963) (lf 1531963)) (lf 1080987069697327248) (lf 9372026984762366017710)))) (node (node (node (node (lf 1138823) (lf 16175177961) (lf 1138823) (lf 1138823)) (node (lf 105014166282395) (lf 3293463) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 9150512888952648220702) (lf 68723839311931) (lf 68723839311931)) (lf 119311441649815)) (node (node (lf 81000834017453136398098436) (lf 140204444672215) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 401417) (lf 3318163) (lf 401417) (lf 401417)) (node (lf 96111964126363120197550110) (lf 7527136368864564609070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1663131)) (node (node (lf 6493974569610265067656) (lf 141304224719037) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1071953480082833550) (lf 783720897659125804) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15302492360) (lf 9371864829330008408128) (lf 15302492360) (lf 15302492360)) (lf 1925351)) (node (node (lf 10805747849) (lf 70926620958785) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 8855446040869469945872) (lf 1499191) (lf 1499191)) (lf 52232104501263) (lf 110016824868412175078228012))) (node (node (node (lf 1105927) (lf 16846348531) (lf 1105927) (lf 1105927)) (node (lf 8191210140627843072142) (lf 3162411) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899516968988) (lf 9371756731943835041836) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332287348821)) (node (node (lf 43432789811215) (lf 70926621139033) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450121) (lf 3244397) (lf 1450121) (lf 1450121)) (node (lf 105015911309487) (lf 8855401021365870575662) (lf 105015911309487) (lf 105015911309487)) (lf 8523620447)) (node (node (lf 1220629) (lf 70927023726655) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1135009371618508858) (lf 12953460881) (lf 12953460881)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (lf 16443547813)) (node (node (lf 10537361555) (lf 141304224751841) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322675) (lf 774704903452196892) (lf 135802505322675) (lf 135802505322675)) (lf 131405532717199) (lf 69826572574799))) (node (node (node (lf 4899086345) (lf 112434676543674628493180980) (lf 4899086345) (lf 4899086345)) (node (lf 10805829789) (lf 3244349) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472861) (lf 9150449846254446313516) (lf 139101174472861) (lf 139101174472861)) (lf 123709622509769)) (node (node (lf 113811198713999) (lf 141303956283577) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009357) (lf 3178869) (lf 4094009357) (lf 4094009357)) (node (lf 1581121) (lf 1080962874132299828) (lf 1581121) (lf 1581121)) (lf 12987084341976450695256)) (node (node (lf 810733704834072708) (lf 140204578889967) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6863008549520194945170) (lf 6420241635954756255760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564270279) (lf 1144050653250650196) (lf 14564270279) (lf 14564270279)) (lf 8121098345)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 7896044218846057807900) (lf 8120639541) (lf 8120639541)) (lf 16174915785) (lf 132507192058063))) (node (node (node (lf 13624270987) (lf 69827109511255) (lf 13624270987) (lf 13624270987)) (node (lf 1368227) (lf 3227975) (lf 1368227) (lf 1368227)) (node (lf 35738356211759) (lf 9371756733043346669614) (lf 35738356211759) (lf 35738356211759)) (lf 614427)) (node (node (lf 10035244966473436856328) (lf 16846250171) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8707709976289488437388) (lf 3219847) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 141300197744817) (lf 9372080996614564446262) (lf 141300197744817) (lf 141300197744817)) (lf 9445746397716005191840)) (node (node (lf 12282224791) (lf 70927023841377) (lf 12282224791) (lf 12282224791)) (node (lf 103915996995733) (lf 7084333429808762830864) (lf 103915996995733) (lf 103915996995733)) (node (lf 1679563) (lf 1769560) (lf 1679563) (lf 1679563)) (lf 16846282987)) (node (node (lf 8117414157133615939732) (lf 3211535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341811) (lf 7600842271570151194654) (lf 4228341811) (lf 4228341811)) (lf 16309215443) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548869) (lf 13577380161132323242088) (lf 548869) (lf 548869)) (node (lf 18144022421519) (lf 3457297) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001394393267) (lf 9150368773764572102686) (lf 138001394393267) (lf 138001394393267)) (lf 65426915254343)) (node (node (lf 24740152582149) (lf 69826975162455) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369347237) (lf 3490121) (lf 15369347237) (lf 15369347237)) (node (lf 69823350956063) (lf 9371765740242601426990) (lf 69823350956063) (lf 69823350956063)) (lf 1810635)) (node (node (lf 88520417992841) (lf 70926889558077) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123585039) (lf 3506559) (lf 61027123585039) (lf 61027123585039)) (node (lf 7121298999747529801888) (lf 9371810782835944980538) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 876647)) (node (node (lf 100615985488019) (lf 70927023743073) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 8855247882485865283600) (lf 103916265447573) (lf 103916265447573)) (node (lf 1941709) (lf 2097280) (lf 1941709) (lf 1941709)) (lf 62129722712141))) (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 122606352326799) (lf 3522847) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 9372080983420424912926) (lf 68723570860061) (lf 68723570860061)) (lf 135804653068487)) (node (node (lf 95118293082253) (lf 140204310323415) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860477239304) (lf 3514795) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 96114251522628260181950494) (lf 9150449847353957941294) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8389402717)) (node (node (lf 3422740499) (lf 139104664395965) (lf 3422740499) (lf 3422740499)) (node (lf 3288719377) (lf 900814494413422636) (lf 3288719377) (lf 3288719377)) (node (lf 1630279) (lf 1144019866924777536) (lf 1630279) (lf 1630279)) (lf 1990819)) (node (node (lf 972865490509791368) (lf 116061638510494949099438144) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 65425170161715) (lf 9298275985030361579536) (lf 65425170161715) (lf 65425170161715)) (lf 12322920488879339945998) (lf 130307497500845))) (node (node (node (lf 4765048839) (lf 2007157) (lf 4765048839) (lf 4765048839)) (node (lf 53328528793617) (lf 3326251) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399665325) (lf 8855274919476792344620) (lf 103916399665325) (lf 103916399665325)) (lf 66526426882121)) (node (node (lf 81604190059559036492267526) (lf 113643749955257345633878072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8560118009300832780424) (lf 3211631) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 140200551866527) (lf 9371954891426951331886) (lf 140200551866527) (lf 140200551866527)) (lf 17114603743)) (node (node (lf 10182836931262867980292) (lf 115457138711704186097745982) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 32439284441139) (lf 1144019869408149568) (lf 32439284441139) (lf 32439284441139)) (node (lf 1035941177416278150) (lf 8855446073854818779212) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449927751)) (node (node (lf 12550660251) (lf 141303956250849) (lf 12550660251) (lf 12550660251)) (node (lf 135802505322663) (lf 6862972507520915324956) (lf 135802505322663) (lf 135802505322663)) (lf 13893214409) (lf 69826438291503))) (node (node (node (lf 1187977) (lf 139104933028069) (lf 1187977) (lf 1187977)) (node (lf 15100813471) (lf 3244351) (lf 15100813471) (lf 15100813471)) (node (lf 7084401006900703232156) (lf 9371873825534146887724) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16711885015)) (node (node (lf 113810124955783) (lf 9187586568371679461560) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304812916909) (lf 3342709) (lf 130304812916909) (lf 130304812916909)) (node (lf 96716463925156082222497824) (lf 8264979114614571089974) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 12987084341976316444704)) (node (node (lf 47832447049751) (lf 140204310257855) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 7379472327789397770256) (lf 1482805) (lf 1482805)) (node (lf 1646729) (lf 9372063014101892137072) (lf 1646729) (lf 1646729)) (lf 16712081641)) (node (node (lf 88521223348365) (lf 3293443) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622839) (lf 9150548916650155622428) (lf 16711622839) (lf 16711622839)) (lf 16175079625) (lf 140203773485263)))) (node (node (node (node (lf 155659) (lf 141303419363565) (lf 155659) (lf 155659)) (node (lf 86440483642843358226989070) (lf 3277077) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1126004373065261234) (lf 864777995511398430) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 119311441748167)) (node (node (lf 42333143932933) (lf 113039213253971786519461942) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282355879) (lf 3490127) (lf 12282355879) (lf 12282355879)) (node (lf 34638576082975) (lf 837765193840148526) (lf 34638576082975) (lf 34638576082975)) (lf 1827019)) (node (node (lf 11879456911) (lf 141304224768237) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221903) (lf 3277185) (lf 131403519221903) (lf 131403519221903)) (node (lf 9445602264933327044768) (lf 9371909862027747311674) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 876611)) (node (node (lf 12416376981) (lf 70926889590881) (lf 12416376981) (lf 12416376981)) (node (lf 134702859460757) (lf 9150449830861283524624) (lf 134702859460757) (lf 134702859460757)) (lf 14832738445) (lf 68727060930605))) (node (node (node (lf 9463472261) (lf 7986896947) (lf 9463472261) (lf 9463472261)) (node (lf 122606218043535) (lf 3277089) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 7527055302971760164908) (lf 68723839311901) (lf 68723839311901)) (lf 9076798002144061571270)) (node (node (lf 7527046280383705464964) (lf 9372063017957968232630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1368201) (lf 3228003) (lf 1368201) (lf 1368201)) (node (lf 140200686117051) (lf 9371864819434403758126) (lf 140200686117051) (lf 140200686117051)) (lf 15101304989)) (node (node (lf 14161191059) (lf 9445872513900345000124) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 1080959579020197934) (lf 11879702701) (lf 11879702701)) (node (lf 47834057990151) (lf 8855446067257749012544) (lf 47834057990151) (lf 47834057990151)) (lf 13134604257418583777316)) (node (node (lf 972878685320413320) (lf 141304359002337) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091763) (lf 9371657643955939688476) (lf 105015777091763) (lf 105015777091763)) (lf 14966972615) (lf 8855504637150434525356))) (node (node (node (lf 10134610055) (lf 66528305913909) (lf 10134610055) (lf 10134610055)) (node (lf 53330676293649) (lf 3227955) (lf 53330676293649) (lf 53330676293649)) (node (lf 139100906021037) (lf 7379562415175108132908) (lf 139100906021037) (lf 139100906021037)) (lf 66526963769417)) (node (node (lf 81605370723245044590043142) (lf 136905775554745) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1342130966965370924) (lf 3309935) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 140200551768223) (lf 9372062977818008420398) (lf 140200551768223) (lf 140200551768223)) (lf 14967038111)) (node (node (lf 83418980840616371454885892) (lf 141304358985919) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11289920815357227335731) (lf 8855139796094808195088) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 57730333745223) (lf 9372062994310682837068) (lf 57730333745223) (lf 57730333745223)) (lf 15638257863)) (node (node (lf 1286173) (lf 9482770506747171569856) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 9297942725255005323292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101190345) (lf 110620845065368920025317422))) (node (node (node (lf 1006739467) (lf 9298276040563618513076) (lf 1006739467) (lf 1006739467)) (node (lf 15100813469) (lf 3375425) (lf 15100813469) (lf 15100813469)) (node (lf 9298010295745849426076) (lf 9298167914032467279916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711885001)) (node (node (lf 7600842263877932630150) (lf 17114833147) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 3252619) (lf 130303739076749) (lf 130303739076749)) (node (lf 96718788228421268019740704) (lf 9371810780636921724982) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15101305049)) (node (node (lf 10256777044238822162438) (lf 9445881521099733975230) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 64324987412501) (lf 7895981161854204739600) (lf 64324987412501) (lf 64324987412501)) (node (lf 15772262603) (lf 1212436) (lf 15772262603) (lf 15772262603)) (lf 1925227)) (node (node (lf 121508719763613) (lf 3178765) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581241) (lf 6862963501421172195358) (lf 1581241) (lf 1581241)) (lf 1080987069697327304) (lf 140203773452463)))) (node (node (node (node (lf 1138821) (lf 17248952559) (lf 1138821) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 3211543) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (lf 135804653084887)) (node (node (lf 81000834017446539126980612) (lf 140204444672243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 466983) (lf 3293529) (lf 466983) (lf 466983)) (node (lf 69823216672815) (lf 9150422825756193669166) (lf 69823216672815) (lf 69823216672815)) (lf 2056403)) (node (node (lf 11879456909) (lf 139105067180221) (lf 11879456909) (lf 11879456909)) (node (lf 131404458745999) (lf 774698305241579536) (lf 131404458745999) (lf 131404458745999)) (node (lf 15369609417) (lf 9372080998813587701818) (lf 15369609417) (lf 15369609417)) (lf 1925349)) (node (node (lf 14563942551) (lf 70926889394241) (lf 14563942551) (lf 14563942551)) (node (lf 9002857885867424759956) (lf 8265069165716397735952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 61028197556295) (lf 110016824881924623630630956))) (node (node (node (lf 11074183301) (lf 16846332147) (lf 11074183301) (lf 11074183301)) (node (lf 8191075032088930599054) (lf 3375401) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919687708) (lf 6715425585324827770924) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 9076798002144061472918)) (node (node (lf 1171471) (lf 2039929) (lf 1171471) (lf 1171471)) (node (lf 1351817) (lf 3539301) (lf 1351817) (lf 1351817)) (node (lf 106115691307167) (lf 9150512897748741242926) (lf 106115691307167) (lf 106115691307167)) (lf 1135030266232406172)) (node (node (lf 12013756563) (lf 2089087) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 864793393975787578) (lf 12953460909) (lf 12953460909)) (node (lf 98531217821732469624815622) (lf 9150666030031676768320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941733)) (node (node (lf 2080595979) (lf 141304358969537) (lf 2080595979) (lf 2080595979)) (node (lf 135802102669463) (lf 7084324429206577840156) (lf 135802102669463) (lf 135802102669463)) (lf 14966972559) (lf 1957999))) (node (node (node (lf 13355901063) (lf 112434676557187077582389300) (lf 13355901063) (lf 13355901063)) (node (lf 87046201075363972919820304) (lf 3391797) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139101174472885) (lf 7896071249239915102252) (lf 139101174472885) (lf 139101174472885)) (lf 12691900403601495457864)) (node (node (lf 96216999387271) (lf 136905775456473) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 3457393) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751483038) (lf 9298023803242437673012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9371954918370892693662)) (node (node (lf 10537312389) (lf 141304358887647) (lf 10537312389) (lf 10537312389)) (node (lf 102816619602099) (lf 7526983229984559317008) (lf 102816619602099) (lf 102816619602099)) (node (lf 12101532535098123534344) (lf 1144031961552699476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16577781959)) (node (node (lf 33537319477261) (lf 3162371) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653868811560468630) (lf 7896017197248293535772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101190289) (lf 140203907735787))) (node (node (node (lf 10403029131) (lf 1135043461982748852) (lf 10403029131) (lf 10403029131)) (node (lf 15101075617) (lf 3547567) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244527) (lf 9298276000423524368428) (lf 35738356244527) (lf 35738356244527)) (lf 761883)) (node (node (lf 1187857) (lf 17114816755) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 3424633) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 141300197744829) (lf 9371954895824997842998) (lf 141300197744829) (lf 141300197744829)) (lf 15101272225)) (node (node (lf 12282159251) (lf 2105473) (lf 12282159251) (lf 12282159251)) (node (lf 101716973740181) (lf 9297933711458680799248) (lf 101716973740181) (lf 101716973740181)) (node (lf 1679437) (lf 1540156) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 121508719730829) (lf 3293453) (lf 121508719730829) (lf 121508719730829)) (node (lf 34638710399027) (lf 9297933719155262193694) (lf 34638710399027) (lf 34638710399027)) (lf 1080987069697294480) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204359) (lf 17248952557) (lf 1204359) (lf 1204359)) (node (lf 88521357582479) (lf 3326231) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 8855446048566051340318) (lf 33539064504365) (lf 33539064504365)) (lf 135804250415255)) (node (node (lf 95117487743115) (lf 140204444672183) (lf 95117487743115) (lf 95117487743115)) (node (lf 860209) (lf 3375457) (lf 860209) (lf 860209)) (node (lf 96114251527134608856891438) (lf 7600923345159537033262) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 2056347)) (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 810742501865848876) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13691846788) (lf 9150512907644345892928) (lf 13691846788) (lf 13691846788)) (lf 1990887)) (node (node (lf 12416458901) (lf 70926084087873) (lf 12416458901) (lf 12416458901)) (node (lf 34638441930803) (lf 9150593946049359642640) (lf 34638441930803) (lf 34638441930803)) (lf 61028197523471) (lf 139104396091627))) (node (node (node (lf 4764803079) (lf 16577880275) (lf 4764803079) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 3195179) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 7084369473998944649260) (lf 106115557187765) (lf 106115557187765)) (lf 48934106603593)) (node (node (lf 43433863553039) (lf 70926621122649) (lf 43433863553039) (lf 43433863553039)) (node (lf 1908913) (lf 3260781) (lf 1908913) (lf 1908913)) (node (lf 105015911309471) (lf 9371909855430677545006) (lf 105015911309471) (lf 105015911309471)) (lf 6510338079)) (node (node (lf 29139004465171) (lf 69827243729007) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 1144016570873266234) (lf 16174817457) (lf 16174817457)) (node (lf 118210990497927) (lf 9372062987713613070400) (lf 118210990497927) (lf 118210990497927)) (lf 1876133)) (node (node (lf 10537361547) (lf 141304224751809) (lf 10537361547) (lf 10537361547)) (node (lf 100617327796375) (lf 7895981168451274506268) (lf 100617327796375) (lf 100617327796375)) (lf 131406606491847) (lf 69826572574767))) (node (node (node (lf 1122439) (lf 112434676557187076642734132) (lf 1122439) (lf 1122439)) (node (lf 106113677910173) (lf 3277117) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 9298023798844391161900) (lf 103915996946589) (lf 103915996946589)) (lf 136904298930391)) (node (node (lf 96217938911371) (lf 136905641238745) (lf 96217938911371) (lf 96217938911371)) (node (lf 7315365933) (lf 3195253) (lf 7315365933) (lf 7315365933)) (node (lf 35738356260897) (lf 8855401024664405458996) (lf 35738356260897) (lf 35738356260897)) (lf 12986944728738600517664)) (node (node (lf 1237015) (lf 140204578889919) (lf 1237015) (lf 1237015)) (node (lf 8929061901273753084066) (lf 6641602564839673528336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15638012103) (lf 9150666047623862812768) (lf 15638012103) (lf 15638012103)) (lf 7584161865)) (node (node (lf 103914654638235) (lf 3227907) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 8855301932278463594524) (lf 8120705081) (lf 8120705081)) (lf 13758963857) (lf 132507192058031))) (node (node (node (lf 909811796654784651) (lf 69827109511223) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1466531) (lf 3260743) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 7600878309163263246382) (lf 35738356211743) (lf 35738356211743)) (lf 1007643)) (node (node (lf 79724190736521) (lf 9372081034555501134010) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 3416479) (lf 1433647) (lf 1433647)) (node (lf 141300197744801) (lf 8265006138411358617658) (lf 141300197744801) (lf 141300197744801)) (lf 843877)) (node (node (lf 14429708439) (lf 70927023841345) (lf 14429708439) (lf 14429708439)) (node (lf 134702859460787) (lf 8264925050528321617936) (lf 134702859460787) (lf 134702859460787)) (node (lf 15906480331) (lf 1933420) (lf 15906480331) (lf 15906480331)) (lf 16040943819)) (node (node (lf 8117414157133615939724) (lf 3244303) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559987) (lf 783713202218582046) (lf 105016045559987) (lf 105016045559987)) (lf 14430134419) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p530008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4046b64f1792123c5616f879c9e271ff42e587f49c871b6c32c4dc19e22360c6da873b1b82224c414882f116e390c6ba4f11905622ec4454f0f8132386e70d8a149c7320ac71c4f0d800205ba747c7990f361cac39689011212360c6bb88351d1d03ce2dc881701e53c2e3ba82d081e71d443fd40f181e2007407949f7953a27da784c20902d53c1e3ba82dd05a13c1651e8f0395f62ae2780ceaf01912a5e00187f30ff61dbc17f82d08abb157428f49e993d22a5a77fc7370a493bf61d283fd1cde05ba50eca1d153a2bca77dcd83116e21da753c7570c363a9a4e8c9d11b0d274e4e98d869d373a6c53e4ef98e56376a77bc0750202079c0564ef59c062ab2779cafb14f104ae097812b0d4137b613f8dec9de328645778a669ddf3bac0b74eed80521c6c2924811902235fa775ce0f143523364668d7c9dd328fc57e8a169dcf1cac2924ee59d2a1c5475f49fb95f627ea771c8bb1056195c5488a9313b227745748adf11161bfc42d4ee19276361a76fc65714f23b7657d8a9092b325646bc4edb9b9a3b6639b8d7e9d7b157430e854880af015c75e4ed795021c4c4f48ab29dab1c542924ed39aee0df46ba4191832235f2768c73b0a4918b63168d7a9d8f1c6441e883f1d8d3b3e2c080790ae93b364ff8ecb95de29f2764c7170efa1dfc763ce7f0d413b164458e9d0fa93b0e3b888010fa1280e5018a9d159d3b06102816a9d7f16542cf8d7b1d7b156c2a34ebb86d6215a75cc8411ae93ade39687990f2a0b5c48084709cbb09fc0968e5c9d2720a44168e929d67000c7594eb587ea0b52759c77505a93ac61de88b49cf716542cf8e951af61c5473d4eaf93fe3ab65778a189d572bd40b78a1f93da287a749ce931b053aa645a8d848b7716ec6bd4ea78aba1522752c7330e7e0b1a751c4dd08693a8650a8e9f95f62b7274ecaed1d372bbc5644e9994a639840b74e97825e180274ac59f1af616242ad85209d271cec3944e919202241423584f71b0d3a3e1c788749d1b35d4745c12d06fa0ffc1b14e898aee1e52743c12d070a0572727c7511c9d3a16704879a9d071dcc3894e818c42189c3504e7f8b1e149273ec00305ae0bc416987731afd39ee2ad85429cf324244d14e77905639d639689dd155a1c4a739c7190a4939c608a8589015939be1aa8e6d942e39ae57e8a4c9cd339840b44e678c0a182c3068e659afa35ec2ae85429cc704b413f837d07fe0d72730c9e91439397e6c2875112ca22d439187fc9cbb21041b24e5b93de396657d8a3c9caf0c146164e539ca6291272ac3fb1c25394e0658e5193d2280a727c9650ff93936091836907ee0d4a725c3011c95368e0908da29c9701cc0684e4987ee0d3a723c1210c1205ba722c7030dfe181c44a4e43870a21ca71bc70307ee38da720c021003e0e741d683611082361271fc3ad02e538f651f8e3b95fa27f271cc8bb112138de0938e069c6b0b5c1684e339af6015c6b84e239c4635c2718c72310d938be70282d09c5b2bf451f4e2b90820d82714c70307ea0ffc6ba836f06a5389e381815187f60d4a0a5c151000a052a27fc4ff1ae5234e4698d849c4b1ddc40787ac9c47013c6b64e2186de053270fc9ed13d5387653c8e1b95f627ba70cc0150a45385e4cc899f1a3d38561ae8d749c270b741694e0d9c1a3602708caf11c1f2b3453f44d989b235e2706c777101e1fe2705c86d1b05015602a8d708df31be46b94e098aee14920d0c1a11add37e60938df89c0f0e941aa4e05947e380e57e8a7a8b2316446b54e0186f20e0c1634dff9172222a61bc54d0a4530a6016801297db30a461b8bed090610fc61f4dfd8e020b5c17882d300e235aa6fdc4e1120e10d26fcc3a51bef0ff41aa4df5802a158c2c385209be715342ca86050a5235ec029854493f327b44fc4df18ea216e440887f6903f1cd440f89190f5937be0e981489bdb04b40144deb85c6026a6f4c81f1afd379e42087289bcb24043ce458d8b1a207c2fa4de3906a1cd43944de18012003c0b94dbb8c0a182c6dd85449bbf075c093802d06d2051a6eec9e1143205b60b6800b02e1376e3ba87129bb300d401c8d6b03a635ba447c88f0e12224a6ebc0391bab147c29186b10e6e24ca6e9c9010c06215442c872d06e2247e6bf891f1aed374639d80390a45373e02185349b9b180c6e5c5251b9300e46b74dc78a9a156c2b18d7b1afa144c3a480430c0e14da6e2c0530b861d4c2a34dc38e821d143a48d811af6170c02985469b831cec01c85231b6a22546dfc60d0c1636f66bd8dbb8aba35f26dcc6ff0e0e1e726dbc7030e1a1e726dac39d075635d413f883b1b670e1409683609b63052442781469b5f144c2984dad877604cc0c54dab90aa215c30183671ade00e40ae4da9905622ec305888e9b4f1dd418183f905ba0b3a6d2c11f026635c402282091b4718240b54da1820a17d26cfc035019e02b26cec36b06e235d46b7827f025a00cc0144d9b8eea0c0c3ea4d99807a1d5c2ad85470a9216cc3168d6d008235c229ac5130a69365e02985b301dd36563b88acb157e1e5c37f87ca9b27137c10584a29b23013c086821f01d9363e1fa83f71aea0f0c09983649b1b0c0c1fc82ce9b170b8c0ec8098813b1c5c01c85230bbe149204cc09900060272067c0f7020a04546b68d73060e082c066c0cd0012033a6c4c1051ad5) (q (ReplayFast.packedGroup 6 0xef46ba43ff9aee35d41ff8d789da73b4c6b74edd9dba35ba6d2cda51ae936b66bc8d711b5a35d23fbc7f71b011eae3d58d7e8f631ec46bf47af8f5e35fa6d0cd6d1b4235aa3d0c7a11afd163e2c78d6a8b0f161c6bf45939ad6164c6bf458b8b1635fa2bfc57f1afd02a60548d6a8f4f1e9c6bf47a58f4a35fa2c1cd7f0b0635aa2c8c5911afd16262c48d6a85fb1e0c040841705f90bee3c18081082e0bea17cc0810f06105c17c497392ee1edc43c847312e51cee39d8d829beb35f46fa8d7e9be335fc6b68d851be236026c7cd851b1e35c21b1c83b003600641fa83f906c60dfc6bb50018e8a3ffe4a08d9a9ffb04840b48fe1029104164a081051ada0c1c3a4859f0faa280c0674f6f82423dba7fdc28f06353fe60908f269fef16542d88d7b0e92183429c4fe98ffe1bd47f485ef0b2a033a7fac74512821f321dcc3b9075e0b1a7f9c017002a0b4c167807305fe03ae0758d6c87670ecc1e082c69fe32bec5044fef9d3e2172509c123105a0dbc1a8461b8c3636124f6c9ed14253fb61b3836f06c10f0e6b883c31ae93526302818b831635c2636c987130235243c88c6c9397272c6c34feb9afa3fa63ff88010bf21bd46c34fe792163f3a343c6830d0e17127f2c9d91411102e6ba840b1af13f8e090814902de3f8678e8a089fbf006c00c839d07560d861b08d749fbb01040908fdb840e05aa7ecc3b31ae93f5e09080450c1a3c22795cf2b1b0911c62388d769fab05f413c4f178ee63c5a13fc39d04fd3f4e271820904a903b60228017002a167c2948d6d02d608140764fd18ee220043ca4fcf905a048c1b7885d1d3e0d4a7e6c82d02460dbc42e8fcb80262b7457d89d6915b22b46c244af895e35e2455c8ab1b093f263b8880112121e5a458c8b11b093f1e3b982ce9f8b0d8c6ba4fc38e8a376a6e7c7471b9d152e2a58d7a9f83010c03980129f7f20bc38947f39b021fcc6c344c3898635e26e7c59f1b9d3ef649c87d4895712ac6bc4fbb87620efc1634eff8e8a1f52237c46f1aed257e6c2895f1af11ed6090804100251cde01a87370a410bc601a8efe840735dc1788d6a83f3080c34581f88f631ed438b87b089db006401180aa89d713ac14d84ec9f730d5c1e640e581ca037c0144fb7873a0e9476e827e9f6718247d98d7a809f013c03a802886bb0eec1ae48b38e3a1c8c45548af915e1c7c45947f3902e1fca7dac5b30a8d3ece302860b0a961d5e3ab8d849c57144c2ca85310a661d1c02185b99b0216e46b6427f874a0eb46ba8d8504fe38aa7d8c18d031e141a7d7c6890d0625c43a8896e975f20ec4374bab9f5e2eac5e88483175d2eae242848717553ebe5f18bc909362eb27d6c57d0b5a15d27d5c1c7097e10427d4c3bd06bd3e9e15c82bf05e93e960c28fa387ca06aa7d0c27f026e07041b14f639aea3d8c1b04f9f9f3a359c4c58d5e9f3b26744c28d60996b08140788d6d17362e040628b98973702f405d8cb4970708140788d6d1f3a2e6c0628b829f3b02ec05e8cb69f372c0c51140b3816635aa7ccc4351497292c57d8a589f2f00f40228d7b0eae186c2d9854a9e4f01047934f939af21fcc3fc874b1f253e56102822d044235b46b9806f01f203227c9c7f30eaa0c341634f918ac637427c7c7011da301c4169403980723b42770c7030dfe22dc46d8ee111193e3649d8f8b874e22327c4c613107218027c3c3370a2112b62568d789be737cc6b64f85867a1442718ce310f553e0e09b81390d4121b6436887507da23a27c0c27f10761ca27bfc0cb13bb27f44ee8a3f05a129564f68a549efb181445b86589ef70fec1aa4a9395fa2a4a7bcc54d1ba13dde39d887489ef13dc6bc495992b23602080c1011ad93a661b38e9906a13dd655e8ae195de2b827a1c9ed1409280652882e11e8527964f28a009e8f3d1c1aa45818b0235aa7b9cd6b1ada01d40554f718c0a05ba4f0ca1904a627845164f6f841205a27b6c20502d13dae3f98d809d3f3a7c5254f6985a63d9e4f68a469ecb1cd4492838f10dd04b641d8385025a09fc6d98f6389820d8a7b0cd791aea35dc1fb840f16613d7e51f8afd158d3d76358886c9eb7232441a838f123a21ba7acc27f1ae93c867908d749eaf127c7aaca3f15fa29923a9c7531b0107860f08d6a9cc720e443a48e5873a0eb41d588e19af2398c6ba42c391c20b0c4724f3d8806245c79e4f5384fe36ca781c0ed1ad93b760968d749d1709fc41d8e8a942b3b7450a4eb19e062aaa4ecc9d9149521064208eb0843b08746b94f5195de293a7a7c3fb059907c60f88d6a9e9b28047a5cacd14d13d263b982df05a52afe4f28abe9e8f3d041694f459cd62baa7a1c2d3148727945214f41949e2bbc5204f3f8e5a2ae456e8db710ad3cf641e877911fd17062e08d6c9e770b841684e138eea384a791c8411e45170602987570c4e17042a541e983d235ca6f3c27f1bcd3ce61fd82d29e6f0fd41694f358ee63cce17082d29e6335d41de8e629e4b3c9442b4e81906a232439a891910d922d64208757077a397445a840908163a02797c38f123a21c2796c7190a450df613f812d10820df41b04f2b906a23244564f29841a05aa793c20702d13c96326885c9e4704b413f837d06c6101420386a09e4301d40298dec820301d408080530b8603b278fc20d02d13c7657d8a149e37014c2e1854a9e33) (ReplayFast.packedGroup 6 0x11746bb427784ee35ca138c2711ae513d66bb8d7309ea35e2280cd870a0235da221c4431aed12de25b8d78936326c46c349c5938a361a4dfc9bf1b0d12e625c8d7884f309e46b949c39386361a4eac9d51b0d25466c38d8112a23612490cd87124235da4d9c9b31b0d1be66c386f91af926ee4dd8d868a0b361c6b985051aed208e4118d869037361c40d8d7e9193361c6c288c91b0524666c38d7f1232360a46dcd871afa236c6c1491b9b0e246c6c148d19b0e23446c249559af2361c4aa8d8491a7361c4698d7c901f361c6c0880f1afd13fe6c384ff1af113de6c384f71aed247e48f8d868b1b35fc6b5858d1b0d37a66f48d86902f361c40b8d808deb361c37a8d7c89a313446bc4bed97da35da07ac0f51ad9185e6c286171af9189e6bd86271b09254e6c389531b09255e6c389571b01258e6c089631b0918a66bd86291ae118666be86191ae108c66bc82311ae1088e6b982231ae108be6b8822f1ad918ae6b8862b1b0925a66c089691af1259e6bc89671b0908ce6bc82331ad9256e6bc895b1b0d1bb63768d72844f35cc1138d6c8c2b35ec30a8d7c8b6b16d46c046eb8dd6361a374c6e91af918d60af88790c76149c31a493592ee211c20b8783126924c64bb8783082e24c2499c783082e211c49940d981b235b206ac0d51ad9035e06b8d6c84c7098c6b9427384e635ca13ac2751ae5047605b808104820472083cd73020e35b208cc1191ae5027e04f8d6a822b35cc08a8d6a9b1336246b64111822235aa084c1091ad9135626a8d7889b7136c6bc41ff8102105c12081fe8823105c2398410882b11cc1a28414881b0d1423984170819080609e8081082e08020fec417027a09040fe47818f061edc3c047ed8fda36023f0c7e11b011f763ee8d808b7b36042de8d6c8b7716ec6c047f18fe23602074c0e91ad91f963f28d808b7f36042df8d7a8b8b149c3db80b70b89039e0738d6c81b7036c6b640e181c235b206ec0dd1ad915062a08d7a8a7714ec6bd45b19af616c46c045c39af636042e18d6c8b5b16b46b645a98b5235ea2d9cd7b0b6635b22d7c5af1af516de2db8d6c81df03bc6b6436586ca35d21afc35f1ae9135e26b8d789c1b361c7068d7e8feb1fd46c047f98ff236023fec7fd1b011fee3fd8d8081e303c46b640cf819e35aa457c8af1b0906466b881911add15262a48d7a915322a46c248999132361244fc89f1b090ede6c283b71ae10f4643c815f068a11cc1e844cd899a35e27eccfd91b090f3e43c8473068a0f3a1e9c87902be0d141e943d782be11cc43c834507ad0d5e1ab8d74895312a46bc44c1898235e21d7cd79075e35d21dacd85076a35e21ddcd791ae20eec6ba44bf897e35e21e0cd85078235d21e3cd85078e35e2264c4c91af112f625e8d788997132c6bc417782ee35c2258c4b11af127364e68d869ba7374c6c34dc59af636046e28d6c81ff35b407f8d6a844b35e46b982251ad90c5e6bc8d81062e35b2028c0511ad901260248d6c80a735b40298d7a8a8b15146bd43d588e621e40af83d4835b057c31d824103590f360af8473068a0f321c9c345082e04f41c94399827a211c1a28398834b09040af813d034906be120863b027a06ba0d4c15f048218ec09e81a88357057c09e863b03550e5e1a28417108e04f41cb42f38102105c17944fd9b0e13f46bc4825904a361a27dcd7309f635e2281cd770a0635ca187cd81061e35b2085cd73021635b2279cd7709e635e2186cd79061a360240cc8191b0120864108d7e822735cc0898d6a8237046c6b9410f821e35b2081cd6b020635b208bc1171ad50c2e6bc830b1ad9367e6cf8d6a939f273c6c3486f90de360a43ac8751b0521de43b8d8290e321c46c14e259b0e36047128d7e88db11b46bb446b88d635da234c4691aed1eb63d68d7e8f671ecc6bf47a98f5235fa053c0a71ad50b966bb82e51ad50bb66bb82ed1afd0b9e6bf82e71aed0ba66bf82e91ad50bae6bb82eb1ad50bbe6b582ef1afd080e1018d7e85eb1e0c20b82f490cb21946c1437b9aea0dec6bb43819aea0e046b743859aea35bc1c28d8286ff35dc6c1837f1ae938066c18e011ae90dde6b783771ae90e561a28847082e0e52225c44b1aed11862308d7688c7118c6bb445588aa35da1cdc417027a211c1cd4449889235da1c7cd831aee0e3c6b7445f88be35da1c3cd6f070e35da1c5cd77071635ba229c4531aed111e2238d7682b305646b7415582aa35ba1acc3591ae9067e6b7819f1ae5097612e8d7284df09bc6b9426d84da35ca10ec21d1af1079e6b98d6f03ce35aa0c6cd711ade06346b94f199ae63c646b5426b84d635ca0f5cd771ad607ac6b941e99aee07a46b741a19ae606846be46f38de635ca37dcd870df635ca37bcd730dee35f2086cd73021a35b26c8cd731ae236446b648e78c76211c43c88e68a87150c6bd4dd79ade105c4238dd69ba335bc6e88d829bab105c4238dd48ce319c46be474d8e9a36123a8cd810ea236123acc7591b091d5e3ab8d7a8e9f1d3c6bd47538ea635ea3aac7551b0136666c28d991af520d66c188351b090f0e1e18d849d733ae46c249659b0a35e44b28d808c3f35c46c2861f1af918b66b8862d1b090f266b88d7907923612466cd83119a361230dcd7b0c3635f2202cd77080a35d21bacd7706ea35d21d8cd71076235d21decd851af2))) (q (ReplayFast.packedGroup 6 0x15e6b880571af5099e1338d7284c309846b942219ae635e41108d70845b35c46bc822d1ad9061e0c38d70843f35cc6b8821f1ad91bf64bb82410c761bf24b7c97710f211cc4b742398482057c2398238847f057c23980b7047d08de120815f016e08da11ec24102be11cc05b823c8de31bc46c346ef8dde35f24d7c9b91b0d25d64d78d8692db25dc3db847310f225b24b8c7b708e621e44ba496b92ee1edc239897092c325dc3db887912d5131e2638d78845335c41148d6c845735e41158d6c843335cc10c8d70843735cc10d8d6c929f361c4a78d78929736144a58d86929b361c4a68d8092bb36044ae8d8491d736044b08d7880ef01dc6b5407d80fa35b203dc07b1ad901e603c8d6a880f35dc2038d74881335e42048d74880335e42008d76880735e42018d768fc71f8c6c047ef8fde3602267c4cf1af113162628d7881bf037c6b640e381c635b2069c0d31ad918966c286251ae1229e4538d848c2335f43088d84914b22946c2489d913a361231cc52710f2057c31c465f8cbe35f2330c6611af9197632e8d7c8c4735c43118d7a8c2735f43098d7082ff05fc6b8462f8c76149c43c862e8c6721e431d815f0c6518c60af863b0a4e18c2307cd7b0c1e35f231bc63b0a4e057c43c86368c4335ec3108d8489a7134c6bc48478c76211c4bb88ea91c725dc43c884711c523a64bb88790c7623a24dac9b51b0d26f64de8d86938f271c6c348a191423612451c8a31b09226e44d8d84858718ec423887912ee0b0a333c6671af9225e44b8d848cd319a46be46638cc635f24e0cd751ade36cc6c14837906e360a41cc8391b0521a64348d8290c7218c6c148d59b0a23546c343899aee0e246c143799b060de46ba48dd9b0623746c348cf9b0a233c6c1438d9b060e346bb43919b060e446b743839aea0e0c6c14037806e35ba18dc4730f6e0c6a18cc473016e0c62190c7b7016e11cc190431d8f6e02dc18e431f8f6e11cc05b831e83c307846b741e39ade078c6bb41f39ade07cc6b541df9aee077c6b9444d889a35da0f7cd7703de35ca0f6cd7303da35aa0fbcd7703ee35aa0facd6f03ea35da0f2cd7703ca35aa0abc1571add02860508d6a935726ac6c349ad9382361a497c9ad1b0d24466bb89111b0d243e6c3890f1afd24a64bb8847082e24ba48acd77122a360a486cd87121a360a489cd83122635fa491cd7f1246360a430c8611b0511462288d76923b35dc6c3891d1b05249e6c189271aed24966bb89291afd11962328d76922f35dc6bf89251b0521ce6bb89171afd113e2278d76816b02d46b540b1816235aa055c0ab1ad502be0578d6a903f360c6c3881f1afd04e609c8d74826f04dc6ba412f825e35ba0bcc1791ae105d60ba8d70831306246b84135826a35c2098c1311ae104a66b881291add04ce6b881331ae9119e2338d76847721cc6c1415d82ba35ba11ac241016e11cc11d41fb8482057c05b84730469020609e8081048207ea0fcc13d0102105c12081f882fb05f46b84185830a35c2335c66b1af919b63368d7c832b35c40ca8d72831f35bc0c78d70833735c40cd8d7c830306046b84183830635c20cbcd731ae2065c6be466f8cde35f2332c6651af9056e0ad8d6e82f705ec6b8415382a635ba0d3c15f027a090431d81a6877f35c41df8d74878b35e41e28d70879736141e58d70862b360418a8d6c862735e41898d8091af35f446b8d8491b3361c46c8d8291bf35f446f8d829197360c4658d84833b35bc0ce8d72832735cc0c98d70805f00bc6b541a39ade068c6be41999ae206646be404b809635c22afc55f1af515a62b48d7c9bc735fc6c18de31b0920fe41f8d84907b20f46c24843908635d2422c8451ae920ee6c1883b1ae90d6e1ad8d748fb71f6c6c0480d9b0220346bf479f8f3e35fa3d1c7a31afd209e4bb87b70f06209a40ec81d1afd205640a8d8090cf219c6c1486b90d6360a398c7311b051cf639e8d828e6b360c39a8d7e8e731ce46bf40ad815a35aa0f8cd6f03e235da6cecd9d1ad5028e0518d6a806735bc0198d6a814b02946b54035806a35aa03acd6d00ea35aa3a5c74b1b011f7e3ef8d80902736044098d7e92b325646c345ab8b5636023ecc7d91b011f5e3eb8d80902320446c0453d8a7a35ea29fc53f1af51d6e3ad8d7a8c3b35ec6b8861d1af915862b08d7a80b301646bd404d809a35ea2a3c5471af50c8e23980b70f6e0c8a209c345082e104a207c345082e11cc207407f810202dc03f4dc39b8635b2714cd791c5235da188cd79062235b2720ce411ae936d66b78db51b0504ee0af8345027a04ea2b1c5631af9365e6bd8d971ad936ee6dd8d7a85ef02043c182f6925725dc3c18847125524b64bb8417108e1e0c49647eb8fd636023f4c7e91b011f9e3f38d808eff1dfc6c0477b8ef635fa3bcc7791afd1df63be8d80813b02746b747779b021ddc6bf4dfd9aee37f46bf455b8ab635ea288c977082e090428844b3896635e222cc4591aed116e22d8d76888311046bb450f92ee0904239850e939327246c3445788ae35da21fc43f1aed12ee25d8d788a1325dc23984170a11097e12f8d7284cb09946b9426984d235ca25ac4b51af113e66bc84f91b0d13c66bb84f11af126de4db8d86888b11146bb4507848211cc20b85068a1725dc1208473082e142a286c97708e6105c120850c88bb) (q (ReplayFast.packedGroup 6 0x31642e88c4f18ba193c2e58c510d4a17645b2805d0b2a181480d901d1432186c45c817094333174460901b0c0a165459287471432406280ecc5d0ec231643278b25126e1af44c1898f0dba2ae45508afb15f229e454285570e8e406280dc5d518b21744627864f0c3e061445c8171202f21fc61f4a198e8e23042ea87ff0b2a29e453e8afb15de2ae4564898f126e1dd43e5498f98ba31643ff8c61130637a44e787710e5a24043cb48c18ba2313c62e87610baa316432785cb18a21a942ec8b6500ba1ffc2ca8b25202e1b2c4c78de90ee223040b8887b8d7a1b74550879395f22a142ac41718e8a37a43b886050ba2313c3b085d518b2193c2e58c510d4a17645b2805d0ffe16545928c610f9624bc5648c5f15de1e4c53e8a19155e1c4c43d8c3f030a40642ab85b3150a010457c8aa10dce091c0b85019808a14e2460c6050c36187c46080450e8e2bdc29c8af914fa2a8457786dd15921af43e5498f8c0a2c945918983131e318462f88ef12c2186c30f88a7008a1d1c29c8a7d15de2b243e5876f0ee2378a80bc5d518b217446278c5d0c9e19c280ac0350a3d1a3634686930275404e4f88afd145540460d0814518a905561f981790bfe06ac31981551192214c61c500f90720a8a806c035009d402e00a801d0155402638f8e0aa00f37242914fa19f423162802ced90a45271e4e3900398aa193462e4ffb90ca1ca27fbcf9518b13fa64c187e118c13f5662b85290a893eee6278c531b02315a404c6671012314c391871f1f762edc121824b17e22d94367817f046e179406c8c5b185a1f043fb4fbb8e321acc7dd480998ba1b642e585cd0d96316c5b289990496091c4ea8bb717e21ac40dd85fd8b92172c40487190b8e313c62d875f0b9a2d9462c856d0d4217f441f8c5518ae361c1258bb71f7716242918fb98102055a6c3c6b90c921a8c36f8197154218346c3480998b6316447888f718be264c4e842a3906e1a8214dc29b0546202a403c6350c622524367820d17e10a7e403829f10113ede711805107a93ed60948033009d3ec64ed80129f5b3eb44b8823f12de16e47d7c8170bed3eb659184cd098e30fc1d583648ff71fec0094fab918a2a847d4caf915ed1fee70189da8ff31fec38e87f89f4f316c6288c5f1f4b1e343d8427584ea31747d28c570c8231527d2c53f1f2f313c3268c5484eb3e5c0298e33009a007400a83f3035a099c13a826f17e22d940558bb7017a022c62985c918a13e5e62c8f971f47315c7d0c63d18a93e5e62c853f189e3e563248c549f27316c38e871512aa226c4008c5d0f5e26646c2c5c918b11d8e3ad87570ea616547c98d8516ca17ac2f68c590ec6317c49788ef12da258436a86cd17e2315c2a280c51c6630b40b384cb187d3e4e3a9875b0eae318449c87c9104a0c7461647638d4e24043a985a10eb61d8c38e87151b0a2d942f283410bd61ecc4138c4f1366317432787611f0b1b745508d8795f22a142a94d85817e02f46168bf1066a0c842674d838382114435a81fc9b0314a42a14d7d906a22aa6bac54d1ae715dc6b5ced90a391ede19d833713a90d8e6c183631ae904160828d6a876736141d98d7488e71edc2398ffa9ae335cc7ea8d709af33fdc6c046879b0e35f47f48d6a877335e41dc8d748a4f35d47dd8d70816f149c3db80b70d0d3d8e7d08d7486bb35e46b8835d1ae935be7db8d6e82bf057c2398fb892ef3d8c6bc44179b0a35e47d48d74848325dc20b82411f0922ce4598d849adb3eb46b64f899b0635f47c48d709f2335f46b78f911b0500e66c180391add38c64bb84731f5d35fe6c18e311afd0bc66bf82f11ad518ee6b88f951af104f60af813d0c763e8a7c3c4171f553e0e4bb8241082e3e1a39bcd6b0e6e35fa3c1c783082e3e9a7c0cd71082e11cc7d88d6e9ef335f46b68f971b0903960728d6c809f35c46b6804f1ad535ee6b68fb51af52ebe6c18baf1ae913b62768d6a9eef18ec09e8fa49dc335f47708d829ecb3e4c6c04dc19b8235ba747cd851d1e35ba795cd751f02360a6f3cd751bce3612095c12b1add35de6c18f2b1b0d23966bb88e51add22d66ba8d791af6361445a8d6e9e4735bc6c28d751e4635da7a9cd751ade3d4c6c14f319aee35bc6bc8f311b090df66b78d751b0a0df46bb4e8b9ade35dc6ba8d831d1635e2789cf131b0103ce6c38d851b0203cc6b64f219ada35bc6b58f211af53c6e6c08d7b1e3635b2080cd811ad635ec0808d728b8336142e08d7a90f33ddc6c1486d90f225dc6c1863b10d93cf66bc8d7f1aee3cf46c2412d9aea35bc6c1812d1af13d867c18d749ebb3d746c14e639cc6360a420cd851af221046ba4f2f9ade35dc6c38f2f1b053d6e6b78d771b063d946bf4e819b0a360c6c38e811afd3bde6bb8d831b0a35bc7ad8d86868b11cc20b83451ec13b966b78f791b053a5e74b8d6e8abb35f42ae8d7a9d7b35c46be8ebd1af53b3e7678d6a9cf739ec6b54e7f9cfe35aa72fcd791cbe360272ecd6f1aea39746c24ec99dca35aa763cd851d8e35aa75bcd811d9235aa6f6cd6f1bda35d274ace951ad52a5e54b8d809ce335cc7388d6a9d4f35cc6b78d6b1dee35b2748cd7d1b0a3a9c6bd4e4f9af236147278d809d1b3adc6bb4e879af23a446bb4e7d9b0635d47438d6e9b6735dc6b78e8d1af123866bb88e11add26e66b58e7d1aed) (ReplayFast.packedGroup 6 0xb0c495875111e63daa28dc5570cbe1ab44348c550a3630e22fec0fd04ea17ee3a985468aaf313c07e8c5318ae3eec29487528a37313c31f8c570d861bf41378bb7028a37420d8c0fd0ffe314c63087bd02e225ec62f898118ba06c44348c550a3a30e433483f30ace00e40a28bb7042f06bc13741b181fa1ffc6298c610f7a05c44bd8c5f0d5a260462e851d0cd20b0c3a88f6b11e624ac3bb41718e2a1c5c7b540fd81fa316c0b88c55036231844c38c590b92175c2e78c5116ca313c28e851f1aea1cec6e480351002180c2dc80f90ded06c628d817101fa316c36888ef0362085c62c89990aae31741f3889f12c225bc47185b90fe213343b58765185a2fc428e80bb0b9a2d9228dc17101fa316c62f8fa7132636120d8cc3f0da231540b880fd18b623bc10b8c59133231742ab851b12d625bc2dc87f1113a30b462b8489092a18f46218bf1038e06c411f81968a3719cc0b880fd18b623bc10b8c59133231742fe87650a361ed4358892b0f49146e28d85fa8f6b31440b880fd18b6313c6ba880112ca0fcc47145fd82e203f462d88ef042e31644cc8c5d0da2315459185fd073220044b08f93113a1ca462b87a10c7a19bc28e42178d5a085a2fec673176e23bc368817101fa316c4cc8c5d112e258416187f10dca173435885fd16ca24a4200824b043a1342372c5630a3919ce4778c3f0da205c459186b5042e31642ab892908a2118c6218c39068e38547b0835f003215b4739455782e203f462d899918ba23bc3688c551646219c430839912c22274466853b8c7a315a1ccc7ed0fce1ca210bc1710b92173c6288c4f1aea1474495873a836325ac11a85b8816b2edc04580b18162005c05a417198aa06c4627817101fa19243268c590aae31720d8c1b102e203f42e785c70ba601ac62c8fa716ca315431e864b18ae317436582170a7618dc2bc42179646180c46e886910c224747bb81ab187205e41cc41b182e206c462e821718a917ee5db85c70ba631445b2808b0169085e325864d0dc906c60d886cb0c0a05c407e88b707e6232444e88a3042e15342e785c70ba601ac29d8c5913a22d94715890114f22bec5488add0cae180c6e6872b1db215e40d686310d2e17fc2fd8685126517ee1be81e9105a36aa2bcc17f031a0c9e1238bf0842f05c462782170b923fda10bcc4f02e203f47d389bd1fed06c60b880fd18ae06c462e8217189e190c339421782e2315c2e78fa08363191c32286e482e3158c37a8c5901fa0c9c0b889d30da206c44aa82170457187c338421784122fc411e823901b606ec5b2824b176d06c637a80fd02e2274c4ea88ef0da20c9c62c81b118ae085c2bc8bf1045608f43da422b8dea316419380fd02e227544e986d10362315c10b857917e223bc4ac84cf185a0c143688c5901fa16cc06d822b0c7217e440485ff1f5915e61238243040e2d945db85b31b12173435a86390a3e1a647dc42178dea316462a86a301fa05c44e986d113aa0c9c30e818502fe064461f8bf1048e1afc1218b650dba2edc2e68a9f0d6a360c28f8b03188600d4511848b037202044ac82170d3a17120d8c6f501fa05c44e989d511de1b4462e832718b21ae44408c3f03622d942e68c510d4a1b7454f8b03144615e40c8817d17e2090c5db8d830bf6082c3dac9710b7117ee0be8bf1188606e44ac84cb1cae085a2bcc6d10c1a16cc2d8820712e213345f841b18496091c5db8bf1037605f411c84cc82e30c9c07e8c5b189e1d7c37a8c590cce315c62a86b90d4617ec36e8aa115f22a140b885cd16ca01742ac41718dea316462a86a30dba2a8c56c8ad7153e2c0c54d88d318b6313c3af8c511f4e05c428f8d7513560a7401a8dc91bb215e4630880b176e24fc35a808103621a02193c0fd18b6313c3af86f518b20c9c469866718ae361c62a43278342065c62786f501fa316c59289d313aa1b441938c510bf2043408a826304d601bc0168bf1176e1ed410681d913d625544ac891d123e29b43a2882b0f0e1e24373cab50e250c9e37a8c59077203f462d85cd0ada2d9402e83268dcb31642e78c4e8ce731642abc5c9137a3e9a1dcc6e70ce61b92193c32d0ebe2a845518af915b22a145038ad70aae03ec2e2880a82e3316c3af86f518b231447d386a5135621ec63040fd82e203f44d98c611376317c2ea8c59102e20943b385cb0ba2313c7ca832687330da41b0432787e6236c46986671282315c62a851f1112214c0188dc9007630fc61c8399077103f60b888b70b9631442e88c4f0ffe165407e8327126e35d428e873b120a268c6ca8acd161d0c9e2e885d502e203f42ec8b650b96313c62c87671f2a318449c88cd12fa24f462887ff0cce147c6ba8dc90a3a1dc4413872d0e2a1e5c19a8841157a23c47a88a1281fb05c42ea8c590ba2313c2e585d90b6a20442d885b90fba1f943f08f9516ca314407e866718ad03f661680bb17e2318462c860501fa24ec444860d187e230411040fd98b2318461680bb17e21af419386a5189e01744788c3f11821b7c5518ad9140e03f4045825d176d23061258bb7118205f2478c8cd18b231844be8c5f185a0e7424b8ea909a623c4496845108962edc61c824b202105c62ea8c5918ba05c47f4881682e317446278c5d0baa316432781710ce13eae1b78c3894333eac36e48c1837608da0b8c8c10baa)))) (q (q (ReplayFast.packedGroup 6 0x30fc2cf887f11121d8c2a38c5d18ae09d4333405d8362316407e8c5318c21b04033825d176e1aa4051826301da1b8c5508af9150a313c5b2805d0a9631743b0864f0ab1152e0518c4f036231647ca88d281db028c62781b118b231844c1854b18ba04943da40678146313c0d88c5918c203b43da82a500ce260c0928c5c854b2fc407e8c53185a031407dc10d01e1019e15280a301da1ed40d88c6101fa314c59180fb18b617dc4e989d10bde1ef4199806711aa232445188d111421ac418987f302e20b1c26a877d0eee00ec1468933089503ee17f82a501da028c0d88c6101fa314c3ff88171bd21f0c07d85f104f215dc2ab84d507ea0b3c5238a6d15861e643cd872d1202169646489ce8aaf028c3da8c4f0362316445183bd097a31744e78c430c9e0fec0d0891d08c63eaa152c0a301da1ed45f881b118c2126461f88a3030a273c106810d054a09e2076cbf1014606c4630854b01da126c4a08499185a155c40b8c3f13a60f9c14783d5030903b65f880fd18a6169407d8b65017a03c40518c4f0b4a03ec5b281b118b203b47ca819681f703ec08645a58a96028c62781b118b2155c40b812513a5152e0518c4f0362316463089831272317429dc557024b3e5433340fb8146318407e8c530f7a167c62d85e50ec6151c00a851e81db2fc40518c4f0362316407e8c5318c202f418b893901da3e541dc40ed81fa028c07b8c6118a602f418b87c31b86313c17f86c1164a2a7c5818a231512084c33e8125036e06e42d282d1188628fc52084bd15fa2bbc61f8a17155e22140768ef90a45028e0d88c5901fa314c63086c1164a153405187bd0f921f143e18c5b0bba17ac6288b65016a1a942b580fb0a7625042a586e304ba2a7c5f88b03017a288c54482150b4a084c022860d0a6e06dc71745ed9ece0b422a5cc61014614ec4a0806b01fa314c3de8c5b0bd62d943e48c2d036231641238bf1099230fc43f888918ba315c33783f3035a05fa29dc06b01f606c462c80fd18a6318405187bd18b6177462886a50bd602d45b287c9185a1b04591853b0bda091c5f881bb0986310c4768945160e2a9c55286dd0f3e167c3b182750a9605fc36782368f3f08b40d3815702a603922f6c53b01f606c462c80fd18a6318405187bd18b6177462886a50bd602d45b286c10dc6097454f8bf1160602f45118b01042619fc4a2453b80d603f46298c6101461ef462d80fb1bd217742f580b516ca1f2461683350362316429d89bb11a623544648c5f121617b412e8bf1093211cc61f45ed9646091c0d78bf102ae054c0f880f901c914ee07e8c5318c2028c3de8c5b01f617742f580b50f9230b419a81b1139e1ad415281bb04ba17b429d831f01bd17b60d880fb139e317407e8c5318c2028c3de8c5b1bd217742f580b50f861f14592891d08c6263c3968c39157221242d1cafb15561c4a29dc1ff03fa055c05742a5854a2fc207dc0fd18a6318405187bd18b61f2461683350ed206c462c897d130624e44138c5f18ba1e7c591866f07e6211c6f18c55114214ea051c1b118b2318407e8c531646028c4c3897d1306316c62f8c5d0bba17ac3b48b65016a03ec33783f304ba211c4748bf110c2219c3a880bd0e520cb63ec80f081f71b6c33740a38362316440b89d30146177c5b2866f00d60fcc07d8247035a2fc40bf8fa281f706c405185df16ca205c4e880fd0ff2318462980fb04ba2fc405e8317054b124c62188f508a206ce0e0841081f706c4051881718b6177c5b2832d18b203f46298c610d822edc13c86a90dc62a7c5518b0315b22c045038ad710160a9407d8c6101fa205c3fc85ed0362274c3378c5918a61b042ad8c550c7a315c0bf86cf047e1a6440340a38362205c07e89d30ed617d403480a30ac61f941318c5101fa205c0d885f5022a2edc0478c5b18b2314c63086c10d4a1b8c5518ad915ae0a7c3c4810d0ad62a7c5818a890b46010c5808a2300de2744480817113a62c945f881b307e61f9c0d581d90422247424c8dcd1f9a239c1e18c3e8fcf0fcc0c68039041a239c4a447e581fa205c0d885f504d6028e07e8817036217d403487e501462eda3f2c1b1102e274c62c8c6101fa090c5f8866f07e606b40be817f187e315c44487511ed617f63918ea8814703f440b81b10bea01a43fc833313a61dac0b88b2301462fc433783f3035e05640ab828d058e0c4c1058314814703f440b81b10bea01a43fc833302e2036408e80a30a4917b607e8c530d82130c4a388ed188506c607e8c5318c21b040d886fb0dd617b42ed85e70bd231447d38c5b16ca02d42b589bd0f7a0cb462e87f90eba202c5698b0315122c042d380bd17e206ec11a84c9202e25222f6c1b10dea318407e8c53189e17b43de89c718b517b60d886f10dd61bec37a80fd102e05c42ab85fd0bda18c407e851d0a46178c2c48015002e2d9407c87a582fe3c0a2f6c6990a3a148c2c48dc91bb202045db41b198c206c462d85e10bce17b43d289390aae197c62e851d11721cea3d2c6610f6917b60d88c5b0bc217b405a86af0bce31843d289390f6a1b0c3eec6fd04dd1ed662780fd18a6315c7dd85290ead02d65b280b518a11e960d88c5b0bce313c2f088152006146c339c73b0a39146e1f988468363318407e8c530ffe1ef44bd898118be317435681b10bb6155c32f85870a36) (q (ReplayFast.packedGroup 6 0x413627b89d085471cec00c8135118204c482682a2a0ab13d413c50538eea414618282d0a09f0ff420a831f193541363bc86a0a09713fc4e9504990ee411e1b38146a08b293457e8ac71b35410e5648aaf95de2aba527c3a7105e40045648aef149e37da820cf5114cd28165028a6d207f2b446cd503d9232154a81dc82f0e8a25041d3888d1e8a284a81cc1df0d4140de099883b1eb20d941b0818b038e0de41bf81af0822088281ac06f012927c657e89f0a06704c409a82a30efa1a82818c82f074e40be1fe8b25150939fe01a873b1cfd40b626887f109a93a660938e9902b940a61b39029071d0a864ac82a0a057396456e502987f60d3a813c133204b20ec7ac8773118e0fd41fc837f1f89408e11f8137038e0d92810c1c70469407e1c7891d1e5e407638c8876a0373d6441d89c0a02f0fd41b25011840e0322460c7351181400e16b8df29fef245c2a94fe995de28340a343d792b21fd21e8c3d1055a0f5a151c027026204d415187289fcf01cc5444fd5922e21ba7e6d00f0e51164e48b87ac83e7248c2c9855283c307840f986a09f7713fc37c89d49f733d641b3837107fe38527d6c8450c013eae7ac840b10860d927d3c76b07ce239a7d1c1eb08e13e8648e850513a93e5e0f581af03e13e561688f050f2d378e3bb8de29f270d9c43a4f859ebe1f427bbc9650eee378c13d82c710263cf618687f4958b2bec5624f1f8a0e110a780c9191c153be639d85249d6301cc1fe87c29caf0ff45424e558e76392601a85249c7720d44648951115538be180840f165537ce48b87b09b2b0bac17283b29b0f20b41b58e489b0b22fc42a4d83841603e40664c6180823c7a62ecdc91dba3b4c0ae4c5980da0c040684c578eea313a62ac02d029928061fa83550ee62802320c64110ad2ad65038ab498a316441784c4f80e2395261fc27b058d30e657e8bb793fa032a592ca411ea20d52591c2ab05760f32580c95f1e792be61f281ac95ef01040378f011e4d2b5e03a80ae956b0b941634aa1923e3892549c2e705da0b1a544c30105992a163b988c694eb1cb441683f712163fbc1a74a4780e20a724f1c03313c51f4e4828fd08fa31f4438387d2944700cc6f64a1987ca0f32508c20d0082049c1fe807306020d540688e3b1499281e1c582eb051927ae10381a085df0e2c175846685d30ba417782c693c707c410180b2938f08240d049b5845a062a4d9c36f1d723fb24d7c82d06de216a499c8d3064e24cc458498f84061ec2499c3a51d7124be27588f394ee29d2478ca931415231e039830105a923062c5852491431acc292487b8e5a3f9a430c06b0cde0fcc0d7480980020532403c3671d191fb671e80d08fcf0e3c1c388468fcb07c405647dd922e21d23e2c3f50f871dd418282d48f73180435047b58aee00e23cfc3a503211e4e3ff87ce8f0b0bfc1fa82d7059d1d8e292875f8e323aa2360c835119222c2355ca53029a1a9e54e8a108cfb278c009464f929620f4754464d80f61a822bcc1eb0161156610187b28aaf1cec00c85248aa71cd43d5454b838e1a8229dcb0316010c9e46982a592aa22ba150c4ff09b10a763ba830307fa0b5213ac5130c12011429941b18356180c1f983eb106a055639d823a816b1ddc3bc896a80cf315403380b518b205540d88c5d0c9619920d8c155016a316403380a300ba2274331876b0db60654474415580ce315405a8c5918ae18f42b140b580ce19ac03385db0bce3e9c35685e9016a017436387dd0145019e62a80a300ba03f46298c4f00ce1b340bf8bf102aa31741f98667113a0b0c47486490ce61d9462c85e30d562d9437e8523017a060e00b8d9082ab019c6278c5501461934330861f18b222e44cc867302aa316a033cc4f01fa314c62b80670a5238ca0aacc4f18aa19340cb88b70bc2179462c867116ca05fc19341258046062a051c05d014625d44d58c5918ba049407e8c5300ba028c4ba89ab18ba24bc62d8901164a060c2a685ef0aee161c0aa875d15422a8c57c8ad9150a2bdc56b85590aa60a8414e852b118e2314405882b0e5a1ee43898eb10f39055607e805d014625d46298c590d761b743518c548147055405181838ac6313a051c0a318ba1d840aa86f518b203f462986bb18be1a9c36e8aa115f22bdc54285590542231c4258c5482ab028c62e805d02aa31644d78fa70bb63e5a0aac0a318ba04963258c548147028c627805d13663e9c62f81250ab6313a092c66f07e601ac2ef8b650aee01744da8c591366316c59185190b12161c62a87850c7a315c366889d02aa18dc0bf8579030606bc0168029054a09e403682ff039e042604d80ed9cb60b42051c05d136a316407e8c53014614a40928c568147317c62a805d1366316c07e8c530ebe26d462c86a70d7619247c24067989e03f47ea8c5280bb03b40518c4f0362316407e8c5318c21b040338c5d0ec2193c02e8c550d461b7450c8aa105421e4a02ecc6101fa314c0d8806713a6205c3e48c2d0146316462e805d10fe21f461f8c5712820f940c284c917e2091c121820716ca2edc08485e5034a055c28f40678146313c0d88c5918c203f4629806718b61ef429d40678146313c07e8c5300ce315c7dd85290ec637ca033c0a3189e06c40928c5880bb028c0d88c6101fa314c03382630bee03b440b87c9185a01744a084c9044a) (ReplayFast.packedGroup 6 0x22dc17181d91aa641e44a0888f0faa11f4244843285e3171c2a589190e6a020c41d89c10b2a15342ad87470a2615c4302853114f62bf451f86cb0a96246439a8563010618bc31b85d30ba2398c71187b105e214941c1837f1b4e0bcc00b822d065e03aa2b8c54b12321cd4041883b0ae227064648e0a91833c6405645718ba216542a6855b0e8e144c2b186070a6229fc5668a1b14fa2bbc56480390a96246404185530ae21de47ff8fbf008a391c1ce85b720e6230473f802b00e21a122a5c5630106156c3a385130b2a15342a585c70ba62704302853114fa2bbc56490370ee2200401c87cb0f9e24f439d8567077a149417f883b1eb2005400c801706c203ac1bc81ab045940de2ca854d0ab61d1c28989c10c0a14c404185630a9616b42db85d10b8e00e439a8a7b15fa28fc41d82f10a4a00b400c9037122e244c49181d91aa618943508da71a8d354e53f8acd143629e457d8a091eb201140908e471aa6051a81bc73510763d646bf85530f62228c3b782d706ca01c479b4d53873a0d9c1b049c18106158c2a585ad0b6e17442e3855b0a9a159c4e088011aa5355e7ac83c30266388c853818a9aa700e439d883b1eb2149400a80191aa60f0c0c5821f06c20de40d74d538c1206c46a949c18b2a00e439d883b05e2149400a80190c0227042a9891312461a846718d470c1224f44b581b11aad2706016877900e21a141e190368d0b0484851454b8ac6020c41d8f590ab61d1c28985950a9a22f449c86070a6229f453f8aef159a2b24578888f11160e7438689c10f961f542e385d30b6e16b440082ff0e6a15942a5862f0d2e1a64342813912c20bc44368361122e21a40ec820117d5152e39a883b1eb2149443680150032005c489892301d618042a583649a8f3d646a35043877a0c9a7dfce2320f13c0682187129deb20ec722c7351e011f7639a87dc9c3f387c0094abb95fa2aea701c00b028d352616f8fc89a8f0ef4204836499c70f0c71182290315338611480ea99bf2b24557caaf0e25336e16f879698e320ec1c28a4f8e76293a5cec03302b9293e337823a8107156c3a385950a9a171c2b18083213e293c48e8b9d106a156c2ca854d173a232439d8525047600ec8484b9d86d2048c6384a4f8a9a16542ad85cf0b8e17442b18083213e2e743b881230e8e293c41a8cdf06d231c2527c54d0b2a156c2e785d10ac6020c84f8cdb149d337e3a38513105e181c5c3853114fe2b345788cdf116e222c49b89412099337e4e589d5126e13dc1d38e44949f048c39d8e0b149e232266eca0f0299336e2e3808319b6427a638c3fb18e1336e39d85251c1621d401d88dd07252e7609187470e6a24643d587b10e462e741b483fb18e223244ea886f07d23522638c513105e181c1a985311877380c5264b9d949e23244ea845310dd293e3a38513105e181c527853109ee29fc4ea89d1159a22dc49b8af111152e1e28986071f7e3bd42984a6383ca02b2041cb9d0a9a156c2e785c70ba617442b18a630e8e165484d8835100200e4041873b0ace16dc2928015002e00d461d823b119e06ac5c3845b08ca21848524c3b806a245449388010e8e21a41c48457089642540d5896b045a0f2482c84d0973b15342ad85cf0b8e174c2e8856314c61d1c2ca909b106a200401c80830e76159c2928e0b10ea005400b8035119e422c0d58b87970e1b6c10f905901d52e1e6358d47011a2e72041c5951002242467183690e76048c2ca8525002a00ac00b803500760b8c6388cdd19b62e1c6708c3b0c7a020c17e8cdf21460cbc0bf80ea98e30b8c434839305760fa417e80fd18e226746354ce386d2426c8548ce29fe33fc453c50a98e7620d42928e0b0076233c1c947e580ea00cc3f24ea780663a9a853c0e10051428e28980450ff609d2845c45308be01ac0d581af21493526141839283c300cc0f080ac94c71cd42a685950ab6158c84d88350ba2174c2e385cf2146233c01c8123214e245c1b4908b1c46218410f82f10a4a00b40ec8019002e051c0758a0905fe2bec53c8a631c5642746a450a78e6a1ec443a82830726114c22f806b10c206ac852c21f04f1428e39a854d0b2a156c2b1909b106a17442e38d7f0476245c84f83eb07260a2429250a1826a1802845c12304ea29e457d8a0921160bc284fc5c7007142761ce83c9127a13841fb849ea1371d1c289882f117a24e4303888b1c2214c284cc3f7074a0d3284bc3c9115d410e82187caa0cb048c832509592623e7c22b8d3b1a6e260c6975093958a2ae2848c3eb0725423e1b481d9029d42361b4908b83b200b40a350899232236c4e550879232272a842c3f30355420e48088549bb72bf45568ddaa0071dd41688c572005420601a8028a0ff1cec795507d840a13527e1c9410e8a3f0c8218d9aa0f72bbc576888ca0f308b46d65077929e23fa83ac6030cad41ce41d8f591ec218041b2907188121a82574cafb15d136c609081d31b613d2e7a58acaa0df20ec836cf610f712bde1038af69873004c4ed830518711aae3558350a0d720bc7058875116e0d9c4488f4506a13eee3ff8fba964b315c1fd8b24a0d32bec5314a3d95f628f462b506788020732832c36903aa0d44831cfe5028d418649c87caa0bf23ec4b8505d89ea135a82dc02301d541663b882ff0f9e01c417085ed8bda2b4282bc36902a1))) (q (q (ReplayFast.packedGroup 6 0x1c4a51bcab30e250a9e51c82a6946b28ec15349e7946e0a9a140ca350501004e4f3801293bf277c00949d793ae004a872c2d7040601c438082d0a1c738cc54d4b038eae2a6e2ad85488d032c0c54d8680956b00cc55a468790021a1a500ca0107fd416682c83169d0b37247424d9f8b12367a030c06118e13d1e1708f469f9b01f47e64b878e922e1a84ed09d07852bde07c8af6a0473d6481146ab82461aaa6e0c60b1b813b1e01a8ec69d6f372475b50d9a1b22752856d0ad1199429e853822c91271d144494a4f949e3742814d029070936c60168db092670e7449950259cae409262ccc5900e9375e6eb8dd09aff1cd46bf4ee19dc22332743c90b1d0d38be0228e2e8fbb20ec3ee50738e8a41ca178c74905e1298e03b8a62a1c3049c84c4a07806e281a7dcc36f1f711f4e39687d285df07c417744179eb2105a1aec13306b925de7ac89769ce300d473850198a2640626f8c7771be103ce4a880f29b1b1dd46c64345868a3d626ddc60d1b75057e1f0815e9f3b266c7ce4e7b806a39ea764c0351d91368e0228da29d2b00d474a45398a2614e229bc5130a6d14ce28985329c8f3ae47234c7198e237426a3c1371a8d38ee3a88e3a86cb3d641b24e159eb238521afcf5906bd0d867ac83609e4300cc7904d6d80fa35b2720c3a51c810d8e1fe83629cfb372473e455d9b92157275ece331d7936ce7ac8db29ef301047bc4c5381fa314a146c27b05190a5613e82949f8b3d647e24df59db237d278dc7531e35437e1bf883b0475427e50d816a9c8f1d441de8f76947f3d647e2836107ea0e7424f49db91f625ba2b8c4e504b515662ad908b0086020c28985950a9a15642b18a7f0b8e00e42b889db13be2bf45778a7b148214cc29a86050c0e1d0441a8a3f1cae25947544a7f8e7600d42e38524947f048c021839d213e29ec53f8afd159a28fc50d8e571c8e0f2284fc39d008609d429a83c90e1240ba81ec7ff139538be09383ab1bc718340b745598e76422c04187770ab21d446f1827b18a2171c2e885650ace3fdc3d7855305e6244c15d8e2e949b203c81e455981061ddc2ad908b0086144c2ca854d0e9220bc29a8a7b15fa276c52685590ae2427a2acc73b0b2200e482b89170ab115c609185709e730b7c03987731e71421e4079086a07b1ddc81e4b9d83e22e7286ece511c95436e18682c6a1b334e469989991a79435e270849e8c03189430041e18d4201dc0f050d585ae073c05850d38ea20e7486590d18c3e22c2867ca59087143363848354a1971d441ce83a51eef25944564e2f8ea220d41fd87770e6a1ca413d827d058e3ddc1978e2e9fef1ddc7fb50c98ed623a2863c93713123e7a862c4e50879430e07c8092a0af048c82b50c1919a20d411d50bf8ea2378a326c72900521df432650bd91ea24c285dc73b106a233470550b992ca1fd285bc965062e1fd285ac8cd106a1cd448b8e0aa1671ac449850b18ea2009c6f14ed185c23b427a9c93b1119018601a883b1ea6288c73e806115f2079a3eec37f0fb942be48989230d4142b645b88db1276223a855c895112224dc49d88b7101e1be484350a98cca3efa853c1211d81428e2c88038a117020c2dc4f478ee601c41fe8f46a0f31c9c0144fcd804a01ec7e649f5959a27d27ffc27d0eaa0a52741c0451c8d2aae57d8aab1d053f06711822d062e03aa556c4e5032d29f650d816e8f8729ec298cafd155a3a0a041c55b0a9a020c6e785c714f62bf44ed8a3f0a6200e43e18e5500de00b441d8f591f8204cc1e187c506c91f0e01c8dcf14fa2bbc5648a7b15fa28fc4ed85951caa00b4037883b0e8e3f040998f591ffe1f0a7e0c51302423f0280bc13310763d6403990250f871f0c1dd90169c7f083471f50738ee22004830504d87ea40de03987c29cff081c0b64893917a24e444945318a9a156c0418dcf14f62bf44ed85c70086144c2984e6392aa425a614c0ad016201b416b905094f30fec3e1463790021f2a298c73b0072048c29885248ae301bc6144531805600d4037801285e320bc30683ab1129020e2e382f10a96158c041855b0e8e144c2ca854d0ae21814365853114f229fc57d8acd14b2286c31b88c91cc60f0c099890d90763d641b0837f00721cec292890d1c15398e01c873b107601143188e4702720e7411d85251c160dfc486c03512020b8c0ec8ce28c6f16542a6855b0e8e144c2b886050a6229fc5668af114fa2bbc5648a7b15fa28fc53c8afb14b21b2c178854b0ac6020c41d862f0c6e173c2e985d102721cec01c8525006a2434480891d05c607646718fff0775338e7ac836106ca0d9c1fa843a921b04e434b86050ee220ec7ac8e0b1cc622dc1b3837f05c607644868365073a0eec4a08892921b0fd421984dd13a225c42638ff28ae3152c04185630ae2232473f891d121a246c01c873b1076156c2ca854d0a4a00ac00c80350c0207642db85ad0d42338c6a982749cff1cec670c83b1c1515c62a5873b007215c448d890d123a14942ca854d0ab61d1c28985630c0e14c453e8aef15920bc43b88083107600540158019002e00d430081d91aa641e44a087d50ba616dc2d682ff19c21a822b8c0830ac60bc42ca854d0ab61d1c28986070a6200e439d8a7f159a2bc453e8aef159229e457d8a590c0e1dc441d87470a4a21d470580150056006401a836706fe) (ReplayFast.packedGroup 6 0xe7479891eb1b922ae43968513155e40648e883030b3e47c48fa87bd23221e628facedd1da63f141fa84a7147e081410484dd03d21bec8f9c10d04f147c6396890510021e5a8e8d12705c237243a891d123df44c48f6c7170a4547466e4890523a147ae72c8ae923ce38547e2839d1d721d248f4d1731c71479e1fa91e580e23cd2577d1ab0e5a46242898aef0e9220ac8038719032236cc472860d23c614c450b4aefa356462476991271dba3ae41be8f3115de3f141ce83c307ea01c43b982e105a629047568dc90a3e05742bb81a1039e08248d6800502d1478e0d091e1841205b28efcf6b0fee24dc17f84a6a3bb1b3431751db80f637b2470c3bb11c1476610484e30949475e10484e3094146268c48dd0a3ab24645d751d3919a08ea8e8d1911b6d47066e4872d224e242c8e051cf917e217a8dec751237947366e4851ea39715fc2ba51c98aee026a8e3c1ff1759471646986f50ce1470e07b80c6a3831dcc88b91bf9cb22ae48c88f14a37b1ddc6f35189a312449c6e490070a3e1cac76c8577121646ee3b98f151e0a445a8dcc2cd1b1a0bfc1808df0a36f25943bb91b590223daa8d9c75112ca1ddc18b87fca31346246e851b18d221a4c20851af9ec607fa8d6c0710ee6026c72d82d2a357372480251a9926e222a8d3c3070fa1469653b8aeaa34724e444551a18a26167c6ed8a7b0a71467e5308ae6a33b27e4573519b80de0fe416e83012333024c72d82cca32f37a42fb51959ece1b9a8c9c5770be546462bb851ea317462c788518f8e5a14c28c6c0f701251d2e76e871f0e961d541bb8360a31320ac3a485132311462e3e482d0a3133724803851f0e563b642bb890b22d9461e4ac9185902e1fe28c1d0070e56376a8c0cf55094145fe6c480aca2fb0f0c754517b917e44c28bcc115016145de4858854a2eb0e7471c51738c0e44e28b8caa7161d08f630f8e6283f708f434981faa2df01e42ba437786ee0e04163516d8ee6452478ac7731e2945ae34f896aa2d310d45308ac29fb33ae476e83771fb20d827d7c6fb1f5d459e3ab91669d9b3b346e751678c36150a8b2c3170ff1458e4948c14a2c31ddc3a8880f12a23daa8afce33030a15128aeca43206d456e2d18adca2b3290416851579c6618742a251558e2e1ff28a9c777101e25647b55151954a299a8a7c39d15f205b4088805f040a081c8a6c0751e05452e76b8538a293168c55c51479bd2451637a85eea2870c5c078514195562b7249ac53715022b92496c9350d1224b289fc8170dea17da89ec3171c1b2564706513b8c0e0642767c5811d9e1c5c29051398c0a182c7198544a26f22ec3a2912c9dd33ba40b651359e0a1e72899cedd06ee0f941b0513192a21fca897c6910d2e18c2896c82b1122215c1ce836706c11f0e415872d0f8544ae3fe83351ed544a62c88736a24f00cc892c5890a3d0546416836b02a142de3a890b6a2471d246d75121841a065a7d8c06f01f23ec2808c06f01f2404288fc1d703414476716911b9d723b740388775222e3cc4769830322333ad47e2511780e20b7487982d296af03e411a820b16ad445607c818ca22703e40d050b98ea242e2888c9510fe943be416836b21dd443e09383ab06a144364ec910b94b210ca884c1f11851441e02186091fb542e617f830121714416416836b2207242c42e5101873a134a87fc6090e920eac71c50fd8ee21f5287dc95111a622aa710c1231c4143d676e8eb9039e43d40f350f993fe27f47658e2d0a6a1c1c46350f79c7a0b3287acce3159a137c1de46638ea225947238663108143ce1fa83f921e30ef472e50ef920e215a0f0c5ab03c143b62898ed70a6943ae3a8883d12ba22aa874c71314a1439e2898ddaa117250457e4fb18416032271fc0430c1a38fa6a9cedd1da62e7257fc3ad02dd2bf61d6889495f7376c53d4aef808a0642576c7af0f560b5c56fc9010875246e1d38d868d0b174c2e380b08ab3183453d90188107156c2a685950ab2020c8458f591076010c53f806f12361d4439d907f217e0e643b785c705c200e401685630d0a04cc1e183651d520fd430282d31c0a14ca491ca831e86392a48dca7f0ab6422c021855910763d64041854d0b2a1d2429a8a7b150638b450f85630ba616d42d585c70ba2173c39d80390732248c48d837f14da3f141af8133073a3a0a48dc039005a29ec52d8e2d13e201bc41d82e303b2024c07c85571aa62b6448d89d1204a13fa48dc1d91076240448d8ce3159a13744e98d7110d23d8c1004ad992122b646714923805a29ec52d883b0eee29347fb87af0f56076416b89011246244c7b08ce31aa62b6656684e107752ade0498ab701292b3621c843d15970fd41b38fc4956f0b5c2bb87ae956716242924ab186fe247443a4a9d8a0a11ac536c3f5150a0ffa050c20d1b45018601a8f590072406c76e8e7d014200a4030818094d729b45354a6194da2982519ca6d1465004e54e801294632a745184a81953a2a02389cacd0e2519f6566867c954f2b3456549df95de277a54acaef152928365778a0c954b2bbc5764a8f95fa3ec253bcafd15bd296e57e8a5a94172bf450549d795f6275a51aca771469289e53b8a26944329dc5104a8d954e2a3a543caa7150d28965538a2494af2a9c55242a795b20a9a51dcad9151928e657f8a568e5f2adc39747139562)) (q (ReplayFast.packedGroup 6 0x2bc457987131cc200340b745518a9e46ac170877300e20a9c565882d0eae150c2a386050c5a00f402c8053024e0c141688a41148a39647568f511ca22ae46fc91f112aa13dc2a8839d23122bbc18e8ec109b1154627b82e100e21dcc18282d114823ab45008e7f02e62bbc102831d09ad153e8d582e1054e2b2c41687531b8a150c2a38605002a007c01e8e330a9e0eac28f8e990aee073c0f480f91e1e39fa2a7c2a70ea6151c71991ab1b8a00f48c9801524210ea68d58773159620b41d4836b07f6313c72c914487530a9c8b38acb22ae0eac09391ab05c21dcc038882d0752372480387150a8e399c00f803d00a63a6418281e905a2081c5208ead02e50ea6565882d054e455c09391ab22ce0eac7a382e100e21d4c6e285430a8e0104302860f0c2a005400f855d0afa3a640f481e3040e23ac0b98ead246d0e8618b80f485b71c548aa42a7a3561dcc2898acb105a1cb48fa87490dce3d9c3898a5123de48e4153836b1e72443c16c42a7a4722b2c41691ab0e5a144c8fa87490a622bac3b98aaf23de48b48b988bb23d243fc78883a1075204a415382d90086468216ccd8900ea388c1168f02854f24dc0f8872d0a2614c453d8aab15ba2ae43b99221008601cc29b8539246e153c2a8859d05b20b6c6d582a7120624145828946a45b48e4565882d23561cb428991f50e9214c45758ac715562ae43b9923b0dea48b491e8073060a2edc2cf80f70f9e48fe3ff85f6a47b07c40198d890fca48cc2fb857705ae1ffc3cc522d959646ac8fa872d0a2620b43a48aab0a622bac91c923b23de27f455c87732442010c0399187227e0bfc916523b8e9220b445c819107561834448522183e200cc39683170fca48cc8c3857705ae488291cd1ab0ee6144c565882d0e5a47d43a486e71ece14c45758aaf23de01c417082d105a60bfc1fa923922e647a487f8f11073a24dc26d9237060a08b291cd1ab0ee601c42898acb105a1cb48fa87490dce3d9c17082d105fe2aac55c8dc90a622bac8f7851f0aee1e743cc8905230e1efc1788190a43713dc90d51f5a3ea449a8a2c2df12161dcc3968a5915722b7421a8f150f2e215c2bb87ff1336451291bc7730e5a290455e82d105fe461c3fc8905246b1ffc3cb4d858e5a3612919cd891ee548c64b284f7102e1bd4917c8d313a548b60c8922b81ee045410380c6a3eb46ac3b9872d0a262b2c41682e1245637244858c4f148239645578ab923e948ae8d582e100e247bc3b9872d0a262b2c416922b245a1d1c6ed8aab0dce285c55c8f6723e20b4c168895509ee0fd417f84d309ae0e741e48205024e01143048172a45b37248d591ef24234844291522b9b9246ac17091ef0ee61cb42898acb105a401c28f857724221d1c5558ab90f3a47c4480895509ee1bd490dc8d3139d484638b871505c201c43b9872d12ca393c898921102e147be8d587730e5a144c565882d23de1d241d385310e262bac52891e9243547be8f79126a4530cec17a4d85920a36123f2cd890fc9489e3ff89cc9cd339a452952258db2194a911ce2301dd47be56583fd23561dcc3968513105a01c4170905105a6290472c8aaf157237243a891eea44324143ce521f81ee03c290ec20b018d486e6fc8190976f010c2898ddb060a167c5db51b78ea246da90bce3915e627a432b51c1917e196a89bca511c1e14da508c3a51421206e40d88e683c7078c0fa86a09ea722e47a9513384160632828c5130e8e1dd48ca829c9b671bec2fb4acb95963742577c11b0df620942fb4acba3562bbc89380710ee60b848e09133242e44e490c8acb1b662382565d1c1242e22ec5779139226620ac8d5912705c21dcc038872d1dba242c82885470e2a1c7c5658f150aee37242905051802a014c18282d114822a945708f2d226d36ce893807123561dcc17091c12266485c577913924321d146d988e50e3e38e42a38af100a6290c82852198e8a25041818f1123f60b4290bd21523561cb489380710ee60b848e0882b22662bbc8ab9217243236cc485854700a60c142ae82d10aee396455c8f14a4331c6480352178e8a0c0c1688a41154a422c73392158e2a401a909c5770a414846482920f8ffe0bfc7ca4acb95722af472c8ae105a62b2c42b5133a24e46ac57787530a8e38cc6e2803d2326016402690070e2e1c64399873f22660b1c18688190fed47068d5912705c21dcc038872d15de3f648b387570a86151c316803d009a014c8e08301041a464c1688a451cb206b47288ab9018e47c407b86fb0bee17c43ff85770f3147068d591c11e61464e170877300e21cb4180820d05a2291472c8e511572031c07b80f91f5e24143cb879d0ffe464a906c91910e9482e3ba873512820c0c16a8a41154a224c4478919116e21ba904c7350ea61ddc795520781da025a902c3bb06c9480e3a289411b4e47ec7885201917620ac7e2836506ce0e7442d91a51c7147fe4fd89eea3fb22dc44751fb9ece2bd28fcc7fd22560c628e8ca65094d462610380f9018d2bbe6e891891da6144c8938edd23562bbc8e8874922e647de415872d0ee614c45578aeb148238e48f391eb873a38528e8d127231246ac76e8ed305c22bbc8f58dc9157247443a0874723df47bc48291f5a32236e28e8d127231246ac76e8ed31d723f148f38e2d14ca290476582e10ee62bbc1be83c30c12) (ReplayFast.packedGroup 6 0x245c39a837f10760d7c5d7839d23f94a4e45c882b11154a3e49c8dc315e22a9c08680f105fe1f343ff85870be549fe07f85e51272498c92252478c0e065a922cd9117d7005c80245e597d6245c39a85e511bf0dfc41d88748bcb44a492d80ff1272498c92286050eea08b4417812317d61cd448b8dc324fe144c016807103a64a3c94987230bca283c46f839d111a22dc82448df845a388c39a89170316066c0cc80190046412407a88df10c60c2c1888a93248d4a4e417812325260e7444688b71c154a4e3028e230a26062c011928501ea282417f8ac513ae14bc3ea5245a48a44a2947d25b03a600b407f893924c608b4417812317d61cd448b8dc30a262bc457985e50d4e1c8c942526385e2287471752458eea20bc92d812317d61cd448b80ff1b8624e4289802d00e2074c931822d251e222c45b92910e46179450790488bcb074c0168aa7148627d438992450bc94a4639a8e0aa51f496c0e9802d105e1cd448b89391b86144c5788af3154e290c4fa87130d4e491494787230bcb1eb43d987ff0f9a0bfc2f2528fa4b600b40918735250b3e4c0a345e58bca03c25f5c0ff1b8649fc49c925b117220ac9428beb15e2222c302860d1f7d2fae1ff8f59117224e4894802d00e2074c9448133045a0eec7df835d0c323eac333896109aa11545f552898a260484022867ca50b20ac6e19285111622341788605073a388c116818b250f00648025285a4b60dbc0918af30d4e44a4941c02d03a6051a93fc93924b645cc36d88bd020e49e639a83ae9c370ffc30ac37f06bd0ebe2c3851c820f3c443018af313d2195207fcdc524424874029874512721c54083880101fe0894946807105c217b417f927881ff37140838801243a1dd402985450c0a1d3c38f8715244224e43a2925b0c2a455c090927f07fe26841bf8fc506be008c1ce83af1c364a0c26480ff01dd4a0e1af83af1f8a008c78180ff81fe069270dc02d00e2074c17085ed05fe03d4077820501ee05b470d80928bdb1dd42f687cc9343241445c882b0e5a222c5788af315d21c4c7308b0b001a26844d1824902d549fe3ba8745105e0eac44a8af115e62a9c73087cd02da0bfc102927981ea005c291461592721d1436d861523463c44449882f06fe0e741ff835e8c2b22f45798ae913d22c2c32a89a10c06240443641079b8a48743ba80530a8a18143a7875b0e3e1c5491089390e8a496c94284f5044a4a34016927907fe49fc30a8107251213541ce8745117220ac9418e9d1121041e1ff822509ea2584943837b06ea4a3c26580f10216041a947c2251f561344011830b1e06041e08382c6a50f3f141af8023099603d2941c8b912721d1426a84d7075e0bfc47187cd1a7e267c37b8d62a4ff0ffc902822509ea4a0c45e8f110c062bcc4f486a724fd48160999204a4ff048432a81490db2073c8f9527980a63714910921d0a8a1c7494286050e9e1c7c38a89390e8a496c091882f24fe20bc11284f50eea181449c8745117a468c93c8af115d62a9c5218e6b14ee4a1a946c0751e323c0a945c2ff09b14a1e091836f0c06284c42c8353135e0e7448083f509a20bfc3e690e50ffe1eb2942c6050e9e1c7c38a925b25020ffc942915702424a1c944c91706fe21d2943c9390e8a22e4415888b15e61a9c894871f0e2a00b40e9814706ce3f1400c8522a50b0ffc93d882b2507245c1bf8baf06be0ebc47452818c0a24e43a2925b024620bc93d927fa2ae0eac44a8aeb1cd649f6509891720d549ee3a286db117a468c57989e90caa180c93cc91710d9450e1129142a4ef164405852758d5a24c2285c50b0576143292bc74724ad49ce2bb80ac9597049c0208acaa4e31ddc4078f6a8bf738cc2fd5137875644da937c721009d4976857925d0d4149b645b823aa4d714e4934ce111115499e40887f8a26f20bc09380450c1a44dc1aa524d905e4932932c127008a3a646fc5263824e01141788e1f15e9498626f84a2a4bf1b1c37e525d8b16154a861c06f03ae430a8d1c8bd2345496e1538dd0a4b3393c86dc31321b5495e400925580e60c143e78a0301a1494e1aa8f451119494640087cc9fa324047e8891ca49f049c0208e1ea49b2254924caf115d6383c73592489eef1d441e48f76a49738cc3168544936b388c1e489b4a4930d540058536a48f0a34163524585ae439404982ff243d490e2768b9ca4830bfc26b523d804242fa91dce2d206d48e63ab8542a46f010409391391fb613d2916c83510e948863ab921d80a6151a90ac9f501294846358892aa3eb06348f7c06f01f2487289cc127227146fe3028670a32746443e9515589a6135c1ce820502e50e1e1c381aca28b01bc4eb4f758fa63dd46c243e987d21422565c20d159543866c48ad698773adc61d90e0a27308341d281729c0f047c7038128a1ff034486bcf4d094541de49e90d69e1f184430b86a09d8f08b407a4eb7808a182429b4e998026294a737ce6b15d638e2582c18f058d2b2e73781728b3b24442ce49039d8e3adc39448eb8eea1f3c307c531158d087610e81cc8abb04546144551822a48ac10389ff1d5a05aa153c2a7224d153e09383a5205d0ea67a08352854f2b2c8d5872d0ee60a9c4858c4f1b9246fa153c3a923561dcc39682a71596153c2a891390aba38cc90a85468b3b100c83b455d8e8a20b409383ab23d2))))) (q (q (q (ReplayFast.packedGroup 6 0xb8407652e585c2481a083c8bb020d4b8e099837f06c14a06029854501fe37149108dc3243a49ee38a871f0c0a4b843a792a722ae181492d928124f604cc415891706fe2ebc1b083e711d14b864a08209075a05b47308af32116223c415882f116e0dfc11d40ff81fe4b7e01a9124a5bb01140908da302d605a4302860d073a0c9a96cc95905b6148a96ac8bb1ba5167638f871d0b393f7e01a85228cf7164410acde90f61083e107867b04291796090814881ff3f7c96e80ff25b217940c1c1830a451796116872b0e2e1c6439d9197105a17943a38749062e393a2f2c5130ee60b840388aaf1482179416840ff9fbe4b743b982e100e208b492d802d03a64b4c07f52ad9cb6024a07fd2d501fe4ab43a38749062e03ca956d2d50a26496c0e98fdf25ba1dcc1708071045a00b407f84f7255a024c04d80f70aee03c429082ff0e561c6439d82d1232e20b48ca52ad8ee60b8403889ef13ee396416882d305fe0fd477d84d1255a0f2296acfdf25ba1dcc11692d524394b767ef80ff123e491489e877500e208b492d802d03a6401490f8beb05fe03dc6f485870f620b5c07652c5832a0b1a8cbc3ff24093f7e07f8fdf062e461a7efd25b024200b47ef8225232e4b64289804525894b6e03882e113ae27bc04b52d9844a487438a8523021a2faa8cbcfdf01fe1bec0869196a5af283c16b92af93ea024a94fce5905a9481e0389206a52b00b495780949fbf496c090802d03a63f7c28980450e8e4a543b892b525ae005400b929f01dd4b5e022851324b6048401692b5259a03dc07882050a461cac39d807124fa387c41586e6a59b00b494e5295808a074c090802d1db24a548fe85230c1a283c50d8019028e05bc7178367073a0ffc70a4fdfa4b6074c090802d2442487402987150e3e151430280710eea4b5410292cd05c2148c00c80171bba03bc07b809313de27cc78e8a0d02da051c1b38fde9bbb081417f84c909860b441b28a410756377296ac0710e2a496c0e9802d259a0b8429192d397d6487c07b82ff01db03b404952cd81fe4a9e48f89a18e3a1c546f485870f5503fe4d080ff23b9179617f80fa81ff4b344d081830bca200407f8747134208949668e23251a01c417084f51b220434011807d00f603c417f830b06224a9c2f683c9136a24dc315862509aa064c0ca84031d4a1a842c28520a59b268496692d180ea4b3e0f58e70a59b268411280ff0a261794022925b024200b4962d2b501f54b0639d8522a43f005400b80f49343487c16c921f00ea268496092c51c9e1c5c6c48e1901dd4b1696085e5243e01d46c480ef002a4b1294bc3bd07fe4a5a965c38d05194b264f686e6a58f0ffc1b252c5a57616241728ad6a587163c28f52c1a43e0c5c1858d890bca4aee01a92baa57f051c1b3823aa57716242f985210e66209a4d0c0ff008a179490f877324b6370c30689a1214e286c55392b91b124aea95ec3ff1f894aee03a80ef002a2afc2c48ad70be6148416b87ff0e561cec4828796a5730bfc18b893924a1268607f860d1b86496c090921f00ea17943b98d8901e23c0c18b801f1272200493189a1256f0ffc958c37f254320ec7e2521f8bca496c01681d32542487c116877305c201c495880f701e22fac17f831705a2291472c89f71572026c8f892138e76484a958c071045a0f24711809313de27c472c8a2b05a20b4c17f83f501ea134401184dd136a096c36d861ea43f4a8492d81d30bca03fc0908045243e081493ec045024200b4289877305c201c48fe8013141e286c522814702d20b4c1b3839d07ea0d1c93e521f81fe144c2f2925b005a4ad490f92b0a56b0bfc18b877125670b840388013148a0b42958d25b005a179407f851325394abe0a48a0d13e54a8692d81d3005a179407f85131b864a9c9508e23045a03d43b982e100e203c400b80f7012627bc4fb8e5905a60fd49569205105220ec3968a36a55b20bc51b92ab8e56148a950c5e51b864a9c92d80ff008a183495080f1214e4aa68fe8a1aa54f0bfc18b893910024a9617092a380e217b2950c0ff24b6011409081d3005a1794289929f81ee4a76170929b80e2275c4f780928bcb179494cc225021a40145f5c015002e3c0a2f2c5e5253235cc5f591289ae70ffc75c920497d74a641168e231ae62fac7814d73a4b6179401681d300e2048c6ff8a0f13ea03dc6b98094a533179407f925b252a44a294bceb906c94a56090802d03a647f450781471bfe0d9c947c3bd24ff0ffc93eceb906bd37fe0a3836706de245c39a922c8bcb17946ff91dd821a450a77dc3ff077613426ffc5e5062e370c92d91dd1c4608b407a80f100da008c00b807501ee00b40e9927d13de27cc57489d9141a37fc3028fbf0316048c417839d24ce051c509893706ce245c39a8efb111937fe92d81d324fa27bc574927f07fe0eec90284db105220ec49b8dfea4ff496c0e9927d13e628344f78ae9005a048c4179267126e222c94988b7122e1cd4824527da4b600b404a8ed92425477692d80ff1b86179418b91dd07fe1834022812124ce24dc93e8a1b15e205bc949839d06fe20ec1af527da25247f601680712511477630681210eee498c1d58e2f126e285c3fe8e6b0e2a1c7c93e45e581fe179427a822524fe0ffc3ba91fd077648147df819709aa21148ee51fd9272370c306928f2526) (q (ReplayFast.packedGroup 6 0x124423b87ff120a22e44d152f383a600b430181489d9f3b3c39d8fdf1d9e1cec07f83fd24b649ec01681d305c24bc694191aca5770e9c7a352838aee1472820c82f074e0d52767c0ff07fa496c091927b01da20b41b7835314a2290c2d28e231d9e01d401a8d890b1203bc56b82ff05ae3f1a767d25b01fe0dbc416812307fa0d4c52986a7250539b6301814c8b4b01142d24e5ba0820d525dfd2a91fad16961d28f6f030f39b450941058b4a061c08281838e76060a082c1870b4a388c10f928d020a03b43a3851301fe2efc3b8872d1b220434036802306060b841688a411cb22abc55c8829105a47c41e186fb0a0a0d941b0844904f12efe2d281872489270641a83c325c5061e0c3873b1fbe041441a927b01da1d1c07f864f123a27025ddc94b12a61a825dcc25504a21b6407b85f08c9f24f40c4c8012549061e93d81050b4a388c0768bb900ea00d47678d890b123f7c53180ef1e0617c42f980ad0e2a1c6c11780e50d5e0cd40c48135030e4aec32786a097731dc43a3851324b600b40e98e5b0c3e4bc41e18eb902660d941b082e10892111c5dd8bbf0a522ee2978c72d0ee24bb272dc1d3005a1cb430192ed1eb20f0c75c81331cb60d9450492ef9cb2479a976c123105a0dbc37389ed028d4bae12d825501ee4b9e1028bea9cb705240a5812311270f0c4d941058b4a388c076874701fe2504082821f251a224c08692a51b671ffc4008db291271694922810581da03fc93d87711126396c01a81050b123f7c56b85f10be61ccc17288270de94b864d18abb1619396e92d81d324f603fc4a080ed0e8e396c92d81d3005a49ec07f8b118aee2c42449d27b0ee203fc4a080ed0e8e496c8b98893020a16247ef85f10e761b640834893a2e6496c93d80ff112603b272dd25b005a1dc4181807105c24a9416887ff148a17cc587c9f72319224e289874712821dc401681d3161e224c48e873b0a4600c446f8123105e0e9c44a8af30d4e412446e81ae96231dc4181807105c204224d3ce5b0135224e3b889411002138c45e86db134e2c2c5888ac515d228c47fa8893092a0952587c72d10563c443898af09563236c33845a581da2ac42d286050c122c3c37b92e101da16943048b0f0dee04342fb87ff0be2162493d874701fe24f49524b0f81da1694304860515622c3c8e252e191a619c2587c0ff04122ac407685a50c1249ec302925b127a138c5878075006a362495d858905ca02ba587c80103a62c3c39d8835119a42ec11d86710a3a115c23185e117bd2c3e0e988010ee2241497087d323e202341288a2d146228345888b0ea5c32af455d8a0d161a2c3e6d889a2900f47f4507461580e2366c70f8ad08b4b03b43a380ff24f618542d28807021a1bec2f885f7161e1622403c5a524b603fc076927b0ee201143a38f0914362a9c4038d890b1217cc3ff92e0a4fb2474916c83513812c3e3ff92a48df308240e9927c8b4b185492d80ff01da2ac493d85a50e762c3c08686fb0be217dc2bb85890ffe1be2587d2df100f01149548f088b4b24dc30a925b01fe03b4558927b1fbe2c3c08686fb0a0a17c42fb85770ffe1be448e85a48df3141437d802d126e1dc4090872d0df2286c50b8abf14161e5448089cf11a6180c0a4814d039e201a37cc5050ee21d1c37c89010f2a2ae477990190f923f8603882e11f292c3e7ef802d0ee2011409087471e12286c50b8e0f157e282c80c87bd03a63f840a383670a3a15dc587872d10a61e52587c91d2459185692d80ff01da49ec0228747127a200430a873b120a4b9c50d8b0f1e1204349778e831b4622fc23f89a2a5cf200449e877125cd185692d80ff01da49ec400893d008a1d1c975810d25da286c30a92ef8dee17c49528588a5db200407f893d0ee203b43a392e68c2b496c07f80ed15621d1c022927b25d60434400893d0ee23a0c6d1839d074a081424a8eb917d61f342908ac70aee16247168abb0fa6479c30a52eb900224f43b88f0914364b9e55392e186061f327f0c02d03a617947f08f088df324dc57f88d30df2273a784c1211e112bfe74184991b452ac6076804524b604843a380ff0c1a2ac439d882b21162bcc7308afe956303b407f89410c1a011492d81210e8e4b8457f8e6115e6422c178882910562ac2970c0ff01da2504306927b0ee2011492d81210e8e20049738523002a005c975810d25c2498c41d52eb875a3c0c077820505fe05cc7fa92e9954e286a973c8010ee20eb44a08905252622e45788af315d22a9c7308b0b0f9a05cc24189a2a4f73b641d740ed81fe3714910921d00a6370c4a0875b01da49ec10f928d1b22043400b80f1200a4a9418d880115dd4a9618192a4a5030e741d392e2a4f703b490e875b0e2a371407f92211282370c029854524f60434181928115de1bec18d85f10bee03bc2c487ff00da0b842f65281875a18144a088010e422b24552908b11264a4c856882f21bd49ee0768053243a1d6c6e280ff021a40142c380170be603bc410831a8e430c0c3ba8ff481db014c2a28605243a1c8438f87151b8a03fc91089411b86496c97080ed24f61dc40c4802d03a60c0c03882e105a217b452287ff13ee47242f9418980ea40340c48f0281db496c07f8dc52442370c90e87150e3e014c2a2860525c21c8494080ed02f24032076c77101ee00b40e9830300e2) (ReplayFast.packedGroup 6 0x297452f8a0d13ea053c0078092945728ac076925b225207640168ed9100e369c0389065948a27dc7ffd283013528ae07682dd2251201e94c825181da201c26f825124b607541b8927b12160b7c21e8a591cb227645158ecf85be3a261fc80711d9d377e506814a97b339648854a2ba01a048c0a8480784a208b471180ed24b607541b88a2b062e03d4078921f00da01d407b802d05ba024c4fa8a5f230e201c8024a2b84a208b4515851301da496c0ea83710e8e1dd416c802d03f20b746ee90051216377c09983bb1f5637545e18bd905060bea6efc72d05ba20b41fd8f689bbb01c49694a2b84a2388c076925b03aa0dc46e29221243a15148ab8dc31056181430188bb029628243538ae915ca468c42d8dd30e5a2682403c90b218909466ee80450a26496c09080ed03aa0dc47ff890b0e5a094416f880709be10f452e8a0d1bbd201e07682df24b604840ea8773062e201c3cb879d0ffe15dc2f980f7259a3622403d25b0242075455e8ac3141a29840a3843d0056139496c4251a4b603b41b88ddd1ffe1cb4485812103aa1dc440384df0412377c5078a0b157e28ac12a82510db203dc7444807a4b603b41b88ddd1ffe201c015802d00ea36247ef8589015e17cc5dcc73f2451201e92d80ed06e237744038fff20ca0ef475c80450a2604840ea81471412283c5058f1d157e28ac976820525ba1f4c272857717714bb65068a5d141203b448589d700da4bb401a8d891fbe162407880af0e7e0c2c17a52eda56a0b8c07a801f19c53ffe92d80ed03aa3ffa832cddd0e8e144c92d812101da07541b8882b1ffe41946efcddf028d41963968aab14113ffe0909129005a47f4786ca0f028d201e6ee925b024203b40ea8371105a16947868807105a46cc48582df07f6292e21d8a4b06a5201e92d8ddd0a2603b40ea8747100e1cb43b892ed1bbf00ac0169124900f44a44038dde872f0fac1cb4f0d8c1a3c326eed25b01da0dc491080530a8a181490e871f0e2a371409081d51fbe00b47ff877505ba01c40a380f70a46282400c801717d639640778da71bb93ffe090802d028e283c4fa82dd00e2024a786c121221e0eac52990651cc23c32028c31500a23ffa928c771127a49420c4c93d0e8e0622744c5f70be21ffc7445303824201144eb5301808a3c2297fc0751b1205f478152fd943a05ca97dc3ad25013d2e1bf883b06061c847a58a3ea5f3183492351cb8ef601f48e5497392e61a444b652f785d60b1a778cef109394bd61028278a48b0ff4181924509454bc610282091c463c0a968c6fb214949167a587cca1a30e741d290d0a3e70e2443750e98d8e25aa53ec1d32509224e41783fd0ee643a482046c995d639ac0c1c3fd2081041675b80ff9dd63a0a076c6c925a204140c18f5901da144c07f925b005a01c4449873b14fa270485f8121008a0b843b989df14820b4c1b1852294fb060c449837f10761b2407680ff24b649148f981332502491c7e291e714822a9453e9265032d29f60c1889306fe20ec92d80ff01da04148f9813306c21b2410f873b123a148c5d788d914f9499649d88bd111d47ce39d91fd075a18348f98af1215a08ea922c18311261f728f9d1fd075a42ae50d8e82912704140c18f590d9203b407f925b11261d4475c8fd705c242ac7118133043e0f0c1b283611366062c8f3843f0892065c3028a410c062a5457091cf12a222b445b86550db247ca8e7c72d120a473a855c77300e2496c0168513024201148fe89df1436290416982d1091e12240b44fd79db246f2449c0710d9203b428980ff24b6370c4158893248e3f5c17087730e5a39dc7b48aaf15d629041688491091222527ebc6c9248929f6018803b243e0c3c2934893824201148fe83ad0c1a29f20c1c6c9020a03b407f925b07fa060c03a9129006a07ac78c80ad015615dc16b889325812efe711821f2519224e3b981230a2620b41b7872d06a629445218abf0e260b3c3ce87990e920bfc48287ff12a21fe20c1c0ff0d9203b492d8bbf1126060c038802d07fa048c2898045074a47f493289df14361c345208e8305a60b8485a4893977e03fc08283fd24b6048c36480ed1b8620bc1d390411cd62bac4498f47122e3f5c92390aa9faf45cc4488895116e22f449b85051e6b203c4e6489387fa048c4499040977f03fc1fe925b02461b24076882d06de0d4c5288a43177e01c479a92449d9f1dcc1694bbf905a0ff4091836f06a6224e8fe8a508d931b2439d8fdf0d923b3c93d80ed01fe496c44986f91381224e767927b05c2496c0e9802d0d920dfc41d873b01da03fc5df81331f8a0fd497846c9a4f60414767877301da03fc92d872d112601d401a900d04123f5c3a88fdf1b12162438b8ad7015a298c2f8913108ca11642718905182a1b2411c52c3806a4b0a8f4c003028d3f5e2898dc310563f5c50f86e6a01b3d64099900c912749ec0828ecf01da144c07f925b03a60b848f487511d72224c37c81330786187c1b2836121f6111c224844b120a2f0a449c1d3005a3d6430192f525e6052c2f2811f11254bd675c8a09141e3c7472c91fd1b4a479c1e18364a3d301c4170872d0ee6370c41585310dce3da45758b0d13f23d9c97a91e909120b427b4c77300e23da437352f59056370c170925b005a1cb43b980710dce026c0498f670aee03dc16885f3227e))) (q (q (ReplayFast.packedGroup 6 0x151204ac251075e167c3a385130a2a49ec3b89283012a0c147ef8d8b0b121cac38c85f3232e1ffc4168cdf0f9d0256941927b04a2496c016806f012a03e46d983050ee209441d7859f00861d1c289851524b615ec3e78ac91d9614e46588d7322e6065a94ac82d155d4a0e96f80f7012b49ec12883af0b3e010c289851524b600b4037809509ea088494a9283032d4a561e48d730246277c5878a4105fe1f14268528384a20ebc2cf80430e8e45cc29c8a7b1c5a4c62925c82f11290256128925b005a49ec1d781d3060a02528afc9370f95025603787710b3e010c3a380cb13fa39444f88acf012602543c887cea073048c4ef4cb182462a3a5ffc9ff1d9614e2577ce590c471dc4039830505be0b422cecbff017a32c22a2c06f05ba4ab478343af8a8a145471985470e9e1c54128925b1fbe00b403781d9075e0b8c2ce80930136430c07b85770be217cc37d882709f62bba2cec5151c66151c38a8fdf0a8a4c441284579840615e22a2c515249638cc2a3871f232e20bc2a286290c46455c8b98251262a4b1494182211b6616748af92948b3b13d437d859d0be209e42c2857d2071457e3b88745234624e45788aa70f9a02fc8394aef9b661454110825100de38cc2a3875b24961d1418282e10bda24dc49c8aef063a457c26c52958a2a4a0c9628e330a8e1c547ef9315249636cc128806f24b600b43a2830505c24c142f6857712721bec2f8528384a2145471985470e2a3f7c037924b0e3e465c417925b0246455c8b9874503a603e498b8ae923464a0c94a52c58a2a38cc2a387150e9e1d6c98e8523023200ec962531d81ee094428a8e330a8e1c547ef806f262a496c98b931b9cb24c6294ac02d012a4a544f98603141a2474942531980de1dc41828f3aa62f074c01689ef2506025298ac5151c66151c38a83aea58b046c962531390021f3a6a3ceb91a8d24fe03792ed1e0d16661bf846a8a2b4b7c93d859904a214542bb893e8a2b094428a925b03b249ec171806f005a026c988c9ef257b39647835239919a19c28ffc82d1683004c51b457b93fa2b1c3b8857b04a11686037802d0082074c07c85a120212a7e3029173247124fe28f80151d7e1c5428e421d83be087236fc06f005a01040e980f9231216868ff80948a2b49ec28a92df0b33094418280730ee2010492d8121005a0b841688a41148a38b44ef8e51158e1c2c8c4857b81964c3c3e7451584a249ec2cf85a10b324af48b392df0e8a094418280730ee2010492d8121005a0b841688a41148a38b44ef8e5113ee2b1c3828515231213d498886f70aee15ec2f885ef01ee1ffc04987cd03a224fc49c868114de2a7c27586df16814af696f925b04a20c14039927b0ee20104090802d05c20b445208a45141a277c728870523124c442bb9313002a007c9608521029a1c6439d836706de4af2989c251008201cc182927b0ee20b841688a451ca2462427a925b005a048452089df0e221c2c5528ead0b3e3afc7d993130eae05ac0b78205073a0eac1ff84d0a62709442cf8ebf1f661d5c3ad91a315de0c72988c251060a1dc403982e105a2396455c925b005a4c143cc930f81ee36ca783c06f060a3c1a986c2d70bd94b0630192c0a5430d9c1b892a0a6172a9c33e870b0f9d4c2603980caa60f1c144eb53058ee20c1497252ed80262912969c2dd01254ad60908e6c961f032c4ef89fe84a303b492d8b0f03b20942763ce23062e3b1a7e3c2ff1f8d43ee3a890faa42718140b551d1907638041b083e5058e1cf41465093a12649427ffce2d23a109461288d8b8e763f7a587c2510e763f7c93c825101da496c58792b507f20b8c01691ac961f362c076927905c6496c0168251062e3ffc116877300e24b340788b0f14893ffe07692791b163714171925b04a21cec7ff4d8b84a24ad49698d8aa08f1294251839d07ea0d926eec36907ee10ca6c5d04724f21dc407682e324b600b4128822d259a377452289f72426362a96ecf1d1b45426609083692131378e02283ad1bc5411e93c877104a2411c95ac5770ce5411e038925b024203b493c82e3005a09448d692b501360fd41fd922100a627bc4f9883b1b763c7472c8a0d05a20bfc82352d9802a4b02969c0ed24b600b44d3510f905e443a966c07105ba313c96682d2a4f3094493c52b58a2601c498192b49fff00b42898071260627bc7ff52cd87ea20ec90249a79b4e01c416e89a6a56b27bc04d520d8e6a4832823d0471f8a0d7c011839d01ea08140b65191920226a652c843a900f04cc1b0425181da201c485825124b60dc408682df2322450c1fc8faf09c237ec52d8b0d256a16242f985f10ffe1b6437b88bf13514ad60768251021a46448a183f9100e0b7c92d83711f5e37ec52c8e591d9d4646128810d100e464403a80351fbe162439985f30be202bc19d88270df54646076880712161dc439682df04a204346d987971586298455c8ac524b60dc40ec843b087a4644914847b1fea1f343a39220a32303b492d8ac113ee09440868807044a2fac8c88d8aa533181445b8670a45310ec23b843c9b170b8c0ec802d1b16026c07b800f0012004495a80f0a43b27b45734a2b9bbe2902403c0ed225228ac16e8dc50a26201c1fc925b03b200b476c825100e2148c28e8577013627bc72c9303059a087c17f921ea21707640a550c5805a) (ReplayFast.packedGroup 6 0x144c3058eb523561f0c1534eb590560eb41ce854d0e92144c305804100e6180c090933722523f7c3b9854b0e5a1c5453d8a17155e1c4c8d08539220e368c5208ae31af203141028d851d694cde09083ab075a0e743a4860b23fa00b45078a1b15e24ad49798da31e220dc4102893707fe4cd627a84d4a6671d243058e3915e22bcc7078e611d060a9e3a480430a72371c2ca82a6a66318143038a9aa65f0b5c166462d8c5a2c0a96ec7470a7145ee09181cf03d60da41fd834d1fcb3f940a548fd91fa1352776c9e915c93ad627f915312b21dcc75a84d49bdb22ec41d4d9f80e6394c1664d9d806a3bb40d4d0150ab6007c01a8023265637b46cf85250e761c5c38a90150a9a05e408f81a9263a29fc6ce8ec714363c747078a911b9e09d475b86570b2a1d248bd4d9d9b3e007c01a8023265637b40d48a7f263a149439d87170e2a314480a854d02f2362405681cf1b3a3adc71587090e8e1d248988f031b0a081496e8adc9b3b007c01a80231bda29ec5418a0b143e052c6d28d9d259d23060e781d511814cb672c8a84a65740542b18ed5023e05e401a85250e76367c1d28df714a63984741932a9bef20b46fb532b803e367c98e8179023e3b1c8f08ea69b3f40546cf855aa6532764992cadd10b5367e01a85250e7604cc41681290e56314480a81790046007c99287710ec6158c50493291b3e02b2992c0350a4a1cec094813306de20b480a8179023e0ff41a98a530d4e4c942b19329839e00d4292873b06de4c9e53f814aa64b047c09980350a4a1cec416812906de05e41fe835313b22b745288e0f0e2e1c546289015004602b42b185d31b12371c8988a7f1b094c8e3a888b09c7b38f40635321942620b41b7848b06a54c7e18380cca63b1814305860916053b1e106804102d5367e3b885130e8e28dc6c48e511d92367a724ca0d13fd2776226845f06bd0e861809316854b1dcc180807313ba392a0bcc0350a3e39240bc83a1054a1d444b287191d520f1c01a80230e2e3b1c1da806b1d494c5e03982d09df31d443b5876911663daa0bcc1791daa01142898c51006a18343a490150a9a14dc53d854b1df10e8676a82a502f217fc1d0896512d218e21d0c3a10cca4052365ce9f14250e8601a851f054a17fc76a81790c621b2c36783a100e631443b986c30c0a008c01a93170ffe3924395873b05b617ac40b890505fe02bc16b8f94a62f01cc022811f0ff20bfc2a885f4a61325944b486328743008c00f83a09d8f0c3476387f49dab00d42ad851e90931cb48828e9f02a11a367078dc6854b0a946284635860a4c222a4c3ab105e2242152c035054a3be2160cd891e050a9616081a90ee205e4011801f006a1cb42a480951f6615342ad8747008a14dc5418ef3143e2a441528ded105a18d2152ce8320ea0e7445b88bb117e0a922a4c023003e00d42ca85491bda29fc80a854d0ab6174c13a8609015a29ec77981cf14162a440a58657109218d22a4c82d0c6a148438a85490a261d1c3048ed720310b060d4877102f2008c00f8035058237b401c882d0e5a147c31ac54d0ab6144c3a38ed71d6d0b062ff8605035205e401a8a7f202a15342ad87471d6e18d43188ef312ce1a345488eb9077a195c45b8ed5115906a601a85630a3d069e0d382c103513cd61da895511aa22b2763c33b068202ba0bcc0351df240540bc85628b47256427b891f1e69152e3b98e7682f304a409981790a964054011801f006a29fc45d85a31536181c7638a7b14ee26bc3968c509d8f15347158dc71d8d39be7378a1295371d4c54d45a382f2152c45d8133105e04a43a2803514fe047c628836f0ee21cb44d78add15ca168c3538007029939b62ca82d89bbf21748828901120a13dc4ac89ce91d7144c3a485a28ec7144c3a385a28a9700d428f801f160604a4099811f079200d42a6854b040a08b411088eb0ec622dc021854d006a39ec6e78a7b15063bcc5058f431522377c19388c906de180c736814b0cb6000c12580c89bbf15342b186db0cb629fe3018ef88a97153400f8b03079200d42a588eb0cde1dac1f987631b9e29ec5058ddf108e3be2475c3c9115e24dc4b28e7b11d5152e1e4801f025204cc0118a7f115e152c4b24a7f90c24a3453f93170cdd152e1e48e63115e24dc2a553178c0601ac01a876b07e6218442384ff021a39c44aa84d509b22b5c0f583f5062221ec17447638ea225943b14ddf825204cc01183c9064e398c464886106de180c73881cf029523ae3a38dcf1d962b2418287750fa918de3b886368a97008c00f9311045a152c6c480ea8a971d1c2898133004e00d417f854b04a244a4290859510021cac38a87171d2623aa2a5c77505fe1d1c0948133004600d46c4856305b202b42ca854b039e1f54301836f1bbe2b2298ac58f0b021a82988c757260b014c54d52c58e8e373c74d87d4a55b167c6e78e9b0fa14a0e3a2882f234549e604a832324f147fe3bb8f6aa22f313c88b432386460aac18f4eb19ca22b3c8004cdf8cfa286a565c3fd15952ede5218eb091070b1c293837506c115ee3b8859f00861d1c289830505be188c5208e591c5a3b2c5578ab9158e14e47e487d50c0a220c821451580e62eda04ac09525bd0ebe09191fe812b025493d8251060a09441d7851501f201bc2cf80430e8e15ec7168f068a2b496c0ec8251005a)) (q (ReplayFast.packedGroup 6 0x459649b893b22c94f0e30680450e92094c2f19018a7630114929c51322df29ec892c071210300b40908a8ea0bb20bc49d83fd24a53eb6112905c9e8b1d2430690191c2215225a8c5b927012d363a480450c1a0eac129865f9c2222422f1c54d0ae31654128445f86d637ea12dc93b20823d14178412f8ae204bc00a9124825f1bdc9d881d30dea1b649bc85e3025e139407c806f04b600b422f45e381f2178a2b8c6f727624de437a86d9210203e40e985710bc73eb451489fb060247ba2b8c6f7276242040e980f9005a01bc37a86d9025e15c422fca2f13ea4b4a097d16f05ae1bdc9d881d301f200b409793750a264de437a865f25361ddc40881231eb20ffc8cb835d0e32117c22984610f56178c5a78b51132a2d328b7c65f0eee45ba32fc6f72762074c07c802d00de04bc9ba851326f24a74170811f0246024c95b865f13de20ac3969370a2df1bdc9d881d301f200b4037812f26ea144c9bc881122de27bc4eb8123232e1c642c387aea2df00b476c8ab68ae3074c2b84fad89c6082c12b45818b0216ac3bf916e8c2704cc3098fac827f04fc4ef53c18ac64b7a995c58926554efe2d58574a103420400b91258ac644929deca4320494eee099818b20420d929dcc5130e9220bc51b53b78ac6362a840d0810b1200d47e9932b0e3600a2840c12f02663d6484044e789060c9427353b590563d4a9d9c3c31d724c8a9d8c12f03214ebe2f485d724b5425e4b29096a75b0eec7d546df8ac64e7a097c6df025e36f49d5c5b124b504be36f812f26f21d2430693a920322a0c7a186f720224e929d4c5950ac6496a9d2c563224d4e8e09383ab02e54e866bc8ef124b5458e2d88546a1a31c647e9c5631fbd3bc62a682531b7928b63a989e18b62150a36fc6d90dbe278451686f7040e03e49d049e18dbe00b40378121025e4de436c89df0a261d4c37b85b11cce278258cc30109491b7e33592de8cbb1dcc3ca87970aee0b5c16f81eb0165094e3a4860d0a6d04be3a88253119a20d4097896522c504be32e8253106a233437b82070dde1bd427181fb0dbe04bc2858b19217e242460a89310cc243aa097c0330dde1ba41c781f102ba21c409789150cd6078236fc6f70dea138c1298835119a081c3a886d906021b7c7788a1b1e3a3ab45218a2914ce3f4c0ea90d1094a24dc8b1c661115543461bf8835073a09fc1af8a6d21613bc67ee8ff90c0a0e7499146df840e1d4486883fd1de23fe232ec253106a233437b875126f21bd432e88ab264624dc4b2839d2751094e37b82070dde4de437a86d904a624dc4b2895d09c607ec9d180f90dbe09649d29163274e4ea618091d9a3de3d348ec53a7873a0e941be53a592022414408877726b10966090802d03a609645168a33141a2c4c6d885e5028e214c4d246df8aee17242ed83010dbe496a9d1c6f704a625940fd895d040e1bbc37a898f22c616249d1516389c6142c8b153a3931e25940fd895d040e0c049d188110fc624ac60453a38602263c0fd84e3040e4e8c4958c1518124e7419882ad06314e8e3bb820327373b643d7425384a64e6a4c7c901120a241c4088591131d094e37b87510db219749d1825324b619a4459939884a703e41038121005a074c1298a29145a3c745068ff9028e0e741b78eb91d514e8e37b80f9040e4de436c85950b9e172480889fb145247349d0c1d304a5197637b86d90c0a19744f0939fa4b617248e649e181f2081c0e989e11fb94e6e330866d27354e76198850ea7371d449ad88b327323f7a0f0d25b0b92175c0f053998b9e179c7b54d7d919a35f29cbc7731f294e56362925a8803233441a8f5a843b100410e465f92ca1d44723865f10814e4e03989d6a7231534894538f8cc23efa7c4c1351f114e3629889fca7131c549c4538b8e5a362a9c4c7170fe940d60e9802d20694e1e1ce818a9267049c88783510eae186c499423d91a608f29c2c91920114e0e0168577134d4e063358250a6ff24749a8537d8efa25344888843080e23fa9bdc7510fe93e661b58f9902a14de6021804126e944e60209138a6ef05c429153758ea63af29b9c0330a3d4dc63a48aaaa6df120c23c82cca6db29549b5c3fd26c94da61fe9367905a4d961b79360a6c7144c3a48e76a6c3048c1a9535f85ae0a9410152a38f561ecc3ff82d706064a8a9aec61b26214d6e38a871911554d6676c87aaa6af002414e4c0f9dba0ddc7e248938e5a224a425cc13181e212c60a53559db238929a9c90b0869402638a9008a6a30dfc41d8870a42f3f1470a8eb9073a22ec3038749242d4d3e13d83931eb14d3639280e4a69722841004c3f84fa30fa4a7c50504f123f680786a10e52253c47e5349948a14944fb91c8a68f0d9c8878384a67320ec99c534580e21dd488d829d09aa13641fa82ff05a94cfe4168127267d4d0e7358df89ca701cc3ba8e5305a945de3969176a6832b7442b533f874a3d1a99ec06f267700b46585339870a21e299bc3a51b0d4cce35a892a9e7b204c3bb875112ca3cf296dc82b1282222a8d0c8b710ee08ec48e88bd10693ad601c85771ba20014007811f024e20ec73e838500c2073c43c8fc501360b7422842a78a9a0a9c9998dd11b164aa474142a78a9a144c0208073054e37446c58673024247f401685770b0e286c4ef877305c24b6c6d18a4101760b42153c54d0e92) (ReplayFast.packedGroup 6 0x2cd267dc55b24b5094e022825295970d143bb81a1031a2cd43048045102220346798cfb15223bcc29b8e2b0e1246dc5658fd699f7011430487510ca6195c36c88b7117e44c44a885951c5616e43fa904b15060bfc1068f43143e0344007816a99e73b642c38dcc966b156c9d54b33861e0b1a565c9d91bf120362a691aa87a7049c77e43458eee067c0ce81a1031a1cd41e98751106a48f498e8345073a3cac394812704fa0f346b58f3d008a3b9461f816f101a286c85b8e0f169d0d161e990bf031a06841e9923d263a20d43a88777033e06741a288ad119630fc89585bf810637421a2d01b12ca0e9459a883512ba22741a28f5a87a7067c0d0818d0b7e33c459983d28b7f36d43059209008a3b941298a7b150627c450f8eb502dd0f4e39a877719e21d4c565872907a20f4c147883905222a6c31993090b7e1ff2678c0451dca38bc7758252959736d430587350eee1d4c3948839106e2b2c2df855b0c663b946784acb8ea620bc305925b20122b2c31986cd24e243246794acb95963c6a679c93b117a33ec67986cd12dd4026305877722a622f48648cf3261246d2599d209031a36d40cf827d07a6156c7728b329ad71cd43a990bf1e7a30fc40688cb0ab61db25d1c90710aa43bc4158e46969f01046e7827504a616548db46f79b7a44a237ac05322991bbe3a28941060e43f236fc07320a519ae3ac874d058d198628980452101175e0008f7e825f19ac09741778cfa283a00ec01d015d04be0bb812f0cc21ba46b54177825e198437481770dee175c07c90148baf04bc37a88010cc2175c374866d0dde1bdc36f86730a3e241401a8dd917462d3c495869f01011fb63f690368baf17a42eb80949a8b11743d84d2d8b2a034260bc073060a167c02180d0981b24144008cc88dd3176c2e480948cdb179c2ea80948cc305dc37486f7025e1bd4183820b0cc219b44b5869f11de08d46068d451812241460b8b5501f2314260bc5e924f52ff62cf8bfc981b08d410584e3060e0c8c5fd466d825e05dc19181770dee1bd40978c1703f6198449e83070cda05f466788b9208919860bb86f704161bd4271812f060e1ba4831866d0cc225cc4b588350c3e1a6c34f88ef046a402475e88b10b3e17141db8bfd273a3032330c66d20c61bd409786f702ee305c330861f02fa22ba330c1770dee1bd40978c170cda418c49e84e3270234fc330817d1a5a2204677538182ee1bdc37a812f182e19b4831893d060e3514667866102fa32fc4408c86a0c705dc37b820b025e0c1c37486f503f6305c4b9896b106a23bc46684e31c1621c439a87311002418c6088bfb066a209a831c50b271e0e3a60bc20b127a138c1838c17181635169ce8331055a0c82591c3fd06fd05de37c81770e6f158c339425985c63f220bbcd450dee05dc39b839d04b20ef459186df024e284c0e9836f005a418a591c1770e6e351412c83bd024e20b41ce86690df204bc9ae87470a261bdc37a8b23142629443ba87130e563f4a591c075105a1f9401984e5120e0dac56b80ad06a20b5c0e789d914b210f2334c5e90bae094212cc1770df21bdc09786f50412138c49e82590cd11be62ed85c904a1096636c80f7275e09646c446698dea1ba409786f702ee19a411c869f12d6070c34e8699037624f42718737184235149ae86ef270203a437c830319551be61f1850b0a1e2c8c19b8eb91e46212c05886f90f6130862f385d504a119a639b81771a8a1ba437b812f0dea19a412885d70baa24f427182091842304460b889f12d6304c477898d1829308610483e30a164f1c287905b16460cdc75c884b0f6224144008c209097115c2228fc48cd31bd4097893d0dee138c0bb82090e6e1ba433485e90b9e03c49e3884b1aea305a9e3c3e327394e3e1f781a5057a143a93fc8fb12d549a61b3837106de49fa922c4e5120e10e239bd26902ee04bc6a2935d0e8e1bd42b186df04a216542e492451412283c562863723fa1cda922c56304a217240bb86df0242491437b52699a8a24dc82252458a3e14746ec802b0032006c38c8fed028d416e00f905aa08b198482241779a8a04bc37a861f02ee24dc49e83c9208b19b4457417782ee16549c0417782ee4e026bac8ef12d505de6a2861f1c4604bc9ae87470dde1ba437b86f50b5a17242e78d75116e439c2718177208a22bc0c5896b11f623bc10280e9107a0d941818775248a0ff44c68c98a08b35141e1839d0dd21bbc30f85ad1aea22dc873812f26ba1d1c8228a13032105de37486ef1a8a187c00c8131026a1a840bb883d11621c5429050e7936a0f240988135115e257c3504d758b9e17242ea8d450c3e1bdc6ba9269136935d6097935d0e8e1bd436c84e31aea439c6cd532182464c82873cac7158a38b458589a51202241c3d882d7040601c41818f0a9aeb241431b91711349351609786f50e8a24e433582510b2a17542e485d70b66439c9e388b910564f249c789730cda35146a78d671fd635d29e4c0450c1a49aa9e3c66b04a2172433950e78cd609442e490e70ce54f1639a86a1215e1de43d550e7825e1bd449c866b04a216cc1788e23105e17243a288b921ce4a4c4468605073a0e9c116818b24d3006428f50e78cd609442e490e70e561472873c12f0e8a19ac1288aeb0b6620bc87342f1a78638441784b51a4d24f0a097c12f16a1)))) (q (q (ReplayFast.packedGroup 6 0x1f5c14a83c78e521cf41634351813a0784831818d054e25941d281271596318450d8a431cad0bbe7728e2a83c32b2c396809d054e1d440cf819d034206343b983510ffe205440c8817187e24144238b33080625940f084f505de134c45682ff06261c647f0928c85df13d459981270ee60e741e382c705de01c41708fe10f2e0bfc55c8fad008230da599ceb91cba0f046074351813a0a9c56581a106a231742018ed31cba43cc599890b12a2227c45f892d1a29100e0c683a508052cce1a88c5d1596027415381a1031a3b4c72e90f307020e741e08b330cbe182459a4b33833e06742dc87f9247a2cca62ec09d054e06346b784031dba1fae75c8fc4880706840c683fd24c90d4656587730e5a027415381a1031a25948788127105a07840f484f5080635ac02080730fd626e4503835106ce0d1c2338c3715722b743ce88550aee37346d593890e7e4cac18682f6986f3c7472c816905a208149204351905a0d449a04a079202241437d89d0937322dc45f86fb20950d4672c89d905a20d4417f91008fd707a43f5440388061fae16b82e1022a1d92201c4f5105a049c3b9872d080629045228e591ea2394455c835306aa0d9c1ce8e8709aa134c3ce820504ce089413182ff0aee01040398d2d0be9100e16982cf00e60bfc7d641e1854e0274878882d031a049c565877305be0dac1fd835314a2290c79c87eb0b72450a04ec2a71596067c0ce81a1031a0fd462e8965013a100c2d885b90c120784396890b0ee60b7c03982d3148239647658ab91c563c543cb854d0aee1ffc6e485210e664e2439f90da83c3100c2d8809d054e31744b28751034207840c647eb85a6445c0398f1888072b2c62e82a724b6153404e896507ea068420187eb0bbe17ac0b88dca8fd7242c39682df0ee6450c03982d31482396454a8ab91e2a1e5c2bb87ff02e217d46e686d923821bea201c09d18ba0a9c92d89650ea206840c6855b03c30fd40f0839d23f20ef20f0c83520363aa489784130d26411204ec2a718ba25941fa8751159606840c681e91e6213d409391dd008201cc59a860923f20e740f088351dca432c45b924314823ab47658a9502d619641028e2b0db2496c13c809d26a507860c681a107ea0a9c62e8f31166a47e41ce89650ea2067c0ce8c3703c2496c20188ad0e461c643939309140e4962201c1150ed6211c2c486fb2255078661b818d03420fd41538c5d1e622cd48fc839d0c1247740398041024e13d420181e912ca1d4408a89b9143605ac10284d904f207843f593989373144c521867d13721d962c480b083c316d408a8033073a13d41538f3103d225943a8819f033a063426c8279061a0c4c3f585c90de602b405881e1004a0bac41f82c721961d943944c37831a06841fa82a718ba3cc459a91f9073a18248ee807300822b2c3b9812709ea25940cf819d05c20b4c5208ead1d9605ac6e4820509b20c341898ea5270230dc71553818342067c1538c5d12ca2cd40c6860907ea3cc48fc839d15961dcc8ee807305c20b4c520804109ea049c756816b040a1364189819d061a3a944168f5106a60d9c6e481e90ea2496c2b282c7051a113c9a987230fb2432c29288470bb627429a9cf6b273217ac13c5309a4b61da47b55243871e1dcc27a81e905a60b5416b82e105fe13641319242a51b281c16351dd98ba13d41538f3112ca0fd40d0818d044a0c5c26c839d23f2170c8ee4c5d834206341fa82a719e24e9c62e9265966a47e60938609008a05bc50d8a171c1e39ac1aa8709105a3b9475b4c5d99e207a462e51b58a9a16e492d51759d4a379a678c3f5034206342068b350c1201148ba85b907ea10340c681a1166a18240229175054e2b2c0cf819d24b615348fc8cf1040a04340788beb061e0c5491e8377058e3a9414682f9236948f62b2925aa08b1a643184cf185be411467851f985be3a248dac5891d4d41165208e591d5a29640b6839d1ade11f480d836726a533c60228eb905be1dcc3a882cf148238b47568ecb15c229940b6853719e20e746b786ff0e1222b480d8367116e41128bacacb05be1dcc0c6820d150a01cc180865f054a291472c839d1ade16547288a591572406c1b380c70e5a242c6fd80f70f3a205c37d8ee98aee17d2678c93712a21384251440f8ea21df44ae91f8881b103434f840e8cbf08347748a84854f2cd40c681a115960a9c289874904a629ec2a5818d03422b2c678865f22ea0a9c1298a83143e29ec716804507ea182c0cf8db50106406c0b6816f040a003c7a4820d021a3edc94682e11f8e03c27a4c3f51e920ffa8bac2a704a62a0c50f8a7b1c5a1d24022851307ea182c92d85b914da152c6da816f001e3d22153c54d24b616c415385b88cbf33c476e818d0342182c56590630cbe153492d85b10a2601143a48d7914f6383c8298af122ea385232fccf120c620ac0d088bb1dba06343058acb166a094c32f8a7b073a414c70a465f8e92197c129512b902e17d2831cedd10760e147e24cf1831a0684831925b0a9a33c42ad50fd821a0ff48a14cf1905e33c445d8b4ca0c716542d88f45117633c2829ca771cd60d9c9a3910f0e5a22ec4158ed3208b242c42b50098ee6313a77ec91d08d535ae1fa831707f63eb2565c1a1031a0d146b58aca9d6b182c1d692649ad72034679860b1176195c5488ef304a6) (q (ReplayFast.packedGroup 6 0x34fa5c8cb9106660cc419a8ba117252e466638b8506820cf4665899f19552d1615f82bb108e22fc5d48333199d2b6e3d8845101612a8e47d90e895371b5436987f8951b1384546850b19460d0c1808102951b0fe408982bb056616442fc80b10f6217d404181e703da0dc4494839b11ea334a545c777082223d447d93890f5928ee1b481231d260d4a51cc8ef12621a0c4b74a219d7225267a4836492874d8c53d4679929219e44a14633806a02aa2ddc77f0d2a1a3c54d85bb0c6622a43fe494f8c424c423f3c1eb129d1f061b388708f0f11ac236838d05ed1d6e03682e101351d0e30186728dbb1c0c72646bb8e76382a352c031035518b61828e528bd338cc31645a78b2a392a2b5c37125690dce02c875b0a8d0ca683d8ac8853f236c9a8429b8e8e370c9ae42998e8a2504952426b806a2b5a131c77100e60c14168862305ae07ac05541dd85ae1b7a06ac12f11b6035206cc72d1216336a06bc20d263d035627b89d481870a0c43a40a5806a06a4014409f874e4032048c73506fe3f52047c0450a2645bc9e1406983ba4ebc0da90d91a7234cc2ef85d30ed6346c690856b0d76024419c8069021a362406b8ca90f820ca43fc85a715162a3451c8adb011e30541218be107e619bc0ac86db19ae0a6c14f895110160be4473829906e5023e03485d31a42177c68d856b275e34cc35d81b51a72035c65487c10b4e2a3456d8a3b15461fe449b8329021a1a9406a85e90dba0a7c4a8880b0f0e4cc43a1855b00723c449b18aea80d306d42ef8091067201a49d790d91a662d0c047811d013e02940538be1048630541f98ce7035a04a40bd8028811f023c1358be08123346c69c8c5f0f221ec2047c5d31a42023c65480c504c63052047d25b0bbe346c08a809118be046c9d781b521b21dac034808f19ae0a0c1f682f301b20b1c2238ed306260ff4682408f9a3604540488c5f011e01bc08d80f71a4a34ac06141b58bb217ac92d40d985e64ebc69987e71a3201a42f585d30ed634e469086bb0f7a1f046a08ca901ae04742cf831f03d236f42628be1036a341206bd3af1a662d0c08680d901ae034c60a824317c2054c0ab80288fcf15340eed25b0b9a47320dac6a9039e0fd40da846b03ba1f9c5108aa90dc5098e6908ca9017e098a1a4c2f70eed098e1318b90818730541fa82d7168a0d2469684c7098632a418280c313be27fc52080c905a616543b992668187010c06185b11a4134b616b8b45060232a4166831f0632290471682a90eaa277c53282f70086128c40885b1126e47fa1a4cc1507ea0b5c0058349060243dc0634349823e0d9c26184bf195233b4182834907fe0d8417c87230e3220443d54d2b87ea0454086806f168a02740c68041041a40dc1828a411952277c25e816119d934961b381cf1a0a10842354871a03a21c2673c12f0cde17ac86c45e981b6094461b86db0bd234ca61bc56304a125b635786fc82eb21840ba8c36878f25b444f8ced112e226c47d8ce51a56339c8718167074a0f1c60a4ce79a5a34844b6859f12c6339c10590211829339e696804311f633944b6889b1ad6227c6768d2b126e0fd467380f7022a17a40378d33060235bc0b381970c7a34926b7d0d7018d35ae6908d2b1b023462696c96d113e33b447d86d112d61fc46548495182a071c11a826319cf2e444b6889f19da23ec6968d6b092a02f46548ce71a4135ae47d896d1a5a2e4444b889b19ca34ac49b83f5116e2d0c60a81c70daa08fc4b590e31ad6348429480bf1a3232a425187e90fc641a43948b0b134a1b6428b85f49ad734ac6b58d250b9e158c31e8d329ad735ac1338d329ad734646958643032d34b644f8ce51a564c446758c15043e089c304896b0cde34562dc825099d733b46958205092a059c6548e230316008c7818ce78da225ac3f8496d91f63394695896f12da1b4436a8d21182a339c5c880bd1e360944303866e99cf23ec4b786d10daa1b1c6998ce7182a1b6c104820b04a221840c84ce791f625bc3688d210daa30544b68ce51a56043410680c519521fbc92390e299cb1b344b7889c97432e844cf8ba498bb0c1c0668a0394061f4261bcdc900512cce3a990e2809f082c104804e959702ac2ef80b2902b210c7e2473d87ea418a201c38523a50f1e36a902286a31d44407911085df22fc4238d3d066e31da0f0c82d0a9d067e17f8773262d06761fe91f8813b02741538751034206340f09063024e0d442018041078e06745998f6b0ff21dbc17f8073166a418c093860923f205bc1fe83fb143607a427a838f148638d4233419d878e0634201804106a202740f09063024e0a9c41a87511596067c0ce839d074a432c7548c37119618143b9807305fe0c3418982c70e7a00dc1c8828d05ae0b445208ead1d9605ac10284d504ee13d413982f90fae0bbc2d847d78b1217d21e3c351054e078441a809d20c61d440cf819d031a205440c8c3f0fae0e741d28c3706261f641e34c3789a6099426d47d7831a100c020809d03c2418c09381a10fae2cce2d886091dca05bc7758e2a8faf078492d85dd0071100e0c6809d03c2418c0d0810d0b7243f48a183a524c90d4615381e1106a02748318751033e06740d0818d12a225941d2835107fa16e48fc925b1e36014c2af88a9113a2cc4675840319d2266c4cc8ce504ee339a201c8190fc6) (ReplayFast.packedGroup 6 0x46c2f0824724fe25ac47c88ef06060b843278c2b084630ca123c4e309ba25cc34886d50d8e1b44366827901e20c1c123899d132e0ba45aa8c09180e300499988cd0c7a1672174c30708fe08345c185e9113e167c63f424781e22dfc60180bd1965086e04483330662091c27184e10aa6091c27084e3010202241998331066a086c0e781e9005a0ba493f896b11f223bc3ca47a989c6311c6398479132e2fd41308c6a8f2b2004170864f188e31cc211c74107fa241483f42e9866a0ccc36386d1162217d2123c08101120ccc1988335043620041708c5a843720042f08b8d05d2108c0f5821b1a722414123927f1a022c8c23442478daa1b1c60882471a5d086e10d88ef1a5e25ac12386d51821108e4848d3911de1ad449842e98bc2316c5ef900b0f2a49fc17484231a011e5636a86c70da2304413c820b2299178627184e10156154e174846f8daa1b1c13c42e9a4fe25ac0d9c8ef08d9022649e8081100202240d9833306620cbc19a8d4b174a31d469d808d015602c20d9c089127a020440082e908de06cc05880ab04d60c1c665833f195511be49e808110020cec1818cca836706cc0408801127a0ba41818c35011a2e12174c10f06820c1c66541b3811224f41818cae816b01740468b928157138c27081ea81130c0c49e808110020aec15580ab199617842ee85cb198e09440448cb90b3e02d48b3915707aa0eb464340b58c9232ea055c93d010220041998331066a2e9469d84e301561be42e48d5104ce02f461140ab927a0cc40408801066a34ec27084e3065e31d419982bd1f3e02d42fb82e1064601d40f58bbf015619bc8428032816b24f40408801066a0cc469d8d61132e35a47cf84e30aee1dc42ca85c70fa202245648ac7154a2aec3ca87d30e5621a46ac85230c9200640cb827f1dc1022665683351a8502061748821010204bc04482e7016a1b1c4b5821b0d121ec437e86f90646336a05ac58701120b9c040812f10420ba4181893d057e0aec6f98b45108e22fc07b8c791a9e2f8404684e30af10226040882105d224f427083f901120ccc198832f06461be43d880b505ba02c410d8d0711ea06ca10dc6c71ae902d602e8aa3188502261fc808105d20c0c49e87a7066e0cf428586ed04e249dc16e8c2b24fe30d2040c82105d20c0c49e80b506620cdc19e80811722331c61a8ccb1326334404483f905ba1ea464d40898662140c22e824b17a1020605a833d066e0cc441082e90606154c2818089113202041fe846f1861022693f821b0daa1b4407880f904162d52040c0b50aa6140c1748973067a0cdc1988821060622641fe8eb908de2dfc409858b0b2202240408bca88df25cc75c86db124a1ec42c5859108de020622a8f631f8a020476e446f88de3b4c0e98bcd13262f3a492c9731d7224f4439845d08ae212c4b5835f003e008c09984ed0daa0e7474880eb008a476244ccc93192a2dec4c9824b193211745e34553816a0cf419b833110420ba418183f91132154c6158c9505ba264c2c880b1193217d42fc86b511de24a4041489985d20c0c61882dd151902d6174893d016a226427083f91a6a154c67f4899816a161c409c2e710420ba4181893d0f622264439896b0daa1b442fa810f0666046c1058c02816b20841748303016a204c93f86d50da2161c2fa810f0666046c10584e317f5204e40982e9060624f42c38899972203dc17388211be617e45d085628437164456d40b590260b9c41082e9060624f405a8b9101ee0d0c10d8d3b1332264c69f8d41122e2e8407b866f0b0e17e210dc2e9064624f441082bf0576138c4cf89971f3e344c6b4847908ea0ff44928873122e308c67c88e3044e03a410d88991146472c83640b590260b9c41080b50da22634271811b15152636174882110260b9c05a86d10606263465283331517161c2fa498d85d2208440982e7016a1b543688a8b12e60c0c15f82bb1332264c4c6891718260ff46448d0324f2211c2b14c139d720d947e2889f0786118c6538c130666082413c4a8b8606007c0118a8b19b62fec10580f49517008c00f833306463c0a4c6cc151a7a3414245889f19d902d605a8d1a90272084174893d09c20fe43d38333065e0c8c4098d071a02310c4c982dd1a0a16446d088ef0b6e25aa409c4e1127a46c493f8d3b00ba264c16e8d410f53164447a81b301611e9e1fc84e1060624f46558c890aa746c493f42e9857e0af415d82ab0eee204c174830f021e16e46f887f90fee03c438a8a9b12de23ec47787ad0f562a4c19b86f909c20fe46808cff13263412174cd2d09c20c04174833d022e0ccc19c82dd18590ba6174832f0eee34aa174cd2d07f21384180807310261ddc15f82bd05760aac545834316fa322416b82e9081a0b3472c8a590f4e327404584391202241c2a947a79026329415f82bb0f521e9c65491bd132626346518ca711d204ba545cd2d07f20c04409850b066e359c16e8c2b151607045d881d919e1359e3bb8591273534b63bb82e71a57204c68d4d25a18e349469b89871a6134964c189811a5d34866de91669a37161c9cd4d198daa25ba673cce7194626646524ce7933a266c6604cdb8236140c1a14bad8bf20cf408d81d7041608d45d645938e6a164a5f0cd3f0662333a5d4c5c50afe158c2fc4ba1857e0aec45f88471ace358c667899f0662))) (q (q (ReplayFast.packedGroup 6 0x72c01692ce8f5313840448081057a0aec3d4886708ce09e4097809d0356225c5fa8479188d225e270899b0de624ac4e0886907fa3122433c4e108c64ccc41a8fc507fa1cec59087288f5313843d447f189c223ec47787a988da1ea44ca8c4b08f22fda130c7a709c20cd419881f704361b543f8896f11f623bc23682610f52267c4ca8c6e8fe31b541028e2d14ca1e9c2708089057e0aec187807301021dcc3f787e9066a0cc419981f701fa086c4ae87f107fa477c1d28219082a2c84623899f132a266c6228c4b189204bc44b884710ce1ca23f8c2051cb22ae45228e511d721fc411f83c30bd227041b2836100861cb4482844b08921e745e185770162022c06347f18d16071c0dd846d08ce24ac1bf47a781120c3c03980810ee60cc4199821b126e1e9c629806716ca0b4405e8e2d17e2299436a823f094612940e183fd075a3ae482347a7866607dc10d808105be0b840f5876483ef086c044808109c61e9c1998331066a0c3c3f8881305be07da409c20b00ce07ec5f847f185c203e45b247a789c6086c04480810f4e30b440c834305c2045a3d3c4e301fa086c49b808901020cf419f87a70fe21a0c344868b1c6225bc3fb87230ede0b840388b5d05a203e45208e2d01e209447568a65040a08e425185e90ac60ff46d290468fe31e9c040833f067a03f410d859d0bee158c36d82e118611e9e19f850b067a07de07e821b03ee1f5c2ced25f025d07de2c781f7016103f610d80890fc21fc42ce80fd06861e9c409850309ba1b442ca89370b7216c4039820b0086392c87f89e507ea0ff45348899108625bc75c489989ba12941ce904706be11542764813811216743f8821b0102242416f83f9186630ac47789310d1610423d3c21b01121fc43f080fd068613742ce86d1010216e43d3850312120b8c61988ef0f2a24b449880830d161ac435a8bac8f4f03e41708b5c81fb086c040811705c20cf407e84e30235167604487a68a2f082c07c823516b1086e04483390676167410d8517060216e43eb439991de42ca10dc59d04360cbc19b833b0672022404082bf057632946518b2d19ce264c6538ca911de204c1cc85f50d6224c4495844f08c211946448c7b179232841fe814520c50e662da839912de225a409c867108e24ac2b186b10bf1145e04483010b720ce419783010556167419d80890bea1ee42c285168f731a6c3bf896f0ea21fda28bc33b0b3a0ce40408337043617d418082510f720cbc04482bf0576145c2b188130fee1c7c3a888e910da241486c481390260c0412880810672086c2b1855b065e03c410282ab0ee60b5c49b80890e461df44b7846f88de388c11480ef0d42008c30047b986720cbc4098301055602043b9859d04360cec16b8937011223bc230896f0ea216e43fb80f104a21c5c391877f040a17d4358892b0ab6158c11d846f19ca08a481987b89027020415982fa8b3b086c1978337011202042ce85e105ca24243ca8ca90f4f0c042dc479591de49d22f0c32f066e0cec19c808901020acc17d85b9060232945be85c90bc11676040877304360cbc19b833905ae24dc2ce83a1060238b464f8b7d14ca02f42518bfb07f20b9407c82668b3b1b1c097832f067203c42ce807501de005437c80ad12da09822cec08105660bec10d832f066e0cec19c86f90b7616746528b7d0bc332743c6808b195211945e445bb8ab609422cec08105660bec3b986c7025e086c197833706760ce416b893701120afc15d855312de23a445e86070d2e18bc694455381e2081409787510fee1c5c391846f1c4603bc00b852488df144c038804505d212249d382d3005a048497642e980e20ba41fa83fd06823a0c3308a1686833b747698fc485d34604169421b84360c04271832f0672022415e82bb1a2a0d0410f82e8868302740d5856285d316e407842ab8daa1b44078424789c2138c477846512de1b5413c421b89c2138c19b8339048e23bc232821b08de25ba10dc4e1048e113c10d899b133e0cbc1558cc31926227c23a8c80855702244b1875109c2091c2328461089e23bc10d899b01021dcc16b82e500e20b445208ead065e0ce409786ad125620d4155847907fa27047e2906306be368c00f85bb1ec10aae09788ef192e2dec5e38ce50116323c6488c8d0c7e176c64542478436266c4ca899f09c60cbc15f82bb198a333409788e9113e321423f82671811086e04084e10ee60b5c172807105a2396455c832f06760ce45c0821b05563324123899712de1b1c66042ab85ae2404232879b01162f32123c08901020cec1978b2f09c60ce46648905132e20d439d8cc1073232d41338c0484371384197833b0112020415d82ab11f623dc477895d192a332423a83fd120a320c1bf8fc507aa04ca044c0811002022410d833906760cbc17484e1048e0b9493f896b0606193c64a88f911de1d041fe8c0d20fd0ba610d832f066e0cec04088010606329210dc0890102200410d82e90aa61b543688341060e043c078434186820cf419f8cb518090d066528bfb193e0d0407880bd16f9154e174821b011225cc040880124fe25ac34f88ef060617842a9859d120a1e5419f8469164632223cacc9507fa270411c8209180916762ce8ca88bc3020440087a71212167619f8cc88aa7140c2368c2d08470b840f542e98436022404084dd09c6) (ReplayFast.packedGroup 6 0x42c2bb8113017216542d885c90086040c2c4806f0ee60c041708f7f054a03e41028503021209e20e4c82b1dc9040e04480bf01fa02e408585c70206020209fc9fb1f620272081c90909c215dc3b982df07f20e8472c8a59157210e478b872d1ba207642c440b98112206405f80810ff20cc419780b909c20b7c02e40b98216022440c80bf0ff20cbc1988081017204fc02e40b9817e022440c810b0172138c04087f90ee60cc408980fd020629041d0813f85c21622081c5db0ee61fe417f85771d5a3b2c2c48dc705c2158c2ad87510212040c7b582791ae205fc2fe40b9811202fc07e88190ff201cc0408773065e0cc417f810b0aee496c2c482e1005a01741d0920709c613845208a451cb204244fb8ab9013602e43cc89950f3902e60e483f51ea2017438187050e5a072c23889010f3626246338c3d017204fa0e5c36726c20dfa0e4c05d08da119c480879d0f361cb44c4899b10d231e20d9c367239e0dfa089c819066617343fc410b811202fc07e808102160cf419c81170236138c17088128217022440c80bf01020afc15d810b022617e40418563117e211c0d981c9218e3e7c4cf8d62839307240e581df1a7e0cdc63c41df98da0cdc69241cb85ae1e446368d4e8393357c69b86db0a0506ce15d82bf108e22fc040890509c224b41778d4d0f223592089c089021616d405f80fd010204bc0d984e11212044c10586fd0a161a2c35682351829044e2708089017e03f42d880430b2a0204379811300de0b8c2f0805d06621dcc1808f7f185e022c1388bb08227020448484e10ee60c0416f83f90742396452c8439039e044c19b832f191242f465441b3821606cc0e481eb0269072604480bf01fa0c0404087730a0616c4021859500de0b847bf82a504de081404082e1017e072419785e11756121c0458cae839301742438c6301162f120d9c12f0112042c2da80bf01fa2064040820b0dfa1a2c35786ad046a04d407c8b570a2e1e345ad413585ca02c2085c089017e206404082bd05761fe40e485f306620cbc097810b016202ac02e82df1f2d042e04480bf01fa0afc15d88190ff201cc0408773065e0cc40b882e100ba0e8427184e114823ab47658ae10ab6371c28980430ea23dac39181030216043c01c802d2071043e3968905105a22fc6e68854821727041e188471159040e1068da3013903f640c830f0b721fe205fc089010224dc10d80fd026a0bfc08180bf02161a0c344868b1c6225bc0d988190de60c043fb84e305c2043c078876f068608e428585530bd106ce05f813501fa02240e48301021d042e05f813505fe03f410d8089060206cc08580f1103207241348342839320642fa41b3826a0c0405f80fd0112167440c810f0be902fe09a82ff01fa022440c81b30b0a02fa0d9c68f0f7102fe0408103011220640d980bf09c604d417f80fd043624dc3b9830105c2094408785630ab60d0c07882ab0a1608144b787510fee1c8c23741b3817e040c09a82ff01fa086c04480810d221a2434b877d12ba167440c830105c21fdc12887530ac61b6c317860718d102fe081813505fe086c0448081039202fc47d88ef03660b8448483f91895072609a8301021502fe081813505fe03f410d8089010207240e583430a0624241718c6516ee02fc078825f1786076404e41cb811220620e4c13505fe086c04480810d6224c40d94103826a0bfc07e821b01020c0403a810301e203bc15580151c46402c05780ab03761acc11c81eb0396097c48481df18bd04d607e821b011202040fb813503920d641cc858f0366242416f826087330204044821b01fa07dc09a81c906b206cc48482e3073230ca1acc1131032046c2fa81b30f2a24241718c328227044c05841c9826a07dc10d80810ee6072c0e485770d66042448482619866077e47789308213073c0f581e900e200b408441cb85be108a0e4c13503ee03f410d81c9185a0cf419f82710be9072604484e10367206466d413583ee03f4044808106660cd418787e90fde1dcc03987a709c2072c01180270366073c05581ef03d2077c170802d05a229045228ecb13ee026c2bb85f50be615d46e386c712ba1a847b081351d26153a0d9c1cb0032047c00f87a709c20224187807301021dcc3f787e9066a0cc419981f701fa086c27682e105a2290472c8ab9036609841ac81c9082a04cc76e8041005a277c2f9835b8a26156a1acc4e108da119c77389010ee601cc17082d114823b2c7568f950bea17cc6e3812f112e3ecc76341b391f606ca130c577004e1dcc13081c9082a0d6c1ac872908e21cac6f242618aee11b423389010d621e74495872b1ff5072e3d384e1010202243b9830f06620ccc10d81cb150a40941d083f505c202ac058846d11de48420e5c7a70102072c17080ab0666086c3b241cb948a27dc3d384e101120c3c03987ef0fd20cd4198833303ee03f413081cb0d8e09e40e780ab03d200b4774809a8397086c3f88a4513ee290475684e100e603f44b787a90396073c05581c1089207a4016841501363ae42bb83610be6156c2b1839d1d060f0a0e5c86714822b84039808901020af415d827908e204bc04e8367035617a428980430396270430191ce8397072c5204867948201cc0448081057a0aec2288279025e1ab404e81ab125617a44e085130086072e091841513be)) (q (ReplayFast.packedGroup 6 0x8349af8c5d01ee469c6288acf158e394455d8c590fa615dc05741398e8e1c246288771013e34840bd8d8502722b8c16b8abf23e105ee3018cfa827331444828801127a3dd445f8d850aee29dc0558b0d134503b649e92510c6e0c1c2b840ab89c602ac8bc409f98a2027c05580ed100204e401a877106061c847af8136827303b43a2809f18a211dc23a854f15922a949da836301da1d1404f847518a211dc2a78ac9154a4ed45638e2d1d960fd4271811509c202041fe883b06fe3f141af8023026611cc13193c31b2d04de54282cf05ae48ca076c09f09c60a9c04f84e1091602ac26e8137120203b41fa83fd0b3103b604f8c5109ba138c27080ab0916108c09b899112020454076837f08e20b5c9db85f315e22bcc5218e61150a3f1c03a85b91b2e3a0c6c840ed905e048c1aa903114aa16e4076905d15ea1d242f98dbc826f027c270848b0846138c6288553026e20bc09183552062294452a80750b7203b47078af51b224f0c75a8dbc826f314404f84dd09c61384055848b0aa61dcc2118581022a24ec1bf8137080e089c23882d7027209e409786ed117a17cc4b78af1184e290c24182ce8273027c27184e10916154c11382670916027c270837f107604e400f817b06c20f9414883d48273027c05584e3022a13742708581091604dc202840706fe20ec211893b18a2091c4038cfd027225ba123c1151ae20f9409c83d5047e0a3c03a85b901dd089e04f84e10156138c08a8581091604dc202840706fe20ec21184dd18a2249c22780b1201613b41b0824704f2163c1134247825e1be445e85f323f629b2113c4231ae20f941ea82af0eaa0a3c09e8f130e2e04e486f866720dd04e62da82271b76197a09bc4e106fe20ec27184dd1276119c7e2846b003e04cc09b8139122a249c35085b50dda36ec13c82470d9e343a2a9c3f507fa20ec1bf8fc500464b3a245c09f1276314445c882b120a1cb42a983290916215423a8add15d21dcc2f98f53111e23ac3a086051b7a27822a9c09f09c60a9a245cc51120a1cb43b9882b11720ca442a8add1cb223ac54285748653180c9e0409f813e0c0419443c790ae467c6fd4329813e154c1d685fd0416065c628809f06520f1c2a985fd04160a9c245872d120a20ac45c860310aa4cb456e45fd98a224ec04f8329117220ac1e38553073a0eb41d385fd02661cb448284a307ea38541b3885714ee2c344d287950db6045419488b918a22414415872d06ce215c56e8e59013e0fe40f5877307420b5c3b2479598a2027c19483c7117220ac3968905075a0e9c099839d1c2a0d9c347c85715ba4dd428993708bfb04cc396890514ce29a48348ae114862c2c42b89a506ce3854536837103be178636d81908aa7314404f8329078e20ac45c893b0aa6083402084a514ce3b2c5528f53111e3ad43a0870b0e9218146bc8e648aa7314404f8329078e1cb4482882b117224ec1f08aeb15ea29dc535885510ae2c641b3820b0bc204cc04e8a3f0c064342237c5630a410f8641588b91ea617cc3a49374878f0c1c2374329813e24ec62883e1065220ec1e385fd060e20042a9854f041a2b140998b0b1cf23d2a1e3c83b127602041ce83ad0846201c0998379121214241b283c71a7e28e469e45fd86524edc1f0809f127631442f98af115ea290c5358b19041a409a2f9c93b0be50ca69db83e1013e24ec62883a7065217842f9c88f1d6a18143038b328bc30ff41d38aeb15ea39ac53590411632048c105809c865320bc1d3893b060e1d14194854e8b1f23bc68c43c790d20f1c6a0437990760de41d888068af304bc338455392760c1c2a78ad114d6129482383ad0265145e105912087c322f49db409f813e0ff404f83f507c201d46288553117220ac482872d0aea144c3a4914110ae0d9c28b80331dba41e47e245178aea145c806446f920a22e449d880108de153a2bac5b30b75154e04f83f500ea362449d90630aa60eb428b85b30dea365c128820505fe36f425291511d69154e41d83f502663f141fc837e8a2f0fd41f0807518a20eb49e180450c1a04845418ecb143e2b240b98205091e0b042a785b887c324ec00f80531c461d249e182f10c1a383c578929310760d947e283e11f6d027e03a8d891276314404f8a6714d229947a88ead1d96290c553851705fe153c2dc8fc704a20b7c3b982d5001e41042ba855300a64f0c7114575a6c6156a2a9c0750582081441d92fb0aa636ec6f0455386fe20ec0be88068a9f1d14928451794d22a9c5338ecb1b2e1d242a7409f80ea362449d8c51013e0bfc6cb87490aa6388c1d693c309423b2c1028ac90a2e03c22a9c553013f24ec24f83ad013d154e6c4807505fe03bc18185b88a9f4f0c71180ef0a2f165431b85b88a17164408a85788a0724ec391871910761ebc3d988b90ffe2044480872108df45c44d14423874e0eb441d9280880745745344399808601042f443599d72201a1a1ca0501a10cf676680d0866720d420142ef8e6a20d47ea42bf87e6432215dc301082a2caa138d129235601bc0168a1302463a62134ca531cc23182130c68912dd097e3298a1502d5086e0978cc683ef0ff408441df86e20272089c27d0631042e75c917c82130e94093882d1cb6129a081ceb9078604cc1b240bf89c6027205cc02d01131dcc18092e4810302fc044808101fa) (ReplayFast.packedGroup 6 0x4ba40b547698ab625742d88b351636348454f840f805a048433e909e863f156c49e85b106e6103a158c98718210ab65ff8e4a83bf06c41068691047e013c0378399107a020418081df0ea21df44ae831f02260c6439482b105520ab4147872b1db21cec0bd82f70ee60b84482884717f23e54097898717e50c7e02787fd0fea165440882e10549077e180869b0d22171418f8bfc836306c40ef87688f23369c7af8d9a8ed316e42d9818924f5077e0d885b90b661d1c0228595009e153429a8a7b0ed206ce7168da6836309442a686970d22013c04085630ab6159c31881df0e8e3adc53d8ecb0ed2282c55d81b10366352416f8771100224243958e84836300b409081d9036205223b4c747127a013c0c487790b0e3b642e0c8732545077e41e87510efa257487587fd1d520f9c18a83cd22e906260c4804e8367027c0278a41019f01c414e911a813f1d44408895d23fd013e0ef80cf04a2153403a8d89009e027c09185c10366162401a92cf0ac6156c97886db14fe011428bc60904bd06ce2c480cf1c4601d46ce40cf809e027c1fe8c51150a29047a893690157162472a409f8b82013c067809f18a206cc1fa80ab131e270428b8a85041a290475693b71b16368c2ad45178b82027c0ef85fc836706cc1e0c589035106ce04f81031d7217040ef8fc506ca0e741e085fd009e17041bf832906ea04840ef8c510102145c0d98ea118c1145e09785890ac63f4c2f881111d4902ae04f8eb90b82013c0ef8c510f220b5c2c481a90bfa02ac1cc830100e62a145208a451c5a2b847288a650ed20d841b2836706fe112419491cf0a2e470c0584795873201cc9768a848f23027c75c85c1009e077c6288589035217f41808a85148238b47568a650f2202ac3b2839d0786048463047919d721da41b083650eca10fc2258c5e8ed30e741e1820d09391d961b0844706c917f601a85891d72362403a825115ae02b42b385651b2a27722e0c04f03be033c04f8c5109c224241fc82df0b823ae42fe87650b32362403a82511f8e365c07780f1002a007c71182050b12158c4608da3159a296c50b476585be0fe472c8a59086a10e40e781d50b1206a473892a100ee10422fec2df0ee61d443be895d0ffa0bfc1678e5914b210d41b8907e8b830b7c1fc8369086a296472c89d90b323f1c84c8d8900ea488a027c0cf013e314404085c109c2242404e850d009e24b41234287925a3b7483183850bfa0572027c2df07f200cc3a88d0518be2d0c20682f51d723b741418287009e0d846f38c150efa3e1a2e0c0cf013e077c92d8d5307fa31442e08075052238b45328a4115c22a54180854d0ea20274271820b0946127449b839d074a064436d86f50e461c6441a8f6b0bba043a37ac8ad1efa3aa22e0c1df18a21dcc04f85c105ae16240f880330fca02b41cc830100e60e8407b8115148a082c72880c68bfb1ad485e45c1806607c4565925a82f71d4441e817a8b331dcc16f83a08b1f1dcc180807307f24a7c56e41df83be4b7a15ac3c306b1077e9e0809f019e16e41cc859518a2020c2e985c70b9e15940ef8301056a07ac058877300e60b5c9af82d1040a083452082791ea211040c6936902050ad62e985c7006a4f0404185cf0aca077c53185d1013e033c2dc83990b6a1654628820b0db608d49af8c1f18321e445f941df98a2241404084e1125a077c36d850d1a65077e62882df09c222fc067808103be163c05882f5056a0a0c284884719a9163e48281cf03ce10f41948a5d15c2473a2b8c7071b72157e3cb8577080f1ffc2fc42a78732392c4fe8e2d05232a1472b83f51d720d02113c2df054905ee4ae88ac819f033c14882a702f63144113830724a22b247658ead013e0e6406780810ae217a46908407041a04840b4816b263a2a7c02c804d1c82157c70045719b9e154e2a68d8a891704bc91c440782460e642f4820d074a05a2113c2270643388c03a85891b39089e0678c510102089c41387691b150a9e06782478b1200e2113c2271b1205ec0678c51052209442a682a71592091a153cecb0b123adc09785f48523020c6c54263a37e4062113c0751b1205ec628809f010217a49ae85b31b2e4c4437a922105fe0c6c30282050ac249441568ac9158e06ac7568e2d1e420a741d28de082f7033c6288801127a027c04087470bd205ec1138d8900ea16cc6cb85c1244211cc18d855f0ac20ab441381ab1e420e941fe8cf924fe33a2113c09f019e05ec3a385e918a2200404082270b2a098c02c8321054e209c2af8a9f05210a9e1068307127a301466586d522d608fa148c0810e8e098c02c8321003e089c2ca809f0bd208341838399019e3144148925b024205ac9de8a1a852320042af853f104e32f2131cec9044f027c3a385e9041a0c1c1cc8c51100224f43e890dd159d05ee3a38139825e23346de861b0ce1033e6288771019e04e45638abb05be47c209ccc51048e3144400893d0e8e04e42d98595234d033e628877102f6033c16b91f10606424a067c17b006a31440678227048f0c0c92842278b2a31444828801127a027c5638ac515762c2c3e985770156268c45f8d210b3e4382067c17b006a24f404f8c510c6e2b3c5638e511576033c3e9857715ae02bc05883990046009462c804f03d505ee01a8c51100224f404f87470bd204e42ca85b30732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3adc3f7881302461fa43cc87970aee240415d87f1187e17ac74987d901e208a411780c28fd31c0c3868829105a1ed4417873b07fa013c03882d31cb22ae44098a451ca21f8c2dc82510ab6158c3848a411d96153475b87ef14621d443ff87e90aee20646c880250dd9206602782510ac61cec27186db03a64bac29247f1805a1d4415d8c3f14fa1bb63f88e230b72043410f8d910bea2fac01186ed0de619323f4c04f0e061c34414882d0f6a20bc39d83fd00e20b4c72c8ab9102600b45228e510fc616e4128855b0ac61c245208ecb0a9a3adc2b3856513ee1d4404f80810f3a026c04b8901132625ec0e980f70576087c6c88c3f01e201ec74987e9082a030c3768d10902700e434f85771bc91f8e4178399060247bc04e83fd105e1c443dcc02d02461e523dac2e1009d1a7e1c78878813f1a7c04f45f3874a4a24855445f917a17ca18fc3f709c2013c03882dd036200dc52c8e5915d227646c68c4f1d1246e418f87070e1a24ec1d3891b111a1c5438f902924d900de02784e103620b741fb845f006e1ed43c3c04f05ba3a2478287868f6b013c16e83f708be13840d886dc8f0f1ed478b46dd8b0e00e21c8c93b074e22f44464037809e13840d882dd07ee117c7c78a411ea238dc1c887031c0e2a9439586ff006e073c21c890110ea21dc41a88b71f1900de02782dd09c202040ae80371f021b721c8c04f05ba138404083e907221b7617980668d6f075c04e431f809e0b7403883f7189e3a24166876f10220bfc18085b90fed06c616e81b114b239644ec8c4f0e1a3932089c9310d6a013c171808108220be483181d907f22ed2061c11301863d6485f81ab11bd030e04f80c302260ff41d2804f0102105418f90bf0f7209f459882bb07990c7e06183fd074a049c41a804f00e20b843b982d314823d447c9834c835720d4027808109c20c7c3d441138186027c027893d12d601c408981ab09ba237c18183a507fa3d5c14e41ef947e3f1453483f514860b520d5c081018624f404f896b02260aec0d588351c16232c0f7840f860624f4040847319a226544cb8ccb198e209c2f3927a83df07bc157c303127a33f46438995132e0c8c67c8c2119ed07be1d288de83570c0c41a8cab063611cc1578759115a33bc46681ab274d044e41a809f09c20c7c1fc840e8187027c2f486dd1382030c3a3896b022624f4027807106061dd420a83fd053a341c68b8f67132a2b443e64113813e030c4b5893d0dba27040408113060e413a089c0810dba0aec287810d0186044c04f80c312d624f436e89c1009e161c01c802d024601c420a83fd053a342c5c48a41011628346ff4113831217a2061c6dd0576270441a809f01021d44061850f02261fc43f786a103de1bcc2c286b68227020401281130b72364215dc835119e47ca089c3fd02260aea061c6dd1382027c061841507fa2cf459b899512fe265c59d8b3f16721f8c15d8c2081871d4436e89c1106a027c85f80c309c61fc43f786a103de013c04084150f0d1fc63bf87288fdf20d431290a08187027c85f86dd138220d40278081082a0b841fe8c4301860bda36ec835009e0204270831f0dba1ea43dcc777102242fc3d6827b05e51ea6171890905f2317a36ec4e1106a027c49e896b168e363c207c4111a0d0c7e040850907d2233c43741df83ae06320d8c1d91bb9027e0d885e903be0c7c207809f0d361a5c34486910e8e24f402780710606062416e85870bda1ffc9e2409f809e1d443be895d0b720b74128809f1ed61ff4744877312121ffc2ee82ff148241fc7f080391ea21b72207c31f03be06c43448691009e245420787510efa25742dc8251013e3dac3fe807105c21dcc2f585dd05fe1cec85d82d100723f345228d911462138c97886db03a60952207c31f036217a43a3873b031224f40278587081d1e9e0e5838e863f077c02787a7063d0fa604083e8863f01c418f47a7836217a43a3893d009e0c0c0c485871db2103c6d383f905ba39647168a5914ca37ec22f909d0b830d9c1ac440f8ef2170218fc7510efa25742dc809f0ffa3dac170872d120a1dcc90741df836220f434d804f0102077c3a8877d12ba103c3fa81130e521ccc39d87a9063e00ac01687a68f5325743a883c306b2042c0bd83ed108e187a18fc83d0362077c3be87510102257420787f502261ca439d82ff1ed61654027806f073217a4289869b063e37243d3c12900fe0c6402a80288ed3063c423440f83be1df402785e90a2620443b485d10f4e0c0420747a78ea2374483f802d02460ff43ca440f83be20443ff804f0e5a103a3b4c1df10221ffc4ae877d0ea2013c41e80810ffa0bfc08987290e561cec207c90506871dcc7f0431f9962048c4fe801301a2294c99041df809e01bc1cc85e90a261a6c348893d060e17142cf81df0ffe1f449568ac70a9a38b492d802d196208fe826810283bf17a42cf86910d3617143a38307127a013c03783990a26077c3b8880124a24b146a88ac70a9a49fc92d933b0205077e41e87790b0e4d6447a88ef10e634345a48d8e83630d0c38581b1041a1a4411f804f00de0e640ef831f0ab61da418387a70b2a348454f840f24b51e9e03780d113fa3d0c8408ad11d8646aa1a1c1b1041a1a4411f804f00de0e640ef855b063e1da418387a70b2a0d0a3d3cd21153e496c93d812124a2) (q (ReplayFast.packedGroup 6 0xde01f8563117e156c289854d018624143968047009e0b841fe85b91ada0d149b28e07006e0e447e3831f267e3da452087410e922b847b5809f12c636ac0f1883f0c010e463fb87f90e821d4449b83a70c0e493201bc03f01862414396804f0ffe00dc17f8342806f011c1fe803f0ac60d149b281b50ffe381c2dc80f1040a00dc49b893b0ea21ff201bc0c3009e0b8401f8563120a1cb41c88a3314c200dc12a8ae3157e1dcc3cb4255807e22fc482872d008e36ac0e781e909c61b6c12a4391807e22fc482872d008e2b9c58990ef1b56268c27181e8868b16e41fe80c3009e0b8401f88bf120a011c52889d914aa290c56e8b0b15ea3f1c6c28603068a1fdc3fe87ff126e02fc4d14345808e1d041c88750818700fc023877710220d141fe85b904a20abc2c38d1b0ac64d6445f8901018629444ec8a4314b22b7401b85cc81871ddc1a285b904a2030c22f800900160ff4408803f008e0d548208353073a37c41b5805105fe23e222fc0450ab5030e3bb83450b72094401f80c3009e294403886ed06b700b4091835b0cf90d161fe88110eee00fc023834514a229547358e0f15ea29943d383a708be3d4c1f093790e821c2c1068d7923bd1e9e408803f0ea21e9c2d885e923fe0c04106893702111e9e1cc834514a2013c0378513009e1e9c33e81230dd91e9e01686ed9db222622e6cdfd10a9096e2b191aa807f011c027803f024e0e942e686ed07fa1ddc408835514a2294c7358a4314ca1e9c12d87510fde01bc106808923be00b404191aa8fdf00fc37683fd024e0e942e6804706aa29445218e6b14ca1e9c12d88110eee013c6f882ff00e20c7c39747a790221ddc02787530b6204947b582ff126e127c27080710e5f0b3416b85928ddb00fc1d28127008e3d1c02745cd8b9a00fa340c55b1ba11736023868103a1166e1d2812718c1153e22f81968a332bc45798e0f0112371c1d1c5b10bf50db63a985b100ad00fe1fe831f007d0d162cd8344824b1d4c2d887f6807f013c092806f007e2944521836d03a21ddc408859305ae2a221b6ce57024902262898043002500fe092804f007e166c1a2836d0bd2144c044876f118e0c045228e5123de1ee40c6408986da17a4289803f0ea204942cd8345008e1e9c027808101120e8c0168794894320d446690d2874720d439d8dd102aa15942b38729119e30fa044c03f024a166c1a2804f000a048c04e80f9007215dc044436d824a00fc2cd83a72082048c04e893b009e138c10584a114ce29a476589e51f6216546e3925a868b1ddc1a2403f824a0c1c0278a471ece2b441b6803e865b1dc43b141cb808e16542dc85b3127a1dc440087471e010496027873b007e01c41fe82e10ee60b4c5208a451ea228c41d182510ab6062409280390246410441a87ef0ea2072c10f8d91004a1ca4376810d0659072e40c8038824b00fc1d182510ac6013c170831f07fa020437c8519024a04a41c7815d031a138c36d818f0a1e019c2268cfe824b00fc1d182510aee158c2a6804f00e20b843b983fd05a6290454a8f51063e1cec7118047005a048c0e591ad1e8e0d4c8d081d3028a0e7432b821f1b22181409243a38b7206242d9439f8b9a177c128436da4a2153c3a385e8807f161c01f8a511486013c18f8a4710cd00fe2c380390246013c01680471c9a01c41fe835506a641041d1839f06da17a42898867127a1fc43ba8a47060641445208f6713be2b4401f87cd100a200c51a872e90cf20447fb40c3868a030c2dc825107fa219c408804726ca161c68d856526b2158c18f88bf11ed23e62c382af1a3615942b393590ac60b5c5498901117e0b345208ae110b20dbc0c7434590ce030c408804f01020c7c47c8123068a161c68d91ab0aca159c9ac845b031e158c0c688bf108e138c07c811d171d0d16180831f07fa013c03780c31022164c16b82cd148a39441a248f9863e0ff443380c31022011c1a988f90b0e3fda47cc0c310220dbc0c888bf0b0e346c8d5856526b223de22d844f031a063c27188471a050d168f783449133161c6e5449d893a027244bc54d0b2a496a24ec04f09c6082c8f78f4d093921de8d2885a90cf011c6fc483d8b3e0342061c047009e1fc418f80c290670634418c1232119204e6de86708fe31d143a385e9148e1a067a08df88be73964523459b801641041cc43cb89c60632061c0c31db21fa448083cb2356158c2cbc8bf127a011c0278a47148239647a88b0b1bf2063427186db13490f2e061834b808e013c091836f07fa0ea452342af9db2161c67986e485031dd48ca8a4681871cd448b87e8808f011c2a680c324f5011e061804703b7156c93d41d1948e013a023c82f105a030c39a831f122e0aec04f871110521c24386804f0b0e42d434f802d024601c41fe85f30fd21ddc49e829d06061f8c5208e591ece38b450689df15a22994023803f1b361f342ca859b0b2e1ffc402880304a237cc2b2856705ae2a4c1e581d1093e26544cf82af21d233d20e8c04f005a0c7c0618831106620bc381839f06960a044f387f103b6074434047f1824600b46ff47e98b0e013c9ac8811127a4a8a3f1c3070f6b167c96240c3863e1c24027864f105a1cec3da882f10521c243868703009e02043a8807107fa0b4c5208a451cb23b2c5068e5115721f8c2dc82510a9a15942b1855b0ace) (ReplayFast.packedGroup 6 0x1ddc1b983c708b6346a1e3c373007e21cc18c893b05d2013c1f081d3078d0f861b9803f10221ddc18c893b07da0f845f184651a350f861b9803f10e60c644b786cd16660f84203ced90b0e1b921f6c373007e21cc17483191276138c1e3c3c712de1b34599819707c30ba418c88b90c060b0c3038d54878f22e40cb8603058635721b9c2e90632013c270890706e207641e383e106e6335a1f0c0810a1214340ca437389c224ec1b98cd8878f013c0ec82e9120e138418c88b912760fa41c88d3d1a7e0dce477837287230fb41cd82b911c50dce270893b12521a0c35a896f17c50c661748037026600fc7ac8eb902060f0c2f488071fda3f5c1fa803f009e24f43a38319088e112c038877506060b547b38ad10f9a1ffc1adc5870f610c661fa804f09c2241c0ec843714b239646d342e9807e0ba401b8379107604cc027808109c2076428482dd00ce0bcc1c188071f8a0f0c8d8893b13b62f8c7b182010d12104217bcd1504a2165480042e9806e1f72152c2e305490a663b782e10741050668a820d00820eb471f81730c0a28b201fc04f05c200fc01b8081053205042b185650ace0ba41bf83e909c20be403342e986f204cc39d883b100e3f141e18527219200ec1468baf05f2113a0a0c037009e0b843b98141007e20ec68a8301074229045228e59154a394452c83a3008647bc15289c12502153a152c13303b22b6214cc04f05c21dcc0388141007e00b401b808102420a6468a83010742010410682a5148229142ca8ead13be02241b98753145a0c642a38605163a007c0b982f7070609fa14cc121009e01c4016855b0ac6144c8fe8609008a286c0b7816b13be12548ac4141809e00b43b8880100e20b84327818905320c0c3a0870b0bd20b440908a4113be00f41cc855b1af504162bb873681db1d1c082403f809e00fc384864f05d20fd401f882b0e2220a438689050e5a013c01680371eb203b409983c306b23fb41a591e70eca1124225843f148239641708c411786317c5708ab908fe074c3cb8bf71336217c10f81410f290d2e027808109c224b41f487a881db00fc415871110521c34027802d024203b2174c03f10561c4441487090e1a013c01680370206048432780ed81da0e64022855b1a2903b602782e100e2277c5208e8905a20e841698d1508ee1244244848f0ac60ba42ad403f8e5a00dc027803f01da158c2ad804715ba2b8c3b991fd11d6040a18fc77123e103b601f804f23ce29042b18ae1008d00fe027803f01da0c7c0428af11486479a18fc0ed024200fc027802d23ce29045228e5900e21dcc1708ae11572011c8f88f79068a144c00940ed806e03b445b88bf117217a430f8189276503b601f804f23ce29045708047025e0fd4482872d005a08ac42a814523ce291472c80710ee60b848d689f71572024c2bb879701ee101a01fc037007e2b8c578804701da04cc081822b127622e41b38fc51c2a1c7c1ce8ebd07c21d1c44640ed807e2b8c0238af114362414396803701020484042809f063e24f4400834b01da22dc46b889f10aa215c413814517d24ccc6b440ed807e286c571804702422bc4042872d120a0c7c01b809f06960e742bc8f790c0a186c0b98747041a03b41288ac90b2a3b2c80c434b9d7204bc1b2835f00320d9c42b88b70ce2147c30b85850afa3d8218fcf79006e3ae468a820d18c20e741af836710ae22dc9099322810b24ec45c83ad111e2234302860d0e8a28b201fc03f010a048418f834b1a2a0eb445c893b008208341ad87530b62399c97e888e86b70eb43a48e3f143a4ed21a5c03f009e47f41a2c5b11a410c7e0428121007e013c0168037008e2b745728f1d15d21a9c75a92b51d720d9c1af839d1d0631842d89220810b00fc482872d006e04cc08188b9010a215c56e8ae907c20e741b2871910860c7c30182c30a3a48446ad431f806e040c01f890511721cb4042868e84ab074c0a541cb80de14742bb819701f2025a042c037020604cc01f872d06ce38541ce83e115d629dc02393750a261d24298403f957e2a9c027802d006e1dc43e991f101da021401f40478c06361201fc70b0e8a1d1c0818d99024219f201bc047006e0d2c01f4047806e00fc6e480472356496c0e58ac71576464a0e8c5770fa5072e2ca8037100200fc396893d01da1f443858307039504fe5638abb0fa6030e2bb91cc808f00dc49e803f0a9a156c2b18747117e011c0e882af0eea0c0c5208f670b2e2a5456887cd1326196a023c0370312156a01bc03f008e013c061872d120a00dc38b876f00e20ff417082d3148239647a88ae115724d943ce8dc90aee043c2374037807e030c482872d008e013c01b831f068a2cd492d81290b2a16e4021813f15ba064445f82551b560d6c4f28fb103d104fe1a28b3524b616e40218595027e013a1a2c0c3007e011c1b7822b15ba27649b5422b920a1cb442e88570c0622dc45c812f04550c7e01f804f267e030a01bc03f0186013c99f80c3007e158c45f804f008e1cb4482803700de156c021831f0ace0204094834504aa1d444f2818d09c603e48f78fb1023a1b6c17f85950fee179c5c58b9f07e2143a1adc03f120a1cb4023804f07ee0dac17183c684ab00fc45f89050e5a011c5178ae321de36ac12a820b03d10d1601f83a71b8e38441f0431f86de0d6c3018ae310b9))) (q (q (ReplayFast.packedGroup 6 0xad401f8973013e02fc2da859d04c109fe0c4803700d2021415a893b007e4ebc0d58973017e16d4130c18f24b606440f7c8bd0db6432469841ab8bc234d20c4c069007e02040c7850f0319044e034803f01023e04034803f031a044c01b8069010a0ad449d803f009e06440eb8be3117a1b6c69f8d3505861abc41d91ae822700dc0348085056a00fc0278973013e02fc34886930d9a044c71183f9031a06440eb81ff08224cc45ee4113807e01a405f86d50d26027c027818d03ae082c8e340bf806e01a404282b5007e3b744b789db1029027e01b8069010a0ad43418260810b00dc01f8ed307020204027838500d20fa4270809f010a22e405f82c319e6348a05fc069007e064204fc2e305fa019a042c03700d20f0c04f803f1da613841f483851dba013c223893d010a388c143896b0d9a1b540c5408580d217a4223893d006e3d6401f8ed31d72363c270804f00de0e64183859f226643fa034c03f006e013c28180bf03120fe416e806906ce0e146fd8a591de639649e1834b00e246e2034c04f031202fc03482dd0b720fe42708037007e3b7404082851d723f643a88509010a044c6f8881105fe47fc038893723723d5451f4113925a1ea2042c189006e00fc1428069010a044c3958786822700dc01f818900d20a1476e8eb9010a3f1404f81ab217a1a2c08940859eb242fa034c189017e140c01f8037009e1d1c03483ad2786183453d8e0f15762bc40428eb5211620ec1c290ad0e0608ec12c873480d324f40c484e1017e00fc01b804f0102027c7ec850903de0e14483828712d61b3436a86831252305413f806919d50a1e4838d41125a24a435a8be31a4e075c67981a084ff06244838081006e00fc7ec8509013e138434189291a82227c36a8d3d182a22fc4e341ef806e3ae405f803f1dba09fc7e283f508be06242818747127a013c2ca8790831302fc2818037007e3b740278ed304fe0a1475c834107ea062449e8747019e117c7b38595207d06260c48285088d06260f7803f006e0a1475c8341017e140c76e804f0312479c39689051a2a29042a685631d962a545708eb70c1222fc3848e4303d236aa0f7c03f006e0a1475c8ed3017e140c027828714822a540f781891a2a05545278e7d0a9a22dc3048e4303d107be0278037007e02fc142828714822a541be8ed30a060bbc48b8401116e232c304880d1c8607bc04e42879d720d041be8ed32236479c2dc875110220bbc44f91fe850b02fc28193c31c1e3b2c5788ac91d6a158c17b40bf86020dcc01f809d009e01bc2818045041a0dcc05f893b0ea224dc142881123fe165406889fb1452020401b803f1fb2127428484e103ae07ec07c82b104ad0a160408037007e02fc49d8fd9093a1424270893706e6083402782e31212017417e8285013a0a1c0fd8c14893b0dcc05f893b006e3ae42818045007e4e9c1a083f5093902fe1b9804f00de140c022803f09c60dcc1068503008a144c01f89ff1d962a9405f8eb5274102fe4f28a69006e00fc76e8eb9017e411a1b9c20d009e01bc2818045006e00fc183859f01a20dcc88e89fc8a0700fc0278dc90ab62cd4802925b127a20042ca85b300de0104106830714060342271d1890139117e027803f019e38b45328303127a00dc04091d7094e41dc086820506fa11cc0784373841a0104027806f060e0ba675880d084372b44800403f809e086c1b984e108be165401f85b10b6624f4183806f008208341fc90fe807f00fc174854d24f511be9e18a83143e378a174c21b008a117c2ca804f06e600fc0168ed90b0e0ba42dc87470a6a29ec505851d010615ac2b1445f8436048401f82e904a2153422f846f008a1d1c76c85870ac6182475b8a83143e3c240b58525021a4b9a244c3670e6a08ec04788cc887310cc21c8367120221ba237c2e90b7511963538a4488bf0ba4128855b08be0ba410d808f009d117e01f8447806e3f5a174c03f05d2086c02785870e6e111c3a1855b089f4aa4050444784360ba401f8735041a0104027837303b2048401680371ffa05241d68a09257a46f2207c52914590f1e53d83ed04a107be451889f006e3ae40278071010224f43ba830308e6103c65f81ef003e4c721b9c03f006e1f74174c04f00e2086c090803f005a00dc17483730a2601143308a7b078e0fb41288d150b2a24f43a3861487db15347eb85630e8e3ada1e3c21b009e01c433089fd05d200fc01b820d182e3f5a1b9c03f03b50c662d99220807b1d5c01e83991af50ba610d803f009e021457891fd03b502161d688b9105624ec6d4888d010a1d246de421b807e0ba418c83c7043620741b987ff0e8a22e4415893b006e04cc02780710eea0c0c39085ed15922b1c16b8aa51c5a223416a83f508ea0d942c3850286e725cc45c893b006e02041d888e3060611cc667421b86320f1c4b9874505d222e4415893b01020fb41b9839d111a2bc4553830308e61c846688ccf1326086a1b9c3ed06320f1c3a28373006e04cc01f84470e461c643f444478eca0d6a1f6c319078e25cc1b982e9117220ac49d8037026600fc04083ed1a361c8c4258303088e11cc1b0844b06c9111e45c8cab1996333c4cf821b8586086a1f6c745127600dc02782d7089e1184038877506063854168839d20f629021e3c03f078e0f8640887770b0e4d621e3c03f1022) (ReplayFast.packedGroup 6 0x43941ad40bf923a0a7a03fc5750c0e3c4429c883b06fe002488c406980d201fc76982b5017e072489d85b28393093c03f8ed3056a2384034859520022b1c716904d00d2165403f88e11da60ad4127900115922a94130839d0e8a2504831882b111a22ec0c840bf84c20e7403f8ed3056a093c3a288e1128201a42ca80bf20022b245638aa51c5a22544478829105622dc80b8090817f1d144a085950b6602fc7658aa51c56072444a4261849e01fc76982b511c201a42ca81331eb238541fa8775060640045638e2d118e0b540388fb4849f01fc76982b511c201a42ca81330b6216e40218749062614e453d8e2d049e0e741b08e150e320fd42028a6d00e60c049978260849f01fc76982b500d216c43a485950b72010c18985391c1e2bc453d8e2d11c2064471c906307ea29b40398301265e093a189c07f00d216c447080370102064203fc07f0dd90bf6182877505ba01bc07c81d70bae1512158c60721c50a1e0d98a7a847f25043c8409f80aa0c4c14a407f80fe162404f81df8ab6473204fc07f048e242c8068589274a01a42ca81330086077c2a685d30aca08fc16f8eb907863f6414382b10b8a1d4404f8a7b0a661814040884711610ac601985ab0ae6373c0568a7b14b643d2143d00d00d202142da41dfa5be01fe03481df0ab616a42d885b31c6617a40998f591b923744014890b10561cb498c807f148206fc5708191117636aa0efc0690a2637240ef87490b7e0b8c396890b10563da48b683f507f215dc739920483bf1dcc17181331d720f0c88b901b1cb2242c52c81df19c508fe485872d0ac637243a48dc71176181c2928a7b1c1e1c6453b8af12259030e061879c83ff396474441ab907600dc9064069847e0b5c0d58069078633ec3a4851307620efc1dd839d24b6158c2b285670c0e07fc415827f1c7222ec54982af15e22bac1fc9203148629dc7c7908307c107fe6e4823f035620ec1c290631cfa1cec0c68f63089a22840ff423f847e0642142c2ff0599098601b8aa11c4a243c208423f835601c403483c319f61d2428983bb073a496c2a681331eb2181c11f8e2304c20b843b9827f20c60fd41698a41148a3b2c4fb85371b9239f401c80010052073c2bb875a84ff38e42a58aea84c3181c0388749006e37a41278e3915e2290c2c38d1b0f621ddc6d3891e849f00dc41d838520c6207c1fa920b0eed08fe03483c319f6181c0d587490776496c2a68043060214dc5418f4323e906ae03483c319f61d241dd8037073a496c2a681331eb206ac7da8043047e0644303853714f6383c7168af11c7240943bb881e847f01a41dd8f591f6a0c040398cfb00860f0c1ce925b0a9a0b5c11f8190848316643b99194847f1d24303853714f6383c7168af1059a38e439e41f58b221eba0d5c06907760f0c4a08cfb24b615343ba87e31c464bfa0c4c30107f2100c6c94069a4b601a42ad417b8ffe20443b980d880d3064480d925b0a9a15942b38069008605ec0c4810306b23f647eb837d07ea0d9c1c0872d121601cc16f8773013e0b4c53d8a411cb22b8455c8f150aee06ac38b8dcd239e217404081ef8e1214da0d5c75124b200dc89841898a26406c92d87490c0e20ac6e38a7b1c1e2bc47888937231e496c2b3858710221ddc76c87f90f5e47fc197874a82f701a492d901b0a9a373c3a38a7b1c1e38b453b8af1047e181c41588bb25b6238404290370c46109420f82af10b1044e7d8818c80d3406c92d854d02660634806807100d21d1c089817b1d72040c1ac837d22360fd41b382dd03ae29045228e591d962a544fb8a590a6e49140c48ce282f7403408987750e8e01c4289901b026605ec01b920324323b4c8fb82d71bd2161c48f87b082f7406c45d882b02261d1c0388133031a144c47082dd03ae05ec52c8a910cae33cc396890b22da338c2bb87191b9905ee3ba87471de63964574918b1b5d01a60348f591b9204cc711802900f640340c6925b0ace159480d817b117606ac4708317045a063c0789187275e090427286db1a6106ae30387490a26406c01b81ab1da647dc48f83e08357406c45d860700a20fe416e81d709be06ac20891b10d121a5c0ff862f17cd06ae70a8d0318920cdc1bb417b8206391c1be817b082101a692d85670aca406c2a681ab00a201a41ac8fd906ee211c4a880fc80d3496c2b28069203506ae80d8069201a044c3a38071031a406c75c810306b23f641be911b07ea0d9c42382dd03ae29045228e591d962a544fb8a590a6e10ec0c4c4330002240448584df012626844aa824f0de9044e0c686050c0e3efc081835906fa446c1fa836709be0b740eb8bd8817f2b2480040b58776241c45f8ba310be0b0c2e0409f8ee601cc0998e2d26c616641e18a20810b373c70286de81031814303875112a2042a034c18f11cd019e1fc8a85205645da01fc83b11b63cba01bc03f00d20f2c034803f006e0632027c74f21c500de0c4803700d2021415a893b007e013c83188b9013e34fc1618190809f00fc089827f03ea062401b8069010a0ad449d804f01021144226806705c202d44b980bf0b3a16d43bb8811031e496c3d6806b03de15a438c87390a4e201a05ac1ab275e2e4c05a80f904c109fe0c4803700d2021415a893b007e013c13f809f17c606ac5c980f90116098637c8d1c813f062401b8069010a)) (q (ReplayFast.packedGroup 6 0xf0c1ac844906f60fd475c81330ffe20943e692a511062b1c0178e2d026d02e603f8d73006e040c1e18359087e112c1bd8eb9026604bc30f88d313aa22c441188250eb20662048c07f1ae6040c01b83c306b2112c75c81330eca01962c3821480a301fc6b9803702060f0c1ac844b1d7204cc3b29355012201fc1e180511c4635cc01b8eb90ea2254445688d102161894315810306b210fc225837b02663d6440b85b91a2a03f44e887f302e2220c378877f00ca1932048c07f138201a43a88d73006e2544085861f0c063ae41e188ad116e18140818359087e112c1fa8a8514822a5440b89d10db2195203fc09108021cb4415821b077e01fc05c91970e3e1c6475e8513084a1dc47e991952631109605c821b232e1c7c75e85130e3204cc1dd840100d23ee4048872d10560efc2b18fd3084a4504115442580fe086c8cb871f1d7a010c289872307fe0eec04884010e5a20ac1df84f712b21fcc26a85310b2a27f431d40b9806e086c097809100fe01a422388170ac610942ca85ef0bee15dc2c480f70171109610d8037102e01fc9bc849d0602109224ec21b26ea144c04884010e5a20ac1df938c88bf03e481a44258ac604bc22885f9084a1622228c0f7019a032c105806f0229111e048877100fe0c1c4a0840104360efc2b184030faa2b3c5638e5126c6158c20183071d7a1c547e984259b06065a201c5950b3e455a200c21b02660dfc95b803711b60e8e48e88708437024403f821b08020fd453683010ee629045228f671c5a3b2c5528e5115a229941d1883b06fe117c01b891d2502100c02186070a721cec6e3859f10de3f7c40b88b723de223c28286fb126e2742201c36d006e25043778ff5094e16543ff820b0df63e8445b888f0ab645ca1d1caa5105622ec396845f155e144c2ad83a325b61bbc2ca9172880301a410d803706b6024403f8133256222ec39684030392111c228821b006e01a403f809102664ac445d835b0e5a100c0e48425088e205c016806f10564804391836d0086127429b85390b2a1fcc18089371e222bc457589e514ee47bc6e9885b0a0a1bec1b3846b039e100224ec82b14f6383c53b8af110b622441b391ea888f1d1496d8af1154e1bbc2ca859f00ad1096099821b00d200dc1ad92b101221cb420181c911761dcc212839d088e117e3a284518e920db2212c82b02660d9470a871906ce216c56e88eb0849111e396920104fe1c6428984258ab63f7a201c8bb10561c7c3a0840306ca3f144a0839d06ce21dc44644038e3e1d043a9860724010c3e2a686568437024403f806902660eec1ff92b71f72465c415860311761cb442d871f0e322b7457281c91de62ba4353821a856313d4110902c8437180c6e38fdf04aa13d411084d5126e3c443a287490745072630282b0812301fc048891f0b0e100c6f483e1061e4d643d88775200a1c8c16b8015232e0e8475f8f67043502460e4809100fe01cc0348133006e0eec95b8fb9232e180c391842507c21d1420f44258b0e20ac76c890110b2147456e83cb9de6371a0e4c07f00e601a409983bf079620ac15784031d7a072401b88b907760ffc7dc91971c2a1c8c20f890108c2216468d8add10222b142cf8775060a3ef220fc5871db20f849ac87b3060a24e43ff930c8393100c75e85130ac6161c09983cb123e37a48a3826126b2165439181c9232d100e38f9197006e4a9a200c5950a9a14a42f78faf111615dc07b921515e10fa607c81968797245c95b8735006e0cda1dfc7410e923af219bc83b06fe236c4374229845207320ccc19911050cbe48f880f13950c4e2828fa284c31ddc4079358817f0b848d6407f80d204cc7ac807f0b2a09442a6826106260eec1ff92b71f723efc11680bf06ba180c035860506ea3b8c0d789371272141426a431384c201fc2ca82510a9a01a4099803706260cbc806855b005a1d241ad83b1077e052c0a48367001614dc53d8e2d23ce0cdc90b883a877f28244f68e591532479c32b8ded066d0ec60e781d30a0a043496843738df609e21adc603123a1cec46f434b805a052432981cf03a61b64282810d21490cde7e2837f0c061cb4900432f84a2181c2ad4313806e01fc2ca8251123e37a4187c1330aca159c2c387b126b20b9c17687230a4e1d92048c8b7117620ec048426180fe165461b4107923e080c33d407f80fe34542b18e2300fe4cc468a80bf006e205c2dc8069026601ac189883b06f20dfc13081af1f8a0efc0be8505021a1bec7d081071ae22fac46c830f089a4742189c54d0c0622ec32b8a911de6448c2ad426190764b8a083c06b00d203c408681af10c20de41f788bb1a3e32dc2418c1c817f01a409983bb07fe08b418b90a91c2a01ac2688375035e13d203fc06902661d1403f83bb07fe4adc7dc8fbf045a18143ba80bf020e13dc77d84d505fe24dc3ea8e9d1e21041e45d860310561d148d1893915e22bac0838aa714ee1f2c127c99310b102fe3ba8fbf0c0a04cc95b882b275a1d1430c861d0cce02fc45c893912c2222c6ae8aeb26c60aba05fcfbf0266199c0cc90a907fe0eec70a837506f6465c38c871f045a13dc77d830b06220b1c411876c80ff1d14099803712821dd4181900115922b1c7658aa51c5a01fc05f81c90a2616cc6de8250839320ac8008ac71c5a0c0c3ba80370e8a39dc7e1891f1bd2) (ReplayFast.packedGroup 6 0x33630383e9225102d6021805500960eec09981031fae0fd43a3859f206e29045228ecb1ca2373c29c8c170a9a18141029005002a062a03fc02f1b7a100c17e819680ab00bc02a8aef005e01a44f78add00fe20a441d8eb906e2242c3968857017222ec01682e30103430c0cb407f94b2012c01782df016a01fc48580b5009648141fa8055206e3d9c568802f05be0c140398771077602f406687ff010224dc77f8954819b1f443e789370e821d146bb40bd8b2a167c2ad8094816b012c90283f500aa40dc7b38ad1005e0b7c1828ab914b21dc403488011f920a9437f872b1d2a1f3a02ac13300964eb41dd802f00d202f448482df00aa296455c8add019a48141b082a519c60fd41b381cf03aa10d4110811509ba09e40cb81950de624c405a838303121cac01a8ab2831313743b982df12123c5c3cb8577133602c43c182f5061a13644b288e9199a309405d8ba6816b00bc034872d065202d2066c909105220ec75c83710e5a22e442b40559cb2012c0398f49240a20ec396805506d902f6025802f12b2205c1b6807305be1dcc05e9205010239647a440bd8a261c7c391882910763ae43fa872d0e9246540cf408194b227bc02583bb005e01a4099920506c20fd47a4836714823b2c03f890112161cec04089d1139a1bec4648dc71fbe00b4861408189ba13fc0ea843280ff0eec099836106ce48141fa802f00d2338c21a81cf03b2075426e811504420dca033d04b139607544808ce280ab396402583bb026601cc3b98f49144223ac41492048097012c1b6818900ce012c01b802f00d2144c02a87491056086403f83e1055e03342b18dc7117602f453d407f805e012c0c480550e9220ac03480670122010c01b881706e20764016806f05c6242c39681990102158c10d89ef13e63bcc570807f0a6d0206396802f121601a41b88603010224d442e405580d200bc0c48371009600dc75c83c30ea225447eb88ad116e015446940918a9a010c2898037102e0dc40ec802d00de1d244158219019a180c157812f05c6242c39680910437026c049857701ee17e2048c82b0e9215344f789f313ea2ba40488a5f0a5210ec21e847508f6225210cc7770e5a0902066c06f005a07641b88215006e205c10c872b0e5a1ebc3d582d7120206642fc85ef01ee165404990c513de10ec21e922913f611e4066421980de085401b881704360b8c4858218843701bc10a8037102e0f8468d890105ae086642e819915c617e44fa918c842b15dc2c382e312161cb404d919d10b906260258037031207d648c83e08313012c034802f00ce07640168037102e06220ccc0370db21bec26f820b01f2430c809825683130b8c01b83f9233646b407b80f90aee04de37d810b8bf2020c2fa40bd94ee374a048c12f1d962b8429c807fa532215a03ec19b0735019e0338563009601fc03e80911056019c9ba8513077e4e2c034802f228202e61b8882b0652440a033c067012301fc03e802f1b16371c53d8e2d0b31019e03f807d005e01a441583291176019a03fc07d009600dc01780690b2229341b883291db200dc2c88a4d10560c043bb88170f56014448082d700e60fe41668a4115c2216445d8fd280fb012c01b802f00d23ae41e183590ea225441b38d77115a22dc46a88d307360a2c1418055101e014202ac60312161cb42c7885e80a31ddc0fa404b860e00dc017806907f240dc1918f671c5a2b44532804b12821c840c487ff0df6015403e8051032d01f64a0802f07f200dc09982050432088c25184dd00fa417c20888f513a101f64a08c9b06ca210c4b8405587f240dc7b38ad1200225040c48e2d14ca29144fb832300e60c1c1ce84a7093e02f402a8b7b022a00b40ec92d280ab25048d8905f06ae2e1463e8115085210ac016809280a300bc1fc90371ece2b4402590010b3e38cc4a081890e8a29045528323060e04cc0c586050c523c4441d836520be321c60580bd170a11fc1398caa809700bc1fc90371ece2b445228e5114823b2c1918775060e00dc1e185e907321d1c2cf8dcf182e14e43ea820b09321bec0cb8643190100be03481331eb201fc75c8103078617a44e08d7307ea3fb43b280510e8e1dd418180910e5a02e4301802f116e012c542859f064629045228f6715c23944568885f182e1f3c3ea82050f1e12645f6404b80aa02e403f83c306b20dd409980691c46062c117804b043d015601788b700fe270403480b90c0601440488d73006e040c2f4860500aa1b6437d81990caa40349778a9080ab00bc03f889d0c0a17a402887471ae600dc08183c306b210fc225844907ea27443ff80550732167c31682ad033203dc97a405580a2024403f85e90e8e35cc01b810307860d6421f84491d7204cc3b28069201a0ec417092a5014612045d9402f80a2024403f8d73020617a43a3803707860d6421f844b080a042c09b8937114e01f44ea87ff10464a940178055052a0c8c806407d8c4a181401b85e90de21bec5dd81991c4619a42d6807d0f4906663a383990b3e082c15641378eea1d1c01b89cf139a308437d87ff0732167c1059254821702e403f8d73006e040c1e18359087e112c1ba8eb900d222bc458893712a61d643a6802f13aa1bec025c1af00fe35cc1e18eb900964eec031806b1aae0942017c051012201fc6b9810306061dd42f48747006e)))) (q (q (ReplayFast.packedGroup 6 0x1cec1c6851d0a4a020c2b3921f06220b1a0cdc8351192015c055807d1c8a1cec41a88c900ae00bc0cd82151412396462b82578e7649f211fc91d0df63e8428287ff22be273a10ac02d005e048c418891d07624a120cdc8351192015c3b8873b005e06340aa8ef706ce0b8462783fb1c16075c0c4ce59232104ce016802f0246423c1a541038ada171203ec5e907321d1c2cf86050a7229ec71693191d01012e1fd8214805f012c017900c80af1d444a888ac805f00bc0388056805f0b7401740698b66094202bc04b00ae3efc3028133077601a401781d900fa062408183710c06052c5048a0f13da283472c89f51532297404d80930aee03dc0ff8017047e48140cd8ce31e92086211fc7191d72148445d830e83ff08b47118fc101d60bfc78541038096015c034802f03b201f40c4883b06f21cec0818017006206bc6c885b9010641940cd410380ae0eec41d880706ce481439d8069005e076403e8189020606ae2c3852482070fd47a491ad148215dc506932680af01a4017805706ce0dc4081873b03560acc01d82f9051906ae081805706ce01a401783711076201c09992a107ea0de415a803703b201f40c4804b1d1246b45228f670aee27dc568809305ee03dc04185650ace149c41285f5035e1bea081c05706ce01a401783710355015e034802f03b23d6402b8eb907860d646c781ff02063d6401780571d72363c1e1803700d2062409988c9047e090601b88c91c8908fe0ec8e89235a39642bb8a591219040e1cd81031d12242c10ace59135107fe1e183eb06b1040e01b8de907860d64081804b1c4600bc0998f5905120a0c0148d1b00f61de42084057809607fc3a087450e9216e402b41ff805e012c0ff8595047e16e20ffc02f00fa012c12881ff0ab6181c6c6804b04a21534034802f03b206245208ecb141a095a0ffc04b006e01a4017807d0312388c99883f9042a07d402582510a9a01a401781d90312156c0ff824114f6095e7018536848338b474441ff83fe282210ac1d91176180c41582150482242c8bb919f0875090640b877707c23b646e9919f15d901f6025807d0447158c68a421f9b1216320c4c04b00d200b48064081a55e283a03fc7150e2e1fda03ec07d0c3a012c7df85e9077e36f40c4825080fb01f4034802f00fe0dc40408a7b141638b43a3851300963efc85481970c3e0754806802d028e003c0cd87190a3a152c2c3419b805e48141fa8e1280ff020453d8a5b141638b4025802f00d204cc41d807d07763efc1b081970cce0d9c0ea807f001e47a2088c037022104de03a82c08223273c4e5833f0a0d02063a3804b005e01a4099900d0c2600b40ec807d275a3efc854819b0c0a199c30c82510216002c004808110761cec33992051eba15b48384081805e01a41b881471412283c4fa808080fb01a4017804b201a07643a38111026e06241e183590c3e355c01d807c831300bc025900d0b2a08fa09bc083009600bc034900d270619ca088c04b186d042e29c85e30a6d02d639a91d48103012c01780810e32403428e82dd2391020672c83bb005e01a4099920506c23d241cd8ed90512148a03fc069005e075441d920507ea3d2494889011232139421b40558e8a1f3c3ea87ff127204da025c04b00fe20ec90283f5016a40dc5208a0d01020eec099836106ce01541118c50816b020403f804b077604cc41d8361240a10241fa8055005e01a405a80cd8eee0d9c39a881102160334628410b9eb2314407b88110eee1cd40ec80f90b0e293408587ab0de621a410090bf117a2f9205ac0550eee020403f804b077604cc41d836107060d9c902840907ea1cd41bc93ad005e01a40978f89102202d41f480cd85ba0764862858715d9020602a808118a1027e3aa809e816b1ddc2c085911022497408589690b6a04447b24081816a00bc034802d05ba0204025807f107600bc16e806903b202d41dd813306c20d9c90283f500aa1cd44fa8a5f19c610cc4808e0b155a236a05ac05500d2314405a85870e8502d6025807f107600bc16e806903b248141fa8055077604cc0668a5919c624042ad83e1031202d2066cef31cb23c1c6e38fd680ff01a403f860300d2087c016802f06e2088c50789f5019a0b7486140cd819a17a44158069005e0dc403f88bb009638cc10f822313da2b9c42d86ff10b2241c4808a9914122ba402a83bb0266088427f818b0c0a065432a8f110db224dc4e8881b139d088e034910b005d01fe10f80cd00fe4dd210fc05518a1033602a80cd18a10866480890704c1033602a80cd016a3b64034802f06e204cc02593ad07763d640ec821906ba201c2048845043e2f4c11182410c062f52120c56304821a844b4861917b622245eb42418eee3b642bf8521002e4efa111ced90d06162c37286070c5e2f5a10fc02f00d207e49a58201044200543418dad0c5e065a10cc02f05ba01a40ec80cd016a015476c813300964eb41dd83eb07360acc15b828905060864110821f11424d2c20492050e3e088c1c88907125222e463b4223a2a613fc816421f805e01a41cd828305720eec5d9821f1782239c0cb421f917221fc4ac8bc48433076407c81f9023a2d2a066c30500e6167c05a8055005e03347838c50819b1d240218a41148a3b2c72885391b8e033406541898b3e1d2402190370c5a290476585391b8e) (q (ReplayFast.packedGroup 6 0x4ce41ad82fd0cae15340c18a831c1e287c5788e83111e25046e242fd95223bcc0c1425783e600dc48e88c926a107ce0f9803704ae07cc10a82fd0c0a17a4340909914a6398489c857485fb07cc10a85e90eae00dc58186c100b2286210ac03703e623241c88215025e158c338421583e600dc4648215203e08541a782fd031a04c40f9803707ee0c840eb818885fb07cc01b83911c76049c1d28609008a0ec210ac1f3006e0e4471d834f042a0e94114834a842b0d3c0f98037072238ec17e88350e760854190439187fa0e42114ca831502287c741822887230fa41a7860507220eec1ce8185024601147418a1b142e383c73590cd02150fa61dd8391006e07cc464883500ae066c1d28e831dd60d2a1ddc3910c0a0d3c0f9861f077609442ca83e92132294470790190e8e34521f4c1f3078700dc1e143bb87fa020c2a681f30c3e3de41c88605069e00dc09883bb0787247485d43bb874a048c84c8a5114a6290c7078e610a6e3dbc0b98709040a0b7c7a38fc71e3203c21c8c605069e00dc0f988c90722187c80f83f70cca049c3cf82510b2a478c50d8a171c1e39ac866901883131dcc464883505c201c439d81551e663bdc705836703110e461fe803703e60e441d291f887633bbc1a54391830a066a1a7c131069e29ec1c6ce2d1cad0d3e1a78dcf1dca0d3c0f98dcf0a9a0e34091834f0e8e07cc1cc859f1b9e153418381310ee2144c01b88c913fe2b246c5802d00de47bc33e823f141e20c21c6c1230732144c6c58383805a01bc4ef434f83e6144c09883fd1cae29047a883830f720d3a1c1c0371c76181441a88c900ae0e741cc837b0e1240a40aa437b8a6e225c29c434f824600dc0f988351192015c1ce8e3b0c0a0e64098902f0e12154c29b41f3826207cc0919031069d0de62bb83758ab614721a7c1f302460ff48208a51061f383c0c141f5825e2ac20c1c5752786060c19041f3874e20bc01b81f303ea25043a2830f06ea2252187c6050c16183409788db102507d659a81f3105e00dc3a48dd10a9a44dc5a683f7116e407a0f9c1f503e606420fac3a7105e25043a2868103ea2bc45218a47048d07d689d889483e70de40fa83fd03e507d61d3882f026200dc1b3838f07ee0d3c5288a431c1e2cd477286071b5e49342ca82df126e3f1c8c241f383ea1d4c0e481f283eb181c0f9c1f3074e20bc0fa8891116e05520f9c71f039207cc18783798e922cd2187c71f039207cc39183a7105e00dc1878895126e374404187f286e716c43f9430f905e07d66e8854d2492156a0f9c3a7105e25043a2889506e62bc2098c037123204c452881f506f20dec187882f074e07ca1bdc3fd06f307d401b8ef48483048450d8a0f1d0631840a6931100023dc20fac1f502622bc401b88b711b623244a08745048200bc1d6860b111d09064178f8a83e71f041a741b18c1a2bf2098c03712321cd412088db19c2290c0988a4718a104c61fe80370482236c0978a4312321cd4712880f0eee421c16b89d5126e25447f384dd105e0e9c09893750ea6170c6fc87f71cd60bfc532849e8263290c1fe803712321cd471282d71fce090409788db210e25344ab8951101e275452687771c1e4f0c098845310e104c67c48037025e236c48c89d50f6e10340d8807503e602a42c181310d4106c626e81b11f010d662a691be8483290c01b89190e6a0d641208e2524120b5c3bb8037101e1d4c1fe8fe70b8645843fb837905fe003c1664379874e20bc3a983fd2082295457a8fe700a6170c9988f6b0fee24dc17f88950e0e0b3a1aec1211cc21a9c404816e84830904707927b1b8e0d642ba424186ba20ec120435d806e246439a835d245a1d14417860b21160dd69a18aea86bb00dc18789410e8a20bc1d3835d07fa0dce1d3882f14862bac7358355001e0a721aec895111a072445b938486b32a9c70781f5069600bc187860720021d1c7078a430b3e4d5c085434b8e8e182402290190b3e042a0fac03703e90c8e2ca8274861f00dc74042fd8d4e08a61148320830700dc17e891d061e0ec439d8575005e048c016882f0c0e0e9c3a481831412412445b86c91121060e4ec8182861f1cec01b812f11b6158c39b90bb1c1619c41288d150b9620dc30c897113950bf601781d906d2048c0168147005e0fdc1b48123006e282435389d920820d3441a88c9073a015c114c02f148a291a098c13104510bde3ea87cf126e489a099c575005e20bc09187710a9a0bd495d813285eb15342ca80830e5a2e1a099c22d0aea181c016802f105e1d140918e230ee201c4170808105fe0b445208a45154a283454a89f7234604cc15c8beb1e0629fc2bb875b058307641d842b9805a03dc086829583a6024a040c02d01e2487c07b810d073e074c53f80810291038e2ba83210e7608b47118dd104a2037428e82950a450376017882f0c0e165415a802d0e8a144c3b8905901c6037403882e103fe29045228a0d155e27dc3c488310762026a15ac74520e63a748d142a5a5821d0c14ac017073e03aa07ac73b0032008c82d80f5073e020c290428b8b72345418b896501e217ac3fc42838c0a396477987470ee2042c004828305fe3cea141c6051de61d1c08580090ee220d472c82e11e6e134426d889d0d76115c0aa4273906a245c948873b122e0aec41a8587033600dc11688cb10ea) (ReplayFast.packedGroup 6 0x14c8ed8410850f0fb40fb895112aa4c44143834a87db085406b895112aa00bc2f4882d0a261d1c1f641f792a207dc2f487470a260854017882d01ae25541f6cdc90502098e395872d035509060f4846a83ef255406b893712a209040fb834b14f608a671680ce83ef098c4aa80d7274e08544a8893726220c1c10681f70451098e4aa80d7274e254410a88a906fa20b409383fd06aa294452180ce848304bc4698191274e3de44e38229024e05a450d8e0f0ac6496c33885950c0a4b7430d42299dba3b4c3f580cf06060fd47ff421581ae25540f9883511920e140aa40d792a2255424f80d7042a090441a88c903061cec010802d03b2029408289a6814b04841a58a7b14164afa010c1f31eb2060c41a8075276e162401a80a5069629fc4608a7b0452282c1ce80210295090610a849f008a035c4a8874712aa098c1d2836f0482284c5288e0f021618141e3c5632389098e49b895512a2127c06b821504c60f1c25281d9005a0dc40908ed9055e161c0a78a091de60fb428e44a586e20c0c1fc84a5005640142b18eb3094f38141a544a59db23f4c1a58a7b14164ad21e3c121008a1d1c2898107005a18548928595078d12760908495039e37640e980750b1245fa24ac147029600b4194426392a2035c49b895512a6252c24f8215092a254406b856304a21654469812f042a127c3a38955126e366c5648ecb04c512563b88121008a1d1c1a5860914f62a0c7658a0b143e2b24741816b26020e741d284950df604347ac87d50f9a16543ff85f50b1215f42c2802d1ec226cc95a421592a21dd44aa849f01ae254424e802f042a0dbc091882d0e8e144c1fe835314a2290c389872b148e3f4a24ec02f042a180c1b78123064200b42f98a090299095e0178215105a1d1c289872d26da1b9a06bc951093e1d1c2898955126e0e642cf80d7094600bc10a8603094a373c29c854d0c8e129c24e8ac9158e4a543968256894f048c3808771135e44a456e802d2289129610a882d14f639ac9b544a386963bac05040d792a2127c4aa80d7005e2edc0178a5126d2085206bc0d7093f127c469861b025e204a24fc5e90eae25444aa8937093e4c4458183070732013427185091d7212941ce84a2894b142410683070242318450d8a171d5a27945058a67094a129c286814d028e106c1ad450d800600b473d80d08a1304840f98503874a09a450944e3803e083409083671c8231847568a67094e0fd43f5836f03e5127e2ba88a9114a18142f4812112a225541cc820d09c2286c50b8a4313ca282c2ad85a707320c1c2f481210eae151c93d80150ee24b04010814d0296000c01681cf2456162461440218042007c24f44e187323ca2251d0851161127e1b389b303e60d8224ec30706b3167c3ea40d792a2255449b83070b3e035c3ff87d115923b2c1ac40d792aa254c4a8859f060e08340978747126e01141ac8a831d963d0c56480d701a21f5407b806f0ee22ea42c643598b3e234c09787471b9e0d6480c42418c060d2c707824088ff3ab46304479825e234c4e540ef862e16e46c480ee88eb07c401980b288a70534224c36f077a49a2223c11f024e4a5a21bc77324ad10a6097839911a613dc91889d30e8e1ffc92a4425825e240448289552435108e0398f7e8807391c3a889650cce2102200c073060a1fb21a7c54d03ba0eec1de834e87d31c2442b43bba4b616541cc8127069e0e740d08f271d5e40421a7d0070e2e1c546e4851f0aee46ac955806f24b60d3c48283bb053e186c30b81031e260bfc3b982e1226a0b421ddd25b1b92147c803834f0aee46ac2ca839912ca1f4c55c81a113f640421a7c7190e2a255446988ac83bb15341e483bb069e0eec03781dd0bd2144c017839907d2048c016817782ee20c21f4c5e9077600bc0ee836b105a0f241cc854d24b620342ca872d12160b8c7928add15ce39644fd832d14c2067c31d896509b613641fa8ea2877700bc0ee836b105a1534894872d12160eec79283b195ba396479c41dd8a9a07741d883bb832200bc1b783c90c3e0c9c41685e922521cb41158add065a259414f8fde87630f241a7c61f064e17a4289839900de0d3c0c8802f105a048c1b7802d1f9608aa1a7c3c90c3e065c2f4802f07320d3c4b2829f03221ddc07c806f0a26048c01681d3070620444f98ab6869f065c07c806f0bd2144c01783990b3e0644091802d18710bf60178a7b267a06420eec54d03ba181496f927b0bd2144c017882d07321cb412a859f0e8e1dc48a542558bd2144c1cc834f04aa1c5c39182fd116e3dda1a7c06f0bd2144c0178399069e372429187190e661da47bb425585c21dcc4b287510e5a01bc2f48513005e0e6427b9131102e16543fa90b9033e3dfc5208e5901ee03e494a8ab9140e1bec2b841dd8a9a077496f85e90a2600bc1e483990a9a01bc12a834f24b637242ca8523053e24dc4b28747072304fc31b434f905a048c023802d1f950956289802f0a9a33cc406900502460dbc01680150032275c0c58a0904aa08820eec5e90a2600bc1e483990a9a255473188b7053e3f7c17e880d123e161c6f4812307061ec41f08a4103b90bf67ef806f005e20b4396900702460dbc301802d13ae4c9214fc7150ebd095e289854d101a4cf4894418383e600dc48e829f006e24740f9802f04ae108c305937f116e))) (q (q (ReplayFast.packedGroup 6 0x4242a6831884fb03d400d85e90166033c01b896504fa00b422482a3256a282472c8f070ab64a1c94b42a380360a1e6fa8e9084fb03d400d82738ab646aa07ac0b3019e00dc4b288010e5a241407a8026849f161428f411f958a275c3858636808f011c90e92b481eb1dc41828fe0804f15d400dc0b3019e00dc4b287750036009c017882d01ea2004396890505c20cb455c879681eb006c76c8587055e372c067801b006e259407a8595012a158c45f854d004e00bc05980710a2600b42248123023e14bc33e8cdc823f00bc09181098cae23c40a640f5804e03d471180cf006e08b400d802f105a0f244b287750e8e144c05989370212153408f802d0892048c13982af200a00640c581b30c0a22fc0a68a0913da2b1454c8ae70f96093c32a42738e5a183c31b411f821215340678037003625943a38937072246aa084c02701ea388c0678037045a0f2400d89650eea1d1c49b800b159218dc157810904b604a445f818b0c0a3b7c6d74109819e00dc4b287750e8e24dc00d802701ea08b4711800b15921f5417f8637055e02cc01789f3079201c40848a091de627646d793670c0a0b240c582b920b50426013802f0246033c01b801b08923154059400b879200bc2898ecb141a4a5429a8daf0e5a002c0008605055e062c229812881eb009c00d80cf006e25943ba89370b3e0c140ee92c4804f006c0598071019e00dc4b28775126e009c2cf8305016e4b141438ac70cc20d3a013c01b016601c4067803712ca009c07a8ac71576198412d82e1063d03d6067803712ca009c2b180950b2a04bc00d80b300e21dd43a38513126e18dc3e5858704b61ffc0168449260617e4504849d0219009e00d80b300e2033c01b89650e8e144c45f834b0c1229ec7798e2d0cc22a4488d882d1bb61cb4157880d0cad006e05980cf006e259c4af8965126e20d400d88b7119a22740848027069618242448ef31d9600b45488ac900723b946e88e97016e15f42ed839f1c86078c1129054804f144c05980cf006e2594017827315922b1c76580270732373c99e8ee4804f09cc5638e2d0036226c44e873b106a02cc03880cf006e25943ba896701ea26d417f802705a21ca4170811e84e7006c44d889d0e7620d4067803712ca1dd43a38967126e02dc07a89b505fe009c3e687291002047e3bd82a28213006c44e88cd019e00dc4b287750e8e02cc49b8273259a29047b38a0d15a202dc07a89b505fe047c0844273819e00dc4b287750a2602cc02282e68037033c01b89650eea144c059801b04e6011413e82e7869629ec7169125222d09f600d873b106a033c01b895f0e6e42ec2c38f5d126109ce059801b05ba1cec41a80cf006e25943ba802f259a0fec5208e59141a296441981d709ca10e2084c02f0f9a20042c3908d007102de3ba83050211006e41a80b300e2033c01b89650eea24dc05b8461005a1224017812300360c14044827c8037033c01b80b7016620d4230802d09120f2439d8967003622c438e8d6d21ce249c705401b819e00dc05b80b3106a118401684890792006c2c3827310420b9c6f94489816601c428980cf006e2594022834b088e1fea230c38f02a9006e49b80b300e2033c01b89650e8e200417085ed05fe02dc41a896712be229c00d87810d2a15bc2d68631007200bc11681230101006e400873b006e1ca400d873b0476382c292846106362ca205bc73b019e00dc4af8965025e158c39b90b50afa148c3388781003602da07ac22d1c4603d44da4475905a048c42c921d029d0fb675c83bd1dba0d821acc02f006e1cd47ad81d705ba0fec96684e51cb2296421c433d906a1222059c58901650c6e2e585dd01290a9e2ad9128850f042474d834a84fb2b3c08441798b2a3482084c74706b102ce0598c50816f229c452872881673b54067803712ca09f44b38109100224dc956854d012a171403c869d016e1d1c3b887cd158e2aec5648ecb0a2600d40bc8d8b0e5a0c7c0ee929505ae0d2c94b80af01664e940fe811484fb033c01b89650e8e1dc449b880102121f345638abb15923b2c6c4826b05ae0c7c190834b0e6d06ce30f89b48213033c01b8965060a362408482d704d50426067803712ca24dc1828d8902120bfc400877103662ae418f8d8b06421cdc0418045069618240788a83143e429a0d9c7471de62b143e5859505b202541a585628213033c01b8965060a033c01b896510021dc449b8ea70fca242427293a5007222fc97080d881af089c15340cf81ae033c96f40d7819e035c4a88955126e15342c48039274a0a1c1f683f706d604243a38c3b067a3ed4753827d09be0c0c2068b3716560cc418d410987ee162401c85e9266e39ac1818a65036604241068ea687db16242a6855b062601d419ec7750fc50c4e0f8803308ea02b416b80851b110a1e4a880d7019e255449b8d53005e156c9d2834b150629ac53d8e2d0b120c0c1fc81b3206e3a9a0fbcfd9203600bc1c2891d1dee00fc398806b035a365418941b384124982067c95112aa0fb406781b3060e0e64037820d0a9a08542ad41b392aa254406b81f707da033c106806f07320c1c92d859501a206cc4fe42158b3e0cf2067c1f712a2033c9ae8747126e255406b93a90f21033e1f681f7042a035c4a8894b12aa0a1c45288a91b92033c5208f511d964cdc1a58edd06ca) (ReplayFast.packedGroup 6 0x48c96087430286005c03180350aee01c4842809713de39644eb82cd018207fa10bc3f3025e21a45b68b5f25820514031821716950b0e09782c300362de43728b73131201741f88847058a1dac13b82e7035e4e52372c12f0ece146a364c74316d91abe4bc88bd0d5d1b065bb85db0bce2da47d28b728d7722f44c086af80362de21ebc777101e0f5a2cbc7970ffe1fd43fb89370b2a165c09246a580e62d0234ad06300e23d22344d2df235637443a2818d0d1215d428987c327851a268d587711ba222ec6e4925b0b2a1bec3a284ff0c161a2476e8305263229047b38aa515a238e46e087cf073a239449b87ff1f5637544e846898082049c1d58eab0a91001e7798db91b6e1a24003802d0d2a1cb4555468f80821a3a34ac0411ba21534340868f8a6a3adc9d446899b723bcc020806f0d12048409387730f3a1cb46e88c710a9a3adc2ad4689a60e1e7438789d6891709442ca901927861824245467b8246240448b81d907f60da416e8a4a8ab31d24330855886170c4418582c68ce7073c0ec83ff08d519c6305906a8cd320b40f9465b824201041c1464f90563b642c886f725aa1eca30cc0430c3119363058e388c33048c016806f0a2602241c18b0f14a627fc17f9367142603241fa86188c8f081426d41098246042450446379d3e26ba318c61b0eae3ae41c482c9006e234a316c2750c123b7a29fc5410a7e0252314c03705fe0c1c1a8461d8e8e0d2c80c88d30c0a076a30cc2050bd70e7426d45938e6a245c2c9831b0f6517662ec85eb012918564f68ae710b5184e50688308c1f158c80245e58082074c2f28e490b0518063ff90611bd106c649b801b105606c22a8c5511b1115fe50f857e8be71d241d6860d008a22445788af31c1e39849e1837b024238fa134c489074a049c1344059806e17a44698e910c36016450c81da8bc724e4931407d919201f473145e18e5a377a20fc073083d15460208550827f04fc6e845d780361bd22e9c3fb1f31173600d934488eb0dbc23a42ad80860ab205cc72d0171172e8bd81e68b8b0b847b445c18e9249aa2ddc037257116b69158d888b4f43d40f84215808608520d8c74903610ae615c8d888523166414845a58eb601d22cbc7492791163e28993028b1b0764460458b8e8a468a2c1c06f231115fe8f181908ae701047ed45718e8a422a2b7ca7503e515b600d88b486e71d4c1b9421992160862028c81100a10cde48e8336833f067c18b40d5923a03522b5c1f3070915a699f81f28aa724e48b2454f905e2d322a2c01b1df114de3a491368a6716940f9452784164bc2287c12f21111436020901089c70c1485c44a78ea244c2252c72d2209127e81d81f289134cdc0f94479803611e2233d05f00350d463bb835088c3006c6be445391ca4e9a21cc3692541105e1fd90f280c301846e843c5923607ca1dacd8703e50e4675c84168713006c420434f80363aa2196c01b1aed0c6600d88ac85fb258400d42e78dfa04ba164c01b11550a7e00d829e8393182c0e4409f878a027a151c01b26b50a1e2d691ca83b7006c457411f803622ca07dc80d01f63b64037839900360b741fd80850eee161c8db881107c200e46e68595217224041b5882d059a367c52080f915c226e442c40fb805e3f5c253911a81eb297421a40cf8bd20f241cc801b0c3e0bf44578dcf03ba2332026c04d019e0fac16e802f072e1cd40ec802d072600ec3ba807126924b32026c04d019f1d4400d8fd7072e20d485f934f076a233c456404d809a0e64090802d03b6144c49f40b382423fa2026c36700e215d4013c12103b200b49448f0c8037033c01b896512ce02cc00d87570bd203d441a82a3005a048402681d9004e1cd407d877505ba0d9c0a38a091cb2313c36f8d471e564c444a7877b113a0a1a013c0b30546013400d85e9005a033c01b8965126e1dc4400890905c6009c1cc806f023e09643cd872b06f1047e0908037157202f408f40fb81660a8c02681d9003617a4090802d01ea20d43ab80cf006e1cd407d8a41141a4234942907f12ee1e842ab40fb8166013416e8071019e00dc4b2877501ea20d462782d3077a0fd41af404d803617a407d82a3024203d405980cf006e2594013839905921cd448b82bb05ce0bbc44e88cb16060054026805915260a3416388210b0e37ca173c3050eea01bc016836706fe156c2c382e70e861ffc0a6846520050b9e2ad8587017a1d0c9858cdc859302cc013806f0732006c2f480fb0546048401680f5106a033c01b8965126e20042ad80bd023e282455c82e705920d9c1c4814d0d4a4b02173c7c5060a3e12164c73b0ee201bc090802d05ce1f2c37f870b151e27f416442e78e761dc4090802d15922b3c1c18e510e0a0b2680884f50592073c94283791fa10b26235846712020b5c3cb42a381ea006c3404287a15e4a4207dc0f5003604e207ac01b01ea03ec143427d9db2162c6e540fb81ea006c07d8a0904fa09ca120c7c509ea090213ec01b0bd202cc0678037005a112495a40fb8166009c037839901ea33cc06788bf003617a407d8127006e09cc0168449256a04264eb89ed0e0a2b9c4d740fb803602cc067803712ca09f4084911b1e6243c41f68e5905ba241c87984c7098a0d9c52c843b03ae16cc07d410980364c4430280cf26ba22fc2f480b3006e00b422481210c06)) (q (ReplayFast.packedGroup 6 0x199c5ba898310fe105c27b4023812e2dc458a8b6f004608bc0518111046e06ec0e281c3169609345b284b30466017e02f8063005108be04b8b7116a609241218167040e08245b28b4b16c212d425884a916f22d740788b6303160fec1de887d0c1a2dd42e187bf127227245b9418b812e2dc427b845d12fa2dda088cb6f0146062c0888b6b04a208d426684b3097e13245bc8b6516c62d7419287c91e361824306822e846b2dbc5b082350c1622043378b74846b0c9c304931084672dbc5b0818b014612ec27c8b79035a222419341758d9e008a08fc34707f611545af40df82fe08b45b08b6f031604445b580df111209bc5bc40df8bd2167c25387510e460d3a051c11100462dbc58a811f16f2028c5b08497091a22245ae8b6303b6071c11c82351c46094406f81748147028c0be421783e60ed41b583f7221907fe22a845d16be21345bb40a38222008c11982510316047c5bc81ff01460f8c5b78239042e1a2c34c869d038e2d8c2488b5d051e0cc403583cd0a0e069479141ff812e2dc4126848116962d840dd823902f9047e011809716e2006c08f8b65049a2d2c0dd8239005e05f41d38b60823f006c0c582a316dd04460c5802316de07fc08f80a30222006c151c9b716ea22045b0823307c605f410bc3d50c1a0a4c98241ff831607fc10b80a3097604420ffc18b00462dbc04b8b71099a12cc25f84c916f22d945b18b5d049a0c945a5817d037608dc073931d03fe08be476809716e22dbc35c9043128a234c1fd8b0916ea23cc1ef84e8842f008c08f809716e2062c5b78b61042e09bc5bc8889045e0c9a137c959099e08c61828b5c842f2dbc11680e7263a0c9c0ffc60d0b65047e04b8b71049a2d2c0dd8239046a05f40748b6108fa2d72088cb7903162dbc10b8111137e270c5ba887d03b6047c11980e916ba0c0c9bd411196f2085c0c58b6f012e2ddc0ff89c916ea21f40ed83e304660444074818316ba21342488b5f087e2d8a0ffcb7903162dbc04b89cb03fe08c4469888912822d842dc823383f605f2118c09716e2190c2e38b66842f062c5b7809716e212cc5b08889064e076c32189bf13922d9c2e381fe8317008c5b7809716e200dc0c5821716f225f44c1898713162ddc5ba8b7316ca0fc419f84b3095a14445b08b6308ae22245af83470721085e01b809716e212ec5b28997133e2ddc5b988ef05fa1f820c5c09716e21b6c01b802316de2dac0c58b790036133425d8b6116ca22044cb8b7516ee23bc33782fd081e2d9a0c5cb6b006e2dbc04b821716e1008e5b7809716e2008c01b818b0daa1b4c5bc8b6b042f262c5b284b3096e2d845ae88890f92397a0c5c09716e2008c36d80370d261a0c5a9824904862d945a581690da216dc5bc820712fa06445bb81fd08b905a65a9809716d61b5c25c8b5d018a03c2011c09716e205a436889570daa256c5a98209041609242938e2301e2028c011818b066211ca0b4c21716de025c5b88b7902d220ac443887d16ea08c45a986d70492028c4df8b7716da21442d785b70a2a16d2118c87d16ea22245b083e70da608cc369826f1b7a1834017823112820f3c40b828f153509be89f8941012908ce7d3917282d32dbc04b8b7102d2234c117c63d16d905a610b81db023e08cc1378b530da62dac11781fb02d20c0c3de8b5d16e62094239416996de2d4c3698b6b262214b404b8b7116ea191408f822f1ef2076c1ce8b1722c243ec39688291d7214c40938a1702d108be36985e9045e167c253426f812e2dc412482430926126c10480a316962d8c5ae83b706623c7a119c11f03b6025c5b883bd04662d4c12480a309ee12a41fd8b6284671b4c2648b6b16ba1f24727421796de025c5b8821704de232471d883505462dd416486450eae0b140f982e701062dac36b859f04650b9e04b8b7116de2dd43228578858b1a4c3418337066607540fe8b4a84ef232401781f31cc509be5bc8b6f012e2dc443e8b7511b6190c303855b16cd085e36a895b16a608240f9802e812f0b14097842f012e085c5ba88bd003609dc5bc898516c9085e04b821704de2d2a161c03716ea22fc45e88351eed085e21782170d5a0b0c4348b5f028b05145b64097885e00dc04b82170d5a04bc17386c30d8a069c5b78b3316d614a43038b6710c2425a217c097042e04bc4d68975137a271437d8b7316f22dd45b2875d07be0cac40581a715a62b54017853b1f5210bc33c88c308f6137c1b78b6308962d7a217c87f10fa2d840c28b6e812f085c0978097135a25d45b98b790f7a2dac2e785c90d91025e10b86ad025e00dc3368b730d7620045ba82c310d2025c48b8b5f00d642141b4802e858b085c9cf85e70b9e2dcc5b582c50f7a2de447789750d8e0bf2162d39f0bce10bc2e785db058a2db2217c2170d5a25d42ce809c858b04bc0b88dcd0071099e303862f16dd085e10b86c124f5085e360812f04ce0b1421782170df62dac04a82510416167c5a98a9f034e05fc5b7442f858a099c3608b77025e2c5c68a8217102e1bec5b981ff0f1a069c01785fb0246010c2c4845f070627ca162c2670d822ddc09789050d5e025c5ba42678d82496c10bc5d50b9207fe5b98b771f4a2da204bc12f07e6025c0d7806302874b045b64097842e2ddc0978b1704ee09bc1338b6516962d4c217847108da0dfc1fa8b6d03e6) (ReplayFast.packedGroup 6 0x203c3ec87df0ee628ec06c907e818b1374031811f012e2dc42628959098e2d744cf8b53018a2dcc3f08b6a823f1374035809716e2089418b9143054213644cf87e116e5018e26080628223025c03584dd04f2073c5b88b530d7e013c0888121023e000c0db807100e6084c5138aa9027a2d8c0a18a41141a051c0a483690d46102c371809716e2262c5bc84c505560bf20a1c7751fe6162456b413d812e2dc45a986bf00d6047c03981b70426289453980030eea137413c81cf009e044409083f508320b2c057814716ba24dc00d84cb14121d145b08ac50f9a0f64195899f09dd047e3ba809716e22d4c35f84dd00d6047c16886df05a60bfc19283f50372107426b821316ee23bc1558a2505fa29cc4d584ef07be2dd209dc147005a314208fca41141a025c03584dd04f2073c0278111024204ec0a38495005a047a09dca41012e01ac26e82790222013c20c842d06d20dc45b18b7708121ad4100811fa76e3b2c1a5855b1b15044602784dd00d6025c5b8809d03421dd406f827902b2079c5b68b5f00e2192420c82d316ce2904765834b0ab5037e1028225060a01cc36f80411c7903063258b6c815f018c26a404f89ba01ac04b8b71005e06340ca8221032e013c0578b791316025c035827909aa07041fa84d905fe2de45b081cf162a03043f381ed06d2104c5af86910d2e1a6c47a83970726273c464886b0512222413388fd16da2dbc29e92c0818300b40389198815f13740278b61012e2dc4035822116a61afc13c802f015e13145b181b9068e08445af8a2514e60fec23184eb132e2dda057c4dd009e2d841ec809700d6088413c8b53031a2c5c5ae84d111f607040e7802f0246104c0f584e7005a29bc94d8f9b0182083a027c06b032e08840ca809716e206141e4818100c62dbc26592f90c8a190c9988b5d009e2dd45b388e701060c14078406b812e2dc4011806b16ca09245a9817d01bd01ae011802f012e2dc40358b6101be2d4c1218b4b015e2de4257811f16c502be04b8b71004601ac06f8b5304862d2c1f7818b015e261c288833f16e502be04b8b71004601ac06f8b5304862d2c0c58b61005e02bc5af834706d60da45b1819109562db45ae864916ce03a4041918681d31f243df8b6b0ba22dca057c09716e2008c03580df16a6090c5a5818b16c20fbc0178159072e0e4c15b81af047a236c43f8b7480d7008c017809716e205f425a84a916a62de45b1824316960fec0c54063812e2dc45b28063004609240be8b5280c7025c5b88b7916ca262c35e80e916a609e403580af00c629bc5398f9b14ae084c33b86e280c72de40748b53012e2dc44c586bd09d604ec0888b630372084c5138aa900c504ee1ce809716e200bc0c681850792065c0918b6f105e18f459285ca80c7025c5b88b79131613ac0888b6308322d7c0ac80630771044604b8b71131613ac1ce84bd16ba0c943e387bf09de2dcc1ef83db16ea2d7c4dd815906ae0e5c09088c910c6236c4358670815f01ac5bc8b6501d22d4c04b8b7113161af404e831722862d7426b85950b860c940578a6f09d613bc14b83df07b60c245ba8b5f14920d5c1cb8a2511923d1410740af8a763e6c4a3867f042501ae04b8b7916ca2dc44c586bd015e01ac5378a730a76295c4a386750dc501ae04e80e916a6025c5b8898b0d7a13ac0888b6311da0fec4a3802f160e295c031813b0dc1018e09e806300d6050a088c4eb07ca12f45ae8325018a13bc5b583df07b62dd45af8357072e0e4c46d80830512050a057c0af097a08c2057c09716f22d94074827916a62dc44c58b1716c6135c0578a6f09d610645af815907f604441de413b8d462db2088c28f07ca0fec36f831d005e290415982bd008204847658383073604f47788d8a815f0a3c17f81b9012e2dc435e8f9b0422010418e8775066a02bc21140e9812e2dc44c586bd044a12fc264825d16c62d745a588ed083613ac537853b060a251a070c02d0cb601bc4f98092815f1ef45b9405b83e60e941b58b6116be0f3415483948047008c04b8b71162a016c5a58243049a2d4c5b2817502220fbc0fd823900f6070c0e3805f16c606b40d286650cce496c5ba8b6d01ce00a41b1815b109e2d7a02dc023012e2dc458a81530cca199c02d86930d3206ec0de81c1037e2d4c5b1805f0492081c5b2825107de06940ab81a70052150431c841680b7008c0a9866516ce199c5ba8761012e2dc458a813b034e07140d2805b015e2d944ce824907be2d4c0ba82370472094407480e116ba017c19285ff09d229cc5388a871f52231431c8554838b2db45ba809716e20fbc1f58b6516be267442783a2834f2db45ba809716e205645af884f10e2407c22e899d16c9054e04b8b71034e2d9c5b6806b0c9606b41f98b748277008c332866716ea2db409d815916be213c6e840af804601ac5b380af037e069c333815316ea115422e81ff10e1069e04b8b710c922db20a9c06b034604ee0fe81f9258502be0318023162a017c2ff8153037a069c09d8667038a07f40fc86b3015d07165ba845d03fe4d42088c09716e2073c1218b5302ea071411b811100c63dcc0e981d703461b6c27b4111812e2dc41218b53095a2d8c25d8b7909662d841f781110045071604b8b7104862d4c2568b6309762de42598b6107de008c58a81c50386017c088c1ad034a))))) (q (q (q (ReplayFast.packedGroup 6 0x3945208bef189a3d4424c83b4800b028c017805b01be0ff407491b5027a1d4400d8e230252144c04b866903e600dc02e8dc9031a205c6798d150b7203cc07e87f30ee60b842e285650ace05c417f83150e4a1df47688dcd005229045228e590aee176c03d8f5113ee2ae420a8db91202214c4e883530a02001416392070b4a0e2c1258cd280bb00bc02d80df01460ff407491b5027a006c7118129012e00dc40b8d150b7203cc0b880fd062a37242b28567031a017428082c707160a3422c815c80bb00dc2dc83fd236a04f4253877d0e4a458417080f31b9200a403d841501a6039400d811f00ba008c1228bee827b19a41d387490c0e4924035411f85ae16e468a8037102e46d41fe85130cd21dcc2e28ed10e92290472c801b094e2a5455c817101fa1c941a4877d007600a403d84151c121d2400d8db9120227344e888b70db2176c328852d1a1103a601781f300b6180c05180970cd200dc1fe80c126ce3f3c45d8a511202290c07487731cae047c00182d505fe03ca08fc02f07fa07cc02d860326ce294c3538e208223048c0a640e9a6aa09841a882d70b220bfc03882cc8147037c02d802f0e8e03a408887750145044607480df0ee2095a074c12901be1d1c289809700b600bc3348dc907fa41443ba8ddb0502003c00480730e2629ec5758fb524de29441bd806b0e4e0d54070c605073a0d3a06fc09700b600bc33481f30bd20e9c45d836d0e8a25044468af115d6290c6ed8011053903163018637142503061b7860326524d9a04bc05b005e07cc37f87010e5a0ff404b936714a2290c4638e23014617a41d388bb1cde127c99840a387fa07cc9b38a511486231c52a8af50c0600dc03580a3015f16e48b040a383e60ff49b38a530d4e2944521836f024600dc1818a471d6601d401a8591029e16340834097805e07cc6e4826280d707cc1d386071c71016e0c8806b0c3e016a035c02f024607cc1df806b0a26224c0358513005e0e9c0f983fd26ce294470780970086371c1384097805e04bc0f983fd26ce29441118aa7148600dc52390010b2a087a035c3bf005e07cc1fe936713b22b745288aa7148619a401b8ebd26ea1c74523829d06061dd43908011059e1c4c16b878b0c9d018e037808880b700dc1e3404fa6ce0dbc3018fe48047013c0318b790036016c5b2806b00460eb45b083e507aa0f441478b5d090611dc5a98b630daa09741ab846716962d7c0a2809c80d7016c5b2806316f2006c027809716e200bc1d38b6107ca05f40c283cf16a62dbc149824925f2072475e405b80c62de400d804f006e0fbc4d88b77014601ac1368b4b0862109c5af8b63015e016c1d6835716c102be017818d072e07ca035c0a309ba018c5bc801b009e008c035802f074e085a051c04f006e018c5bc89b716ea1414011806b005e2d2c0ff81f280c7013c01b806316ee02bc0518505004601ac0178b4b03e611545af885316d9028e05783ef09ba013c06080230a0e01ac05140c1815e0fbc0318b77009e09b41328b4b16a610c4213849916be2d8c5b0835703e6016c1cb818c815f018c0278b65090211ec242848716c22d8c5ae8b53051e05f4011815f04ba2d7c238842b1695018e49b804f006e025c480806316ca120423d8485090e2d845b18b5d16a60a3c0be802302be09745af8b4b0856247448f87730e5a0b3c5208e591d962ae43ce87970aee1ffc2fc85f50ab6274c2a683230cdd018e02784dd07de018c0e7826d08ba008c28380a3805e0cc410b849716b9018e0278037169601ac031850480d7013c04b8b710046090c5a9817f0145018e0278037137e2dd45a5806304ca2d4c2498b6311ea104403b863280c7025c5b881d903ae03040d0404f812e2dc4035804f16ca0fbc13684ff09ea2d2c0318b63084e10845bb8b5f018a2de44c18987015e2dd45b980b10ece21a40ec884703410316062806b009e2d941368b4b09ea018c5b1842716ee13fc13288ef05fa1b343688168818b01ac0278b6504da2d2c27a806316c610845af842716ee13fc04e81d9016213b41fd86b1015e2de425a88ef06ca24a443240af80d6013c5b2826d169613d40318b6308422d7c2138b7709fe025c5b88983130e2dd45b98869125a1e8a031c06b009e2d941368b4b09ea13fc04b8b71095e2de44c3897d16e62ddc031809d03b202c435890bd0f45018e04b8b7100d6013c5b284ff095e2de44c38b7313062dd43b384ab16ba09b45a584fb09ea209c074927716ce0764406404f80d6025c58b84dd009e02bc03180c516c2037c5a98279022205840b181cf03d607a4016929a815f013c26e806b012e2dc458b8b63015e24dc00d811f0eea037c5a9827902221afc0dc81cf03d607a4016807101c2048494d80930426058c0b289ef13e6289472c8ae9141a29cc168888f028e0f74273411f8036025c5b88959133a267c5ba8b7307e61d9c47487e10fb6199c3378b6b0a862dbc2948b66815f2d8c02784dd00d6025c5b88b79015e1af44c588ed04ba037c4a38b4b1612106c49740c589ba01ac04b8b7100c603145b08b7907b21af44c5811f04ba130c5a58b5d0d520c942778a7314ae1b8a08fc09716e203145bc898b009e1374031811f008201cc1fa806b013a2c5c13c84d9039e0bfc07082cd1b3e1f9c5208e590b2a3d4455c813d0ffe1f5a09ecb1516e6) (q (ReplayFast.packedGroup 6 0x37403e804f000a0034116806b0c0615942b385871db2245c04182bb14fe00ec185921e80d71dd400280dd0792006c03e804f0a9a00bc09180cf001a08b42b285671db201ac224882d117e315450489ed13b21d8c54c8e290cae135430284f1108e076a035c071005a245c04182bb00d603c45f5831106162a4c96540dd80fa013c2a680cf0e8e144c002800d045a00bc4178607117a426c941859515e22bcc3ba871313d21cac32b85650266180c2c3891710da29fc3918beb0bb21eaa03ec02f01ba038c3b88c5700fa396455c825881c7001416e81d9005e0da40268775026e315c1fd811f0c0639644148ed914b22b7c43a40dd805e20bc3ba811e80bb24dc26a404f800a0034116802f00ba0b0409f84f701ba006c1e484d507ea013c08840dda4f61dc40068251005a033c7118005045a00bc06e80e3054a0dbc39680a30d4e4ee209fc05d24f61dc4002813f079204dc3018110827f003402e82c124f6094401680cf1c460014116802f01ba038c15288bb121611d202ed27b001a09442ca80cf0e8e388c002822d005e200482c82e1054a017409e801b0792136426d84f50882110c0e98bbc827b20bc30382b480bb003400280cf0e8e00bc400905905c208b41b481d900ba052c00d83c9141a136426d8a5d09ba0fd42194137805e0da40ec8a2b189d047e091836901d3313c069c3fb0751033e0068574815f1d14017882f001a388c002822d127222f42c5888d0c0a4e1a03ec12306d2313c7a08e2680d703dc086839f0bb2074c3d892d702910036035819100d6033c3b881370e8e010c2cf800d01d204f2006c1370b3e1d1c0678771000a02bc03e80cf001a153409b8dcf14f601bc7078af115063d0c2cf80430e8e1dc40358005005e20bc17a860726c600e437485df0636063407c8b99172e032c5ca87bf0c96222a057c1370b3e0014006854d1b9e2a0c7a180430c76033c7658ac90e8e1dc4035802f100202bc3e780d305fe020c01c85df06362e645cd8c1a819f01ac006854d005e0c1403981370086167c6e78a831e86032c0c680f9010b1644067406b801a158c08f800d00d61dc42ad87470b3e021409ec0d30155021608f800d00d6156c2a680350b1200bc3b8859f1dce2e1a035c11f001a1534002802f0b220c143ba8073026e1d1c021859f1b9e02143da821500d629ec5418ecb05ae24dc10283c91c5a3d0c564903701961f3c1fa83fb01ee1ffc26a8d45016104de2ad800c823f00bc091800d0a9a01bc016855b0a26010c3fd8dce8223066c13b40e98c0e14e453d9363048d033e3ba803314f62a0c7168f43206e18d41fd80f7221101ae03980430e8e181c0578539020e29ec7168a78801b003496f405b919a076a006c05b0322016c00280950b2a01ac00687470086033c3b880e900fb034c03e40e98ee21d1c00280950b2a181c29c89431ba10036035805b000a02542ca802f0bd220bc3a282730ee21a2434080f90e5a4c6418282e11482108c0068aae81cb372412740df8e8a27444ea8937116e3b12035c05b000a02542ca802f00d61d1c02180af019e1dc46e880d38086001401781dd105a1cb487640cf80b646aa057c82f127222f430385c080d7016c00280950b2a17a4139813f20e5016e016802f0246001404a859500b6144c3a3804300c64cf45298acf14f627f429a85390c76181403580cf105e02bc3b89073146e1cb40fa40af8e8e1dd405b8601126e24e44448a130a1d01ae01781230a2600b403780430cfa283c0318a45000a20c431f86070f8a052400d83c903a64cd202dc005012a16540358ebd0e2a016c016931905c229144fb81ca80b73af438e802f0bd220bc02d92a7060a1dd42f48745005e20bc00289390faa2b245638ae11c5a1b7c16b859311720dbc15788591202107a035c5e90e8a00b40178123000a02542ca806b24f61dc498c830514823d9c5068ad120e61f543e784f7126e1ffc06980af06de24744e88def0df5034e27b86030e86247437489d080ab01bc5048a0f158a27d404d80930aee03dc07c8054815f00b4051c111005d025e1a3814c80d717a4017882f00b7048c1b4805a80bb41cc3098ac880b70fec1d48f06800b00bc01b805b01be028c0748129000a00cc1fe805d1c4646d409e806b026e129c9a680f280d7028c2dc805d805e016c06f80e90086017403580050146144c04b81f3006e1dcc14883011482291494a8e51015e1534295881708a2162472585f904161bea057c0df005e03a402d804300ba028c3a8801b000a00cc01b80af0b2a1fcc38b8ab2815f03a401780df07fa02bc0c6406b806e028c017805b01be0ff4074880d027a45842ca818d00d602be021820b21f2392a035c037014600bc02d80df07fa03a4406813d015d001607480a301be016c0178037000a010c02e806b01ca20348b0862907fa165429a870701a6231a072c0e901ca0632089c36b0c821292072c0e5000a037c021802f0b2a3ec41c689fc81cb028c017805b01be03a4002804300ba00dc8b083010522034e5228e5123e901ae017805b01be03a4002804300ba028c01b8a7b1c5a01ac2ca8e5722c101ae5418f4301be03a40028043022501763a4860700d638441bd4005805e016c05180e90252037c1fe91b5027a001416e875100360ff401b85b901e603f43f991610e4a3b3c17c840d1b92) (ReplayFast.packedGroup 6 0x572067c06f000a18ec94580ca815f0174040804b01320034005800504a9028e006802f00161d4400283c9120a1b6c6dc8577021e1c642eb404f801a020402e804b031a03e4002809905c21dcc1e4801b00de002c0278f3709a613dc27984f104aa22fc48285650ace211c08e82c308b62e9a04ccdc900161d4400283c9025220d41c78039069e1a7c0ae857d0c56189448a81e28097020402e800d005e0b8c04c80f903ae028c485836b00963ce2051c00b0ea200141e48835065a374401c8f770db613942ef85db119e2dc47c18b8a813301740c6408180ba0034005802f105e01f428987490c0e010c1bd8a7b1c1e38b4578804f0102152c39d838f1ba200e404185dd234246a43fc408180ba01f402186070e920dec53d800d14ee27c4017882f00160b8c0c680f903ae02642bb8039043222ec3968eba80fb002c1b6405d801a00140178123005a020403e801b079217a41cc851300c62914027805d005e02040378123005a01f42f48513073205da040c02f024600340058005045a0c5c2dc82e100e2020203ec00b06da01bc017882f005a048c006800b000a144c3a486070086018c99e89d70a32291453d8a090a7220c42ca804f230e22f44458891126e0e7402ec05d01f2074c94e405d800a088427a84d8809f0034005800505c2067a006cc51001a002c3bb800510223cf404f804f00ba46ac68d85650ace0bb4582405d809e00340058777000a204485b839909c646dc2ca802f05ba0fec88a8d9e809f00340058777000a204485b839909c601cc8db85950bd2144c1e4802f024600b41c18063161e290452980f900760ac41fa93670e5d00ee16e8f4e801b31440068191001a00bc417800b0eee0014408803b045a388c18b85b91a2a4cc40928e0d01e2154c2a68749117a0e7c086888b0db62bcc01c82af13d2194201dc00b10220034017882f0eee00ec45d8cf306da46ac1f08d1b0e92181c6e3890105ae29ec7078e2d14ee2bc442c885511220d1c7c7403b801a1b72018c0350c1d00366288071005a00bc091882f00161ddc0028811009e04bc9ba83bf001a0f842c3860f0ac6346c2f785f9007600c468a859501ee0ce41798619023a247c28c893725f24a4a006c00b001a00ba027c02f024620bc005804f06de180c45d83e11202216457286a718a9013e005802f105e003633d83e080170014017800d019e144c3a3800b009e1dc402e83c90c3e064411e81b303b60064466866f25561124416915b045501760058191001a0174190406b8ffe035202ec02f024620bc02787710016033c006802d00ba0dbc39688eb0ac6282456e822b0582051a02ec02f105e013c3b8800b019e1d1c0068e23000a08b439b85630e760c6c1cf82510a46047c2ca801701aa03ac4009058809f101c005c0cf0e8e144c0068e23000a00bc00581290146013c03a803320f249bc02e807d0ee203741e4818d015e36bc53d8ef31522175c36d806b105a39d2057c54d015d0376006804f000a01f416c8771019e00bc17a80af809e002c0068fb50e363f7a02ec00d000a39b2027c0a30016033c3a38513000a0034116802f009e01f43b8818d00ba0f24035882d0e5a1b9c7b380af00cb13dc2e6405d801a013c005807d031a028c09480cf000a00bc4178dc9015e13dc02e838f123a00e443c815d063615f441b883900ca078a02ec005009e00bc00680cf0016028c03e818d105e02bc27b87710e8e144c11693630e5a09fc57585c5073a3c441fa805c815f1d1c2898c5707f6075c52085c51d961cb40858039000215dc05f40a3801604a4067800d000a181430389b480fb002c376406592b61bac4e8404f801604a406787470a260034002822d005e013c03283c9136a063430286db00fa0b840518ee50e760e3c1418a9123421962051c771105a1cb48a4831e80fb002c0c6804f005e0b7448481d709ca315c1fd8e59219d01960278771001604a406787470a260014006822d005e04f4057859515e22bac04a8aa70a9616ec01c85df01e1013e027800b02520034002822d050e01944da8b010c5618940f1807d04fa1a8203ec07b20cd019600580cf101a04a4002802f0c0e22f484d80af0b2a2bcc04a89e90cae33cc1c78917057e21c2027c77500162034094800d000a00bc16e8c5707f6290472c8aa5152a296405789b5031a18140eb86db248a196441a88b706b1002e0068321001600b406787470a26001401780650ee2013c0358449105a180c39692c9014501ae00283c90221013e027800d02650196005804f000a00341168de90eea01ac00d83c900fa04dc27b891f0aca159c03289cd09b20bb446a830a80fb180c740406b8eea002c6f4800d0582013c2a6802d005e048c0678005045a20bc303811f123e01ac30185650ace161c032808314fe35fc176921f11ba0c2a035c4f7029227b454c86530cae1b6445b89d48017013c2a6802d005e048c06787470a260034002822d01ba01ac3b88801001601f403882e101020bfc82c82d10bda29045228e59152a277c4fb8ab90a5e0ae45f58a7f0aee1e6c4bc897d0cb1002e40087710a9a033c3a3800d1c46001411685950106002c482872d157a0b843cb407d809e01ac4008771000a1534016802f0246033c3a38513001a08b403882e101020bfc82c82d10bda290454a89df0a5e195c4c1865280d7))) (q (q (ReplayFast.packedGroup 6 0x13e9e18574805f1c647ef4025800a0484012805d005e0eb40278c6080bb0014012854d0c1622ec83a83cb152100be00280250082182c090802f02de013e3468a1a805f0014027839d075620ec70d800507560e7401780250782371c1b28a7b07ea1dcc03982df1c5a0b4a027c005005e0094020860b02421a3450d8fdd02de142c002802f0b2200941ce83ab107600d41e08dc714fe0d941b08a7b07ea102491d80cc8097195c1b388b7117a02d2017c005004a01042ad92531b8d0096002860b024200940178037075a318478e8a1f15222bd4025882b1176180c2b885f30caa0c042d888170db201cc2a885f6805f001401280410c160484017804b105622ec3968603009e01741ff807d073a05bc50b8f1d143e29dc5488af510b6361442a86551c720d9c27b8dd31d0e1b643a4874508d2029c05485b10be101f6025802f0e5a0174012804f07823f7c38c92c680bb001445d83ab0189013e00286030e5a22ec415860b06e202e40278add15ca000c72c89d906ba0f047ef910f073a1c644a4404b804a362a017d129004b0014020860b024200b40378025006e0eb42848c611436285c50f8a4313ea282c53b8af5005e01747f1814d0096073c0e981d906ce20ac45d850514da374c235405d805a1d0c1ad857700ab07646f5404b800a00b402081211fc605340e781d303b20d9c48e8a9c805f00141d6860b026244943858e38804b0014037802d0082182c090927b004a012c41588bb0e5a180c017804f00860d9c02a839d02de3f8c50b81cf14ee3a1c42a405586de0d9c7dc835f00323cb2025c005005a182c090804b25821d0c00a80190aee015495b83ab00b90156002802d02420764171809b13de27cc72c8a0d028e20c47a4843880970014016860b0242012c0218077105e015203bc00502424adc41d837f003e0d7c1ce805d82de286c944875322c50156002802d0c1604841d586ab02de3f8c1b38a1b143e073c0e9867d15ea13d4385854908d622f448e404b800a1cec016860b0242076417181491fc62824507839d075639644fa883b1e92026c1b2857700321482012c00524f600b4020860b02421d1404a80bd004a20ac45d872d0c060ad401784f70096013c1b380550ce6052498d8a0880ab001409089111242374c56e8ef31e3a0d2c0b785a90b5e0e747b08fb8809f001409086150299012e002860b075639ba017c005005a04840ec9177243a0522012c005017a02543a2927b00de182c090873b004a010c01792c10e86006400b85770b0a15f495b85a1075620bc10e8559056a16bc48e900f20d5010e00283ff075620bc500402f800a02f401680410c160484017883b06fe0d7c1ce816f1fc62bdc50d81cf09ea2a9c2359073123900be00280bd005a01043058121075620bc3558fe315ee0ad41b381cf09ea3bf2012c0050e7602f493d8771005a182c09081d905c600940a388310a3a148c1b3883b0aee00647e283f5017d0096002806f0082282450780551e3a27d40b580bb012500363ba8de9123e1bec06f400b800a00b409081d91e0e11940a44005801a002c002804b00ea388c077400d80860014006861f07920a7c0258fd2801b0174025800d03e2063c019800b00861d44002809f0b02162402785650ace00bc315862500fa2b2c058802500ee045c752890280fb012c002800b013e0b9497b402f809e159c2b2807d00ba012c00681f1031e002c0218751000a0f2404f829f069e00bc3938ab50d09013e0258589001a4dca017c75103b60d3c2a28723108e129a006c07d0c060014021844903ba0034017882d009600d402e800b0bd2006c03f85890132028c0278081102e05c42924081917e0202027c00d0e5a00bc416800b000a173c7158a7b14ee013a051c09900ba01fc00280430792181443081da8133012c96f407d809602aa02ec00b00861d4400283c9001a00bc02e861f047a076c2308909116e20b4396836b0762215a02ec04b00ba010c2f4801b001a002c002802f0b12091c416872d03ba242c79c8a411cb23b2c5708ab9094a044c0bd8dcd1c5605c202ec04b006a00bc09180430732002c3a885e9000a0f24006858914fe212441a8d8b069e15343028f3914823d4476581ef20ad013e02e885a8087013c0c8804f0096003403e851300861d24303837b14f6152c12340818db636147768650809f00bc417804f077e002c9ba8513025e012c0068005005e4edc396836f06522aac56e89af00bb22dc2f0404f8096002c002836d006a16243038a7f00ba01fc040854d1b8e3bcc54886530cae1b6c45b88bb009d020602580350b1229fc005836d0e92144c017882f001a362c45d872d228226ba03fc04b0b120014005809f022a07ac09a80b105d606540c982c71d4a15947ef405d805e048c417804b001a212482b8d8b0d1a2942027c959102e247427b89cc8097012c005822300960644005804b26f2013c9ba8513005e048c1c189f3032e00b403780f90529013e170800c8097002c002805d009608b418b85b901e2487c1cf81b500fe1492025c05d02520034002800b013e00bc040801b079217a43a883990a26012c0c680f91b920264416872d03ba1dcc170804f1482291472c8a9515c22abc7288ab90146205c27b80af0aca159c06785951ed6461c391877d0efe0c341a78f350c56189416381e30716) (ReplayFast.packedGroup 6 0x143bb800d062e01ac04180071022154c09282f100ed00ae0068025000a1dd403880072786178c53d8e8b20c638b416e8f36801b00140398041000e0034015806b0a9a36fc03380250e920dec7798a9104b60abc45d865680cf00142a688110eee16440038db50e6a219c041805100ee0b5c093882f07f60d5429b8a51024a290c142402b800a1644003803300e601043a28775060a01ac2a68dbf004a0dec10a8a7b040e38b40f3855c801b00140208007004a18343a4837b14f6383c7168a7715e200ac415800d0eee2044035854d04b60f841578d1b117638e448082d70a9e0e7442a88591dba3e3c1b383f51c290036002802b1056001c02080250c1a1d241bd8ecb15922a0c7a18a7b1c5a167c18280b71e0e143449c84f7001900ae002800700820094306874906f62a0c7a18a7b1c5a39ac28980730e6a4d1c033881100d6020c03b924f005606aa03bc12d2036418c25e87f880d7001c8d54067800a01cc2cf8f070a1a245c120402584e6001e03b8005000e0484012846f0ae9013e038802d03b20b7404d4025800a001c12885951b860094097812100d2345428980450c1a4f0c53d8a831d962a0450f8ac9009e3624040938b0ee241cc2a58a3702de2214033806b0f95019e0028025025e001c6e182510b2a345403493c31d962b240278d89010218340228a83143e429c839877115024e2c9dc851314f6152c46d82df146e20ec55d8a5b073a22143e587d50ffe3fac17f857720b61e741b28067120212bc4ea40818b221dd430085f8809f0014003808f00d1001e039804f000a1534003820d075a010401281211b7e36f40b98eeb04a501fe5218598809f0014048927b000e048402785130e9238fc2a58a16809f00140278007060200dc0208025024202040a085b1143601fc89f4081800a013c003927b060208340208025025e1dc404089ff159216b40688ff50b2a48fa048c00524f6001c1d68037004a04840f988db011a286c521859926fd0236630800480ff27942d6404f800a49ec0038037004a04bc090807f009e282402a860d1c7e20ac50d8a1f0be6383c57a88b71b62094c2b881b10122205c28289d2809f0014003820d006e0104012812f0242013c0a085b1102e286c2fb830113ca470a027c00524f6001c1068041060e1dc404089ff159247bc0274081800a001c1d6812108fd015601b81f300a901fe002927b000e0eb40908f1d1ff201fc0a0405591b604144f7937f005a015203fc0050ee20c1c1068041158a27ec027c6ef1fea031c2ca930e808700141b78fef1265007e70c8546800f00140208025025e001c0278077003e01fc289860d0e9200c42a58a7b142e16246bc8fdd008501fe03b801f004a01fa03bc0250ac5007e002806f005a013c003882b008200940978121003e144c3a485590b2a01dc39687730d4901de40885870bdd007e002804f000e009451687530b6218142a38015003e183c3b982e100ee2a94570865b0e1602044ac881726ed0206002872d120a22e429185490e3244b203bc0050e5a20ac5208abd033e461c48288b923da165a027c005000e0104012874500ee144c306859f0a7229ec5418a1f1fba02040468563009d02363a2854b0a15020600280770c1a1d14020859f0a7229ec037866080ef009403b807f8b1236f480a4077800a00946de804f012a16543a28007008204bc016806f060a1dd493d82e100ba4c6421184f7148a3d9c07b80f91ca227dc56880d10f9e08143ff8279039e086a02ec00500de1d144158041117241cc49c8ac9159e2b1c5528e5115764a4c44687d3063e059c04680c8809f02542ca8745000e009402780310c4640ac05c404f825e00b403781d9060a1dd478382dd148a3d9c4fb8ad10f26086a025c9f5157e48d410d4007804a001c9db4043822a17c2003c005004a012c016807f00de013c0828513000e158c9448a1b0242010c306804100ee38bc0024007800a01bc016804103b20b8c003809b1c3a35e2027c00500fe1d2430680250096041403780410b3e14e42d08ecb009e2b2402e407f804a36f403f87530b624b642a34007800a01bc01681d905c6026c4f789f91cb22b0c0cf80071212461a03fc00500fe18140128dbd0096041403780410e8a02542ca85a1009e01745648aa50e761cdc291831b0032035495b89390756492a03fc005004a36f4025810500de01045168745012a16542d0804f00ba2b24552873b0e6e148c18d85790032035445b92b712720eac417888c80bb1dc43a2907311b608fa027c0050ee20094082802d02420764171809b13de27e45629307158641cc3ce879911b624047dd404b804a161c39b4025800a0174025882b004a013c2a693910aea34546e1872d0a262bec9e1404f800a012c45d80250c1641d45488ef3009d012e002804b004a0eb4305812100fe05bc1878a1a80ff001401280450ae9012e002804b004a01fc41d83ff06fe0d7c1ce857501fe4f0a03fc005004a15d47178eeb278501f61018d890b2209aa02ec005004a023c2ba404b800a0094305805d1076012c3b985750a2601149e18a7b150638b450f8e83214e0e748928d8b0782162401a8d8901060d9456b878501e1012e002805d004a182c2ba8587011e4f0c6c5803500ea29ec779854d0b1a29fc5058a910096052a02ec005004a0da48878a511c1e)) (q (ReplayFast.packedGroup 6 0x3fc40a540998046024e301809187f621ea035c02300161cec7ef854d0ab601ac6e7408f800e001418c82c9073a3dc2011c00b18a1006e002880d169d002e0038005001a002c00d90f107da0ef475c8edd1fb201c416e83850702023c396890b1e921dcc17d91bb148239642bb8ecb15c2296455c8dc919c61e5c0e781d701161ffc0d080231372043408c811b1b56010433587090712147c302837b0ab5023e003801b011e100c0028007011e3de400d863100160fb41c282dd1dba3ae41de911b0e8e290472c8ecb14b20dec3029043120e447c671408f800e006c7eb8005000e006c005911b14823b2c01dc34b04e5006e047836b105a006c00281270ee603a200dc005000e023c416836b0036049c005807105ba0fec1a98a5113b2290c52c803b05fe0d4448386b70875023e0058f91000a001c04782e3024e002c7728091007215dc3b983fb189e290472c8f511d962ae475b86ff0e1236e478b835308620622048c01b00162cd2047c005000e006c3a8812700161cd41fd808f1ef212840078461218218141b3834d14a2290c70791170e0e0dea047c0070036002c772808f012216fc8d94091800e03ea047c00705ba3cf485f827b05e6156c593401b803601a61b5882d00d10206003800526ba36f41dd40778a261d1c76b834a80d3001409380d318ad006e005801b1f210096006879d0f32240481e401b800a001c00d877100160094030c34b14f638b488b404f800e1dc44008e8e804b002c340401b800e20d4005801b119a4a4448985631bad006e0028c5714823b2c1a582730017001c002812103b200b400582e30036013c224872d121600941de8e4700d222dc289804500b604bc331877300e24a6c2c780f71572157c79f405b800a180c02d92b4809f001400581d9004a018450791fd009d0186002802d0242051c1b38060809f27d439d8379009d0096005883114123964804401b800a001c00582e3005a0764090802508921cb4485801b077a01a40338147000a001c5048a0f1de62afc2b1831f012a165430e4069800e001475c87570c620c6430192b5116e016e90e885e804b0014003800b005a07640908025077a01841b3805b00ce23340ed8605028e00143a38a09009a3bcc2cf901880cf0014090834b1fe2051a02dc007106a1dc417181d90eae0c6419688011212016a030c007077a20d41c8836107ea02fc2bb855680b70014016812106ce21ac0a38379141e2afc3cd404d800a011450480279de6042c2b18605091500964188a3d1411003e00381388017001c005800f08923f5c00dc007000a01c4016812107f620b49b3811f14a2294c387867d0d4e4ad47bc400f800e002c79e88352162003c1de804d06c1003e003836905ba42fc13d82f321222c7a005c007000a01c4007801b0892009c00386310c06002c2ba401b800a001c00783bd00e200b4090801b0a2601143308747127e29ec085834b0c0a016a00dc0070e6a20d40078d470eae0e246f386270c421dec02690af10e9003e00281d90242315c1b48a41141a04ea006c01b000f0014003800d004a144c022860d0e920dec53d854b000a01840078007004a0114306874906f629ec716800d03e6060c536906280c300140038077001f00140308007004a0114306874906f6003c1d68a83143e478404e4061800a001c01280450c1a1d241bd8a7b1cd6003c1e280671c1e2bc42b8882b00c1003e0028007004a0114306874906f629ec289800d0a9600140038025008a18343a4837b1506287c53d8e2d001a36d40078005000e0094022860d0e920dec53d8e6b00d1003e8318f49001e05ba035ca7b1c5a188a033c005000e0094022860d0e920dec53d8513001a019c040806b0a96060a040c005000e019c03bc025008a18343a4837b1506287c53d8513001a152c7178e8a80cf00140068007004a0114306874906f629ec7168ecf000a001c01280450c1a1d241bd8a7b0a26003403b8005000e0094022860d0e920dec53d8e6b024e0eac03340778a9600140038025008a18343a4837b14f638b434a800c80d700140038025008a18343a4837b1506287c03583ad041a05b2035c005000e01ac0378025008a18343a4837b14f638b4289800d1e92152c831406b800a001c01280450c1a1d241bd8a83143e38ba01fc03703e600fa034c12700cf20bc7bd405d95f20272012c025000e2cd2012c55b000e449c2ba8025000e01bc02e859519f501760028307041a010417440258ab601a40028025008200343b8800724b6165402e806705c20c14889842280cf0014003925b0b2a01bc020800d0c161a24103850d13fe27f47568e2d20a64e8c73f8f491dba47aa012c0070d0100360028007001a0eb4098882b004a0114306874906f617cc54188bb0afd00ae102820902010036006802b00ce16e489e4067800a003401293c31de62a443068067000e01dc2a6806b274a164445d8edb0cad01ae003825b000a01c403b854d00ce01ac0068025278629ec3ba8e0f15e238b430680071176193478888e505ba0b443e482af0c5901de002800700ce20ac035800d004a4f0c53d8513230501ae015800d0e821d1418b83d680cf001c36e402b801a01ac01588b900ce20ac18b80050eee16e46df88110aa604943a48b5080cf22e43a28939000a20ac6df8b51004900ae00390a30056) (ReplayFast.packedGroup 6 0x1400083f900660b7c093848903e60e941b5882d14a2294c4ec890b0e5a290c7308a5915ba10d4089816f02da00249b7403d800e001401e8eb90242002c000801107f200cc16f8751006e345407985750a9a3f1c022860914823ab454a808f116e41d4464403d8066000404981f28047318407084e08023001c0028001041a002c01b802311a6004475c90fb00ae18141ce803d143605b201ec00100fe00ca011c007001a001400080370016205c106804100661d443b982df0602166403982271482291472c85951d5a3b2c54a8e5115723dac0b880c70e4603dc01e860901420dec37f852b0046242c3ce85770bea37349124023800e000401b88c9004500f6002804100e600041068301006616645228e51018e03dc5208ead044e16540058037166a156c0908a9f0ae63eba019c005001a001c0058751000200dc09892711fae16544168a110b71004600282690001002e00280070002002c0088033274a162401c804d121600f403a82df1b1215d4056834b14f639ac52d84890b4d00f6002801100164e94000820d007a1d1c304859f055900f600580268077001c02c86308023001c0058001006e00441b8803b025e234c01e8075006a16240d4804d065236247e98563008609ac2fc87150e321c6c39f873306760c640148049076501360058c508087001400083a50add00f60028007000200dc01d8f7900220484005858900861dc4396890b0652158c01e802113fe2af434380d880870014000820d00160fe476c8e95080100f60038631105a010a01dc00500220dc40058603007601d401a85891b3a163404d80528077001400580010946009e2ad92de8023002c00893b680430014003859f006e3ab4765861d073a0232008c007000a00040058d8b0ab6128c010400b800e002c00880270e5a242c01d803d0ac647342bb91ba807b0014003803d0076009c3b8806080970014022806f060e083441e403d800e001401d8011004e242c396877105c600042ad857524b600f40378307041a165406889fd1576030a01dc005000e002c000803700763de431887470096158c1288595009a3b2c29c860523890136003804b0076009c008856304a2165400586310e8e0dc40ec890b0ee20b8c0008a5d159210ec21e922908f61f52025c007000a002c01d86311ef200441b8802d03b200040378307041a167c06880b313fd00ee002801106e200b40ec802712161cb43b882e300024ad4033855b0aea283c03781990095009e0008da714823b2c013825b00760012013c0050002369c5208a0d002204840ec802d06e20abc0a74011800e002c75c8001006e232400880238ad60552008c005000e0004098877105c600dc464800b1d7204840ec802d002204bc31881050e8e008c0268027004a1cac95f4027800e00147bc80271571008e00380051ef204c40378307041a167c02a89fb01a10046003800503b2000409880371192002c75c80110eae0cb416483f9073a181432f857480230014016873b0149002e000806903e50006003800b00460004008875105be105c02d806d077a391c1f683890c62198c80d88b711a60d9c0d086052716242c03c84e501e901b6002800d00b604bc01182df0ee6049c04f872d12160dac41681510ba629444ec84dd157e2b743cb88570ffe22dc7ce89d280b7001c0068001082e008c16f877300221d44005803300b60ef472383ed0712406c45b83670c0a1cb4485807700f2290452e8abd033e0b4c2d384351e2a1e5c036807309ba15dc3ff80ad09b2036c3fc4079800a01147658ae107d20dea03bc7731e4201cc1698e591e7e15dc0ef405b800a003401182df0ee60044093809f0e5a242c424815114a2290c55f819f1e2a1e5c2bb87ff27123732008c007001a00040118011077a3ae41f68fd905be105c80d8367070201dc09781a1034601e446983190cd6209402d4079921613948b4831e80ef00140038023000200441de901b12161cb416f8771001600cc03b834b00d629ec7168a5b1576188c2d38db700ea36249394077800e0004008800b0eae0e2429f8a2300f215b42ad80e48023001400380230ee20004093809f0e5a242c1b5882d05be105c1a98a5114862afc16982cf0f2e00443dd871280d701dc002405b89fa274a001c39d02dd0006003802300d6027c224872d1216024472382df116e028c02d800100060262051c007001a01ac3a880910712391c75c8d47013e002c01a80230cc6234c30b86110a3e3f7c49693150e2e102c47f4099800e001400687510712181472388b7077a1cb422481210c06217c56e8f1d1cb205ac0cf8f490c8d024600280070046027c48584490242002c1fd884902a2180c4ec812f14b2024416f85d3087613740e781d51e32089413c4091800a027c090815114a2290c79c802280d7008c005806b025e02446c485891fa6158c1358bb90bf10246003806b0046002c9db872d012215ec3184091804601ac00593b706520242035c007000a04840058099077a3ae40358075006a16240d485750b1a0d841a5836714f6027c5058494813f002c055406b800e001400680991d720ef4011800b008201ac30184490e5a242c2c481a9017a0d941fa903708020b7c03983051482081c9cb8ae10ffe26e442f4099800a002c1b4809900d601d401a85890aea29fc2c6809b8696)))) (q (q (ReplayFast.packedGroup 6 0x54003800500020034008800f0ea2002c2238609002e006400d82e1003a165400f8817152e290475685730139007e0008007000a002c00e859524b6153400b80110c12003c22388bf013a441c50a8e42803b001c00280010016003c0088447013a00148838eaf0a19006e003800500660abc40691b70b2a18b200cc0070002003400286090a2601bc0058f31088e01040448e1f0cfa29145418a1b00360dec91b82e10e0e3cdc0cf9154802f0004003800d000a0044007800b106a00e46e88ee50d3e15dc2c385dd0b8e240417087f9033e290472c8ecb157236e43474011801e002c59a400f8002001c002800b1e62003c00880158ac60eec7c84011800e0004002859f00de111c0208009069629ec5418e2d1e86001403780410eea0c1416880870195003e00780050002002c1398771017a01bc02084f705c24c641828423148a03dc07c8e5103d21bec97a80d0801f001c000801100163cc4007855b0d02372429187330a35004600380050002002c2ad8dc904e61d5c22385230e320014020931914823ab4047400f8102003a005c005000e00340058015006e234c10680110242010400b8eb900323f4c38a871706320e740468a1b13ca392c60b85950fe5006600380050016005c75c8015006e234c008851302420104037802d0032015c1ce8cdf01190066002801500220484025802113fd005e0028017002a048428140178002001c00583c3002b002c2b192df000a0004003800b0ac6005422480110a260484020802d002e1cb4212801d252e006400f82e11c8e4e4c28f88b70aee3cfa00fc0050002001c0058563002a005c3968425003a4a5c00c83bd1d7200b40088121012a007c46980630a3e2b040e8401f800e004400581db0632185c38a81030a4100760038001001a0014016806f002a1124008851302420104416933b249e018c9448a1715ce294c507885726ce284c45b8db107ea0e740ed84f509aa18147604017800e001401680150892004409082af23fa337200ac005000e000400590bb122a249c39d88cd0022144c9db85630e6e041432d85790a4615f44f98f0f0032005c22f821c8023001c005863100b20004003801100163a4400a8631001e20b41b7861b1b7a44a439684250a4615e414f88b7073a1b2c42b4011801600ec003800100163a4400a800f068a36f43078425000a001c3b8800b001e1cb4020806f005a05e4318882d06de186c0908579116e234c182885710024c2c571400b800e0004002804100163ae40088603003a007c05084a31436285c7eb8a4313ca282c536802306020f042c48fc50ee601cc1b383a10b5a43540a54023800a0074227801f8002001c0028011003a18240058121252e0ef41ff8449003d0076003800500163ae40908757005e008c50d8a4313ca00f4003800d000a00d4180820d006e1d5c020855b0b123f7c38b837300e6392c36f85ad1d7e0b5c00e403d800a0034003812100163ae43ab802f0046285c5058a1b157e279452180370022180c01692b502924bcc1b3855b007a0dcc14c8fd6807b001400080370a0a073c037820d00820c1c06380d101ee022c2ca927b1b661dc47464023800a001c011402f800e001400087570022002c0909297077a0ffc1c484490c0a007e00f8a1714164ad401683c0803f0014000800d008215cc0b584f520f900460058001000e0dfc008803711920e8a008c001000e4a3a005c005000e0004020850900160044396882d003e010c0238751009222dc45f803d09ee1c8c0178007001a1d4440b939913a501260008005001a010c3048011105a180c005872d0a1203044d780c507ea2b741ce8f1d1b4648dc83e40478ee201aa021c01f004d00f6002800702420c64047839d030d007e0008007000a0034008882d0c060dbc005850902420104037802d256a00f43558047141222dc1ce84f71e3a27640ed93670c0a0fd483e816a802302ac00280010a12010c039800b02420104170802d0ee6007c02486090cc2018c50b8a45246e067c0084049800e1d442ad85b1258200542a3401f800a002c3b9802d05c201cc090801f0cc2018c9448a17148a283c741809705a5007e021801e80233cdc008401f800e1cec3a8855b0b62007a021c0050002002c28481210ee202f402180350b12362c1828a7f0a9a020c2ad8747069618243168a831de63b2c45b8a1f15222b2488392370ca61f3c70b823e808700140038509017a002c3b8883502420104037802d00121d5c182931914823d9c756838315a2023c385931311910046006800509a6135c1ce8f6c80130024002400b800a0004284804100e6002c76c8011006600f4016820300a100f6002860306de042495a4033800222dc45f85a28023314400280010a120104039800b06de02f43ba83050c06048401685e5256a13d45048109158a4e4c45b88bf0e16247c17b400b8002002c48b83e08017000400281210082161c0058107006a44a428582a70db629fc2a682070a2d002e00285870e6a01cc0908041005a0dd4004c5130ff60d2a000c0010022002c1114001800e003400280430c1200f40048fd91dba3ae46e4800b000200441fc803305be1d4401b88170b72345407e80f31ed605c42b385651f8e0c543be8c0f14820ddc16384111d5a0d84146807b03820be48a78e70808700f40058b348013) (q (ReplayFast.packedGroup 5 0x2409788350e6e42ec39d88cd0b0a0c6c11d891d122a200484a40098016002400a8019062e0004005800d0fca16e468a85dd0ff1006600380010022000c00a80091e62003c12340158012005400bc00d00160c5c6e485b91a2a1fe416d85dd0a4900560028001000e00440048f3100060d2c53d8abb001e00e439d8ef70aee0b84027400f8ee21cb4416806a8013002c0038001000a002401a800f062e0044304804500ea111c68a828b01e61624967854d040a1b6c53f825e801f00140058001001a00443048045001201d41a58d891506287c74190a7006a16241ce826b015a113422c84d48013001c002800b000200340018447005a004428980450c1200241a5810b062e0b84383807123fa004c50d8a451d06429c79b85ea801300149d880108007000c004825a800700040058009000601d42c889e28007001400380010012111c0078011008a1824406834b14f62a0c77985870dba38b450f8a911db6000c0b5816f0ca608141ce86db00c9000e000800b000e00140078009088e13d411280030b990046005857480130024018800100160014003800926ba111c01691fd141e00540e98010802b0014000800b000e00249ae91fd141e00b4097844709ea08940868279039e00460a38449000e0014005833c8013003c0058001001201f2007c007001616e48d940098002001c002800b00e200b42238575000a0114004400b80020014005800f006e005401f80110036041a008c0150ac600340008007000a005400780370022205c23c88d3025e274c22284570a0a2484488800b0082496c2ca85b50b563ec409589ff0fd63ab42cd401580020014007803700160054083801724b6006400dc1e11aa500660038001006e07cc0fb4017800a0004003800f006e041c106800b0082165406b4015800e00140078037001601040088015002e45841808291148a39442c1809c802f00142a6820d008216542ad892304e900560028007001e0044106800b0082496c2ca85b10c12392c15689ff13fa1c247a88e2d1bf20a447eb4011800a01bc007820d060e00442a682150ab500460038005001e0c1c037800b041a010492d859501a208a44fe400f801e002c9d28001000a002c0078011002a0f042b383871739005600792de8023002c04e800f00164e940038001000a002c7988015105a00442cf800f0eea01041a5806b0e5a021200ac005001a000400380110b3e1dd40058041071e00544f588cd085210dc1774015800a001c00080110b3e1d1c00783050eea002c7988447008218241a58a831d96021450f8ac90ae61f3c40088c9047d0046013800f8002001c002800b1e62) (ReplayFast.packedGroup 4 0x114c2b4801d14a639840b68003000a002c007802a803b0014001801d0029006600280110a2601143048005002e00240068001000e003c00581210b7203cc3f9927105fe1dbc00f80190bf9007e00a8005000620b41e94017801e001c3a8400f801e158c002800700160004007854d002e00441a58a7b1c5a007c88d80750b120c4a00fc001000a00540018011069629ec735801708a600760938df6802f001c005800500060004007854d0ab6144c022834b002e03b453d8595074a44942fe400f801600140018001000e00240078f7926ba234c14d801d08a6271c2bc860502da3bac085401d8006003c203877106064b7c00dc00700160014090935d0a263de400cc02d2565003e0058015000a00040038019235615d4007834b14f638b488d8d528033002c12885950aea005e00280030e8e0d2c5418ecb143e2b2457f8d9a802b000c000800b0305002601b8003800600249e04003802a005c003800100160054798800926ba144c00187710e8e37247c885632556147c21292950aee2af4170879c802b002c00482230002001c0068009025e000c00a84250e5a006417f83430ffe200427b922e8033001c002800b0002003400180150e5a1124004935d0e8e1dc401685131ef201c48fe83af141e0ffc24e8fac802b001c000800d0006))) (q (q (ReplayFast.packedGroup 3 0xb400d91fd00e2286c0098173148a123c8f2400d80060014008800d004200640048001002a002c013802b07fa0e942998a130a0a29444e989cf14862afc3ff890123ca01d401a865c8057009c3968014804f00840008019001a0024007832e8047144c0084021802e001c00488d2803f005c00280071ef100660978017800e003c001800b0002001400c8453002e182400f8f591d720df476e83411fae0274104816d1436290c8f3807500be2be200fc0010006001400c801708a6067200bc007001e00140058001003237142b0801700ba0df200bc0070012003400b800f00060004002800b0b8649c498886050032) (ReplayFast.packedGroup 2 0x5c4e38002801b002c002800108a6000a005c007001e005c004800d1d7243ec3328009000e005c00780010016004401a8075001a3ae487d86110c2e4df47ac8251258616f43508f6103ca101401480e70399004600480070042003c00b80110046007c0028003004e003475c8057073a43ec30287730242)) (q (ReplayFast.packedGroup 1 0x39a400e400380060014003800100420024008802b0032009c005801705c215a475c834123ce396455c80250aee158c8e640118ee6009a007c00b000a) (ReplayFast.packedGroup 0 0x280030002002c6a94005801e0014006801f024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530008 : (runProg 6 (evenMask 217) (s530008,get4 s530008 0) p530008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z999 := (m.upC 19 0 [17, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  intro h21 h34 h40 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u104 := (R Z5884 u40 40)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s530008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,Z3386,Z722,Z722⟩,⟨Z1476,Z5216,Z1476,Z1476⟩,(R (R Z2133 u97 97) u106 106)⟩,⟨⟨Z247,Z3009,Z247,Z247⟩,⟨(R Z908 u17 17),Z3649,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,(R u45 Z2312 45)⟩,⟨⟨Z381,Z3158,Z381,Z381⟩,⟨(R u21 Z1143 21),Z3880,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1645,Z5659,Z1645,Z1645⟩,(R u49 Z2491 49)⟩,⟨⟨(R u76 Z546 76),Z3269,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1322,Z4809,Z1322,Z1322⟩,⟨(R u98 Z1957 98),Z5887,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2731 u85 85)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u104 Z2882 104),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z756,Z3458,Z756,Z756⟩,⟨Z1506,Z5308,Z1506,Z1506⟩,Z2229⟩,⟨⟨Z282,Z3033,Z282,Z282⟩,⟨(R u20 Z1003 20),Z3760,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1576,(R Z5457 u106 106),Z1576,Z1576⟩,(R u109 Z2328 109)⟩,⟨⟨(R u1 Z408 1),Z3200,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1180,Z4266,Z1180,Z1180⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5730,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u76 Z604 76),Z3285,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1345,Z4897,Z1345,Z1345⟩,Z1997,Z2768⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2934 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z777,Z3521,Z777,Z777⟩,⟨Z1528,Z5350,Z1528,Z1528⟩,Z2245⟩,⟨⟨Z317,Z3073,Z317,Z317⟩,⟨(R u84 Z1019 84),Z3816,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1592,Z5499,Z1592,Z1592⟩,(R u45 Z2396 45)⟩,⟨⟨Z466,Z3229,Z466,Z466⟩,⟨(R u84 Z1227 84),Z4535,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1809,Z5752,Z1809,Z1809⟩,Z2575⟩,⟨⟨(R u109 Z654 109),Z3304,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1382,Z5085,Z1382,Z1382⟩,Z2021,Z2797⟩⟩,⟨⟨⟨(R u84 Z177 84),Z2973,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z807,Z3604,Z807,Z807⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,(R u76 Z2275 76)⟩,⟨⟨Z341,Z3099,Z341,Z341⟩,⟨(R u21 Z1086 21),Z3845,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1610,Z5577,Z1610,Z1610⟩,Z2458⟩,⟨⟨Z524,Z3252,Z524,Z524⟩,⟨Z1285,Z4786,Z1285,Z1285⟩,⟨(R u104 Z1851 104),Z5865,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u20 Z2648 20)⟩,⟨⟨Z702,Z3322,Z702,Z702⟩,⟨(R u84 Z1422 84),Z5146,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u104 Z2070 104),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2864 u40 40),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z730,Z3412,Z730,Z730⟩,⟨Z1485,Z5220,Z1485,Z1485⟩,Z2198⟩,⟨⟨Z261,Z3018,Z261,Z261⟩,⟨(R u84 Z923 84),Z3680,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1564,Z5443,Z1564,Z1564⟩,(R u109 Z2316 109)⟩,⟨⟨(R u104 Z386 104),Z3173,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1154,Z3886,Z1154,Z1154⟩,⟨Z1654,Z5672,Z1654,Z1654⟩,(R u49 Z2496 49)⟩,⟨⟨Z551,Z3273,Z551,Z551⟩,⟨Z1327,Z4848,Z1327,Z1327⟩,(R u104 (R u98 Z1963 98) 104),Z2746⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2893,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z761,Z3469,Z761,Z761⟩,⟨Z1511,Z5314,Z1511,Z1511⟩,Z2233⟩,⟨⟨Z293,Z3044,Z293,Z293⟩,⟨(R u84 Z1007 84),Z3764,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1580,Z5462,Z1580,Z1580⟩,(R u45 Z2333 45)⟩,⟨⟨(R u65 Z434 65),Z3204,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1189 20),Z4298,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1770,Z5740,Z1770,Z1770⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R u76 Z614 76),Z3290,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1356,Z4902,Z1356,Z1356⟩,(R u104 Z2004 104),Z2780⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2950,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z787,Z3542,Z787,Z787⟩,⟨Z1532,Z5360,Z1532,Z1532⟩,Z2253⟩,⟨⟨Z322,Z3079,Z322,Z322⟩,⟨(R u21 Z1025 21),Z3821,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1596,Z5504,Z1596,Z1596⟩,(R u109 Z2412 109)⟩,⟨⟨(R Z481 u12 12),Z3236,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1238,Z4646,Z1238,Z1238⟩,⟨(R Z1815 u97 97),Z5808,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u109 Z663 109),Z3308,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1386,Z5091,Z1386,Z1386⟩,(R u104 Z2058 104),Z2807⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2985,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z813,Z3610,Z813,Z813⟩,⟨Z1548,Z5403,Z1548,Z1548⟩,Z2285⟩,⟨⟨Z346,Z3103,Z346,Z346⟩,⟨Z1118,Z3850,Z1118,Z1118⟩,⟨Z1628,Z5594,Z1628,Z1628⟩,(R u104 Z2466 104)⟩,⟨⟨(R Z533 u12 12),Z3257,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1294,Z4790,Z1294,Z1294⟩,⟨(R u98 Z1858 98),Z5871,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u84 Z2673 84)⟩,⟨⟨Z709,Z3326,Z709,Z709⟩,⟨(R u84 Z1431 84),Z5189,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u104 Z2074 104),Z2828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u104 Z2869 104),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z747,Z3418,Z747,Z747⟩,⟨(R Z1497 u85 85),Z5264,(R Z1497 u85 85),(R Z1497 u85 85)⟩,Z2218⟩,⟨⟨Z267,Z3023,Z267,Z267⟩,⟨(R u84 Z970 84),Z3725,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1568,Z5448,Z1568,Z1568⟩,(R u109 Z2320 109)⟩,⟨⟨(R u104 Z392 104),Z3188,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1172,Z3891,Z1172,Z1172⟩,⟨Z1658,Z5701,Z1658,Z1658⟩,(R u49 Z2502 49)⟩,⟨⟨(R u76 Z595 76),Z3277,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1334,Z4857,Z1334,Z1334⟩,(R u98 Z1969 98),Z2750⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u49 Z2911 49),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z769,Z3473,Z769,Z769⟩,⟨Z1519,Z5322,Z1519,Z1519⟩,Z2237⟩,⟨⟨Z297,Z3049,Z297,Z297⟩,⟨(R u84 Z1011 84),Z3771,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1584,(R Z5481 u106 106),Z1584,Z1584⟩,(R u109 Z2363 109)⟩,⟨⟨(R u65 Z443 65),Z3208,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1213 84),Z4422,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1786,Z5744,Z1786,Z1786⟩,(R u113 Z2550 113)⟩,⟨⟨Z618,Z3294,Z618,Z618⟩,⟨Z1370,Z5073,Z1370,Z1370⟩,(R u104 Z2009 104),Z2784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2963,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z798 u12 12),Z3559,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1536,Z5364,Z1536,Z1536⟩,Z2263⟩,⟨⟨Z326,Z3083,Z326,Z326⟩,⟨(R u21 (R Z1046 u17 17) 21),Z3825,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1600,Z5508,Z1600,Z1600⟩,(R u109 Z2422 109)⟩,⟨⟨(R Z485 u12 12),Z3242,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1259 u17 17),Z4766,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1827,Z5834,Z1827,Z1827⟩,(R u113 Z2612 113)⟩,⟨⟨Z676,Z3314,Z676,Z676⟩,⟨Z1390,Z5101,Z1390,Z1390⟩,(R u104 Z2062 104),Z2811⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z2995 u106 106),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z819,Z3616,Z819,Z819⟩,⟨Z1552,Z5412,Z1552,Z1552⟩,(R Z2289 u106 106)⟩,⟨⟨Z350,(R u109 Z3137 109),Z350,Z350⟩,⟨Z1122,Z3855,Z1122,Z1122⟩,⟨Z1633,Z5611,Z1633,Z1633⟩,(R u104 Z2475 104)⟩,⟨⟨(R Z537 u12 12),Z3261,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1307,Z4794,Z1307,Z1307⟩,⟨(R u109 Z1911 109),Z5876,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z714,Z3373,Z714,Z714⟩,⟨(R u84 Z1438 84),Z5197,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u104 Z2078 104),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u104 Z2876 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z751,Z3425,Z751,Z751⟩,⟨Z1501,Z5280,Z1501,Z1501⟩,Z2222⟩,⟨⟨Z271,Z3029,Z271,Z271⟩,⟨(R u20 Z999 20),Z3732,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1572,Z5452,Z1572,Z1572⟩,(R u109 Z2324 109)⟩,⟨⟨(R u104 Z397 104),Z3195,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1176 u85 85),Z4210,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R u98 Z1751 98),Z5715,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z600 76),Z3281,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1338,Z4879,Z1338,Z1338⟩,Z1993,Z2757⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u113 Z2927 113),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z773,Z3512,Z773,Z773⟩,⟨Z1524,Z5329,Z1524,Z1524⟩,Z2241⟩,⟨⟨Z307,Z3053,Z307,Z307⟩,⟨(R u84 Z1015 84),Z3810,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1588,Z5487,Z1588,Z1588⟩,(R u45 Z2383 45)⟩,⟨⟨(R u65 Z452 65),Z3216,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1220 84),Z4494,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,(R u113 Z2555 113)⟩,⟨⟨(R u45 Z634 45),Z3298,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1378,Z5078,Z1378,Z1378⟩,(R u104 Z2013 104),Z2790⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2969,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z802 u12 12),Z3598,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1540,Z5368,Z1540,Z1540⟩,(R Z2267 u12 12)⟩,⟨⟨Z334,Z3089,Z334,Z334⟩,⟨(R u21 Z1080 21),Z3830,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1604,Z5541,Z1604,Z1604⟩,Z2435⟩,⟨⟨(R u76 Z497 76),Z3246,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1267,Z4780,Z1267,Z1267⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5849 u106 106),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,(R u113 Z2616 113)⟩,⟨⟨Z688,Z3318,Z688,Z688⟩,⟨(R u20 Z1399 20),Z5113,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u104 Z2066 104),Z2817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2999,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z827,Z3642,Z827,Z827⟩,⟨Z1556,Z5416,Z1556,Z1556⟩,(R u45 Z2304 45)⟩,⟨⟨Z355,(R u109 Z3145 109),Z355,Z355⟩,⟨(R Z1126 u85 85),Z3861,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1639,Z5649,Z1639,Z1639⟩,Z2480⟩,⟨⟨(R u76 Z542 76),Z3265,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1318,Z4798,Z1318,Z1318⟩,⟨Z1934,Z5881,Z1934,Z1934⟩,(R u113 Z2712 113)⟩,⟨⟨Z718,Z3380,Z718,Z718⟩,⟨(R u21 Z1449 21),Z5207,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u104 Z2082 104),Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2845,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z723,Z3388,Z723,Z723⟩,⟨Z1477,Z5217,Z1477,Z1477⟩,Z2152⟩,⟨⟨Z251,Z3011,Z251,Z251⟩,⟨(R u84 Z920 84),Z3651,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1561,Z5439,Z1561,Z1561⟩,(R u109 Z2313 109)⟩,⟨⟨Z382,Z3163,Z382,Z382⟩,⟨(R u21 Z1144 21),Z3881,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1646,Z5660,Z1646,Z1646⟩,(R u49 Z2492 49)⟩,⟨⟨(R u76 Z547 76),Z3270,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1323,Z4810,Z1323,Z1323⟩,⟨Z1960,Z5888,Z1960,Z1960⟩,Z2734⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u104 Z2883 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z757,Z3460,Z757,Z757⟩,⟨Z1508,Z5309,Z1508,Z1508⟩,Z2230⟩,⟨⟨Z284,Z3035,Z284,Z284⟩,⟨(R u20 Z1004 20),Z3761,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1577,Z5459,Z1577,Z1577⟩,(R u45 Z2330 45)⟩,⟨⟨(R u1 Z414 1),Z3201,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1181 u85 85),Z4270,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5735 u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u76 Z606 76),Z3286,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1352,Z4899,Z1352,Z1352⟩,(R Z1998 u40 40),Z2774⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2937 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z781,Z3522,Z781,Z781⟩,⟨Z1529,Z5352,Z1529,Z1529⟩,Z2247⟩,⟨⟨Z319,Z3074,Z319,Z319⟩,⟨(R u84 Z1020 84),Z3817,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1593,Z5500,Z1593,Z1593⟩,(R u109 Z2409 109)⟩,⟨⟨Z477,Z3233,Z477,Z477⟩,⟨Z1232,Z4546,Z1232,Z1232⟩,⟨(R Z1812 u97 97),Z5785,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u109 Z657 109),Z3305,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1383,Z5086,Z1383,Z1383⟩,Z2022,Z2801⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z2976,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u76 Z808 76),Z3606,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1545,Z5389,Z1545,Z1545⟩,Z2276⟩,⟨⟨Z342,Z3100,Z342,Z342⟩,⟨Z1096,Z3847,Z1096,Z1096⟩,⟨Z1616,Z5582,Z1616,Z1616⟩,(R Z2459 u40 40)⟩,⟨⟨Z529,Z3254,Z529,Z529⟩,⟨Z1286,Z4787,Z1286,Z1286⟩,⟨(R u104 (R u98 Z1855 98) 104),Z5867,(R u104 (R u98 Z1855 98) 104),(R u104 (R u98 Z1855 98) 104)⟩,(R u84 Z2661 84)⟩,⟨⟨Z703,Z3323,Z703,Z703⟩,⟨(R u84 Z1425 84),Z5147,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u104 Z2071 104),Z2822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2865 u40 40),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z732,Z3413,Z732,Z732⟩,⟨Z1486,Z5221,Z1486,Z1486⟩,Z2199⟩,⟨⟨Z262,Z3020,Z262,Z262⟩,⟨(R u84 Z924 84),Z3682,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1565,Z5444,Z1565,Z1565⟩,(R u109 Z2317 109)⟩,⟨⟨Z387,Z3176,Z387,Z387⟩,⟨Z1163,Z3887,Z1163,Z1163⟩,⟨Z1655,Z5679,Z1655,Z1655⟩,(R u49 Z2497 49)⟩,⟨⟨Z564,Z3274,Z564,Z564⟩,⟨Z1331,Z4854,Z1331,Z1331⟩,(R u104 Z1964 104),Z2747⟩⟩,⟨⟨⟨Z35,(R u49 Z2895 49),Z35,Z35⟩,⟨Z764,Z3470,Z764,Z764⟩,⟨Z1512,Z5315,Z1512,Z1512⟩,Z2234⟩,⟨⟨Z294,Z3046,Z294,Z294⟩,⟨(R u84 Z1008 84),Z3765,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1581,Z5463,Z1581,Z1581⟩,(R u109 Z2357 109)⟩,⟨⟨(R u65 Z437 65),Z3205,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1200 20),Z4322,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,Z2522⟩,⟨⟨(R u76 Z615 76),Z3291,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,(R u104 Z2006 104),Z2781⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2958,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z792,Z3553,Z792,Z792⟩,⟨Z1533,Z5361,Z1533,Z1533⟩,Z2254⟩,⟨⟨Z323,Z3080,Z323,Z323⟩,⟨(R u21 Z1037 21),Z3822,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨Z1597,Z5505,Z1597,Z1597⟩,(R u109 Z2419 109)⟩,⟨⟨(R Z482 u12 12),Z3238,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1239,Z4752,Z1239,Z1239⟩,⟨(R Z1817 u97 97),Z5813,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u109 Z664 109),Z3311,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1387,Z5097,Z1387,Z1387⟩,(R u104 Z2059 104),Z2808⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z2987,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u76 Z814 76),Z3612,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1549,Z5408,Z1549,Z1549⟩,(R u76 Z2286 76)⟩,⟨⟨Z347,Z3104,Z347,Z347⟩,⟨Z1119,Z3852,Z1119,Z1119⟩,⟨Z1629,Z5595,Z1629,Z1629⟩,(R u104 Z2469 104)⟩,⟨⟨(R Z534 u12 12),Z3258,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1295,Z4791,Z1295,Z1295⟩,⟨(R u45 Z1873 45),Z5873,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2674 84)⟩,⟨⟨Z711,Z3327,Z711,Z711⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5191,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u104 Z2075 104),Z2829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2870,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z748,Z3420,Z748,Z748⟩,⟨(R Z1498 u85 85),Z5265,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2219⟩,⟨⟨Z268,Z3024,Z268,Z268⟩,⟨(R u84 Z971 84),Z3726,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1569,Z5449,Z1569,Z1569⟩,(R u109 Z2321 109)⟩,⟨⟨Z393,Z3189,Z393,Z393⟩,⟨Z1173,Z3892,Z1173,Z1173⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5704,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨(R u76 Z596 76),Z3278,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1335,Z4858,Z1335,Z1335⟩,Z1970,Z2751⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2913 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z770,Z3475,Z770,Z770⟩,⟨Z1521,Z5325,Z1521,Z1521⟩,Z2238⟩,⟨⟨Z298,Z3050,Z298,Z298⟩,⟨(R u84 Z1012 84),Z3773,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1585,Z5483,Z1585,Z1585⟩,(R u109 Z2364 109)⟩,⟨⟨(R u65 Z446 65),Z3209,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1214 84),Z4430,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u45 Z622 45),Z3295,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1371,Z5075,Z1371,Z1371⟩,(R u104 Z2010 104),Z2785⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2965,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z799 u12 12),Z3560,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1537,Z5365,Z1537,Z1537⟩,(R Z2264 u12 12)⟩,⟨⟨Z329,Z3084,Z329,Z329⟩,⟨(R u21 (R Z1048 u17 17) 21),Z3826,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1601,Z5527,Z1601,Z1601⟩,(R u109 Z2423 109)⟩,⟨⟨(R u76 Z486 76),Z3243,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1260 u17 17),Z4768,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z5839 u106 106),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,(R u113 Z2613 113)⟩,⟨⟨Z682,Z3315,Z682,Z682⟩,⟨Z1391,Z5102,Z1391,Z1391⟩,(R u104 Z2063 104),Z2812⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z2996 u106 106),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u76 Z820 76),Z3618,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,(R u45 Z2297 45)⟩,⟨⟨Z351,(R u109 Z3139 109),Z351,Z351⟩,⟨(R Z1123 u85 85),Z3856,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1634,Z5640,Z1634,Z1634⟩,(R u104 Z2476 104)⟩,⟨⟨Z538,Z3262,Z538,Z538⟩,⟨Z1314,Z4795,Z1314,Z1314⟩,⟨(R u109 Z1912 109),Z5877,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z715,Z3375,Z715,Z715⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5203,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u104 Z2079 104),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z752,Z3427,Z752,Z752⟩,⟨Z1503,Z5288,Z1503,Z1503⟩,Z2223⟩,⟨⟨Z272,Z3030,Z272,Z272⟩,⟨(R u20 Z1000 20),Z3733,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1573,Z5453,Z1573,Z1573⟩,(R u109 Z2325 109)⟩,⟨⟨(R u104 Z399 104),Z3196,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R Z1177 u85 85),Z4251,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u98 Z1754 98),Z5723,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u76 Z601 76),Z3282,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1340,Z4880,Z1340,Z1340⟩,Z1994,Z2758⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u113 Z2928 113),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z774,Z3515,Z774,Z774⟩,⟨Z1525,Z5336,Z1525,Z1525⟩,Z2242⟩,⟨⟨Z308,Z3055,Z308,Z308⟩,⟨(R u84 Z1016 84),Z3811,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1589,(R Z5493 u106 106),Z1589,Z1589⟩,(R u45 Z2384 45)⟩,⟨⟨Z455,Z3218,Z455,Z455⟩,⟨(R u84 Z1221 84),Z4498,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1796,Z5749,Z1796,Z1796⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R u109 Z648 109),Z3301,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1379,Z5080,Z1379,Z1379⟩,Z2015,Z2794⟩⟩,⟨⟨⟨Z141,Z2970,Z141,Z141⟩,⟨(R Z803 u12 12),Z3599,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1541,Z5369,Z1541,Z1541⟩,(R Z2268 u12 12)⟩,⟨⟨Z335,Z3090,Z335,Z335⟩,⟨(R u21 Z1083 21),Z3831,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1605,Z5555,Z1605,Z1605⟩,Z2454⟩,⟨⟨(R u76 Z499 76),Z3247,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1280,Z4782,Z1280,Z1280⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z5850 u106 106),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R u113 Z2617 113)⟩,⟨⟨Z689,Z3319,Z689,Z689⟩,⟨(R u20 Z1405 20),Z5114,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u104 Z2067 104),Z2818⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3003,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3644,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1557,Z5420,Z1557,Z1557⟩,(R u45 Z2305 45)⟩,⟨⟨(R Z378 u40 40),(R u109 Z3147 109),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1127 u85 85),Z3866,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1640,Z5651,Z1640,Z1640⟩,(R u104 Z2481 104)⟩,⟨⟨(R u76 Z543 76),Z3266,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1319,Z4801,Z1319,Z1319⟩,⟨Z1944,Z5883,Z1944,Z1944⟩,(R u113 Z2713 113)⟩,⟨⟨Z719,Z3382,Z719,Z719⟩,⟨(R u21 Z1452 21),Z5211,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u45 Z2084 45),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z724,Z3390,Z724,Z724⟩,⟨Z1479,Z5218,Z1479,Z1479⟩,Z2189⟩,⟨⟨Z257,Z3012,Z257,Z257⟩,⟨(R u84 Z921 84),Z3654,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1562,Z5441,Z1562,Z1562⟩,(R u109 Z2314 109)⟩,⟨⟨(R u104 Z383 104),Z3169,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u21 Z1145 21),Z3884,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1648,Z5661,Z1648,Z1648⟩,(R u49 Z2493 49)⟩,⟨⟨(R u76 Z548 76),Z3271,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1324,Z4812,Z1324,Z1324⟩,⟨(R u104 (R u98 Z1961 98) 104),Z5889,(R u104 (R u98 Z1961 98) 104),(R u104 (R u98 Z1961 98) 104)⟩,Z2736⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u104 Z2886 104),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,Z3465,Z758,Z758⟩,⟨Z1509,Z5310,Z1509,Z1509⟩,Z2231⟩,⟨⟨Z285,Z3037,Z285,Z285⟩,⟨(R u20 Z1005 20),Z3762,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1578,Z5460,Z1578,Z1578⟩,(R u45 Z2331 45)⟩,⟨⟨(R u1 Z417 1),Z3202,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u20 Z1187 20),Z4271,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5736 u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u76 Z612 76),Z3287,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1353,Z4900,Z1353,Z1353⟩,(R Z1999 u40 40),Z2777⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2939 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z785,Z3524,Z785,Z785⟩,⟨Z1530,Z5358,Z1530,Z1530⟩,Z2248⟩,⟨⟨Z320,Z3077,Z320,Z320⟩,⟨(R u84 Z1021 84),Z3818,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1594,Z5501,Z1594,Z1594⟩,(R u109 Z2410 109)⟩,⟨⟨Z478,Z3234,Z478,Z478⟩,⟨Z1235,Z4547,Z1235,Z1235⟩,⟨(R Z1813 u97 97),Z5787,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u109 Z659 109),Z3306,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1384,Z5087,Z1384,Z1384⟩,Z2029,Z2804⟩⟩,⟨⟨⟨(R u84 Z183 84),Z2979,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u76 Z809 76),Z3608,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1546,Z5395,Z1546,Z1546⟩,(R u76 Z2277 76)⟩,⟨⟨Z343,Z3101,Z343,Z343⟩,⟨Z1116,Z3848,Z1116,Z1116⟩,⟨Z1622,Z5587,Z1622,Z1622⟩,(R Z2460 u40 40)⟩,⟨⟨Z530,Z3255,Z530,Z530⟩,⟨Z1287,Z4788,Z1287,Z1287⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5869,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,(R u84 Z2669 84)⟩,⟨⟨Z705,Z3324,Z705,Z705⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5175 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u104 Z2072 104),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2867,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z741,Z3415,Z741,Z741⟩,⟨(R Z1494 u85 85),Z5260,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2209⟩,⟨⟨Z263,Z3021,Z263,Z263⟩,⟨Z934,Z3684,Z934,Z934⟩,⟨Z1566,Z5445,Z1566,Z1566⟩,(R u109 Z2318 109)⟩,⟨⟨(R u104 Z388 104),Z3185,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1164,Z3888,Z1164,Z1164⟩,⟨Z1656,Z5686,Z1656,Z1656⟩,(R u49 Z2499 49)⟩,⟨⟨(R u76 Z592 76),Z3275,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1332,Z4855,Z1332,Z1332⟩,(R u104 Z1966 104),Z2748⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u49 Z2902 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z3471,Z767,Z767⟩,⟨Z1513,Z5316,Z1513,Z1513⟩,Z2235⟩,⟨⟨Z295,Z3047,Z295,Z295⟩,⟨(R u84 Z1009 84),Z3767,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1582,Z5472,Z1582,Z1582⟩,(R u109 Z2358 109)⟩,⟨⟨(R u65 Z440 65),Z3206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1201 20),Z4326,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1782,Z5742,Z1782,Z1782⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z616 76),Z3292,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,(R u104 Z2007 104),Z2782⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2959,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z793,Z3555,Z793,Z793⟩,⟨Z1534,Z5362,Z1534,Z1534⟩,Z2256⟩,⟨⟨Z324,Z3081,Z324,Z324⟩,⟨(R u21 (R Z1044 u17 17) 21),Z3823,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1598,Z5506,Z1598,Z1598⟩,(R u109 Z2420 109)⟩,⟨⟨(R Z483 u12 12),Z3239,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1256 u17 17),Z4757,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1818,Z5814,Z1818,Z1818⟩,(R u113 Z2603 113)⟩,⟨⟨Z665,Z3312,Z665,Z665⟩,⟨Z1388,Z5098,Z1388,Z1388⟩,(R u104 Z2060 104),Z2809⟩⟩,⟨⟨⟨Z194,(R Z2993 u106 106),Z194,Z194⟩,⟨(R u76 Z815 76),Z3613,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1550,Z5409,Z1550,Z1550⟩,(R u76 Z2287 76)⟩,⟨⟨Z348,(R u45 Z3121 45),Z348,Z348⟩,⟨Z1120,Z3853,Z1120,Z1120⟩,⟨Z1630,Z5606,Z1630,Z1630⟩,(R u104 Z2470 104)⟩,⟨⟨(R Z535 u12 12),Z3259,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1296,(R Z4792 u106 106),Z1296,Z1296⟩,⟨(R u109 Z1899 109),Z5874,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2675⟩,⟨⟨Z712,Z3328,Z712,Z712⟩,⟨(R u84 Z1435 84),Z5195,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u104 Z2076 104),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u104 Z2872 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z749,Z3422,Z749,Z749⟩,⟨(R Z1499 u85 85),Z5266,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2220⟩,⟨⟨Z269,Z3025,Z269,Z269⟩,⟨Z988,Z3727,Z988,Z988⟩,⟨Z1570,Z5450,Z1570,Z1570⟩,(R u109 Z2322 109)⟩,⟨⟨(R u104 Z394 104),Z3191,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1174,Z3986,Z1174,Z1174⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5705,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u76 Z597 76),Z3279,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1336,(R Z4876 u106 106),Z1336,Z1336⟩,Z1977,Z2755⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u113 Z2921 113),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z771,Z3488,Z771,Z771⟩,⟨Z1522,Z5326,Z1522,Z1522⟩,Z2239⟩,⟨⟨Z299,Z3051,Z299,Z299⟩,⟨(R u84 Z1013 84),Z3774,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1586,Z5484,Z1586,Z1586⟩,(R u109 Z2365 109)⟩,⟨⟨(R u65 Z447 65),Z3210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1215 84),Z4446,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1788,Z5746,Z1788,Z1788⟩,(R u113 Z2553 113)⟩,⟨⟨(R u45 Z628 45),Z3296,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1374,Z5076,Z1374,Z1374⟩,(R u104 Z2011 104),Z2786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2967,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z800 u12 12),Z3561,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1538,(R Z5366 u106 106),Z1538,Z1538⟩,(R Z2265 u12 12)⟩,⟨⟨Z331,Z3085,Z331,Z331⟩,⟨(R u21 (R Z1049 u17 17) 21),Z3828,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1602,Z5539,Z1602,Z1602⟩,(R u109 Z2424 109)⟩,⟨⟨(R u76 Z488 76),Z3244,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1261 u17 17),Z4769,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1842 u34 34),(R Z5840 u106 106),(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R u113 Z2614 113)⟩,⟨⟨Z683,Z3316,Z683,Z683⟩,⟨Z1392,(R Z5108 u106 106),Z1392,Z1392⟩,(R u104 Z2064 104),Z2813⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z2997 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z821 76),Z3619,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1554,Z5414,Z1554,Z1554⟩,(R u45 Z2300 45)⟩,⟨⟨Z352,(R u109 Z3141 109),Z352,Z352⟩,⟨(R Z1124 u85 85),Z3857,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1635,Z5645,Z1635,Z1635⟩,(R u104 Z2478 104)⟩,⟨⟨(R u76 Z539 76),Z3263,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1315,Z4796,Z1315,Z1315⟩,⟨(R Z1920 u97 97),Z5879,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨Z716,Z3376,Z716,Z716⟩,⟨Z1447,Z5204,Z1447,Z1447⟩,(R u104 Z2080 104),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u104 Z2878 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,Z3428,Z753,Z753⟩,⟨Z1504,Z5289,Z1504,Z1504⟩,Z2224⟩,⟨⟨Z273,Z3031,Z273,Z273⟩,⟨(R u20 Z1001 20),Z3756,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1574,Z5455,Z1574,Z1574⟩,(R u109 Z2326 109)⟩,⟨⟨Z400,Z3197,Z400,Z400⟩,⟨(R Z1178 u85 85),Z4255,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5724,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u76 Z602 76),Z3283,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,Z1995,Z2759⟩⟩,⟨⟨⟨Z88,(R u113 Z2930 113),Z88,Z88⟩,⟨Z775,Z3517,Z775,Z775⟩,⟨Z1526,Z5339,Z1526,Z1526⟩,Z2243⟩,⟨⟨Z309,Z3058,Z309,Z309⟩,⟨(R u84 Z1017 84),Z3813,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1590,Z5495,Z1590,Z1590⟩,(R u45 Z2385 45)⟩,⟨⟨Z459,Z3220,Z459,Z459⟩,⟨(R u84 Z1225 84),Z4506,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,(R u113 Z2557 113)⟩,⟨⟨(R u109 Z651 109),Z3302,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1380,(R Z5081 u106 106),Z1380,Z1380⟩,Z2019,Z2795⟩⟩,⟨⟨⟨(R u20 Z160 20),Z2971,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u76 Z804 76),Z3601,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1542,Z5370,Z1542,Z1542⟩,Z2273⟩,⟨⟨Z336,Z3091,Z336,Z336⟩,⟨(R u21 Z1084 21),Z3842,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1606,(R Z5568 u106 106),Z1606,Z1606⟩,(R Z2456 u40 40)⟩,⟨⟨(R Z510 u106 106),Z3248,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1282,Z4784,Z1282,Z1282⟩,⟨(R u98 Z1846 98),(R Z5851 u106 106),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u20 Z2646 20)⟩,⟨⟨Z694,Z3320,Z694,Z694⟩,⟨(R u20 Z1409 20),Z5132,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u104 Z2068 104),Z2819⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3005,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3645,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1558,Z5430,Z1558,Z1558⟩,(R u45 Z2310 45)⟩,⟨⟨(R Z379 u40 40),(R u109 Z3151 109),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1128,Z3868,Z1128,Z1128⟩,⟨Z1641,Z5652,Z1641,Z1641⟩,Z2484⟩,⟨⟨(R u76 Z544 76),Z3267,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1320,Z4802,Z1320,Z1320⟩,⟨(R u104 (R u98 Z1951 98) 104),Z5885,(R u104 (R u98 Z1951 98) 104),(R u104 (R u98 Z1951 98) 104)⟩,(R u113 Z2718 113)⟩,⟨⟨Z720,Z3384,Z720,Z720⟩,⟨(R u21 Z1458 21),Z5214,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u109 Z2121 109),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2861 u40 40),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z729,Z3395,Z729,Z729⟩,⟨Z1480,Z5219,Z1480,Z1480⟩,Z2197⟩,⟨⟨Z259,Z3016,Z259,Z259⟩,⟨(R u84 Z922 84),Z3658,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1563,Z5442,Z1563,Z1563⟩,(R u109 Z2315 109)⟩,⟨⟨Z384,Z3171,Z384,Z384⟩,⟨Z1149,Z3885,Z1149,Z1149⟩,⟨Z1653,Z5662,Z1653,Z1653⟩,(R u49 Z2495 49)⟩,⟨⟨Z550,Z3272,Z550,Z550⟩,⟨Z1326,Z4822,Z1326,Z1326⟩,⟨(R u104 (R u98 Z1962 98) 104),Z5890,(R u104 (R u98 Z1962 98) 104),(R u104 (R u98 Z1962 98) 104)⟩,Z2737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z759,Z3467,Z759,Z759⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,Z2232⟩,⟨⟨Z287,Z3042,Z287,Z287⟩,⟨(R u20 Z1006 20),Z3763,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1579,Z5461,Z1579,Z1579⟩,(R u45 Z2332 45)⟩,⟨⟨(R u1 Z420 1),Z3203,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1188 20),Z4274,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1765,(R Z5737 u106 106),Z1765,Z1765⟩,(R u113 Z2519 113)⟩,⟨⟨(R u76 Z613 76),Z3289,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1354,Z4901,Z1354,Z1354⟩,(R Z2001 u40 40),Z2779⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2946,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z786,Z3525,Z786,Z786⟩,⟨Z1531,Z5359,Z1531,Z1531⟩,Z2250⟩,⟨⟨Z321,Z3078,Z321,Z321⟩,⟨(R u84 Z1022 84),Z3820,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1595,Z5502,Z1595,Z1595⟩,(R u109 Z2411 109)⟩,⟨⟨(R Z480 u12 12),Z3235,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1236,Z4550,Z1236,Z1236⟩,⟨(R Z1814 u97 97),Z5807,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u109 Z660 109),Z3307,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,Z5090,Z1385,Z1385⟩,(R u104 Z2057 104),Z2805⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z2983,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u76 Z810 76),Z3609,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1547,Z5396,Z1547,Z1547⟩,(R u76 Z2278 76)⟩,⟨⟨Z344,Z3102,Z344,Z344⟩,⟨Z1117,Z3849,Z1117,Z1117⟩,⟨Z1627,Z5593,Z1627,Z1627⟩,(R Z2461 u40 40)⟩,⟨⟨Z531,Z3256,Z531,Z531⟩,⟨Z1288,Z4789,Z1288,Z1288⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5870,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,(R u84 Z2672 84)⟩,⟨⟨Z708,Z3325,Z708,Z708⟩,⟨(R u84 Z1429 84),Z5180,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u104 Z2073 104),Z2827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,Z3417,Z745,Z745⟩,⟨(R Z1495 u85 85),(R Z5261 u106 106),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2217⟩,⟨⟨Z265,Z3022,Z265,Z265⟩,⟨(R u84 Z967 84),Z3686,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1567,(R Z5447 u106 106),Z1567,Z1567⟩,(R u109 Z2319 109)⟩,⟨⟨(R u104 Z389 104),Z3186,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1165,Z3890,Z1165,Z1165⟩,⟨Z1657,Z5697,Z1657,Z1657⟩,(R u49 Z2500 49)⟩,⟨⟨(R u76 Z594 76),Z3276,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1333,Z4856,Z1333,Z1333⟩,(R u98 Z1968 98),Z2749⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2908 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z768,Z3472,Z768,Z768⟩,⟨Z1516,Z5318,Z1516,Z1516⟩,Z2236⟩,⟨⟨Z296,Z3048,Z296,Z296⟩,⟨(R u84 Z1010 84),Z3769,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1583,Z5480,Z1583,Z1583⟩,(R u109 Z2359 109)⟩,⟨⟨(R u65 Z441 65),Z3207,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1209 84),Z4354,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1783,Z5743,Z1783,Z1783⟩,(R Z2548 u34 34)⟩,⟨⟨(R u76 Z617 76),Z3293,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1368,Z5072,Z1368,Z1368⟩,(R u104 Z2008 104),Z2783⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2962,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z797,Z3557,Z797,Z797⟩,⟨Z1535,Z5363,Z1535,Z1535⟩,Z2259⟩,⟨⟨Z325,Z3082,Z325,Z325⟩,⟨(R u21 (R Z1045 u17 17) 21),Z3824,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1599,Z5507,Z1599,Z1599⟩,(R u109 Z2421 109)⟩,⟨⟨Z484,Z3241,Z484,Z484⟩,⟨(R Z1257 u17 17),Z4764,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1826,Z5815,Z1826,Z1826⟩,(R u113 Z2604 113)⟩,⟨⟨Z671,Z3313,Z671,Z671⟩,⟨Z1389,Z5100,Z1389,Z1389⟩,(R u104 Z2061 104),Z2810⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z816 76),Z3614,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1551,Z5410,Z1551,Z1551⟩,(R u76 Z2288 76)⟩,⟨⟨Z349,(R u109 Z3134 109),Z349,Z349⟩,⟨Z1121,Z3854,Z1121,Z1121⟩,⟨Z1631,Z5607,Z1631,Z1631⟩,(R u104 Z2472 104)⟩,⟨⟨(R Z536 u12 12),Z3260,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1298,Z4793,Z1298,Z1298⟩,⟨(R u109 Z1905 109),Z5875,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2681⟩,⟨⟨Z713,Z3372,Z713,Z713⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5196,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u104 Z2077 104),Z2831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u104 Z2874 104),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,Z3424,Z750,Z750⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,Z2221⟩,⟨⟨Z270,Z3026,Z270,Z270⟩,⟨(R u20 Z993 20),Z3730,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1571,Z5451,Z1571,Z1571⟩,(R u109 Z2323 109)⟩,⟨⟨(R u104 Z395 104),Z3193,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1175,Z3987,Z1175,Z1175⟩,⟨(R u98 Z1750 98),Z5707,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z598 76),Z3280,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1337,Z4878,Z1337,Z1337⟩,Z1989,Z2756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2924 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z772,Z3508,Z772,Z772⟩,⟨Z1523,Z5327,Z1523,Z1523⟩,Z2240⟩,⟨⟨Z300,Z3052,Z300,Z300⟩,⟨(R u84 Z1014 84),Z3783,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1587,Z5485,Z1587,Z1587⟩,(R Z2381 u106 106)⟩,⟨⟨(R u65 Z449 65),Z3211,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1219 84),Z4470,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1789,Z5747,Z1789,Z1789⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R u45 Z633 45),Z3297,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1377,Z5077,Z1377,Z1377⟩,(R u104 Z2012 104),Z2787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2968,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z801,Z3564,Z801,Z801⟩,⟨Z1539,Z5367,Z1539,Z1539⟩,(R Z2266 u12 12)⟩,⟨⟨Z332,Z3086,Z332,Z332⟩,⟨Z1076,Z3829,Z1076,Z1076⟩,⟨Z1603,Z5540,Z1603,Z1603⟩,Z2433⟩,⟨⟨(R u76 Z496 76),Z3245,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1262,Z4775,Z1262,Z1262⟩,⟨(R Z1843 u40 40),(R Z5842 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u113 Z2615 113)⟩,⟨⟨Z685,Z3317,Z685,Z685⟩,⟨Z1393,Z5109,Z1393,Z1393⟩,(R u104 Z2065 104),Z2815⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z2998 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z822 76),Z3620,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1555,Z5415,Z1555,Z1555⟩,(R u45 Z2301 45)⟩,⟨⟨Z353,(R u109 Z3143 109),Z353,Z353⟩,⟨(R Z1125 u85 85),Z3860,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1636,Z5646,Z1636,Z1636⟩,(R u104 Z2479 104)⟩,⟨⟨(R u76 Z541 76),Z3264,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1317,Z4797,Z1317,Z1317⟩,⟨Z1924,Z5880,Z1924,Z1924⟩,(R u113 Z2708 113)⟩,⟨⟨Z717,Z3378,Z717,Z717⟩,⟨Z1448,Z5206,Z1448,Z1448⟩,(R u104 Z2081 104),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u104 Z2880 104),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,Z3430,Z755,Z755⟩,⟨Z1505,Z5303,Z1505,Z1505⟩,Z2225⟩,⟨⟨Z276,Z3032,Z276,Z276⟩,⟨(R u20 Z1002 20),Z3758,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1575,Z5456,Z1575,Z1575⟩,(R u109 Z2327 109)⟩,⟨⟨Z406,Z3199,Z406,Z406⟩,⟨(R Z1179 u85 85),Z4258,(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5729,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u76 Z603 76),Z3284,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1342,Z4895,Z1342,Z1342⟩,Z1996,Z2762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2933 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z776,Z3519,Z776,Z776⟩,⟨Z1527,Z5341,Z1527,Z1527⟩,Z2244⟩,⟨⟨Z310,Z3064,Z310,Z310⟩,⟨(R u84 Z1018 84),Z3814,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1591,Z5498,Z1591,Z1591⟩,(R u45 Z2386 45)⟩,⟨⟨Z465,Z3222,Z465,Z465⟩,⟨(R u84 Z1226 84),Z4510,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1800,Z5751,Z1800,Z1800⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u109 Z653 109),Z3303,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1381,Z5082,Z1381,Z1381⟩,Z2020,Z2796⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z2972,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z806,Z3602,Z806,Z806⟩,⟨Z1543,Z5371,Z1543,Z1543⟩,Z2274⟩,⟨⟨Z340,Z3092,Z340,Z340⟩,⟨(R u21 Z1085 21),Z3843,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1609,Z5573,Z1609,Z1609⟩,(R Z2457 u40 40)⟩,⟨⟨Z512,Z3250,Z512,Z512⟩,⟨Z1283,Z4785,Z1283,Z1283⟩,⟨(R u98 Z1847 98),Z5863,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u20 Z2647 20)⟩,⟨⟨Z700,Z3321,Z700,Z700⟩,⟨(R u20 Z1412 20),Z5144,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u104 Z2069 104),Z2820⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3006,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3647,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1559,Z5435,Z1559,Z1559⟩,(R u45 Z2311 45)⟩,⟨⟨Z380,Z3153,Z380,Z380⟩,⟨Z1129,Z3875,Z1129,Z1129⟩,⟨Z1642,Z5658,Z1642,Z1642⟩,(R u49 Z2490 49)⟩,⟨⟨(R u76 Z545 76),Z3268,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1321,Z4808,Z1321,Z1321⟩,⟨(R u104 Z1953 104),Z5886,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z721,Z3385,Z721,Z721⟩,⟨Z1474,(R Z5215 u106 106),Z1474,Z1474⟩,(R u109 Z2122 109),Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530008 ok530008)
