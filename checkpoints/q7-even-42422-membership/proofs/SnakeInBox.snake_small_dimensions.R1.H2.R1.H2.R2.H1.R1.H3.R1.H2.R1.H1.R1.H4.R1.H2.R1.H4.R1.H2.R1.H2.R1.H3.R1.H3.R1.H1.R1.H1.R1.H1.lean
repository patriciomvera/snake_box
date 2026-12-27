import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203907735759) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 9482761497348356702400) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 6420178592157042720796) (lf 16711688377) (lf 16711688377)) (node (lf 1080987069697294480) (lf 9372063005305799114848) (lf 1080987069697294480) (lf 1080987069697294480))) (node (node (lf 10403029131) (lf 139104664576181) (lf 10403029131) (lf 10403029131)) (node (lf 10805813393) (lf 3195197) (lf 10805813393) (lf 10805813393)) (node (lf 9298023808194401697964) (lf 9150404802561591132190) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 778333)) (node (node (lf 96217938911371) (lf 136905775325369) (lf 96217938911371) (lf 96217938911371)) (node (lf 11611185293) (lf 3482023) (lf 11611185293) (lf 11611185293)) (node (lf 96718788228421268288241696) (lf 9298167914032467279916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17248821409)) (node (node (lf 84023517546408279781031942) (lf 141304358887615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 64325255864371) (lf 9371648630159615164432) (lf 64325255864371) (lf 64325255864371)) (node (lf 13893214411) (lf 9298059835337991585850) (lf 13893214411) (lf 13893214411)) (lf 1925227))) (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 18144022421519) (lf 3260685) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845873339) (lf 7084360458003596869660) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 1998964) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 24740957921293) (lf 66528440148023) (lf 24740957921293) (lf 24740957921293)) (node (lf 88859811120685952352403462) (lf 3522881) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148511) (lf 9298077834343338311710) (lf 34638576148511) (lf 34638576148511)) (lf 2056403)) (node (node (lf 10035244966473436872712) (lf 16980598971) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 131403519221903) (lf 3449251) (lf 131403519221903) (lf 131403519221903)) (node (lf 9445602264933595545760) (lf 8855301942174068244526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 106994141370981130044981282)) (node (node (lf 118209782145159) (lf 70927023841401) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702859493557) (lf 6715389541134645952528) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306960629901) (lf 1135012667535818816) (lf 130306960629901) (lf 130306960629901)) (lf 59930564993069))) (node (node (node (lf 1220741) (lf 16175177905) (lf 1220741) (lf 1220741)) (node (lf 122606352326799) (lf 3162391) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 7896107269240841109532) (lf 35738221977645) (lf 35738221977645)) (lf 9076798002144061571270)) (node (node (lf 95118293082253) (lf 136905775440087) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450151) (lf 3342681) (lf 1450151) (lf 1450151)) (node (lf 106115691405487) (lf 9297942734051098345516) (lf 106115691405487) (lf 106115691405487)) (lf 1135030266232406172)) (node (node (lf 3422724115) (lf 141304224719085) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491191824) (lf 927827290380066844) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 56630151028807) (lf 9371909855430677545006) (lf 56630151028807) (lf 56630151028807)) (lf 1941733)) (node (node (lf 14563942537) (lf 70926621089857) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091763) (lf 8855220860888101011472) (lf 105015777091763) (lf 105015777091763)) (node (lf 16040845519) (lf 9298122893429356281928) (lf 16040845519) (lf 16040845519)) (lf 139104396091627))) (node (node (node (lf 13356032135) (lf 16309182643) (lf 13356032135) (lf 13356032135)) (node (lf 53328528793617) (lf 3293473) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399665309) (lf 6862972508620426952734) (lf 103916399665309) (lf 103916399665309)) (lf 66526963769417)) (node (node (lf 25840603750407) (lf 70926621139061) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468555) (lf 3178861) (lf 11745468555) (lf 11745468555)) (node (lf 140200551833775) (lf 9150449846254446313516) (lf 140200551833775) (lf 140200551833775)) (lf 9371954918370892693662)) (node (node (lf 10182981059645553156114) (lf 70927023792239) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 92484965266054652776169490) (lf 927847081589604387) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1035945575865442438) (lf 9298023804341949300790) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16577781959)) (node (node (lf 10671579283) (lf 141304358904033) (lf 10671579283) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 8265042144118633463824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101190289) (lf 9150666037728258162766) (lf 15101190289) (lf 15101190289)) (lf 62129856700463)))) (node (node (node (node (lf 548869) (lf 140203773485231) (lf 548869) (lf 548869)) (node (lf 121508719763613) (lf 3219847) (lf 121508719763613) (lf 121508719763613)) (node (lf 34638576115739) (lf 9371657643955939688476) (lf 34638576115739) (lf 34638576115739)) (node (lf 14430134419) (lf 1146892) (lf 14430134419) (lf 14430134419))) (node (node (lf 1171595) (lf 139104664461493) (lf 1171595) (lf 1171595)) (node (lf 12953329809) (lf 3326269) (lf 12953329809) (lf 12953329809)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (lf 778267)) (node (node (lf 113811198697607) (lf 136905641107641) (lf 113811198697607) (lf 113811198697607)) (node (lf 15906218125) (lf 3228021) (lf 15906218125) (lf 15906218125)) (node (lf 141300197744829) (lf 9372026947921477763116) (lf 141300197744829) (lf 141300197744829)) (lf 942181)) (node (node (lf 10671546503) (lf 140204578824383) (lf 10671546503) (lf 10671546503)) (node (lf 64324987412501) (lf 6715326490739862650896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (lf 15906726091))) (node (node (node (lf 80273610948740) (lf 13577380161132323209264) (lf 80273610948740) (lf 80273610948740)) (node (lf 86440483642843358226989070) (lf 3211535) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325083) (lf 9297978754052024352796) (lf 12819325083) (lf 12819325083)) (lf 135804653084887)) (node (node (lf 42334217805837) (lf 113039213253971786519593046) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290311) (lf 3227975) (lf 12282290311) (lf 12282290311)) (node (lf 69823216705567) (lf 9150548917749667250206) (lf 69823216705567) (lf 69823216705567)) (lf 2056347)) (node (node (lf 9731956873) (lf 9372081034555501134010) (lf 9731956873) (lf 9731956873)) (node (lf 12819226767) (lf 3359103) (lf 12819226767) (lf 12819226767)) (node (lf 581699) (lf 9298059828740921819182) (lf 581699) (lf 581699)) (lf 1925351)) (node (node (lf 12416376981) (lf 70927023808609) (lf 12416376981) (lf 12416376981)) (node (lf 6936804533563976614036) (lf 7527046280379342618640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61029271330887) (lf 8855446067257749012544) (lf 61029271330887) (lf 61029271330887)) (lf 68727060930637))) (node (node (node (lf 1543626759) (lf 1990771) (lf 1543626759) (lf 1543626759)) (node (lf 105014031999119) (lf 3293463) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810909) (lf 9371873816738053865500) (lf 68723570810909) (lf 68723570810909)) (lf 9076798002144061472918)) (node (node (lf 6346382602072256233604) (lf 140204310421687) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 3375457) (lf 1450149) (lf 1450149)) (node (lf 106115691372703) (lf 9297969755648862617644) (lf 106115691372703) (lf 106115691372703)) (lf 6510338079)) (node (node (lf 12013707411) (lf 141304224653501) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 864777994168983582) (lf 16174686383) (lf 16174686383)) (node (lf 98530627489893313900199942) (lf 9298276001523035996206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876133)) (node (node (lf 972878685320429716) (lf 116061638510497148659695680) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802505339063) (lf 9371756716550672252944) (lf 135802505339063) (lf 135802505339063)) (node (lf 131406606491847) (lf 9298276015816687157320) (lf 131406606491847) (lf 131406606491847)) (lf 139104127590605))) (node (node (node (lf 4899020805) (lf 68727597867093) (lf 4899020805) (lf 4899020805)) (node (lf 10625612834976808796176) (lf 3424553) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139100906021021) (lf 7895990176750040891422) (lf 139100906021021) (lf 139100906021021)) (lf 12691900407449987498056)) (node (node (lf 81605370723237347941498886) (lf 113643749955258445950943320) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 15772115119) (lf 3309933) (lf 15772115119) (lf 15772115119)) (node (lf 9371810785588751548590) (lf 9298059827641410191404) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 12986944728738600517664)) (node (node (lf 10537312403) (lf 69826975227967) (lf 10537312403) (lf 10537312403)) (node (lf 92487031319406406267060242) (lf 1135012667535654947) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12101532535098123534344) (lf 9371873831031705026614) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8121098345)) (node (node (lf 1286173) (lf 141304224751841) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8855364976076177129488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13758963857) (lf 1135024762163740756) (lf 13758963857) (lf 13758963857)) (lf 69826438291503)))) (node (node (node (node (lf 548871) (lf 9372026984762366017742) (lf 548871) (lf 548871)) (node (lf 121508719730829) (lf 3285391) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559987) (lf 9297933718055750565916) (lf 105016045559987) (lf 105016045559987)) (node (lf 64327672078421) (lf 1310752) (lf 64327672078421) (lf 64327672078421))) (node (node (lf 1155085) (lf 1117027414004498612) (lf 1155085) (lf 1155085)) (node (lf 319523) (lf 3277119) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 864777995511398430) (lf 69823350956091) (lf 69823350956091)) (lf 1810643)) (node (node (lf 7600842263877932630150) (lf 9445854497302812229816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 3162487) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 141300197744817) (lf 6715425586424339398702) (lf 141300197744817) (lf 141300197744817)) (lf 942183)) (node (node (lf 14429642887) (lf 140203773386943) (lf 14429642887) (lf 14429642887)) (node (lf 134702591025331) (lf 7526983229984559317008) (lf 134702591025331) (lf 134702591025331)) (node (lf 13758980237) (lf 9298059838636526469184) (lf 13758980237) (lf 13758980237)) (lf 1958123))) (node (node (node (lf 1409392645) (lf 16175194345) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 3326223) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 7379562406379015110684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 135804250415255)) (node (node (lf 81000834017453136398098442) (lf 113039213253971785714155574) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 466983) (lf 3424585) (lf 466983) (lf 466983)) (node (lf 69823216607263) (lf 9298167906335885885470) (lf 69823216607263) (lf 69823216607263)) (lf 8389402717)) (node (node (lf 97317584773261) (lf 70926889558077) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403384938639) (lf 3211649) (lf 131403384938639) (lf 131403384938639)) (node (lf 15369609349) (lf 927837186387722286) (lf 15369609349) (lf 15369609349)) (lf 1876069)) (node (node (lf 14563942551) (lf 70927023611969) (lf 14563942551) (lf 14563942551)) (node (lf 9002857884217955877012) (lf 8264916043329066860560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879339946054) (lf 9150666030031676768320) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 59930162339885))) (node (node (node (lf 9597689991) (lf 16577896691) (lf 9597689991) (lf 9597689991)) (node (lf 7010483411371519295630) (lf 3359007) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919622172) (lf 9372062967922403770396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48934106603593)) (node (node (lf 7527046286980775231620) (lf 135805189939383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515697) (lf 3514795) (lf 1515697) (lf 1515697)) (node (lf 140200686117023) (lf 7896044227642150830124) (lf 140200686117023) (lf 140200686117023)) (lf 17114603743)) (node (node (lf 14161207443) (lf 139104664395965) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1144001175226966046) (lf 12953460881) (lf 12953460881)) (node (lf 118211393167559) (lf 9371810779537410097204) (lf 118211393167559) (lf 118211393167559)) (lf 7449927751)) (node (node (lf 1269787) (lf 116061638501487749844697152) (lf 1269787) (lf 1269787)) (node (lf 135802505322675) (lf 7896044212248988041232) (lf 135802505322675) (lf 135802505322675)) (node (lf 13893214409) (lf 9371954907919625748556) (lf 13893214409) (lf 13893214409)) (lf 9298240007368015970476))) (node (node (node (lf 13490004103) (lf 112434676557187077582389332) (lf 13490004103) (lf 13490004103)) (node (lf 10625756967207516225552) (lf 3195187) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557073053) (lf 9297942726354516951070) (lf 106115557073053) (lf 106115557073053)) (lf 136903762043081)) (node (node (lf 96216999387275) (lf 141303956300021) (lf 96216999387275) (lf 96216999387275)) (node (lf 128655344107658) (lf 3244399) (lf 128655344107658) (lf 128655344107658)) (node (lf 9371806279240076607646) (lf 9298086849239174463532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101321433)) (node (node (lf 810733704834072708) (lf 115457138711701987074490430) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 133603213615283) (lf 1008923970718318627) (lf 133603213615283) (lf 133603213615283)) (node (lf 15638012103) (lf 9298276005921082507318) (lf 15638012103) (lf 15638012103)) (lf 16712016103)) (node (node (lf 33537050976269) (lf 141304224555201) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639157) (lf 8855446040869469945872) (lf 12416639157) (lf 12416639157)) (node (lf 16175079625) (lf 1144050653250650196) (lf 16175079625) (lf 16175079625)) (lf 110621361578709332567834670)))) (node (node (node (node (lf 286739) (lf 9372026984762097385646) (lf 286739) (lf 286739)) (node (lf 8117414157133615939724) (lf 3350935) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107379) (lf 7895990175650529263644) (lf 12685107379) (lf 12685107379)) (node (lf 65426915254343) (lf 1622086) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 42333143932939) (lf 66528440377431) (lf 42333143932939) (lf 42333143932939)) (node (lf 15369347237) (lf 3375425) (lf 15369347237) (lf 15369347237)) (node (lf 35738356146207) (lf 9150449838557864919070) (lf 35738356146207) (lf 35738356146207)) (lf 1827027)) (node (node (lf 1187857) (lf 8523833403) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 3277175) (lf 12819243183) (lf 12819243183)) (node (lf 141300197728417) (lf 9371783754641110941742) (lf 141300197728417) (lf 141300197728417)) (lf 876611)) (node (node (lf 118209782145171) (lf 9445881521099197104318) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 9297870661063897497616) (lf 99517816152213) (lf 99517816152213)) (node (lf 15906611405) (lf 9150512907644345892928) (lf 15906611405) (lf 15906611405)) (lf 68727060930667))) (node (node (node (lf 10000375941) (lf 141303419347177) (lf 10000375941) (lf 10000375941)) (node (lf 88521357582479) (lf 3227925) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 8855301932278463594524) (lf 68723839311931) (lf 68723839311931)) (lf 135804653068487)) (node (node (lf 95118293049483) (lf 136905775538359) (lf 95118293049483) (lf 95118293049483)) (node (lf 466953) (lf 3490127) (lf 466953) (lf 466953)) (node (lf 96114251527134608856825886) (lf 9298275992726942973982) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101304989)) (node (node (lf 11879587985) (lf 141304224768189) (lf 11879587985) (lf 11879587985)) (node (lf 3288719377) (lf 3342721) (lf 3288719377) (lf 3288719377)) (node (lf 15302459524) (lf 9371873826633658515502) (lf 15302459524) (lf 15302459524)) (lf 15906709733)) (node (node (lf 12416458901) (lf 70926889525345) (lf 12416458901) (lf 12416458901)) (node (lf 34638307680279) (lf 9371720687753653223440) (lf 34638307680279) (lf 34638307680279)) (node (lf 13893197967) (lf 9372062987713613070400) (lf 13893197967) (lf 13893197967)) (lf 110016382146554406048989228))) (node (node (node (lf 11208351879) (lf 16846348531) (lf 11208351879) (lf 11208351879)) (node (lf 8191210140627843072142) (lf 3178785) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 8264916051025648255006) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882121)) (node (node (lf 43431850270727) (lf 9150697582724241866934) (lf 43431850270727) (lf 43431850270727)) (node (lf 1908921) (lf 3228003) (lf 1908921) (lf 1908921)) (node (lf 105015911243935) (lf 864785692092792876) (lf 105015911243935) (lf 105015911243935)) (lf 14967038111)) (node (node (lf 1220629) (lf 9445872513899808129212) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1144009971319816227) (lf 1466419) (lf 1466419)) (node (lf 1035945575865450695) (lf 8855401024664405458996) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15638257863)) (node (node (lf 10671595675) (lf 141304359002305) (lf 10671595675) (lf 10671595675)) (node (lf 105015642742935) (lf 9150449830861283524624) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101190345) (lf 9372081008709192351820) (lf 15101190345) (lf 15101190345)) (lf 69826572574827))) (node (node (node (lf 1646729) (lf 112434676543674628493180980) (lf 1646729) (lf 1646729)) (node (lf 123705863954589) (lf 3326259) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 7527091324072197799966) (lf 139100905971885) (lf 139100905971885)) (lf 15101272265)) (node (node (lf 113809185431687) (lf 141303956300009) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685025453) (lf 3342703) (lf 12685025453) (lf 12685025453)) (node (lf 35738356162593) (lf 9298122878036193493036) (lf 35738356162593) (lf 35738356162593)) (lf 141302345474209)) (node (node (lf 10256777031044682629126) (lf 141304358953199) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1089973376486105234) (lf 7084252365015470014480) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1908937) (lf 8855301948771138011194) (lf 1908937) (lf 1908937)) (lf 16712081641)) (node (node (lf 103914654638235) (lf 9482770506747171700928) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 9372026932528314974224) (lf 12953526453) (lf 12953526453)) (node (lf 1080987069697327304) (lf 9372081014206750490710) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 110621361574202983892762670))))) (node (node (node (node (node (lf 90117) (lf 140203907735727) (lf 90117) (lf 90117)) (node (lf 103914654638229) (lf 3162371) (lf 103914654638229) (lf 103914654638229)) (node (lf 2039993) (lf 7084261378811794538524) (lf 2039993) (lf 2039993)) (node (lf 1080987069563076752) (lf 9298276037806919712880) (lf 1080987069563076752) (lf 1080987069563076752))) (node (node (lf 1155211) (lf 139104933028069) (lf 1155211) (lf 1155211)) (node (lf 12953329821) (lf 3244349) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401697948) (lf 9371765731446508404766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1007709)) (node (node (lf 113810124955787) (lf 141303956283625) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906218149) (lf 3506545) (lf 15906218149) (lf 15906218149)) (node (lf 96718788228421268288176160) (lf 9371954890327439704108) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9445746397716005191840)) (node (node (lf 10671546515) (lf 141304358756543) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834773) (lf 6346391609265000529936) (lf 33538661834773) (lf 33538661834773)) (node (lf 15772278987) (lf 9371873833230728282170) (lf 15772278987) (lf 15772278987)) (lf 7449976939))) (node (node (node (lf 1138823) (lf 70926084186217) (lf 1138823) (lf 1138823)) (node (lf 34636831121431) (lf 3293453) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819325107) (lf 8855247889082935050268) (lf 12819325107) (lf 12819325107)) (node (lf 135804250415315) (lf 2015350) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 42333143965709) (lf 65428660084791) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282355879) (lf 3547567) (lf 12282355879) (lf 12282355879)) (node (lf 69823216705591) (lf 8855364983772758523934) (lf 69823216705591) (lf 69823216705591)) (lf 1728667)) (node (node (lf 10035244966473436856328) (lf 17114816755) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12819226791) (lf 3187075) (lf 12819226791) (lf 12819226791)) (node (lf 9445602264933595480224) (lf 9150449847353957941294) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892581)) (node (node (lf 7896026205551422750854) (lf 70927023841393) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 6862963493724590800912) (lf 103915996881045) (lf 103915996881045)) (node (lf 1695823) (lf 1144019866924777536) (lf 1695823) (lf 1695823)) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 17248952553) (lf 1351813) (lf 1351813)) (node (lf 87421577519247) (lf 3211543) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 9298059818845317169180) (lf 35738221977629) (lf 35738221977629)) (lf 8191327264458147414166)) (node (node (lf 112710479093893) (lf 136905775440055) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515687) (lf 3359067) (lf 1515687) (lf 1515687)) (node (lf 106115691405471) (lf 9371729710346070769708) (lf 106115691405471) (lf 106115691405471)) (lf 6510338135)) (node (node (lf 3422740499) (lf 141304224719069) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 783713199668355102) (lf 11879702701) (lf 11879702701)) (node (lf 43435608825863) (lf 8855446057362144362542) (lf 43435608825863) (lf 43435608825863)) (lf 15906676901)) (node (node (lf 14564139169) (lf 70926620958785) (lf 14564139169) (lf 14564139169)) (node (lf 101717107957911) (lf 9150368766067990708240) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966972559) (lf 9371909869724328706120) (lf 14966972559) (lf 14966972559)) (lf 139104127639757))) (node (node (node (lf 7305658333200028598407) (lf 2007157) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 53330676293663) (lf 3326241) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 7084333437505344225310) (lf 139100906021045) (lf 139100906021045)) (lf 12691792317210438565960)) (node (node (lf 43433863667727) (lf 66528440393817) (lf 43433863667727) (lf 43433863667727)) (node (lf 15772016813) (lf 3195245) (lf 15772016813) (lf 15772016813)) (node (lf 140200551833759) (lf 9298023798844391161900) (lf 140200551833759) (lf 140200551833759)) (lf 1843297)) (node (node (lf 10182981059645083369476) (lf 70927023792191) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 92487031319406406334308386) (lf 963875879145439267) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (lf 16577781927)) (node (node (lf 10671579275) (lf 141304358904001) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925158) (lf 9371864802941729341456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174932113) (lf 9372026966613175435342) (lf 16174932113) (lf 16174932113)) (lf 69826438324303)))) (node (node (node (node (lf 90119) (lf 140203773452495) (lf 90119) (lf 90119)) (node (lf 103914386137229) (lf 3227907) (lf 103914386137229) (lf 103914386137229)) (node (lf 67624193450035) (lf 7084324429206577840156) (lf 67624193450035) (lf 67624193450035)) (node (lf 133055269986450) (lf 1163278) (lf 133055269986450) (lf 133055269986450))) (node (node (lf 13624270987) (lf 1135043461982863588) (lf 13624270987) (lf 13624270987)) (node (lf 15100813457) (lf 3162431) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244535) (lf 7379562407478526738462) (lf 35738356244535) (lf 35738356244535)) (lf 1007643)) (node (node (lf 113811198828687) (lf 141303956185305) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915728511117) (lf 3277173) (lf 103915728511117) (lf 103915728511117)) (node (lf 106115691389089) (lf 9298276000423524368428) (lf 106115691389089) (lf 106115691389089)) (lf 827459)) (node (node (lf 12282224791) (lf 140204310388959) (lf 12282224791) (lf 12282224791)) (node (lf 64325524299797) (lf 6862900443329807499280) (lf 64325524299797) (lf 64325524299797)) (node (lf 59928551710733) (lf 9372062984415078187066) (lf 59928551710733) (lf 59928551710733)) (lf 1941739))) (node (node (node (lf 1089541) (lf 141303419363565) (lf 1089541) (lf 1089541)) (node (lf 86441664369572614550798358) (lf 3244303) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845889723) (lf 9371765730346996776988) (lf 16845889723) (lf 16845889723)) (lf 122610110881943)) (node (node (lf 80999653353768227677749252) (lf 113039213253971786519593014) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 3260743) (lf 15503646887) (lf 15503646887)) (node (lf 34638307647519) (lf 9298122870339612098590) (lf 34638307647519) (lf 34638307647519)) (lf 9224371956932425629850)) (node (node (lf 10805715087) (lf 2072701) (lf 10805715087) (lf 10805715087)) (node (lf 16040583343) (lf 3383707) (lf 16040583343) (lf 16040583343)) (node (lf 15369609417) (lf 9371846805035894243374) (lf 15369609417) (lf 15369609417)) (lf 1990887)) (node (node (lf 14563860629) (lf 70927023808577) (lf 14563860629) (lf 14563860629)) (node (lf 9002857885867424759972) (lf 7600833256674315042832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232104501263) (lf 9150593972437638709312) (lf 52232104501263) (lf 52232104501263)) (lf 68727060930605))) (node (node (node (lf 4764852231) (lf 7986913395) (lf 4764852231) (lf 4764852231)) (node (lf 122606218043535) (lf 3326231) (lf 122606218043535) (lf 122606218043535)) (node (lf 95507501207548606221221916) (lf 9298122869240100470812) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9076798001593970114710)) (node (node (lf 7526974222789667537028) (lf 140204310323415) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515685) (lf 3440993) (lf 1515685) (lf 1515685)) (node (lf 140200686117047) (lf 7084369473998944649260) (lf 140200686117047) (lf 140200686117047)) (lf 8523604047)) (node (node (lf 14161191059) (lf 141304224522429) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 927828389891694622) (lf 12953460909) (lf 12953460909)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892455)) (node (node (lf 972878684649324680) (lf 116061638510497148659564608) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 135802102669463) (lf 7084369458605781860368) (lf 135802102669463) (lf 135802102669463)) (node (lf 131405532684431) (lf 9372062992111659581512) (lf 131405532684431) (lf 131405532684431)) (lf 9298240007368016167116))) (node (node (node (lf 4899086345) (lf 68727597867061) (lf 4899086345) (lf 4899086345)) (node (lf 10625756950164884652048) (lf 3506479) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557138605) (lf 8264925058224903012382) (lf 106115557138605) (lf 106115557138605)) (lf 123709622509769)) (node (node (lf 81605370723245044590043146) (lf 113643749955258445950943288) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 102266259734666) (lf 3342701) (lf 102266259734666) (lf 102266259734666)) (node (lf 9371810785588751548574) (lf 9371846803936382615596) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 12987084341976450695200)) (node (node (lf 12147925139) (lf 115457138711704186634747966) (lf 12147925139) (lf 12147925139)) (node (lf 102816619602099) (lf 963883575726948387) (lf 102816619602099) (lf 102816619602099)) (node (lf 1477237858288345096) (lf 9150548930943806783542) (lf 1477237858288345096) (lf 1477237858288345096)) (lf 7584161865)) (node (node (lf 18143888187405) (lf 141304224751809) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 9150512881256066826256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175079629) (lf 1144031961552699476) (lf 16175079629) (lf 16175079629)) (lf 61029808201775)))) (node (node (node (node (lf 155659) (lf 9372026984762366017710) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 3293443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341499) (lf 9371720694350722990108) (lf 12819341499) (lf 12819341499)) (node (lf 51133264076821) (lf 1458226) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 24740152582155) (lf 1135041812513980596) (lf 24740152582155) (lf 24740152582155)) (node (lf 417827) (lf 3309887) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 7896071241543333707806) (lf 35738356211759) (lf 35738356211759)) (lf 1810635)) (node (node (lf 7600842271574581174410) (lf 9187586568371679461560) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1433647) (lf 3211639) (lf 1433647) (lf 1433647)) (node (lf 141300197744801) (lf 9371756733043346669614) (lf 141300197744801) (lf 141300197744801)) (lf 843843)) (node (node (lf 14429905047) (lf 9445881521099734106334) (lf 14429905047) (lf 14429905047)) (node (lf 103915996995749) (lf 7895918111459421437968) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810637) (lf 9298077853035035983936) (lf 1810637) (lf 1810637)) (lf 2056427))) (node (node (node (lf 9463472261) (lf 17248952559) (lf 9463472261) (lf 9463472261)) (node (lf 88521357615255) (lf 3457297) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 7600923335263932383260) (lf 1548349) (lf 1548349)) (lf 135804116164807)) (node (node (lf 81000834017453136196747268) (lf 113039213249465437307715638) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 466993) (lf 3490121) (lf 466993) (lf 466993)) (node (lf 96111964126363120197550110) (lf 9371954882630858309662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6510321693)) (node (node (lf 10805715085) (lf 70926889492541) (lf 10805715085) (lf 10805715085)) (node (lf 131404458745999) (lf 3244417) (lf 131404458745999) (lf 131404458745999)) (node (lf 15302492360) (lf 8265069182209072152622) (lf 15302492360) (lf 15302492360)) (lf 7315726437)) (node (node (lf 14563860617) (lf 70926889590897) (lf 14563860617) (lf 14563860617)) (node (lf 9002857885867424645268) (lf 8855211853688846254096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322920488879339945998) (lf 9298239982621621616704) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68726792233005))) (node (node (node (lf 10134560903) (lf 16846332147) (lf 10134560903) (lf 10134560903)) (node (lf 8191075032088930599054) (lf 3408159) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714816837451367415836) (lf 6715389548831227346974) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526426882133)) (node (node (lf 7527046286980976582788) (lf 9372063017957968363734) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450121) (lf 3539297) (lf 1450121) (lf 1450121)) (node (lf 105015911309487) (lf 7379562415175108132908) (lf 105015911309487) (lf 105015911309487)) (lf 15101321375)) (node (node (lf 12013756563) (lf 9445872513900345131228) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 864785690750451747) (lf 16174817457) (lf 16174817457)) (node (lf 118210990497927) (lf 8855355988668131672116) (lf 118210990497927) (lf 118210990497927)) (lf 7986798663)) (node (node (lf 2080612379) (lf 141304359002361) (lf 2080612379) (lf 2080612379)) (node (lf 100617327796375) (lf 864770298930003984) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101190349) (lf 9372026965513663807564) (lf 15101190349) (lf 15101190349)) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 112434676557187077582389300) (lf 1122437) (lf 1122437)) (node (lf 10625756967207516209168) (lf 3227955) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 139101174472877) (lf 9371729702649489375262) (lf 139101174472877) (lf 139101174472877)) (lf 14564384969)) (node (node (lf 113809185431691) (lf 136905775554793) (lf 113809185431691) (lf 113809185431691)) (node (lf 128655344124042) (lf 3260783) (lf 128655344124042) (lf 128655344124042)) (node (lf 1581121) (lf 1135001672419541036) (lf 1581121) (lf 1581121)) (lf 17248821471)) (node (node (lf 1237015) (lf 141304358985975) (lf 1237015) (lf 1237015)) (node (lf 837769598330101906) (lf 1144050653250650147) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564270279) (lf 9372062982216054931510) (lf 14564270279) (lf 14564270279)) (lf 16175145189)) (node (node (lf 85837127663781805736280084) (lf 141303956250849) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526455) (lf 9150593946049359642640) (lf 12953526455) (lf 12953526455)) (node (lf 15101141137) (lf 9298167937122211463254) (lf 15101141137) (lf 15101141137)) (lf 110620845065368920025317422)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372022478413690945710) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 3178765) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399648923) (lf 8264925057125391384604) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106488855) (lf 1769560) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 42334217674763) (lf 66528440377399) (lf 42334217674763) (lf 42334217674763)) (node (lf 12148056197) (lf 3408193) (lf 12148056197) (lf 12148056197)) (node (lf 69823350956079) (lf 9298023791147809767454) (lf 69823350956079) (lf 69823350956079)) (lf 2056415)) (node (node (lf 18143082831885) (lf 17114833147) (lf 18143082831885) (lf 18143082831885)) (node (lf 11879702671) (lf 3309943) (lf 11879702671) (lf 11879702671)) (node (lf 141300197630113) (lf 7600923345159537033262) (lf 141300197630113) (lf 141300197630113)) (lf 876579)) (node (node (lf 100615985488007) (lf 9445881518900173848766) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322573477) (lf 9371657637358869921808) (lf 134702322573477) (lf 134702322573477)) (node (lf 15906480269) (lf 9298086860234290741312) (lf 15906480269) (lf 15906480269)) (lf 62129722712141))) (node (node (node (lf 11074117765) (lf 16175177961) (lf 11074117765) (lf 11074117765)) (node (lf 105014166282391) (lf 3277077) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504349) (lf 9150449837458353291292) (lf 33539064504349) (lf 33539064504349)) (lf 122609976533143)) (node (node (lf 112710479093899) (lf 140204444672231) (lf 112710479093899) (lf 112710479093899)) (node (lf 860169) (lf 3178841) (lf 860169) (lf 860169)) (node (lf 96114251527134608588390430) (lf 9372062969021915398174) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16980353229)) (node (node (lf 6493974569610265067656) (lf 139105067245805) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7583703087) (lf 774698303698001936) (lf 7583703087) (lf 7583703087)) (node (lf 15302492292) (lf 1144009971320127534) (lf 15302492292) (lf 15302492292)) (lf 16443580645)) (node (node (lf 14563942549) (lf 70926889525313) (lf 14563942549) (lf 14563942549)) (node (lf 65425170161715) (lf 7084333429808762830864) (lf 65425170161715) (lf 65425170161715)) (node (lf 14966972615) (lf 9372081002112122585152) (lf 14966972615) (lf 14966972615)) (lf 110016824881924623630434348))) (node (node (node (lf 13355835527) (lf 16577880275) (lf 13355835527) (lf 13355835527)) (node (lf 8191210140077751713934) (lf 3211553) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 9297933719155262193694) (lf 106115557187741) (lf 106115557187741)) (lf 53332287332425)) (node (node (lf 25840603766799) (lf 9372063017957162926262) (lf 25840603766799) (lf 25840603766799)) (node (lf 1908873) (lf 3260771) (lf 1908873) (lf 1908873)) (node (lf 140200551866543) (lf 7896071249239915102252) (lf 140200551866543) (lf 140200551866543)) (lf 17114587343)) (node (node (lf 46732801187861) (lf 9335178535360133824700) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439284441139) (lf 1135006070465912884) (lf 32439284441139) (lf 32439284441139)) (node (lf 963883583378350214) (lf 8855446060660679245876) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577847527)) (node (node (lf 10537361555) (lf 141304358969585) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322663) (lf 9298023783451228373008) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174932169) (lf 9150548944137946316878) (lf 16174932169) (lf 16174932169)) (lf 62129856929871))) (node (node (node (lf 1138699) (lf 112434676557187076642734132) (lf 1138699) (lf 1138699)) (node (lf 10805829777) (lf 3359035) (lf 10805829777) (lf 10805829777)) (node (lf 139100905971869) (lf 7600878300367170224158) (lf 139100905971869) (lf 139100905971869)) (lf 16711950553)) (node (node (lf 96217938927759) (lf 141303956299993) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686285) (lf 3375473) (lf 11879686285) (lf 11879686285)) (node (lf 70922862583841) (lf 9371909854331165917228) (lf 70922862583841) (lf 70922862583841)) (lf 17248821465)) (node (node (lf 10256777044239291965458) (lf 141304358953183) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1089973376620322962) (lf 7600761199080276983824) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1646729) (lf 9298023806540972556346) (lf 1646729) (lf 1646729)) (lf 16175145161)) (node (node (lf 86322065875085) (lf 9482770506747171569856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515701) (lf 9298275985030361579536) (lf 1515701) (lf 1515701)) (node (lf 1008919579920498832) (lf 9150666047623862812768) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 140203907735787))))) (node (node (node (node (node (lf 155653) (lf 132507191861423) (lf 155653) (lf 155653)) (node (lf 121506840682645) (lf 3187075) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 7600770212876601507868) (lf 1531963) (lf 1531963)) (node (lf 5839167571) (lf 9372063014101892137072) (lf 5839167571) (lf 5839167571))) (node (node (lf 13624254603) (lf 139104933028021) (lf 13624254603) (lf 13624254603)) (node (lf 15100813469) (lf 3277117) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808194401632412) (lf 7084387480700872769566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 761883)) (node (node (lf 96217938911367) (lf 141303956283609) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 3178869) (lf 12684992653) (lf 12684992653)) (node (lf 96718788228421268019740704) (lf 9150666019036560490540) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 843877)) (node (node (lf 12282159251) (lf 140204578889967) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299827) (lf 6420178585559972954128) (lf 64325524299827) (lf 64325524299827)) (node (lf 13893197963) (lf 9150666026733141884986) (lf 13893197963) (lf 13893197963)) (lf 16040960235))) (node (node (node (lf 1204359) (lf 13577380161132323242088) (lf 1204359) (lf 1204359)) (node (lf 34636831121423) (lf 3326221) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276699) (lf 9297969746852769595420) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 2097280) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 42334217707533) (lf 69826975031351) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419399) (lf 3162439) (lf 11745419399) (lf 11745419399)) (node (lf 34638576082975) (lf 1134993975838146590) (lf 34638576082975) (lf 34638576082975)) (lf 2056395)) (node (node (lf 88520417992845) (lf 17114816747) (lf 88520417992845) (lf 88520417992845)) (node (lf 11745419407) (lf 3219847) (lf 11745419407) (lf 11745419407)) (node (lf 9445602264933327044768) (lf 9298023799943902789678) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925349)) (node (node (lf 10805764245) (lf 70927023841377) (lf 10805764245) (lf 10805764245)) (node (lf 134702859460773) (lf 7084324422609508073488) (lf 134702859460773) (lf 134702859460773)) (node (lf 61028197556295) (lf 9298122889031309770816) (lf 61028197556295) (lf 61028197556295)) (lf 62129722662989))) (node (node (node (lf 1105927) (lf 17248952497) (lf 1105927) (lf 1105927)) (node (lf 105014032031895) (lf 3227927) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723839311925) (lf 9371864809538799108124) (lf 68723839311925) (lf 68723839311925)) (lf 9076798002144061571222)) (node (node (lf 112711552835717) (lf 136905775308983) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368201) (lf 3440987) (lf 1368201) (lf 1368201)) (node (lf 140200686117051) (lf 7084360466799689891884) (lf 140200686117051) (lf 140200686117051)) (lf 6510338127)) (node (node (lf 10134659219) (lf 141304224719037) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 783713201077731358) (lf 12953460911) (lf 12953460911)) (node (lf 56630687899719) (lf 9371954891426951331886) (lf 56630687899719) (lf 56630687899719)) (lf 2007269)) (node (node (lf 828750302433935496) (lf 70926084087873) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669491) (lf 9371729694952907980816) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040714383) (lf 8855446071655795523656) (lf 16040714383) (lf 16040714383)) (lf 139104396091597))) (node (node (node (lf 1122313) (lf 66528306159669) (lf 1122313) (lf 1122313)) (node (lf 53328528777233) (lf 3260711) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399599773) (lf 7600842271570151194654) (lf 103916399599773) (lf 103916399599773)) (lf 12691900407449987498068)) (node (node (lf 81604190059559036492267526) (lf 70926621139033) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772115117) (lf 3244397) (lf 15772115117) (lf 15772115117)) (node (lf 140200551768223) (lf 9371810775139363586092) (lf 140200551768223) (lf 140200551768223)) (lf 70925010280481)) (node (node (lf 83418980840616371454885892) (lf 70927023726655) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031301390908245950482) (lf 1080969471201902627) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1477237858288345158) (lf 7896107283534492270646) (lf 1477237858288345158) (lf 1477237858288345158)) (lf 15503777959)) (node (node (lf 12550660251) (lf 141304358772929) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925142) (lf 927820693713305616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101173961) (lf 1080981565829988436) (lf 15101173961) (lf 15101173961)) (lf 61030076637231)))) (node (node (node (node (lf 155655) (lf 140203773452463) (lf 155655) (lf 155655)) (node (lf 121506572181645) (lf 3252619) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751533025091610) (lf 7600833263271384809500) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 64327403610195) (lf 1212436) (lf 64327403610195) (lf 64327403610195))) (node (node (lf 1269899) (lf 9298276040563618513076) (lf 1269899) (lf 1269899)) (node (lf 15101075617) (lf 3211583) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244527) (lf 7527136360068471586846) (lf 35738356244527) (lf 35738356244527)) (lf 104576584825608356753915930)) (node (node (lf 6420178585566483398790) (lf 9445854497302812360920) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 3309941) (lf 103915460010125) (lf 103915460010125)) (node (lf 141300197744825) (lf 9372062976718496792620) (lf 141300197744825) (lf 141300197744825)) (lf 827427)) (node (node (lf 14429708439) (lf 140204310388927) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447603) (lf 7084261372214724771856) (lf 103916265447603) (lf 103916265447603)) (node (lf 1679563) (lf 7527172407557188288576) (lf 1679563) (lf 1679563)) (lf 16846282987))) (node (node (node (lf 872488965) (lf 16175194349) (lf 872488965) (lf 872488965)) (node (lf 86441664369572614550798350) (lf 3260687) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12550824091) (lf 7084387479601361141788) (lf 12550824091) (lf 12550824091)) (lf 135804250415303)) (node (node (lf 81000833945388945089052676) (lf 113039213253971786519461942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503515783) (lf 3293511) (lf 15503515783) (lf 15503515783)) (node (lf 69823216672815) (lf 9371909846634584522782) (lf 69823216672815) (lf 69823216672815)) (lf 6510321749)) (node (node (lf 11879456911) (lf 70926889607277) (lf 11879456911) (lf 11879456911)) (node (lf 16040452239) (lf 3506559) (lf 16040452239) (lf 16040452239)) (node (lf 13758963845) (lf 8855355985369596788782) (lf 13758963845) (lf 13758963845)) (lf 1990891)) (node (node (lf 10805764233) (lf 70927023743073) (lf 10805764233) (lf 10805764233)) (node (lf 9002857885867424759956) (lf 774698306382430224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 61028197523471) (lf 9298167925027583557696) (lf 61028197523471) (lf 61028197523471)) (lf 62129722466349))) (node (node (node (lf 4764917767) (lf 7852679219) (lf 4764917767) (lf 4764917767)) (node (lf 122608365592727) (lf 3391773) (lf 122608365592727) (lf 122608365592727)) (node (lf 95509714830349899919687724) (lf 9371909845535072895004) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1777753)) (node (node (lf 7527046280383705464964) (lf 140204310323383) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351817) (lf 3473761) (lf 1351817) (lf 1351817)) (node (lf 106115691307167) (lf 9371765739143089799212) (lf 106115691307167) (lf 106115691307167)) (lf 15101321431)) (node (node (lf 10403111059) (lf 139104664527069) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1080950779503992862) (lf 11879686289) (lf 11879686289)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986815079)) (node (node (lf 972878685320429704) (lf 116061638510497148122693696) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642841255) (lf 7896026197850478526480) (lf 105015642841255) (lf 105015642841255)) (node (lf 131406606491791) (lf 8855446073854818779212) (lf 131406606491791) (lf 131406606491791)) (lf 9298240007368016167084))) (node (node (node (lf 9731907719) (lf 66528305913909) (lf 9731907719) (lf 9731907719)) (node (lf 10625756967207516225564) (lf 3326257) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 8855220868584682405918) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930391)) (node (node (lf 81605370723245044590043142) (lf 113643749955258445145505848) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 128655344124076) (lf 3162479) (lf 128655344124076) (lf 128655344124076)) (node (lf 9371810785588751483038) (lf 9371864818334892130348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 12987084341976450662432)) (node (node (lf 10537312389) (lf 115457138711704186634616894) (lf 10537312389) (lf 10537312389)) (node (lf 100617462112403) (lf 1008919572671741987) (lf 100617462112403) (lf 100617462112403)) (node (lf 1646791) (lf 9298239977124063477814) (lf 1646791) (lf 1646791)) (lf 8121032777)) (node (node (lf 33537319477269) (lf 141304224686305) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543157) (lf 9298122862643030704144) (lf 4362543157) (lf 4362543157)) (node (lf 15101173905) (lf 1144046255204073556) (lf 15101173905) (lf 15101173905)) (lf 69826438094895)))) (node (node (node (node (lf 286731) (lf 8855513644349823500462) (lf 286731) (lf 286731)) (node (lf 8117288054694580748428) (lf 3318163) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 7084333436405832597532) (lf 105016045559963) (lf 105016045559963)) (node (lf 64327403610133) (lf 1540156) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 42332338626571) (lf 1135043461982748852) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148121765) (lf 3326271) (lf 12148121765) (lf 12148121765)) (node (lf 35738356211743) (lf 8265006123018195828766) (lf 35738356211743) (lf 35738356211743)) (lf 2056413)) (node (node (lf 7600842271574581174406) (lf 9445854497302006923448) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61027123585039) (lf 3228023) (lf 61027123585039) (lf 61027123585039)) (node (lf 106115557171361) (lf 7600878309163263246382) (lf 106115557171361) (lf 106115557171361)) (lf 843811)) (node (node (lf 100615985488019) (lf 9445881521099734106302) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996995733) (lf 8264852992934283558928) (lf 103915996995733) (lf 103915996995733)) (node (lf 1941709) (lf 9371864829330008408128) (lf 1941709) (lf 1941709)) (lf 1925323))) (node (node (node (lf 10000343173) (lf 141303419363505) (lf 10000343173) (lf 10000343173)) (node (lf 88521357615247) (lf 3178773) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 7896071240443822080028) (lf 35738222026805) (lf 35738222026805)) (lf 118211661586583)) (node (node (lf 81000834017453136398098436) (lf 140204444672243) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 401417) (lf 3359055) (lf 401417) (lf 401417)) (node (lf 96114251527134608856891438) (lf 9298239963929923944478) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 15101305037)) (node (node (lf 11879456909) (lf 68727329366077) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 3277185) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13691846788) (lf 8855364992568851546158) (lf 13691846788) (lf 13691846788)) (lf 7852630117)) (node (node (lf 14564139159) (lf 70926889590881) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 9150359758868735950864) (lf 1499191) (lf 1499191)) (node (lf 13893198023) (lf 9372026958916594040896) (lf 13893198023) (lf 13893198023)) (lf 110016824881924623630630988))) (node (node (node (lf 13355786375) (lf 16443662547) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140627843104918) (lf 3490079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 6862963501421172195358) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332287348809)) (node (node (lf 1171471) (lf 9372063017957968363702) (lf 1171471) (lf 1171471)) (node (lf 1908913) (lf 3162467) (lf 1908913) (lf 1908913)) (node (lf 105015911309471) (lf 7527136367765052981292) (lf 105015911309471) (lf 105015911309471)) (lf 14967038159)) (node (node (lf 14161436819) (lf 9445872513900345131196) (lf 14161436819) (lf 14161436819)) (node (lf 16174686353) (lf 864785690951942188) (lf 16174686353) (lf 16174686353)) (node (lf 127008023109831) (lf 927840484922605620) (lf 127008023109831) (lf 127008023109831)) (lf 16040927463)) (node (node (lf 3959660571) (lf 141304359002353) (lf 3959660571) (lf 3959660571)) (node (lf 135801968418983) (lf 8265006115321614434320) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174932173) (lf 9298276018015710412876) (lf 16174932173) (lf 16174932173)) (lf 9298240007367613317292))) (node (node (node (lf 1187977) (lf 112434676557187077582258228) (lf 1187977) (lf 1187977)) (node (lf 10805829789) (lf 3277107) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472861) (lf 7084369466302363254814) (lf 139101174472861) (lf 139101174472861)) (lf 16711885015)) (node (node (lf 87420906365063) (lf 136905775554777) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417261) (lf 3285391) (lf 1417261) (lf 1417261)) (node (lf 35738356260897) (lf 1144008871808499756) (lf 35738356260897) (lf 35738356260897)) (lf 15101305049)) (node (node (lf 47832447049751) (lf 141304358985967) (lf 47832447049751) (lf 47832447049751)) (node (lf 1089973376620331187) (lf 5829873768000938803216) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15638012103) (lf 7896071256936496496698) (lf 15638012103) (lf 15638012103)) (lf 16712016101)) (node (node (lf 85837127663781805736280076) (lf 141303956250817) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515703) (lf 9298167898639304491024) (lf 1515703) (lf 1515703)) (node (lf 16174882961) (lf 9372026971011221946454) (lf 16174882961) (lf 16174882961)) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1106053) (lf 1974385) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 3195149) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001394393267) (lf 9150368772665060474908) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426915254295) (lf 1933420) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 24740152582149) (lf 69827109511255) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369412773) (lf 3440961) (lf 15369412773) (lf 15369412773)) (node (lf 69823350956063) (lf 9371810767442782191646) (lf 69823350956063) (lf 69823350956063)) (lf 1826971)) (node (node (lf 26939175854093) (lf 16980599027) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040468655) (lf 3342711) (lf 16040468655) (lf 16040468655)) (node (lf 7121298999747529801888) (lf 7896071250339426730030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 942147)) (node (node (lf 118208171532423) (lf 9408965512754617893054) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322573461) (lf 6420241635954756255760) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832738445) (lf 9371873836529263165504) (lf 14832738445) (lf 14832738445)) (lf 62129722712109))) (node (node (node (lf 1155205) (lf 17248952557) (lf 1155205) (lf 1155205)) (node (lf 122606352326807) (lf 3293461) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 9298023790048298139676) (lf 33539064438813) (lf 33539064438813)) (lf 135804653068439)) (node (node (lf 86321394720901) (lf 140204444672215) (lf 86321394720901) (lf 86321394720901)) (node (lf 89464347826477860477239304) (lf 3211609) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 96114251522628260181950494) (lf 7084333445201925619756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14832738461)) (node (node (lf 1204243) (lf 139105067245757) (lf 1204243) (lf 1204243)) (node (lf 7583834161) (lf 774698305241579536) (lf 7583834161) (lf 7583834161)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (lf 1908965)) (node (node (lf 14563844233) (lf 70926889394241) (lf 14563844233) (lf 14563844233)) (node (lf 65424633258007) (lf 7600842263873569800208) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040714439) (lf 7896134315027861192776) (lf 16040714439) (lf 16040714439)) (lf 110016824868412175078228012))) (node (node (node (lf 11208417415) (lf 16577880243) (lf 11208417415) (lf 11208417415)) (node (lf 1318945) (lf 3244321) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 9371720695450234617886) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769429)) (node (node (lf 43432789811215) (lf 9372058511608756486326) (lf 43432789811215) (lf 43432789811215)) (node (lf 8560118009300832780424) (lf 3309923) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 140200551866527) (lf 8265006130714777223212) (lf 140200551866527) (lf 140200551866527)) (lf 14966972575)) (node (node (lf 10182836931262867980292) (lf 9445872510601273245884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30240126951443) (lf 963870381587324982) (lf 30240126951443) (lf 30240126951443)) (node (lf 1035941177416278150) (lf 9298239976024551850036) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040911047)) (node (node (lf 10537361547) (lf 141304358969569) (lf 10537361547) (lf 10537361547)) (node (lf 135802505322647) (lf 9371810759746200797200) (lf 135802505322647) (lf 135802505322647)) (node (lf 13893181585) (lf 9298122896727891165262) (lf 13893181585) (lf 13893181585)) (lf 69826572574799))) (node (node (node (lf 1006739467) (lf 139104933028083) (lf 1006739467) (lf 1006739467)) (node (lf 12953329823) (lf 3391803) (lf 12953329823) (lf 12953329823)) (node (lf 139100905906333) (lf 7896026205547059920926) (lf 139100905906333) (lf 139100905906333)) (lf 16711885001)) (node (node (lf 113810124972175) (lf 141303956299961) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250925) (lf 3441009) (lf 15906250925) (lf 15906250925)) (node (lf 70922862567457) (lf 8855446056262632734764) (lf 70922862567457) (lf 70922862567457)) (lf 15101272225)) (node (node (lf 10256777044238822162438) (lf 141304358953151) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482805) (lf 8855139796094808195088) (lf 1482805) (lf 1482805)) (node (lf 15638143177) (lf 9371810782835944980538) (lf 15638143177) (lf 15638143177)) (lf 16712016073)) (node (node (lf 103914386186389) (lf 9482770506746634698944) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 9372062961325334003728) (lf 16711622837) (lf 16711622837)) (node (lf 1080977173958426768) (lf 9298240000213807661152) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 132507192090799))))) (node (node (node (node (node (lf 286725) (lf 140203773485263) (lf 286725) (lf 286725)) (node (lf 103914654638221) (lf 3195139) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638710399027) (lf 9297870667660967264284) (lf 34638710399027) (lf 34638710399027)) (node (lf 16309215443) (lf 9372081028500401651824) (lf 16309215443) (lf 16309215443))) (node (node (lf 10403045515) (lf 136905641205941) (lf 10403045515) (lf 10403045515)) (node (lf 123708011454621) (lf 3309885) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 8264979101420431556638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1007711)) (node (node (lf 113810124955783) (lf 141303956283577) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906349229) (lf 3195253) (lf 15906349229) (lf 15906349229)) (node (lf 106115691421857) (lf 9298239971626505338924) (lf 106115691421857) (lf 106115691421857)) (lf 876645)) (node (node (lf 14429642899) (lf 140204578889919) (lf 14429642899) (lf 14429642899)) (node (lf 64324987412517) (lf 6641539514444890226704) (lf 64324987412517) (lf 64324987412517)) (node (lf 1053955576194228362) (lf 9298239979323086733370) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16846266603))) (node (node (node (lf 1204363) (lf 13577380161132323242032) (lf 1204363) (lf 1204363)) (node (lf 34636696838159) (lf 3162383) (lf 34636696838159) (lf 34636696838159)) (node (lf 138001528610995) (lf 9371756723147742019612) (lf 138001528610995) (lf 138001528610995)) (lf 122610110881991)) (node (node (lf 42333143932933) (lf 65427854778423) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503581351) (lf 3211591) (lf 15503581351) (lf 15503581351)) (node (lf 69823216705583) (lf 8265105202209998159902) (lf 69823216705583) (lf 69823216705583)) (lf 1663131)) (node (node (lf 9731956877) (lf 17114816699) (lf 9731956877) (lf 9731956877)) (node (lf 16040452263) (lf 3416479) (lf 16040452263) (lf 16040452263)) (node (lf 9445602263833815416992) (lf 9371810776238875213870) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1990885)) (node (node (lf 10134659209) (lf 70927023808625) (lf 10134659209) (lf 10134659209)) (node (lf 134702859460757) (lf 7379472327789397770256) (lf 134702859460757) (lf 134702859460757)) (node (lf 43435743043599) (lf 9371909865326282195008) (lf 43435743043599) (lf 43435743043599)) (lf 62129722662957))) (node (node (node (lf 4764803079) (lf 9445818464107210014896) (lf 4764803079) (lf 4764803079)) (node (lf 105014032031887) (lf 3277079) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 9298086840443081441308) (lf 68723839311901) (lf 68723839311901)) (lf 9076770979996205891734)) (node (node (lf 112711552966797) (lf 140204310421719) (lf 112711552966797) (lf 112711552966797)) (node (lf 1908903) (lf 3318163) (lf 1908903) (lf 1908903)) (node (lf 106115691372719) (lf 8855247897879028072492) (lf 106115691372719) (lf 106115691372719)) (lf 8523620447)) (node (node (lf 10403094675) (lf 141304224653533) (lf 10403094675) (lf 10403094675)) (node (lf 11879702673) (lf 819741998096760862) (lf 11879702673) (lf 11879702673)) (node (lf 98531217821735768226848834) (lf 9372026949020989390894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443547813)) (node (node (lf 972865490509791368) (lf 116061638510497148659695712) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015777091735) (lf 8855247882485865283600) (lf 105015777091735) (lf 105015777091735)) (node (lf 131405532717199) (lf 9372026963314640552008) (lf 131405532717199) (lf 131405532717199)) (lf 132507057627309))) (node (node (node (lf 1140924421) (lf 64329148440629) (lf 1140924421) (lf 1140924421)) (node (lf 53330676293661) (lf 3375401) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 783713202218582046) (lf 139100906021037) (lf 139100906021037)) (lf 12691900403601495457864)) (node (node (lf 81605370651179753903570950) (lf 70926621122649) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550791307) (lf 3260781) (lf 12550791307) (lf 12550791307)) (node (lf 7084410014100092207262) (lf 7527172396562072010796) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12987084341976450695256)) (node (node (lf 10182981059645553156100) (lf 69827243729007) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 92487031319405306755432466) (lf 1080969471201927232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12101532535098123534344) (lf 9298059833138968330294) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 9076870068535266164902)) (node (node (lf 6862900449933387776138) (lf 141304224751857) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076626847213796245654) (lf 8265069165716397735952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174915785) (lf 1117010363385823316) (lf 16174915785) (lf 16174915785)) (lf 69826438291535)))) (node (node (node (node (lf 286727) (lf 140203773255855) (lf 286727) (lf 286727)) (node (lf 121508719730837) (lf 3260675) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751532957909018) (lf 774704903452196892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972369429) (lf 1228822) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 1663115) (lf 1135043461982863540) (lf 1663115) (lf 1663115)) (node (lf 8265006124671624773776) (lf 3244351) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244511) (lf 7600923336363444011038) (lf 35738356244511) (lf 35738356244511)) (lf 1827037)) (node (node (lf 7600770206283894702214) (lf 9445854497302812360888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 3342709) (lf 130304812884109) (lf 130304812884109)) (node (lf 106115691323553) (lf 9372080991117006307372) (lf 106115691323553) (lf 106115691323553)) (lf 876647)) (node (node (lf 12282159239) (lf 140204310257855) (lf 12282159239) (lf 12282159239)) (node (lf 101716973740181) (lf 7379409277394614468624) (lf 101716973740181) (lf 101716973740181)) (node (lf 15906480331) (lf 7896107289032050409536) (lf 15906480331) (lf 15906480331)) (lf 16040943819))) (node (node (node (lf 1409359877) (lf 141303419363561) (lf 1409359877) (lf 1409359877)) (node (lf 86441664369572614550765582) (lf 3293455) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845856947) (lf 9371783744745506291740) (lf 16845856947) (lf 16845856947)) (lf 119311441649815)) (node (node (lf 81000834017446539126980612) (lf 113038991888536552793096246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 3342663) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216672799) (lf 8855446048566051340318) (lf 69823216672799) (lf 69823216672799)) (lf 6510321741)) (node (node (lf 9731940489) (lf 70926889558125) (lf 9731940489) (lf 9731940489)) (node (lf 131404458746023) (lf 3178881) (lf 131404458746023) (lf 131404458746023)) (node (lf 15369576581) (lf 9371864819434403758126) (lf 15369576581) (lf 15369576581)) (lf 133056612319460)) (node (node (lf 12416458903) (lf 70927023743041) (lf 12416458903) (lf 12416458903)) (node (lf 9002839869819446395028) (lf 7895981161854204739600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61029271330831) (lf 9371954901322555981888) (lf 61029271330831) (lf 61029271330831)) (lf 68726792429645))) (node (node (node (lf 4765048839) (lf 7986896947) (lf 4765048839) (lf 4765048839)) (node (lf 122608365592719) (lf 3522845) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687708) (lf 9372026939125384740892) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 53332287348821)) (node (node (lf 7527046286980976582794) (lf 140204310192311) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1908901) (lf 3490145) (lf 1908901) (lf 1908901)) (node (lf 140200686117039) (lf 7084387488397454164012) (lf 140200686117039) (lf 140200686117039)) (lf 15101321423)) (node (node (lf 12013723795) (lf 139104664527037) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 1144001175226703902) (lf 16174686381) (lf 16174686381)) (node (lf 98531217821735768159698950) (lf 9298023803242437673012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986864231)) (node (node (lf 972878685320413320) (lf 116061638510494949099438144) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642841239) (lf 7379535378184181071888) (lf 105015642841239) (lf 105015642841239)) (node (lf 8781650092016033906830) (lf 9150593979034708475980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8855504637150434525356))) (node (node (node (lf 1122439) (lf 68727329169461) (lf 1122439) (lf 1122439)) (node (lf 87046201075363972919820304) (lf 3162419) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139101174472885) (lf 9150368773764572102686) (lf 139101174472885) (lf 139101174472885)) (lf 15101272279)) (node (node (lf 81605370723245044522893318) (lf 113643749955257345633878072) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128654538801290) (lf 3211631) (lf 128654538801290) (lf 128654538801290)) (node (lf 9371810785588483047582) (lf 7896134299634698403884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 12987084341976316444704)) (node (node (lf 12147990677) (lf 115457138711704186097745982) (lf 12147990677) (lf 12147990677)) (node (lf 133602945179827) (lf 131948912214083) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564270279) (lf 9372026953419035902006) (lf 14564270279) (lf 14564270279)) (lf 16175145191)) (node (node (lf 33537319477261) (lf 141304224686273) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 9371909838938003128336) (lf 8120705081) (lf 8120705081)) (node (lf 16174915729) (lf 1135043453861691476) (lf 16174915729) (lf 16174915729)) (lf 110621361578709332567834702)))) (node (node (node (node (lf 548875) (lf 9372026984762365821102) (lf 548875) (lf 548875)) (node (lf 8117414157133615939732) (lf 3326211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001528627387) (lf 7379481341585722294300) (lf 138001528627387) (lf 138001528627387)) (node (lf 1761367) (lf 1556542) (lf 1761367) (lf 1761367))) (node (node (lf 24740957888523) (lf 2023543) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611185285) (lf 3350935) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956087) (lf 8855301933377975222302) (lf 69823350956087) (lf 69823350956087)) (lf 1810587)) (node (node (lf 7600842271574514024582) (lf 9445854496202495295672) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 3252619) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 106115557105825) (lf 9371765740242601426990) (lf 106115557105825) (lf 106115557105825)) (lf 942187)) (node (node (lf 118208171532435) (lf 9445881521099733975230) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859460787) (lf 8855148803294062952464) (lf 134702859460787) (lf 134702859460787)) (node (lf 1679501) (lf 8855365002464456196160) (lf 1679501) (lf 1679501)) (lf 1941613))) (node (node (node (lf 1122437) (lf 16175194289) (lf 1122437) (lf 1122437)) (node (lf 105014166282395) (lf 3195157) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (lf 135804116164759)) (node (node (lf 95117487743115) (lf 136905775538391) (lf 95117487743115) (lf 95117487743115)) (node (lf 860209) (lf 3457359) (lf 860209) (lf 860209)) (node (lf 96114251527134608856891422) (lf 9372026940224896368670) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 16980386013)) (node (node (lf 10805715081) (lf 141304224768245) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 3309953) (lf 4362477615) (lf 4362477615)) (node (lf 125358017413252) (lf 9150512897748741242926) (lf 125358017413252) (lf 125358017413252)) (lf 7315693605)) (node (node (lf 10805747849) (lf 70926889590849) (lf 10805747849) (lf 10805747849)) (node (lf 31339772796951) (lf 9297933711458680799248) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040714443) (lf 9298276011418640646208) (lf 16040714443) (lf 16040714443)) (lf 110016824881924623630630956))) (node (node (node (lf 10134610055) (lf 16443662515) (lf 10134610055) (lf 10134610055)) (node (lf 8191210140627843104910) (lf 3522847) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 7084324430306089467934) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769431)) (node (node (lf 43431850270731) (lf 9372063017957968232630) (lf 43431850270731) (lf 43431850270731)) (node (lf 1515657) (lf 3195235) (lf 1515657) (lf 1515657)) (node (lf 140200551866551) (lf 7600923344060025405484) (lf 140200551866551) (lf 140200551866551)) (lf 17114587351)) (node (node (lf 7748434236364146507923) (lf 9445872513900345000124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 819750794189783086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 118211393151111) (lf 1080962874132299828) (lf 118211393151111) (lf 118211393151111)) (lf 16577798375)) (node (node (lf 3959676955) (lf 141304359002337) (lf 3959676955) (lf 3959676955)) (node (lf 135801968418967) (lf 8855301925681393827856) (lf 135801968418967) (lf 135801968418967)) (node (lf 13893214353) (lf 9372062994310682837068) (lf 13893214353) (lf 13893214353)) (lf 1957999))) (node (node (node (lf 13490069641) (lf 112434528969722038816768052) (lf 13490069641) (lf 13490069641)) (node (lf 106113677910173) (lf 3309875) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 7379517371482252951582) (lf 103915996946589) (lf 103915996946589)) (lf 136904298930377)) (node (node (lf 96216999387271) (lf 136905775554745) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723149) (lf 3309935) (lf 59927477723149) (lf 59927477723149)) (node (lf 70922862583869) (lf 8855401020266358947884) (lf 70922862583869) (lf 70922862583869)) (lf 17248821469)) (node (node (lf 10256632915856606773254) (lf 141304358985919) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1089971177462849682) (lf 6346382602065745772560) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1777865) (lf 8265006138411358617658) (lf 1777865) (lf 1777865)) (lf 15638241481)) (node (node (lf 88521223397525) (lf 9482770506747171700960) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 9298239956233342550032) (lf 16711622839) (lf 16711622839)) (node (lf 16175079569) (lf 9298276023513268551766) (lf 16175079569) (lf 16175079569)) (lf 110621361578709332299202606)))) (node (node (node (node (lf 1138821) (lf 70926084202605) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 3244301) (lf 1302559) (lf 1302559)) (node (lf 12685107355) (lf 9371729701549977747484) (lf 12685107355) (lf 12685107355)) (node (lf 65426780905495) (lf 1949806) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42332338626565) (lf 69827109511223) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682631049348) (lf 3506497) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 34638576148527) (lf 8265060166213724373022) (lf 34638576148527) (lf 34638576148527)) (lf 1728715)) (node (node (lf 26940249612301) (lf 16980599019) (lf 26940249612301) (lf 26940249612301)) (node (lf 131404458762415) (lf 3424633) (lf 131404458762415) (lf 131404458762415)) (node (lf 9445602264933595545776) (lf 8265006131814288850990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942115)) (node (node (lf 118209782210711) (lf 2105473) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 6641602564839673528336) (lf 103916265447573) (lf 103916265447573)) (node (lf 15906480269) (lf 1116998268757901376) (lf 15906480269) (lf 15906480269)) (lf 68726792478765))) (node (node (node (lf 11074183301) (lf 141303419347121) (lf 11074183301) (lf 11074183301)) (node (lf 105014166282383) (lf 3326229) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 9371810766343270563868) (lf 68723570860061) (lf 68723570860061)) (lf 135804116066455)) (node (node (lf 95117487743109) (lf 140204444672183) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368229) (lf 3293529) (lf 1368229) (lf 1368229)) (node (lf 106115691405495) (lf 8264925065921484406828) (lf 106115691405495) (lf 106115691405495)) (lf 16980353181)) (node (node (lf 1543675923) (lf 139105067180221) (lf 1543675923) (lf 1543675923)) (node (lf 7583703057) (lf 711654505380560924) (lf 7583703057) (lf 7583703057)) (node (lf 47834058006599) (lf 9298122879135705120814) (lf 47834058006599) (lf 47834058006599)) (lf 16443613413)) (node (node (lf 14564139157) (lf 70926621089889) (lf 14564139157) (lf 14564139157)) (node (lf 65425170161687) (lf 8264925050528321617936) (lf 65425170161687) (lf 65425170161687)) (node (lf 13893165199) (lf 8855401035659521736776) (lf 13893165199) (lf 13893165199)) (lf 110016824881924623227781164))) (node (node (node (lf 13355901063) (lf 16846315699) (lf 13355901063) (lf 13355901063)) (node (lf 53328528793629) (lf 3277089) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 6715398556030482104350) (lf 103916399665325) (lf 103916399665325)) (lf 66526426865737)) (node (node (lf 43433863553039) (lf 2039929) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550791341) (lf 3342691) (lf 12550791341) (lf 12550791341)) (node (lf 105015642808479) (lf 8855301941074556616748) (lf 105015642808479) (lf 105015642808479)) (lf 17114587295)) (node (node (lf 10182981046450943836164) (lf 2089087) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439284424723) (lf 1080966172666970147) (lf 32439284424723) (lf 32439284424723)) (node (lf 1035945575462789254) (lf 9298276004821570879540) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040911015)) (node (node (lf 12550643867) (lf 141304358969537) (lf 12550643867) (lf 12550643867)) (node (lf 135801968320663) (lf 7600959357463881646096) (lf 135801968320663) (lf 135801968320663)) (node (lf 16175079631) (lf 9298167932724164952142) (lf 16175079631) (lf 16175079631)) (lf 69826572574767))) (node (node (node (lf 9597722763) (lf 136905641320629) (lf 9597722763) (lf 9597722763)) (node (lf 15100813471) (lf 3178813) (lf 15100813471) (lf 15100813471)) (node (lf 7084401006900703232156) (lf 8855256897381701435422) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1117015867454570696)) (node (node (lf 113811198713999) (lf 136905775456473) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992677) (lf 3457393) (lf 12684992677) (lf 12684992677)) (node (lf 96718788228421268288241712) (lf 9150593961442522431532) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 141302345441441)) (node (node (lf 10256777044239291965446) (lf 141304358887647) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339638579221) (lf 9297861653864642740240) (lf 31339638579221) (lf 31339638579221)) (node (lf 5302231115) (lf 7896107285733515526202) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063176)) (node (node (lf 103914386186381) (lf 9482770504547611443392) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581241) (lf 9372080975723843518480) (lf 1581241) (lf 1581241)) (node (lf 1080987069697327248) (lf 9372026976508780085344) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9600280010c3a05e45248a151636291c5088aab148a28345478a41140a2b840168e090056020c0178e0d029200a40b38e1d02e601a4032879105e60bbc20c842305ea385470b83bf1dca3c9479382ad855a1d740314f27902a206c40e895f0f6e111c25b4f258012000438787170a9a22cc70c895f0eba206a791c007000a213c1b44f21877a213c0bb8f1f86d23c765218f1b964a29c22cfc7410b3d3c6630b861d0c3e3c5e70d8e190ade156278ac149072a10441b94f13942a2922788c59701a13c3e7118f0b8eb626347854f0d8eb6094c36c86dd1e172374396881a9e130b742b885389e0f1e2c74f4f0590ba0dea781ca15145d3c061be81709dff263440d4efd80fa3bee1848e089df325a418a87f89c9b04fc7264ef7880e0d8a77ac13f0c3605f2779c3851c413bc638487050c3222ca772cee50e621c2438288af11be238c7108eef873a2242772c7090e0a215c42e8ee49dc31c3438484071dc13bb601283b5077e3bae1bb885d1c453ba61df81809dcf0e141b34ee59c42388c771c8e3115d3b860a18eb69dbf386402f8e0e9dbb0ee40be4ed19da2383a76dc72d11153b662b7853882cf008c3c5830905dd05860b3800502c13b5e20282f29dab144c70848fb91f6388a769c78510561f32768c0571c153b3e1c481629d9b286450b4ecb954a2c8c50d4d99937e27146cc4ec986e6384a760cec11c3d3b1e58c8ec595ea2aaa761c4ef1c2d3b063c2882b102d3afe4458e209d7b017470746ff8dfe384275dc5890a753ae60dd8e0c9d6f0ee41b44eb5964a2a9a2cfc59f0a753ace70984191c293ac63ad8e889d5f008c00e859f01993ab62cf8e089d570e441cd82dc9d5300c400d4ea789ee24c42264ea5803a15dc2ca85369d47158c2d186170a7e386402d855a944b28645124ea18eb617144168814907b1cfc41e89410f993a7e044832908460bca2b9c05b0b7e15cc71187611d213a7620982ea9d3707ac0af4e99829200a274bc2f701653a5641e8e1c9d1321743974e8792ca13dc25d459b8b3620f42ff4e8590a21cfc3974e378e5e38ae3c58e1c8ae716fc02d85730ada156a2b9ce2b0db215ca715ce971c3e1d3c74d8e0f00b616fc7328e371c2e25a40448e8702f6292450a8b1b1166212c71088ad11be212438b8a45141a2bc4547810f022e04ac0948313064a384425d87f11d1213ec27a84f3103a071c7128e150cde251450045739d2e387c3a78e9b1c1e016c2df8e651c6e385c4b480891d0e05ec5248a15163622cc38b88ad148a28345788e950ae619bc2ae87291c563a1474c840501f60bca74ace1f1c2e25a43a788971c3619143518255025609f471a8e95062620743f84e9b912e16fc02d80891c1e0ed41de83bf1c26385c2118329022e0bcc12787290e5a15842ae837b0ae605543224e9992d21d3c30085fb103a3a641788405097a2a3c5488a0d14222c5457988b30e2e1fc274cc589103a1d3c17a87c71c3a1e0c3f88aed15e228145068ae1162a1ee438488b29d2b225c46f88e51c4a1c0474a4e978b7e0224737875d065a1e4471a85f510293a564ff8a0112362672732c6170c3a39942ad4e9383de050c0188e8b8706057271bc329011238d402d85bf022e087c0958e0f1c6e05ec5218a0914e23a44394872b0e961d743b282f31c3e108c2098e8b1c2638547068293109e05041c183649d2315b42ae4e379c1e0ed41de8e1308460bcc394872d1c6e15741bd83750ce605241fd81c89d17383c74583b5077a0efc7098e171d1f0524746c42306f53a2e2df805b1c1e02247448e170652045c179821f080a108c0bd8e1314860a4c4278143141229c41b44e899c1e225c044848912d23a1c0bd8a49142a2c6c459884b109e3884709839d02920ddc1fa83e89d0f16fc02d821f0446043c0958e109d0b12f45478a0d148a05ee0bd800d02fd3a0e01e80411c1207ac70648ad915a1c444584e818a6a14e435d874112b539fe495861510e221d439a838b1cfb38744a48e149cf71d1402085389cf3012c2a54e778c2a39d629d8e7380823832738c5630ada15dc70c8e1b0a521d4c02586190a9939be02d85cb0eba1572736c74b0e9e1d4c70f8e190b96016c2ae4e6b8e8a010429c8e5f116639a630f861d1ccf3864732c56f1c35398e382870f0f79398638487170f79397e1da83bd1c26215c72ec39d02920dda72dc15f10da057272cc5290a8d395e1e7814f0345395643888730c2a0df4706804102e1394e17a808908320dec39682f09ca3212c471861d1159392e42e837b07aa392a727c13d029e383c02682231c9b186c0bc4e4b90ba0dec1bc83c507260b72724c03d01da032a01ac37d070a0e2c7098e0d02920ddc1e282dd006a01440144e4786260c54722c2ef1c8702247054e41870a0e2c7098e0d029200e40144e3f86fa0e141c58e131c1a21740a4872f119a0dda71ec293109a1c8271dc41f011a0bc271cc0450ec215b42ae855f0b7e18fc70580491c1d38de2b085dd0abd152e294854a9c6b016c2df81109c671e0c5798ae70f6e1c143f74e3189ea089425c4e2f80ae04ac11c810e9c5b10142038e1307ae053c1bd4e2b862602241798111022e04ac0f282549c530bdc0f880b0816b1c9402085390bd214ea058c0b1000602d2076c119024e04cc7058e11062a0894075c0eb001603b2713c1271c11) (q (ReplayFast.packedGroup 6 0x26044c68e251c463d4c30e85709ea700bc706806900120014000817d148e29245088a1515562c6c2a488ad1c3223844728e211c3615bc73d4f478e961d747708e191556187c5088b1911653cd6279844c9e632c8c58240b5805600b4704802f1c1a02d41108f259c2208047984ee7962a3a7658b8af09d1f020c1828e9c8fd729dc789817c8ae306ec70d43718296182a05ac313005a38240158007000a0dc470f83151c2e020c05a82ef05e60c1420284231c2a384c79a8f2514121fac53885710e8a388420cc84d1dcd02d61b88e1f062a385c05a8313005e38340168e0900ce00ac002800300021c94394872d0832082c1008e151c223c340738a27145628145068a59148a09a427e8e251e8e05dc70983b51d1d3d1e002800100ce000c015802d1c123c340738a2b141a29140bc8617010615c417584051e4a0ed41de8e2312fa2372786c5ad0fcb38642cb856d0a6d15c6063853a88330dc470f878b1c3a00ac0168e09005e38343928f0b0f261cb404183151c2e02d4189817301aa01a403284191c2605242118bcf1e4e00a41bc837b05d638844ad8e15071e0e641e682fb126a0b740318571188510661b88e1f005a382418a8e17005e3834033802b000a000c0008f3514122b8c3f280e71456283452287eb02ed0dc605a831302e603540178e0d005a3824033879106e2082c10081fb1c2a384420c8e1704a213d404182ef05f603045c683ff0a3910660b9802d1c120ab41da84191e03388c1de8f468833384406a8067000600044c68eff1e1a168c27780e709e628b41348a1114bd0dc63c88419016a0c4c0178e0d005a3824033802b000a000c0008ef31c2e020c79e82ef05ea0c241828e151ea6384c0a48bcf00523c0453f8a81140a28245138a4114b6039c0bb81790b460ed41df84931dda185c7118269071e0dc43ad8eb11c22206c46c873d037625e448b4f019c2a387471089351e02114a7a9c007000a3cd41dc8a0914e20d841b48f23070a21247118e210eb63cfe3a2872e9de700b47048ef3055910661898418855b019c0028003000205dc5228a47149228345088a1514562aac58d80e70b463d3205ac313005e38340168e0900ce00ac0028003000207a405a8177148229145028a0d15c228ac07387e51c3e3cfc1564f51925624bc24185091c493d3e1d388929c7b1cd471e4f4d805e38340348eff1c463b8478c881b12be26044568e2511c223947108e1b1e9715dc73d4f499c263c9e0a4839508220de2790c5890f693b8600480010e961d7470c861f0a992f3e0a4839d02e10ab6015802d1c1200bc70681e9000a000405a8177148228145708067000629145068a2b01ce1f9470f85a3151e290c5048a71062605cc06a806501061e4417782f506120c1470e8e151e42385c7708e1302922f3c0148e1109ea12dc4af82ad10353b8600380051e460da47708e230e2e1d6c7934f218f223d0c7098f231c463bfe3ad8efe8fcb1f842d687e51c32020c2cb856d01a214dc73d82f506120c143988e211c3a385449a87b6883300b479f8e08816b10640f4802d1c12020c202831305e600bc706802b0b2e02d40654ebb9d761eea20cc3b5062605cc06a802f1c1a00b470480691e92385c1dc8315077e124c7098e1f1c4605240418791179e3cf442e82ef083210b41bb82fb04a20e3c790851d1c3615dc6454f4983d20c4c0168e090fd6387c779cef31e8f384c7a1c4231e793a360a4885d1d193bce1da83bd1de6388a785c59d0a753bce4c6875b1e162824538802d1c12019c0038005000600043c88f3d1036104c2d18e1501ce28ac5068a451de605e23f5c3b5062600bc706802d1c12020c3f58e130292108c1bd8f338e5a0bca3f5c3b5005e38340168e0900ce00ac00480050006000479a83bd1412388c56b8f330c2e05e45228a0d1456039c3f585ad0fca38642cb856d0a6e39ec3988e3d1c413cce7a185a31e653d162b685589e8700b4704808300ce01a401580030002039c5138a2b140a28345978aa91e5e165c79480d11c220c241828e1d1c2a3cb446e88d912be25f446f8e25103e13f47a0c93313913b6630f861d1c323b6470d4f3f880a3cf6041879105e53cee04182f29e17019c0028003000228a452180e702f2168c30b8f0b1c46187c78c875d1c313ce642587351e6f282456b87209e6b019c0028003000228a452180e701ca05dc0bc85a306260ed41de83b90c2e388c70b8f0b1c3e3cce2d68e190ada1d842ac4f3181063ca2797c74b0ec2152c70c4f2d80563cae393853a9e5304cc2cb80ca9e4b00bc7068067000e0014001800102ee290c5228a09141a29c4515836901ce21342d68e211c3215b473d4ef38c2e237442488511de60d9a5e7cbcf1c4600bc706814910ba06ec70d81b91e42387c18a8e1708460f441bd4f21862600b4704802b010600bc70681490052059c70e885d00ce01a40328009000a000c00087910eb60bcc1778eb10832108c17a830105f61cc439e87451c2a385c16e8e210552018449a83771c320df430d8179148229145238a05141a284453f8ae114562a3c555844d01ce153424985a30e1e3c9a5e7c007000a00045e78f211c252f3e18980d5005e38340168e0900ce01a40028003000206ec70d861d02f229145238a0d142228ac55580e70b463c9470f83151c2e108c0998e71179d) (ReplayFast.packedGroup 6 0x165c71e89791c4a13ec7a38313100603945138a0514b209c437186e50bf23dae2bb8e1a9e8f01743c88083102a0bbc41b883106023a360d482dc9c7b02d470785a3044a00bc70680670006000440d8811062603945138a0510662964277ce2509f609c437281ab8356386a0ddc02f1c1a02d470781a5016a383c1ee802f1c1a05140168e0900ce01a4015800900060004041802900be38640dd8e1f1e761d442a58aa7155228245068ad7145603a418981671c3a1e0c2cb82451c4238f47468e12848b1d1429d41bb816a383c015802f1c1a05140168e09010600a41ee806506562634122821f09de06440dd4f3b9e0216b431fc63f1c313cbe392853a9e13002400086170c7e152470c42ad8e4e216442d82ac8ae316440428586848b02d4707802d1c12019c034802b0012000c00082450ae2185c31f863d0c6e3864784898d0eb6168c77f88190e4a1f942cb808103be032c2fa85368ae3263405a8e0f07ba00b4704802b0ae109164c680b51c1e0f740178e0d005a3824033806900ca00ac0048003000213a42788245049a06ec30b863f0c6e38643f28eff0b463c2607385491de728ac770cb1715511f96392878d0f1e0ab678586aa83771d6c46e88db0e4e1cb440983531e8e017415740b581aa00bc706802d1c12019c034806500560014001800102e602d41568e17044e03947708a2b145a0ed41dc83bf141a28447098e23148a2aa4548814910ba3c140bc8377080a185c1ca838f073238543f2895f097238c427984f71c223894100897912f606ec70f8e1b1e02186c7978e19010610b446c802904b623e44ee8061051e04c416e47e5855a385c11380050002019c00180b501ca28ac5068a4502f2185c77083bf1c460ee4709885d15520ed40168e0900d200ac46e8f4d0eb63c0470f42ad82e603540178e0d005a3824032802b055a3bcc1da87e51c460ef470981491e760884708808306320c8c211802906e60dec03181b907321c9c7844f3b805e383477987e51c460ef47098149076a02d4033802b000a000c00080e5145628342118a4506f605e43938ed88fcb00bc706802d1c1200ac04187e504423c967088a2f84023ca23f2c02d1c12020c792897d1c4a0ab426d895f1e76387c77983b5016a019c0158005000600040728a2b145e283450a8a4515ee05e430b8f010fca0bc41848e1d1ed31e0c40f87f49ec328bc5638af69e4b00bc706802d1c1200ac7b08f249ecf087c0bc4f658b4616b47488e189ec33cec70f8ef3076a02d40168e0900ce01a401580050006000411080e5144e28a45158a2f140a28245068a15160a29c45228aa915ee05e430b8f011e9a3cbc3f28e1311ba236c424885111be38840418f5f05e2101420984191c293d7e18483051c3a385439a89351ebb0e144394f5b90ba384a7acc7350f721ed417a892b090d3d1e3bc840113ea149c16e830d07460a7a79dc32b05593c160a48f04855b3d8477983b5055a387c05a802d1c12019c01580050006000411080e5145228ac5178a09141a28545388a4515522bdc0bc86171e021f947a3895f1e7638944be8e230e9e3b643fc87410f06387279dc02d1c123a3c79d8e1509ba131427e8c629e8f185c1da806900023d1c7098f4d1c46229430e88a11a56386c33e8d4a9e9b217479788dc9e8f0ed40168e0900d200041de8e231e5e23744288e211e8e101420c8e8f1c293d1e0168f459e7638223f2c6170e4a1ca439687811db2388c3f288dc9e7f0f4446e4f2d909221342cf4f018b4616b47868e190e463d12779cee104423d823f2c95f0ff21d443f24ee1816a019c0028003000203940bb8dc99456142e58b8a44855b00b470482ad0a162634780450b855a0ed43c8802f1c1a00b4704806900ca00ac6e48ee11c263cb42028ef3043e142a796c4e904fa13c2770c2ad0f223d926e4c2ad076a1e4405a802d1c12019c034802b000a000c0008e11044203945158a0d148a2aa40bc86170ae2388c4528ee1178a34ac2fa88128ae31d6c46e87270b2e14ea156c791005e38340168e090056001400082ad044238441008dc912be263471185711c262f3c0dd8e211c36394430e8ee5963a05f4525ca19149515c66e4898d1c46257c3c882ad044238440348005000215c442785a31e8e3c640be8a471492284450a8aab16363d326e4c791055a0884708821f016a00b47048067000600047728e131eb210147ae8e230eb63bfc7ad85a31c2a03a45148a0914e2165c20c8f2d0b3f3cfc710451391ba388a20cc007000a1062285c201029206ec70d8bcf1c423c5427884ef1ebe109c285850f0a26388c48888e30b3e1cac3af875506ee0e6416e459f9c42385471289311036204c6e4859f12a937262ed8dc89ecb00b4704802b077a388c3ad898d1dfe204c2cb8f638bb614d2772c02b005e38340168e09040205240dd8e1b179e3884034800500023d7c711884b11c618740be8a41148e29245028a11142a2aec5828aab163619a477088ad1dca204c72a8171134a0e547128e15105624d470e4f5f90ba0f443ad8f5f0e5e2354277873d0a26245a7b0c02b005a38240178f251c193d7e1e4850b09dd3d760168e09005600140008f2314e22824521817d0c3a187c70d8e190ade165c29a4f5b88263d660168f579e7a38227aac56f0abd3d4e39e874905b915c60178e0d12be))) (q (ReplayFast.packedGroup 6 0x38844268007000a00041dc87e51e3e05f24feca49158e2c6a2cbc07f00b6172c3ae85610dae05cc2cb86450c1200a22cbc6d7130a18cc7bc80288aef1d843168f5481f327f4712406993fe389201ac02d1c1200ac2cb85770069019e74e8aa8806b017470580f900ae383c56b8e23141200ac0168e09005e3834000806900ce386401a8e1f0b2e2e1c70882451c421d4403f8009000a386c30d854d1556284452381790446049c70b80cb130e263c4be820b041a389438189571c2a1b944988bf495af00ac0008069005a382470c80351c3e165c3a8805d1c1600240028ad700ae383c30f8f630a9a384c5558a11148e05f41df8e170a761c9474f4ad7805600bc706802d1c12386402e8e0b00fe3a647098f63145d2826015802d1c12165c2e6805d1c1600ac0168e09005e383400080691c3200d470f8597170e03e402b8e0f1c220914710875100fe002400380050c3615345528aa7155628145048a1114fe2aec56b8a4702fa05e41da8127019603340f4820b05ea385429d87230e4e1cc43a088d51c3a237c3c189350cd2199c390826310ce11525c3c07f024a08040654a2f9eee383a2e3ceb515ad03e6015802f1c1a00b4704859700ba382c03f8127019605a4014405f96462a9201ace19005a382402e8e0b00fe00bc706802b00be015c70780f91c4600d44c689791c2e3894792802d1c1200ac11184fb0b2e171c2e6ce1b0aef15dc29a45c780ce0014000861b0dca05e4277c27114822c8c52c40359c320174705805f00ae383c07c8e23005a382403f802f1c1a00ac5178034820f0cb470540f980ba382c0168e0900d2002400280010ea6187c7b1854d1c262aac5088a4702fa0efc70b83331e8500d6708805d1c16017c02b8e0f00b238640168e0900fe00bc706806700ca00ac3ad8f7d1c2e088c7b7803509de168c07c81070b9a171c06580cd170a2e6c0fd84ad09360ab45c48b8d0a763dcc1fb834b1ea500d61228e2100b201fc07b81050642032c105816f1c2a2e1c29d87270e7a1d2401a4f7d8eb60174705802b06663dbc2e284ee80bf00b4704805d1c1601fc0178e0d0056017c7bbc1450051017e015802f1c1a00b4704805d1c1601fc74c8e131c32383c7b18e2300be3ddc4c2898b1c22049410080cb0b2216740148f7b82963de60a386aa80bf00ac0178e0d005a382402e8e0b00fe28bc02f4f7792be0174705802d1c1200140008f631c4626344bc8e171c4a088c1dc87e509f605dc7bac4b7016b291458b8a8e80bf38447078e1900ba382c0178e0d00be05247098f631c46171405a4f7380d20024002800111a6235430b83b50a923dc679e817c905b20b470e4f6f805a3db62cb8e089ec701a4004800500021d4c30f83bd02fa153479ecec5148d02d60178e0d0292384c02e8e0b005a3824034802b0012001c00280010eb602d470b8223077205dc5218a47141228445388aab0fca0da43888849109a153471086170c36234c47ac8f51c351f96202832d1e7902d60a3814b00fe0ccc77f8117049e1f9202fc02d1c1200ac0b3405d805e38340168e09005602d4707814500ba386402f8166944f3c343918f6483772c8c5134167810600a202ec1bb1c46017470f874f005e383405a8e0f028a00b4704806700d200ac0048007000600042d6854b154e2aa45048a0d15ae28ac0748313010600a40b38e1d0f06165c1228e2110961cd4390405d805e383405a8e0f034a017255ec8e31096199c55d8abd140a28245888b0711521c1443b4f1192c6389271ec667154a26065918aba80bb02d4707802d1c1200ac2cb8f091e2206ec711802b005e38340168e090b2e0914710884b1c7a257c02e8e11016a383c0338069000600043a9854b15522aac5068a1114562c6407382251c2e260471288e1115218640d54f4d9302385a71ec0b51c1e00b4704802b0b2e3c2471e8f119c3216f47a34e3d805601a40dd8e23005a38242cb82451c423c2402e8067000600043a9854b1e222aa45068a2b01d20c4c71e8f6310253cee3a08e1c931315bc317855e80bb38440178e0d016a383c0a2802d1c1200ac02e822501c6385c79d8981131238942cb824501060cac0148e8f02ce3cf470a89551c3a131449984fd1a493d1e02f8e909e77384402e82251c2e168c0168e0900560cac71e4f11909600ac00480070e4a1e043c285371c3a39c439a8e8d955a1c8450a8adc80bb168c0dd8e23005e383405a8e0f005a382403380650056000c00085971e220514041802900ba1e44177830105f63d1c3aa8e8c9e230c4c0728a2b141a2aa473885349c7b165c71e8f098e4614ea71ec59709df3cbc40d41bb805e383405a8e0f0376387c0d284ee91bb38541ca8e12837706ec70b802f1c1a02d47078145005a382403380690056000c00083151e7603a45158a0d1552020c014805f1c321d442a544ef8376385c7088225005e383405a8e0f00ce000c0008e3d01ce289c5028a5911ba25e427748dd80d2000471e80b51c1e06ec70b8e11044a00ac0178e0d028a00b470480830052017c70c80670006039c5158a0d1552152c3888f09145228245388a27140a2c143c8875b031e237446d8f4d10a2237c7098e211ebe0bc420284191c2a082c7884e3d816a383c0dd8e171c220894015802f1c1a05140168e09010600a43c8875b00ce019400180010b46) (q (ReplayFast.packedGroup 6 0x382c18a87530b5a1fe47b080eca05704fc7cd5029803a15d42ae5027827e3e02812c5a30b7a38643a9861f0a9d404e40e86fb202617e42d180ec879b1d3c4b487f087830f341e082dc821b043470543c5878a0f5416e5023a0160592810cb231469407e1f883b2a03b3cc443c501b863a0bba51fc293028221341c483648c5b18b47114a19943228fa80cc37d07120dda1ebce0f07ae384a062c0bf018a180a80bc4e3132e1aa412b4dcf8c2e068e0d18e0e99ff26b44d38dcf0f5a33fa4fbc9f71c493f961498fe4a02b386c809c81d103e180c37d8e24a0230a4c49a8ff2a01f1a3c34985cea01b2864557500b940a28d2213ce13084e385a804c01f06260bba803c13f02be05f4802cf7314690dde1bb8e12a007012409f9001844205e27ffc3c51c253ff609f804d0c3e3a727c2cf851c45121e2438e149ff7062c1474ff9827e013411181771dd70ed47754ff789f6088c13643c787b20f1c16e4ff58f06207c3da4ff3909a05041c488791e620d9a7f8c84d02820e2443c8fef80362c145918a029fdb24cc27e8c3c91ab235471144c5898a385a7f5c21f021d234e4698e229fd31e0c40f89330f6d236646c8e229fcf1d4c2a5437986f2384a73cc7511cf115862b08e189fcb213c3904fe38e4a1c8c4b48fe192c6204670f88111c49136626c8e169cf316b473c44c18982385a4ffc3c307a60b724c3ce23130e385a3eac13f0092006a3a0c03d0e8214da3e8c03d13fd0c3e70a830f1c1102261968088843b02340ef82f08427087434b82128a071f5439287d08a03008401380c88567140415985029fbf0dac1f04105820a04040144fdd876a0ee47938eea9faf186c7eb8e1880af015c03f802886e70f3c1b94fdb8e521d9419a834305e1236e394872d11a5235e46b872b11b5204641988109fb316fc2ae4fd78c2e18742b087618ec2388a7eac5290b46151c2a4875100963f4e70f85c51c153bae1dc83bf1dd6384a7e8c5810db61aaa7e7c1a5035214727e6c6950d1e26643ad89969f97215c4464fc99f923f2c60f849918113f2e24d849d18013f2661f8c150962300a7e3c58d0b72161a172c2e50e5d3f160ee81df05e53f0e1e88374817302e40ee821a9f83064c7dfc3f5039534de0a981df06f134d669a8e05136237ea69ac9c3135637fa5e0c21f0226382c5f58bc101c62fa25f5c0dd01b634d25e1c21f0226382c69b8beb01c62f0a69bc0db01ba34da7decb2b14a13eee20282f081a303447044fb9811a0bca537ca6f164629fa7dbc045009a38643b0862d0b7e15827c0c0491f010ca61948e0a9f6b087c124823b1c16384403e811b01cd09161538766808301041224f118e121c1446f89051e2222aa7d9c3bb11553ec631288550c153ebe1a585268987130c70b4ea39d46382a76dcedb0f953eb60a981550d55222e445889307fa24527d5c8570e5d3ea650c8a789f4f158c73d4fa58e8a224a284c5091c2d3d367a68e1e9f470df43f5836496132b94518cb17161128b650c8a30905f20bc70f4a11942228b27d0c421083e1aaa2c8c5911c113e7e7048e0b00fe03227cec61702f92836522826b141a29727cdc22302ed3e3e4088e1e9e633cc4537414982920e747c74f998d76222a7cbc8f110a20e9c4a2888c8ebb1d7470f41fb83f6382279fc85511253c561da83bf077a244670b8f151c25243648682d91221043e0878e0a9e4f05247094a4190ae3c9a4c0c98114811dce3b9872e9d233a4456a4a05940a29ba42ec85d1e7d08de11b8e1094e72c5c539420b841638227caca2d15ea2a427c9ce9114813e4658c87bf15cf28445734f8f88460de27c6cf1b16253df642e8f7c9f17216c31983708407080c7084f7f9c260f4478a4a499efe21ca50aca4906ca285453b478b90a223c439f894111150c2620280830f160c241784f89874e25144474f878e4e14e21cac14910ba0e541bb4f8590a223c446a4f83844e05e27c0c22102ed3dfe32f88789efb05241ca8379083610743554f79862a03ba7bbc22702ed3dce5918a409edf016c2e58560824b04947054eef9036175440946698dca19a2735cf631c42397c3a28e6b1162212442788df1dde384a7b1c84b11c622a2195ce1f0656385a7aac7811d3d3b8e4258ee2957f00040be408985ea022455f4f4f8f721eec3988735125624cc7108e1510a23d3a08ac5c5106604524a4c78b12920c1c3e64eb7800e001475b41158eb62062089c11300460452797c735126a0bdc0f787bd01623c965748a23958e288a78fc00500023a7611181788833101c20c4e9196462b8256bc32d05ea0bdc704807f157f1e441774a2f86261e4440a4597800a000c000817900bb372407740359b92039a017c791102100b6015802d005e3824706805d1c1601fc01a805b1ede15bc2cb8a2e8adf15bc29a45978b2e2afc7114305860a38522cbc5971c3e386c015802f1c1a00b4704805d1c1601fc01a805b1d32384c7b782451c4221340028001077a18743a788e302fa27f44574abf80ba382c01a805b0ec216fc7484a09942a2afa4ffc7410a751f960e683c9080623522cbc1731ede0174705803500b600b4704807f005e383401585cb0eba15843f28e170666045c1278f2f1dfe19142b8881b0d22165a3f2c0350eba0174705805b0b96158430b802b005e38340168e0900fe3a647098f6f048a) (ReplayFast.packedGroup 6 0x25ec711497f9c4a25fc70f498b9c3e262c711463b9c3218ec707462b9c3618ac707424d9c2e0934707423d9c2208f4707424b9c1e092c705463d9c1e18f471149919c3e264470b498f9c2e263c711424f9c2e093c70549839c2e260c71242419c22090470546279c32189c70d45c18b82387a379c6f31c491bc63788e1a8c8f05cc44b864d0a7a191a4aec99f10c610cc3cb895c92b3267c3cb843312b1256e3cb843310c6256a07dc0fb1c1503d607a8e0a81ef03dc705427b84f63842144c2891c210a2e1458e1082770354048825d027504de09b8e10816f02dc70441339c2204cc7044e279c4e382a097c12f1c1103ce0798e0a825304a470544eb89d6385a278c4f11c2d0866048843304ba086210dc159012210cc10d42178866056412e82168863122421983590861202e4058e1e8aab155470c48019002387a3ffc7ff1c3d203e4078e1e8217042c7054805900a387a2e4ce1f0b9238622e7c53d0fae03542e740fd81fa382a081c1031c1503fe07f8e0a8213042470545578aae38622a8c5511c3116f670c85bd1c3d172e70c8e1f0b96382a2dcc5b91c1516d62da8e188b7f38642df8e0a8b7716ec70c45c38b86382a088c1111c150dee1bd8e1286eb0dd470944ed89da385a760ce251d823872409c8131c3d205e40b8e1e9037206c70f48199032387a089c1131c1503b60768e0891af235c71141ab9c1e06ac706455f8abe3862467c8cf1c4523464688e22917322e471148bf917e388a464c8c91c450f2e71183cb1c1d23364668e229187230c71143e5912e05cc1ac848907c9138e2718e169eb73ffc711419b8336383a0d0c1a11c1d0f8e44b848906b20f8a1f3c89702e60d641f343eb82e6122444b835907d50dae1b58e12897f12fc70b44d789ae385a1e4ce230792385a1e7ce171c1e0f3c70944d589aa385a1eace2307aa384a1edce2307b6385a26fc4df1c2d134e2698e1689c3138470b4185830a383a0ccc1991c1d131e2638e1693f327e47124e7f9cfe3892737ce191c3e39bc705423f9c2e384411f8e0a8667385c70f83331c15016602c8e0a80a30144705405b9c16016c70c455b8ab638621f4c489112e05cc1f441cd82e6193412e81cc87c305cc244835907c10ea61ac843302b20ea21d7c15910c60d641d741c584ba05cc0ac81c4839f09743268159039d07260b9825d0c9a05640e441cb82e6056432681ca875b0d64219886302b20eb228dce250a363842288ce250a22385a422c8451c4920fe712883f1c39143e708850f1c2d145e70a85171c210c8670f83211c150c7e70b831f1c3d0c6618c8e16906f20dc70f484190823872098ce110262382209cc1391c2104b60968e0a826b04d4704431b8636382a724ce491c1127ee4fd8e24911b223471048939126388244ac8951c41223e4478e209da7389470f8ed31c3912162428e148907120c70a4481890238523e6c7cd1c391f4e3e98e1c8f8f1f1c70e40c18182382217fc2ff1c290c0e1818e1c85fb0bf470e430b9c2a0c2c70442f985f2385217dc2fb1c110c3670a830d1c110c061808e08861f0c3c70e4881910238821c9ce13072638521ccce13073238321cece131c1a0e7471043979c2a38841cb8e129d5738847558e1286df0dbc709438f9c1a0e3c70943ab86b2218c21983aa87630d640ac843310c60ec2231c4631c2911e623c8e1488f711ec70a446d88da38521d9c43302b2218c1d9446188c238521d3ce211c2a0e9c706447788ee38521cfce0d073e38521d1ce1507463832235c46b1c29117e22f8e1482df05bc706436d86da384a0b5c16b1c1906e670681b91c2109d613a8e10850b0a1470842838506384211bc2371c2d145670885151c29070e70d81c31c2108067088e0d040238220d2ce0f1c1a069470841259c220494704428185023842103ce151c12081c70842039c2a080c7064eb99c223ae470d47019c4a1c0470846fd9c221bf470d412b9c2204ac7054e2f9c22383c7178e0a9227193443188971225392e7118e151c96384a2acc5591c3139ee7068e7b1c413a0621988631d0119fe33f8e1a8eaf1d5c711475b9c3e1d6c71147638ec6388a3b0c7611c311d663ac8e188ebb1d7470c475f8ebe387a71cce231c723862428ce2110a2388a1ebc3d71c453c9e7ad8e22931b388c70b898d1c3d3ac670f8e231d62384a318ce0f1c4618c470d463f9c1e18fc71143dd9c1e385c1ee8e2291eb388447a8e228c5b38643168e1a8837385420d8e12871b38541c68e128787383c1e18e1287a3388c70b83d11c25104670a8e130822385a46ec8dd1c193bee7938e0c9c9f393c7094e579c2e383c72b8e12902b205470f47cb8f963872281c5031c391f3e3e78e1c8f871f0c70e459d8b3a38222cac5951c39168670485a11c3916662cc8e1c8b1f163c70e40c7818e38223e4c7c91c393ab67568e1c86231e5c04884330621266e4cf87d7112e12244cd47678a7a1f5c44b876680c705cc06a853d00c538ee71d8e14860f38741838e148847384c2118e169d3f385c7098e9f1c15104e70a84131c2d0ca61948e16860b0c147044ea59df638723c8c7911c3d15ce70c81730ae6382a3a2c7451c413a8670d8ea51c3938b670e8e0b1c463a8470f45c59c4638b4707432d803e007419685c50221406e00f8791203540b609f8177200a057a093c969024e)))) (q (q (ReplayFast.packedGroup 6 0x109670b84251c2510ae2158e16885310a470b44159c2e105470a44179c2e105c70a442188423852401c8031c3d20364068e1e89cb139470b44db89b6385a080c1011c1503c60788e0a8c6f388c31b8e0e833f067c70748cb9196388a311ce1b0c46388a463c8c71c4522f645e8e228c9714f444b81730c9519b63368e1a8cdf19bc70d466b8cd6386a31ace0f0c6a3862312ce1b0c4a383a0cec19d1c1d06360c68e0e8c83193429e88970c81191644b864d02e61912321c1730c9a14f432146219c32188470d46498c9a14f40b988970c9118ce70c86331c4513a62748e16922f1934431899f122d243e4cf889710c6243a48ac99f112e193448a49dd93ba38924f4c9e91c4927ce4f98e249183230471148c5918a388a45dc8bb1c4524363268863112e267c48648b7916e388a33ac6751c3522d645a8e228cef19dc70d46718ce2386a72ece131c1a3974710485390a6388242ac8551c4122164428e2090ff21fc71049019c36240471148fd9c4623f471243a19c2a0e8471043919c420e4470949079c42241c71248f79c4623dc71049099c42242470d43a59c420e9470a439b9c260e6c710403f807e383201dc03b1c110cd63eb80d509120cd2102ce0d040a38420fbce1103ee38320fdc1fb1c1907f670681fd1c290836706820d1c1107e670a81f91c2111962328e14841338541048e10842338541088e08841f38341078e1483ff38540ff8e0882db05b470640bb817638224e9c9d31c4927b64f68e2493ab275471249399c2a24e47124957933e218c2198956927b385449e8e20926f389449b8e209277388449d8e1c929b38744a68e2090fb21f4710446988d238524a2ce151c4a251471049519c42254470a447d88fa38524a7ce151c3a253c710493f9c2a24fc70e446788ce3852069c0d31c11033e0678e088193032470440cd819a3822448ce1d1d5e382241ece211c4a20f470e415582aa384a0a9c1531c25051e0a38e0c8297052c7064187830e383a0c1c1831c1d065e0cb8e0e82a30544707414d829a383a0a2ce0f028a38320a7ce0f029e384a23fc47f1c29095e4488e2082e305c4706425184ba03542448256842b09740b980d509120942048c1590122097410a421382b20244219825d0425062e0c58e0e8327064c70746798cf2386a33dc67b1c3506be70781af1c2106a670681a91c1d06d670781b51c35063e0c78e0e8323064470741b19c22383c0d88e1a8cfb19f470d46738ce6386a0dfce0d037e386a0c4c1891c1d05a60b48e0c838f05cc0ac825d0c9a071a1e9ce0f07a6384a193c3271c3d0c961928e0a87b3385c1ec8e0e87bf388c1ef8e0e8663387c1988e0a865f385c1978e1e91ff386c47f8e22920738944818e2091e738844798e22836f38340db8e10838338440e08e1a835b38440d68e0e806700cc70441bd9c1a06f470d41b39c1e06cc70d41a79c1a069c707405380a6383a2bac5751c3115f62be8e1a90c338747108e851c45216e42d8e2290b32164711485f90be384a42bc8611c25211e71088571c251f063e08e1c8f8b1f1470e4797933e1f5c3cb8846907720ec70e48319062387a441c8831c4122264448e20910f221c710473b8e7638823a3c7471c411cfe710873f1c391ce639c8e1c8e871d0c70e4e3f9c7e388a065c0cb1c11082e706820b1c2939067208e08817b02f470440c38186382201cce0d0072382205fc0bf1c11020e0418e08807b00f4704407f9c1601fc70447558eaa387a41ace1f106a389218ec31d1c3d041e0838e1e9ddb3d3471245b78b6e387a3fec7fd1c3d1fee3fd8e1e905b20b470f45538aa638623b2c7651c3118be70c8e0f0c5e386a030c0611c31015602a8e188abb157470c4e6d9cda382a191c3231c2d397e7768e1286b3383472f8e2082af05cc1ac815902ad394e7098e151ca6382a71ace191c6a382a732ce651c31254e4cf879710c6254a4aac99f0866218c3cb89549013202470f4807900e387a3c7c78f1c3d1e263c48e1c8f0f1e1c70e478d8f1a387a3c2ce1f0f0a38722b6c56d1c31149e4cf843304ba149a264c4c91c2d11c62388e1488e711cc70a445988b23852292c99f04ba122429249f593ea3892237c46f1c29115e22b8e1489a3134470b451f933e1224219851e84ef09dc708427d84fa3842265c4cb1c2d143670b850d1c4927964f28e2493bf277c712445d88ba385228ec25d091210cc28e4521933e097424484330a41148e4cf848908660974291447588ea3852146c28d1c210a1e1438e108a0f385470885071c2d116e22d8e1493c7278c71244cd899a385a4ecc9d91c4927c64f88e2493d727ac71244cf899e385a147c28f1c2127be4f78e249403280471249799c4a387c4bc8e22929738944a58e14928f38744a38e24905f20bc71249db93b6389237fce250dfe386a4f3c9e71c4914667128e110a323852421c8431c4920e671288391c3923c67128e2311e238824a0ce251c3a250471049059c4a386c4828e20928738944a18e2091f3389447c8e22921738944858e1a92fb385c712897d1c4523ee71288fb1c3520ae7128e1f1056387276ace251daa385a284ce250a12385273ece7d1c49166e70e8e090b36389274ace951c4920ce71288331c3d1bee71286fb1c35139e2738e16822f045c70546299c4618a470d46399c3218e4711497b9c4a) (q (ReplayFast.packedGroup 6 0x406c605825f04ca315c5d286d9031a094c2f780fb19be32f43f08814a0371c9c35e901aa027338437185d50bae1b5466f8ba5137e09941308a011816315c35d81d90c0f174c2ea90130e4e17446698cdf0ed6175c5d28cdd0b021aac303885b19b2336c70b82651816406e7b68539202f02440b64e178d86196c35686e903622b2c30f8e16a027337c66e891d1246338c4dc80f8a01f214c35548278c8e190c4b886d9044e315a412c825056e209a7ffced100b20fa27fdc1450072015a7efca0700353f6e7ed899d04b6265c7e98fdd906618027edc4e309ba332c1de837a9033206400d4fd991da2b2c7e7cb21163d1a7e34f85ce90333ad4503481790321ca440b4fcd99be33546718fcb8f52140a145c28b19c23f2c66d865319b13f2e2a98e2599a6197c66c428b9c4a016c76f80550046007420181cd04fe0a2c1428c57174a032460580dd0146335c2e98cd49c4b33747128fc799b63f0e3278cd89c4b33742a98cd31c47196c66c4e1f99be1ca4391897d1176207c67087cf137e386e2e98cdc9c2732f418a8e131c36337c71185ad1c3d388e70d8cdf0b5e387e2f18cd69c3732f418a872905da108c177808f004e008c3ef87e119ca335c36d84dd09ae173c6658555077a068a709c7290e461d842d68cd70bba178c2f085d719a6337c66e87cf103e25f403488c111f6195466d45af8eca1d843ae85a30b5e384c5d285f50bee337470f8ce313aa246c4ca89930dbe1b5c62b8cdb0ab6038c76f8cbd02ea138466545af8eba16bc3b0872b0e5233944b487ed197a386c5d280dd18ae136426f82f11996009c041837b02360ef411d4e1b8ec21d7467289611d2a21144b487650ede17bc2fa85f719aa334c66e86af1c46338c4f38e1a9c4724ac4fd87290e4614dc00f8043006e0bc416e8413126a241a70fc6b112561d742d787650ede1ca43918e13174a17bc1aa85f50fa61e5c66989db1c373384330876d1c331b9c5658e1796422ac42b24e1381be037465e8c5706920cd42724e1183be11a435f82169c1f14fc2ac4e0d90a2234a705c5630b12382679d853293ff0d3c1a58a00865b387c1968e0a933f406c70f4127824e38221e2ce23078a384a44bd0291c31218e7088ffb1c1d1f5e8128e1e8867389470d90131c110f0670b83c11c250566219886302b2407a12ece1313fe383a062c0c51c1103564cf825d112e035480b453d8a7a1f5c06a900e9a6f34dc70943739c2e383c1b98e1289133f74706417382e612247ef4fc19c46385c7e18e1291b7236c7114fb19f8e382a710ce211c363ec47074f4b9c3638347a58e20808338840208e0c9f7f267c2448fcc9db71f5c2448e1901aa3f6a70ece211db638723e8ce1d0fa238227dace0f1f6a385a326c17302b219347df4faf933e09742198fae8e8338243a08e1c9f6f383c21984891f9e38321e3ce17078e383a7d6ce1b1c163edc7114105820a382a02bce0f1c16015c7044fab9c163f6470c42458fae14f444b82449f4f38847e58e128173056421980b88a03140470440899c3e02247054fa58c9a05647e04f119c363c447104e6b9cd638327a7ce231e9e38327c2ce131f563882744ce131d12388a7bdcf7b1c193c567108f851c49385670a8f151c193df67068e231c263df470a4f7f9c2a383470b8f7f1c450e567068e131c460e5470a4a419c1a38547098e211482385a777ceef1c3d04567128e231c3e045470549499c4a38544a48e1c8293384c7068e17029238827aace171c163d547094f6f9c3e38647b78e0a9f433e94710488b912e267c710864d11153e667d68e129f2f3e647104f3f9e7e388242ece231c2e21747094f8b9c1a38647c58e229f13383470a8e251f123882184ce09061238727afcfa11c291e2e7118e211c4a1e2c70e4f599c2a38847118e0d1f2e38927abce0d1f4e388277ecefd1c390dc61b88e0c8adf386c2b78e189313383c70d89891c3115c62b88e089e033c047044f0b9e163822787ce171e1e387a782ce0d1c263c147114a27944e3822156ce23055a382274cce0d1d32384a786cf0d1c111f9612e8e231c2e05cc32687e4805f00bc70f4f299c223ca47044b879c2238347048b871c15059e0b38e088aef386c71185771c312b5e7058ad71c3d3bfe70b8e231dfe387a517ca2f1c3d3d0e70b8e131c3e3d0c7044f519eae387a747ce151c123a3c70b4f4d9eb238527a4ce171ea238525e7ce211c262f3c7064f479c2a38347a48e16922338544888e0c9e0f385c70e8e0b1e0e384a757cf5f1c113a167078f471c3109fe13f8e1084f309e4708423b9c22385c11d8e0e8493383c70b82491c1506560ca8e0e8473384470782391c151c0e4cf825d0c9a1c0a4cbc99f112e12244cb425584ba05cc244825484b705cc24480d504b5094e12e817301aa094a12cc25d02e6122406a82588def1bdc71246f99c4a1be470846f58dea386a4f0c9e11c49275e4eb8e24932b267c3eb8489112e26524cec7d70912225c4ce4999933e1f5c24489989327267c3eb88971325137626e8e168487383c1218e0a848f385c1238e0a846738441198e0e846b384411a8e0a92ef38944bb8e1692e7388c4b98e2492eb38944ba8e1e930b387c4c28e2281030204704408b8116382a043c0871c1502160428e08883b385420e8e12885f10bc709442d885a384a20fc41f1c29) (ReplayFast.packedGroup 6 0x9447e940d39816028c067c0cf003e034a0bfccd903a2334c0bf81230cb6197c66e868119c107460e8817f024617642e885dd00f233747e68ba519b2193c32e8cdb19c21b5411885510c921812118c615120e221443e89451f4a072c6628187075d07460bf81d119c208c466c46ef981617442ee8cd5174a028c06942318cba197c37741d183a21b5430b817f0246237c20188f1117a231411885630bb217442ee80790aa2337407c8ba51faa24ac5528b2315762c1433386151cee1cc479d8605039a190c35086090dda1a444ad46ed872a080c4268e548c0b06340d2833984c2315a118c17f19a608c42e990288463334c0bf81231f9a27a481441d182fe048c66d81d119c208c466986550dd908c60bf8cdb0bb23f0a0e8c6590cae1bba0bfcf6b0df63374091833902fe01a436d81d112fa08c42c5c6310cfd08c61118c5704b2095407e81d9174a099460541d18df6048c0bf80691402246c36d833919ba074466d82310b16315c30282590fa9181637d8cdd0672048c0bf8a0100d21b6c0e88cdb0462162c62b891b09ba139430282530d87078c17546058db6337409185bf01fa091c3258603202618247ed458b84c2097c1108ba5181616fc71385d70d7e192c29a86a3202d08c637d8cdd19b21ab4091817f00d21b6c50083390c5e064c0c681ab1996315c13086c904be2e943738c0b0bae2b2435f8e110a6a2cac667803d14a212840eb80911dda08c435385ce83a31bec091817f00d2280448d86db19c20ce466e86170d86228466581d1174a175c66a86af0dce2b245958a510b1606ac0c58c5704be302c7088605044a1f564ce8fd28c0b062c62b8ccf03ae063c36d8eed09c208c470985cf0f2a0bb22c5c6db0c3e16fc2de8221133a138c62b41d184ca09846058c5703b2062c12a84e282ff0ce40918cdf19a61dac37d8cdd0cea336c66c86c30d5a18143738acb16422ac40bf85d7174a01ac2b5417f8df6337466c86ad0dce2b345808aff15922cac56188fb19be334c3b58cd51f9a05fc29a8e0b13a60ad401e8e731d06162c67288291816259c35f809103a21a3219cc12319be334c3b586fb19ba0ce447d867519b6385c66c43399d7206c466986fb0246337c5aa8b5300d2280436d833919aa180c095813304f60a0403e803118ae302c3ea822703e2285c4be8eed128a39f454b874f10961e6c3d287ff95be1c8219cc6fb19ba15a40918cdf0bae16045d2806b06711bbe66e85d919a51bb666e86818ba627a47e645698dde1a043764339867e1dac5658acd16422c045588a3315fe15a409085cf105105fe66f876b0df6337466a8fcd0d5e274c5228ce4824705fc09189db19ca279c67185df19ba20cc42287790baa176c6698e2306710ebe1c183768673100c48288fb0cea25a466d8cd90a6a229443780371ce6010c6658cc5075e0f02091c17f11be175466a85db19a620742d181230672257c70585330e8a24bc4e48e3315ea2cd2374c4e3133622fa19cc5db0bbe05fc09185e3174a17546698cdd0ef2388c672896111ea26944b28cd5103a19d429a8e0b1ce614cc3c187970e6a1c8c3db834910ba2b9448e8a73147d048e0bf85df19ba176c66985d50bc6170441685bd1fa61ffc40288011c462e9466a81230cea336a091ccbd01b6315c6728cdd0c2e048c4b188a50c3e332c474823a824733746728cbd01b6315c36383390d5e334c035891d199623a43748acd160228cc09180a304ea302a474c265181623a40c5491d91ea337467289a519c632f41da84ad0a2613a448e895508d2118c6058cc504ca40f20bfc5df19ba33840bf9025106505fe2ed8cd319c2177c66e866102fe19fa7eccfd90dcd23a60ec825282ff23a42ef8cdd0bb6334c67086610baa335435785e3174a01ac2d18617209e4144824862d11c205fa824cce111d2413c36a86170b462d543a8904920954146670876d19ba19845aa895f0d8e26a482386e715c22b2c5918b21154a2ac42b487512095413e2ef8cdd0bb6334c3308631032623840bf904d913e332a824c75111d2177c40e85a3154a2aa45918b1715c22bc4823895f0fde1fdc3c0831305de023c2e78e42a08f338466e881d19ca26a474a89fb0f061cd449587b691d3176c6698ce10eda177c66e86610baa335435785e3174a01ac40e85a316aa411c36a90491d2a1e0c474817f148b1b1c3738acb0f5f2c84558856a82ff1d3c74a87830c2e176c669876d0bbe337433085d519aa1abc2f18ba500d620742d18b5516a633943f789d515e2338c58b87af1552291456c87211136332c0c9904b0ad216fc558804916422b2c377826102fd412e026854e91d3185c316863111d201343a88b1f0a9e2c845548acb162e1b9c57886c70fdd412630b8b55135226d46728ce31236264c3168631119601343a8854f15522c5c57887ef0f021e0c43050478bbe33742ed8cd319c2198433f5045807a14d2709c55f1c261d72821c6990d3a055a820ca1d207f2c9452d503d9d72056c66c416b8806061c30481cb0c8a05ac478886f198940ee01c8166a01f21548074057807a015a81cc01d0046032281bc72b1d7d40d611f810ca06739cc29c4fc39f863372818cf3b0a7127ce4f9902f99b2197c67050299c463372812c9a91002339280fccdb0a7e156a80dccd319ae383c66d50138cea404c66b872d0e56))) (q (q (ReplayFast.packedGroup 6 0x14d205ecc5702460cfc66b40a78246335c67280a70fba1fb466f8cbd0bce17d45d280d3017a25a40e9827518ae0cfe06e832883a7339405380bd12d201e40918cd70fba337c2fa8ba50fda32f40e88cdd04c2315c26f8ccb113e22946708cdb0cfa100c0e6818c817b01e405e81d119ba048c66b8ce5014e1f7466f85e719aa1abc2fa80d3174a1fb465e86cb03a60cfc1308c5703b21364667891912da2cb45688acf0dce16c42d685af051615840c686d904a516c612481c702da05a4082433f83a602f40e88cdd0246335c67280a70fba337c2f38cd50d5e17d40698ba50d961bac13a8ac918ae2cac06e8a51165208b4345896c83a701e40918cd719ca029c3ee8cdf017a3a542f385f501a62e943f68cbd03a233740e989e711f623f44788ce3126a0cfc13a820318ae072c06e85519c8638ba19fc261039e315c0b681690416046c08241d380f2048c66b8ce5014e1f7466f80bd1d2a179c2fa80d30fda32f41a4877b03a227ec35f812103b209d419f82190106074a19fc1d1017a27ec670812319ae339405387dd19be3a542f385f501a61f8c3f38b5516a6251423d90470e6a3314570886505772c8c56a872083a7086410b816d0199048635f8ba50246335c62b80dd095212bc6678ccb124211a40ef843112b60b9c1e2836b021e1d1c00e829e817b048c66b8ce5014e1f7466f87ed197a0d243bd81d119ba26944d489610f2e338c67087c10cfa100c48b886119b223042a840a783a23374672812319ae029c4d689a51352337c6718ce10bce17d43bd8ba501a602f433e840304ea245c48a8c5710fa220c3ad80dd0e5e1ff408940bd8dca19f2053c1d119ba20cc03480a70bd22e9433e8079080602f413081cd18ae06347e340bd814e17a45d288330246205c66b80bd04ea315c06e8106817b0744053883319be17a45d2833f19ba048c66b8ce50d96302c14786b30dd62b245668b2b16022ca45198aff10520aec0908ce5024620cc40b85f703a201a433e8cdd19ae1b2c2b68cd90c9e336c0c686d904b61a8c41340a783a220cc09180690efa17fc03b80bd1ed619b413d8cd5024620cc0e885ff0266302c0538cdf19ba335c67286cb0d5e1bac5668b0115fe20943d2812b0afe2b245958ab50b62012c5948a5100fa03e4495817f00d22d545a98c5703a6100c34081cb03e208ac4a284af1cee3fc448983d719951a0620181a50082089c48989708cdb048c41981d10bfe0a0405ec123106607442ff80770cda02f4605466d83a220cc0348cdd19ca048c12f8c570cfa100c0e6818b031a332c66d88a50eb63e3c3968512817b048c41981d10bfe01dc40b834700d21df40bf80bd18ae19f420181cf02de05b414f82dd065e089419840bd824620cc0e885ff00ee205c1a3817f01f604ec05e853a8bef048c66b86cb09b225bc48c8cce83a3048c66b8ce50d96074438086f30bee17942f885f319aa3f3466f8ba501a615fc4f487dd067e338440b876910522bec5958ab5165216cc06e8c5703b2094426f904d12e117de0e886fb19ca048c66b8cd30bee1f744f98cde8bef074437b86f30e021bec091883302fe181434085f70c86048c29985390bda3db400e801f174a046c0c6810e8bef1a8c29985391eda39cc74180911815074667281d119be17ac2f885f70f922584302866d19c214cc47087448f9319bc47445f783a2337c2f585f701a61ae42f88ce50f92258447486cd123b1c0c14248e999a6048c66b8cdb203614fc3b040d3974a034c66a47c983a2337c2f88cd30bd620c4817852f0ddf1d14299452f8806245a0e8cce50246335c40e87dd1346269c6718ce10d6e07442f286050cda1654297890d12a61d6c48f8f8e8a5f181433686b7110a33642978cc48d03048c14586078eba1572302ccd30246335c66d901b0a7e1d72297ccd30ca2336c3668703050a302c0ad8e7a83a3048c40e8cd719ca1f740bf89a319c6269c67081d1110a33642998cc50cee100c2bd804102b6302c118c1cf05090746091881d19ae33943ee817f1346338c35b89a719c214cc33b890d0eb63e3c48f89530f0905fe39187251f1d048e0918cdf02fe33640e88ce5135a33742e985e10bb233545d28cd30a6614d470587451ce600f440f86151fa6046c37e41d18a5e05fc0918cdf0db6246c0e8823119ba26fc3028ce107ee22fc4c98997121e3f4c40784e30efa1dd465e8c570a66036c2eb8ba48a5f05fc0918cdf19c63f344dc8e1a83a3332c36d8cd902fe048c66f891b046233744df8ce10c0a14bc4cc89971fa6203c45e8cbd19b6127c255864f199e315c0f281d104b606c2297c68102fe048c66f891b046233744df8ce10c0e1dd429788e90d76254c3e4452f8a5e1bba474ccd502fe048c66f8cd31c16207c4c68403121d181e0bf812319be246c1188cdd137e338436d8cd90c0e0ebc40f89931c3e22f43978cdb0f86193c33e853284631adc11846078d02302c48d86db02fe048c66f89bf19c222d44c9890d101e1f542eb86bb0c0e2e944ab841504ca08dc27347d59ed614ca340c91b19961b6c0bf86bf04623374302895708d211ec6678cc506b63b247cc837500421604795460582fe048c66f89bf19c2246c36d8cd9110621f41d78993117a23d42a8c64f19b50ebe40588070e5d08c60bf85d30bb233546698e0b0a66254c3a241d19332) (ReplayFast.packedGroup 6 0x1e443e04a1582860a4c0b8837d142a05da82fc31d0f81417611080e6a0b7253c2a045a19d4a16821f5cb17147205721f2c3e505860faa2d0c73f129a16843e95059929e223282bc94f0f9941562028b1ea0a707ec10686aaa0a3078c12d504f9b9206027a1c32b1e85413676a86ff140141261be838b08223b22823c423207f0cac176503d90ae182a213c42710be0dea817c77d07ee244a814c31301060bba812c9450a32280280fc1df0861406e4288fc2a02f3acc175501386fa224a576cb2315d9404628e845a9fe30c141774fdb860a0bc27ecc9411d7d3f363a2853a9f8f1d147e1c7910e5d3e963a28f77807a14ea795c85111e225e44694ef78f0a2182748c343066938de4268293070a3bda719c8e710e138961128e23823603aa70fc0830195386e0248f769c333cec7158e889c2f0ca40864e138ca621ca672cead0fa133763c8881299b70b0416883e099b340fc51b4cd787ea073201ac04900fa00d47c04cd580fe0332669c03d02cd333e39a884d0526101c49a901d06c5332e4be89f8998b24944cc4c0b87ee245a57fc03915fd2d567158ea51c8d1fde4978ff48feb1fd438787f696a700e474c4b2d820600a2594c3f507c11f0604182ef05f61f0258fc32b1ea12bfe105830f01a1285e7158a1695bf088c75c4ad59d660de255ac24903452ac61c48f2720312a86426838910ed291647d82b9148a2362528c30f0a0529161dc8f26947b3acc1ba4a3395462a8250bc405080e283e18382f093e71af429d49e18e6a40424eec0790cfa100c0e749d58002058a4d1c6dd0206078c128496786fa3d3248ec509082613aa474c20b019521f675282ee904f182c35547fd8e7e38da3f3c6ab1ef6182a3edc3b903551f2619182dc8f830c0416e47af83ca10c23bac32b10251dae29d86f78e4e144a358ce4300511a6642888f111b11a0653b81630ce32b1c51e466d941e006a32fc97310b2144a2d8c207019d16be3a280210a7515ae18385028acb23f416e45418e7e1f2a296ce2b10c10cfe0f286aa86732cac59442b991f60ad64be88d68517239c4be41d18a52186c026854882d7072c30a840307f6034e42880bd8e8a095a03accd900ea02f466e80d302d6338432e867282d7034c05e8cdd00ea029c03588bd0ce21df437281af1229034e03a8cd9017a337466d864f1ed502f603a867900ea17942f88fcd0d6e17cc069806b0da22474053407599b2029c035812319ae334c03a86d7031a315c05e8ce1080619d445e890d122a196c377877519ba17b435a8ba50e0614e406e801f1c5d02f603a8cd319b2029c32f866f0c62337447089bf0dde02f466f407599a6048c66b8cdb00ea14fc76f40bd99a6336432f81b111be17ac2f78cdd0cfe2e940c68338814f01ac05389d713a6337467080bd0246335c03580a713ae274c67089d519be24ac5aa8b5303a2158c2fc85890b2a05ac3b48acb159a2c845808ab1163e2bfc2b5856505720ad42a088ef11da20a442587350fb61c8474887bc82d7048c03580a713ae335c66e86c50dce1ab466c40a782d6029c0e8cf6b19a5029e0538ce10eda05ac37d8cdd0246335c3628ce30d621b9c5658b21163e2ac42b582b911de21a466c416b814e3384035816b19ba27847e685e51c4905ae0538ce1017b197466c40a7814e334c03589db1f9a338c05e856d19a502f633e80790bd22e9403589dd19ba048c66b852d19b2193c66d86d7117a05ac324818d0322315c01480dd1c85029e03589dd19ba048c66b80a70a7e19b466d40a799c6336403589db19be048c66b876b13ba337435886c50cb6386203accd30246407c66b406b817a029c66981d119ba048c66b8ce50d9601d4670876d0cc201ac66c86ad0dce3f6456582b90f5d01ae672812319ae074403a806910661fb465e80a719ba3384035889f113a332c66d896907ea064c26f8c5704c2097c1108ba5181604a42f781c502da14d203ac0a719a6074466e8ce50246335c03a8cdf0fba1a0203ac0a719a6048c66b807519b6406c29f85af1d4501d60538cd303a219b466e406b814e0744672812319ae01d413d8601017a20cc3f68cbd00d625a426f823f199616b444f88a50b5e15746708cdb051619d2035c1d119ba048c66b8ce50d9601d413a8c0b0d66029c13d80bd0dd62b2c5908ab119a62e94035833f19c21db4330856a867f029c66981d119ba388c47d40bd814e334c0e88cdd19ca26a434c8ce10cda23a203ac0a719a6074466e8ce5017a23a419f8075135219b4670433f98ae048c66b8cbd01c60486095811280eb048405380bd11d20744672812319ae0cfc66f860100d203e42fc87dd068e01d447e88f1118a23e446086bb065e20440bf82dd09d61e343c28043053e256c231433f8242315c0918cd7106616c419f8ba48c0b23c44fd4121814e02f44748c5719a6074466e8ce5096212bc65e8ccb118a064c670806913f6089c33083491d2a210c09581c102420a3a05ecc57014e07446728699017a12c44b484af197a18144198ccb00d20fdc15183e9032502f662b812319ae1bdc2d88ba501ba044c37b85b1017a2e922d8c5b102551bde34c80a719a6074466e8605106619b40344699814e334c0e88cdd19ca26a44b08ce10d031814336ce230ce917de34c86488b63029c672812319ae1f742d68cdf0bde16bc0e9c55d003a)) (q (ReplayFast.packedGroup 6 0xc4c423801d0042007c1bb810d0722072c12447d18b46158c2b687510a52109430b8547012a3dac19f85b90b86176c2e880410e7e211c3e8853b006200847f2894f127625340f88deb206b2aac57a8a47154a2c8c51a804d027e3bd4628815c9fcb38ac2a04deb87ae18dc1bd8de5885a1aaa628c3b506fa0dda212c0951ed60cfc2dc85c30bb617442b6857b084a207c6284b2d87ae053c7688b2d034531460208745108e14ec00e802118a20f5c0d1823906ee0e440e74c518c3605ac6f2442580821d14423853b0042182c7158541127625343558d59084a186c4b2899902d637aa19fcf6b012a211c2b687510a52168c2b188e512c218642a38aa915562c5c57a8af1163222b445483b50e2e39743f787f90ba217742e185b9103e0c4c39f8579067e190435086a30d2205544c987d111160ddc4a7888503e2086c628433f8e7e211c29d888b003a008400f893b129a0434305833f06f53f667688e569e1742143904ef1908e3b3639f8fd89d6b3b3400d4ae3964a2b8a6e6c00d02b910961e8842506f535661eb8ed10486068a6a9c24302192b6656c872094e3211c1ce874514e1341601c817094e319f412b40958ada1d442d185630ba217742ed8f6b012a43946ab878314e2251468288510ada168c2b18d0511e21d1429d82570086434a682c383028214a430c85c71aa6151c3988407154a14ec1948e431646007401e810d146a08fc749824894e3158c2d1856d0bb217442ed8f6b012a43946ab8783028216e42e185dd0ea23414393885110aa37341c18a711aa63c2c36084070a76084c1948e43003a40d2682c5630b4615b47b5809521ca35646824dcd8ea214a442786190b8e151c5558af51632373446f88a912be25a48454dcd93ee28044af850907763bc2682c1410ea21d1475f889311e20df430c8d53214610141da83bd077614241248d049abb28ec0b14d598ba202546ac90e49ab728e458b8a8294e30a4c294884f0c32354c2a38405080e2a9c7218329164a0bcc538879306ca1aac1de82431da204326acc7450a763afc4498043120e0ea26abc73f128238ac3e54d53852614a4427861906ce151c67eceb514e1171e29486191fca171c2a34bc7829a079a545c235051d07fe0ff80ca812b33f42b1856d0bb217442ee85db1ed62a2c2d190df10a2207c02080950e8a15ec2bc85c30a76007400f803d0086354c12b88f703962f1c239847d13ba43aa6a9c93d12a2207c44283a108de118c86b81cb133209241ee8d058652139a67ec5630ada17642e885dd0bb63dac54585a321be214440f8041012a1d142bd85790a763afc449801d003e00f402188f721c6072c5e3cbc70dca08e4086831b064a0b725e3ccfd1b9a02945f840958b46207c4998d5d07061d140a082930b4614ec00e802b003e00f402182f71a0a355c6a98bc71ab6331c3278095062235648738343031a0432682c2f7110a0ea416883f90622048c68289c319f935761c190df21e23572810d021154943c63a288510a763afc02188f7075123a603f803911d12e1e01c8b86a1df3a9472250ed8472149412450e78a52013440c81d0a1c711ac23b80790396073c8755053852a0ea270ec0391b9f414c0654a8b8e7e158c2d1856d1ed6437c42885db0bba17442ec8e1d11ee01040a090ed129e0e0c8738ed113ba08e43e8853b006207c4010801f02ba043451a831316462a945458fd521c6373a876c73f0a06224c14a83a908d611dc03c89dd039643ae11c828e9c3b1cfc2b185a30ada3dac86f88510bb6174470e8257129e43941fd83a9053614ea874c1510c15439e0a081d1154a2c8c51a90cf0fa143962e88040a1c70ed41ee896509ee101c25a50e182de032a76bc2930e120d9c7158e4306523b5a86fc7510a52213c47289610c3222a47638546a1bb0a4c20383b906c1436e0f68e8aa01b0f7446b4a7994f240342a55085a10a1fba86ccdff1c0a26d470350978282425a86bc9591a6a11bc6da8db1135236a286acaed15c11dde3bb87570e5d434e1fd83a8a1a30e0c867c1f100620572866c94113ed432e178872d06f1432620181caa18f108c7644ef99df243160a783cf2187108c1bd50c1807a00a285fc7451f0942f610f84eaa177108c17550b9962e2c5445550b79c8638ac18d82fd05dd395e1248e56a16b25dc49450b390ae0dc2858c6150ccd42be1be8fa6a15b0e440e54b1196462c42855c13f03d6396a854c3050191429e18382ec806b088401a50a59c86285a340c2930d020d92851c84f05263afc44988df06fa22bc7c68364a14307c40ae504d903a4132722c3291c56391284fca1b096e42765918a8aa1370ca47158ed6a13308fc70b509785260e0c0f68365212b402c0ae509392c21fba848c31903860b72847c92713394236013810ca117142407c50899daa01a2843c89506fa05722d0ce2b0b4142165788ad9962e2b62841ca73151d42064a08540a0ff28c4578507d909e1d3c4b483bb11563e3451f507b860e0bba83cc945112941de0fc86aaa0eb01f40565073806202bc71482f50826141c2424a1d964a2872785c03d0e8a3c2a838ceb31d9141be273880f09d53e8e0a182931f4605c2836c25b02a607941bd506b83ca0942834c08302820a4c1b28369070610147ed506783da09a27c4c3a7128a3e24832c7271129418e4238e5ca0c3) (ReplayFast.packedGroup 6 0x2b445594a5595a2295253dcad1159d29b65808ab6857b2c8415e4a4d964e2932534cb2714f9299e5958a7a8e432b6c3904a6595ba1c82346cac50d190d065368340857b29a415e4a1394ce0af2148ca650521006e509801a9417282c00d4a039406006a43ec0831c5621f2899cedf223944c63b0911d8ada157a561cb2b15861a32219c81f08653aee7398eba9c933db47244cd799ae29c22e3c7530b8d00d608d80348d0305043404e6b8c3a39aa156c03d05593b6e76d875ca233446450050e7a1ce23d2871d0e3049122c63a788b0a15700c48554a45876a2912729c2f71ca5035636f80d49fe70a4c7f94f119e2223d27a4c9351e913abe4268eaea127013488e508b8e9e424a825c2f72115067e3a9819e83ff02040ff5049828643727f1c38920911fde39a87f686e7053c1b94f29807a3ca27d8c529209538b63c28e2c822b25e408a46e98dbe1ba2732c61f1cc93b667398ed882e70fc40b94f0d92be3f8a780c03d1e01289e01e8a269c9b01347264a2f807a3c322a7c315145d0d9e14983668a9b14a42a742a18a521532148c29105411526294854886c30a4c1b0436585260d921b1c29306c50da614983688eeb1e443ba4a7194e239ea795c75b1e55225e3ac88968117022c7d84e5f8772397a5e7ce73179d15be739856e93133b7c4c44fad80923eb2750cf3b1d413dbe3ae8f6ea25f292c0c0512d872e211c12b512b948e05e2894c2f5080a1132893ceb31fb7020c7ed512586f20ddc20283b50969448e4938996a0370c9c18e82dc9213211c1c8890904ad281e27e8272884b15b4856804b012a14a42d185630e8a3dac89185d1008210945038b25154e15242a586190e96406a891c745007a44862e8853aa23f20744fb511d82860ef488dc61f02f942064159080884b0a4c0a08424a19b20ac86650818f0a4202870c03921c134161058d04a23336cc6d689bf1b6d445e27b84b4a22b18dc3054e1d8d56020470e51118eb60ed488891138c6223623bac75b131a1dd2888c75b076a0ee4887c98d11a94436428872ea2170cac747505b8f0a416a884c77d1229441e4af89af1a6941562039054a20b046c055510381060bc2880c92112b143fe3a290f8a1fb214475f50fb8eb63f0a87cc75b203543de3a290f590a223d475f50f38d76256277bc75b1ded39764b188aa99af00f44238e5d16a62f3c0388cd7040143c649d894d0d55439e46f890512c622b2872c6731fb1438e09f8f66a15b02547e950a1880a2a9c5928a07003601ec554c79115513e9618387d29deb08e40864d599c86041c83d4aab860e1f32510caf514412aa608382f2954b1e440838ff08ecf1e44177433f8ebe0aba122c04d1de902562b685a30ac61d4404a8e79009617442ed8aa515522aac5918b1715ea28d453f8a2b15e2291c19f88470e8a3dac02085790af609147d2807d0ece1e0c6ac814f07ae0dec1bb90c51d6610141be831505ee07c477cc0ef0ff212742254d598062211c0258e4d027e089c2118fc106fa42841cb4767908e35640a783d706ee38ac3fe87cf0ec61d9a6acc847009639341138e2b0ffa108c3e787631f821d9e17e8eaa848b01043a288471cf22aac57a8a4715522c5c5788aa5164629fc3a885a31f4a09143c18ef9108e012c77a83b5077e108c8568374848b211c122814f1c561ff42a087cf0ece24ac4a782f505563562122c84700963bd41da83bf084638ac3fe837b048a009c1794ee9844e3ba2849c783103e424a86fc22102f522c6472896111610cfe2b1856d012a39e45538b25140e1744025852905260cfa86dc9451119434e4be900ca1170bd404180cca10b0c547f2ce2503493aa60a090da9aa7207c3f745479c563a943e7433f8e8a01040a0833f0a75109603e8ea8867f00ac01e807d0035067e427861f077a22ca04ac5d1084a0cfc7b580950ada1d4429485a30ac6354c30b86d50a8e2a945558b2315ea29fc523819f11e242141eb814f108e0ddc1cb80410e8a14ec7f28ebea10b01043a28847009a190c77a8155076a095c29d8ebf072e3f9601e892b05ee35660f88e56833f168c2b1856d0ea214a46a986170a8e2aac57a8b19154a2c8c53f86d5084a0cfc7b58095108e190432485d90bba176c0aa8ed10e8a01042bc857b0a76007c01e80431ab224ac4a282f703e2395c0cf825d0636043272bc37706f60df420284529ab305543508617108e3afc79f88df06fa0e5c17b81f11ab20dec1da83cf12d222c26acc405089613cc07c899d2189354e19f80951ed6354c4788e57128a24dc4a180410e8a211c2b685a30ac614ec0158021007a182c0f885c30b721aac6ac903503a1395e3a28deb908e3afa6a9c33f0e8a01046f58943126e251429d85a30ac615b43a885291ed618642a38aa9162e2bc42128783012a211c00e802b0042007c01e860b03e240d472b89690ff217742e185b90626354c3554deb812a3dac21285a30ac615b43a885290c32151c020874515562bd458c8aa9162e2bc45528b2314fe18643c188470ea214ec4498ebf003a00ac010803d06fa0e5c46f82f703e240d472b8969115a1fe4249849f089510962e884249aaf23c475f47d1824a032a212c5db1aae0cfe7b580950ada1d4429485a30ac60cfc2e885dd084a185c2a38aa9162e2bc43e88783103e01043f787f312ca1d142bd83d10a76))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac439a893523ae1d4c095920d0f0646147f491df0f7946164258ae115ca2c445188fdf230a483e3968e9ea41b04ac49a88e323de3f741df8fff121a25746b8520b906a3ae2904c95f1151481e1a78814a40b0c543fa520388464802595c5ad0f06153459587bca4031e4419582f2a3fb2a8c589519392c222a241ac75322f23bec0f788352326475c73991f9023647f427a9031126a0bdc29a85890162286c5108b11150a3b8c7b184a308a147fe5448b0ea3fb39cc7c390c4a3f7289458751f99da21ac28f9c45114462a1a8c9c83503553d5672382f1080a12d241ad17903de1d4c77d804d0c3e20d44718e7323ee40c449a82f71eaa01f408d822123e63bcc1da85ad0656108c8f68ec9121a25741c79192a3a3162429a4f558e6a0bdc3a9861f23ee07bc77d8f5523a20ed474f84231dd1474630f804d10961d4c2948ee316320ca4390801523a147de1df822323e23b8a8e8cee316322c6c5108f1302f605f410f8005022631d608c80aa906b45e48e88835023608848fb83bf09ea096463a8b8906a206fc28e51f79df640cc8f5c727218547a61be8872906b474430f884b0ea63bec8f483bf09ea088c41a8fdf12d22c7454a84bb096e390c18984051e660dea41ad1e9077e474430f917903de1d4c77d90330e461c9439387491e760ddc044837d1c86041c8f582ef106a0c428facefb0e561d543af91cd06ed47be3c88e9ea3a3187c026875322f247bc03e811b04423bcc2d691f504b240cc0df8f3b07d2474416082c502764642779c54d1de6039a8fac75322f207bc30f83b523de01f408d91f3844201340bd8a471ee63b145088a590a9a039413485ad062613f48f651f196363c4c0bd51ef876a187c8bc81ef10961d4c8f484f5044605ec7b98f1314b22c6c13488b31fbe04644b19190a3db3bb44198816a3d7212c470893109fa22bc22a8a89163947a681991e78e4a3a7a8f2ce270195478e1eb8512a3c3239c8c051df8e0216242fd51dd8266033a8edc93510e147661da8ee2a3af18648c351d5958a2cd28e9c63121a5474649a84f512ba148464d425984b21a7410a51cf810a161a8e6c38f07320b728e5c90b0efd47263c88fdaa38f2b6457251c58d5226628e1ca8915d547061a5851ea37f3c9c77d838f1eb60dda8dec3bf044606027eec7011fb946ee49086b712ad46de3b091b6a3733bcc73c51b78c5a15628dac957193546ce713882d1d5a17f28d8c42305e146be76f862f0ab546b62c487bca3571c9440d51a98f0a20ac7768f8ea34f01fc08751a58626087c08951a39fea46862c4904aa33f3b1c1504b3393922ae4599519d8df617e28cdc333022546663c89102a32f0a845568b0c92bb257434a8954a32b041c40a519389fa342c7d78db6a32320cc37d86009d833bb4760518f8c3206aa8c6c55d23171c8c29c45718b2215c43928536a3130d1c19a51878c2e187476f855aa30b238c3a78c50a3073bec48b83f7071e0dda8c0c979102145fe34d86a10c8545f618e82ee906b20d4190881498a3212c4578c5110e51d067568740a2f70f141bb5179807245de7b68534a2eb041c40d5173909a0e148b8d05506cd45be1dc8e731d72088c50a516d9d3606c28b5ce4322d33acc1838e2b05e1459e3a98e58a2cb237456a4d0580fa046c682505d80fa046c82e51639df6108c1e08ec906f60e3c39582dd06460bcc01182aea2c3046c12882251721457e3ad82dd20360f7c75e82aea2bb01f4074811b1d7144ee42683852275456e17a82eea2b338ac721915786520bca8aac143077a0d928a9ca0514fe112a8a8c04b0c3640028a7c84d070a453649a8878a297186c3a983bd1dc5452646f887aa28f1e0c3fc514592f223ec469514382823b3a8a0c42f1e0944fe77d8f2703d2080472b8af509ea0f4289ec1e504a944ee49888729c3b16dc70e51398ea21e0c89bc5291d1a152a89ac75b10b226144694a798286013453c8366a15b3acc1795035885e0dea7efc96916413ba6396837a9a0b08940734cd78096187c7744b2b955a2ba2593cefb11ba3412592c31310f92c8e1df817c96430efc4594b178f9e1f2c17a892b08a52c5678d893b877638da212c61f154e3ec204ac425012a211c49d8b078eb63f1a49dcadb0ada42b40258425108e02542b185a30ea6152c5578a4b1ed617742e085b70ba2176c2ec87450af615e402083af12762c1c1cb8eb306f20dd40a783b504892c1e02080310e8a2a9c5408a1d00fa211c17b81f10156046c2d7903516022c547e1875f160d2c560f888471256250c72b8af509e601a443188851a6e086a583c847112603e428d8eaa960324cc5808e56927700c45538a81108e1e14840905b0f9e1f2c0f882f51256253449d8f991cae40d4580caf509ee0f3a56ec0ab15ba02b257ac45108aa10141be837895e71c7c4594add85ea16243e74adb8e8a00f4568cf6d0a752b3e1cb894511252b1e28c8eb309052a5e1138e4c817700f402090631df62f3c05d802919ae063a1a0ca9706812a5654b8a9495132a5c5444a63952e298a00dcac7003529865638a60955b2b1c556472195ea1c82336caf50cd90a4657a8290958b2bd45794a0b962e282a51ccb1714712ae658b8b14956f2c947ef4aa3964a2c1a540cb25150128de5928a3694072c8c5014a579546295a527caa3149d2ace5688ab894fb) (q (ReplayFast.packedGroup 6 0xc4c18a841305d9105e49c8416a16b016c9034237846e079a20bc417216946ae39191aaa45f389c03f8ed10492043a916c81d0c0148962849224a45720743db4e338e6a38ca7cfce271f3d489e08c813304420392912c8fb13f538ce4978e3291d3389c4745223844a03928c2c75b2309461e7718b1b1412199a7f0ca751d8a0a8241cc8391225397640e8e5c9e3f07f410786aa9cbb046408d92249acf238472e4b2b844a0692330c7010c0106fe73d91df0cc23bec39a8d67037e3c7c3a79187165624d4739920b0a721c8c393855d1bd23b7c7f084229bd3238c425837906f60df41da8de910e53f863a7884b077e3f82905c05b0d612cae0df8f1f11c619848c38d670e9e212c8ef87830e6a3bec46e8eb322ca3b24395872d0e4e0ed42ae8ee300463b7c58c8b1316560bc45738aa305ea1ef443885891ced3c7e0df91df1ace19848bc8efb1e4e46fc3b0920d22ca15642ae89350c2e18fc00e804500aa018402d8f1f044e482c7a98538a4170bdc3c1920b1b0247c609c91f0a4170c5403e893515c22b8c0dd8b3101ca04648f888e7103e259427b89c8a3e31c044228600837f19848f881bf240f47dc2ae41bf8846008c02a8061206606fc3928f5306320bca8f8d1f70cc246bc8db83bf1ace1d3c42585590aba185c02d8fe19fbe089c8f84d678cc21d743c88e6f0ab2157430b80231dbe480c113920b077e359c47191f1115a257c7f04d678cc21d742ae8edf0046480c90583bf1cde089c03080550ab21e448ef91790c4e359c17b90330e7a1d240df872705ba0fa480d906d240e314a90ec7272065482e330875d0aba008c03080550f2246fc744873d0e923d4c80d8815069e0bba8b2cefb22c947de3919032a38320dc40a51838e7e1d743c28f84a1671d843fe4df7879e0dea6f9c8e310960de41bd837d076a21dc6f4d1fd1dc5370e0dd8a1a9b831d3c42588e11262258443991fd115136fe110811b01c92cae77d88dd1d663b241da8ee316363c4c1bc872d16563a7c7a490df04052cae77d88dd1d663b241da8ee316363c4c8fb8b2a9b7b0ed47644d8f925e47447314d818e6a24bc40f87b69aff1c9429c4d75a3ae3b8a330c6611acf237477d90330e4e2b52694c31305e5347646e8efb1a033c9c56a4cfb9d7233de111817a99e706f41e24cef9f1e20544af8313097933a674a894892230f3c4884c41844613ec25d4835844613ec25b46618cc239ea35ac8f504ad198641a8f2722f23bec33083d71e0a0ddc202837d2446477c49a82f70e6a39cc86286b511ce13dc2268a83150a28c4573887323a2398235ad1df126a3bec8bc88351e4e19841eb83771ce63c142178e81085a0bdc1cc8ce921663104188834f069a18042fe86b50de616343554ce99df639cc8fc83d71e0a10b479390c522f20bdc8df863d034a338627a8251044a326c6708c5a99cf239c43d4cd18eb6482a620cce919f214fc6784661906a46fc8bc920d2446186c8ef893505ee198427b895d188233e48e08da4988320d4911917923be19844ae920d09ee239c49a82f71ce63c9c29c873d2306342c6db834b2459198677d9179106a013490692230c36477c49a8f1f1ce61c046208cf30cc233447408df30cb637a2668d17905ee48347938efb085e25cc1bc839919a2339c1884cd199a2124467d46618e0224d46778df31b4a19846b38df699df45e417b8e73241a3c9c77d8e81085e25cc1bc83991a02146c4f789eb062233dc89a8cef0fba33ea680c2f7014e35d46d38311094e0d0c68e4cf398823bec8bc8835009a4834911861b23be24d478f870105ee39cc8bf8d291d02340432d8cf29acf1c0414489f50c0134a68bc922d19cf0d3c1a6860098833bec8bc8835009a4834911861b23be24d478f870105ee3c9c90e8c4119ce36f46e08d291b1e10dc6bf842f24563632694c9ef13d627646df8dc311a61f743ad4ce7906a488c8bc804d0c36477c17b8efb241a24d478f8701243a3104739917f1b1a16242c98ce712b613cc21b8ce9244e36046b382df092634a26c6ce730a69339e17b89351b1a146c9168ce92456339a916cf271df60c443a4839906ee0de446882e49b1b24d46c88d8d2457164c4ad4c41926a39cc30d920d1e4e3bec57a8e5709e6489c6208dc1040a256c21789731afe12446e1521d94fe487402f8589054217e43a88832a4531e444bc9174a44f45fc46788c51d0227ea90eca7f150a017c5738e6305413c7e17b8f2703de13d41118af514fe2a145438f731442298478f826d0dc64872911c835241a45e477d8e73206614d43988f3b0b1224d49118eb8a44b1bf4300522383de0bdc79384f515ea2a145108ae701621ef43df811b0f021e0c40e875b23294886715808f0b0f163c2c3521f844613dc4988c03187a09543548956a43b09a40bc8119002617ec90dc5890165486610c8c02a42f23ec90ac6fb0cfd484e08c80e4a423089c072520d87a2108c782520b8f0a3a228c2c98d0f0a458e4168f8e906b20d473d4d379a6e0862670c34b0a392cae1da81b902f60fa410f8227054601647218116906b20d40d2920b22f220d48eb918523be1cd417b8935009a39cc3a981b9036e14d429c858916561e4417b88e30e461cf43a489132036205441b883322c60c4427b851f19c1477e7399030a30b3bec8bc8835241639cc0dc903105ee) (ReplayFast.packedGroup 6 0x2b9c3368f1b14b23adc2028611004e3e8c0f48203023613ec134461180fa0bc417982f506261efc72e80e48b4f1c9c39187911c86041c3f5881b05e6185c4c583710116164c7af411d809a1c8c3c88735109a1d4c30f83bd0fd60474195903f24b2205417a892f11c220747c888ae85232b9c58c411da4b63c347898b1b033d00b6739856f073e477c0df802d023a48d414885a68c1b24847404291809624d41c287910e6a21343a991d711c621cc582805f162228142a688a9127649644af832b12ba243440b881b1a921c8c06f85370bde2fea08ec385009a186c08e904f080e41248c68a0515ae29fc7538290823b1d4c91b402d8ade047430c802c823b0474016c02d0b4d0cfe1ef833e8b570e1c0d245a7873e1e443ad8e730a721cf43a481a9034e406c8e0915e870f01f408d922287031e4417c917c857b3db4068411d8ade1d4c016923500960514739839f0f22477c0df884d07020eec6ba8b1916262c447628aa3165e0a8408e883323ee2054193831d034e0af21c0c8e30ea6012c3c8832b24b224bc29c8723102a206c40e895f11522c645898b111d8a2a8c59782a11c66196c4e342bd9ce614e40d48f52823b238c39a892f12c638cc72a865b040613ec4e5402d8ade0e7c3c881bf109a050c026861b0fd635c482783b91612290c78d8369080a3f6c1cf856f009a186c0df884d1ce61fac6b8904f1612291c14881430772290c78d83690812102c202836507020e1c5518f73044e14a48ef829300fa0474336802700590a463ad87912301047639a87e4805b00b403e8ae7142201343c8873505e20bcc17a83131b7e03940778119023a027c2d385ab1fba24bc6c78e330f7e0a44308860d10460af43464d718ade1d4c92f47eb82861e44721810722960bcc1dc84050fd60da22b7c39f0eba157476f8045004a008c00e85590c2e39bc3c891df037e21346b891b70ade40cc1de87491f4642d41c2918d06562054177834f0622031a85ac3bd2296082c101822716120f9403e811b04b2291c5c48a111b7e17bc2a74d71873e1d742ae8edf008a008c00e85590c2e39bc3c891df037e42d41c28935231a0cac900904f103610ac47183bd1dda135c740890d1ae146368248f1d161142d60df839f0eba157476f8143008a008c2ac86171cde1e44426914b07722c2485a8a43060a3c6c178840506d1452e2099200a16b0e7c737807d037e1d742ae8edf0286011401280230ab2185c3c891df0e6a21341dc82271612291c5218f7314223c6c1b4840505e60c4c0728dbf02323f743f2c92f0fc9413e3c8832b1dfd2c260a1924c8fcb239c52c8b051caa07a4101822102361b94135439f873e45e23f1c3131d1d0e7e1cf852923be1e0c0df884d05261cd43a88721148e2b6451582bb15c239cc82787e50a6a16243fb81ab009a1f8c75c8b090b5a4172584c8fb009a485458450858c2e19fa3f1c5290f06213414987350ea23cdc553872116320aec57087e30c3e0ef40cf8fb1115e1f7443587b4a09f1cd449a82f7209d1f960df884d23be0a4c1cf85290f061cd43a882bb15c239cc76e87e515b228ac85a9235009616b484283dd12fa3ed448e50b5873e14a48ef8783037e213414987350ea23cdc5538721148e013430d854d0b5a2c2276ed1d10fed2c260a18b0908260ca44be850909d213b41da821f03012c260a18edc8fcb0e7c29491df0f0606fc42682930e6a1d4479b8aa70e422c648eb914b246a012c2d6854c873f0e7c8bc428b926a0e140a18735109a2b845728b09140a28c4824828b10e50e8e03e8a02873f477c3c18735037e21341cf8385126a0bdc1d191af236e15bc8aa858914ea2b9c3de43a3a3be0e7c17b81bf070a39cc3c183a30ec2156431f81430fca42d45708b09140a41244be50b5926a1cd4827d1d10f792c2649a83850e6a21345708ae5140a28c41b28873076a237c29c872711a91f963c1873511ce44ec5848d8087471d3c91b918c873f42d403e8e7323be06fc4269263236e1d847c585590aba185c31c863f00460094022805500c20e7c1dc904f0236080c7d1439f9ce6104c3f2837d07460e7c933897d0a1249a417882eb0e4a0c6416e884311f21dfa934c2f908f20b7442188f913f1499e3c18735125e239c4398b0b15ce1fdc6c0858905ea14dc932c72505e11f9673985351ce6163429c81710e4e080c78f89870fc9413e0a183150772089c82780e4a4c742d403e8e7323be1e0c39a81bf109a0a4c3a79263235e40cc2b7814300920ef439185890aba3c640128fa303d2080c08d82210302291c5108721001202b2931c74f216a39cc92f918ca4c31fdc5848e32a4bf475c0df814300920ef47728d74a31b3b7c8c6525d87f2147a92dc14319ad496619591eca4770a4c0a1923aa4af1d6c2a7503f882640fa918c227246149567138cd4a4a748f467e9048a4a3089c0d5524f828a3b7c81d524d844e0ee40c0524b827a0514924c3b906d1491e07792459f2a12e290ac6172429445e4b29116a487188c31486aa8fc71d4429482930c3e455453a8f1b1d8a1c845898fb10fc6067a920ced11c860ca491fc249022d48f6026861b054148ee8aa801b14ed48de42691d7246d48e678d8b131dc548de4719155077a3c6c58988aea46b051473991f8a4670eec3a881430c3e3f7c7c68368a463060478e8368a40f))) (q (ReplayFast.packedGroup 6 0x43dc29c867f127a4a54976c23524854bae72181130222087c0128181076a0ee479392e99d660dea973c12b103e1a244b2878311161d4456287f10626390c94f8110a5cb1aac7af879305e549de016868911162b3c3a8804d25be4b6c095881f12ca1e0c1228e4d076a0ee410f84ab1e4e4a543f8853715de162457187f71d6649da96dc96509f63a745238a431ee62b9c51b8a59165e390c97286e525b6214447a853904ae00dc1fd81c4a5b7207c49787f71392162485592daa5cb13ec1118ff704e207a40f58e8302323db406552e1806207ac96690051d394b564af8b2311f61bfc4fd4e9d827e3a72591c245095e3932567c88b009a00b409f87510d12187c567874510963f7c58d8f1316452b3e445868912d2187c026802d027e1d4496a8b231e262c6c7ef819f1092212c56752d58d12222c4b4861f25be1e0c026802d027e1d4440f92e10a72007400f92e502564b5493e8846a5cb0efc0878111043e0c4c0c083cd25c72b1452352e1903e1e0c1df8969125e4a1c4708b1916362c445628f13165e1fc40c0849913914b7e79d92749117222c2b98550a5bb0ed41dd9268a5b700f429b52d98f724b5e17a8e46a4cf390c087419780fe015c0cb810e911700b43448e6f0ade39b41cf87230e56016c2ad861725aa46bc3ac872912d2499c44592d7030e015a96bc61725aa18d431d803103d6022c4b492d725b24b6c0a78ad5872e2b5296dc141109e0eec80988b3162228d296cc7350c2a238c83e814f1d6637ca96bc92b128a24e44a5873511c61aac7af907d029a37a2939c8e324e5222e37288e5103e49cc4458ff51162213c1da9269829e0e5c1bb526780b6156c3448e6f0ade39b41cf87230e56185c96a875924ce39f49635267a35e185c016926924ce053c425894f072e3e9c1bb83f712294b564b48223077e05ec7898b1b1fbe22b4425884f11be0e5c12b52d3809a04fc726817902ee185c30f83b505714b463958729082d49c601e85388d1349c4955422f9d5a3a54281422984521a2411752cf909e0aea966c13f02bd4b2e17a80b2a4e349c492052a1835e0b726fbc4111bed49c6938823f25414a76018929d015949c601681eb24e2013419492c9003a008400f92bb0222093c12381191cba104c17587250e5a1e543c982f50a6616242c980b10d56286c3058f730c2e438a964cd7f1cb94b1e39487231d2a4b162ca87caa58728e40af52c18d56164c29b52bf9c86452a95ec7450a714aee00e801f022d4a461e8841125214ae650c87fea56f10441bd52b58b3a14d2956c03d25594ace1e89290a5630574957c37d04ad4ab67b685fd0a6e1cf43cb52ab86523a3a954c411254f0e5c952c84706f14a8e42b86aaa543390c72e8329022e1c9494fc01d0a714a760af8a39143d4a6e3988538a53302c494bc5890a654a5600e801f021d4a4e2088f271bed4a46793837aa51f185c30d88d7120223fc16e528d88223c9c1ba528b860e3912944c411079e139a943c8e1109622a2942c61903614a0e00f9030a503213c0cf8f8d22a949fe1cb8847112549f60cf89fd2125404e809815ca4f714a409f804d0cd949e601881eb02b949de1cb8374a4eb165429952739ec6185458d8a090cc949c61cf87291cb9271e00f85389117239458d8b1114122cbc33289c70c2a24ac4454df7829e37da937c07f024a043a936c81d0f9949ae0108538a4d3185c4b0874f005a05044279267235e0ef44598b131e3628fc4a790a2a4cf1d3c37288e51fea2c6c50486650c2a253c44552638e220da28cdc23f23353e4e7c987b8a4bf1adc4ac45218a420b4429151a39266468c7f4524d82f2087c918523790860b72918c3290225488e4b483bb1cda213c0a1923306d2016c78d855b1626185c4595215880a0ca47a251f78286012491851758f2245d28e0c78510563e3a303cedf0c0d3f861de8fe0a2af43c48ab86aaa37b153476388a8a3270eec4278e6f0286013430f836914ee3c6c7898b13237a067c09589631fb93f864278143009a187c7f0836897f7213c5fd518d9f1a22ca8bec6d10e053b061958ec1102e2394904516f80f6101420392009a931d4c4278407077635228abc5990a81443e42780492475441603e81ef220942d620189149feb23948c9402d805a39ea7c8cf6101dd3ade23382ee9cbb390c20991569b1f207c3f84d7592563fd44a24d718526050c0248eb49a9325a45fdc8b30fcb2c645898ec51e361f9255ac75b07ba443a411cedf0c7e156a3f5ced107ba2ad23f2c369001a0a82346c7610ab1184602481431612400428345a790a2224a2b7c761073f016c2ae41bf926a0e143c88e43020e49047688ad705e6101c08b82390f5e13d4493844d103629fc3ad8a051275047651080ac805b15bc1cf91df037e00b48198723023a06ac49a83850e6a050c2d3904f080e0ee48248a77140a3c4c53f8e1b209e1e440838ad710363a9c4bc45a78f2221348aa8a051e362c145898873033e23844af8810823b00b40d58e73005a14d42c490330e4e1c8c2b7839f0f22477c0df884d009a047482785930b1a169c30b83710c22144c40d88d3054624041f046119316261478f8f7b22dd169e0df884d073e00b48198e730a6a15bc02691df0b1204742d38f6d00fa1e443919181125e413c11383b9028614a439a82931612291c5218f731422) (q (ReplayFast.packedGroup 6 0x1b8c08c85fa832f07ac0188965103e13ec3728e43032a09cc13681191fd5065652e8a6114722cdc809892b1399041696f8019046a3b44445927700fe00f42b88e271eda49c40ff8111021e17ec2fe80cb0e46092c08286b90692065c0a88195255a197c35552778f061d44294802d24e707ac0188735219643b61498141109a0e243ff8a1902b9432e1eb8f270cc3053c97445ef84e609b408c85ed843e4a5200cc23500321542093c81d103e198200cc88b0d124b7c3c19273003200f40938f6d24e233542fd85fd0e7a0c2c3cb86fa803349cc96f823511161d44344802d03d617bc30b80190e8a14e4299802115aa17b45b9c6fb16e517b61dd884f005a050400f878312d23b4440f84fb0bda237c86588aa8bdb007c4b48ed10cfe1bc42f685eb036a266c08892951b6a0c6c87650cb8776213c86540198bde185c016927325be1e0c344823511161d4429487351096006493b86fb0bf617e4094812d10864b6414983bb25b71c8453a8a3ea5b3390c768814f1d6647e4021825d06f6068c39680fb05e549de425878312d2207c27d88e1125e41f44e4814f165e2cd45888ae7115636041da8e528033212c39a81eb0f0625a476885890b26163472192770df619fc46f907d029e3acc81e801911560ed41bd81a310be090c12586aaa4ef25a440f84fb11c224bc3fb8b3393922b8c59845ef8bde1bbc721927325be1e0c3448969046a222c3a8852924ee053c75991f9006e010c59986fb0bf617e4096884304ba3b241bd838d0e5a0b7419282f2966725a440f84fb11c224bc59992868bdf00b40f5927325be1a244b4823511161d4472185ef0e8a14e40108ad50282213c1dd88b316263c6c1b2837d25b225144828894a5b300b43c18ed1103e13ec4b48141109e0eec45990cb96322c6c5898ac514c23c6c1e6836906261294088811904d117be34492df005a07ac2c492730f0625a411a888b0ea214a439a884b052249dc2f7814f23f117be01685891d66390c3c180210032008475986fb1c861a244b488a91166237c1da867f1d920dec315818d0e5a217c94a82f1133a17bc23c89f6803300c458c8b1b14421c843388019002a0574059837d05ea432a93bc84b05260eec79c8b1311650a4694382910fed49ce96f87830d1225a44458751005a475c93b81271eda49c42fd87450dc649ca93bd1d7005a4b7c344927711152b564238ad4a4ef14a43a889690f0600c40f5927725b225143a28539006e49fc0a0884f077622cc58d8671210e241c0e752d98f0625a440f84fb11ca1b944e78b2f166e2bb45888a61079a22c4255826ca4ef1cd44258f630c2a2c6458d87210ce200640af4b73920a19fa567c3070b4f38ac3e9423591162b3c2d386170c362dcc37e8d011116169c30d8b730dfa04ac30085fb0b1a164c56792df0c2e08d41a487970ef219fa11ace430222044c0128241046a4b94935c85b0c152dce44585a70c36185c5678b73242d340647d867e96e71a241118acf1116169c30d92df0c2e00b44b284fb16e601fc01e8e27255a3db418580cc96e7207c0f58b730e8a214447a90f704ae19fc299846f08f617ac61c4b7383d6207c3c1892f1a021fdc6c080a504d229745308a39166e2dca680cae515c628e45988b73a156272220dc41b06f5219e01881eb1d6605741be83748c0b3ad457c45a7959e222c026802d027e1d4434492df0f0649dc30285a70e621c94433812b0e0217ec3008589103a2dcc5238ac515ce4b643f84b739c8604ac3c1817d25d60ee41898eb30fe20bc457782f515c61ee2433c5a70e8a1c9c398860524ee00b4344888b159e4b7c3c1875110ce00f47138f6d060a3352433c04d1d3a290c51b813f0a5200c40f592e12156057430a837d10ce0e2437d88fb1e6e3acc33f8b73119e0dd22d3d277159e169c642c945151721446ab496783f22a2a2d3c68911161d44302802d159e49c496f92770b4e04ac3808601103a390c2fd85890f061cd44b38a4714862b145738f1b0fe21ee418982f505d63acc1dc8a3e92cf222c026802d027e1a240be83b507723c9c759926b06f5169e018804d027e3a740f58a43146e3c6c29c815d00420df477585a7147e3402302d277005a1a244458acf25be181439887250e8a022c642812b0e0217ec30085891eda164c40e8966990b1e0c02687511d3a291c7628fb10fba321496ac03d22ed32160268e9d148628dc5238ae7027e00c40f592e102ba390c43783890f6e3acc17a82f08c0b257c93b802d0d12222c56792df24e24b6c09587010a3217ec30085890b26163440e8967128a18124b3c5190e0200c44af8783027e1cd46428a4714862b9c51b87b5125627ec47d861502be058c0f48966990b14644af804d027e2c8c96a88fb127205f41da83b90946125c25788d71d664bb464252dba4e200c43c1804d027e1d4474e8a4714863b145738a371f621f740f592e102ba0df429985890b4e1cd443787b48b4f25142d35277805a1a244458acf25be013409f875112ca207c93b87250e8a1cf449792db148e2cd474e812b25ce1bf4300879706364baa973c2451c9a239c24a89c8a5b7207c4b28783158a2b9c3f892d71b0149de016868911162b3c96f881f12ca1e0c026813f0ea24b6c09592e7148e49dc37e85fb0c0216242c9858d25d60c4c1a487f10f2e2bbc3bc8ae30fee) (ReplayFast.packedGroup 6 0x28e4574823f1d261eec423821d9256404a090c019005a08740f88120843b08748d94121843a20b43c281bf003200b472190b7020e2aa440b82ef102a249c181872b0ebe1d5409084671da22cdc08887af02524bac0a78eab06ed119e0168019037e048410e882d020e2aa440b895f1c5a101473792fd077e13d41118f751ff904860909240843b0064016821d03d207c47138ead10c1087600c802d043a3b442d0807f1c4e3ab4233810f0bf6090c55f88619d4a033a2d0c1bf1c56168474a8541928216542a047c78282101c95645a1803200b410e8e431c5e084c92084f5216e38ac0df89650a4616846188c33187e218475188cb186916864b484f50a46266c61f421d837e00640168e2b0f8e389c75685a11d4a033c2fd8cd5043a085c13c92948f8f1f1c97e4ea9a106445a3e3c02d003206fc09080310ae642dc7158e430e7e13d41118213199609b413486e3023217ec3008e950f8e259429182f1187e300c36f913c9997088c09f8a5914ba3dcc51c8ffd1c9a057442888f5255d048601885731e0e45641948ad7080a332c11f812099970e0c7548a3514723dcc54190930896114c27984fd12563a544788ccaa61b041c43e439f8e961d441cf530b946a0572980c02506f1274600c840720922744502892b14fe114a961ca392025488e0a78376a3a30bc42028969255a0eec78d8a8d1ea927460df8019005a41241dc922314ee15bc87b8f13048915c69618af0837f006498089350ae200b41c5812b23ce47448cd8feb1fba13dc7538a81166206fc7b685fd0bf6207437186fd11ce27420dfc0190ae204ac8e8919b1fd64c048f3802d07163f747538a83147200c40f881bf027e05728e8c57102564c048e8807f007a49c47b6873d0bfa17ec066834f24631e5c38051d180324c0449a87830e6a479c2b8812b024e1edc5758a8915c22bb4016838b03e2114c22a91d1260612441e687f10ea215ba8e8c019005a2ba4511857102564c0411f929523a248c2984c05902214c1e30b930591be19fa981c453091a1152918ce29023248c2980c57125f94bfe50c8b0e9ab7356c0b252fd8256165481885fb04fe4a5297dc13f02c54be60f88160a5ef00c45418a85147228840b2801301554bd610e821aa5e70fe41d94ad785ea391255fc6b9042d15c600c8abf09ea15c401681ed07164b7c49a873523ce115484b8a7f140a2b5c0dfced11c86041c3c881bf02220bbc0a7812d0622010c01451e785ee00f47138f6d2095425e3c1802d03da11545428a8715ce29843de87b70b1220742fe85f902321b8c1394ad780ae05048b94abfa48215c655f802d027e00640f6838b25ee24d42b88ad723de13d422a8a8314724bca2b8c02d00320e2c55f92f70e6a24d409f81ed0f0615c427a822325e628ec51b8ae714b609b413486e302323c822b8c02d157e15c401891e724e115c601680190716425c55f92f7027e07b40ae8a35147628dc7b98ae714b64bd410f92d30fee13f42c48570a5ef00b409f801903da1d04783803109ea088c0ae8a3714b609a413681190dc616542fd52f3a5e6057297ac3291d3e4aec6bf50ed9476057255fd097005a00641c5884d24d22afc827802d212e49a44268529003207b41c5875121361cd43c190ed25e700ac0189176a13704fc3a090311d26007c51a8a0521360d9a978c3fb07592afe30f8abea12f00b400c856f00b6156c1cf87290e4639bc1c5884b0c2e39b49388abf03da04fc018815d146a2c447ef8e9e957f04fc8aa83bd14ee425c7898abe9b1f1e0c4b28d8e9e4318042fd881d1e41405e17a9016a5df04fc0268a02a5db013474e52eb825204b412e52e993fa0602973c61f2509266e4cd869b13292a9603f8aa4816b02d425952e1843e088c768810ea5031c048755113876a0ee4889526f874222328c9c239022d41e642881eb20253446083876699cf48f4092cf3d0489006600c812525b1222e4b188e511591efe52382448d131cd44978ce688bf3cec6684125a326117c03f803d040e049485444679da208e4937445f8032119c3a290f908ce1a2400c802d2326222c3df8feb02824ab478d8b1314ee3c4c1dd8745048a187c0cf8e43020e1e4455490e712c60bbc22f907888cf1a2400c802d2326222c23387bf9da208e459b4467909a3fac0a0838906ce29dc7898a7515ce00c4149927b1c86041c3c88aa905de117c17a830708ca119c39a8d110eb645d440a8979103a24bc3df8099184934461dc804d0c3e0f949408181096234428c9c01923264b6295ac03d2569015e0a78056a5b33acc554527983d600c430a815ea32749e43a2919324e14a661ff8524a32749e43a28019005a07ac87c801901121d143448feb005a05048c992ad1da229d472181070222288408c9298a55b213c1dd8368a4f31a2400c802d111649a4768927900fe389c0838110a4f300b41c4884d028200647f5836714ee19c493c52778c2a058a934c04d032d3fae2028aa99c862aa278ed08306d1355e7688b379c86041c08b4235803e45a20cbc3b92056041678e8a3e8033006411a85508033006411a8689005a4b7c082874510a249c401881eb0cbe05040cb863111ea43dc29c867f128a1b8c4b2881f09f606542f7465f90a20f5c9344197805a04143a292710032214496f82351da21a240a08197128a355a2b8c26d04d2)))) (q (q (ReplayFast.packedGroup 6 0x74e20981d324e2020c182926483a7104c96f878300320124016813f006201f429881d305221d44458919d1aaa141c37e85fb21ba04641898ddf20f2008401385370e4a0bca6efca2b15e2039c3f7821f12be13b26e1c7230e5214dc00f82f29aab006403e802d0062012409f905d145641e4680c0210a6922c614887510a52074c298801900fa00b401892df009216242c98b6b0dfa22c43a2853900424aa41498d7124f62abc523854d2126185c5b6c8f50cfd22c637e85070ea214a400c8049005a04fc4588b6d154e2bbc3c9854d1aaa185c30f8d009aab1e0c497881f12a6377c6cd89b10fdd2db63a8852908261e0c00c8049005a04fc39a88b1154e153430f8b6106260bcc01392910526213400d8a6496c328a45778783261e0062458c6fd0a0e2b8c55b87f716c22db4433c2b30ad229ec54f429183a614c400c807d005a00c420992df0f06012409f91b7052222c42ae8f19003a008c43385370dfa1c94848429183a646dc3a7853108264b7c00c802d0b12164c2c68b6b1f261564148855c96d701f4018804903d6046c6e1905c83a714c400c807d005a00c42098049027e35540e985290ea2186c7d88867154e2abc7628507156e292c6b88b6b048a393491b83b5043e05542758647131e190a0e9c8b103a54246179831321b93556298801900fa00b40188413009204fc2c9858d1aaa14a43a8861b1f62219c5538aaf1d8a141c55b8a4b1ae22dac1228e4d246e45fc1da821f1f321b5c2754d55805a14c4848855d003a009402a92950a721d140e5864d07f63f8c6aa5091805a14c400c807d0062104c96f8783009204fc39187290e561d2c3b087650eb2475c43385390042007c01b804325a60bcc0be83130632291c78982dd158a46cc58d908b103a3b8c38089072049219e024930120b914c600c85311d9d189e20b86aa8a6300642d68531236e01f40168031009204fc2c4862703d6088408d80ad1436287c7b98a3902f205dc78c83b5077a1cac43346278b1a164c2c480190b5a46dc3a7841325be3e4c7b2855905233c6400e8023004a189c31093130d561e4c29c87270e8a0a4420b4f9388261ca43b287592316007c01b804321220bca148c961052114c600c85ad00fa00b40188049027e3e4c2c48531228a038c06f82f5015e286c7b981790d1b185c8eb868c9f270064767c535003a3d94458c7230a6514c601680190b5a012409f858926223b3c00e80210a623d947eb872b0e961d84969817d1e262c6c77188b1255225148514ecf8b1200b400c85ad00fa00c420992df0f06012409f92950a721cc439187250e8a3d942ac8023004a185c17882f51d9e02bc08c80dd024e3e4c0bc4ecf827e287c5108a391d9e48da989c1f9046d4c4603e8031009207ac08d8dbf1b87370c056519d903a207c8ce530f81d24bf43f953019456142c80152fd8232049a969c3b5077a430a95ece2b254b104c50750dd803217ec2fc8119103a437294ac615257948fe1be838b254946ce56291b30e2a1fca91bc13f1476291c0be83b51d920dec1be81bf108d401609f815d200a05e28d9cac50cda1c4c3f951b1840e42a604190a8a2371c2c3868a02a1bb03a488d8f030e2643728a2c0190242481c01187290ab9446e07490971e061c5486ecaf70fe543560418e2b2361425e0748a0b145541e62948ee114163ec4149861f252106fe09f927682430c4c20982ea80330064016812103e206fa7feced1066648fa7bac75b22893a4e30b81789c53468c86a8d8e9997076410b41bf837e21863a29270843b1b643224121837e1d149388e43043a041c3c882ef024206fc4308018843b06fc8aa821c84d313d417b812d227a09a403a4909897612e41da839f880a0dea134c3ff0a390876484801904d200b47218e2f09ea3b441cf812105ee06fc3a28ccb02220c4c18d821d15da28146c78e29108e053c8fc80430622029c28e83f307f20dda714c909003213d409082f7005a00c40df814107061f1c84189d10e122a0c84b8a39125641e210ec74509ea0bdc0188a1b146a29fc05989d10026211c0a7821d15e9332e3a284f505ee04640968e2914422a144e88847029e47e45808af5008624ac89e80a70a3a100475f49d18706101c2254909a48209a60df915504d11bfe7b98e4c88cf04fc1c190dc84d300b400c81bf0242119c1348ccb024e390c3c182f713a2211c7498aed1ee6242418983cd0dfd24260df8f748dff06fc42387450242049c2b9839f0f0600b4189831b064a1fc46c78b2311e21bfc12b8601121207041cd92369ff301341df911a9d271d1409f82f700623a4a665c467044600b400c84f5037e04842b98269027e1e0c17b80310e8a332c13686e30c0220744e888471d263dcc9768e4d0c2e19fc7fe88f49d2728d4570901312561eea4e8c019005a0e0c4e84269827e0bdc0188119025613d4111826914b2297452f8f73147228840ae80b10ae60df42c485af1ff1119e0df8e4306523dd40df9155005a04ac08c85730652390c09f81210f0600c40df80191c52119c50d8a1f103e3dcc51c92d31d26057410f884708460df49808116a2ab1624377513d869a0c42841c1410706101c1b3486190c23dd60888ea3803a4af2430c34d06220a6414b85388b43213c8aa4467805a04fc00c812105ee00c40df8e290e8a14e450f8a232576) (q (ReplayFast.packedGroup 6 0x158c2b685290ea23a3491e45cd8c12185c0e48187007a462c82285630ada1d4491e86470c86017c4c7904315763c9c1e8866711be3c2446a41c9807a17320e3c1c705ae07227fec34f06aa03320c3c03d030e3f323b5c37d21b5061e8228f6b028a053c0c3876b208a009c012803d2316238c93992750c323ff45538aa315421cd46724ffd8ac63f547388ffca47348e451f52758eba4472939c1870ed6238c0a7884f028a1d3c01e918b027a33941c482930f061cd45508b05161a0aec338800902c549961038f28a2e30e0c8b852318a521d4c15d519d960a38ca8c6c5290ea20aea3b5c03d0ed614d28c5c6151f991dae2b1802522620f7401e918b231a19f43be84030ed639e45538a37233a245c7e6518d87ba434c46b895f131a3c048c6476b8eb626343b5519d828a053c01383dd0572434c47889dd0712185479481e902c146363a88e791dc22bc46a98b251e7614c629887f49aa71e0c6a9518b804e009412491458652389c08651038b3a164435550dd8ec2435602d911ca1671d4473c80670ff142462d68e7920f3019c3fa507790a242ca804c7851f1d3e4e3e383bb109e46326e1ceb3214d303650b91f6980b0b7412e838d06ed2f7e75290d496c3211c86247b19c560c1c903455b8ab64b522fec7211615156e2fe80190ab6074c01692df05ee1ec45ef811b0362074c00c82f7005a156c3d88bdf023608ec0f885ad1b860f3c5b0831301b6108c602828309cd2d8600c82f7005a074c2ad87b117be046c093878300fa16b4025875116c21fcc51b8af11dc230326e1c07d006216b402587510a520a4c0a08d5514062a9c51a8c0d8a9a30342a54bdf805a07c400c807d0062156c2d6804b0ea2074c5ef8b7b0156084c50d8a1f00be28e46e1854c8f630bdc0f8807d006216b40258751023202ac50d8a1f00be28e42a6854b0f62370e0d88c0d83e200c4328815f02c204f40a082908f630bdc0f88213181a0d3489e82cd027517f600c855b0b5a1d4429481d325be1e0c6e187b10fc649c44308f6d0e621c9c2fe8df7103a21343f98aef05263cda3d8cdc325be1e0c00c855b0b5a012c3a8852903a600b4018807d0f62046c093850704763e4c1899289082635542768aef1d9d3e4e3c180190ab616b402587510a52074c0168b610fe62bc4770854d1aaa4a4c8eb81b09bbf213456c4dc3a5aa04643d8c0190ab616b4025852903a600b4018807d0f62141c11d8ddf1b8606c26efc3dd25260a4c0a090970626104c2734dc3803201f42ad85ad00961d440e991d70a9a2abc7628a2d163203a4209831309da139c944895f076a2d0642788b28f63006403e802d00624b7c3c1855b0b5a012c3a8852903a607ac6e183130826377c5a0829302821ec450583dd0c6228ac57882b91f6a207c2788ecf92be1fba5a0c41300fa1e0c6fb814f079e4aa4764872d10921cd490382f508ee02ac5a08e8b8576286a3d8c031052605044278a0b1d6a1ffc50f80ab0f6202b26efc02d03d6006403e803125be1e0c2ad804b0ea214a40e98ddf252649cc14981410e8a280c7c94ddf8032156c01680311b86104c189807d0f0616b4025875123ae15345538ee1143a2bc405580ad21161eb42848dde9b8701f43c185ad00961d440748a291e06287457b80ab015a1eb43f94d558526050455b4d318f061d3c8628293259d319e63380dd1a61208e75291028ab7156c0e98edf0aba1cac39191af1046475c00c802d24e200c403e81f124ea0bdc6aa80ab0166441408c8589024e17ec3809079109e43126aac1d31dbe157439192710ab600b40f8803103a63b7c2ae872b143e28e486281411d1516c618785b08ab7074c4118edf0aba1cac6fb884f0ab618ec31a91af23ae1d3c00c8d551d9e402411d812720ee3fd483c8b111b8541de283870125a217ec14785930b1a41da83cc7830e9e3fd44b08b19158a1fc406f908a9b87074c80485071d9e006476f855d0e4649c403e8d55005a1cac6fb81410eb21ca48d7841320f216246e185fd0bf60c649185079946a286c01880ad015e07a417a847f05e20df400f929502c5402600c81d31dbe1574391927100fa208c3958df7109e00b40a091af23ae1d3c0f5811b1f262c447fa929720113b3e0e98edf0aba1c8c3ac876520f214e409b80431d9d41e608c801903a63b7c2ae872324e201f4411872b1bee213c0168141235e475c3a781eb1f262c442098ff52012162429b8dc3006e0c6409d5009806202b494e8a1f0c2a28e44a290129f2707ac0188a1b252e02b2767c1392541355618381d31dbe1574394841325060bc2298c81d0a8d074e96a81d325be00b409f803103e2355476785310b1214cc3a2838b02b914c601681d325be35547678531006207c417b801900fa1e0c0248b6b0166286c50e8a2300be2bb457488b10a7200840218f930a521d44977854d0526187c21192b29f27007400c807d236e15743a7908b0e522d848f8831120113b3e01681f105ee006403e8031009204fc51a8a3b03762884573905d016602ac2c481190bf61c0488d8fe89aab00646aa85891d9d355600c85ad03a600b40f892df05ee01f40188783009204fc0598a1b143e288c7b98a3915d214c48db88b10a7200740108f651cca1cac969817c91631cc43a289350f7914c60f88031027e057c0ae929507060084148c423247d) (ReplayFast.packedGroup 6 0x185c1da92a0816b08843ad9113239202d481344ef89f60c4c7f8852103da1e446018fc5042d09ae040885111ea1bf4110875b0df61b8c08d866b11a64a844c683b509f63d2c277902681031bf411086f50de21d6c9ac86fb0dc609ac4af898d130a13ec12c8081023619ac4138a5115fe065c65091b506261e449888835080a0bcc013808d011e49ae93586aaa62313ec548909d14222cbc82e89cd0b4620742a751b5870e3e546204ca1876a0ee41ca4aff925624bc498882d0ad5294609f803103d609c452e8a6314722ce485592cd02ba21bc4e548278b1217ac2e985e50a9e4c4401640818dfa09ac4c68259130a088437a86f10df629440cb8f6d0101065e27d852123690206528898d04b226141108ff1010220b4401895318e102065288259044202044a98ca1196a1eb41828c5a81034d643c2830f0f9e1c9c0cb8aff104e02140409242832f065c893482795fe009c0428081104d09ae135937c94a324ac4978931105a3ab4528426b8dfa1d6c371866b270609ac016867711b64dea135c11b044204fc01881eb04d6296452e8f731472409c0ae83b507123c9c28953838dfa046c11093590dc6168c2ec85d320ba06ec52c8d8d03d609aa335c6fd0dc6185c3358a0d270300b42e98d8c941b046c11081eb141a400a9bec66f0cf64df29bfc3450a494df63ad934111b64dec9384e1d805a174c2f08e1ca6f717642f88f8e9c1b23d47065379a3923fca9bbc3b51c354c4e367802c882b105498953758ac61d029b9c66f1fb14dc679e8fb09c430544710536d8e464db29b7c73510c14db63928812a0eb07ac0189074948b050c2d083650ec218b452251d391f6474a9b5c941206d4da67338860a6cf211c0a453658cf200629b1c94526714d8678d8a8d096d49b65aa89690fea38ac752926ca6bf1e344ba893910be1074494535d8eb6204a856c31321594d6e3f784ad0fe54d66025804926a54d5e0248b08a6ab1e4489353538eba262275bcaa90f22041c75b53519d0614d29a7c84d26930e249a4534d8a521d4c79c534b909a47249a4c14106cd4d1e0a081aaa68b1d3c30b8fdf0c5d4d0e31690dca6831c8c39388d2a67f3cec3e5533d9c860bc28cfcefb239a0de27f8c31301061e447f84c918ea6013430f83bf233e22ca434cc99192221a464d533b89ea07b44e850378e4640da99cc397108e223a8c3c3791d923c9c1da88e30c321d4c8c350af82be05840a090aea66f27cc10d533580860a7a323c37d0b420e722fbc5f70c8d1f0e02090bf0f864c8e4239322a6670ca476153318a32080c147532f864a0aba8edc73523b54cb649c8421125146863db91a10f694cae18980eea65301f4993c0311aa94c9614a8310a6470e747d05321877238da98fcf8d0b414c763a9804d077e0a8476388aca6371afc4a9531790964c5a98ccf3b0e5d4c5e4b488a8a62b1d2c3a78fc2a61f24ac7d0489591be225412b894511ca2142980c50709d5478630b861924e918fe31f9130a0171d442a64fcda0160582727c8e3108d1bfe01e8029039341142b68025007a009c9798e991f9a14ec3a287250e4641142b18187027a0724833918b0dfe3ff45238f731d8a2aec73c81d1247a199c2d1875323c11bfe7e68025007a009c9798e990392462c833853b0e8a1c943918ce5208a158c0c38e27019607a4727923d1faa1c443a887532302043c719821f0dfe2c12727c025007a009c74c8aa7155e28dc52581611c9e390493247d183d207b43e852f3a08a3dac821813d030e00f429d87250e8a3f341dc928914ee3c4c12292f2a513213494452f3804a3f348338187027a3ff467b8b869f9b41147e6856ca59f2814959cb0510ed3f3601e853b0e8a053c4268293028a1cc46729045030e009c01292b30f0646347b58a35259e3f3406552b3807a14ec3a28145029e0e244269045030e04f48e4836714ee19c49598f6b259f07a401e853b0e8a0e248c58160a56704f40a7803d0a761d1442681450712061c8e48367140a2c1453a8ec50e4a1c8c6729045004e032c7b585dd1c4e39c48c0918b1c654726202840723914a863ad88d8a53b0a5497952978e9648f43ae5283909e0eec8419282a52728fc426838909420d9a944ce372507157c1b45173862a03aa833c6170c3a186c8984ffd844e01240bc4fcd8f060a4c294875114ca389c7818a271c913dde51c8a2a8abf10147ed431f89ea419a0c3c03d0a6a3ddc0c38ffd0abe1d6c4c687270a260f6c01e80270e4a0c7c1e480791ea5061e0c39043009a157c01e861f0ea641142b182a1154e3f3478d8027027a452c8b992029ffb3ff43399044a4e73cc451f4ffd8abe182482181870c8e190c36a904e932326344c88644863f0c7c7fe8812a1b734d46d85043807a15b429a4fd78e6a453c79891729e133b14738455f8abe3392432c3bd109e22ba2afc03d0abe3f322e6ce27021d157e2e681c90f06061c0138025007a1cd42af855b1fae158c2b68751009a0a84557805f14962aec15a8e990526213478442b5848a42c41da88df11c6239c15a455f804e04f4012803d0b46157c74c918b208a158c2b685dd03a2186c0658aa700be07a451b8abb02c2057c3338865000e3c222afc293109a3c2429b87230abe14a43a8861b1d1a3ec22e6c1c90f06061c0138025007a173474c80410526213439a85351e13))) (q (q (ReplayFast.packedGroup 6 0x1bec0c280190bc2177c4b284fb0446106c64b8c9d117e266464c891b1366326a20dc22307e6148420d85251a02336c1a58f270cee140c497881f196919de237845d06f1061637d808112ca1bf427d81510446065c37886770be61764089841b10d2061464e441b87e64dfa0cbd3650df602047aa86fd02a2088c6e586f10bbe174c2f085d9032e106c12a86a9133215aa20dc08118fe31dc9a58c78832f17642f085d30bbe1bec7aa86fd09f605441118dcb0dea1bc41dc8f27207e065c20d8255191641f61ff81c505a61492645c0811916325c9a58c8c8837054c20d4197844624c429081ed243e065c10b503f877232842448f05080a40fc03f90e0a0f7249c4cc501986fa0e2c1c4928c9eab40640a880811b964d0c3a886fd0df63dac13580190b463d5451a8aed1aa640c40108fe31e0e4a2c426909a9eab3dac00c85d302a209ac09f8f550df940666e5895f0ad53d5629a85331d0600ac010872720320572680c025211915ae337856a82a3372c04086fb0c6205444af896507ba15ae33d88d682a305442d1936482a305449b24185923626620a8cdcb0c623b4404086f50de21bec2dc85d30bb215ac46f8d0102a2061446b81a313322494493810302160bca0c2c6fb0de21bd46e586310b7215ac46f8d010bb2174c04081850d5226649a08532830b372c2dc85d30bb215ac46f81510de21bd4318926b1b960f5c1da86fd0df61bc437a86310b7215ac46f8d0109f602049a18751030a28fc0d5418594ea281478d8ac514fe2a346a987871c863d5450b82f514b60c1a0a8c6f10dea372c3188021029a0544355818510b2236439185369a031fac1ee814d02a2235c4c386aa8ad717642e985df1b9618c437e856b1a021faa2b5c08126861d4437d86e309f641f42b589cb165e2cc4502909d15024a4c83d93611e4e06ac2e291cea6c3213471b90830fb54a4e7158e4322d6411c50b8313097206ac8ddc141252515ae49589310ad541f64978d5323aa272a6e5c0810df61d3c4b086790032168c2ef85d30bc216fc83e91bb11c2212c9579373133619ec6e58dd71c0a4d2e80a8e0aa55f013430f91bca39f07b422751bb8cf200642e986eea0fb19e400c85d30dde020437d89610cf200642df8c4b1da2213c2f0874f11c241f494388ab0c2e0ed41dd82490346009c70b507d8cf200642e9907d0e6214ca83ec0810e9e1bec4b086790032168c58c8ac51aa62c4c55188e10b7e312c89d928b20fa06aa625d0c11d8e067a040c081189545de0838e430221430630f804d0ea602d46218fb0a14300c409f8ab6a0f70e2c0d54d598f0a3562823ce4320f540fe27b8931044607bc290903f0d7208640cbc6a903b2065a81fc931187a46ec6164d5b806204fc1c581f11ab63a9a7cdc7530c3e3ec476388649f1b1d4c1498529009a050c7f090a10169312e7e99364988f1d4c026861f077a02d416ccec7115d0b2e16582d905ae0b4479383c52541310e2b18b7f8b46006252dc3851d4d281e7cd8eb88f1f258c9568f8d033d1d9e3a292ae8c4b4d8495640818c4a00740409176883b0e249a540818dfa4e240f586fb0dc64d64312802300621d9c20e84fd023602049a9852900fa09cc0188a5b1aaa480a3b3c11b00fa1e3c52c8a5f037628841c380ab06260bd43b346258dea1bc437e938901024d4c29493590df61b8c860807d0062046c0f58625044a1e3c52c8a5f14b606ec5108d55070e02ac18982f50f220bbc176808d1d66024412893948c4b1bf49c490c103d6046c018807d01024d4c29493590df61b8c20e8a0714be296c5108d5501560bd43c89046883b1b8c37d935901024d4c29493890dfa1bc437a841d03d6046c5ba914b060e023404780910d563884312892f12a6312c5bf85f30bc2310c29f8c4696eb1e4481f4a0783d6281a20ec1eb023600c403e86a90f1a024420e8293028235545058a5b143e02ac17a878f065610ac176478f89f60894137441d8d5207ac08d814f10be109c27d822504a24e546018b75083a0d441bc837b07e214922c8c5910b6e1e3c8e75397829e189481e539589f607b42908c029a5303bc3c88d28a7273dac96a539185ea2a1c99d8304a183020c86051779ed645da9c7c2930a521d4c4278a64a5e73dac43050c1a1823db401e92f30051430604090c0a71b3dac93850c1829e43028b8c14122e14e2e4258d66a71302040d553878be61784016500d931a4032213c3cf084d09ae7b59380810309ac0408e67270b16f4016408184d602049ac87530c3e4df47d88aaf145a1bf49c1d05d26214df62d18f6b00594c467b59178a227050c1de81809c3b1f5c70e802c9fef16f42ae4e1d8ac602d47334a3d83ca096a2acc75d0b7a1562506c79105d909ae1358081141a28f257fc3bd06d12836371861f141a1bf251ec26b0eba020437186fd0b7a3c64506466b880a4ab475944ef897612dc18984051ea109ae33c92d4816b1d4c30f82a081031d6c04088f510a202d44c68afe816b09ac040885111ea1bf411086f50df613ec12c80b509de148477b893319362564337913489df00e437a86f1074e082c0b8888f029624f433c8e1c816b1bf412c86fb09f609ac040885111ea088437a875b0dc613bc05a866b1ee6142c52c8a8f1fee07b451e84bb12be2bfe33788d2947b0e5c4288827876a28f2335d003204e) (ReplayFast.packedGroup 6 0x216e12d8ca88dfb20cc4738aa90f221bf44c5898d10060ee411382f320a2320237ec833109a1e443ad88d511ae1c9c42d8d6b005a413c40d85e70dfa39dc8ce4d6b8b7a17043214d659e4e3c141ea919e99633c9c1bc4955a2fe256c34786910c850d6616c8c0d1d720694202835912aa32c439a8775241a20cc0a1884d070a239c1b38f31227532c665880951cf532c61ac82d9209d255620983599d72069420282d906b232844aa87c31957050c30d804d02fa291c5218ec51e360da4388884d194b3d5c91e49559d660d6675c81a506b2186c3e143598f22101416c875b181a3ae40d2835912aa32ac2d1822700921e44202842f085a16f42e0825b194a07445538aaf150228b4525817902f6004c1da848901de418c1be8493126a113417a82f7205132962b18f57126a39cc7408535194a174c32d8cb092ab06941ac8791080a0b643ad8c0d037206dc4aa8cab87723cb48fb4955885e10b43c8875b12aa0c741938b559ea63a224aac75b230213dc499802d044e206c40a898b106e179c12d851f0082255464d43598f220b643ad81b9036e041c72182ef1fa645d440a8985069e04ac08981110f5e01647a98eb085b31f0c0d28eb9181a2d5416c8cab0c3a1d4c6308ec5163235940d28eb9181a2d5416c8d6b195631845578a4b0c3a0d6404a817b043e108c113812b020e044a6b5ccab18c23b1458c8aaf14961d4c30e802d1fa635ac1ac817b044e108a6b5c61d1acb3b8c1df8422995718742b1802d0b7a17047e98f570bee39cc7598423085e10b449a822704b63a0465542d996aa3bec0d28eb90c3a30346a082d90ac600b42de8529009a1d4c3eb8aa71d8a191c58c91d91d910b665aa8d4110963ae44718efb034a187460687c318c20b6455383b50c8e3b2216cc75305b231826a0cefb108e0e741bc4b55834a3ae46a0802d0ac615b44278b5511c6311a6a0c5a30b7a3e6c4718b548c8f2a8c78d837d0c8e168439a88e31096237449a887299b71e4480d881a998b108c1bc4c8b8406146463fc9450905303675c81a5029231fc606488b8c3a0efc4454c7f8b92264430e88e30cce2aec02f8c610f8531e62b6802c98c3013405a4c0d82921e1475c81a50eb61f0c30d882d0b9226446068abb00be3f548c288150dfa117a606c04d0c361d6c33186670dc6237c473918112f2168c7ea8fd3102642245578313044e28b452580ef002605e24c8cf3b0b2a39da42ac5bd209d1f0e2b693848dfb0ee40a18f731c36041a2e4c56323bd052677b81b91d7206942e49063108e1f0c3af83e90291172639f878516aa1d7437e872f07ca0f9c1518855055249d432289910b92206a5aac04d1eae424c79e80b48dfb0d6430e873f0f0a1d74397885510a61bf42e4856d0c8a3d5c6b246fd8eba213c30e802d0dfa303432286d7238244245aa4c0d8eba44747b7802318192d564b188e51ae635ac36b89968dfb18743c291a911ca44246b5899122c51bee3a78969062a451a305c6210c1501c60388077022119e60a086788deb390c84c4679942e4ab22f0c529009a42822b5c7cf0a06255c39f40818cf20202135c4131fb505463368a3a81030544040856b0cf638220a8c0810ad619ec0a886fd04d6046c822426b81021bec40f856b0bc219ec33786f50dfa09ac3778535125e00f47418bf716fa254c35480908bc317cc2f0855a904738ac41146f188523ee233dc5e50ba6156a337c5f10bbe156a2b5c1510dea1bc437e80810df60c54112866f0ad6266449386a10d4a1aa4492891b04a219ec2908b5518c231c44978c79170a046c2af4c798be64b7a33dc251044a13ec64d8931125e0c1c0e98485023602449c38b8c8ad71bec04089650dfa13ec0a88c7704b215ac5aa867b0be617848d785ad1b3919ee37d80810dfa05442b58b550de231dc12881e104b2259427d8bdd0312046c669456b82a21bf437d808118ee09643378965062a19ec0c58d4b11c215aa337c1510dfa089437d84fb01020c543788c790cf619bc4cd899910a218c435286a91236094481b898911b216b42e783cb18ca4dfc647466f8cf631e437d80810dfa054463b866f0c62062c46b466f82a21bf437d808118ee19ec63c896509f631fc6dc866f0316369c4508d6298ff054437e86fb010231dc33d8c7912ca0c545aa8d4b0cde062c6a088a11a2d31e60a886fd044a020418a86f10df6096463b899b1332214448d88f509f63afc447873f0e76207c63c8c9718c60d243cb4c798a4241f41d34c77844a259427d8315193a31cc5aad37f068a0b0c19a4a51998a236a0e9cf5f1fb505464d98151032f3dac377418585ee3fa20a8cdcb0dfa05440cb83b5030a0f440e9826b028628fc0f58389006242520e9c1d30bb205440cb8dcb030a0f440a183b510d226cc37e86fb14a24aac51f8a0514fe0e2442684fd126207b422a91e72135294603f884d11d200e427e8931070a3354065836505ea07a45028a7f08a9074e0c2815101023dac0e948698be6178400c418582a226cc37e80810df6088c27d896510d206124d9c5e50ba60062434c6e302324e1c5288e26830b1bec37880810dfa05440c282550d5226640f2808703b2259427d819708364d942ec810b10d236d46ca8bdd187e349c80a80a316a921a61f9852506960baa20dc5f10bbe00620c2c19702a2372c37886fd0102)) (q (ReplayFast.packedGroup 6 0xb4416080fb1a8e17ac2f385d51a8a00648e78d390b5a09fc8db91af07d20efc68b427f8cb634ea07dc9651082207c1a3834506922fe46da84fb01f626cc2e98de304fe037465b40fb92ca21047888349068e03ec18d4f1192ca210440f8349068a36d46ff89bd1c0e34d427d85890f06168c2e887f5239e2bc45778ab915c61ed43fb8731110a37b429c865b004206c47758f1081f7207c6f180fb0c01473e69583491b8d47068e089ad135e2f528e0cbf113622f5a8d4d107235236c44d68daaa35326a44d38da89a87399c8db49c19382347c4df8d209383270c4e08d42a3430f8c0d1519f8272145c1ab4c7d85a20b0463e4e65844a4a1263ece6507d20efc1138c7ca0af1cfc82b484190820bf48cece2b232716548c2cf3b0f9d163e2e7858f1ed6180a8b9ccc30142307a8b1c6db1331451e36f86dd102d417e35285ce9aef17146bb47c18f220b0416882d305aa417a01fc7910eb63a2439e8efb19a646fc75e8053007e1f02870c0492421418616a82d305a20bdc83050bb918e1cba84dc91b12b225c6347899692d74d34553468792e21a1c4b550998c3e1d4c9b89112a11b268c36e906b05e541f617a82f71d660bb2836c37d10b5419630a86eea0b310bc178505186360bca822c7451d7d40fe01b81ca9f730e5c7e0463f9dbe18fa7b7c38b037d3d8603087650ab93d56189831508260bca707c5830b0a0bca6d2d0b915e12da649a87830f6e1e6c17a82ef054a462257fc1f124692b3690790c494db390c19490ba911f390c1798e9f080a213c0a18afe904b241499c48098ea239b49a147e3807a33523f0c3150fc51b1604089050d891e6e39a893523411d3611391728dcf1cd4426918c8d8b1424500433b85ea0cea2f9ced123250cee17b841304f7390c17540f580b615cc31f40f18e7e0e5c82c40bf827e43045578a4b1ff2424c78340b79b4a01de9c380f7223236b403b85dd016e04ac07880bf19364aec12f8c3d080619f40b481cd23f102fe05b85dd1b3617a46c9857f270e36b436280f71b6603c469287e10b662acc5818a6d159a205c4af833b02561abc5b480f50be61b9c412897910521e6c8f0874d0ada01047b1934d162502de07b85e9111e0d3403b9387223236b413d813b016e02fc0608c3d04be326c2018809039a05146e5c189005109ee13d82811879223e6c98db319c61eb4281427b8bba366c4478d2501c609ec64d488f805a17a46c981330152338c9c380f722321df403b8d9b05be223c6a7829507fa406c07dc5ad0ad903de2f185f5005903c69c38dad025603ec07b80f11936097c61e816902da00a26d2c02d1b23175c6c64cb98bea4b7a13dcd9b1a4a037c13d8bda995707ac09d80770059223e1be81e91af610ec241485ba0ca223a404c0810cfa17d488c4803958a28ea2f9c0fd003214ac37285f31b5914ae7b58018830727740c1885a86b3265445f8d61116a22ec4938cab1b4a14ac899817507720d6464d452b9006366c4ca85ad131614ac112906b193514ae401804b124e32ac4ca88bb101222fc6b08da512be10142958119026617cc2fa807d1b5a153c65c81750362193c6d04cb9a48a0392404cd9b1b4a383c6c84803932a22fc6b089270db626644078d250956326c0f2825104f614ae5ed8995117e35844938dcb0a5612ac06e8d251972366a295c927132a372c5ed88b5117632ac6d2895f080a237c64d81e50dbe096c4cc91331eaa366c29f80df1b22349425c8809100642743978b2f13961b8c29585fe9eab36947aa8da10bb23dac3278dac9eab3d5413f8dac9eab36446d286550361372e45f8cab1b4a43746858c9b0472090430d89990cfa35ae7e980189a1735846d2821f095605d46928ed10346009c0878cb98db626644074995924e32ac6d28997132a1b6c36f8d9b193632e45ed80dd1ede006430c867c9973249c4cb86db0dbe1b446d68cb919361b941118225003227740d54cb9924e265c36d8d9b0dbe326c4ca8cab1b4a04ac11380e31a4a2034942913299571b5c4cb88bc97ef2fdc5ea8bd713722f6a5fbccab138a26f45fb4cab97e226ec5fa4c81862a03ac606cf610fe9216e73980288e731d7489940c9819217a406846fd8eaa1ce47e146ed90be0de22cfc12b22ed0f6e1ce86b480c70144358403f820e0c9c18e8f27237e3bec80d8d65239a00fc17383770052018c1eb43598dbe41b2154c8e7122e36dc1a58d0a83733fac655414785b2051c87f41b790a21d6c2cf414786b20b6460681b9036e3ae40d28aa9028e48347938f05044e45941ea893507b60aa44bc88bf11ce257427b8cb904fa36da1edc831106e3592154c7910eb6204c18e8b54828f06941ac8aa900921e4416c875b181a06e40db8eb902860f6c3ba83b9044e386c5238a4314223c6c944807d028e3e3c40985a32655051e0d28eb903720b641ac81b7181a0f6c154877507722aa40a18e1b14863c6c71b8aa3044e1cd44bc898b11ce24bc3e186ed0c36052c0a3864304b631f2154caa90eea089c3c8875b07c20a8c154881510260bcc83385c112f2233c45f808d11ce216a1edc7910eb620c441b883311ce245c37e8c811ad6413c900832b07b6176c2ea801f05da0b7414c85369ad720c43c883e1057e0a8c66d82f31dde176c00f853499032aa43c8898b131a233c401822707c20bcc154808d20ce) (ReplayFast.packedGroup 6 0x20dc2ff4277812620dc143827709f60d54098831301e609e442082d105821e4417682ef1c86205401180270eb6265c36f86d718fa068c1f18eb320fa1484374428782620c4c13c8093050d09de098831304f2024c09c8277050f1e3449382ec84ef04c418982790126210413b86bb12b2220a13bc27702620c4c13c8093050e20dc1ab43818e8a4432143c355026203cc13c80931082145c49982f719e22edc06f859e84ef0d54098831301e609e4049884100460a1c1c083570a2e24cc17b8cf1176e037c0898277182207c40a34381804604c4189827901261fec17742878126210435d8959070104c604987c11082024c13c80f3087a201c1438131110624cc17b83af198104c60988837027217fc441826512660bdc66041318262033a143c807087a09e4049884105821e441768923050e418428b8469116a1ecc3d588371a5922d645a8d2492471e4417687c10d7a20dc8cf893305ee44046604287900e10f40798279116a32f41a88353050e17fa45ac09309ee220e41b919e900f024c18e443d81260b5416982d10592406c21e46e9844a01d412c8c56887b13ec13c809310820b0421e8cbd20c220dc1ab812d044a1e4471d8c63228e094221ec0f301260d4c21e8fbf0f22205221ec35506a60d440798279012608443008f6b0dca32fc5df811b011108468be80808247167410880ce81e7210413c843d06a2024c40386db101e200417780f3011a048c37481390bae08941288c8d0f5a325a374c6e90879048e1a881230dd313ec09c443d8126201c40586db101e200413c884105a20b247e987c105da0bbc493808d087a19248cf893305ee10c40a390bf12ba0e2c1d98cc88c93089408d916104a217ac3d68b82887b024c3e0807d06ae21042c4843d0c92467c22e8225023609445c187ab1731192620280930f8213cc420893305ee14840a3803103e247cc059443d908217ac8cf90f3087917ae112811b04a22e5a21ec93305ee341a1aac0930f8109e61aa8278875f246c879427984f217ac1a1834b069e0d34049884105aa0b446908d1f138226e46918d25123610f41d785ff0d76256417c43af8b820ebc4cb88b4887b220c48b89531ed61aec301435585f209e41a1834f069a024c420879106aa246c4ae89591f7e1aec40a80950c050d5604988410f2224cc13c85eb06860d2c1a7834d05aa0b4488c8bf706aa202c7e983591af6127c2038d61117e243c85f43558f2220546cd875b01be265455442798bd60d0c1a5834f069a024c42086d105f20bec3c8893304ca34945ed8279102a366c3ad80df132e249c55442799fa6174c06d811b1b26326c05182791879099648d925e81f73bec46e83788127024c2f5809306960d3c07d8841103e0be44998db3123625643478998812703ec420881f0126099421e86df0db60d5418a812d02250d561aa835106a62f0463643559a42318c68d8355022603745dd443d812610f407d4265812603ec42084fb0272099421ed07b13322494176426589f613cc4cd869b0dbe1b4436d86d7051e044c18a8265138626f421e8b8518e231bc634931b11ea193c633443d862a12541138bc30c7e22fc2d68d1484cb044c5df8c6b01ba34ca049c0fb068e0d1404984fb09ee1924049884101f60d244cd8965103e099483d89990d4a2494491891b063610f427d8d87091e122c65a8d6d04f21ba46fe89c31c0510f640f892f136e1d1439787611176173c2d68de084cb0d241a383130da21b6c30085630ada424418d4093908203ec1a3834506920994189881f19be2f5c0508093013a0bdc18d8c390236080c21e89990dbe1b6c64b80dd1b2d10f640f8cdf05ee2d9c5b2899b124a249c491891b05e236cc013892f15aa1d140a0872f0e961d846c7804b0c09099640f8be317ae099421e8207188a41ec4cc8d79124a157a622c6df0da2325c1308da8887b24cc6d9891b0d7e2562132cbe319be30e481c8c4520f6099421e8d78988b1b7c36886db192e0a3c11291a697c713ec27b82410c93099436f86d1051d099683d89991236121207dc9651082207c07d8265068e0d141a183491ba62fe46848db5014a0904067426581f62594420881f17c6192413280cf04821f8c18a8d4706a6349a324c9651082207c1a7834b1b6a17ae27b82f884cb17ac420881f12ca2f8c5ff83151c860bac1328bb90f6602a417b864884cb2594420881f014a028c6848c1306a6106c1328d0309ee26f42348d0e97ff330c0528bc497c704b41aa83151a8d19265ff8bc517020c54234827a8bd703ec4b28841103e34bc6e9831506a60d3c1aa841b1c8636546768be31ba20bac27b89bd014237642348c4484cb01ac0528bdc848313ec27b820681f7259442080fb06260c541328f6b025a390c2e881111da2011440f89b30bce37fc5e081130ac638d43a885890f061b9491e861b04822a9c5578df515c6292c32487f70bd639340bc88c50286418a132c84101f60c5409683131c8638d43a889b30b12259440f87830032168c2ea87ef1bfe371c5778ae30bd6099432d8dec8bd7390c86c8d35125636d43dd834b05d6479c22e42658b12390c71a87510f06259440f85a30fde2bbc57187f715da2cbc5788ee1136617546ff8bf90b02170c46f88f521823b44710810d0472090c27d82651392313c49986bd25c903ee4b28841103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c09783f1124e211c1ac8661062a207c2b58521044e2bb40a78b2f1e822b521acc84712c6024c1da83bf054a488c0a785cd1266147c1bd83591b72426c6db4661924e4bcc1f8830912c604bc0498883163a2a542778227029e17349aa851f0cc2063c669488392c6220a493d2f307e20c244b1812f07761d0c3fd8883915a222c30b86190e711fee8e483bb16262c7478d8a95255a13bc0a08225028d1d0e42783bb12c60c543a78da50a411bf6537844e8cc324cc4b18d63213635821acc88506b236ea2e6c84707220f0c91145b1810219fa2b5c963062a148457c8a95097624241df814e8a63399c8e493530ab2185c8fb43218ac619fa184c963025e01fc184840506420eec4278feb080e1d3c18282eb062605fc2908af1157222ac1f8c8e525e50c861848405064201fc5a984a507e2015a0bfc92f11c2258c40f817f0a4112962df856d00310fc6202832100fe04bc1df90c1009a187c09f8aaf1dc2292c5788181043e12942e685211fa50c864b1802500b63b443a990c11896187c7628b19250e211c1bd837907e23ffa184c07f1c4e258c097830915222b141908313020e14863a78d8e86432a445628a8f1dc238d43a98320861301fc7138963025e14c41898e350ea6148476883bf218212dc770821f15e20c24089452192c6389c03f85310626043410f8521096d14c64b184b50a430efc1dd80568a0700747b68cd48643430476881110613168c6a98fd2850f187c98e412f8ff60c24097417fa3aa2722097c12f050e0ed41df83bb02fe19843969126854b0eec1df884725b905fe097817f13360a1c1dd83bf076a2c94152896301260c8442392230722147c6938335054e1ff2190c12f054a2c9414383b5077e0eec0bf83210e9e053c4b18ead0a4228bc281452192c62a4458c84b91c624a1c10f8617034606c430c8ede8a072b14298432192c61cc439187270e7e488c470884b12620df46e088730c2e2c14899909d0b5a148425c417f825e0a1c1dd83bf054a258c75680930f0a20b4411887d02fe151c893842d0642168c2e085bd101e1cfc09982510a42148c64e4287850e220a190c321224d0a1e14382a5025e258c59284b5151e29cc75680931336020c752887d1c56033419a803905860a8c33c8d630a3e449a143c2a5025e2c9475681190266089465c888313360a1c63b88230a8e09640f282510e4618ec899417f8f0a04bc75688231d4a449c21785470ad625c40bf42a589f604cc2d8412f8ff62c9445a8119026613ec112812f0612220c4b282870ec218fc13b852c825f1fec45a8133044a13ec0978119164a3ab44118ea510fa38ac893842f085a1014152863f050e20b42b5868f04a2140a143c9650b5a0a1a152c823085e38ac893887d1d4a020c3fd88b5026608940978ead04b2140c8c482c3054a07145a945039c563c9c049875b105a0c9c7e186fd0a0615ac3a182dd0d7e4e548df49258096012431f49239e4e488a45acead01063a9401e80cc910720b43c288419d4a464a41bc0271211201e8dc80ee8ff73ab47138ea50fc516c675684fb09ee16c23d9c61b19590f6e42883da8dd33fac1b440718032041c72180708d83101420390a6867f3af419f45218096212c3a9896311c239948de4517844a06c221eca771e26386a1d7c695132d0d5e12d8a3d03c60bca1aac2090d810d46715933e8643151c75288230e7e140c06789210d7e255a16ac38b028d0b4e79d854685533c9c8f14287a48a03aa13bc3b90286213478e84bc82633c9c1eb814f06f503ce27d8146812703cc0498841106e04c414382a904ee170419082d50f820be418e87911c760b4c84682ed06ae17ac11281eb02362e0c22e845b0f56301a16ac0930f82024c0798131050e0aa413b85d3028e13ec41b82d50eb6046c1a8834519b90d468e08bdc85ab09dc14385d11cf6258c1908287012603cc154813105aa0b4448788e117fa046c169434790963d5a190c09301e604c413b85bd00960a1c2d18589106e210416084f712660c743e0879120c201f4409872b0e961d6c1908351155e28b41a343518b7a14a42d1854d0fae463a1a6c1bb068f34140a343218b7a14a401881f10166286c510805f140a2a143eb87c7029e2bd2154c837068e175c40b4287812603cc41b8287068e0d3440b936d0bba0d42143c093106e03cc42082d505a209dc1438603012a3dac473891705520c848838d35138a3802190c32106aa0ebc6dc834b1a190ebe67f834b23510d5617a87ad19fe375a190cdfb1b621b9428b42a985a20b5448b88e7108224bc27b895d055237543d68e02850f09dc14384f70bb2024c079883710820d5417b832100d60d149b68351933e14da190c08101e6024c16a82d106960d0c3c888130eb6258c185c91511ca36e2143c28701260b4e17c831d11050a1e040809304ee17040798131106e210411287030d2e1ae435b825104f2046c8b085eb0f522e6213cc30b019d09de04980f3106e0b5416982d10592406c40b4131906e0c847e9881681e709dc1aa8131062603cc13c809310820b44160879105da0bbc7218405124e008c01383af087a13ec41b82870a9e17e41a8874b0eb61d742b186e9132e41f436f86d71fc2468221ec3af012609dc0798139050d0ebe098831304f2024c3c882ed124e0bbc72180f30da2265c41b9256850f) (q (ReplayFast.packedGroup 6 0x8940e989330596148c3188259192a326c64b89bf12ba23d464c41d3873e3f4c0918133044a13ec08c817f0b463fc40758a2b142229cc5489355239212cc1dc8631111206aa091c39f02fe13bc1d686230b8216443c88489060a048c0e94489873e1e440418fd302fe13bc1d68631091204bc9b780810b2213dc4998661144e291c57387fb05ea4664177842f085a2014921859d0c051fee3878e630f6e162440e860289df1224388817f073e3f4c4e082cb0c2e18c427791c9077247da277c39f0f2204bc49984f724a205fc3ad8093028e46fc12c852519363a244ae87470e7633cc831448989120b2c4e083ad859604bc9b7817f073e16c447a892f06124de49aa42cb810205fc1cf875b025e13dc16587fb0f2206ac33f8933120223d44ae838b1a9e0eb41d9829d1d110b2e988839f1fa605fc113812f126613dc9b7875b0f22289c79382cb1486142c5408aa3151e203c1c588f51c1a4a844af83b509dd203e3c880830eb62c944078f5122520bba592ce0d11a60c248a44a27844e47241dc84670706281478d8a7f151a113425982f520510b2e09f839f1fa604bc49984f702fe024c79382cb0a3e25c447a895d061236824b8d37725410b2e48082ca91131d6c0418791060a449c177841d101e38323fdc0930a4606c2244c17f073e3f4c49285bd0b461d6c09780930c2e18c42a68227155e292c9ab87911e4e4d5427b89330cc2051c8df82590a4a326c397895d111212240bd466182fe0e7c7e986170c62089c492813f02f115d64c288d4873f0e7c4b88a270cc204bc3fd83151b1e2bc4770850b02fe24941cf8093164a18fc6a18a2f044e04fc0bb817920ce1a3403080551cbe15d47554b259cf229462b18860947b02045b64a2f8282249431f8227077205da513c39f133d1fee3fd89cb9da201fc7b686fe8ff70e7c09780930ff61e5c3bd88608ff70e7c3fd899e938300e410590a8933f3db402047fb8ff6389c330839f025e207c4b880190ac6267c5788d8f06262f044e0923d1e7a39324e0c39f25e5267e7708f6d247a02042ff4971812a2182493d0851f611fee0bf80f48cc305fc3a8863f0ae605fc1cf86610ea218fc097881f01261fec2d1892700c20cd44ca87970aea1a344b84995844e0c544b28c6d1a8e1b7c8e2825a92e3024c3a8892700c20cd418a839f025e218440f85750aa61e5c69e4927944e1fee0bf87510c7e089c18a8925073e1984097881f12ca1fd46408af115ee2bbc57c81190a163c0c5718a9501de004c3fd90671ff91fee0bf87510c7e1c141cf8965025e007401291a315aa46c41dc8c408cc31d44281c08111ea399c316867e873f04bc40f896502fe24bc39a87fb09ee140c5778aed15c62cbc4e488df11ce020c1cf87510cc216ec9a185770c5a00745288b68873f1fec27b812f103e2594497850315da2cbc4e488e715ee3c0c0bf839f124e03b42d185ad1a85249e4b8812f0ff61cd401e8e28873f25c409787fb0a062bbc571808309ee207c4b2892f15da2cbc4e488e70fee162457c8a9515022bc453989270e6a05fc71393611c52033c793801d004200ec01c81e9224a39040ac839f089d25c609787fb0a062bbc57180830fee1624540892709ee1cd44978313062a0bac71384052346033c00e81e91c82113a281c927025e25944b88d8f1aa60c4c18a85a31c4e01fc281811092e304bc40f896512e1249e3fd812f0e6a207c4b282f51fd22b84576892712e31d4433085bf0b464812493c7fb09ee04bc40f8965125e1cd417a8fe915ce2cd44e488e715c22bb47b582d88ff70c14493803d025e1fec2d189711b1e0c4c18a8e2700fe3e7c71a811123620bac1058ed124d23aca4b8c5a3025e24bc40f896502fe2bbc5768ae3165e1fdc2c482411392239c6a185ad24a91fee493803d12ca04bc6a98af715de3c0c57180ed0ff5249e01e812f103e25940bf87510c7e19842d185bf044e0c146408119240a04bc5778ae30ff7020c3fb8589019919863a88711025e1e0c0bf8d430ff638cc3308b0b05ea2b9c6c047fb8c2a31e2330c12f125e207c4b2926111ce38cc2c48aa304822cc44e443598526377a16cc9651b1e354c18a8b7e848313ec12091dc82ff05fc27d84f705b10c2630a939285b3020c932417f825e024c184835911c2212c497873502fe0b641898ff11ea2020c3c8895d080a0bbc17a856b0716198429181468cc3258c6dd89951b6d15ae43991ff1d4d0b66184856b077e198411281b1025e0c241ac817f0ad60eec330822505b224bc4708093121a4d544ae838b1b6e49746af4661825e258c184835911c2212c0bf856b076a0efc1dd8661029e1cd449784b9080a3b241be887315462cc44e587fb121a1b940a3835911c204bc184817f26aa1014097892f12ba36dc94e91988ff704bc184835902fe23844258735125e0efc1dd814f076a3b241be8873161e2a249aa919905ea11540d881ed035519860a78735125e2a3c84e8a31165e21cc4e5837d1d923acc1c582d50dca06aa2b5c12f06120d640bf884b11c2258c2b58227009212ec5478ee11572359c456888b0e961c4c3a986170fae3c5a2b5c12f06120d640bf8735125e212c470896307e22c4c58e8aa3152a21c443984ef06fa08943fd814f028e449430a872727190fc642588e11ace220c3a9935282ff0c540bf43598612) (ReplayFast.packedGroup 6 0x50475a801b161e29dc43c8873147e185446f911089131d244c2875b005a15ec0d48cda85ab0a4c6aa81411452006c0778a772375083603b807d124a18fc29486a50d36259418a85cf0b5a083440e87f521222bbc2b1802d006235540e1420d8c7e16b434d86a50b9e1d4418a896500ee01f44928529041a1e0c40f8d8f2166378c577856320f600b49938130841b21643c38595267e248448d893f0b8a360a0e1c42f0261028668281b080cf122438a871300ce089c34d825b00ee01f449280a1038615b416a83150cc2168c6a1868d041a00b2330c07d01de28a451690a115f23da48ef448980ce089c34d825b00ee01f4492885901421d842b681c305aa0c5424485a301de28b457c8d8f0f264c62244cd430d1a00b496f813f1b1e4b8c0bc42d58ada26142de87c3169e2d446a1868d041b00c409f866d2255070e2b68761044e249442c80770126257c4b2878d0b7a1f0c6a18f8f0aba1a34018813f10620074012805502f21cbc94a8a430e621d1451b8aa311ce06fc550838b085e392a07fc9ad192d02862948067044e1a6c12d807700fa2494352809301fe02842e785ad062a2d2c0778c6514520cd485082a3194231ea050c0ff08421e4c03382270d36096c42c875b130a3f0c39e874503860bb4178820d06260c9c0138c5d05aa12240508c8307720dea050c985044e0b540408cb3014223144e18cba891326143ad892510b201dc04991350a262ca41fb83b516aa46d40e042d58d421a6c32187b283871d6c42c8fc30e8a1cf43c980ff084226144948067044e1a6c12d86a108fa11cc16a81c30c86186c4738c0b1951070e39e87490eb60204244828f0382070c80d8cdb0bc64db2244cf6b00ee024c27d811b18062e349a885d719550b564c2875b10b20b52106c9850eb6216410682d5875a144c8bf8674841b21641138421130a1e4c49482ed064e0bc401384890626028424889ab1362322464383f7122e0202050c8590f2610844c28929041a089c492807701420f841fb913505aa45fc04040a1969201f48b283790bc211ec5148c0301420392244cc5509461244629806b041b0fcc1f0867681ff019c113869b04b6216403b809301fe25943ad8fc31e761d243a282f712660c444ae8c5a81ff019c113869b04b61a9403b80ff091205ac4c285cf0b5a08320b5c4f7012632740b58c82841b13dc0498c8f02d631ea07fc2270d36096c03e89250d2a07c410d8b3f181217844c28a290b5a3de2033c859041a3f4c03380ff0baa382404987970f261dbc3b940ff80ce08347e985bf0ea2013429489650b4603fc33087831aa61e4c7218af115de3b84571854d0c3643dc39a8d8106b20bd482c4661841a019c07f87870aeb165499f439f82860ee42038ea906d103fe7e985bf0b460e7a07ec077012604ac07f80fd0a4608640f78fc8873f247c490892b0ea201344b292df0f06207c6a98e4315e22bbc1788ee115c60bd42a68d810f76186c198c589032d05ae1f9851e80cf08347e985bf0ea201344b285a300ee024c2b180950ba2176c2a58f6b0af615e45538ee100ce3c6c51b8af102d6354c3c9848923264cfc71b830312420f14782420d8d36006410688690256088c12a86a10d363dac2b686430c361b94653420d8032158c350869b00ee024c7b5856d0af6190c1988751247a2a9c7708067146e2b8c0b58e73041a468c8f38783103e24cc3988eba82d700c409f81f102d6057a198c8590eb61e344c291351036144c1fb833107c22d52033c6a50d421a5434d8e4308420e7c9728aa906261d446c78067247913be721839e841b08343c3801910b2024c5478e43073e12241208405080e0bcc1898e87043e043c02887771ac912261da83b922810e7e3c38421141d09064b284f7222e469425b420d8eb620b44c2900883a73db40e4417f92ba3bec6a0839d024605c2064c3050191048e35f910080ef4e4c1cf808300ee2a949aa83050245032601c820b019200b2097c26d19b2057a091c39f1fe205fc4928f6d007a499406880cd0482089437281e9041604640a0918b04de296452e81bb14720394001815e80ef0e7c3c88083024605fc3ad80771c4e0cb40838aa922ea00640888113102a07944c585e71da2032c12a827480ef04bc03b820d073e1e440bf875b1eda00f48c581d31d623f0c8e489e110a1074e7b6813303a61d121d6c75b10b215d216acc95193a26a464c420d926613dc04982250dca148c0f6820d1b5a30dc64a86bf199508360f680930a4608349ca8fed0da60b52106cabf0d721a743814077873e1e44091817f0eb604bc01683ad0dca01dc10681fb091208449bd44898126148c112893309ee36b464a89590d36094203bc12f02fe0e7c091879109ee00b404983ad0a46122411280391266020c3ad80c901964e1c2fa8077192a20544ae825905be21446bb448992661d6c2ce85e50bce36b47c7898512b10eb61cf814685ab1adc381412382464b520ffc3d71245048e09180950bba17442ec803d05aa46c42ee85d1007a048c04a85d905aa07fc2ed839f1fa6170409782250dca09441828caf193e1eb462c42d5825e24bc04984f712ba074c37285231b59074e097803d209613dc1cf82d503a60b2e0418f2883a724bc0f4820108aa0c245418a310d11048e7b58081073e3f4c0bf812f0126048c09985e309f6))) (q (ReplayFast.packedGroup 6 0x212487d441f80ee00647b5874509f61b940f585ef0a7502b603b807d062a24943028d8e812f01dc426884f10921c443a290fb103e02b449586610062050437e83a5012e08cc16c92c315e108ce03b8849109a1984018884f0e8a1a8487b90fb12ca024c2b180950af215ec16e81cf0d4a01ec03e812b064a4c2204bc07710922134056892b0cc200c442790f70e8a43ec40f896503d2025c0f582330ac61a92119c14100ee00c4426884f0e3a1c4414982d915e2282c4928e430032170c2df81290cbe107c1198bc68dfb2124426930f015919861d38fa0815b21244278077109a1d1487d881f0cc21bf405680311cf601047a585e70bca17a45f88b7d0dca080a37ec81f12ca01dc38887170e1202a43da8ae100be2bb46a98d8f05b2168c18a85631ed615b4721923d246a07ac7174661903e259403b87110e2e1c2408c80a50f6a2b8402f8aed1aa6363c16c85a301be0c4c2b18f6b0ada390c088923d1da102b6424884f00ee21343a290fb103e259438887170e1202b4009807b00fa026c3da8ae100be2bb46a982d90b46158c7b5856d247a48d43308e2e815b2124427884d0e8a43ec40f87170e1201dc37e85890f6a3c9405646fd9092213c426874521f61c4402081970dfa05043b140678d52019a3b1c56305b241942b846fd909221343a2884f21f6259440f8041032e050433085330d4b02542b6865f0aa20c54848466189f609ca32fc293077249ec3df42738dca06541394421880e29fc5028b1107764ab40a181ab07bf2394441420992c60eec47288aa8253019c4cc896502522144049820907be13dc2108dbb126638ac3fe8761258a197c20d8daf136a36e447a88c10c36369a32fc25b044e32721efc85115aa0e5c32f8eb3004a009c7d3837522d223d447988c520ce1e5c6fa420980ce26644b2820910a2019c27b8421080e10c46be420982520ee4033899912ca214435082090dfa0f7c39787630ec21d5c1f0876f003216b46b443df81261ca47158797058e1de41f088d48413197c35081290772019c4cc896510a235bc1f082a3132a15cc87a861b1bea231475f412980ce198487c896513321a941ef81290b4600647218e2f09f61bf41048db48dfb024c3bd85e70f2e2b3a094d0f90cc204a432fc81d0413207c7158aaa8253019c1ef866121f22664352865f0b7243d40948965041213ec3728db5083636ba104ce431da2214411c812b021a1cbc33b82e905c61aac10484848cbf25946ce84fb0aa104a63ab87630e523b444b286a101261dbc32f83131c8e411c72182ff103e0b746da812909f63bd232fc7570e522594049865f02161bf418382df103e362465b848f1b691dbe04987970baa3e9237ec72912ca415c40f8cb71b6a381c24a89b71ade230c702465fa08e207c3cb8d4687bf1a9403390f913322594330863f10a2024c18a85ad07be197c3978763066a34e46a68d27137a26ec6a285df1a8d197e2d6879505d2173c69c43df8c7e16b418a89250ea2259432f885100ee024c37e83350ec60f7c28986170a9a2abc7708a2d15e20e1c6a9876f060e121237ec5ad1a72383c2e746a580ce43e44cc86610d4a18fc2d6831500ee01f4492875112ca197c29486fd060e1e0c6c790b315de4c9c7ab46fd90a21bf4449476f80fa0a4c29481e9040600c40a08a03146a404a37ec63f0b5a0c5403b807d124a1d444b2865f052614a44288093074e11b401881411aaa425c55391730a9a0cd430b876307be144a352c8510d4a3afa369ce2b26791a9604986610d42149427990f90d4a38ac72183071f4a38bc2ea87cc8d4b23cc46f812b00ce18fc3a889650126207c3cb8e431c5e168c2dc80951aa62bb45978677139e1aac37185930c051a8642888f724dd19de428863721d11986428807709ee1084330875b1dee1714172c2f71266338c1728d7a8cc313dc428806700ee024c4b289991b7624cc2e28d7d08621ff41eb8923073a1d8c3ab8eab03e230fc10981ac89df259427b807703e2086c61f907b18591086049851f091223dc44643ad9da21d8c1ef932e85ab07bc0d2420d83e22742033c067041a0b5421083ad09ee216435286a10d2a1a6c03b80930e8a1e4c91a81c30e5e17141c181f104361d5c330881f12661e5c27784891845198603b81f102821d1427b859521e21f4c17a89d1150628e4868442185aa24f442c87450f261084397892911763afa16ac20d05aa0eb2277c9650d3613bc83d891b1af513be6dd89211af91226049925c875b1d6c4c28fd322e90b5610680670c7e14a435286a10d2a1a6c03b87511c8648d40e18293109a0b543c187351e6e0aec5778ae11b1e061418992e485ab21341c48e4300ee13bc50b84f7126207c437e9082841b019c42c8077041a1d6c3c6872f0e7a1d141d682d5006219821d6c9850eb60f5c49182a9075a0ff448b863085ab2164033820d0f1a1d6c4c2848910261cbc3a283131f1e168c03b807d124a18fc29482d50cc308343c6875b130a12244098327041a1d6c049878d10b21cbc3a2873d035619841d683cb034e3d4a330c1a9122d1226106878d0eb601dc03e89250c7e14a442c882d160e1cd449781c31e5a122401882930cc1122624485db0baa3632244c20d106220b43c6875b00ee01f4492863f0a52216439787310e8a24bc0e182931e5a122401886618712) (q (ReplayFast.packedGroup 6 0x65604b82930b463f4c2df89650f06207c3a88f0a813338ac04c414d86be1d1404b8093246a0e7c30281950b2616342b88243020e0c942328af11572053427d8551012a16fc2ea81ad035e06c43a882dd04121d5c479877e829b0d7c91a839f032a164c2c685710486119457c8a9515e228e408389650626050403b80311c8605342a892e103d612e425d835b02b905362b8824308ca2be454a8107103e259419283131366390c2e1810b0baa1454033867713323d7c3558dff17f232dc0a681e704c207e228ac9650776266c25d8dff17f236d46b782610a2a0f8a121ce431da2025c088810d1c6a14847e985c304861d4457892e51572388410486768ae3175c2f480188a43044471a8fd3012a1d4416c44658626041c230cd8f0a421d4431f439f812e01dc27b82f7210629bc1064195832e48d40a080770062390c1af87451da20e7c4b2881f08c21cb423284fb03d61b94139819504da046410f92e1021a168c04a831320ca15c43fa44658e8a1192230c1970e8a1184232c551012a14ca230c35f1da248d41cf881f0f0625940a080770062390c3a2809709f607ac372859f08c211f423282f3062617bc3a785211dce08222f7c63f10a21d4480988030fe111860a091d105e2214470884611125167e27d881f01264a6461c841b186d0e7e72180771fa6041c554859f0f220bbc088846508b213ec0f586e50d490d7e3a2859500820e7c5028a7f1c560264402835e873f16540208745012e420c4a78ace86bf20b482d435d800a02647f585f3012e4d2491a4149823604ec5ec4005813220b40028149073e0eec04b840706ce0e1477b41498be60eec04c814106ba0d7c0a48ef7012e24c443482f51d4e2a0c51885ef10f21cc4441c5951ce921a604c87bf905a464a2f7c9910355052604c882d073d00162f980970bde00140a087bf02920d8a259c4b3028d203e2b185a3005912ce03b84fb044a0e1c7ca84b2829302644168077101e13dc1c2873f1dee258c0a4807d03de046c112909f15b9203e4168307034a203c82b4831844a01dc08d84fb0126069c0d4813b0a4a2f2c0c58b8c901f01dc08d84fb0126069c0d481ab027614944c88bd28f7f026441684308f6747f443b45ef813220b404b85ee8be70264416809702860ee42f7c3690863101c1cfc3072325026604c80fd8ada4b7a04cc0990ea217ba04cc0fd01320e7c1dc863f0ea202641cf83b901fa019c21880970be6420c0d2477b8b5a03ba2f9c09912620e1420384f712ca01dc53a8a051d8a29fc52d844f05ea07c42f9439f880e38dc5028f1b14fe2a3452d92d7222d03f604c83bb0e9e4e2c5898b150bdd026604b877b0bde101c04c8a8f073e0eec4cd9117062a03f4919857281fb101c88b83151c86259427b84b7043e0c4c3df8ed10d2a1aa408680fd022d0e7e04c8a8f150601dc3bd85ef00ce41dc3d9843114ee19c41cf87fa900b101c27b8077070607c4106844f05ea24ac2ca87d28ff706943f3c14121a110c620384f712ca01dc049852303de1f9c4cc868f0d3a10c410c8c2c8fcf101c27b80770126148c0f78d7d203e30fa3dfc40709ee259403b8093222e12dc1898315043e390c76882f3022e043480f85c30256266429181ef187d0e7e20384f712ca025c03b83b9073e20d425b8313062a391c095821f02260bd404a820d1cf51ece04b877b0bde101c3d9814324911ece03b80970ef617bc841809914561ecc18a85ad1fc91ece04b877b0bde420c91a4099812e1dec2f7873f12ca29cc7708ab921061ecc3da87bf1eae39e404c47bf90a21ad40d5837d20911ed604b819f041206aa3d9c09720ee0eec45588b30412237c30b878d81021e1e733867e8ef71d3c3a890768be7391c2f94777801a4ab449246d389f606922f9d19323be20742b18f6b0ada424404c45ef92ca025c2f791df0ac63dac2b683072326391c40e9091246a390c0a183b9247a285c67e83688bdf17bc3b98f3b0be624ac18386d28ee73cec2ca89910fa91b4e4b291931c8e2074049877315e21fc43fa87071fe6101450b86c10da6008c3b78f648ee70e240a08077006228e40b1476f854e0cd23b1c5b50e5615543f345ef8e7e253c2f94097909a025c39f85ef129e17cc04b8e2a8dfb1e14416830720ad17ce2ca8fa48bdf025c4278067109a1c4438b8077012613dc71590770b2a3bdc020819712ca0e0c0f885f30ac6025420f92530aa2148c10986e50bde1a964348c368be7213402081f107060504018906502ca19c42f985a30b5a00622f9c7110e2e2a1c57b820d25ae1fe22f7ce4312ca101c27b8ed1021e1ebc12589991af9107e18a85ad216508ce06e8adc812f01dc04b82f709ee213442788490e221c243a290fb030a2b84575805f15da2a246c782d9041a0c542b18f6b0ada026691e9234812f213438887170e12025c2f7881f01321ee4570805f15da363c16c8313062a158c04a8f6b0ada390c91e8ed1046617a408840998e2201dc2f7884d109e1c7414985890082065c0188141015a03d411983b90cbe091430d804d0132291c8038ec520ca158c91e42338e2201dc2f782930e3a213c4268041006205040568605103e1d1404b87170e12107c1198532883f390c020881f12561edc5708ae915da29846c782d90626025420f85f28c0b1d1417f83a5266917be4268745109e) (ReplayFast.packedGroup 6 0x2d404b82930e6a1e0c20f8a65246a2ab491e40058f2202d4002892f0e6a025c03b809d04120cfc3e1802d028a168c7e9804b069a2c140d588e7013e39542188a111a0a080a1a6c33f0f8600b47e9804b0b460d3403b433f800a02d404b829300ee00c40a0838904ee2c145868a05269228fc7f583bb00fa006c31f4277925e1cd443c88730c2a237c47080810b15082604e80b5000a24bc39a809700ee050c1dc820900620e2451f8a77140a3c4c3388b05037e21cc04088df11c219fc7d68f9c841302d403b80050286027414987c3005a14a402685a31fa617042db807d044e06dc5238a43142219b478d80ef08320c4c026802d0b46089c84c80671ce602d403b83b9125e025c1ab85350b26175c7bd8953142a2e6408d8202813b02d4002892f0e6a025c03b85630ada3dac473820900fa012c13b8431067e089c30d8261013a4d5c202831314863dcc1798aa314b2009c1c0433f800a02d47b588e700ee025c39a892f041201f42b6804b04ee15ec049814506ba027c3ad8a11034a13ec08d83871a0a04ec37283130b4620542f88bd517e610042924327864e0cfa218c0b5125e1cd404b8077080e0e14210c2f70ad5027e05a88e7125e1cd404b8a5f161644ec72a8381044a080a04ec04b00fa14a414981430c364d5c5238ec514222b9c336923d21c2027c04e8e6286bb02d41dd8e711d8e0fc213bc38904ee1854585887884c30ee430d91f684133dac2b685631fd63f4c1048107102a205c3a5875b12be0eec30c8bfa8413041c04b8feb016a3dac104934901ee20749258fd30226087c130895f12c61d6c40d42619fa6001404480b51ed6239c2b68563125e1cd41ae8a63151209841c08b0516162a8c02f8ae716621edc4e4870f09f60f7e91e8550870302d4473892f0e6a025c72a81e9040613ec372826c86bb02d4473892f0e6a025c5878b39227639544e484fb040508267e98005016a239c4978097140a3ea45828b2f163a041c71986150412205440d881d12be03cc4e44209812e1d2c104875a800b00143c280b506ba281453f82611ab109de1498031028219b4294856c84c33fac05a808914b500164168785086220b43c280b5012e001453a8fa91e363b1458e8a8d04c20eec1ef8d6707e24d643a58713044e1f5c6774261905a02d43ad82610b7a18fc804854f044e257c13b4261924a001453a807700fa14a4149807704c219b40a0819e84c300c40cfcf3b110505360838e2c816b067c05a875d0b7a0534751855c829b15b405ac0b500ee00c40cf814d04c2158c7b5865f00fa3e3487f4261833e053403b8d6b0062050c149807d0bc2197c521935719ae185c42888f512e102d673d814d033e1f0c02687910ac602547a580410c36179c1309357148e3b1405a9297070109860cf8791029a050c0838feb102a1e3c3ad419f829a0ee404b807712ca02643c18261033e28ac210857300fa012411383150b3f03bc290c5a318f1108604b814d077225940a180990f0609840cf8af1103e01343a88d8f1aa60b6418983150b46158c7a580410c3648f42b885e7155e2f04897419f82860a4c5398ee115720d941be835f0a521d440cf8ad910a21cc465286b486bf15b473d4261829a0ee43c1881f04c228ac578835f0ae61d4416c856319ce3daa1afc0770062259403e8049044e0c5407783cd0fe216b43898a2f1aaa290a130c14d012e0ee44b2835f04c215ca1afc14314e60d941be8ab90a161e0c1498529033e1d441228ad910a223d4398825684c3142c0a681b78772050c70d414d812e0a4c03b814d00fa06dc130835f062a11845788af7157210840188141003618fc3a787430412237c0408e670c5e19fa210cee11cf6158c73c856c86bf06dc203842106be0bfc0a680931cf615e42bd81a5035220c41dd915e88430d7c17a842100ee053403e82930062050429081eb023602ac50d81bb1406341429485a30eba3a12290c14d21fe050403b803100fa0a4c1dd851507be06c228acb1916363b1400d8e71096f16f4303435f884212dc1af90fe896f06dc3c8840505da0c4c2108077029a01f41498f03070e0694018814100360e7a210c14d00960e7e3ae85bd1d090d7e1dd8963036e1e4420282ed062601dc0a6807d012e2c6c1ef93530a521d4c45987b50062355451483872509098620384b6836f05341308a77036e026400241b7836e025c1308a7721062a1c27b807705ee24cc16a845084c306dc27b8077029a01f4781835f05ee24cc1cf83150f06207c2308af115de29cc5408ae30eee098422887bb0b46028c074439f836e0d7c1cf893300ee19c427b8515084243fa28ac2f708a207bc3fd44b980fa046c0f78adc88cb1d742de8814836f119453a8a771f522b1458e81b7096f026437e41b7829a06dc18a8460836f01dc0a6807d05261e440db896307760f7c9a987530f6a00c40a0801b8a52012c00d446588ca43fc0a684650eee0eec9568141028e258c03b84fb044a12dc5478a911dc2284468285a31ce200b2002c7850009119604c8261012a168c0a6831500ee01f42308aef08ca18fc4928529264e39ea232caf71e062bc455c8315012e01dc3a792ad041200340a0915c84c3053418a8965012e01dc04c878308c22bc45778ab904c21d3c9568209268d098603e863f124a14a420f8563264e00b2121c7832319)))) (q (q (ReplayFast.packedGroup 6 0x239498e435d809a187c1df852900fa335c5238a4b0cda2c7457942d9812201b43a28005108e43ec03b80310126053c2e68ad50a3e13dc0f882f705b201d453f8a8506220a5c02f8a2123f239c403e921b0a6d0b660a781f116010246036800501220b642b1809508322b8402f8f731ed615b42bd835d0ea2390c91e85cd039e38ba20cc2d90ac60244002806d108e10c4198856d08320e5c56a8375029e0ed4228441985b201dc218857b0af21624230809100da07c40c285af126613dc002884701260dec1bc8af50736106412e42d980da0b648aa843085b3024403b8031000a2b845728aed05b21c4c38a874f0ea204c42b9813f00fa0124505443188c2207c3c187b90f7624cc218446181220014036884700ee024c17a82f7072e2b541ba8027029e0ed480b82f106260a8c39283350ae61d446c78af10a163b8412290c111ea44b2228c75119cd10c6002806d108e02441cb837515aa053c01089650e12181494d80050126158c2b685790af632441e244198e0a29fc02f8aed05b2158c7b583dfa47a15b2048c81f0f062594036800500ee101475984f703e20bdc499845114fe2a14544805f15da2b9c59c81850f762734382858905b2363c0cb8563012a15b418a86e507bd01b600280770e6a0244202806d1d660e2c17b8ea723860612036c091080a01b44258849000a1d6c20c83d712463acc210c92f00ee024c27b82f712ba12241728ce3053a0c4220cc091080a01b4425871f0e3a01dc0188005027e1064759838b05ee3a9c6ad8a7f0c2a280c7b5807d1ad5106649280ad809a15ca048c00500da212c098813f0e3e1c744248711125e1cd403b803101260244554807d124a089c55b8a0b154e290c5148ae506ba43ec39e80ad1c9a05e42de868c815b2aa4492807d0f2204c404080ad05ee065483e80270626392c6df81c0815b1c5c3db8e61103a16242fc86030b4604640734091815a03d4721804d01220fc4570805f15da0b642b1809da47a3daa048c00500ee0bdc80b83131b1e2bc45778a0b15c6026c3fb406d925e1cd4049806d013a02447b5856d0af202645828aa300be2bb47b98b3106ba2aa44b28783103e1d443cb918d13921fc42468b5e87e31e0c6c0435d8ada3dac0028a971ce204c20cac2f50f220bc204ec06d000a101475981950123239c7b5406d812201b4202800506ba10140028eb311ce24bc03b84f703e20bdc2288a7f15062a147b98a3901390246036800500ee024c1f888df11ce23840338f2707ae18c446c88d71f7e06c4759842d12ae024429181ef1fd90fc60368405000a0d767598195925e1cd403b838b084101b6002806d16162c6404c8195029e04c413b896311c20df41bc8ec90e560ed44c483f10ea222aa0cac06d1616026458c8a47125e1cd40028093027e025c033819512ca207c1ae841911be23fc45f887110e61e5c0ad8c4f2636381a20cc06d148e2c2c04c813f1632025c39a892f032a0014033835d076a16c47d686170c5a06043a8822705b2006457885a31dc23ec21aecf2701020dec1ba802106fa21cc46f867f0a6a18a42c9858d1f3106567d680051e4e35ac1138e1b076a0dd41be887311be3a4c950409792c623841df88ad1156185c30f874f0ab101b604b8195027e0d740368d6b077e23844b18049044e0d5c3ae85bd1e320db697488ac86af0efc3a98cd713fa4e2a036c081012e2b9c508892f0e6a01dc01880051e4e3eb410a8aa90f2201f4113806d24f60dec38d80271a520bcc2d183131e42046487042158b7a350a036c22700ee01f4002809706ae0db41ea8f5b0eb63eb40408ae7142200c4049927b0f221c6c5aa803700da02340e084fb042a14945a4406d80ee01f44978735005234a403685a31e410d5e3ad8fad000a3c9c508807701260de41ba80271eb60f54554879116aa0bcc1ab81c086bb065409f809700ee00c40028099160a2c347b98b110ce2222c0df8f2706fa0dd41da82451c3616f42b74195812e24bc39a8005029e04c4470819510e62c1458883f1076a0dec393885f06ba185448685331bde164c4a9435d800a053c0988097125e238439a819510e62c1458883f1076a0dec393872d00ee2844554935906ba14e21c0c1eb02c10d7600f82f303620d5e1898386869b01f429985890362046c0574195800a04c4470814f00ee025c510892f0e6a00c41be83791d921cb439383b507e22c4c551887102b602d429c8589003e2aa4178807d259502d629a853300421c9c1bc409795ce2b1403b8031000a1e0c3fb8d8105b2026c04b409d827e01dc7b58081158a00c400288df11c219fc7d686171cb605f40bc81f1044e12ac96c88091b1d026630a8e32812f1c4c38a874f0ea204c471c813f0cd9001603b80b5000a02740188141071202643c181950fee36040549095069a2bc404c809d000a02d404b9349147e0ee424f8460869b02d404c8005032a1fdc03b87831b0202a404e8389028200c404b8a73147228c451f8165077218547b58276832b02d404c8735013a00143c18389012e0a4c5708ae5140a46345188a3f0ada0ee413b40998132001204ec005016a39cc04e91df005a06545778ae31db90cfe2c487f6832b168c002881f016a1cd44b282d90fea1c4c18a819484132bbc57187f7013f16246c6409d800a0264002856d0ea214a47b5856312ca) (q (ReplayFast.packedGroup 6 0x3c9c04780971fa602dc3a3873b00e245ea05bc09721f2027604780971ad6158c1ae8963050e23947b5409781e6023c1ae806d000a01dc3a8809d077e430430f8aa71d8a2b8c58c809711163f7c423839d21ce1c2412b81850e7d02764b280f309ee023c036800500ee024c03391bf0a3e02741ce893101f6266436b86df0d1e255c64d80f7016e342a07dc9311b7625744ab86bf187e368c0f789911d7103de07989310126001403691bf0a3e019c27b868f12ae36ec45f86df1b6e326c4738ade813b0014793835d0ea201b477d8eeb06f2101407b802d0ac603ec5478ee1013903ee4b280f3011e090441a812a81ef0014793806d1df60ddc1bc8eeb012603cc8df851f00ce0d743a8896509ee023c2d191630b8610b407b8eb90c363ec46d38ee111a223145788db91aa6239c29640f781e6088c12a816a81e7023c1ae800500da3bec8b28ad51e4e025c76390c0811f0d74026800500da3bec047916515aa212479388e112c6187c3a98287101e46f2047c08f01e61e44189822700da01dc04984f701f6148c0f782590236300c5c68fc5270e03dc10c8c95192e1afc4dc80b681f7023c036814681e7023c036814700ee01f41ae804d044e023c07989630eb6257c0bf882d2012168c07781bb14b2024c002806d237e03ec28f84f703de096408d80ff04dd05fe049800500da03cc4b191bf01f6147c27b895f011e089c03b82f7126601ac1888297028e05fc12c8c9a81f7023c0798963000a3c9c1ae804d00da328407d8405096503ce047807700fa0d74026806d06ae023c113835d009a14a40368a2b1dc22ae4079888b1c3903ce5088a91000a01b477d8f2701e62422047c22700ee01f41ae804d000a01b477d8965062a16b4077808f14223c9c548890909ee45921aec06d00ee39cc2b687c3206200b44b2881f0b4616fc03e8049044e0c5460680ee86af36fc0a3408f844e012403b807d077e01b4002831501de28ac5088ab91522025c743884722c901b61ae806d06ae16fa036c06d011e158c96f436da1822abc5258ff8817328d402f8926811f023c026835d0b4601dc05c806d00623cec2ca83571fa61d442a58aa7146e14cc04a8f6f1ed50d76047813f00da0d5c00c856306ba0db402687511e7616547b5861b247a2abc5258e9d02f214ec09585ec86db0d5c2b9808e86bb0d5c00c856d06ba01b41ab80bf011d0d761ab806d02990d5e03683570e7e0014423808f0b2a065c1ae90650ac615b454b8a471d8a39c473c90fa86bb023c1ab806d0b2a065c113804900ee02e40f8813f006240b40af83bf146a3dcc54b907686af023c1138077017207c427b813f00da00c4002893107163cec3b98165146a28e4588909d1506025c22a844f1e4e334417a840512ca0c54715883705e102e60368005012602e4715916b060e370c15183350f7d04a629f855881bf158c22f8f6b0ea248f206ac761008a24947d54097877e238442589631ca222ac04b87531ccd02e6047813f00da0014759916922d6008c0138049044e2b541bd872b1e4e258c47083bf06ae447430b836c811f01b40028093029e02e406a896311c2037c094899b06ba20ec20c8e2b1d6645a41838e3b07360dec764808f05861c9c42f8857121e35cc6c5848b094236e465d846f0a4a08f456785990d55106600283d3073700140498e2b22d60cd46e1435d81be01b4183919c825301b409482ce85b30ed483842cf905a1e142ba412980da20b43c280df025211cc8c9412981be01b449f80d512c602e403b82cf03d604a2167c0df00da20b43c280d512c60b641678c3f08fa464a167c0df00da24fc06a89970dae1ce4167830b9e7616543ea42d981be01b449f80b901aa258c27d81298252265c36b873903620b3e05c80d511c2185448686191bcd04a647081b10c2a24346f840df8172035403b84f712620e2c0f88129059e037c6a742cf8126147c29181ae81bf13dc4b180df1aa104a603b81f1017224c427b80d511c2258c24481291b6e36e406fc91b01bd04a61fe83b3059e243a06fc4f712c6255c34786bf132e30fa06ac0b9000a01b40338f2702620f5c911845f000a3acc4b2800500ee13dc49881f1091210b406a821b0d1e1afc4cc8dba81ab24c427b8965187e30f44cc868f12ad02e6002814f00da01dc04988470b9a2b5427b81f10a3e02e483b81310b8a0f5c21680d512ca037c10d84ef187e18f436d86df1866068c2d68ed081bf1cfc347894d0251035639f8cd08173001403688470ffa0b64185899b155200140a7884706f20e6c1bd80930b9a2b5428f807703e213dc0368e2b10163efc406875505e60bb412e80b91866305407180df18062de406a8136861700140a7884705b20de41cd837b12c6024c2e68ad50a3e01dc0f884f700da30fc3fe821306ba097418581c086bb20ec3b88db51b7223944df80811b5d0b664b18093000a17340a78ad50a3e01dc0f884f700da38ac423842d085e0b6461f87fd0426086c34786910d2625348ab9037107624540d842d9800a10bc21680930b9a053c56a851f00ee07c427b806d1336265c41691830d1e170436b86d1043630d461c8c37186618644df853f187619f461840919ad6089c02483bf19ae060430b855880db0244002806d108e01dc01887910e8a42fc87d93150eba258c16c813f0c3e0d746b585631ed6) (ReplayFast.packedGroup 6 0x212c79d892b10ea14cc582829980be39c211acf3b0b2a3dac11a8536845f0e1c0d8411d8b46158c29f85f91fba22a42c48119023a2c620d9c74b0ea626220bfc847072e241444640ff8f0a20ac99f400f807e053c00785a30032158c0bf81b3079e10449548fe31fb2092407f83730c2a01e430b838d157a073c4af89610a3213aa0d9c17f001e168c00c8563007e053c002916b0366015c2b68753050e0a5c14c816106fa3acc1179187108d0a6650c8ac11d66199c727822e852f07a40f5851902564a02143c615128a1d1493f42418062057c33181e903d61b8c28c812b21d508be1bc83970c2a1cd46f941b3803218642b640f191be238c42380f082ff003c0b5c5a30a55053673e830f045d003e00792d8821f158c30a88e30cce2aec02f91670ad903fe01f814f079e1044124833321ca3b2403c84e7071a073c283400f801e483c6fb408f90861dfa007c4a522d61e0c0a78ad50e6a212c4b4874f0a52023c30c88e31ec6003c8de408f9c863acc0a781b10366023c07f818b06f61cb4179810b0a5503fe72180051da2053c0d1814d072603fc2e18019021e15f4975414d9c863acc768814f06f21cac396872700520bcc178829706363dac0b5825c81ff0f4c7218eb3000a00fc0a7839306de03fc39487250f2626740a682eb063630142be816b9086472a0a6c2e3060a11ac23b81eb1f9103fe1c980811c863acc0a782f305e20c6c23c846b180a210c4858a00811f02047598005029e18ac0c986751d920dec396885f05e2267423c846b13f5003e0078721163100fe047803f11ba07fc0b580ff231e16fa07fc03f1d66023c2d1803f122223740ff80ff02fe2bc455c814d076a1d3c4b48d41109622ac47181aa82d705341da803f11ba07fc07f874f122225a404785a302d605fc5788ab9116621248b2417f800a1bec674872722c905ae3a789690b4616fc0b58af122ca45ac721872d0f0642b43fc416b9dc22ae47ea83471165053601f88dd029e41c207fc03f11ba053c16c803f11ba07fc04785bd0ea6168c7e9804b01fe15347628b19029e06ac7718ad481ff00fc04785bd1222001403881aa807f00fc0cf40fb8c3244ca079c42d06f5022675e832f055d00fe0448f6d007e15b46c6403f8112267c49a80571eda00e4047814f01e6158c2ee80fb20963c9c1eb892301fe05342e7803e829b00e42db85851cf2032c5538a81227d03fe02b808f0b46170473c8aaf010643140b78a2d1c9103ce96a8089811e02242b685b50b7a16fc2dd8edf0c7e0bdc0a78e731cf600a439a8935011a36343c1808f0b46053c2c485930f7a2b8457686fb084e4a8c8624089811e022486287271ce6448429c4089811e168c0a78005246a012c0798563012a17447b585790af603ec04485491cf201c2044c3d7246a023c2d18aaf145a3414044814681f724d439a8f6b1ce61d4c73888e30c3214ec5538ec50e4e2a8c58c8c5081e748d404785a301e606943a9807d0096046c112918f1de503ce73d8935246a39cc17b808f026246fc0e1842d1d0203cc2e08ce1028d03ce1eb892306fa3c9c2e28e7b126a1cd403e804b05ee023c2d187510f0603cc07bc09f0f7903ce18a8ae115d62bb40dd8a890ff203bc24e844c811f023c1eb8c79005a3dac30c8e7301e61d4c1da814f246a39c47628b191dc6350456a8bcf0e8a10b40d289f3043103ce047814f031e40ea047c02d0ada023c0d540b7849a08f4002838710660c4c8a3409d8f12161a049c31b0221023e0a79235011e024c04bc75b0f22413c00291808127418c01687530c32238c7388aa71d8a2a8c58c8f6312be024c39a80970e56314449a9164812f1e44408881b000a0caa049c02d0af6165441687851e76205c3e79009068647d2047c02d0ac648d473c8ec516321d4483185790af6012c2d68aaf145a022430c8f6312be212c7fa88e3262e053c862842310ae3b241c789131bb6190412684eb09e2144419191cc811339cc0a78923241a01dc7b68cd3010603b475e80cd05f6473203bcd05034901c630b86190eb625e4154406d90be40d2002c06d00e21b4c038806d000a0692033c75922650016049800500e2019c0ff896300da01dc6a088e1011236e448681aa80ef01dc0028eb28113024c002807100ce07fc036899b0112023c2e08211035200b40d588e50dca44246d5409380e201b404981a90a4a069203bc07100da024c7db807100da069404b800500e2019c0ff896300da01dc0d581ef187e23943728db91b5e243435c88471a6d025e002807100ce07fc4cd808f0b821b7c6ab806d00e2023c36f869d011201dc0d281ef044a4862047c00500e2019c0ff806d1df6265c89186ec81130014038806703fe1a3c1d74067800a01b446e8399012601dc1ce8071091213dc03a806711c2022448689911b3d0226038806d035501d617b831100e9019e002807107ae019c03688dd09ee12241ce8efb00ee02244b2808f1da203ec4cc86d70dbe068a047c0710c7e02244b2800500da237479385c509ee01dc03e8925062a16b459592468113001422f407180da00141ae808f01e6025c7f5808900e20df41ce8ea714fe017c8608f270eb610840a6407180ee03cc047809701123fac27b800500da024c04e8f27237e1d6c28f8071029a24c44ae8ce305ca0a64188407181260014036809d1df6))) (q (q (ReplayFast.packedGroup 6 0x3b7c01480330076225c16e851b108a0a9e43180c30bfd0a0618a80050b5a107c5de856323e20cd2078c075076a25a418a800f007e13d411280f0814301d41da8969062a003c01f80a109ea089408d80f189762a4c530831e81bb399c8d740a180ea001405080dd01e2003c01f896900ea0f4c05080dd05020a9c10d842d032606c408e81dd22661ca476d8fc4854f0c5400286f90d7e1af407c82891a4e3534697844517fe211474a93251a250a261a4833485030374050803f001e01d4140828904361a3c34a899c85131a74354899c85030014078c70110c503760d8807507a6001428d8335007e003c0f88969062a03741418c1e81bb01d41e980050a360cd418a800513be279401f800f03e20a0c60d8c1d0cae064c60c40a18362001403a83d323120c5408e82810e0200fc00781f11836064c60c86550ada305a03ac969001e00fc0a780a101e207c4165834705820b1415380dd027606c407d8075189a30ac0c682891812125461f40dd829e00fc0078969014203c4165834705860b0406e851d05c9037606e81b100eb02840a7803f001e25a407882cb068e0a9c16182bf058e0b0408e9133000a1c04007803f029e063414182e91d2a0c4417b807518ba125466642e9868603e403483111226250206ec0a1029e00fc007896901e20b2c1a382a703e201b40028c2b170206c407d811d189a18ec31a818d181203742508c49185e16d416f842d05d21aac60982f71d2a16648c2411d8b5a012c4b4874f062a186408e854d103a41e21a3c1f1000a0cd4748918905920b441a2834905ca0d0c6098c3f05ee1104715883d0766309a1a1c3430df21afc07c434384364bd42168ee885cb07c427a811b04262de2165c03f001e03c40f880a1029e01b44ce868f0d3a1b7c36886db0dae086c0d18ebd1dbe0cd48c485ad068a2dec08d828e81e302840a7800501e20b2c7158ea51e76334c75687cf1d7a20fc19a42cb909600fc007838b029e24d439a830910f22c1457686fb0b5a08f2078c0a1029e211c1bd82df05d203c40ca823d9dbe334a0cac78312d2294420f40f1800a1cfc4a087cd107e1dbc7c240a1801e00fc0a780a101e208f405b819503d207c4165427f86f61cb47a240b7a11e02da0cac0a1007e003c0788969062a09d460f40f192d20c540f680f10d3a1aa40ec899d183d03c60f682510d1e1b7c10b8c1e814325a43a78315000a003c01f814f014207b427a8225168a317c6398c011686318c4ef821313b2278c637887d18e231b444d8783126a1e8c390884715222422050c00f007e053c050840506f63b24396884705da0a540d783b2814302840d889690e9e0c540028195103a210c42287f515e23b8455c80f1009618642a640f192d21d3c0a78edf0346185c31d81ad1ec603c4423908f06ee34e47558555055d02864b48315029e16b476f81a30c7602840784195800a1c040d88969062a053c08e8edf034618ec078908f1a8a15b413f8d2a823b25a43a78315000a012c30c854d1d8a3b8458c8af11ec61fe437d87810a8103c64b48d19016f0dec42f899c8143423c68b8c7301ba2f1424a82891a4d003e865803f01e20b9405083cf029e3f8c05b800f023a37dc39589890b5a3dac117872708223b241c683930e5a0d0c0ca422f909609dc83f908a832b3dac2ad8509045e06521a1cdf70e4e1cb40a78411079e3b2423c89c705e108be42185d5108a14dc00f80370f920bca0cacf6b0ab6020407c89830b9e163429940b7814204746fb87271ed6271c90140a19d66001408e8081001e00fc1a3935f26b220cc7b580a10b4617e430085891eda164c2c6811900621e449cb81950d5618ac4bf86e1016e08f45148a1d20e9065603e8e3b011a0bd417980af0626286c0dd822e814304740028833001e4d640ca834301423fc20cac11d1ed64d4c294800f000a3acc07882e50e6a212c0d98081007e28ac5148a1d26aa0e3c08c81b1006201f40028833044a41d40f58589015617e43d081950f5a2b644d18b4c871f3dac41980810c0616241b7c1b106bb046c83a43439ed602041ab860306863db21abc11901d603a4112807d02650d1e0788783001e0c544b482e5023a06cc7b5830f0ff22bdc5778f03068e012c9a680150a2e03ba1a3cf6b061e0c544c48723271a0d0e71281b0861f168c2d691ae85cb04740a783972552001448282d9928a216a08eceb3023908d63a782e4823b00fc11a8005050e03c4007814f254e238c39a82d901f60c3c08e82e58ea60e7a08ec235000a00fc00780f1029e4a9c47182870e6a0b6407d82e5061e20cc018807d109637cc396839f00960cbc150854d0b4620442a7895f1ec62c645898a1115460e1c73f88770a321c041be848303d20472197c84b154e3b145518b1910ee22bc1be8dbc861f1d3c98b8b19158a1bec2d185ad1d090b960a78235007e001414392a701e21cd416c80fb1fb64d54396874f1be50b66471884b0e561d2c16c837b06f225a41da837d0f6622aa16cc72b0e961d7430c8df2846b03c4007803f029e0f3c20892a91fc637dc425861511c61cd443b872b0e4e2c1458680fb00be2c4433882348553141c11d906e846b185473892710702141c11d84eb12be3d8c3a78753096d03ee30b80fa81e33cec674823501e2003c01f814f000a0f3c9548fe30c2a3cec2ca8acf0b2a) (ReplayFast.packedGroup 6 0x1cac86240758066003c03a90c5108e2124393872d08460dcc0a7803f247e04c402f8e7124e201f401881f101d604dc29b801f05360bc41798319062103ae019800f00ea108c098805f1ce24314423872706e600fc30a8539018b0a6c0624075801e00fc50d8b0500ea21244238f27071624d439a887301ba238c01882f7018744140d8407580664312038c5a30b5a15b42ad403380660e7c07880c300660014007803f00ea212c3c88071059e1dcc0758f6b1ce2238c11e8aa680e3003c01980f100ea1d4c425803f01860a04025800510660e2c0f8803100fa0bdc49a873504de01c47b582c11436287c02f8a31032a0a82038c735001e24d401f838b0c2a01c48cb88788503158c025800510660e2c0f8803100fa212c3c880eb0c2a1dcc04082f7126a1cd414082c1816602ac2c481190c050a0642587530ac6286c50f8a21162208d4542853f08a611542458491116503ae03e803103e20e2c09b800510660a0439887350f9e1f2c17a892b04de180c2fc81190b4602ac97b8a1b08a6115498181bb091e03aa140c07d026e001441982c105ee24d414042c180fa04dc0028833059e464c49582f5050321e41378b0b0c06288463a41378b12165417b89350e6a02cc8fd887881e3211c019874501e200cc0028137027325041674137800a00cc14080710b9a00fc00780c305ee012c3a2884703e200c403e800510663f0c87d93150eaa1d7c13782c10b1202cc50d8a2100be297c738854d0b46180408c82c5026e04e416e82c7808614e2162c225063d09be00286e30e0213d4112811b220a410413742c1809601f414f81190156286c02f8e710a9a168c2fc42a78e020a7e30180950bfd0a063a28847000a24147108ebf1286065c7b5858d00d908f65518e7e846b02047708a310a9a06569838872823b1d54417873d239503160da83b2818703147b58f6d0066030c03a8195018a4dbc01f800f01ba2c143e0879103764d640408005106606d408e4195832a00cc062935326b201d40d98081000a20cc48282350bf2168c842854c846b16740628e21000a241442380330b2201b6040814f00d9065606280c326de00cc9ac80810b2200144198075001e00fc0a78aa7155e2a8c51687910f82037442385cd120a388408e859d00db19fc0c9862b06f601b46f2411d8bf2180c2d1813306ae07b427a82250a3a0c4c814908d0182300a06ec38b10960c248a640c5818a0372078c75d1f8503b63a9804b054103762e68033029e00f443087450af615e43e08cd31d7a0b747558301053d0316061807500660014007803f029e0e2c4258309126a1cd443c8b0500be2c4411a8cd31ce2011476f927100e215347b185a31e19030e0198f3b000a3ab4419854680eb00cc002800f007e3c9c1eb89230eb625e478a88d511fa0ecc14e90fa8067001403a8033014338ac74a8840806701d4019863f0b5a1d4449283d71e4e0c543c180c50142000c009878300ea00cc1eb892306fa04c421681c30c7e001401f8a3701ba030c0b2841f0612257c47888d70c7a18c431b9103007a462a06ec0750106003c076803e81431e0c03a8083001e00fc06e80a101db07a40f68f2881bb01d4019863f0b5a1d4449283d71e4e0c54062caa715de153473c87f90c2e158c4af85130e4649c2050c0a10f0601d401983d712460df431f85ad0ea2003c79385c5124a0c5454080c31cf2107c5578ee1145a2bc407787f3093a1eac22740c3946e0f5c491837d007e2944184816081431e0c03a803307ae248c1be863f0b5a1d440078f270b8a2494050856301862a04229893510c1030e3c18925062a00145778a290fe603b4077881d044a1c047b6860280eb00cc1eb892306fa18fc2d68751026210b40e1800f1e4e17144928315000a00fc03e81f100ea1e0c17b80a10ac6030c2a68617018a2bbc51487f90fe638941ab80ef12be049c25788d70a7a23c410d893512b630a2062c2f703e200c450e8a37150202cc2298589125624d447881970e8a194485740c3862a2a9c5578ee1150228b45788ef8814316b418a8e79083e2a9c5578a81145a112c24e80ee80eb001474a8e2b007e003c0f8803307ae248c1be8f270b8a3cec2ca8b170f962a0c4a08a390ee6058201dcea51122334a019c0a112d2001400780c30232031401985ad023a02042cd87830df6107c577856315c64dbc7908935032900ce06280a1010601d41e183d3000a00fc0a78edf01ba00a4019803b112e0b7407881cf0a3503c6002807507860f4c0508083029e3b7c01480330076031444b82dd108a0374061811901e21c0415340f1807e01d41e181ce818b028403a83d3076a003c01f814f047a168c4b4874f062a0014294804b023a0314078887d16b21e0c37d841f15e22bbc2b18ee1269a4dbc2a6890515b222646a540f1810225a43a78005066a0a241a280f900d224ac46f89050716212c18488ab23fa21d2061c0a100ea0f4c4b48315000a003c01f80f102661c0414080c3023a03145e283351d220a241a282c9177201a45ee8441120a05645e440c58db6417c4ce40c3850200140788701014204cc041807507a625a418a814f1dbe15b42dd8029006600ec061833504ba2f14421908f018a0baa061c7010266146c42288630186180a140c00501e21c040508133010601d41e183d312d2053c2cd87830502)) (q (ReplayFast.packedGroup 6 0x13e00287510062003c0a0884f0c320eec4b488b31f26390c58c8b1b16260a5c4a28ac50ce23c6c3fc90130cd60c4c7994047894a18642948031001e213c3a7814105261e0c2b1826d248200141dd89691a9248e45fd88b3052e251472185510e8a1014204840b16322c6c58e8ec50e4219c450481371cb21cdc399824102ba404c02780470b4a16a4309860f06fe1cb456182f105e6284c17a8313104213e408f834084db158c2d180950e6a171a12ec1f1052d08f60188119025608e60f580aa82771d141248ed1065214cc09d853883ff1d3c8458ee71fe9064694a90650277007c08bc571021903c63a28021004e340408b8571012a14da01fc8510c2e23c4019803f15b6015c76687450c7e214447880330ea2003c3c19235028200c407885630032168c0988a35147628e402f8aed140a288454181370016052417b838303e202ac0598e43023204ec203836108a61ea49ad41498e8a321209ac9450e02409428c881d1d9e27ea098c031001e05043f38945052e404a078c0f1001e05043a288f110a23afc868894481e3214447887450c7e28d451c805f15063f5400c85790af601d44a286a1111a0e941d682dc80eb003c17b924126761542036c5810b9d00fe31f885111e200cc3a88617007e24942d6854d00be2aec02b803d026a21144308f6d0ac60a7c371899f2316198a02bc00f0c7e14a449287510b5a185c2a68aa700fa4c9c0a288f10c6e18f442887451ce601042c685931d7e24dc355808d032200a201fc85111e21d1475f885111e2003c4a2923505a20b241d480bc80671d6c4bc88d4801f00cc02b803f001e07c403681ff00ea004c0788615007e003c1c581490066059450c8a39161e2a0c0988f071c56001411c4131807e003c1c5806d126a1cd4229887b080a238c098423994722a0c50c8b0f007e003c1c5806d1d2a3cec2ca8b170f96101409888e3109639fa078c8470e8a4314002823d0e5e03c40a7c941258d03c64238745047a1cbc01981ff00ea431400285cd029e47e4021803700f601b4768800f007e073c11c8e2f02561c0404a810d06360c9418882dd05e203c43ab423d83fe01d442390c5000a1d142e68033029e47e4021803700f601b4768803f0e52073c11c8e2f02560254086831b064a0b7442189030efd07fe007803305ea0bdc7228e2b000a070e74a9192816f16fc00c4075816e01d209dc2491da2385a05bc03f006601b400780b706fa07fc1c585cd029e48fc0028ed11c861ac401b81cf047238bc3808095025603c6721832d12d2043407882df1a0633ac32d8cf4816f00fc00780b707ae248c11e813b006609742e185b9016e3c9c0988005029e025447881c3085a1d142998f97222a1aaa134c00511e23b3212ec0b70066006411e803f00da15ec0e78550827704ec1d9423d87ae0fec491413b87ae248c019814f053647e205bc033016e1d2c3a787531fa63a1205bc005007e003c0f8806d029200cc05b85bf1fa618644b4813b1d2a38ac11e84f504ba3b8451c8dcd026d09760f88a1f150602cc22a858912564cfa11ece2b1d2a00cc721806d0b7e18647e985a3007e003c0f881491da2053c11c812b0e020434189823d143e2bc405982c10ff216242b180950e0e46147ea88e30c2a0b7c197423d8c322ae47b18595053d04ee01985a31fa6003c72185bf007e07c403681491da21e0c09d82390256043418987f915e22bdc7708a3914463f5409b80b30ac600340dac58920ca059209dc78303e213d40da8137001a057451a8a3b14722bb45108a83027506d63c18aa71dc228745408af1027702cc22a87a90fdd02de01f800f03e200cc768814f003206d44b4823d0af215ec72185510d62084c021826902760444125831b0622097405b8c12847b00fc007803300da001411e8e950032158c0f881490ada165430c82a7143e297405581191c86154497085ff09ea1b8c13642a79dc228e4150800d02c908f630a884712824b1c3fe41b5806601b476891e1006600642b1803f001e07c40a48ed10ada08f40da8aa71b9a0a820daca1d036908f651d8a21036b02ac08c917680db00cc03681959ed635aa0a4c033007e00c402b406d80ea01b40d840c5800a031209dc0331da2499a062c9fb13ee0d4c28e406d807e003c019813b00da05241eb89230c6203145964149807e003c019805703e201b41c584f504263b440a78969036a390c358804307663084613851d069603c41a282ea80db025400289051c42211c3a286ef1f2e1604036413b806614aa09bc54d18860a82078c6db211d01d65668033806601d45b040eb8e9e1fcc3fc881d12c20a9a044c75f011101d601f80eb0c2a03c431f80eb11c600fc09b8031109601d479d800f071604ec51d8a1914422c3c43a892b029244141ae82f50b12169a0a4c0f10c7e212c01f800f071603ac47180331dbe04dc09d8a19161e21dc3828875126224ac5608a35162201d41e7814f04763b540d18617035e19947b186e312be03e441c89fa827700fc97c800e81d703c4075413780ea339207fc92b126203fa087c1f10236084c09d8b7681e301d4087878501e200cc1e7800f007e108c7a1832b06e60bb418182fd253a0ecc27484e705ae0ff4776823b11c213f40a4410f80ea3cec2ca8533007e16b40788f6b0c32043a078c0331e4e4312075c0331312) (ReplayFast.packedGroup 6 0x34a2172c21d015e0e7a164c58904d315b4299421d829e02bc07683bb109e0a4c00283e50c3a0124113935723ee290c8e484071e3601f44a285a121421d141be8b5d168e3cfc10e414f815e03b40a08feb255a29d406ccec5009f1294860804e815f03b40a780af009f013c4e540af8272213c3a78969077609a44598b19158a1bec2d6856d029e04e43a789690776213c13488b316322b1437d85ad1dbe168c3c18315079a2c4c78d8a21142203b40a08293000a15747b0872904664a0c483803100fa0f8c1648721264e1e943d380d9015d0b2618a800500222d5c1c391f10edd09a600282690c32241404086170cfe09a430c8f6a84d312943a789690272001417288df120a0b241348b1885cb185c0a7913302721e341198a7504d32b1437d85a30ada1a32119c72b0e4603b40a083bb109e00141b287c70ed5053e3a78969000a09a41dd884f11662c6458d8ec505c903b61dd884f000a03b411989690e9e053c762826911662c6c172cf1326ae0b2e860857284d3185c30e861f010224143c3414f84661d3c4b480ed02860eec427800514ea2c64956814f115508ce3e180ed109e00143a98e7b0ac63f84623814f880e237c7c440ed829e03b40d5414f828a0eec42789690e9e0d7c0a78b191d8a39ec7398e7123f1053e8c788b281db0b2c1dd884f000a053c119840523923fac203807d1916089408d87c31eae1864076804b155e3b145168b1901ca129c459414f8776213c1be83a7080e0d8c53a8ec5029e3d5c30c80ed2469053e1d38407029e1d747e3423384d21d7407d823284d31864119c14f0776213c11988af11be02f20a7c72b01f6053c13482cb8ea61f0a134c72b01f6053c39683bb109e001413488b312be39ec04a8810854f16f44084269909e08ce73d85630fca15b20a7c3bb109e25a43a788b316323b141349234827300144a0823314ea04e417282cb029e213c1dd82a685970b9439f82ca85cb04e40028ef085ab04fc5238a3b048a386c0b190dd00023e7209cc13904662c6400288df120a23c44b4874f0592003c1df861d11590b264278fb2854f41b41b142418c3e2c82119c00512821cfc11989051bd6001411989050102288476289410e7e38ac1208e43054e3b4c4159081219a3564986810715520bd4164858912f225d43d790c11da2043408c8aff01610a9e0028233120a250439f90fd04823b1416a90c1216e001411989050102250439f82a70b463a546748551140214741fc885a854f0eec42782411d8a0b5486089691c86285c0028233120a2b144a0873f24da0a9c42d82e506fa158c1b18fe714ee003433890d103550b9600289050102250439f8ebf10b619fc42983fb036218ac4ce80c485ab09041198ac50e7e4d0c02d89690e9e0b541538005120a020473390330cfe185c7c942d5909e001411989051282168c81b885b131215841be931f26890906119800504820b541198e6725bd0b5648280811d8a012c2d68e790ea21534168c563210909067158005046624140408a211d8a250439f8ed3105643341838ea51402257c4bc840709e6090416884b903610b4601882699ce239ea120c3bb0286089c3124233800a250439f824104663b4c840858904d20d7a164c75d0b964652134ca2105ea0c1c75281f10162046413480311dfa02ca134c05b0b9645da119c2410466003c1348572858b04fc789867113aa05f2134c2691d8a39c496f42698466211c1344233800a250439f823315160ee40a1874f109e18747ef8b1b16263c4c78d9357051342941b442338482001439f814f12d21d3c42783bb058a0a2416482cb0776213c4b48a21000a2c4c58e8f1b152a0da41b18f23002638ac9278ce9246a0c5425a84bd1d2a110c11942cb800a101c67442898e9e25a439f800505123e4c674428982820eec427874f12d200144a0873f01f61ca4395876505960df41c1888d11be22ac5898f1b255a19e43608e4305122522165c1410776213c3a7896906ca3ea458e88ab0ca61a04015803115a10b160a783bb109e1d3c4b48005058a0b2645988ab01f6237c9b542c58e7e2b140a78969054e101c7158005128249b41dd8a2116263c6c3e392ad1e46004c16287cb0f9a162417a82d501650b16562814f12d220743fa831524690a9e715800512920c1c40e8e470fe909065628ec5000a250439f81390ea20834007814f109e0eec30c896911662c6c338824122ce49b47ab87e719d109063a88ec5000a16b409b85431a9233a2106c7510c3601347d885ad026d04e60028138829f00143c540938ce228d400782930f061b9c03ac0751395013e002811f128a053c14b8745094a003c0a08031109e18641dd8753041a28d484388df115e2c4c78d92ad1fd633a43c180930b46013a106c3bb109e2c4450288b3255a25a47f5414f8e8a001404089051ed6065c87b8ebf0cfe00646b585d510a618ac4ce89f6823f12940078005023e02044828f6b0cfe35ac30b86310ea225a47c9411f801e07c41c18141006205740078407070605040028a350ce22814956836110a223c41da803f006623640a78075800a01d44a28093000a01d43c185a30b7e1d140278c848127390c76880190e8a18142bc857b008e0eb435082dd025a024a03acaf7150e29dc00781410f060bdc1c18075080e420c10685a306c21c4424b84930ff1))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc1be8e5f1c36142c54784bd080a32c41c480ae86c7129446788c70c2e18fc09f897912fa0c54492822706c2291c5218a11146e15b41b185a30aae03bc03e836983a6334a1b1c925062a18fc09f87610aba007494a834902c60584001803103d2489c7b68e1e869300941a44361924a3e0a1a5d0c911b10d261be8ab1015e0dda1a3c139109a285c9a44343862a0d062d687f885a325e44be895f062a16b41a0881d0fea2bc477082d0868325f44bd89790b5a0c5411380810ea2257c02682d1155e3b845168af10e9a03bc3fc811900fa1e0c2c7859a85a316b447d80810ea239e41688fb085ab18541068ec505a90cd62858e1a865f020447d89f682230ccc7e98e2702210cb6105803901a10c969be938285fb058c174c38907a2406209ec13d02864a42152c081125624bc4be9224854324d41c2884d01024c144394297805a168c4928143052e0ed475c8f811b92417214bd0331ce614d40168297029218b4314806d0baa1dd214bc02d1ce614d481982970b12477c2d18925131a1fdc5708eb90376417214bc7270e4625f447d88d48333158c1ee8297033218c415c807d0c7e14a40078293124a06ac0a080310542280c3b98a3522d9066614b807d033218fc294800f0526249415282a9828200c40a8c1510fcd0a9631f8297001e06641c2884d05260f744928563005a17242d18735126a0bdc5248b05161e06ec1218a8906563ed44c684f11d86101479a4297801e06641c2884d05260f7431f85630e8200f439a8935054a29247b69271160a2814121898d0b2241543ba8b1f012e020c0a493490bc610ac36a86371b9d06662b18199052e0a960d5800f07120f7431882b9109a0a4c31f87410e6a09dc5828243131a0524938429787ba18c415c863f0a52249403e829703560a86007884d052605041c480311fde09da14bc3dd0c6206c431f800f124a0a5c4c6814903561e1408d807d0a520a4c0a0803103d608744168a1f15b90a5e0d8811b00fa18fc294800f052624942d681ab028200c43d890968467003c5539329035506662b181990c2e4b5496f863f0a52003c4268293124a1cd411985ad0ea21e0c746854c84670f744c6904f0656104c3ba8b7509d20aa441985df0bc611cc372811b125e2fd20ccc56303324b5431f8529001e0f74492856300fa08cc14b802d1ce6168c29c814912be26343a882091aa50a5e4268293028202640188fee846714a400782930ac626442e4903102820e24018801d0042280c0d18a35070208ea0ccc63f0a520f74492856312fa434c46f814919d249c403e800f109a0a4c39a903302820e2430a803114064aca0a4c7230ded047e29485630b924ca43a0404f815e00144a28825000a2514057800f023e0a9430e936311be4c8c14381490cce158c0278aaf1d8a292c58c8245115a25a473741499576017c027411f815e00144a288f1267102be0578005029203b4057863f023e185c1af846714ee3c4c9ab84a4823f02bc076863f0ec20014898869900c22ca2076c005015e23c408f80ed026302047b5867e81db04c40769235015e001408f8f2b02860ee430d804d05d104c60578005023e3cac0768131077201d4106413181da02bc002811f1e5604e404988510e8a04c44e5411f81da02bc09c80050c2e08cc0a082a1023e0bf41da83251fd61d4403a820d026e066404980011da223c4428874519a60a5c958407582722abc5568a4b048a01d2192c2fd01da185c11982a1076a064c0a0804d048a291c5218ec51e36498c09b42fd854208cc00280af11e22144019803f0772091479e820c823f0a8411981410c2e03b40578005080e0e0c17e811f026e2a9c78d836120920ed401f411f846603b4026811f13950bf605788510e961d447e342a18466185c07680af0c620a8400c85a305fa119c53a8ec51f621d446b542fd815e0b9600282e4854302542b180af0c623eb4119861701da001415082e5928a43da150c00508ce29d476282a10e961d4491442338c2e03b400280af11e208cc3188f89080e19cc0a187db0032168c67d8a4714863b1478d92631f6108ce30b80af0466050c1dc804d05ca025404b82e99ee20832172c04d0772050c7ab861701da00642d18f710a9108ce00280af05c903b60578005124a03b45578a4b0466185c584863105cb064c01f4233827203b45538ee115e22abc5168a81155a02bc4928529000a23c44288f2b0f061d442d683150fe60d5c3fc881d12be4d041198f59080e267c03e82f701de02f424e8ebf06fa24ac2264233815e2494002932901063db414f8701007a4e4406640ed81da39e47ab80ed015e39e42b18233028203b43a880af124a16b473c8563062a04e43c18529000a23c41498a2b15e22184018807d070e19b409a8a3b0fcd08ce0a089250a520a4c430821d806201f4505414f8542203c2a640eda1fe02be14980ed028202bc0a7879105ca14a40258233154e290c738821d19ae1bbc4308589006201f450181b114360d72119c1411e364ca4941421d843a0b9430c814f00961d4c05780ed02821e441dd884f05260014738854d106621842d1803100fa006c28a8a77116622bc4af88df04663e3a172c14f015e1d741728989044e4d640028905010203b40a083bb109e1d149b48e670cfe01f429c81770c2e007400f8a4723ee157450884050b46) (q (ReplayFast.packedGroup 6 0x15b41068aa7150202843c18935083e01fc8f38e27227e032a01dc97912fa03cc096803b062a249403e82270ac607f42b6403b92be25f44bc80030076024c079812d044e01f4492831512e600b42d180ef145628b450880df14e628c457c8a910ec24c843fa8efb1e4e242440e84f309ea39cc70c8783126a3a0438087f914021c4446f88bf06ee1cd48f441fd8b5a201a096c0f3012600ec001897d025a3eb40fe8093025a000c7218e7311f6020401d89731df646fc03186b100b23dac01690331d0204243928f5313fe0bba0fec14307724c8453b8f13140d04b607980930076000c4bc897d025a232c46388cf117a07f49908a751d8a083425241fd9c8639cc77d91bf1d32482c0318059041a2a9c57181fd0e4a1e04715853b0e6a479c49a91ac83fb08345538a811c862d5485b831b23ce24d44aa82ef1cae27fc0f78700825b03cc049803b000625e44be90dd041a2a9c78d8ae326423bec7938e7300c61ac402c812d0e461d5c4668377239a42dc3c1873523ce24d43de85891ce904b6001897d0076024c079897921ba08345538f1b26423bec73986b115c62a0430d897312f6022c1be8399025a1e04715814d0e6a479c4ad89350f7a33e489e82e317da34fc0519302825b000c77d8e730d6201640318f27237e03cc049803b12f225f45aa8e89029642dc39881730f06394c49a87bd11b204b472b89d301462fb20a6c7250b2639d20a5ce4320a22d52045c051003a3c9c77d8cb1085a46fc1b8808b0d5605c40e6820481171e5404540f3800648d44bc863f124a25f418a800312be03ca049c00312f225f44af80930c7e48d418a892501e716ac06fca2b145a3b8457c87511cf20d0c3c185c8812725f400189790126037c650804d041a186c5578a4b02fa03b60a18d1c81bf037c4be8003194239cc01d897321ba44c47c58925044e009468e884d142a15b410781fd005a3f4429a40df92fa000c6508979012639cc01d897b0c2e233c1ca884d01be129418a892500fa089c9ab8a471422167a06fc1430c2e01341068643155e052c5258fa30302088c1014093810223ec0d58ca11f5a2b7c68e814302ee291c7628f6b005a19fc2d18617201618b201dc00312fa02bc4788851073a02f2001c97912e625f4001814d012600ec057885111e2013c3a28075006207c405a80811ed643dc0cb867f0a72250c2c688cf2486008407940b5827e08345538a37256101d6027885100fe4bcc7b6803d0dfe08348c587d1154e01d451b83b50692058201dc093000601340a689790ea225f401d83b907120b5451f8a751d8a04dc30b809d9ed6485a01dc003029a024c05a916b013a00ec0f88031071604fc79d87730b2a059451a805f01be14ca01dce27007502e605c820c813b074c01089790006053404980b522d61d444b9897b206200c41c5804d0ac602742d1854b1ed602e65538a37037d02760138e95013a3e642cc894706a102d64be80030a5225e43a880930f061cd4190895f12f625cc0a680ed11f602047b580190b4602e405a4321852621341dc92da816b25e40a6895f12fa25ec4b98003012603b47b580190b72168c3c187511e4e02d40e1812b242e185c31188cf1f623b8457887ef202a164c7cc80f31fa1070e09f816b03d23a0c0f5807f1eda47920b5c15d02c200c418440b59e4e25e40a6895f12fa25ec4b98003012603b47b580190b72168c3a8837d0716070c190816b1d66175c05a4321809a2bc428588272055070e7938979029a3dac00c85b90b4623ec040809300061d444b9897b12be04ac0b58af11dc2249a0b5cf6b0f061fbc759901506f2164c7cc40ed8f0604fc0268751041a186c5538aaf1dc228dc5258af1048a05e497683b5077212ac380812b0ff21fc42d1881d0bfe3db42c6859300623e6455881be812705344bc80030ea214a44be895f001e0a4c076884d02820e24049800102d61e0c39a8f37231a1ffc5778a351f5228fc9a4849f0ff2168c00c92771ed505ae4be8003029a0c82049c00f12fa05344bc80930f021e0c721834714ee28143388a7f0385024e4be8003001e03b44268293029a25e43a8852912be024c19087351e6e1ffc5778fa9147e4d2424f816b0ff10c8600780ed109a0e240a090a506ce281453f8a770ce238ac0e1c1c3001e0bd4752830726761fea049c02b001e03b430a8389028214a44e58031012628d40b14093806205044268293140a280c9a4807b142d00ae00780ed0c2a024c8a1802b0062074c8fc414d92f2000c3a8852912fa257c49285ad029a0b4400780ed0c2a0c8473c854d0ac619641a5834315e22bbc1ac8735023d0d2e0a082930e0e1e0c5508741160a00c41d1432181da21343a88529154e3b8478d932915e24d2484183430f02157a168c20d1e7a2a5a0a6c003029a0b44318414d91f625e400185ad124a25f418a875112e6257c1a5800f06422b1450883430f0606c41c388231d4a0d5c0a68ead203e033a190c00f010229d419080ed109a420c9a485291cf2107c55387812652157a1a5c2d10007000c47d862d0f19000e31f876112f225f44af836321ba44c418a892500aa0dcc1c08f2700060ed41a540038702089c18a813f1c36291c521850b142228dc54784bb097a000c0b1815d086e0a1a001c00300623c040774381827e02bc1bfc3b9087a28fa1b9c025044e) (ReplayFast.packedGroup 6 0x207c49982f70126249403e809b030a1eec39882c8813704fc002809a846b01f4002870b030a026e038809b15c1047e04280b910a21d843fe82350076024c03e8925010a18fc08f820f027e00c405c8851000600144c6895f103e15b4038809b146a2b84209824706fa0e840b1903f2529091e3a2878300fa04fc01882650fde1c143898ab71452091a132c7450f0604fc0188af115ee0874781870b048f4174283824703d2404c1648d74848f120c23f892b05ea1eda11ac0b910a2000c00282930469026e40f878315da026c38a87ee846b108c7dc420f817202141af411f8172021428140b9810a02e408f8ea10aed047e05c8085023e28d409080850c7e00ec001800500620ba40df411f8076024c03e89250172264400188e7010a18fc08f814305260014090803105d206fc0f3ca0314321c2c5878aa0829b008481841218ada477a08fc08501721d8470c40b9810a18fc01d8003000a02e479383d1241a108c01882e906f600942bb8615037e4bfc34440b98076000c049807d124a00144c6881f12be01c405c87f515ee2bbc7818ae301d21fdc05283f08173000c002898d010a15b42ad85b5131e261c18980b91f1639cc29c87250de21aac06fc5930a6902e60018005131a024c03880850c7e050c4268293007601f4492873512be00c417480990aee008c04d8ae107e2061417a812081372bb450187131aa5026604c92ff037d024e04284a4801b19b46ae400187ba003c2948ee114720d642a58e590e6a003400086170ee6068c17e8144810b000c0028987013621443a280850126390c05c879501be047c0408f6b032e43dc7cb82570a7219fc4ac924308f60084209824703cd047e01d8003000a26344c3809b10a2021405c80df023e00c40498e430652207c3a2895f029a104c107820d016a2abc0f58a4b047e141c12283b509cd083e0498e4300060014194895f131a00ec04d88510e8a021440f80df130e02e408f814d08260bac1ee824909ce11cc822414d806200140f880b5001e09247688141021a046409584fd04e5047e3a280bd029a3afc4ac83a681bf000c002809300760214194833b131a207c3c1809b12be237c47a88bd023e083406f8aa700822b8c2c48f4e823f092476880f10fd5037e3a88005009a083430d8aaf00be3b845258abb15e2438c6a985a30ab6044c2b18669025502e6049808501361d14428803b000600144c3872f117602e2049c0850136000c002898d0ea214a401d898f12be249403e85ad1aa62bc45778ee10a96158c2ad8e7b00da4c9c049819681731d1400283291c86397417782571d7e0a5413289590d760c4489e834f053d021604d874510a200ec0018005131a38ac3fe8085041e22ec06f8329000600144c6803b013621443a28e2b010a083c3fe88bb01be0c4c2ca80410062065c294895f124a01f405c881d267e253c0f880b5001e0a4c0a0815081bf16540cb80410e8a14ec0188e2b003a008400f92a505e607c426e80b5034502e62d690910fea2bc45778ee1023e024a04dc003000a26344af80df01364a2c79d85951c560c1c3e792a5240e207400f90910ac640c204dc003000a26343a885290076257c3c1881f0e6a026c1ac8ae515e20fc46a987f10b5a0c4c19d409b8076000c002898d12be003c906803105d202e4026892f0e6a1d4429480051ed6156c2d18d5315e22bbc11a8ae30e3e1fdc1f8809b2141037e0018005131a1d44294803b12be0b543c18735030a2b84572805f15da0d646a9800f0b46037a16ac003126200ec002898f131a3cec7158773010a38fc16a831b0ab63dac473819f006207c41a0800f1e0e3a2430d85ad1176376a1a0c84d028221d497f816486371dcc3a885a30b9e3c1c8ac884d080a0c6c2e48a7924690c6e0f88fcd269d0b567158f3b041e38fc2ca8003126200ec00289870d4e1a4c9108957267e1f4c2ed83032062477c01081f1043630941d88f2721850b4e1498f0684d710a48ac420f9192233439741878baa179c2ad403b9eda00ea068c72504d500ee001800500760342096c5a31a8503ce3a8834081a321f426d8822810b232c85d403ba086000c002898d01e6263c01d881f12be42442b1855b0b9e0214353853d0ea21e0c3f88aef15c62bc47708529007a061c430873507e206641ac82f5041a4a4406680d12622085c09940f3800600144c687510f06257c40f803b0fe22bbc5718af11dc2389c3f182f507e2272c1068196814318c43f5403b800600144c6898f12be0c4c050807f1c4e00ec17a80cd003a043426e82ea8077000c002898d12be263c0508e2700760c4c40f878301e62b841f888611396065c04a804d041a186c0898aaf1496438a079c75100be2bb43f785a3245e037e2ad820d1ed502861898751000a16b46a9808315e22bbc7708ae31cf2158c2ad85cf0b060bbc17a83f110c100ee1898003000a26343a8898f12be00ec2d68d5301062bc45778ee115c639e42b1855b0b9e160c17782f507e2010201dc039000600144c6881f0f06257c5c38e2711d224cc27e93110082239c599879a8007000c01d92d48127083400740038076000c4bc897d12be158c7b680412622024c05083850ada1d449298ffb1eda0c5420f90910f06207416940a19eda020c182832c812725e4001803b12fa257c593800f26223db402085630072))) (q (q (ReplayFast.packedGroup 6 0x1cd43de878308c2119c016446180be158c2b6804908c111a60248e7b0ac60d7c230c54b247a4df21efce6300be012403e8461027e050c23487bd0e6a39ec538856307bd11a603e804908c204fc3c18469005a017c738809688d304fc0dd84678b460e3c0a34461a2361ef438c871b1405117e00c85a31f62430430d8a3c884b1d4c2f0842488a307a40f884110905011609f8a0307a6011488e444f8c3a428a220c84d015d10f639a800a886328e402487e7001d10b651c83ac885704fc024821c83cf050414981e71469109e7988aa0883f18b43b08f27052a055400288fa83a3074430d8e3c883b23e42b2441b8aae154c2ad44198ea208347d888fb0c2e02e2183c2c514ed09ae1da84f0833f28d43f340fd94322c3c43b400b80160a4c2158e2b0b2a3cec07e8e9519d2464c99f8547033e0bd4495894103e200c41c18141109a1dcc0b28a35147628645028a21161e21e43858ed71dfa44145018701009615b416040fd9e761654005842b1c560c1c0cf838301fa43bc16a915904d607c420283c3162e112c20d84f309fa08fc095828f0dea007499b43c395060c6e51c87e6859f04ac37a40fd80160c1c0cf814107060a4c2158e2b06360bd47528efd03e200c407e882d0656107c16787750a52006c495884f221e29dc543845508a60d9427984fd080a0ed411d84e681fb0c1c0cf831b1d4a00c40f88efd05ea002c0a0829301fa14a40258eb5043a2abc50f8e791c1602ca18dcf3b0b2a38ac8c98269033e3cec2ca8533009614a4416800b0ac617d473c8aa7265222d2183cf3b0b2a002c2158e2b060e397495e8acf16ea481c8c9801f1256253c038881d2062054c42687730ac615b447387511cf22a9c7708aa315e221c438387f2801710ac7158e9f00160c1c95e8b75240e009c00f92911e7640c48c98ce90ac615b440e89612121054e7b59030807701240f592cd1eee0f0a005c19f08562f7c00781f1006204fc005815d08562f7c0f884231c560df41c5831b053e1cfc423802702a60dd490082f3098e1384449894d1282086c4b08c2f086a30fa005c00f08562f7c01881f11c563a7c03e8423146a28ec5768f731442002c1be838b06360a7c4238021004e0dd490082f305e20ed418982f5204e02ac05981190b1200ec1e9842680771c6c03880ea801700ec3b9842b17be108c00585950e7e003c20c80fc8017002c14f4419946a017c63085630a6500ee50c8b0f001e04fc2158bdf006238ac74f807d009200ec2168a19161e28ec336870b0e3a107201dc419146a3dcc007813f085638ac74f8049084615b4818801d0042007c833920102fa156c1da85bb1d920dec01d872b10ae191488e4419946a2c4402f842b17be00c47158e9f00fa003c024852907a61c5438f84310c36083441687750fae1062218c03100fa28d41e98a19161e10b638f870d083b16540cb841d10f110ae715800502723a5407e85951e761dcc8c9933f0a8e33a417a892b033e0e2c0f880310856003c026813f02ca28d451c8f731506115458b848b091e05da215cf3b000a3a542ca854719d2067c01881f102720e2c3b9842b0282408a215c139109a420c0cf424192be000c425824088531d4c1df861f009a22bc58c8b1b1d8a3c4c860814f027e335a213c56d20610f1e1b183b9028610f211bc0050c7e23ec2bb862d00c22ca405c41f7811a07dc11b42af878e0aba08bce430652092476881168843258493e441f865611921e4c61924823f547e98ec516320f2202bc8f100ae434a20ec595125624c474a933e88333b048274235802208d215ac61b056908261048e7a881748dc007434187120d0206ec73501b910263a991bc87fb213c91d43f9a44e389a105d13f041507f602581fc84831d4c120423d847a389a078c02501e10fae194888e87b31d4c95743d791623cea1e9c52925dd0f3e0f887d087931d3c7fa43c380fa36fa1d9c04920010ec63a78fde875f333c05742a78eba0a9a01fc03f0c6103fe49a80fe82ff25140bf43ad8ff6003a1d2c9450d890e8e1d38c8a873b02bc1ce43a18f264cb21cdc41d015d0e661df92d2872b0894970439385ae48521c7c04920b90e363ad918086e71cd48a74363a64202ba197c003065d048e091846886a3423c001411d8afa04721a5ce431d6d0d260018e0c868f1f847f843439c2a328218dc383247d0c0e94e846a85fb46ec05742d7880e157a16ac2f715ad02ee05d8e7a85a724ec05742c39c6e02ba14fcf271f810a56001885c84e7000c289426580063c52123c00311a908ce4c98002841f1c0c04041558006234a0a4c003029103ee30e80fa81130f64044414d80064d0208fc155207902e600188d68137000c46d40938c7e0f7449280030c6208cc46b8e79033223d2005c37d006207c4005800f0c7e0a4c0a085290126249403e8a032615024e005800f0126414c722409384920f7400183f92665002e005845f25e23bda005c00b00fa00c41be803b0a52024c51a805f25de39e414985631e4e0f44211814d06f5024e09f90ce810b04fc1f5403b8ec23864978907680170df4169800b094a04fc0f8803124f643b2005c1f100620df4001800b1e0e391485b83290606414c1d882d705860f241fc90771d864a3c10f9004800702143b080b910a21ff401d820f023e021431f8031000600144c6895f0f06) (ReplayFast.packedGroup 6 0x26c5d58101114a2ee4268821904ce2e92080c63f0b5a0e343ad872d04e5029e04d81ed175e083c5dc80a7174212b425188a5173a2e8c05c81e504aa094476880190202060a053c0a70315092e05782c3070a101c8a9421188da11d45cf886b176d029e04d81ed04960064094820f1772084405383f3175e095412686970d461a9c0f28ba3094e2e74151834500f20f8428e81c51ef908460358bb104ce125c5bb8ba103b209540c5420f83da01ac5d88003041e2e941338b7703b20954007818b07762e82107c0030252093c5d7409b825207b45d78211041e029c04d8003049f277c5da88a11742092c1f9818b049b0fa430f82ab21a90846094824d0422029c268809a849b07b40358bb10992135426f8ba504ce2ddc0c581d904a6040c175421183da083c0358bb104ce04a45d78ba104322ee445282110571086659e8b3b00063bb427284dd1142228c4538bb513a6276c00582eb01062edc5d987830f461ea474580b0841f01ac5d8826716ee076412a82510316042c5d084931739026e5dc8129175e083c10c89eb13de2ed444e80b90136092c0858b9d1c8e4d7210ccbb9041e04a45d7806b176e08644fa8bb5113a02e41f9824b018a042c0278b9d10d6129c5cf8457174508665dc8129175e01ac4fb8447043223ec452896917423f4c125c259031508660358bb10caa17445d3420f82522ebc0358bb109922e8445282b9017219544f589f5174e1744223412983da2ebc0358bb1000a04a41078bb9134a26a44d689b1176e2ed45d98ba508020d4c26484c30a4e2e845d1846f114a2e7c1ad829e841f00140358bb109a22e944de89c5176e2ecc48d8233100104a60358bb10dca00140f68baf1756083c5dc800309c613445d08ba5114226f45da8bb7123619f41198129174d083e5d58005175e01ac10c8bb083db2ebc0358bb103da001410786df0dba2ee45d5821993622e9426484cd17422e7445287ed1e1d083e0358bb103da1b94002869d0d1e2e0c131825f174a2ddc08986db0b862ee411089a503562edc10b847482272e0c0358bab0dc2133c5ce80e3022507b60f686db0dbe260c5c182251c860e520f6c1ed175e01ac5d88bb9041e229444e8ba1176a08645c186e104c6029c4f589f5176e111c5d9858900d62ec412f8b77175a21bc2e185c1173e08943ec846d098e12fc00582eb1e5e020a10cc89d176a22945d083f70dba086436e824b1cce187c007824d12d20f8c41982a3228d092e8c889690ab5086681791d6841f2ebc0358bb1041e23ec108c64f1759083e5d7806b17622ed405c809b0cae083c1088b830dba2eac10c82590a55086636e863f049616b41c6421180d62ec4131825f095212c411180a716ee2e8c5ce83cb068a4042107c09b01721a74347806b1762434c1e8820f1706098c12f8221014e2ddc28484bf04320e4c5d1420f8dba137c5d58b9d0fda3bfa0f6cbaf00d62ec4107821111e23cac428814d176a055432b876103da02bc142809517561b842d6824e850b01ac5d88baf176a195c2d841ed8d3a1a3c0bf83db03da085c5bb423191e2003c05790d284232ee45d7806b176222745da89050caa18642b68ba6841f1b7c4c18b83044602bc007406b8422020419e820f00d62ed44728003051a2ee44d58ba480d7083c035828516ed01ae19e84650d6e01ac4428b9f02b7056c5d6420f867a001411884650d6e020410786cd0d9e071c5d78739175614fc30c8ba713ba403219ec23108ca02044f689d713d227c43808bb317722ed45d2876907de0cf441481c715f62bf400783391f9e11cc34388eb092213d41c48ba308c62e7a239c89f113a2e840c98bae84631194040823113da275c5d98bb90fba2eac2ec85d308f908c623286b7010200143378bb308e6207c5da806b110a08c44a78b9f00f243241c1800e842311949c085f10bb22ecc5d582110fba2ee448d89d70da208ca108d3810bb22eac2f28ba90afe17c45d9846504222ee440b86cb08f20ccc2d98005156627a44f88b03176a2e943b4833d105111e69c085f11766179423286b7010211e43798473176a01ac0204479a70217c410885d908f21212108c4650d6e275c1088146890b0cac40b447988ca00144eb89f10e022ee45d2822509222e0c8358ba288cb002c23c80810912119424584850e022eac2ad8019044a16b45c1868d038e06345d7448b88ca122423c8bb701022cf459d8d6b090a20cc3808bb3088e1ea40e3800f0c0e05040258f6d06ba087450f4465891211e45db8081125e11941188bb4891311e401684858bbe174c223cbb3176e3f2c5d442318102100c11881cf00e60b6e94a8bac846308c45db828d050a2e945bb8447090e12141cb80af082508c62018081110a2eb45cf929502b601cc1188b7680d702044868003177212245d989af00d6100448b82db0efa0a3410781cf2625122604087790a5d11f68328bac88cb2684472846488f32edc2f285f117523f2c5d9447391ca269c232c00317710f663db881d102620544af85a307b21192235d1df1cf61d3c0d2846b094a11a4860446ba3be39ec471874f0c3a11ac0248143077a3b94432446b9cf61cd477d8423243a459449a8de888d318744718aa71d8a191c58c8ee310ca119e1da8efb218d11860dd805f0092053c30d8325864a3ae21efc1bb00be398c1ef803108d2)) (q (ReplayFast.packedGroup 6 0x26b45d989a9176a1de42878797001501ce04384f300f601ac5d8807916ee0a3c3598073086e2e8c26c84dd09aa108c5ce8bb917420cdc36389b1076e141454f8a7b0dd501ce0358bb100f22ddc359807b09e60a3c0438413174611fc0ea83fb00e63ae40f983a7149a2eb454d865b0cba0acc5d38bb50af2245a039cb7708262e8c0ea8b7500f608fc10f806b17621acc59e8b3b0136033c8d881f51d1e061c0398a4f09ca2ecc0e58ad3177226b42b4409b809210ac03e8a2b00e2039a03cc08700f62cf459d81e900f2081c101841302060ca413d407980d62ec403d827517061b2400584f301362e8c21a8439173e2edc35f80791236256c44280e1176a038e32e8bac80f301e427540e180f601ac5d88885176a270c07181228137002c043807b00d62ec4211809b02de081475c8bad173e196c327865d088a0e145d38baf176a2edc2b691010bee23c204dc42303be01ec043806b17620e0c5cf83fb25e20ea416681cb01c2020c04d8905176a15a4071c3ef15962b4c7e78a3311de0adc28240e184360cc435e8ba8810f13cc03d806b001e06940d7823b051e021c0708ec309d6077c20982e707062e7c1d4829d05364cdc7b680cc81c301ac5d8807b04762e0c36480e109b62e8c0eb822b14aa2a7c52b8ad314a629a400784f3010e2e841ad8b9f051e002c071840d08f60acc4968bb681c710e45db891b0d7e256409140e1801e000c42784f3010e01ac03d823b051e07a40d28141036206bc273840508260e0c5cf8367075229dc14d8671075a05847b6918a810f01ec0d8819307ba01e45d784d709c203ec39482ec80f701ac5d8806500f62e941318b830316040203dc065001e01ac5d8807b174204045c1825f16ee021c5dc84c5099e2e8c1ad8b9f05d611b40b782130105021e0358bb100ca01ec0808b8304be2ddc1ff8129010e26b429383531765021e0358bb100ca01ec0808b8304be2ddc0948ba1001e021c5cf835b070a0e0c5d181ab09822eb45ce865b174e038404a91ec81c31fb43ef8bab0bb62eca043c06b1762019403d81011706097c5bb812917420ffc007816f25e20ea416681cf23a6241444f8bb480f701940c983dd0996131c25f8baf17722e7444e8bb5010e27d41768bb30fbe1e4203cc06b17622e9403c806504c6062c5c1407980d62ec45dc8ba513621b1c0848b83051e01ec070807915322a7c7de8a7b045a1a143754079977204245c1806b17621b1c08580e31746075c1168a5715a601e2085c18f0de901e60358bb1177226c415980e3174610d45cf816f00f215a2071c06b176226c415983b509a62e7419b87e90fbe14145d983ef07da2ed45cf89e702de0dac978813f11e221fc4828887089d038603d8bb9174a04245c1806b176226c436381470666466c5ce84ed0b46172c19b80e115320acc28282b107de0fb418b8bb5173e29ac1b592f114aa23c47cd822881c30ce47de896f0d1608b203dc06b17722e945d889b10d8e038c03d8a99153e0ce453d896f0d061baa03dc14702122e0c0358bb1136201ec15940798c9a01cc03c82da80f72cf459d879106560bbc1768b9d00f6020c21180e10551038e0358bb9174a04241478b83176226c436383b50216134c5ce833701c61fa43ef8bab0826108c5d985d50bb62ea45d386af0dd62b4c519850507de0fb45da8b9f13ce05bc978814111e221fc48288870caa428a085c06b17722e940848b83176226c43638ba309da042c564812380d62ec437586ad1759042e151891903ae01ac5d886c707ea0ce47de8a6712da08ac1f3840e821301ac5d889b109aa09d45d18b7703aa246421b82b31532299c2064103806210ac03e8a1f015501be05783b9070a2e845cf806f07c1026e0058933176e1afc4ac8123123e0bc2043c4cb098e12fc1ee8bb912c22832037c2bf0755019604d806b176201945bb825f04ce2e0c5d2818303c60ffc12c8255010e07840f2806f039a0714339802d02160baa032c09b00d62ec40e3867300ca07640ed81df03ba2e0c037826304422e9400c83ff038a05b4014810905d5019604d81c70ce62e9c33a8bb50eda01ac5d8816903da083c0e2806502ae2e944e1826307de2e0c0c1825304aa00640858103173a01bc19b860909fe2a7c54e8a7d1f9e23b43258566841f2eb45da806b17620ffc1fd8ba5173e270c43682d883db2eb45da806b176205bc5cf886d10b63e2423a89c31749071e0358bb103da2e9c5d680790cba07342018bb482d3026c3398675176a2eb40b4816f173e21b473d4157813601e45d3815703ba07b433a81c7176a11b423a821110b507b60358bb10cb62eb20e3c079037a05a610b82132569055e039809b00de18240b481db038e055c33a81ed042e084c35e80cc83db2ed423a82112671078e0358bb104be2e0c26684c30306078c129827a83c701ac5d8825f1706130c26686c2813701ac5d88baf03da0864053809b04a607640f181e116ee099c5d284c9041e01be0378073005108660358bb11706098c0ba822104462e945d084c7097e09ea094c06b1762142423a89a5176d026e053812901362eac00c821909c6135426f8bb9173a1fb45544219975e2e8410c861d114219f45da42198572186c86e420f975e2e8409480a709a214345dc81cd114a0ae20c1c6d903d904060c68249174201ac5d88baf0252) (ReplayFast.packedGroup 6 0xdc2c48311021e02cc2168a1e80cb05041c1800b05ee1e0c0f8803100fa059451a8a3b14322bb45108b0f015644140598373023216240754053a1160c6c5784011801e18fc4278383028201f40f8800b05ee014c1b283b506ce1014006855b0b7616d42d180110e521c943c980fb226607fc31a802b05d60b1c00683110a220634273402b803e02349604011801e0e0c31f884f028201f40f8800b05ee014c1b38405001a156c2d180110055014e0188a7514ee288433881b5016500ae00582f703e2003c1c1803102820034179801f252a059451a8a3b140a28841b29105076a08ec76a84e68023003c0a0863f001600c41498961046a422c578843104390036071802b001e01bc008800d009601cc04b8065001a05146698053020200ac3e08083001e01bc008804b00e600e400285910b823db42bc85dd019a032c18081fb22be0ab403d41098bae0cb2080c02b00ca1f04007806f002200340258073064e00140d392710e4e3d4c03dc8fd079600ca032c00b001a01940d24077870a384c1b940658202003403285dd1b210196071811b044a01dc002802b10660044025800d028a01ec037800f088202bc2d18d05145628c473980650ba2176408489a31b9504265cb8b91172a1ea4327865710e1019600780e30022012c2d18d0500560014419806f001a01cc001875b0f22204c5158e73037629642e0811b044a01dc0a2807b00ca0b7c17080290312040e5cd8b8f17161954248827080cb046c1128529015e019417b8e3b04a217ac5c7879d0a8a0d6203bc0770056003c0378011001a038c02580730eb6000c0028833020217042db8fd50ac617247398791064e204c18e8103044a046c6c881a70212019417b8e3b035209443248f531726164c7e1863710b21aaa084c00d028a0b7c17080290212066c0ce8bd1179a128c5f7410997362e4c5c581a109462e22081c00d03490406015800f00de004400680e3009601cc04b4077801e01bc008800d01c6012c039802b00ee168c04b4077955e28b4008800d01c6012c03b40738ea618640398ec7029d038e91a800d8056004403d806f001e1104057800501c600347f58107010e238c08a400d806202bc30a8389028214a4149804b00fa0032071c791001602bc30a814101060b5c7eb830501c607a403540e3807a0af204ec14102c500ae005800f015e01bc04e80110ea214a403d844105261e0c1ac872115e229d451f934f0946127c079802a81c3185c053c3b504e5027600887510a5201ec037800f088202bc149800b246a1e0c1218315009616b41ac8a65160a44e45158aad06ae053c32883730b562702008c07b00de003c22080af052618fc1dd88e301360e7c3a7896911562c64508809d002206949279235062a0e1a04ec7210f06002a04dc615084e28fa043c3890c2a4b3c9a7407b801e10f405740798e6214ea039c0af07761864771406f801e02bc00581ab00e60eec51f8a75158a01e49a98f6b00de129203cc1ab001e02bc03983bb147e29d4002844101020e245028b05087a0a4c0d985290e4201e400587830f0210f4184883301ba21dc43c83051fb6237c495879f0f32280422b8cc680f3002c0078441015e10f414981ab00e60eec51f8a75036614a4390878314ee0504018801b032901ce3188072803701f400d4073800a0272037c30f0df501ae9a783890c2a3f32032c07300f22ee4001806f174a01ac03283bf17420fd41f483e505462e7424c848d17062e8c36f827506d60d445bb8b9f02b6051a035c06f174a01e45dc800300e601ac5d8800f07762e841fa818b03260f8c5c18baf0556098c97380fb131101be03c8bb9000601cc00283ff13b22edc043807b05062ddc224843f173e2e8c04d806f077e0dac5d0409b801e069497880ae80f7021c27980791772000c039806500f6003c1dd824a810f01cc00280791772277c5da851900ca01ec0078b77042202ba03cc073000a01e45db809b010e1464032807b001e2ddc057846d173e21bc5d6408781360ffc2798073014e019428e807b010d029e04d83ff00f22edc039828304fa2ddc5c18449087e12bc5cf8ba317420dac057806f25e2069204dc07900e62e9424b8491093612745d08ba3173a2e0c151818b00ca05cc13a8b9f090e110c5bb407980e601e45d284970922126c24e8ba117462e745c183f50546062c032817307c209d45cf8b7708863aca03cc07309e60ffc03c81e9050611d4032851d010f003c1a2824b095a2e7203cc073000a2ddc03d80790a3101ee039806b1762019412f8b83031a029a03cc073000a27ac5da8b7700f23db4067407980d62ec40f881ef01c63ae2039c06b176201ec0398ba507fe0a0c76a850716ee01e45d1843f08762edc5cf809b177226a44d68087176a2ecc0678779110a07c448b8eb88137026c03d8073174a0a0c5bb850700f22e8c21f8bb71daa09f448d82330dae1b6c089409b80f601cc5d2828316ee141c03c8ba308762e7c21f8bb71daa051c0f880cf0a02415435d80871772132c48d837b12ae2202043c07b00e62e941418b770a0e01e45d1843b173e10fc5db8ed500d62ec44d489ad176a2ecc442895d0f8901e603d8073174a0a0c5bb85071daa01ac5d884c5177226b44d28bb3176e01e40a381f1019e1aec88087c480f301ac5d8807b00e62e9476a84c51772)))) (q (q (ReplayFast.packedGroup 6 0x2ac029c2f516e9011e006823b0a0e3b0a008c001001a0caa000c00d001e0a4c00880570a521d44000800b0f06011c1ee86310356474c05080b9004223d433e929b05d221342fe8276808f00040d580111da20034124804700fe4512023c00f0282213c00587830002015c00882930062011c1c4873524623dac51a8b0504ee09740ae4047800200440068117032d010e46f885a800300040089234807f1e0c149884d0e6a471c1f840018022272c000803100ae1d44294800d001e0a4c0058783008e00fc174884d0c2a1cd495c8042807f00341ee803e808f014c00880468003014c008800d00ca002c920881f0f06158c02b875100223b4400682490b4602540008329125e1cd4572833b0f6d0196029856300ae0044006800f109e0f22029c00d00220924007805304ba0194284806700060f74275840500d600fa033c00b0f06004401880571da20034124800f065204ec0c883890e6a010c338938e80cb0044029825d001a019400183dd001a0b54007838304920ca476184f109e610141e1844a80cb0044029825d001600c4768800d0492003c194813b0322238c49a834080a7002c00880190b46015c768800d0492003c194833b0322014c032800307ba3b0c278850708b2116c0f58c0e80cb213c30c81fe80a70044006800f06520cec124838303e2014c0b0800307ba28e476184f1150613cc202844a80af1294008c079035601e4007800b0f0601ec3a8804b0b5a019403d85ad0ea2002c3c1800d00ce015c00580110ac601ec73c8aa700fa3b1458c8aaf145a16b402587510f0601e4006800f0526213c1368619269a010433d85e9030e069408d8be917ce03a45f287df0cba22a2033c07b0b5a003400885631cf22abc516804b1f6a002c7708af10ea21e0c03c800f103e019c3f9806f0626025402085e9030e2fa45f58ca280f715b4008407980223dac03d801100161e0c2b687510b5a01e40378ada80f301ec008800b0ada158c01e8f6d001e1e0c2d680790b8d01ee00781410022158c149807d006215b4294804b103239e2008c0cd002206aa032c06500de267a01fc03f0461019614986190a9a2a9c9a6899e80230044006855b0b46003c149807b0a521d44025800b0f0602744278065019a4dbc9c792310ffe2b645568b051f522bc42a6861701261f843f980f3103a229451f83a4819b00342ad85a3002201ec3a8800f0526002c3c1809d009618642a6896b10c1027603788608127003c1508905026101ee76f801106d101ce0e9816680cb00342ad85a3001e21841c4822e802300440d58011001a156c2d1806500e61d44025800b0f0601ec02bc06f00ad01ee3c18751001a156c2d1800f052618642a6896b1cf501ce0328011001a18fc005846b06be238c03980c3001a1424739855b0b7616d476f81450052023403d80930c6a027439387250c4d030e73980de813b14dc015867b030e25dc07c4093828a39cc76f8029001a44cc391872b25a20dc4015407b8b7616d449c894b0d5618d43b1913280e71cd40088e73001e213c00682f7126a0e1429c88730e4e2c145858d31144200248824065802200342ad85a3001e01943a8804b00ce002c3c18e7b00df012c006800f052606644268735226d019e427896111ca18642044065802200342ad85a30c7e002c104908a802300c40078141001a156c2d18293002214a43a8804b00364ca457b8aa71452152c2a68fb50c2e0194049884f00161e0c8458a650e6a2dca032c00f05260504294803100fa012c3368a3b001a1f9c32886190826057c00183dd03d64c02008c00f002218bc005806716e60e24007863f001a156c2d1801100161e0c317806713121c8c03287290062050420989c71eaa0bc403982f514360d32033c63f001a156c2d1800f21162bdc511806f0712019a037c00d0ab6168c8458af7144608bc033c33106dd0196007803105ee01945b9843d05422c2c51080c280cb0bdc018800d0ab6168c8458af714460d3201bc07d146a28ec5768a21016602ac2c48119023603aa008c06f001a0044005841300ce142401b837d001e0e244a2848303d2120417a863f0e9e1e0c2ad80310282168c0328a1b143e2bb451c87f90fe6257c40e815f01f2174c832406f801a0044005841300ce142401b837d001e0e244a2848303d2120417a8745006205040328a1f1472057c80992950e5a007c7aa40658e8a01f416480b2806f0034008800b0826019c284800f0c7e1e0c0a0855b0b4601bc1898323063201cc51a80650c2a4a548328605128a00dc33d81871402241c48182dc80e71d3c007884f001a2bb450281bb0ff20d944af83b5123a087c711823a80df0034008800b0826019c284863f1dbe156c2d1806f00ca185494a90650c0a251400f80370cf6061c17982eb14021ca417c890712060abc16e406f8f061d3c007884f0062050403e800d146a28ec5768a0514420d941da84e709d208ec4af81eb02360d743f787ad0155019e31f874f001e213c76f800d0ab6168c4b081ff11ca422c40f861701f62bc40338729157228e445583b500de0bcc18c879700e601941ad90b51b0901ce83286510c9e19ec6e2406f8062003c0a0800d004e007c0d192951d3608ea032c0310087027400740118c7e003c018807d001a156c2d181f100160bdc00883130632019494a90650086) (q (ReplayFast.packedGroup 6 0x4fc252804d017e43040078aa71d8a104451b840b24f20094167407b800201ec00683bf0c3a04fc049817d01b2291a049c001001a02b203dc00100f60034049884708220e5c1ba83b5094a049486040938002003425290931e7a430203dc001001a187403d8847094a01348608aaf149609148718001065203c41cc4089804e0dea03dc001001a0e0c2d08a751d8a0b2a03cc72724e1019600086150c3a0ef4008c389060e28fa006c001027e003403c8011077e019470d4079800200342b1861d11c642c414c8aba8023000400680490c3a04fc008817d00cb3c24523401180020ef442380010022074c1cc4011800200342b180490ada39c42bd85290bee2a9c557805f2652292c55d8423056a072c326884707220dd2006c0010c3a04fc0068065077e0e0470d8a4314962a8c58e800b0022212c06e806f87624d52032c001001a012430e813f0016004442588e30e6a18540258065082201bc1da817d14863dcc5258aa315762c7443b8e3310e21994771837d0a1239fc7a486e30ea61d3c24080c1018e16f42fd406f8022002c39a8065001a012c0e992710e4e4ada032c00111c60ef404d404b8002185430e838b01ba2c145868a05058a074c93885a1076a47aa008c861001b0004024861d027e00c403e800d000a0efc1c08e1b148e290c5108a371546002c025900702c600440f481eb03e20df442588e30a323acc73f8482809700c483282870b1200de0f88e96802300040188049027e401c0b181e903d607c41be8945158d0036000807d0062012430e813f25be0034008884b11c61cd430a800f0096104c1be8037076a05f48038a4303d22a8c7a48870806f0e241be8fe306ea00847c34011800200c430e813f00224a54832801d0042162401b92a905260ef40324037800200c409f81f105ee02cc50f8a3902ba1f9c14840118022104c035884f006d01ae9548027240501960be8a4724f61d747fb4037800200c430e813f05260ef4340817d200e0df45238a4b03d207ac3368b1d0a0e1c4c432848311ca2512008c0010e8a00c430e813f03e20bdc0af900714760ed41de8a21108e108c059837b0b12008429b400d80024b7c01880490c3a1d3c2ad8071001a212c47187350c2a07fc00785090022012c1be806508a200da032c001027e24e44a58e7f160a017c7b9820d02fa16d42dd83b51f323f8a025c001027e03f40b140378002185430e813f02be401c51a83b51ee62c440bc8f63043e257c48e4011800218741de9238801f0004018813f03e2476c97f815e801b0004038855b0e9e4b7c03e861d027e1d140068413001e4a548328021003e16242c9858d25522dac14983bd109e105421281ff0b76251480790a2801f000403880310092187409f800f108e0e5c1ba83b502fa401c01a8a4703d2141c562848321162512007c00100e200c4024861d027e0ef44278681200e00d40ff837d03d2141c63f400d80021d1403892df0f0600c430e813f03e20bdc006815d0fce14e41be884700423312006c00100fa012451a8a3b006e3dcc510817901b602aa000c011000200340078ed100fe0442007c00f00c9011e0a49270801f0004023875b001a0f74008800b001e415402581b10c62474c27e80b9069209cc49988df109a1cd41c2872d10e62c3c544844d0656020c8ad404b8096011c0358001001a1dd42ed904e80d700448bc404b8002003c00890550016012c30a89e08097000487f8047808e012c0d5406580220004006910a8097011c008806500961d4c30c814f154e2a8c4cf8011010600043c8800d06560bbc00788e31d5d0196008924f008f011c0328011001a019e068938c80cb00040078141109e0044005917114ea3b14738886100af0c247eb404780220004006839f007a3db430c918b00ae019403385631ce2017c55d86630cce1b9446f88e3008d019e008800d01a249c2032c0111eda003400080890266081c13c80cf061a06bc0d682dd1ea615e49384057801e05044278011001600047eb917110c23c2453a40479dda20cc4a2850913f10046000800d00ca00440d5800100224d6402393530a52003c1498141043a287c0d88053806201f408d8238808f002c17b8001001a014a008c001001a0194023800d0022015c0d2811b00d639cc000875b001a0f740a28851074e0104139866102e2163431e8637127a3c7a02bc011008e002c00682f700ae046c033806b833200040068775012e177c2f188330bb61b945f0406780021d6c00683dd10a2099473d8041156a1b9427e85e90bca23dc5d88faf17a9015e02381a48023011c0a2800b00020034007884f00ae1d4c30c804b029e2a9c7628aa316320044033806b11c61cd47b18ee312be0ed45ba841309d21424238892f1ca901ae3a283a71cf6010404a85e7112a482440b4067808e015c02586190ea6053c553800b15462874007884f00020bdc0d2811b03de02c42c4804101fe238c39a8f5c80af00041cf4047800200340078293028200c4033807d00ae000c1ee863f124a14a410e8a1f0022011c007829300ce01f40a0803100ae18fc294892502a1019e000800d00cb09247688fd3166d015e000839f00fa003c42780310282000400682930a521d4c30c804b265208745018515154e287c51a854d0fce168c00891ed11ca22a4457895f076a011e023811b03d6) (ReplayFast.packedGroup 6 0x8841c78a2b1452142c323911308ce437a00ac00706bd00361c78eb8800f012c0008007027e00341b680b6801b000400680070032168c6b580b721823b8457880150016187c0268aaf1496438c8458783155a4dbc9c78aa7004e24140008e2700fe02dc8608aa71e360ca41f58a6d0846005a013caa3000e03749554017821a3404394872506020bec028827f011e0f0200ac001000e02dc30f804d21822abc52590e31dc22bc45538f1b00be14a46b580190b4639b4006800b07d61e0c84587250e5a005c00a8f39120a009c849817e804f00040188a37027e07c49584017800202dc294804d00160ca419d8031146e28746b580811aaa08f4211806714da34041bc806b06fa0c0c23b81c3051d001e0298001004e01f40038227000a0124006813f002e187c3a98cd7148e290c7b98ec51e3629642a685a30b5a035c8c88791073604cc18f9126802f0004013800b00fa001c1df800d027e01bc42580170a6202449aa8a431546037200bc00100de212c013800b00fa4dbc00b8015000e0efc3a783150f0602843908af1148e0f3437d90270b4604cc093406f804e01f44304027804e014e0008563000e089c1df8049001a04fc7348e6703023cf46304027800202ac42580270016001c1df813f00a62c1406e80a50c3e335c5218a4b1e362c7451f806e814b00040138007001602ac0298b0501ba0d1c0028049001a04fc05680910b7a291c0529190815b00040138007001602ac0298b0501ba0d1c1138049001a02043c180a114562bc41fc80ef079a168c91640ab804e2182054ce1b0001029650883f8804f00040058007000a0034040813f00a6009c51a809d0c3e335c4258a47149610a47628b1d11be42ac63083b104820a04419851900d1009e0008007044e0014024800d010204fc01380910b7a1d744198a470c02153c5089212804f00040058007044e012418a8783014228ac5788387004d02860008007077e04fc19a409d800a02bc03340538002002c00383bf027e3dcc81380530121019e482833114364d8c01bc031006d014e0008783062a089c0248aed0376009e37d83cd01ca168c97e400f80020e2480e8a44800f000409f800f000e012c013830900163d0c58f8fd70825012e0068f6a804f00040338753000e003c425800b087a0cac025914b16ea009c00f82f500a6496449788e101421c6c29c87230e4e46ac04e839912be42e2050c0010ea6187c03e8031109604fc1e9801b160a2c6c43988af076a3f8a029c0010096001c5ba82f905fe0bd48a5801f004e104c195800b00ce1d4c30f852900fa003c024800d0b461f5c2128aa71d8a0a4c50e8aa31632014c050850703823bb408e83c109d1012e000800b00ce14a403e8031000e003c024838b00960ff42c492030846009c00f85370e4e1d241bc815906f5019e003875d0b7a15740118067229502860008735125e238429c88650e4e314204ec0010e6a212c572832b23da24bc4708d7f07b1019e003875d0b7a15740118001001e0e2c03e8031000e002c92c9203126a25749788b5b221d001e006806701423dac00340678002019c30f874f009216b42a68aaf1496400c553800f001a01f42f0800b00123dac2ad8007013a1b5434f864a813b3b540408b7110ce2d8a033c00d1cce001c04e806681430034033409d80020034733855b0b4602745b5838f1456142c801861701410276007800d1cce156c2d1800b001216d400385bb0102027405480ab014a188408f40ab8b26252c1aa40a990be1e4c20b40a58d563e6404684148143162416485350e46007488e409d800200347338007001e156c2d1800b00121424425843d009204fc1de8389148a29d453b8a05142228847898671160a3e74000807d0062156c2d18049010204fc0ae8177013a07a410f85b1051e237c08c8873125641ca04ec0010b1201f40188049027e057405185350a6603a400f87251ea9024e000813f015205aa004c00100fa1d3c425804911c2422c4b08af115ee2bbc55c8f0315c64a1c45587f707e205d405280e6800f003c006807b06120e2c3a7884b001610f43c180dd160a2c3433880930012001c15d4093a5f6000203dc07d00d700040f880310716020409f800b087a1e0c49a82f700ca28ec0b5406594422b9c91582c0801f00349798001001a002c018806500fa003c1988529009601ec93d8a4700d6424c000407b852601aa025c00100fa00c402481f105ee01ec0598ecb0fad003e00080650ea6187c006800b066201f402485ad0a9a2dac770800f15e2012a032c00d00160cc473380650eba16f42ae8023229601ee000807d006207c417b80b314362894575832b07be24cc8f640658002019430b800d1cce002c198807d00921d3c2ad85a316d6003c0258af115721d140cb8539030e00841d292a912c20ef45a0406580020034733800b066201f402485590e9e156c2d18b6b001e012c5788ab90e8a065c29c81870b6200841d288df255225841de884f1155012e3c1874f2116241409a400f80021e0c0068331006204fc0f882f70166286c5128aed22362bac84587bd0f722414495904c801b000403d88e31096003c214800d0949003e007807b001a389c032856326ea3db43f1804b06090196000807b11c6003430e90b11576017c165400f800200c403d80650c2a238c425800d0c3a))) (q (q (ReplayFast.packedGroup 6 0x24002840706c602bc53a8a05070a21345738a7f160a002c21e82f70f0624d443987b708a6113446f881d03de13cc38080688013002402380668013001c023920d0012011c988808f109a002c39a82930f06015c01284a480af024400040258002001c0048083011e21341c2800b126a1cd40a1876100ae4474012805500c2237c4398b0516162814573836706ca0ed4139872d1f760bd418082fb07e2107202bc009008e00e420d8072804b001c0008761009221341c2800b126a1cd40a18009008e00e488e80b9004a0ed41b28a77140a3c4c582805700ee08047d140579f020002023c009008e3d0c00080a70012011c09f8057001502ae00386330c721aaa053c007008e43fa052c00700060f44536832908460a7c18184e8808f001c02380091eda4e340e48727014a0f4486140a5800e002c0238009271a1c9c392872325e60c2439a8783052621341b98b05140a4634834862d014d023e0048ada808f001c0238f2707a200247b681c92185011e00080090706011c047807f007a3db4252918b079e0286106902102c1011e00382930016002442686150e6a0dcc5828f6d039228141218cd3147e15b420d83b5008d023e0008383027e002401e8f6d0e8a49c48c585630ada39e45538aaf146e292c0b09151010607a47944017800e00041238155076a3e72004c0070012483400b800900cf001c00187910656413c3ba875b1dde176c6c640178526002400b884d001610f417b8783126a023c04f824315c2019a04fc00700024d0c7338296811f000400b884d00161e0c21e8293011e024629487511d1a0832047c0070002002400b800b0f0639cc49a82f7087a1d842b6828b01ed005e00480171e95022600187bd0f7224ac88f40178002001c001800b05ee050c0048017009a083430d8aa7155e39ec0208ae3149602542c481870bd21794037915100f623c4844407b800e1e0c40f8f4e80df4934000401786be0026004801700d7001c79383d1084602249014017800e002c03582e9001200c400b806f033e00041498031140a0f4c8b7934e80df001c10a406b8012001c87f40098002001c00582f7006207c409f800905d21cd449a806b07a201bc029815d0002001c51a8a3b00be2b9c7b583f10ab6168c20c406f800e00047938761083e091c30a81bf11be4bfc43d406b8e6a1e0c0188293109a005c035918d033d01ae2528e6700f5005e0008615037e4bfc1b940098002001c005803103e204fc00483d1004e0df400b805311ea02e430b815d00021d4451a804300be16b47d84053800204fc106902102b9005e00388510f060bdc0f88761048e099440f8933002d009e0038423053d005e0008031027e0df4443815d059228ec57387ba8013002c14980090a521d4400b8331004e1f9c021c001009a28d401bc05f026e3dac30b845e804f000403e842b143e00da00bc001041a40843f340098002001c1c18031027e1d843f3800901e90056003850280130004003807d00920a4c51a8a3b140a280c88d8ae70e3a06141b283b504c9000e00180078002001c004804d0c3e1d4c0a78aaf14960054013801700862a9492d9354808700040298016804f000401380070012013430f8753029e005c1df8aaf149633dc0a340278002001c004804d0c3e1d4c0a78aa71e36005c16980151d8a2c641d8884b0175005e0008007002a0024026861f0ea6053c005801708d24c4200bc015000e267a00ac001000e0024026861f0ea6053c5538f1b002a38540218017004e013c42592d902861ba200bc043002a005c95f4043800200540038009009a187c3a9814f154e3c6c556800b0f0601ac03780430e6a4e3c1f5872d1e8d010e00080070012013430f8753029e3b1458c8a41074e10844328945008501be000806b001600540038009009a187c3a9814f1dc22bc45578a2d0b5a104c1c7908b074611a475c40158002001c004804d0c3e1d4c0a7801500d6009c08380051d8a2c647e98d6b10663dac40b895f1cd501ae0008053877e001c004804d0c3e1d4c0a78ec5163225a41d888ad1092212c46f804b873a02f200ac027009647bc00080070012013430f8753029e2a9c78d8143077a0052025c00100160bdc0038009009a187c3a9814f154e2b8c3c1804b00a61cd449a846900cf1ef47b5809e80a7001c9b3404b8002002c3c18027000e0024026861f0ea6053c7628b19154e3c6c55682930b4221949c7934d07d60df446f87310e5a095a013c001000e0024026861f0ea6053c5578a4b002e0efc113817a802f000400380170012013430f8753029e2abc516800b084635042348324802f00040038009009a187c3a9814f155e292c8494015909e1ba2006c0830191002600480070f8500262b6800722f21294004800700fa14840008315044e01240058f910df500262b680b70002001c01685a30016005400480170b7616d44258049004e003470a8e732066030c392872722ca105c7bd8fa30c163c7a006c001000e00b42d1800b002e1e0c17b90331b1a16241eb8ae103760032013c001000e00b42d1800b002a002400b85bb0b6a212c02487830c2e009c0258e731db21c8c3928727223a459420b83711d72009478f82211429012e00580071b1a162475c811b1e5d009e0008007077a3bec90e8398802f0004003802d0b460124005861d08d6) (ReplayFast.packedGroup 6 0x140098615006206fc0af927906fa15b40228791054d01160008009000a14640f4807d044e012418a80e501de046405185a325be049c3c18f4c804b00040038024807b001c00080090ec2004c007813f25220f44208829505d2185c01cc039148628dc0df803103a500e60008009000601241d981790a0e42f2009c00f0012001c1cb8027000a23c416c400f8002001c004804905260e04005800f0e6a2134009803900761d6c01e88df11ce005c284872d00f2001c001875b10664dec034403d8012000400180390c36003c426861500161cd41c080871542026c2028b05076a3dcc7268611217900ee3c180568073004c02340178002001c09f8247002e0ed408240138012001c0008003001e213430a838900160e0409f804900fa00c40df80130d02026451a88df076a14247b98a0501724d3c30b8405217a05e2007c00721fe0004004800b070204fc3c18071001e00f47b688610fc2462c2b180950ada1d44106861b03a22abc02f8ee111be292c55d8af122a2184433187f31b3204d2007c007001200040058049027e0a4c03e8031001e0e042b6876100e21d14428841300961cbc01c87950f260df4028831305c600ec1348507030e164c23f848103d207e44a2815f0156207c51a8b6f0089014600180070ec21d1402888f100b213a4462929f223901660048001006204fc279850703d60884372812e80a3001c069400f801e0002025c007000200241c087610ada0b24397929520ca2dac3ca8793003a008400f8593223a10540554039800200240038003006201f43c1885107020a4c09f804902c628d451d8f7303760f4c501838f0ec21c7428380170d0223c41da881f09d20c4c8d94013800218541c481e7037d003e294881904190026003800f0012004c00281070229009670d80e106c1004e00380010012089c0078005002623ec0128f271eea00cc30b83b50072291c0bd40398002001c00180131ed602040048005001e20cc11380490eb628443c880971026168c189835701de180c03e8f6c8027000c0038001001200140078833044e002c3ad8791012e204c15385a306260c7430d803900263d5c49a804b237e051c27a82590a3a324c4aa8c9a809700040048407109a098201cc0070002186c0048227001e1d6c72683810b2e290c85f8a371edd009600083c70011004e001800700020024002800f1066186c11380490eb61e4404b88130b463f541898aaf145a292c077814700264542007c001000e0024012800f00724c447b68041001624d4025807f23ce389c25280cb041a2a9c78d8a8106c6082a025c001000e003c0128f6d0082002c49a9311007200240248315009608342d68aa7155e3c6c5408a2d01060d8c1ab8e492096082a025c025008d00de0038237083d003e00380250012001401b838b0096020447d800f00fe00f47b681c900b60c24713938d1ed601643f186030e461c9c3a4873d069e091c01480510789016e0128ce480b3000400483b9075d003e0008007001200140258fad006e04fc0128315007a3db400587830e6a24d41848f6b001e16b40218a2b15ca0d5c219879a801f001c20f884d001d012e00080370716009430a804b00fe00f47b686ff079e028402d404b8002009400482d1008f15b496a4037804a00dc97940438002001c2d680050a163b8420c83b5015100de003800100120094430856d05a201d2012c003000e002400280251e4e00dc02191bf00b2020447d8047037a39cc7b590331d721c8c39280c5048e18341ea814a808f00040258043006e002c49a87350f060bdc004807d062a089c02981fd1452158c02340598002001c001804b004a010c77d8037001624d439a878305ee3c9c0048005041a39cc5538aaf15022b8c51687bd0f6e162440e805300c61ac402c806111f201944aa88c51cae0ddc0f791cd0e02146c07c40658002000c01280370016010c0258783041a2a9c540873505ee24d457187bd0b121edc40e8009155e28b402980611546186c032868f0d36170c4ad8ddd0fba37e2032c001000e237c7398efb0d623c9c0338e7710f60df4032837880cf00040038e731df61ac402c8063237e1c8c3928149029605cc032c42f01150186003800100063bec49a82f71e4e0024002806112aa27e44fb84f30e0207bc57a4061800e053473a40538002013403e8315044e1dea025c0070002010c01b800b126a1cd43c182f7001215b4252802d01aa01f418a82270b4603bc514804795c603da021c001000e0094004800500863eb420f8751008e3dac00c85a300963b842a68617242d012e00380470086002c01b8f6b0032168c012841f0ea20e2c0f889350f060bdc0048a8315e2114c22a930309221fe2023c00700020094021841f1f5a00dc1c5803103e2002403e8315044e16b407780851455010e0008037071600c40f8800b126a1cd43c182f7001206fc029856d094a28ec03e826f00c900de00380251e4e002400288f100960004003800902721e0c17b800511e20094793813f03e200c40238081083e0cc43a88061008600dc0448731256100de00380011f5a00dc5704061800e00047d6813900fa0c5411385ad013a06ec0774047800e00c40f88009000a23c40128f27008e000401887450169011e0038001000a23c43b084a502aa012411386170ece4012012c0010006)) (q (ReplayFast.packedGroup 6 0xc0028001001600245548e430696344422c89fa80030004003800511f5002e04080018012001c0088d1d001200540058001001a00440078343037100460098001002a00340048615001e186c96c800b002600041dc8010802b00647b58017003a00240008013001a002c007820d154e3c6c00b8343028600544268288802f006400b856c80330034000800b0012001c002801b1f5a4d0c47d880900320d0c56f85b10c2e05ec79e81368033004c003800d00364d0c294880906161cd43c1801f001200140018007001a3c9c00c85b911f60e842d8800b000200340018007000a002447d93431f5a020430b8137155e292c74e85190256259c4fd894b2485007e00580010642004a00dc00d0026006c8ef84a5002a007200dc00d016e005e000800b000a0024001804d0c3608345538aaf1e36292c726824516463a7417e84a1092a14647598d7c8027002c004800d009d0016002800b801a00249558009001a002c0098e731ed64b22005c009001a4afc0068329001a002c00d833b001a0024000800700264d0c3a885291f5a002c72e80a50e521cb401f88fb002d006e00380090006002c009808110a2065c87b874511ea164c0c38257128a24f440f90d68027002400692bf00020024003800d001e186c02680131efe002c09e820d155e292c00a8e7b008202542b8806e802b1e0c1498735109a015a009c001001a00240078013041a4afa009c00900020034001800f0c3601345578a4b08260ca412290e304d5003e252800d8012003c00680151ed6000c0048007000200540098005003620cc19788fb010201a422e846f0a32252c49c800f009200b42d185c10b6e34147bd8a2b1962142c0db401b8002001c0048013002a00dc0078053145603b402140158012003c00d800d802a003200dc0070026001403e801b1066008404b80010b46007c2b640218002004c002801b106601f4007802d0b4616f400fc61b000e000c000875b044e003c0248791003a204c9ab831300b9006e000807d0026089c18a801b0ac607f42b6401b8002004c18a807d001e089c024802d0b4603bc51581bb0a163b8452c820d0b7616d46c8801a803b001c0048d1c803700040048007001e004c1a18227000a012400d87012662096c0bb86970d46050c7be401b80060004004800f005a168c1a1822704b2046c01a90df0206050c75940138012004c007800d00260056007800913820c140418108802700240038001001e3dfc00d80070006004c3ad801f0b460054419802e802b00240038001001e007c2d1802d0ac6007400a861b002604f4473814722a22604334401f800e0004004800f0026005409e8147000245446e4838e803b001c00990fe802b001c42a80138012001c000800f1efe004c00a801b9ed60a5c7a54015800e002400085ad0ea2003c7bf8293041a186c2308aaf15c228b45258413071e1844005801b109a005200dc00904060e9c02083a308fe162417a807a802b002c21e803a8027004c00a8071000e000c00488f911fa1424007856d005a16d42dd80c31f1639cc3b0841300361cb43938859117222dc01584e9223a0bc4191831900aa0bfc16e401b8012000c000800708261d8409e800f07423dec35581f7011a00d401483b50aae09ca009c007001200540078f7f002615b41af8e730a721cf42974015801e15b473985390e4e001c00080090006003c7bf80130ada00b42da85bb018601c41af81210ec204f40aa8247076a00d428380150742239c40f8d8d0cf6061c86d40158012104c7bd81f70155004e04f8014801f0024007801d002600f49c640138006001c0048001001e0074793801b000a23ec11380130a52020409f804900fa00c400f803310660ed4034832f0152146423a8a4704b207ac59f866c803f000400d8013027e014c0218a2a803b000400e801b027e0dfa00ec009000e003c172801b801e3dac96a8009000e003c00e800b0e6a0a9400f806b00020024003800f1ed600740058735054a007c948802107a23c9c01882e9002604fc2ad802311be23ec01288730e3e006c29a8ae9067d009600480070016003c7b5801d0e6a0a9400f8f2707a24a44010855b004623ec40f878305d22c2c5868ae70ce21fdc04987b68047001c009800f0172091c314872300da14da00fc0070012000c000803100fa007417480130a5204fc0248293109a4c9c6b8801b24f6290c5878a77147621cc9a78a3f11be42ac20283b50172141c27586171ecd0076000800700120074149800f21ee24f44a8874511ea004c29492f31ed6065c198842b0b6214e42c68a1f2486008400f835d082900760048397004d004e003800f083e08dc00480070026003c2bb801d083e005442683890c5a399c3a08735054a14e42d8814911be0ed493988728027003c01b80070012003c2bb801d002a08547338153054a000400380090f06003c00a8735009201f4018812d0aee008c00e841f109a0e24316813f0a7216c439288df11f63d54439881f23662c2a007c0090002003c012801305a24d540008007004a186c0098a97148e3b1452182d1009201f42f08715012e168c2a640138012001c0008013004a186c007813f25220f4420882e9007100960078025001215b4938803d8e4a449a012c0010006001c09f800f1e4e1d8401e8025148628dc5238ae71422) (ReplayFast.packedGroup 0 0x15001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529932 : (runProg 6 (evenMask 217) (s529932,get4 s529932 0) p529932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,Z3316,Z708,Z708⟩,⟨(R u84 Z1438 84),Z5058,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2081 104),Z5867,(R u104 Z2081 104),(R u104 Z2081 104)⟩⟩,⟨⟨(R u65 Z225 65),Z2979,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z814 76),Z3599,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1548,Z5244,Z1548,Z1548⟩,(R u45 Z2297 45)⟩,⟨⟨Z340,Z3088,Z340,Z340⟩,⟨(R u85 Z1108 85),Z3830,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1629,Z5410,Z1629,Z1629⟩,(R u104 Z2481 104)⟩,⟨⟨Z538,Z3246,Z538,Z538⟩,⟨Z1292,Z4767,Z1292,Z1292⟩,⟨(R u109 Z1899 109),Z5670,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2681⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2844,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z729,Z3376,Z729,Z729⟩,⟨(R u85 Z1482 85),Z5104,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2217,Z5888,Z2217,Z2217⟩⟩,⟨⟨Z261,Z3009,Z261,Z261⟩,⟨Z962,Z3619,Z962,Z962⟩,⟨Z1565,Z5283,Z1565,Z1565⟩,(R u109 Z2323 109)⟩,⟨⟨(R Z378 u40 40),(R u109 Z3141 109),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1165,Z3861,Z1165,Z1165⟩,⟨Z1655,Z5460,Z1655,Z1655⟩,(R u49 Z2505 49)⟩,⟨⟨Z558,Z3265,Z558,Z558⟩,⟨Z1327,Z4786,Z1327,Z1327⟩,⟨Z1970,(R Z5736 u106 106),Z1970,Z1970⟩,Z2744⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u104 Z2882 104),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z759,Z3422,Z759,Z759⟩,⟨Z1511,Z5151,Z1511,Z1511⟩,Z2236⟩,⟨⟨Z287,Z3033,Z287,Z287⟩,⟨(R u84 Z1008 84),Z3732,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1581,Z5325,Z1581,Z1581⟩,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z414 1),Z3195,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1206,Z4157,Z1206,Z1206⟩,⟨Z1771,Z5498,Z1771,Z1771⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R u76 Z609 76),Z3282,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1368,Z4809,Z1368,Z1368⟩,⟨(R u104 Z2011 104),Z5777,(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2939 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z786,Z3473,Z786,Z786⟩,⟨Z1532,Z5210,Z1532,Z1532⟩,Z2259⟩,⟨⟨Z317,Z3053,Z317,Z317⟩,⟨(R u85 Z1052 85),Z3810,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1597,Z5370,Z1597,Z1597⟩,Z2433⟩,⟨⟨(R Z482 u12 12),Z3216,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1256,Z4521,Z1256,Z1256⟩,⟨(R Z1817 u97 97),Z5606,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u109 Z657 109),Z3298,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1388,Z4863,Z1388,Z1388⟩,⟨(R u104 Z2065 104),Z5832,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z713,Z3320,Z713,Z713⟩,⟨Z1459,Z5072,Z1459,Z1459⟩,⟨(R u109 Z2122 109),Z5873,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z2990,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u76 Z820 76),Z3604,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1553,Z5255,Z1553,Z1553⟩,(R u45 Z2305 45)⟩,⟨⟨Z345,Z3094,Z345,Z345⟩,⟨(R u85 Z1112 85),Z3845,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1636,Z5414,Z1636,Z1636⟩,(R u49 Z2492 49)⟩,⟨⟨(R u76 Z543 76),Z3252,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1298,Z4771,Z1298,Z1298⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,(R u113 Z2713 113)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z2865 u40 40),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z745,Z3384,Z745,Z745⟩,⟨(R u85 Z1487 85),Z5125,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2221⟩,⟨⟨Z267,Z3020,Z267,Z267⟩,⟨(R u84 Z970 84),Z3645,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1569,Z5300,Z1569,Z1569⟩,(R u109 Z2327 109)⟩,⟨⟨(R u104 Z386 104),Z3153,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1169 85),Z3880,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u76 Z594 76),Z3270,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1335,Z4790,Z1335,Z1335⟩,⟨Z1994,Z5743,Z1994,Z1994⟩,Z2748⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2893,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z767,Z3428,Z767,Z767⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,Z2240⟩,⟨⟨Z294,Z3038,Z294,Z294⟩,⟨(R u84 Z1012 84),Z3758,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1585,Z5338,Z1585,Z1585⟩,(R u45 Z2386 45)⟩,⟨⟨(R u65 Z440 65),Z3199,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1215 84),Z4209,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1787,Z5506,Z1787,Z1787⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u76 Z614 76),Z3286,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1374,Z4825,Z1374,Z1374⟩,⟨Z2020,Z5786,Z2020,Z2020⟩,Z2777⟩⟩,⟨⟨⟨(R u20 Z157 20),Z2958,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z798 u12 12),Z3510,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1536,Z5216,Z1536,Z1536⟩,(R Z2267 u12 12)⟩,⟨⟨Z323,Z3073,Z323,Z323⟩,⟨(R u85 Z1064 85),Z3816,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1601,Z5380,Z1601,Z1601⟩,(R Z2457 u40 40)⟩,⟨⟨(R u76 Z486 76),Z3229,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1261,Z4545,Z1261,Z1261⟩,⟨(R Z1843 u40 40),Z5631,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u20 Z2646 20)⟩,⟨⟨Z671,Z3302,Z671,Z671⟩,⟨Z1392,Z4879,Z1392,Z1392⟩,⟨(R u104 Z2069 104),(R Z5841 u106 106),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2834,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z717,Z3324,Z717,Z717⟩,⟨Z1474,Z5086,Z1474,Z1474⟩,⟨Z2148,Z5877,Z2148,Z2148⟩⟩,⟨⟨Z247,(R Z2996 u106 106),Z247,Z247⟩,⟨(R u49 (R u1 Z846 1) 49),Z3610,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1557,(R Z5261 u106 106),Z1557,Z1557⟩,(R u109 Z2314 109)⟩,⟨⟨Z349,Z3101,Z349,Z349⟩,⟨Z1128,Z3850,Z1128,Z1128⟩,⟨Z1641,Z5418,Z1641,Z1641⟩,(R u49 Z2496 49)⟩,⟨⟨(R u76 Z547 76),Z3257,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1318,Z4775,Z1318,Z1318⟩,⟨(R u98 Z1957 98),Z5715,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u104 Z2872 104),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,Z3390,Z750,Z750⟩,⟨Z1496,Z5138,Z1496,Z1496⟩,Z2225⟩,⟨⟨Z271,Z3024,Z271,Z271⟩,⟨(R u20 Z993 20),Z3654,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1573,Z5305,Z1573,Z1573⟩,(R u45 Z2332 45)⟩,⟨⟨Z393,Z3171,Z393,Z393⟩,⟨Z1174,Z3888,Z1174,Z1174⟩,⟨(R u98 Z1757 98),(R Z5481 u106 106),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2522⟩,⟨⟨(R u76 Z598 76),Z3274,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1339,Z4794,Z1339,Z1339⟩,⟨(R Z1998 u40 40),Z5747,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2753⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2921 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z771,Z3460,Z771,Z771⟩,⟨Z1524,Z5191,Z1524,Z1524⟩,Z2244⟩,⟨⟨Z298,Z3045,Z298,Z298⟩,⟨(R u84 Z1016 84),Z3763,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1589,Z5357,Z1589,Z1589⟩,(R u109 Z2411 109)⟩,⟨⟨(R u65 Z447 65),Z3203,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1225 84),Z4251,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,(R u49 Z2587 49)⟩,⟨⟨Z618,Z3290,Z618,Z618⟩,⟨Z1380,Z4843,Z1380,Z1380⟩,⟨(R u104 Z2057 104),Z5810,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2784⟩⟩,⟨⟨⟨(R u84 Z177 84),Z2967,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z802 u12 12),Z3555,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1540,Z5220,Z1540,Z1540⟩,Z2276⟩,⟨⟨Z329,Z3079,Z329,Z329⟩,⟨(R u85 (R Z1074 u81 81) 85),Z3821,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1605,Z5395,Z1605,Z1605⟩,(R u104 Z2466 104)⟩,⟨⟨(R Z510 u106 106),Z3236,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1268,Z4673,Z1268,Z1268⟩,⟨(R u98 Z1847 98),Z5650,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u84 Z2663 84)⟩,⟨⟨Z688,Z3306,Z688,Z688⟩,⟨(R u84 Z1422 84),Z4894,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2073 104),(R Z5851 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2838,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z721,Z3328,Z721,Z721⟩,⟨(R u85 Z1478 85),Z5096,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2197,Z5883,Z2197,Z2197⟩⟩,⟨⟨Z256,Z3002,Z256,Z256⟩,⟨(R u84 Z922 84),Z3614,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1561,Z5265,Z1561,Z1561⟩,(R u109 Z2318 109)⟩,⟨⟨Z353,(R u45 Z3121 45),Z353,Z353⟩,⟨(R u85 Z1157 85),Z3855,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1648,Z5453,Z1648,Z1648⟩,(R u49 Z2500 49)⟩,⟨⟨Z554,Z3261,Z554,Z554⟩,⟨Z1322,Z4782,Z1322,Z1322⟩,⟨(R u104 Z1964 104),Z5729,(R u104 Z1964 104),(R u104 Z1964 104)⟩,Z2736⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z755,Z3415,Z755,Z755⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,Z2232⟩,⟨⟨Z281,Z3029,Z281,Z281⟩,⟨(R u20 Z1003 20),Z3686,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1577,Z5310,Z1577,Z1577⟩,(R u109 Z2359 109)⟩,⟨⟨(R u104 Z399 104),Z3188,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u20 Z1188 20),Z3892,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5487,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u76 Z603 76),Z3278,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1353,Z4798,Z1353,Z1353⟩,⟨(R u104 Z2007 104),Z5751,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2757⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2930 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z775,Z3469,Z775,Z775⟩,⟨Z1528,Z5203,Z1528,Z1528⟩,Z2250⟩,⟨⟨Z307,Z3049,Z307,Z307⟩,⟨(R u84 Z1020 84),Z3769,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1593,(R Z5366 u106 106),Z1593,Z1593⟩,(R u109 Z2421 109)⟩,⟨⟨Z459,Z3208,Z459,Z459⟩,⟨Z1235,Z4365,Z1235,Z1235⟩,⟨(R Z1812 u97 97),Z5573,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u109 Z648 109),Z3294,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1384,Z4856,Z1384,Z1384⟩,⟨(R u104 Z2061 104),Z5816,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2789⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z2971,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z807,Z3561,Z807,Z807⟩,⟨Z1544,Z5238,Z1544,Z1544⟩,(R u76 Z2286 76)⟩,⟨⟨Z333,Z3083,Z333,Z333⟩,⟨(R u85 Z1104 85),Z3825,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1614,Z5406,Z1614,Z1614⟩,Z2477⟩,⟨⟨(R Z534 u12 12),Z3242,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1286 u81 81),Z4757,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5659,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,(R u84 Z2672 84)⟩,⟨⟨Z700,Z3312,Z700,Z700⟩,⟨(R u84 Z1431 84),Z4900,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2077 104),Z5862,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2822,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z709,Z3317,Z709,Z709⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5062,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u104 Z2082 104),Z5869,(R u104 Z2082 104),(R u104 Z2082 104)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z2983,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u76 Z815 76),Z3601,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1549,Z5246,Z1549,Z1549⟩,(R u45 Z2300 45)⟩,⟨⟨Z341,Z3089,Z341,Z341⟩,⟨(R u85 Z1109 85),Z3831,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1630,Z5411,Z1630,Z1630⟩,Z2484⟩,⟨⟨(R u76 Z539 76),Z3247,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1294,Z4768,Z1294,Z1294⟩,⟨(R u109 Z1911 109),Z5686,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2851,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z730,Z3378,Z730,Z730⟩,⟨(R u85 Z1484 85),Z5111,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2218,Z5889,Z2218,Z2218⟩⟩,⟨⟨Z262,Z3015,Z262,Z262⟩,⟨(R u84 Z967 84),Z3620,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1566,Z5288,Z1566,Z1566⟩,(R u109 Z2324 109)⟩,⟨⟨(R Z379 u40 40),(R u109 Z3143 109),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u85 Z1166 85),Z3866,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1656,Z5461,Z1656,Z1656⟩,(R u113 Z2506 113)⟩,⟨⟨Z564,Z3266,Z564,Z564⟩,⟨Z1331,Z4787,Z1331,Z1331⟩,⟨Z1977,(R Z5737 u106 106),Z1977,Z1977⟩,Z2745⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u104 Z2883 104),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z761,Z3424,Z761,Z761⟩,⟨Z1512,Z5155,Z1512,Z1512⟩,Z2237⟩,⟨⟨Z291,Z3034,Z291,Z291⟩,⟨(R u84 Z1009 84),Z3733,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1582,Z5326,Z1582,Z1582⟩,(R u45 Z2383 45)⟩,⟨⟨(R u1 Z420 1),Z3196,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1209 84),Z4193,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1772,Z5499,Z1772,Z1772⟩,(R u113 Z2555 113)⟩,⟨⟨(R u76 Z610 76),Z3283,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1370,Z4810,Z1370,Z1370⟩,⟨(R u104 Z2012 104),Z5778,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2768⟩⟩,⟨⟨⟨Z139,Z2946,Z139,Z139⟩,⟨Z787,Z3475,Z787,Z787⟩,⟨Z1533,Z5211,Z1533,Z1533⟩,(R Z2264 u12 12)⟩,⟨⟨Z320,Z3055,Z320,Z320⟩,⟨(R u85 Z1053 85),Z3811,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1598,Z5371,Z1598,Z1598⟩,Z2435⟩,⟨⟨(R Z483 u12 12),Z3218,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1257,Z4529,Z1257,Z1257⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,(R u113 Z2616 113)⟩,⟨⟨(R u109 Z659 109),Z3299,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1389,Z4875,Z1389,Z1389⟩,⟨(R u104 Z2066 104),Z5834,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z714,Z3321,Z714,Z714⟩,⟨Z1460,Z5077,Z1460,Z1460⟩,⟨(R (R Z2133 u97 97) u106 106),Z5874,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2993 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z821 76),Z3606,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1554,Z5258,Z1554,Z1554⟩,(R u45 Z2311 45)⟩,⟨⟨Z346,Z3095,Z346,Z346⟩,⟨Z1116,Z3847,Z1116,Z1116⟩,⟨Z1638,Z5415,Z1638,Z1638⟩,(R u49 Z2493 49)⟩,⟨⟨(R u76 Z544 76),Z3254,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1307,Z4772,Z1307,Z1307⟩,⟨Z1934,Z5706,Z1934,Z1934⟩,(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨⟨Z35,Z2868,Z35,Z35⟩,⟨Z747,Z3385,Z747,Z747⟩,⟨(R u85 Z1488 85),Z5126,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2222⟩,⟨⟨Z268,Z3021,Z268,Z268⟩,⟨(R u84 Z971 84),Z3647,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1570,Z5301,Z1570,Z1570⟩,(R u109 Z2328 109)⟩,⟨⟨(R u104 Z388 104),Z3158,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 Z1170 85),Z3881,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u98 Z1750 98),Z5472,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u76 Z595 76),Z3271,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1336,Z4791,Z1336,Z1336⟩,⟨Z1995,Z5744,Z1995,Z1995⟩,Z2749⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2895 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z768,Z3430,Z768,Z768⟩,⟨Z1521,Z5181,Z1521,Z1521⟩,Z2241⟩,⟨⟨Z295,Z3042,Z295,Z295⟩,⟨(R u84 Z1013 84),Z3760,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1586,Z5341,Z1586,Z1586⟩,(R u45 Z2396 45)⟩,⟨⟨(R u65 Z441 65),Z3200,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1219 84),Z4221,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1788,Z5507,Z1788,Z1788⟩,Z2575⟩,⟨⟨(R u76 Z615 76),Z3287,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1377,Z4827,Z1377,Z1377⟩,⟨Z2022,Z5787,Z2022,Z2022⟩,Z2781⟩⟩,⟨⟨⟨(R u20 Z160 20),Z2959,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z799 u12 12),Z3542,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1537,Z5217,Z1537,Z1537⟩,Z2273⟩,⟨⟨Z324,Z3074,Z324,Z324⟩,⟨(R u85 (R Z1070 u81 81) 85),Z3817,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1602,Z5381,Z1602,Z1602⟩,(R Z2459 u40 40)⟩,⟨⟨(R u76 Z488 76),Z3233,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1262,Z4625,Z1262,Z1262⟩,⟨(R (R Z1844 u34 34) u40 40),Z5640,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,(R u20 Z2647 20)⟩,⟨⟨Z682,Z3303,Z682,Z682⟩,⟨Z1393,Z4880,Z1393,Z1393⟩,⟨(R u104 Z2070 104),(R Z5842 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z718,Z3325,Z718,Z718⟩,⟨(R u85 Z1475 85),Z5087,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2149,Z5879,Z2149,Z2149⟩⟩,⟨⟨Z250,(R Z2997 u106 106),Z250,Z250⟩,⟨(R u49 (R u1 Z850 1) 49),Z3611,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1558,Z5262,Z1558,Z1558⟩,(R u109 Z2315 109)⟩,⟨⟨Z350,Z3102,Z350,Z350⟩,⟨Z1129,Z3852,Z1129,Z1129⟩,⟨Z1642,Z5430,Z1642,Z1642⟩,(R u49 Z2497 49)⟩,⟨⟨(R u76 Z548 76),Z3258,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1319,Z4778,Z1319,Z1319⟩,⟨(R u104 (R u98 Z1961 98) 104),Z5723,(R u104 (R u98 Z1961 98) 104),(R u104 (R u98 Z1961 98) 104)⟩,(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u104 Z2874 104),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z751,Z3395,Z751,Z751⟩,⟨Z1500,Z5140,Z1500,Z1500⟩,Z2229⟩,⟨⟨Z272,Z3025,Z272,Z272⟩,⟨(R u20 Z1000 20),Z3658,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1574,Z5306,Z1574,Z1574⟩,(R u45 Z2333 45)⟩,⟨⟨(R u104 Z394 104),Z3173,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1175,Z3889,Z1175,Z1175⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5483,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u76 Z600 76),Z3275,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1340,Z4795,Z1340,Z1340⟩,⟨(R Z2001 u40 40),Z5748,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2754⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2924 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z772,Z3462,Z772,Z772⟩,⟨Z1525,Z5195,Z1525,Z1525⟩,Z2245⟩,⟨⟨Z299,Z3046,Z299,Z299⟩,⟨(R u84 Z1017 84),Z3764,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1590,Z5363,Z1590,Z1590⟩,(R u109 Z2412 109)⟩,⟨⟨(R u65 Z449 65),Z3205,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1226 84),Z4269,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1800,Z5555,Z1800,Z1800⟩,(R u49 Z2589 49)⟩,⟨⟨(R u45 Z622 45),Z3291,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1381,(R Z4852 u106 106),Z1381,Z1381⟩,⟨(R u104 Z2058 104),Z5813,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2785⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z2968,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z803 u12 12),Z3557,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1541,Z5221,Z1541,Z1541⟩,(R u76 Z2277 76)⟩,⟨⟨Z330,Z3080,Z330,Z330⟩,⟨(R u85 (R Z1075 u81 81) 85),Z3822,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1606,(R Z5401 u106 106),Z1606,Z1606⟩,(R u104 Z2469 104)⟩,⟨⟨Z512,Z3238,Z512,Z512⟩,⟨(R Z1282 u81 81),Z4725,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u104 Z1849 104),Z5651,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u84 Z2667 84)⟩,⟨⟨Z694,Z3307,Z694,Z694⟩,⟨(R u84 Z1425 84),Z4895,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2074 104),Z5855,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z3372,Z722,Z722⟩,⟨Z1479,Z5097,Z1479,Z1479⟩,⟨Z2198,Z5885,Z2198,Z2198⟩⟩,⟨⟨Z257,Z3003,Z257,Z257⟩,⟨(R u84 Z923 84),Z3615,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1562,Z5266,Z1562,Z1562⟩,(R u109 Z2320 109)⟩,⟨⟨Z355,(R u109 Z3134 109),Z355,Z355⟩,⟨(R u85 Z1158 85),Z3856,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1652,Z5456,Z1652,Z1652⟩,(R u49 Z2501 49)⟩,⟨⟨Z555,Z3262,Z555,Z555⟩,⟨Z1323,Z4783,Z1323,Z1323⟩,⟨(R u104 Z1966 104),Z5730,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u104 Z2878 104),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z756,Z3417,Z756,Z756⟩,⟨Z1506,Z5145,Z1506,Z1506⟩,Z2233⟩,⟨⟨Z282,Z3030,Z282,Z282⟩,⟨(R u20 Z1005 20),Z3725,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1578,Z5311,Z1578,Z1578⟩,(R u109 Z2363 109)⟩,⟨⟨Z400,Z3189,Z400,Z400⟩,⟨(R u20 Z1189 20),Z3985,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5493 u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u76 Z604 76),Z3279,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1354,Z4802,Z1354,Z1354⟩,⟨(R u104 Z2008 104),Z5752,(R u104 Z2008 104),(R u104 Z2008 104)⟩,Z2758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2933 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z776,Z3470,Z776,Z776⟩,⟨Z1529,Z5206,Z1529,Z1529⟩,Z2253⟩,⟨⟨Z308,Z3050,Z308,Z308⟩,⟨(R u84 Z1021 84),Z3771,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1594,Z5367,Z1594,Z1594⟩,(R u109 Z2422 109)⟩,⟨⟨Z478,Z3209,Z478,Z478⟩,⟨Z1236,Z4415,Z1236,Z1236⟩,⟨(R Z1813 u97 97),Z5577,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u109 Z651 109),Z3295,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1385,Z4857,Z1385,Z1385⟩,⟨(R u104 Z2062 104),Z5825,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2790⟩⟩,⟨⟨⟨Z194,Z2972,Z194,Z194⟩,⟨(R u76 Z808 76),Z3589,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1545,Z5239,Z1545,Z1545⟩,(R u76 Z2287 76)⟩,⟨⟨Z334,Z3084,Z334,Z334⟩,⟨(R u85 Z1105 85),Z3826,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1616,Z5407,Z1616,Z1616⟩,(R u104 Z2478 104)⟩,⟨⟨(R Z535 u12 12),Z3243,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1287 u81 81),Z4760,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5661,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,(R u84 Z2673 84)⟩,⟨⟨Z702,Z3313,Z702,Z702⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4901,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2078 104),Z5863,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z710,Z3318,Z710,Z710⟩,⟨Z1447,Z5065,Z1447,Z1447⟩,⟨(R u45 Z2084 45),Z5870,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u65 Z227 65),Z2985,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z816 76),Z3602,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1550,Z5247,Z1550,Z1550⟩,(R u45 Z2301 45)⟩,⟨⟨Z343,Z3090,Z343,Z343⟩,⟨(R u85 Z1110 85),Z3842,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1631,Z5412,Z1631,Z1631⟩,(R u49 Z2490 49)⟩,⟨⟨(R u76 Z541 76),Z3248,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1295,Z4769,Z1295,Z1295⟩,⟨(R u109 Z1912 109),Z5702,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2708 113)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2861 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z732,Z3380,Z732,Z732⟩,⟨Z1485,Z5113,Z1485,Z1485⟩,⟨Z2219,Z5890,Z2219,Z2219⟩⟩,⟨⟨Z263,Z3018,Z263,Z263⟩,⟨(R u84 Z968 84),Z3642,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1567,(R Z5296 u106 106),Z1567,Z1567⟩,(R u109 Z2325 109)⟩,⟨⟨Z381,(R u109 Z3145 109),Z381,Z381⟩,⟨(R u85 Z1167 85),Z3868,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1657,Z5462,Z1657,Z1657⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z592 76),Z3267,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1332,Z4788,Z1332,Z1332⟩,⟨Z1989,Z5741,Z1989,Z1989⟩,Z2746⟩⟩,⟨⟨⟨Z88,(R u104 Z2886 104),Z88,Z88⟩,⟨Z762,Z3425,Z762,Z762⟩,⟨Z1513,Z5164,Z1513,Z1513⟩,Z2238⟩,⟨⟨Z292,Z3035,Z292,Z292⟩,⟨(R u84 Z1010 84),Z3737,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1583,Z5329,Z1583,Z1583⟩,(R u45 Z2384 45)⟩,⟨⟨(R u65 Z434 65),Z3197,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1213 84),Z4195,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1773,Z5502,Z1773,Z1773⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R u76 Z612 76),Z3284,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1371,Z4812,Z1371,Z1371⟩,⟨(R u104 Z2013 104),Z5779,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2774⟩⟩,⟨⟨⟨Z141,Z2950,Z141,Z141⟩,⟨Z792,Z3503,Z792,Z792⟩,⟨Z1534,Z5214,Z1534,Z1534⟩,(R Z2265 u12 12)⟩,⟨⟨Z321,Z3058,Z321,Z321⟩,⟨(R u85 Z1058 85),Z3813,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1599,Z5372,Z1599,Z1599⟩,Z2454⟩,⟨⟨Z484,Z3220,Z484,Z484⟩,⟨Z1259,Z4537,Z1259,Z1259⟩,⟨(R (R Z1839 u34 34) u40 40),Z5611,(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u109 Z660 109),Z3300,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1390,(R Z4876 u106 106),Z1390,Z1390⟩,⟨(R u104 Z2067 104),(R Z5839 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z715,Z3322,Z715,Z715⟩,⟨(R Z1471 u21 21),Z5080,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2139,Z5875,Z2139,Z2139⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z2994,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u76 Z822 76),Z3608,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1555,Z5259,Z1555,Z1555⟩,(R u45 Z2312 45)⟩,⟨⟨Z347,Z3099,Z347,Z347⟩,⟨Z1119,Z3848,Z1119,Z1119⟩,⟨Z1639,Z5416,Z1639,Z1639⟩,(R u49 Z2494 49)⟩,⟨⟨(R u76 Z545 76),Z3255,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1315,Z4773,Z1315,Z1315⟩,⟨(R u104 (R u98 Z1951 98) 104),Z5708,(R u104 (R u98 Z1951 98) 104),(R u104 (R u98 Z1951 98) 104)⟩,(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u104 Z2869 104),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z748,Z3386,Z748,Z748⟩,⟨(R u85 Z1490 85),Z5127,(R u85 Z1490 85),(R u85 Z1490 85)⟩,Z2223⟩,⟨⟨Z269,Z3022,Z269,Z269⟩,⟨(R u84 Z972 84),Z3649,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1571,Z5302,Z1571,Z1571⟩,(R u45 Z2330 45)⟩,⟨⟨(R u104 Z389 104),Z3160,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 Z1171 85),Z3885,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u98 Z1751 98),Z5477,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u76 Z596 76),Z3272,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1337,(R Z4792 u106 106),Z1337,Z1337⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,Z2750⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2902 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z769,Z3452,Z769,Z769⟩,⟨Z1522,Z5182,Z1522,Z1522⟩,Z2242⟩,⟨⟨Z296,Z3043,Z296,Z296⟩,⟨(R u84 Z1014 84),Z3761,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1587,Z5351,Z1587,Z1587⟩,(R u109 Z2409 109)⟩,⟨⟨(R u65 Z443 65),Z3201,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1220 84),Z4237,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,(R u49 Z2577 49)⟩,⟨⟨(R u76 Z616 76),Z3288,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1378,Z4832,Z1378,Z1378⟩,⟨Z2023,Z5807,Z2023,Z2023⟩,Z2782⟩⟩,⟨⟨⟨(R u84 Z173 84),Z2962,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z800 u12 12),Z3551,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1538,Z5218,Z1538,Z1538⟩,Z2274⟩,⟨⟨Z325,Z3077,Z325,Z325⟩,⟨(R u85 (R Z1071 u81 81) 85),Z3818,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1603,Z5389,Z1603,Z1603⟩,(R Z2460 u40 40)⟩,⟨⟨(R u76 Z496 76),Z3234,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1264,Z4629,Z1264,Z1264⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5648,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R u20 Z2648 20)⟩,⟨⟨Z683,Z3304,Z683,Z683⟩,⟨(R u20 Z1405 20),Z4892,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u104 Z2071 104),(R Z5849 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2836,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z719,Z3326,Z719,Z719⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨Z2152,Z5880,Z2152,Z2152⟩⟩,⟨⟨Z251,(R Z2998 u106 106),Z251,Z251⟩,⟨(R u84 Z920 84),Z3612,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1559,Z5263,Z1559,Z1559⟩,(R u109 Z2316 109)⟩,⟨⟨Z351,Z3103,Z351,Z351⟩,⟨Z1149,Z3853,Z1149,Z1149⟩,⟨Z1644,Z5435,Z1644,Z1644⟩,(R u49 Z2498 49)⟩,⟨⟨Z550,Z3259,Z550,Z550⟩,⟨Z1320,Z4779,Z1320,Z1320⟩,⟨(R u104 (R u98 Z1962 98) 104),Z5724,(R u104 (R u98 Z1962 98) 104),(R u104 (R u98 Z1962 98) 104)⟩,(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z752,Z3412,Z752,Z752⟩,⟨Z1501,Z5142,Z1501,Z1501⟩,Z2230⟩,⟨⟨Z273,Z3026,Z273,Z273⟩,⟨(R u20 Z1001 20),Z3680,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1575,Z5308,Z1575,Z1575⟩,(R u109 Z2357 109)⟩,⟨⟨(R u104 Z395 104),Z3176,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1180,Z3890,Z1180,Z1180⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5484,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z601 76),Z3276,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1341,Z4796,Z1341,Z1341⟩,⟨(R u104 Z2004 104),Z5749,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2755⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2927 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z773,Z3465,Z773,Z773⟩,⟨Z1526,Z5196,Z1526,Z1526⟩,Z2247⟩,⟨⟨Z300,Z3047,Z300,Z300⟩,⟨(R u84 Z1018 84),Z3765,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1591,Z5364,Z1591,Z1591⟩,(R u109 Z2419 109)⟩,⟨⟨(R u65 Z452 65),Z3206,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1227 84),Z4271,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1808,(R Z5559 u106 106),Z1808,Z1808⟩,(R u113 Z2602 113)⟩,⟨⟨(R u45 Z628 45),Z3292,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1382,Z4854,Z1382,Z1382⟩,⟨(R u104 Z2059 104),Z5814,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2786⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z2969,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u76 Z804 76),Z3559,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1542,Z5236,Z1542,Z1542⟩,(R u76 Z2278 76)⟩,⟨⟨Z331,Z3081,Z331,Z331⟩,⟨Z1076,Z3823,Z1076,Z1076⟩,⟨Z1609,(R Z5402 u106 106),Z1609,Z1609⟩,(R u104 Z2472 104)⟩,⟨⟨Z531,Z3239,Z531,Z531⟩,⟨(R Z1283 u81 81),Z4751,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u104 Z1850 104),Z5657,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u84 Z2669 84)⟩,⟨⟨Z695,Z3308,Z695,Z695⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4896,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2075 104),Z5859,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,Z3373,Z723,Z723⟩,⟨Z1480,Z5099,Z1480,Z1480⟩,⟨Z2199,Z5886,Z2199,Z2199⟩⟩,⟨⟨Z259,Z3005,Z259,Z259⟩,⟨(R u84 Z924 84),Z3616,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1563,Z5267,Z1563,Z1563⟩,(R u109 Z2321 109)⟩,⟨⟨Z356,(R u109 Z3137 109),Z356,Z356⟩,⟨(R u85 Z1159 85),Z3857,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1653,Z5458,Z1653,Z1653⟩,(R u49 Z2502 49)⟩,⟨⟨Z556,Z3263,Z556,Z556⟩,⟨Z1324,Z4784,Z1324,Z1324⟩,⟨(R u98 Z1968 98),Z5731,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2738⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u104 Z2880 104),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z757,Z3418,Z757,Z757⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,Z2234⟩,⟨⟨Z284,Z3031,Z284,Z284⟩,⟨(R u20 Z1006 20),Z3726,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1579,Z5316,Z1579,Z1579⟩,(R u109 Z2364 109)⟩,⟨⟨Z406,Z3191,Z406,Z406⟩,⟨(R u20 Z1200 20),Z3987,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u76 Z606 76),Z3280,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1357,Z4805,Z1357,Z1357⟩,⟨(R u104 Z2009 104),Z5762,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2934 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z777,Z3471,Z777,Z777⟩,⟨Z1530,Z5207,Z1530,Z1530⟩,Z2254⟩,⟨⟨Z309,Z3051,Z309,Z309⟩,⟨(R u84 Z1022 84),Z3773,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1595,Z5368,Z1595,Z1595⟩,(R u109 Z2423 109)⟩,⟨⟨(R Z480 u12 12),Z3210,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1238,Z4447,Z1238,Z1238⟩,⟨(R Z1814 u97 97),Z5582,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u109 Z653 109),Z3296,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1386,Z4858,Z1386,Z1386⟩,⟨(R u104 Z2063 104),Z5826,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2795⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2973,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z809 76),Z3591,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1546,Z5241,Z1546,Z1546⟩,(R u76 Z2288 76)⟩,⟨⟨Z335,Z3085,Z335,Z335⟩,⟨(R u85 Z1106 85),Z3828,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1622,Z5408,Z1622,Z1622⟩,(R u104 Z2479 104)⟩,⟨⟨(R Z536 u12 12),Z3244,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1288,Z4764,Z1288,Z1288⟩,⟨(R u98 Z1858 98),Z5662,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u84 Z2674 84)⟩,⟨⟨Z703,Z3314,Z703,Z703⟩,⟨(R u84 Z1435 84),Z4902,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2079 104),Z5864,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z711,Z3319,Z711,Z711⟩,⟨Z1448,Z5071,Z1448,Z1448⟩,⟨(R u109 Z2121 109),Z5871,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u65 Z231 65),Z2987,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z819,Z3603,Z819,Z819⟩,⟨Z1552,Z5253,Z1552,Z1552⟩,(R u45 Z2304 45)⟩,⟨⟨Z344,Z3091,Z344,Z344⟩,⟨(R u85 Z1111 85),Z3843,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1635,Z5413,Z1635,Z1635⟩,(R u49 Z2491 49)⟩,⟨⟨(R u76 Z542 76),Z3250,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1297,Z4770,Z1297,Z1297⟩,⟨(R Z1920 u97 97),Z5703,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2712 113)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2864 u40 40),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z741,Z3382,Z741,Z741⟩,⟨Z1486,Z5114,Z1486,Z1486⟩,Z2220⟩,⟨⟨Z265,Z3019,Z265,Z265⟩,⟨(R u84 Z969 84),Z3644,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1568,Z5298,Z1568,Z1568⟩,(R u109 Z2326 109)⟩,⟨⟨(R u104 Z383 104),(R u109 Z3147 109),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u85 Z1168 85),Z3875,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1658,Z5463,Z1658,Z1658⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z593 76),Z3269,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1333,Z4789,Z1333,Z1333⟩,⟨Z1990,Z5742,Z1990,Z1990⟩,Z2747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2888,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z764,Z3427,Z764,Z764⟩,⟨Z1516,Z5170,Z1516,Z1516⟩,Z2239⟩,⟨⟨Z293,Z3037,Z293,Z293⟩,⟨(R u84 Z1011 84),Z3756,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1584,Z5336,Z1584,Z1584⟩,(R u45 Z2385 45)⟩,⟨⟨(R u65 Z437 65),Z3198,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1214 84),Z4203,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1786,Z5505,Z1786,Z1786⟩,(R u113 Z2557 113)⟩,⟨⟨(R u76 Z613 76),Z3285,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1373,Z4822,Z1373,Z1373⟩,⟨Z2019,Z5785,Z2019,Z2019⟩,Z2776⟩⟩,⟨⟨⟨(R u20 Z153 20),Z2956,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z793,Z3508,Z793,Z793⟩,⟨Z1535,(R Z5215 u106 106),Z1535,Z1535⟩,(R Z2266 u12 12)⟩,⟨⟨Z322,Z3064,Z322,Z322⟩,⟨(R u85 Z1063 85),Z3814,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1600,Z5373,Z1600,Z1600⟩,(R Z2456 u40 40)⟩,⟨⟨(R Z485 u12 12),Z3222,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1260,Z4539,Z1260,Z1260⟩,⟨(R Z1842 u34 34),Z5615,(R Z1842 u34 34),(R Z1842 u34 34)⟩,Z2626⟩,⟨⟨Z665,Z3301,Z665,Z665⟩,⟨Z1391,Z4878,Z1391,Z1391⟩,⟨(R u104 Z2068 104),(R Z5840 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z716,Z3323,Z716,Z716⟩,⟨(R Z1473 u21 21),(R Z5081 u106 106),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2140,Z5876,Z2140,Z2140⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R Z2995 u106 106),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z827,Z3609,Z827,Z827⟩,⟨Z1556,Z5260,Z1556,Z1556⟩,(R u109 Z2313 109)⟩,⟨⟨Z348,Z3100,Z348,Z348⟩,⟨Z1122,Z3849,Z1122,Z1122⟩,⟨Z1640,Z5417,Z1640,Z1640⟩,(R u49 Z2495 49)⟩,⟨⟨(R u76 Z546 76),Z3256,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1317,Z4774,Z1317,Z1317⟩,⟨(R u104 Z1953 104),Z5711,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2871,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z749,Z3388,Z749,Z749⟩,⟨(R u85 Z1491 85),Z5137,(R u85 Z1491 85),(R u85 Z1491 85)⟩,Z2224⟩,⟨⟨Z270,Z3023,Z270,Z270⟩,⟨(R Z988 u81 81),Z3651,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,(R u45 Z2331 45)⟩,⟨⟨(R u104 Z392 104),Z3169,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1173,Z3887,Z1173,Z1173⟩,⟨(R u98 Z1754 98),Z5480,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u76 Z597 76),Z3273,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1338,Z4793,Z1338,Z1338⟩,⟨Z1997,Z5746,Z1997,Z1997⟩,Z2751⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2908 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z770,Z3458,Z770,Z770⟩,⟨Z1523,Z5189,Z1523,Z1523⟩,Z2243⟩,⟨⟨Z297,Z3044,Z297,Z297⟩,⟨(R u84 Z1015 84),Z3762,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1588,Z5352,Z1588,Z1588⟩,(R u109 Z2410 109)⟩,⟨⟨(R u65 Z446 65),Z3202,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1221 84),Z4249,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,(R u49 Z2586 49)⟩,⟨⟨(R u76 Z617 76),Z3289,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1379,Z4839,Z1379,Z1379⟩,⟨Z2029,Z5808,Z2029,Z2029⟩,Z2783⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z2965,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z801,Z3553,Z801,Z801⟩,⟨Z1539,Z5219,Z1539,Z1539⟩,(R u76 Z2275 76)⟩,⟨⟨Z326,Z3078,Z326,Z326⟩,⟨(R u85 (R Z1072 u81 81) 85),Z3820,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1604,Z5391,Z1604,Z1604⟩,(R Z2461 u40 40)⟩,⟨⟨(R u76 Z497 76),Z3235,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1265,(R Z4659 u106 106),Z1265,Z1265⟩,⟨(R u98 Z1846 98),Z5649,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u84 Z2661 84)⟩,⟨⟨Z685,Z3305,Z685,Z685⟩,⟨(R u20 Z1412 20),Z4893,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u104 Z2072 104),(R Z5850 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z720,Z3327,Z720,Z720⟩,⟨Z1477,Z5092,Z1477,Z1477⟩,⟨Z2189,Z5881,Z2189,Z2189⟩⟩,⟨⟨Z255,Z2999,Z255,Z255⟩,⟨(R u84 Z921 84),Z3613,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1560,Z5264,Z1560,Z1560⟩,(R u109 Z2317 109)⟩,⟨⟨Z352,Z3104,Z352,Z352⟩,⟨Z1154,Z3854,Z1154,Z1154⟩,⟨Z1646,Z5442,Z1646,Z1646⟩,(R u49 Z2499 49)⟩,⟨⟨Z551,Z3260,Z551,Z551⟩,⟨Z1321,Z4780,Z1321,Z1321⟩,⟨(R u104 (R u98 Z1963 98) 104),Z5728,(R u104 (R u98 Z1963 98) 104),(R u104 (R u98 Z1963 98) 104)⟩,Z2734⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u104 Z2876 104),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z753,Z3413,Z753,Z753⟩,⟨Z1503,Z5143,Z1503,Z1503⟩,Z2231⟩,⟨⟨Z276,Z3028,Z276,Z276⟩,⟨(R u20 Z1002 20),Z3684,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1576,Z5309,Z1576,Z1576⟩,(R u109 Z2358 109)⟩,⟨⟨(R u104 Z397 104),Z3185,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u20 Z1187 20),Z3891,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5485,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u76 Z602 76),Z3277,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1344,Z4797,Z1344,Z1344⟩,⟨(R u104 Z2006 104),Z5750,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2928 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z774,Z3467,Z774,Z774⟩,⟨Z1527,Z5197,Z1527,Z1527⟩,Z2248⟩,⟨⟨Z304,Z3048,Z304,Z304⟩,⟨(R u84 Z1019 84),Z3767,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1592,Z5365,Z1592,Z1592⟩,(R u109 Z2420 109)⟩,⟨⟨Z455,Z3207,Z455,Z455⟩,⟨Z1232,Z4319,Z1232,Z1232⟩,⟨Z1809,(R Z5568 u106 106),Z1809,Z1809⟩,(R u113 Z2603 113)⟩,⟨⟨(R u45 Z634 45),Z3293,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1383,Z4855,Z1383,Z1383⟩,⟨(R u104 Z2060 104),Z5815,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2787⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2970,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z806,Z3560,Z806,Z806⟩,⟨Z1543,Z5237,Z1543,Z1543⟩,Z2285⟩,⟨⟨Z332,Z3082,Z332,Z332⟩,⟨Z1096,Z3824,Z1096,Z1096⟩,⟨Z1610,Z5404,Z1610,Z1610⟩,(R u104 Z2475 104)⟩,⟨⟨(R Z533 u12 12),Z3241,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1285 u81 81),Z4752,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 (R u98 Z1855 98) 104),Z5658,(R u104 (R u98 Z1855 98) 104),(R u104 (R u98 Z1855 98) 104)⟩,(R u84 Z2670 84)⟩,⟨⟨Z698,Z3311,Z698,Z698⟩,⟨(R u84 Z1429 84),Z4899,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2076 104),Z5860,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z3375,Z724,Z724⟩,⟨(R u85 Z1481 85),Z5101,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2209,Z5887,Z2209,Z2209⟩⟩,⟨⟨Z260,Z3006,Z260,Z260⟩,⟨(R Z934 u81 81),Z3618,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1564,Z5280,Z1564,Z1564⟩,(R u109 Z2322 109)⟩,⟨⟨Z367,(R u109 Z3139 109),Z367,Z367⟩,⟨Z1164,Z3860,Z1164,Z1164⟩,⟨Z1654,Z5459,Z1654,Z1654⟩,(R u49 Z2503 49)⟩,⟨⟨Z557,Z3264,Z557,Z557⟩,⟨Z1326,Z4785,Z1326,Z1326⟩,⟨(R u98 Z1969 98),(R Z5735 u106 106),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2743⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z758,Z3420,Z758,Z758⟩,⟨Z1510,Z5147,Z1510,Z1510⟩,Z2235⟩,⟨⟨Z285,Z3032,Z285,Z285⟩,⟨(R u84 Z1007 84),Z3730,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1580,Z5322,Z1580,Z1580⟩,(R u109 Z2365 109)⟩,⟨⟨(R u1 Z408 1),Z3193,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1201 20),Z4121,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,(R u113 Z2553 113)⟩,⟨⟨(R u76 Z607 76),Z3281,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1360,Z4808,Z1360,Z1360⟩,⟨(R u104 Z2010 104),Z5775,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2937 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z781,Z3472,Z781,Z781⟩,⟨Z1531,Z5209,Z1531,Z1531⟩,Z2256⟩,⟨⟨Z310,Z3052,Z310,Z310⟩,⟨(R u85 Z1051 85),Z3774,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1596,Z5369,Z1596,Z1596⟩,(R u109 Z2424 109)⟩,⟨⟨(R Z481 u12 12),Z3211,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1247,Z4497,Z1247,Z1247⟩,⟨(R Z1815 u97 97),Z5584,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u109 Z654 109),Z3297,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1387,Z4860,Z1387,Z1387⟩,⟨(R u104 Z2064 104),Z5830,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2796⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2976,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z810 76),Z3598,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1547,Z5243,Z1547,Z1547⟩,(R Z2289 u106 106)⟩,⟨⟨Z336,Z3086,Z336,Z336⟩,⟨(R u85 Z1107 85),Z3829,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1628,Z5409,Z1628,Z1628⟩,Z2480⟩,⟨⟨(R Z537 u12 12),Z3245,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1291,Z4766,Z1291,Z1291⟩,⟨(R u45 Z1873 45),Z5666,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2675⟩,⟨⟨Z705,Z3315,Z705,Z705⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4903,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2080 104),Z5865,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2819⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
