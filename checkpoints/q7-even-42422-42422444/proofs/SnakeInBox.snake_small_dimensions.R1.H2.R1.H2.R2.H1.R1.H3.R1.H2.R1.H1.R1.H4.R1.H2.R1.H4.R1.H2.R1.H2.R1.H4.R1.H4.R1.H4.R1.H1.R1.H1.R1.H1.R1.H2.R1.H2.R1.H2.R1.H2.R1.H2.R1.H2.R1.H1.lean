import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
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
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s28864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561923891284) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8265123235300205346880) (lf 1335331) (lf 1335331)) (node (lf 14027432077) (lf 7453223280784909303834) (lf 14027432077) (lf 14027432077)) (lf 17181819102)) (node (node (lf 95118293082253) (lf 954865381221548056) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1103509462121775126) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967005383) (lf 8560226089090658467876) (lf 14967005383) (lf 14967005383)) (lf 3195173)) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 101167352135846) (lf 5682263784414951669772) (lf 101167352135846) (lf 101167352135846)) (node (lf 1843297) (lf 1071967769371164734) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 1279039888305635340) (lf 128657894244448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 7453205263087864905748) (lf 15235342531) (lf 15235342531)) (lf 136355080093896) (lf 102258474024971))) (node (node (node (lf 1204359) (lf 15436177510) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9150593976835685220424) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 7453223284083444187168) (lf 14027448519) (lf 14027448519)) (lf 3318163)) (node (node (lf 9961593105864873607178) (lf 15705145368) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449485359) (lf 1103512761596231716) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 1071957877524906022) (lf 53332287234073) (lf 53332287234073)) (lf 3309873)) (node (node (lf 116558702747780) (lf 116559775957032) (lf 116558702747780) (lf 116558702747780)) (node (lf 1414164371814629402) (lf 6051225687487578062860) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1153045214564942032) (lf 3252619)) (node (node (lf 103914386137229) (lf 981890277923356724) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 7453277320681902964756) (lf 1630279) (lf 1630279)) (lf 16040943823) (lf 100067101990966))) (node (node (node (lf 2483200005) (lf 10469212184) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 1053965472334872660) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573325) (lf 909815090625626144) (lf 123709085573325) (lf 123709085573325)) (lf 3293453)) (node (node (lf 1187857) (lf 954848888546983964) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 1103490772168654896) (lf 3288719401) (lf 3288719401)) (node (lf 122610245001371) (lf 909820588183765034) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 5972893719) (lf 1008916274136809512) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244527) (lf 7453277316283856453644) (lf 35738356244527) (lf 35738356244527)) (lf 57731273252903) (lf 9060122648)) (node (node (lf 4228112407) (lf 102266795671606) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 999880487445659668) (lf 1646665) (lf 1646665)) (lf 679987) (lf 102263641554996))) (node (node (node (lf 1188989886728962052) (lf 15704883224) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 828753601907441700) (lf 14698586323) (lf 14698586323)) (lf 3522841)) (node (node (lf 14027202705) (lf 10469408796) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1103492972668338246) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 8560226095687728234544) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 120407194837147) (lf 116559775957044) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171361) (lf 675621312126959636) (lf 106115557171361) (lf 106115557171361)) (lf 1071984270166769830) (lf 136348502523928)) (node (node (lf 87046200935750735069642768) (lf 109963645616186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1486230763019452426) (lf 792716003695263766) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 206716307161192) (lf 128655074705419)))) (node (node (node (node (lf 155659) (lf 1008922873824018516) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 9150593972437638709312) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 7453250302382673575962) (lf 1695823) (lf 1695823)) (lf 2105593)) (node (node (lf 112711552835717) (lf 128655343173656) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 134702523744288) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899888326) (lf 828759099599880230) (lf 14899888326) (lf 14899888326)) (lf 3260711)) (node (node (lf 46732801155093) (lf 8043735265026314502172) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617260679318) (lf 6272559594774731063308) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332287299617) (lf 936857580050448454) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 88521223397517) (lf 900819985864507444) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295834819) (lf 6493992585651732906004) (lf 14295834819) (lf 14295834819)) (lf 131407411962027) (lf 116557292929064))) (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 11074289796) (lf 14228750420) (lf 11074289796) (lf 11074289796)) (node (lf 14966972619) (lf 828753601639006240) (lf 14966972619) (lf 14966972619)) (lf 3547567)) (node (node (lf 1433745) (lf 1117009263874179096) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 134701314981926) (lf 4228243495) (lf 4228243495)) (node (lf 12691900403601361141784) (lf 7453376409769309945894) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3506485)) (node (node (lf 1252030384833749010) (lf 102258474123304) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 103366643826842) (lf 693631314334793740) (lf 103366643826842) (lf 103366643826842)) (lf 1153045214430625952) (lf 3506553)) (node (node (lf 8117414157133615939732) (lf 1008916274136809524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630151012419) (lf 101165002588180) (lf 56630151012419) (lf 56630151012419)) (lf 1076488969238724782) (lf 13691617291))) (node (node (node (lf 11074183301) (lf 102258474024984) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1117021364676395092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556881) (lf 891800693055733792) (lf 123709085556881) (lf 123709085556881)) (lf 3244303)) (node (node (lf 5435957261) (lf 1116978477548240924) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1103509463866605616) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 8191264189316566958122) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440961)) (node (node (lf 5972959257) (lf 15705145384) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148511) (lf 7453376395475658784780) (lf 34638576148511) (lf 34638576148511)) (lf 131407277777123) (lf 102263909990424)) (node (node (lf 10805829783) (lf 13691699254) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 7453205264187376533526) (lf 57730333745223) (lf 57730333745223)) (lf 2007219) (lf 116557292929076))) (node (node (node (lf 221195) (lf 109955995041816) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 1103509461450686476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728707) (lf 8560036937906308562980) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 1812111379) (lf 7084387479601361141788) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 1103509465343000646) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576312652513787934) (lf 108863999901766) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244369)) (node (node (lf 120409073868947) (lf 12483657786) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 6051225691885624573972) (lf 141300197695649) (lf 141300197695649)) (lf 7047274569) (lf 85771235524636)) (node (node (lf 123705863954589) (lf 9150539925943575281722) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206375243971) (lf 7453376400973216923670) (lf 129206375243971) (lf 129206375243971)) (lf 140754200461544) (lf 981886982677020730)))) (node (node (node (node (lf 548883) (lf 1117009264881107028) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 13691846728) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 909811792090742810) (lf 7449747535) (lf 7449747535)) (lf 17249018049)) (node (node (lf 7527046280383705464964) (lf 128655745875992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1103509462792863776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122059885166742) (lf 8560081975002093977638) (lf 122059885166742) (lf 122059885166742)) (lf 3195179)) (node (node (lf 83418980732527781374738436) (lf 119857237147676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 7305577262904345001996) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401054597152) (lf 8560226109981379395658) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 103914386186389) (lf 954865381221548084) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295834757) (lf 6272640663966070390804) (lf 14295834757) (lf 14295834757)) (lf 130857655943338) (lf 327691))) (node (node (node (lf 1597603) (lf 819740897712504856) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 1117015866581385312) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040845519) (lf 7453250305681208459296) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 1695883) (lf 15033171992) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 134701315194918) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275530) (lf 8191264187117543702566) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871)) (node (node (lf 12282159251) (lf 123151745187880) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 7453205258689818394636) (lf 12953559227) (lf 12953559227)) (lf 15504007331) (lf 3416479)) (node (node (lf 1302559) (lf 1008922871206674484) (lf 1302559) (lf 1302559)) (node (lf 1468229558850879559) (lf 7453376399873705295892) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 860241) (lf 119858310889483))) (node (node (node (lf 1368199) (lf 123151745089560) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 9150593986731289870426) (lf 2751782949) (lf 2751782949)) (node (lf 941365585509941392) (lf 8781559994178788212768) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195157)) (node (node (lf 3288604689) (lf 128654404452380) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 134703731900490) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853197) (lf 101166881636400) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 50029725442067) (lf 1008926169741606952) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893667069982) (lf 8560226075896518934540) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407277777063) (lf 13691314200)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 7453223278585886048278) (lf 7047094345) (lf 7047094345)) (lf 134155586912434) (lf 1138740))) (node (node (node (lf 1269899) (lf 426008) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 134702523645972) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 7453277329477995986980) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1103509465611436106) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843423) (lf 999910180299456586) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 8043618171440365453450) (lf 13423181896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620096835744) (lf 693635712381304852) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 8121032777) (lf 112160655245323)) (node (node (lf 123708011454621) (lf 9150593969139103825978) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634004080183119200394) (lf 8781559988681230073878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2105589) (lf 128655343837242)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 9150539933640156676168) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 8191264180520473935898) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 647185) (lf 13422362648) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1103492970386636836) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 936849888703545382) (lf 66526426865737) (lf 66526426865737)) (lf 3178801)) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 8191020978444014092300) (lf 1531963) (lf 1531963)) (lf 123710025113761) (lf 3309935)) (node (node (lf 103914654638229) (lf 1035930175722176564) (lf 103914654638229) (lf 103914654638229)) (node (lf 112163609395332) (lf 7453232284685629177876) (lf 112163609395332) (lf 112163609395332)) (lf 1648378493358686254) (lf 136348502523944))) (node (node (node (lf 172037) (lf 112160655245336) (lf 172037) (lf 172037)) (node (lf 10847144907794660253730) (lf 8265123246295321624660) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6510223439) (lf 8781442900588476366880) (lf 6510223439) (lf 6510223439)) (lf 3178765)) (node (node (lf 1433759) (lf 16643981336) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1103490771766001706) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 8560226090190170095654) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162431)) (node (node (lf 1677910037) (lf 954865381221548072) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 7453232280287582666764) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 85771235328024)) (node (node (lf 6375612447) (lf 15033172020) (lf 6375612447) (lf 6375612447)) (node (lf 15503794375) (lf 8781559987581718446100) (lf 15503794375) (lf 15503794375)) (lf 1657385142991847472) (lf 1409035))) (node (node (node (lf 4899282969) (lf 109962706092056) (lf 4899282969) (lf 4899282969)) (node (lf 3288670245) (lf 16644915320) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 1044923081460219936) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 11879456909) (lf 112160655441948) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 134703462531134) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 909823887658270768) (lf 15101304989) (lf 15101304989)) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 6124994653782087483412) (lf 175926223028272) (lf 175926223028272)) (lf 131407143297191) (lf 119856096296984)) (node (node (lf 53328528777241) (lf 136351656640566) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 7453232285785140805654) (lf 128107132035271) (lf 128107132035271)) (lf 8121147447) (lf 981884783653765174))) (node (node (node (lf 9887580933094851559428) (lf 128655074705432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 1103509461987557396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 186922882998292) (lf 1044936279626416164) (lf 186922882998292) (lf 186922882998292)) (lf 3211553)) (node (node (lf 14161207443) (lf 8265006121918684200988) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 134705744511064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 909835981346619454) (lf 1827035) (lf 1827035)) (lf 3277145)) (node (node (lf 18143888236557) (lf 1117009267364134996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 6493974571253223391252) (lf 1663171) (lf 1663171)) (lf 136904835915977) (lf 11543863336)) (node (node (lf 1008911880453079196) (lf 9150485886046581620800) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 121510062301387) (lf 6125039693076896153626) (lf 121510062301387) (lf 121510062301387)) (lf 2007229) (lf 954873081225707592))))) (node (node (node (node (node (lf 155653) (lf 119860458373131) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 738675007189975066) (lf 121510062301325) (lf 121510062301325)) (lf 2097390)) (node (node (lf 112710479126669) (lf 981886979388424216) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1103492969715548186) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005335) (lf 1044925280483475492) (lf 14967005335) (lf 14967005335)) (lf 3162407)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (node (lf 101167352135830) (lf 5903624713299868942348) (lf 101167352135830) (lf 101167352135830)) (node (lf 53332690018385) (lf 1044949469739221054) (lf 53332690018385) (lf 53332690018385)) (lf 3162463)) (node (node (lf 1279038238836817932) (lf 1117015864433901664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 720657310145576980) (lf 14161633475) (lf 14161633475)) (lf 136355080093896) (lf 102263909990440))) (node (node (node (lf 1335431) (lf 1916939) (lf 1335431) (lf 1335431)) (node (lf 1315073083908046852) (lf 126457259802696) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14966989007) (lf 7674584212968361459744) (lf 14966989007) (lf 14966989007)) (lf 3350935)) (node (node (lf 1187979) (lf 1008922871206674456) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1103475378334548006) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 909818389160509478) (lf 66526963769369) (lf 66526963769369)) (lf 3375413)) (node (node (lf 1237015) (lf 123156845821992) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 6125012663782550487052) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1013431976714698912) (lf 3408249)) (node (node (lf 121506572181645) (lf 1008911876090232884) (lf 121506572181645) (lf 121506572181645)) (node (lf 43435608825923) (lf 792714904183635988) (lf 43435608825923) (lf 43435608825923)) (lf 16040943791) (lf 102266124582923))) (node (node (node (lf 10000375941) (lf 128653329661976) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9150593983432754987092) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085573321) (lf 1044923081460006944) (lf 123709085573321) (lf 123709085573321)) (lf 3326221)) (node (node (lf 139277) (lf 1008892084880736284) (lf 139277) (lf 139277)) (node (lf 4362477615) (lf 1103492971191943216) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253867210) (lf 7453376411968333201450) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 2214797333) (lf 13422362664) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244511) (lf 909828289194442764) (lf 35738356244511) (lf 35738356244511)) (lf 61029808136231) (lf 9328558104)) (node (node (lf 6375596055) (lf 8265042165009354391606) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1044916484390453268) (lf 48933703852103) (lf 48933703852103)) (lf 1666396739890462770) (lf 102263909990452))) (node (node (node (lf 1188989886728962064) (lf 136350985551896) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 10994520702000933650442) (lf 1103490769752735756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916739) (lf 7305658340891777351716) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 936845490254913676) (lf 1116978477548339228) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824099) (lf 1103496271203270726) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034767) (lf 111063023042622) (lf 53332690034767) (lf 53332690034767)) (lf 3342667)) (node (node (lf 102814874558611) (lf 1409076) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557105825) (lf 7453160227091591118868) (lf 106115557105825) (lf 106115557105825)) (lf 1071983720075411622) (lf 94568469200907)) (node (node (lf 87046201075363972919820304) (lf 13691732026) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1486237360290619402) (lf 909828289865531414) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 206716307161176) (lf 112162668757003)))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 15705047104) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 7453277323980437848090) (lf 5436465227) (lf 5436465227)) (lf 2105569)) (node (node (lf 112711552966797) (lf 1116994970222805016) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 1103490771094913056) (lf 103915728511117) (lf 103915728511117)) (node (lf 14899888278) (lf 7305703377987562766374) (lf 14899888278) (lf 14899888278)) (lf 3309863)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 6493920523659648335884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315920) (lf 8560226107782356140102) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408225)) (node (node (lf 103914654638235) (lf 12214255668) (lf 103914654638235) (lf 103914654638235)) (node (lf 14295867587) (lf 738671706910261268) (lf 14295867587) (lf 14295867587)) (lf 131407411765419) (lf 119855827861544))) (node (node (node (lf 1597579) (lf 85764591550488) (lf 1597579) (lf 1597579)) (node (lf 11544076420) (lf 128657089200212) (lf 11544076420) (lf 11544076420)) (node (lf 16040714443) (lf 7453232291282698944544) (lf 16040714443) (lf 16040714443)) (lf 3383707)) (node (node (lf 1695889) (lf 1008926169741606936) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1103490771497566246) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987383320) (lf 891803991590617126) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3522869)) (node (node (lf 1252030385236410391) (lf 13690634280) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 103366643761306) (lf 6051252709085342334988) (lf 103366643761306) (lf 103366643761306)) (lf 6913024067) (lf 3539321)) (node (node (lf 8117414157133615939724) (lf 13422362676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468216364308684866) (lf 909808493555859476) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 7449944145) (lf 13691617419))) (node (node (node (lf 1220741) (lf 105557411561496) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 123159932829786) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085524113) (lf 7674755349754201849888) (lf 123709085524113) (lf 123709085524113)) (lf 3260687)) (node (node (lf 270353) (lf 94568469397532) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 1103512762401538096) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 8560199070791429079082) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473729)) (node (node (lf 10330573015638421454868) (lf 1008922871206674472) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96111964126363120197550110) (lf 7674755338759085572108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 128108608643271) (lf 105562444922904)) (node (node (lf 14966595743) (lf 128656552149046) (lf 14966595743) (lf 14966595743)) (node (lf 5973286983) (lf 720658409657204758) (lf 5973286983) (lf 5973286983)) (lf 1859795) (lf 116557561364532))) (node (node (node (lf 352267) (lf 116553870114840) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 1103472078591655956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728659) (lf 7453250307880231714852) (lf 1728659) (lf 1728659)) (lf 3293467)) (node (node (lf 1812127763) (lf 7379535384781250838556) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 1103512763877933126) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312102422429726) (lf 1044943977549987910) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3260753)) (node (node (lf 6862900449933387776138) (lf 954868685662224448) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 6125012668180596998164) (lf 141300197630113) (lf 141300197630113)) (lf 7047274537) (lf 819740903416971292)) (node (node (lf 123708011454623) (lf 8265123232001670463546) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314784459) (lf 7674755344256643710998) (lf 129207314784459) (lf 129207314784459)) (lf 140754200461496) (lf 1008908580441292858)))) (node (node (node (node (lf 548899) (lf 1008926172627337306) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1117004871196672072) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 7453376403172240179226) (lf 5302214727) (lf 5302214727)) (lf 17248821441)) (node (node (lf 139275) (lf 954873077803057176) (lf 139275) (lf 139275)) (node (lf 846773498580123788) (lf 1103473179177041956) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287332425) (lf 101166210334758) (lf 53332287332425) (lf 53332287332425)) (lf 3244331)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 7453151215494289850380) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212113) (lf 999910174259609674) (lf 123710025212113) (lf 123710025212113)) (lf 3539297)) (node (node (lf 121506572230805) (lf 981886979388424244) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295867525) (lf 6494001592850987663380) (lf 14295867525) (lf 14295867525)) (lf 129207784521898) (lf 1138728))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 15436709990) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 7453277327278972731424) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 1302663) (lf 128657893621784) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1103509463195516966) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 8560199068592405823526) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359035)) (node (node (lf 12282224791) (lf 426024) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 720652912099065868) (lf 12685107373) (lf 12685107373)) (lf 15772442819) (lf 3383707)) (node (node (lf 2214846491) (lf 14227767348) (lf 2214846491) (lf 2214846491)) (node (lf 1468229558850871362) (lf 7674755343157132083220) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 860209) (lf 119858311290970))) (node (node (node (lf 1630343) (lf 327704) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 136354072559706) (lf 3288670247) (lf 3288670247)) (node (lf 1008921229322190992) (lf 936836689329520672) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162391)) (node (node (lf 5436088337) (lf 837755296490618908) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 134704134553680) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832853149) (lf 1044936280431722544) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 50031738724379) (lf 14630469672) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 1044912086343942156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 128108608413863) (lf 13691346968)) (node (node (lf 999887088878043286) (lf 8486511180285328752694) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7047159881) (lf 738672808166719510) (lf 7047159881) (lf 7047159881)) (lf 2040053) (lf 837769590141796363))) (node (node (node (lf 1400971) (lf 136347495333912) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 1103490770289606676) (lf 129205167038635) (lf 129205167038635)) (node (lf 186922882998354) (lf 792723700276658212) (lf 186922882998354) (lf 186922882998354)) (lf 3490077)) (node (node (lf 14161191059) (lf 8264979100320919928860) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1103512764146368586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 114361558040656) (lf 15101321423) (lf 15101321423)) (lf 3490133)) (node (node (lf 8043618172539877081226) (lf 1671340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 6051252713483388846100) (lf 1597507) (lf 1597507)) (lf 8121032745) (lf 954848891969896476)) (node (node (lf 123708011454609) (lf 15704997946) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634058123378647646346) (lf 8560226081394077073430) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2105565) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 119860189937736) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1044919782925336602) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 385035) (lf 128656282812440) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 1103496268921569316) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 101166210547750) (lf 48933972287513) (lf 48933972287513)) (lf 3211569)) (node (node (lf 116558702747794) (lf 11543150632) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 8559955859918876213260) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490593) (lf 3457393)) (node (node (lf 121506840682645) (lf 128655343173684) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561655906436) (lf 747678907909849108) (lf 116561655906436) (lf 116561655906436)) (lf 16040943847) (lf 11543150603))) (node (node (node (lf 303109) (lf 954848888546885656) (lf 303109) (lf 303109)) (node (lf 10847144912192706764834) (lf 119860995244116) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6510223433) (lf 909828290536620064) (lf 6510223433) (lf 6510223433)) (lf 3195149)) (node (node (lf 1695903) (lf 85765396955164) (lf 1695903) (lf 1695903)) (node (lf 1071953480082866342) (lf 1103492970789290026) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610379350219) (lf 1044926379995103270) (lf 122610379350219) (lf 122610379350219)) (lf 3211583)) (node (node (lf 48929945346069) (lf 981886979388424232) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 747674509863337996) (lf 12684992669) (lf 12684992669)) (lf 61029942616135) (lf 9060024344)) (node (node (lf 2080595991) (lf 15435874356) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 936830092259754004) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 1409163))) (node (node (node (lf 1188972293469110276) (lf 116559775957016) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 57727649128485) (lf 1103463281961631756) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 8560289137286418513952) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 14026940557) (lf 954848888547082268) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 134703730999358) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 8191264192615101841456) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 85232590957989897477251082) (lf 15435874344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028256) (lf 6272568606372032331796) (lf 175926223028256) (lf 175926223028256)) (lf 1071984270166999238) (lf 123154362794008)) (node (node (lf 53330676293661) (lf 7822284280641524072506) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077641) (lf 747680007421476886) (lf 15638077641) (lf 15638077641)) (lf 7986798647) (lf 1008906381418037302))) (node (node (node (lf 9887580933094851559428) (lf 864793387331960856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 1103512760522489876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 909817289648881700) (lf 14295916693) (lf 14295916693)) (lf 3244321)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1103509466953613406) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070879) (lf 936859778536783934) (lf 14967070879) (lf 14967070879)) (lf 3359067)) (node (node (lf 15944730714125) (lf 14631141466) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 828750302298767380) (lf 1728707) (lf 1728707)) (lf 136355080093896) (lf 9060122664)) (node (node (lf 8265006124671624773776) (lf 13691781184) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832738507) (lf 828750302701420570) (lf 14832738507) (lf 14832738507)) (lf 1810621) (lf 1008916276754251848))))) (node (node (node (node (node (lf 286725) (lf 1671303) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 828753601236353050) (lf 14832738445) (lf 14832738445)) (lf 2097374)) (node (node (lf 112711552868493) (lf 12482723864) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1103473178908606496) (lf 95119232770189) (lf 95119232770189)) (node (lf 14161600663) (lf 828755801064947750) (lf 14161600663) (lf 14161600663)) (lf 3211559)) (node (node (lf 29139004497941) (lf 9150485866255372320796) (lf 29139004497941) (lf 29139004497941)) (node (lf 828762948696850582) (lf 6051198665889813790732) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690018337) (lf 127550328864830) (lf 53332690018337) (lf 53332690018337)) (lf 3211615)) (node (node (lf 1279039888305586188) (lf 1917100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 6125057704176870785044) (lf 15235375299) (lf 15235375299)) (lf 16644907208) (lf 105562176487464))) (node (node (node (lf 1597575) (lf 1917067) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 15705112648) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 738678305724858400) (lf 16040730831) (lf 16040730831)) (lf 3482023)) (node (node (lf 1187975) (lf 14227767320) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1103478676869480486) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 91265371193382) (lf 66526426767385) (lf 66526426767385)) (lf 3391797)) (node (node (lf 10256632915856673923090) (lf 1409064) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 102816351084699) (lf 828747003226963980) (lf 102816351084699) (lf 102816351084699)) (lf 1153045214564941984) (lf 3424633)) (node (node (lf 6936696433977169445004) (lf 12885426228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56629748359235) (lf 101165002375188) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055) (lf 102266125246522))) (node (node (node (lf 11074117765) (lf 1116978477548142616) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 15705210964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085556937) (lf 7453376406470775062560) (lf 123709085556937) (lf 123709085556937)) (lf 3162383)) (node (node (lf 2214731789) (lf 10469310492) (lf 2214731789) (lf 2214731789)) (node (lf 4362477609) (lf 1103496269726875696) (lf 4362477609) (lf 4362477609)) (node (lf 999920078253867162) (lf 7674755355251759988778) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375425)) (node (node (lf 48930482233365) (lf 123158993305640) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211759) (lf 909804095509348364) (lf 35738356211759) (lf 35738356211759)) (lf 65427854647335) (lf 100064618266648)) (node (node (lf 6375858207) (lf 109963377180726) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 7453178242589612261398) (lf 57729796874311) (lf 57729796874311)) (lf 2007267) (lf 13691314228))) (node (node (node (lf 1138699) (lf 102258474123288) (lf 1138699) (lf 1138699)) (node (lf 1342097980609806346) (lf 1103492968776024076) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14295916691) (lf 7453232293481722200100) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 1204243) (lf 918834390011133980) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 134703462678598) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 909835988728627270) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833)) (node (node (lf 120407060603027) (lf 12215222326) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 675621313871790100) (lf 106115288670369) (lf 106115288670369)) (lf 1908841) (lf 94568470110236)) (node (node (lf 87046201075363972919787536) (lf 8265096210403906191418) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 101165136805910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307046488) (lf 954865384644313146)))) (node (node (node (node (lf 548875) (lf 14227767307) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 909828290133966874) (lf 5436465223) (lf 5436465223)) (lf 2105537)) (node (node (lf 6346382602072256233604) (lf 954868679756480536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1103492970118201376) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094483606) (lf 7453277330577507614758) (lf 14094483606) (lf 14094483606)) (lf 3326247)) (node (node (lf 46732801187861) (lf 1053958871506911260) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417590) (lf 828743704692031500) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457315872) (lf 1044943972181147718) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440993)) (node (node (lf 121506840682651) (lf 864793387331960884) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295867593) (lf 7453223277486374420500) (lf 14295867593) (lf 14295867593)) (lf 130857656139978) (lf 123154362794024))) (node (node (node (lf 1335443) (lf 94568469200920) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 14631403610) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 747685504979615776) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 1302667) (lf 14630469656) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 1103492970520854566) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 7674755353052736733222) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 1252030385236402194) (lf 116553870114856) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 846779546229620890) (lf 6125039685380314759180) (lf 846779546229620890) (lf 846779546229620890)) (lf 15772475619) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 1117002666804314164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106405347394) (lf 81369766543380) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7449944113) (lf 116559775957003))) (node (node (node (lf 1351813) (lf 109955994943512) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 8486511200076538052698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322191048) (lf 909815091565248544) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293455)) (node (node (lf 401425) (lf 954857689472204828) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 16443179070) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 1044928579018358826) (lf 15101305051) (lf 15101305051)) (lf 3506497)) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570990) (lf 909804096448970764) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 128108608643239) (lf 109960223064088)) (node (node (lf 10671579287) (lf 116560447045686) (lf 10671579287) (lf 10671579287)) (node (lf 7047028807) (lf 6125057705276382412822) (lf 7047028807) (lf 7047028807)) (lf 1859763) (lf 119855827861556))) (node (node (node (lf 614411) (lf 119852807651352) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1103473178103300116) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 828759099465662500) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 10134659219) (lf 918836589034422300) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 1103496271471706186) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321435) (lf 936859785516154954) (lf 15101321435) (lf 15101321435)) (lf 3342673)) (node (node (lf 8043492070650799079562) (lf 12886310976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620096901296) (lf 828747003763834900) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 66527500755017) (lf 837755301926486044)) (node (node (lf 106113677893777) (lf 9150566947541339553850) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314800843) (lf 909809594007109654) (lf 129207314800843) (lf 129207314800843)) (lf 136905574121656) (lf 12482723851)))) (node (node (node (node (lf 9518817198302440800260) (lf 14630469643) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11476983971) (lf 8265096218100487585864) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 7674755346455666966554) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 253969) (lf 981894675969933336) (lf 253969) (lf 253969)) (node (lf 846771849111306380) (lf 1103478676735262756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 891813892429758502) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 117108525670533) (lf 1053965468576776220) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 7674512144379207122956) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212065) (lf 1071967769371279434) (lf 123710025212065) (lf 123710025212065)) (lf 3359079)) (node (node (lf 121506572230797) (lf 1008908577555300404) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561924391106) (lf 828753600833699860) (lf 116561924391106) (lf 116561924391106)) (lf 1071985919098699946) (lf 126453166161960))) (node (node (node (lf 1089541) (lf 864776894657298456) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1917132) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 7674638256163890004000) (lf 53331750412361) (lf 53331750412361)) (lf 3293449)) (node (node (lf 1433735) (lf 1117015860944044056) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1103512761730449446) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224209946) (lf 8781559997477323096102) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 819742003734659206) (lf 1008906378532012072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 7453223273088327909388) (lf 12685107357) (lf 12685107357)) (lf 15772442787) (lf 9060024331)) (node (node (lf 2214846487) (lf 1008926169741606964) (lf 2214846487) (lf 2214846487)) (node (lf 13490512067) (lf 909808494495481876) (lf 13490512067) (lf 13490512067)) (lf 663601) (lf 123156845821963))) (node (node (node (lf 2751668241) (lf 15703801880) (lf 2751668241) (lf 2751668241)) (node (lf 57727649128487) (lf 136354475212896) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322158224) (lf 8560226086891635212320) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211543)) (node (node (lf 5436219409) (lf 864776894657495068) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 16443179096) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305045) (lf 909823886718648368) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 50031738740763) (lf 1117012562409111592) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 5682272796012252938260) (lf 1581121) (lf 1581121)) (lf 131407143526567) (lf 116557292929048)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 6494001593950499291158) (lf 14027399367) (lf 14027399367)) (lf 2007253) (lf 837769595577647158))) (node (node (node (lf 1663115) (lf 1008906378532012056) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1103492969312894996) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531272257522515988) (lf 8560081973902582349860) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522845)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1103509466014089296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 1044949475108126800) (lf 15101321375) (lf 15101321375)) (lf 3539285)) (node (node (lf 1286173) (lf 1008922876307046484) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 6125039689778361270292) (lf 5033746499) (lf 5033746499)) (lf 7047028777) (lf 954848892238331932)) (node (node (lf 864779649745649808) (lf 136351925076026) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634058124478159274122) (lf 1044917583902081046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105533) (lf 900825487650652224)))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 123158724870216) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 6125057710773940551712) (lf 7449862223) (lf 7449862223)) (lf 3252619)) (node (node (lf 647199) (lf 1117002666804314136) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 134701180977188) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 999900283486847014) (lf 66526426865689) (lf 66526426865689)) (lf 3244337)) (node (node (lf 116558232961156) (lf 102266124582952) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 8781316788803793485836) (lf 32439015923739) (lf 32439015923739)) (lf 123709890896033) (lf 3359091)) (node (node (lf 103914654638221) (lf 900825483422728244) (lf 103914654638221) (lf 103914654638221)) (node (lf 116561924341892) (lf 8560036929110215540756) (lf 116561924341892) (lf 116561924341892)) (lf 131407411994831) (lf 11543863348))) (node (node (node (lf 1409392645) (lf 981870486713761816) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109426215) (lf 9150566961834990714964) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12396644407632502259728) (lf 101165807894560) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244301)) (node (node (lf 1695919) (lf 837755296490520604) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 134702523875376) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 7453277332776530870314) (lf 122610245066955) (lf 122610245066955)) (lf 3244351)) (node (node (lf 2214797335) (lf 12482723880) (lf 2214797335) (lf 2214797335)) (node (lf 864795044787617948) (lf 8560036924712169029644) (lf 864795044787617948) (lf 864795044787617948)) (lf 61029942616103) (lf 11542921227)) (node (node (lf 4228112411) (lf 1916980) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 8191291198819703324692) (lf 15503843527) (lf 15503843527)) (lf 974899) (lf 136350985707640))) (node (node (node (lf 1188989885655154692) (lf 123156845821976) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 7046766629) (lf 1103472078054785036) (lf 7046766629) (lf 7046766629)) (node (lf 5704933443) (lf 8781695102167609573408) (lf 5704933443) (lf 5704933443)) (lf 3326231)) (node (node (lf 11879587985) (lf 981870486713958428) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 16442392638) (lf 12550856883) (lf 12550856883)) (node (lf 14832803997) (lf 8560199074089963962416) (lf 14832803997) (lf 14832803997)) (lf 3342663)) (node (node (lf 85232590957989897410068490) (lf 1916968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 6493929535256949604372) (lf 175926222913568) (lf 175926222913568)) (lf 1071984270166999206) (lf 1105944)) (node (node (lf 53330676293657) (lf 8265006138411358617658) (lf 53330676293657) (lf 53330676293657)) (node (lf 127557309112518) (lf 7453250300183650320406) (lf 127557309112518) (lf 127557309112518)) (lf 2039929) (lf 12214255627))) (node (node (node (lf 1206973497100812292) (lf 900822184887795736) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913990596238000266) (lf 1103478675795738646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832803989) (lf 7453376408669798318116) (lf 14832803989) (lf 14832803989)) (lf 3277089)) (node (node (lf 14161240211) (lf 1053947876390469660) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1103512766159634536) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 111056580591678) (lf 1827023) (lf 1827023)) (lf 3391835)) (node (node (lf 18143888187405) (lf 15033794656) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 720657308400746516) (lf 1859779) (lf 1859779)) (lf 16644907238) (lf 100064618266664)) (node (node (lf 1008911880453079184) (lf 8265096213702441074752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758980237) (lf 7453205266386399789082) (lf 13758980237) (lf 13758980237)) (lf 140753864720572) (lf 1008916274136809483))))) (node (node (node (node (node (lf 548869) (lf 1671307) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1053965470992695360) (lf 2886000675) (lf 2886000675)) (node (lf 990906280989769868) (lf 7453232287984164061210) (lf 990906280989769868) (lf 990906280989769868)) (lf 1949918)) (node (node (lf 95118293049477) (lf 1035930175722176536) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 1103478676466827296) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966907031) (lf 7453250308979743342630) (lf 14966907031) (lf 14966907031)) (lf 3227943)) (node (node (lf 46731190542357) (lf 13691486236) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167352037526) (lf 6124985642184786214924) (lf 101167352037526) (lf 101167352037526)) (node (lf 53332689952801) (lf 909835982286176326) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 88521223397525) (lf 16644407416) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758963907) (lf 6272631656766815633428) (lf 13758963907) (lf 13758963907)) (lf 131407411962059) (lf 109960491499560))) (node (node (node (lf 1204363) (lf 16643981323) (lf 1204363) (lf 1204363)) (node (lf 11544076450) (lf 136352864600136) (lf 11544076450) (lf 11544076450)) (node (lf 13893198023) (lf 6494001599448057430048) (lf 13893198023) (lf 13893198023)) (lf 3514795)) (node (node (lf 1302673) (lf 128657088217112) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 134702523793446) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210304249880) (lf 1044926379994890278) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3424565)) (node (node (lf 1252017190694215698) (lf 100059182432296) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 103366643826858) (lf 7453178237092054122508) (lf 103366643826858) (lf 103366643826858)) (lf 1153045214564843680) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 954873077803057204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151028807) (lf 909828289731313684) (lf 56630151028807) (lf 56630151028807)) (lf 16040911023) (lf 109962706640968))) (node (node (node (lf 1155205) (lf 3489988632) (lf 1155205) (lf 1155205)) (node (lf 1035923583015338118) (lf 136353669906516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724066449) (lf 7674737335355692335136) (lf 114912724066449) (lf 114912724066449)) (lf 3211535)) (node (node (lf 3288473613) (lf 128653329760284) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 134701986283568) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999920078253801626) (lf 909820589123387434) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408193)) (node (node (lf 5972893717) (lf 1671208) (lf 5972893717) (lf 5972893717)) (node (lf 35738356211743) (lf 1044912086343729164) (lf 35738356211743) (lf 35738356211743)) (lf 108203214755541699262988326) (lf 100064886702104)) (node (node (lf 10805829787) (lf 1053952276181876790) (lf 10805829787) (lf 10805829787)) (node (lf 5436416071) (lf 828750302432985110) (lf 5436416071) (lf 5436416071)) (lf 2007251) (lf 13690634251))) (node (node (node (lf 106507) (lf 105557411659800) (lf 106507) (lf 106507)) (node (lf 1342104577880973322) (lf 1103496267310956556) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1794259) (lf 747687704002871332) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 1103503967784779846) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576312652513886238) (lf 936857586492899398) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3211601)) (node (node (lf 120409073885339) (lf 128655075672118) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 5903651739295679725588) (lf 141300197695665) (lf 141300197695665)) (lf 8121032807) (lf 85770967089180)) (node (node (lf 106113677910173) (lf 116560715481146) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206509478091) (lf 909809593067487254) (lf 129206509478091) (lf 129206509478091)) (lf 141303956185273) (lf 954865384912748602)))) (node (node (node (node (lf 286739) (lf 1035944471588290644) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1117021363334217792) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 101165405241370) (lf 6376005711) (lf 6376005711)) (lf 17249018081)) (node (node (lf 7526974222789667537028) (lf 12885426200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580123812) (lf 134700912541728) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14899789974) (lf 792724799788285990) (lf 14899789974) (lf 14899789974)) (lf 3162411)) (node (node (lf 83417800140907063963435012) (lf 8265123215508996046876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 666609714825691148) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457250336) (lf 936859779073704010) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490145)) (node (node (lf 86322065875085) (lf 900822184887795764) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963845) (lf 738671708655091732) (lf 13758963845) (lf 13758963845)) (lf 130857656139946) (lf 1105960))) (node (node (node (lf 1597587) (lf 85765396856856) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 15034056800) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714439) (lf 8560036935707285307424) (lf 16040714439) (lf 16040714439)) (lf 3211529)) (node (node (lf 1433739) (lf 1117012562409111576) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 1103496269055787046) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 909818390100131878) (lf 52232909840411) (lf 52232909840411)) (lf 3408183)) (node (node (lf 100615985488019) (lf 119852807651368) (lf 100615985488019) (lf 100615985488019)) (node (lf 102816283967642) (lf 828750301761896460) (lf 102816283967642) (lf 102816283967642)) (lf 15504007363) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 1671220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229558448218178) (lf 1044916484390240276) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 7449747505) (lf 116559776407636))) (node (node (node (lf 1237127) (lf 116553870016536) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 1053965472737525850) (lf 26940786663461) (lf 26940786663461)) (node (lf 8265082710607389065360) (lf 8191264183819008819232) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326223)) (node (node (lf 663569) (lf 11544002588) (lf 663569) (lf 663569)) (node (lf 105564995961004) (lf 134703463465030) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853205) (lf 909828291610361904) (lf 14832853205) (lf 14832853205)) (lf 3522881)) (node (node (lf 32437673631771) (lf 1117009263874179112) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732417495893935505438) (lf 8560199054298754662412) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 131407277777095) (lf 109960491499544)) (node (node (lf 14966579355) (lf 1053958873251741750) (lf 14966579355) (lf 14966579355)) (node (lf 5973352521) (lf 6493992586751244533782) (lf 5973352521) (lf 5973352521)) (lf 1728691) (lf 425995))) (node (node (node (lf 1155211) (lf 123151745187864) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1103478675661520916) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 7305703376888051138596) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 10403094675) (lf 7822257242551085383708) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 134703731114058) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 111063023157322) (lf 15101321435) (lf 15101321435)) (lf 3391829)) (node (node (lf 8043618172539944263818) (lf 954873083708735560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620096901280) (lf 7453178241490100633620) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 66527500754985) (lf 900805696441352220)) (node (node (lf 123705863938193) (lf 123157785346106) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 8191264178321450680342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153058410180968632) (lf 128655343173643)))) (node (node (node (node (lf 1106053) (lf 1117012563415990362) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 116561655005256) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 909811793030365210) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 385041) (lf 1008916274136809496) (lf 385041) (lf 385041)) (node (lf 846773498580074636) (lf 1103490771363348516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287332377) (lf 909828290939273254) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 85771907383428) (lf 15704752156) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 666609716570521612) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490641) (lf 1044949469739286608) (lf 141302345490641) (lf 141302345490641)) (lf 3285391)) (node (node (lf 88521223348365) (lf 12482723892) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284611940484) (lf 747678906165018644) (lf 954875284611940484) (lf 954875284611940484)) (lf 1957999) (lf 15704612904))) (node (node (node (lf 106501) (lf 900805692213133336) (lf 106501) (lf 106501)) (node (lf 10846928735012546469922) (lf 16644669560) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436465225) (lf 8560081971703559094304) (lf 5436465225) (lf 5436465225)) (lf 3326217)) (node (node (lf 1695879) (lf 1916952) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1103478677137915946) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 936839987864404006) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 18143619768341) (lf 12214255656) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 828753600296828940) (lf 12953559213) (lf 12953559213)) (lf 1053968771877191842) (lf 85770966892568)) (node (node (lf 4228128799) (lf 14630469684) (lf 4228128799) (lf 4228128799)) (node (lf 13893181639) (lf 8191264177221939052564) (lf 13893181639) (lf 13893181639)) (lf 7047094321) (lf 123156846174304))) (node (node (node (lf 4899282961) (lf 11543150616) (lf 4899282961) (lf 4899282961)) (node (lf 7046766631) (lf 136354877866086) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229187940496) (lf 8781587015776552484896) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227927)) (node (node (lf 10805715085) (lf 900805692213329948) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 134705745166440) (lf 3691421747) (lf 3691421747)) (node (lf 15101305037) (lf 1044931877553029168) (lf 15101305037) (lf 15101305037)) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 15033172008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 5903633724897170210836) (lf 35738356162593) (lf 35738356162593)) (lf 127008828350631) (lf 116557561364504)) (node (node (lf 35736342732825) (lf 15704965174) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 828753600967917590) (lf 15638012103) (lf 15638012103)) (lf 8121147495) (lf 954863185889493046))) (node (node (node (lf 1155085) (lf 12214255640) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1103496267847827476) (lf 129205167055019) (lf 129205167055019)) (node (lf 186922681647124) (lf 909828290805055524) (lf 186922681647124) (lf 186922681647124)) (lf 3178785)) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1103512764549021776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 127555697705048) (lf 14967070927) (lf 14967070927)) (lf 3178841)) (node (node (lf 18143888236565) (lf 14228488276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630403) (lf 6272613642368306118676) (lf 1630403) (lf 1630403)) (lf 66527500509225) (lf 10470121500)) (node (node (lf 1008894837821505680) (lf 109964048269376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027432139) (lf 6051252716781923729434) (lf 14027432139) (lf 14027432139)) (lf 2007261) (lf 12885426187)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1053965471529566280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 6493992592248802672672) (lf 14027448523) (lf 14027448523)) (lf 3293443)) (node (node (lf 647215) (lf 1671192) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1103509463061299236) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 1044936279760633894) (lf 66526963769417) (lf 66526963769417)) (lf 3260721)) (node (node (lf 954848892909928580) (lf 105564659515432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 7453160222693544607756) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 141302345375905) (lf 3539315)) (node (node (lf 121506840682637) (lf 954868679756480564) (lf 121506840682637) (lf 121506840682637)) (node (lf 116561924391044) (lf 7453250299084138692628) (lf 116561924391044) (lf 116561924391044)) (lf 131407411994799) (lf 100067101294603))) (node (node (node (lf 2483134469) (lf 1008892084880637976) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 123159530176596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912858317001) (lf 1044936279357980704) (lf 114912858317001) (lf 114912858317001)) (lf 3260685)) (node (node (lf 7600842271574581133446) (lf 864776894657396764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 134701986070576) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245066907) (lf 909828291207708714) (lf 122610245066907) (lf 122610245066907)) (lf 3277119)) (node (node (lf 48930482233367) (lf 1008911876090232872) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 7453250294686092181516) (lf 35738356244535) (lf 35738356244535)) (lf 65427989127207) (lf 11543863320)) (node (node (lf 6375596059) (lf 16643981364) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 8560226080294565445652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811091) (lf 100064886702132))) (node (node (node (lf 1188989886728896516) (lf 1409048) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 7046832169) (lf 1103478675124649996) (lf 7046832169) (lf 7046832169)) (node (lf 1745107) (lf 6494001601647080685604) (lf 1745107) (lf 1745107)) (lf 3424537)) (node (node (lf 14027071633) (lf 1008892084880834588) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 134705744511038) (lf 12282388643) (lf 12282388643)) (node (lf 14832738461) (lf 936845485422542896) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 102815008792731) (lf 16643981352) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171377) (lf 828744804740546580) (lf 106115557171377) (lf 106115557171377)) (lf 1044962122311188646) (lf 196619)) (node (node (lf 87045020344130017658339344) (lf 105565599039546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 7453277321781414592534) (lf 1663051) (lf 1663051)) (lf 1693419988264484952) (lf 12214951990))) (node (node (node (lf 1206980094371930122) (lf 112162668757016) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 134702523662358) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269653364884) (lf 7674755351953225105444) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326241)) (node (node (lf 7748434236364146507923) (lf 7822320292945868685340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 5534689831825006821388) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 999910174259494974) (lf 1826975) (lf 1826975)) (lf 3440987)) (node (node (lf 1279039888305635348) (lf 1035951071141085280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 7305631310497920057364) (lf 13624729795) (lf 13624729795)) (lf 15638249672) (lf 100059182333963)) (node (node (lf 1008911880453062800) (lf 116561118134336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832771277) (lf 720660608680460314) (lf 14832771277) (lf 14832771277)) (lf 17248936159) (lf 116561923858516))))))
set_option maxRecDepth 524288 in
private def p28864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72405f4ea387721232750c0a10c961c5c38384e49b4b36941344e9f885a158a74ec0d5081e028274dc64b01413a660708421017d3a5e0708e95884602fa749c62300f9394615982d28c93028432487210cae39440924e9180d6370a36bc0a10c921c8436b8e5c9d1f1b4c3164e8d80da18847304e199c3207921f2c37507c9371e6e380a09d170a8c6c74e8981c23a12743c6d50dc31cbc3704e8580e60abc05f4e8381421914396862d00be00141154e8181ba07da73fc0a10c8a192439687210c5a1b5c73ec05d1cf7001c1d543f580ea0fd273cc051056202fa73bc0631ceb37dc0f24e6f837a01a47374e73817a0b42738c2f10d1539be07582f11b8539b6134800f02ad39ae05086490e421b5c6ec4e699b2e0d3a733c03700f9399605582d29cc737d43494e4f819a104c7274e6188160dd472fc3c70759396e72d80a09cbb0f1c1d84e5b8c9239666fa805e9b7b0a246de461f8076081430f82688c9f193c0504e57827a049a72ac0a701720b42729c33f03bd394617782449c9f097c1e6861c9c9b1914050422b845608e2725c2510076016a724c31b0695391e09e80cb04a60a743454e458362029c05c83511b2f0d54169468b9baa1c243458237001e00146cb4dd58c6a196c6ea4dc79b8e08f2721c13d02551afe38b86be9b4302846d081e49c83029c71fc0b905a538f61b28e3b85120b5271ccdcb0ccd38de38486969b5b01cc6d64e31837a01a47184e35841e0a4a36ec6c30db938ce0cb8d5c9c630d2c0ab8e2f8d821c2433546238c460282716c2851c57083c1124e298c8e028269ac0a1087a34d43224e279c160d72712cdf703bd388e061807900ba38866fa863c9c3f03ac09242638636098a38dc0510e35387603582629c3703bc0d746b58e621ad270ccdcb0cf5385e38b86949c1303647044e1581ba0b4a321c6ed0d86190a709c0791c231a5c38486409c1f036414482cc9c1b0ac41694de980de03641448de89c171c94364490d9c160414084890c9c17229c08688428c3f1a5c00a87090c3d382614482d09b070ac41224d7988b612746c146278c4e1bca38dc2b10e351bf639886fc84ab17642f082f304aa0d62359cd790d651c9639387248c9b193405046ef8e621bba703c2d905d51a663478699058d37961038de51b1d38161ac862b8c561aca701c2d905d1362e06b8d8a9c03109405f4dff84ca36960508da50d2137f6396868e9bf7081c2a1823e9bf31c843434df78cf637d639086309bdb094c6f64df3827a077a6f8c7330d6537be6bd85e09bdb00e402d4deb8e5e18ea6f4c0450119379e03582071bb6379613286851bc71cbc3484dc79b8e1a1a6dfc0a100f6188e322872d0c71188636e80a10c46193a30bc6830d16185c310862d0db636fa6f0c6490141187605086450c92185c30e862d0dae36fe6df805e9bbf1c8436b4ddd8d161c2436d4ddb840e08e26ecc5431baf0dd41d94dd580b6000c0924dd380f20b1c31d8dd18e5e1a6a6e7c0751b9b107c05f4dc99b9202826e2cdc50141372e39086569b93195c6e3c7210c9137163258d4d0249370e05086491b83187432b812c8d4318843504dbf800e0eb26dec0450449362e03781971b15194e39686529b7700ec065813d1b73016c6c6c0a11b1a18b26dbc7170cd136d61aa81de9b27364c3414db3837604926d8c72d0d0536be39786649b5b083c13f46d38e5a1b4a6d5c0a10c9236a630e86d70755369e05086651b4b1cbc3234da38cee07826d0cd8d0ced05be038816e9b3f03ac6cec0a10c92366e30e8657024d366607681348cb3196438b86889b2f049402d8d958ca6364e396862c8ca31cbc3284d918c421a2a115c68b014218843264227844e0074115417380e205ca6c7c207046d05ce07a81729b1b1cb43224d8b8086023238dc20d04891896312871a9b1301c40b946b187421232314c6290d6135d66ba86b28bd717542f54d87842e08642e84d698672137c6b44d858ba615e42f44d8388ea360637985e30c4f189c3944d7f83b214326bec15302fd35ee39186a58e621a92185c5d30c220c2c2f546c59a8a00ca315c62b0d8935e631586c506b535de36286ad8e661ab26bac7330d4535ce33886f18e4e1bc237dc7330df535c60f885289adf19c4353c7270d4d35b6016802f0a6d35ae10e82b704f535a60f680830355349e2e28d269acf0ce42fe4d65856a09ea22bc7250e4e1c32226c44d0156115a6b1c487090203fa6b0c0f1022d34ce1bf8d329abf01d4213837f07e9357607681169ab728dc2b38a328d331cb434c4d5986660cb235cc72d0d71355e3068d55866e17f26a9c0ab017607da6a8c007000610341e183ab024e353e36c8d4d8e2e19626a5c3bf1a93152c2e84d47816202dc0194d458422084c2e84d4389ae101a2f7c6110bdd1c0e396870283ff03b408c41f983fe029c0fc4d418ba617aa69fc5191a7b108c22a4d3b85a602e40fd4d3981ba34de1b282d29a6b1cb43724d3380ea109c1f745178a3e14742fe45138a2e144c2fe4515839607d40fb86130a2a17f2697c07506f234ba698c42100a60f541bb83be9a5f0fdc20f83ee9a5b176425185e29a57137c694c33b0bf9349e19c84df0bf9349626b85fc9a47110c22580be9a4303f40b64d1f8bb2178a68ec46308ca00ca68dc2db067e0c7a68cc215056a0932518c43b1461) (ReplayFast.packedGroup 6 0xd408b42679cda2e02081c069053e321c6158b39063603340bc803704cd01e603c8c09167e321c6cc8b9f0c8a05ec0668069007237b4317872f0c7601ea03ccd9903920a7c027806b0cd22dbc6038b270072081c066825304ca1a4c34886970e421cbc38486310d0e1a6c3208ee51b1e0b1c03c8103068e04d40178ee28cd336640e4829f009e06f418d8669026a0a7c035831b040e09a4348872f0c8e1a4c39086870c62186c0de802f01ca384c06682530142376c20485391dce05ec01c801500be0ea41e083bf16913b9e29c8409162600dc00a805f07520f041df8bb08cd301ac59c8b9901d205ec3344d99839233660278d988577195c15d8c0b191a32f403481bd06360aa410382690d221a5c39787090c8e19e4335864b1866032c0508667174203b40658069009e04d40e88eb919b605d40ad84e389c607840a48cd88ccf01a4074817702ad192e02781c9026a006c07280f701da0cbc4cd42bb8cae199c6048c8700d206f412982bb18620d5c331864b173d39de28483cf1ced332629980328c9703b402781350c96331e0a48cc68c97074466480bb014e0d5c066864b03ca1414663464b819a0a7c33d867d0e421c5c318864b00c63a741e08cc508021142331c0cd028605dc7128dec8577072406b8abb190e01bc0278135003603940768e49173e05d477382bb0c8b051c66342bb819a06f4034829f1bda18b439686450cc602840ab8409067e02fc43c85a305753b9e0e4804f026a03b45cf8cc7028e094c066829f1bda3b6631887210d3a0b1a333c6570cce3b9c1038ed917fa3bb45b780ed06ae06dc066806b053e3ae40ba8ef10e5e1a441324ef18cf2077c777c149182d3bb6066820700d60a7c76dc1430d1f37b4316872d0d1e099276cc20700d60a7c02781bd063609a434986910e421cbc34386470d763bac76d80ed026a074406682530142376c29c8ed906ae313c74e8419189634c46224ed9837a3b62775c29f00d6081c18d82690d221cbc32386930e421a1c318861b037a03a47098177019a094c01c80a11bb6005402f84090a720dcc1d283c1077e311276dc29f00d6081c18d82690d221cbc35d81bd1db62e02773c29f180e30ac0de831b06ae3b9c774c72f0d223b4a773c6bb069d1a0e33281de8ccf195c34186669dcb03346f64683840e072414f804f026a006c01780e501ee03b4197899b16de033412980391dca081c03581c51832121c6098c170796017c316872d0d061a3c6c7834904d13b9601c8253019a081c035829f009e0994771c20700d61a4c34887210e5e186c31886870c8e005402f8ddb01420e941e0853908120efc6094e4981ae01bc04681f51a4a0cdc147499b81ae01bc18d8e1302ea023c04681f703ea184c26b83370bfa17542e28a750b2624344cd46678cae301c18d81bd0392035c14f804f026a03940768b990cce1a660e4806b06aa39240fa466781ca006c18d81bd155a01ac14f866704b231947248d248ccf00e4072801b063606f40668aad00d61a641028c651a4a05d40ab86670e4218c402d8ee1828e32ba692c0d700de023c04681f703ea0a343098d248d330c6c035829f0d3209a276fc04f039204d20d3c06901ca03b40ab817b174106960d385fb03493b7607280ed1c263b36766817902ee2c4a766cb3102f62e02763c06b063609a434b87090c82384c00180789cdb0a7c0688357058d384e03581bd06363b1c0ab466580d619f433c87170e5e1a543328e6c9ba3374434842679c26099a724c1750cd319a40ab4e1f837a0bc470f46578cae328c66a8c1119822f9c724814119f939260dd80cd040e01a4129829d1bce099429c86930d221c8439786310c8e018c05083a71d99195e72486569da701ac13346698cd21c5c34a82669d9303ac0de831b053e3b06096865b0d820d4a724cec1055239241788bc517be2f7403481bd04a60c6c10382690d261a4434b87210e5e1c2434386470d7619ac11c85391d922fbc7698bc91db70d5c1a74ed3837a035c0e58ed306aa07d476bc06902ea065c0ab80e916c53b4e154834e9d9303340508e9d08323b0e5f58d3117d13ae602181169c930aa47248c0b18123796129806b1bc939261548069037a3b0c18d820704d21a4c34887210e5e1a1c35d8d8f1c923ae41aa830c9d8706f41548ed319793b067608ec91d86195e6468c87180e2f6414f806b063606f407582670d261c8432b8ed69db30a7c1a74ed7824e3b560a08cae9d870bc47618bc49d933b047648ec100d206f476a8c8d190e2f6414f831b01d63b5c1334ed5837a01a41548ed5197a2f7c18d820701d609a476bcdc10d253b5615480691daa0c6c10382690d261c8434382531b1d3b5615481bd1da72f7412980cd1da31a2c767c141198d3b066518cd5182233045a2829d00d2081c06680371d820992766c4371d9733e46988cfa9d93301c6058b2718120aa412980671bc93b1e70b82689d8b0ccc1954e179c2e19a2761c06905520bc45ef8bdd163e033418d8207006e09a4760c6970e12190403e4ebf9baa1b0638486c09d770aa40de8e491d76363a75ec2a9037a0c6c6c783531d771a1c39086bc9d73094c6674eb7992e3ad61788be28dc71b0c3714eb38e5a198a758c067018e00fc03c4eaf852a3ab606c82d29d5700bc1ce4ea980e2073c74b4ea780a2072417e81349d4b)) (q (ReplayFast.packedGroup 6 0xefa087c10f1c920442727c62d1bfa0992726c60b0bfa0c462e983109c93380c22e861b0d45082e10586929c8f145c0fe4e25837603ac0934e23885e02fa709c2251bdb084c2c94de786ee0f5c1cd4de58dca10f26e9ce8b0cb21a1a6dac03903660174319867d1b6a0c326e8c3d7168103ce07985d09b7f06cc0bb80390c6136ce1bb83989b1f036c20080909b070f3c6574d6b86ee0e6a6b0c205007634961328e6300b5346621a81e099bb00fc1028cd580f638441324ccf8caa330e6f5807c997b0df41bdc37b0ba132360df86de98e3016c6ca8686981718246a04ba18c1613c430046998c5a194c09342098d5a1a8a03cc07905de1a641048cd5181632f4152831b037a081c340ce1d0d2a1afc1a94667809217bc6ae8308886f05ec6464223818e00fc68c42098d32094c03c86991ad630241048b3f0cce330401b80c7086e1a146f5822318d62e8403d4223806e1a143408203044510de01b80c7037a01a414e82ef046e08f41018c6b174236fc29c8037018e01ec31e8df500be0e9c21b8cc31a623312619c62f17bf37ac03d4ba182ea05ec2f38b9e8ccf33045ee825305de031c14e81bd1da1198e3448d4d0259179e0768668841737e474542098d3201e4177820919aa302c65e8ac3054a0c6c1038e1d0d261a546e58df91b6e1afc11b868f04a2095c667835518e23374022820b1866199c5d0853f17be03b408e8117062e13740d085458bce17f229fc13d0d0d082e1778cbd040e33541528c0b063638743498df9046e09446388045199e2b0c10581c905f6363c1978ba101d2266a105c1bd197a0c6c15282071c3a1a4c6e58d3f17bd082634c80791ad6302466081bd041230c41ab8663173e331c177871517ba33041ab8253053a14fc11b80050406082c318453f85de1c545ee8cc106ae03343448d910cfa18d40ef8e4b041705d46b08c6a84130a7412980cd1b06072455d82ef1b1e2e7c6d9820b0412080c63580451a4a05d40ce8645007203a40668253198206f4034829d1dca18b43178eb31b621b7c328815702b208f4088810f08b614fc3518e028a7f102406b8abb0df6186c25885450a7e103c6618ccb198a0f646ddc51708a936ce55d81c91b1e2e7c129829d046e364431a86451b65363e0218d8e9b6703341298abb1dca016c5cf80351b1f065c7244d83998206f41778bdd0d1604e45cf81971d720b841844d6b8d320a7403c82ef1bc9359670e8de30d7535860768045022d352e0a38c16991b03a43964699980e328c6438c8d06360a9434c8b39018e3b4c71b86410e1d34fe075812c9a4308146904699980e328c0de8c87054a0c6c646807905de1a64615835706963ba435d4699980e3b245ec81c9037a0c6c69f8699032e2e6234ccc07063606f47648bd903921a6469fc0d7054a07d476983550d2a1afc1a54699980e03a406b8ec917b206f4152831b02ea1a64718464980a2192269dc1c51d8134861528ec69a33019c6e94cdb80ce3a4a5a0c0531a95187e035861e8e6701b4727473188263a32397c1b51b751cb61528e1284c701ac13143e580da0f92275c41d09d51c9e1548e6e8e4310546eb471f80ce388a38ec0dd1a751c660298e988e2f06d472b4715836a391a388c40d1cbd1c3e0338e668e130a8c6f34707809208920abc06902ad01f6033807c84cb01ac132415980d205620aec06902b90f8603683e087c701b41f1407b80ce01ea03fc06700fd197e393865e8cdf1cc433740158e42005236fc72d1c99185639686148da31cb436f46cf8da21b3a355c6d10d5519d636886748cc31b4433047018e221c3a37cc7110e011bce38886f28ce71c44339461b8e66186a376c7330e291b0e36186ec8d371c2438c46978e2e1c1a348c7170df119f638b867c8c331cbc30c46818e5e1a022e1c71f0b85186e38e85c2802b186c00a46198c32005230ac615002918c606586308d1f0c6c0de82a50695198e0d986628d0f03ac6d946698092045a333c1b30ccd195e0288d828c8f01cc6b5463b80e635922f7c0491ac117b62e985ee8bd3037c69f43ef80ea0fba048c06f01210916028824487e301d41f843f380ea0fca126c051049909260288248848f0144123424b80a2092a13fc07304fd09e6039827884f701cc13d427d80e609f2271c5d30bd111fe2ea847e877f014c1df4135809e04d2047c06f011d0236037808c8577174c2f6426780e234820b6c07102d905ae038816a82e301c40b8415b80a23462050c60b0bf901e632b8079194633540ad8c41182206cc660806904ce2eac07680d1009e04d40e880a119fd09a60a48cfc8143094c103829d04ca379c34885390e5e191c0508e9d08323b2a133c0d1040e01a414e8eda82b736645d58c1119aa33040ad81a7828e33f20adc0cd040e01a414e868e80f3195c02782bb00f2302c6468cbd168201a40de82a90636081c06182690d221a5c39787090c8e19e433580a1034e3b7c619817902b604d40e884e319b5040e0a481e080f30a7c03c8103180e2c9c6048bfd04a6019c10382651ba239b2081c1bd0206099c59f8c31019a094c01b835702f2331c318ce2500b5099e034829f009e0c6c1038eeb1dba09a434986910d2e1c8439787090c621a6c32080cd04a6099c3348e130006016c763863a8cd3094c066806902ea0d1c733863b966205245a6434780b6) (ReplayFast.packedGroup 6 0xa1c70988888e0f05d42f38b3502f230821d3cb1f179200dc1d346299d9a3c1c00180e900f62c4a30ac1510546081c18d8e1d0d26372c70f86950d7e37e46fa8079021e094408886150cca18a4328ced31b3118a65f18b1f006e0c3402e82ef17da08fc1e783cb0a723b0a30ac31d039210dc2958365029e170e0fe84d90b2306b414382d48a57349c5a1414f8392053a21bcb35086e2e3218ecb1f086e2d8a088c11115b631ec67181a39bd20a24022809109be068c6c185fc83470d9c16a41118546081c035831b1c3a1a4c34a8de31bea372c6db867d0d7e38a470f811103460c74783800300ba0d3c1aa8e3b08bb0f042048c2103c2140421a845518fd0ea60e88134863b05d46f48c7718422a640bb8b8d01da010c046808f02320a2c26d85fd06560d9c44482d3056616420d1c04f081201bc0e480bf0566068c0ba819d1e0e000c074805d0782065c2048a75177210446dd8bb2834707246f48c77029f0d940fa411186362f446f4828902ea3b5c5e481df06aa0b52087c1510546081c03c81a30246043c0de81111d322d12088c1bd190e0a8c103806b1e12362c5d580e90072016c316862f1b6237f430a86511d16376c70e852b0bb60c740a7811108ba170c31482f4821f01e40a881a30546081c08783471c3a0c6c5a2803700b618b43178db11bd63a2c1778f0b1756366462083a782f201ea1a3c2a300d61a4c6f18df51bf238a402d80631bb6102401b83c1074e14e47248b48821f01e40a881a318fa0a8c78483a918820d1c09182bd021e2eac4258cf918f61c1c6f6885499f30a8c1038e4b0c5a36c46fe8e8b1bb638742ed831d05ea35dc1ac410f8546081c03580e9007205dc02d8e170c5a18bc18e8db10c2a19447458ddb0a56176c6b0810e875301bc02782a3040e01ac0e48d8b175603a401c805b0c5a36c436f86151bb610241d480bf19f20acc6808487083a33fa1a3c3551a4a3aec1a38b451de631021a3c2a3040e0c6c7878edd1c3a05d476686931bea0d1a75dc355054631f46208dbf1756010c7848091080233ec73b8cfc98fb0a8c103806b06363c3c70e81750d26378c6f48df51bf238a472580631bb610241e083a70a72392463e4d2586aa0d946928ebb19c53c2e0bd807a9d77081c75d82ef16863664693c437174d34961b28d2506d637a414480450122215469385929a4b338c15182070636387463b86931bea392a0d1c2a3040e068c5f3831b1e1e38740ba86931bea392c02d8bd1006e3c2a34cc17919a9068e1518ca90d160bc4075869918f6068c71d8d251689068e1aa82a3040e068c5f3831b1e1e3aec70e81751d6a1a4c1b28df51792392c7798bd11e1737a458f41a386aa0a8c34582f119c60d941b3835f188236fc5d58ef3168a068c784c2891ac231ea0d1cadb008602340d185fc9e0b09943498dcb02553c0e1b28c0c9da70bbc1a94ea585660b426c1c35f05a932d639680e9174d0d3e18d834e9967013c7524ca9837a06ec5f34c87837a06cc6204c33817207d2341cc3300b905460a88b39018600dc6438c0719461a0c441cf0b0c7201ea341cc0702a22ce403c817502f230ac06e8c9706ca07d405c8d388ccb0d541b2868f05de366475b461f8c1a180a0a8c151190e301c6518f0d180e321c30f8c2b19460a940a880cb06361a0c1aa81b30cca0784785862d00f20364034805d110638ec6324883878214041028e1d1bc638a4204843508aa32b230fc15100f2321c6038f091b05054603c80d902ea301c6c18c2b02ee2e64021808d0516023c06581b31da637a4632825d196600ec643820500de01a4651832b054a0c6c13186931bc637d4714805d08120f0465a861f01ca03ac0a88bd9009e02fc08c888303a2136c263461f87821024643861f06e60e8c65483bf0a9e16444444cb588122ab41598cb5082210746568cb10a2611526c1c079192e321c6038aad06ca1c7465680cf194637a46328205054a0c6c70e86931bea360a38ec0d90e3a0b5428f851d051617f26c1cde918ca00ec02e8f031b0632b2769c079180e321c7698c2b01963c147878ca29e23136c2fe4f0f9e1618b402d8f0d800600143964f0b86360a947598dfd1e0e003c70e4f05819605d46f48c651ac20a946514ed39e0a321c60380791da63c260cb8b9901d23c243968ca29e1308041028dbd18c93c1e18d81bd02ad3c160ba8ed380f2301c6438ca31bd2319401d82a506363b4c3498df500b601840678cad192e3c0e1e080d9155a0d9416982d5017a0a2c6dd4f018a5a164a77fc50908791a0e0d986829dfb0cec14a4efb8a720efa77cc1e11def01ec6f586789deb32f41cd4ef3806e05e43184ef185de08f26eecddd07613bb60ba8cd49dd705ec66ac03701863352692c0370186081c1518d249dd3136c23f46458c8a2e7a773c03104513b9628481e09dc735141144edb8842113a6ddc0d71b751a6634c8e4a851b0a342fe440381b6068c201808e9da300c41cc4e7b8dbe193c31686dd1cf53b2e0a4813d17d939ee73d805e976b05245da4da38dbe368a764c175022d3b1e70988549d83067428b4e9d804608925a6cb13028e2d3274cc0371a493a4e0a08b4c989b2f240a08c4c9d1b051c6264e6f8d32018a70bc1571c2e3872677cba7028e33ba731ce631ccf04e40a38bec9cc72d8c72fc1411769395e2178e4986ee))) (q (q (ReplayFast.packedGroup 6 0x3740a78ed517b105461b280dd155a362c0cb828b051214540fa81f91946145c6328cb1036232b4102840f021f01ac152831b1b49005603c8151021e030404b80150196033c0618c31198a2cfc6048abb069231ac34c8de8874b364c11c434984a2080c660809317ba32fc0e48abb0691024e1788e1f0cb208da00ac10f012a03040a880790196033c061801515062ff460a8b2701262dbc0d1c0431b16065c201828b0a2e22240fc409381262a0c1288c0103463032049cc1101262f1460681c915060d261b2814f1d8207f2049c2f101ce3a2c32c8124802b043c06180cb012e03040a88079002a2cc40498b4514ca081c18d8e1d0d26372c6fc8e1f163e36641778e8b04a2095c59a8b4f0a8a2d0a049cb1301d22d14103831b0e5a38740ba86931b96387c18e814f0a55005608780cf0196054403c8015069209440498d8b032e0a2463b8a9918fe0d9438e4349802a043c06780cb02a2081c04b80790692310418d8e1d0d26372c70f8bc901da3ae40d0832b10910d261038d8b032e0a2c13286931b9637e474582ef1b320d241888eb719c50c461b281f90622145a1a4ccfb1c3e2faa049ca8d1842068c61d4015821e033c0658151040e024c04a809700f20d246208b8118960c6c07480391c3a385c34981751bea37e400a8de906e6308412880611bb60f041d285390bde31121a4c151040e043c04a8097018201e41a482510bce338c5d38c77063603a46f481751c2d179e2f380e910aa2b6c0d18c7a90ab081c18d8e1d0d26372c70f872d02ea37a40a78bd08bcf29d40d18b8c8693043c0678093012e03040a880790bce0d245d380e9007221546714699833e1a64444c36b06c617f242ac207063638743498df51bf200540308ddb06e60f041d285390bde33921a4c0c1012e033c2f38365069207240a7819d03fa192c56d85168c97081c18d864b1c3a188e177820a8693030404b80cf0bce024c1a480e90072188c1b28adb01821c7434cc19d0a2e0b4c16a80bd0116114a311c207063638743498df51b9637e400a80611c3e376c1b983c1074a14e45f485ef88420efa1a4cbab06922d8a2f3c20719f62ecc18d80e91c3a1cb434981751b96387c5f5814f19d9170e08e84dd03550b360d6833b05990e9e1058e1c86930bc46e9410f821e32fc0878c091982054455d8079074e094412b8c6b1996068c59f83490092170c42a8e1f17ba03b42f3811d09ba15140d58287044d15162f3804901da047426e83650332151418b45c382ea05e434c8c3106ca17bc184830c86932aec63581a3167e30240de82a900d22e7c0bd88551c3e2f742e180dd01c230c466280370e3e01ec1a486228b87302455d8c6b03462cfc5cf817b00d2170c61880370e3e01ec1e086390c7e1b7c33e840906920784662850108a9170e1b281c90b8607d242ac03717be19520d1c0d903450e9e6048cc1037a0aa47388bdd074e2cfc01b805b0c5e37ac03d869982ea05e4618863181ba053a1d3ccc1055230240de8e7117ba036434c8631074e2e7c415884b03420cac424833f0e0e38ec63547078406392c320cd93046d0e9e15481bd1ce22f7434c80e90072016c3168eb31b62055c1d3833f046e08041018dbd18d50e9e1d38dbf186118c61aa8365186218c401a803b0c8231aa34cc0d902ea053c6188177173e010c6ae46679bba08ea314c0e105a511761eb83be869310d477c4347881e1b7a087c1510546081c03c810f18220d241a381b1036e07145fe8c191c9e117230cc2b30c05117606e8b27006e0174606836508ba0e8e28c81fc868f043c03c8151069230441d1834688bb30541e78c16868f0d1c1288c01164e0a8c103845d1dda0a8c10385e7178a0bc4782445d97fa2c9c151820716de05f466a43a398220d1c606825118022c9c01b82a3040e11741d18e4f00b911761b2845c8747303406e8b27006e0a8c1038b6f07462f14776814e87470f04151820700d60bc407381250caa196c6a686191b223a6c1b983a3047e102477d8c12868f0a8c103834704c90e9e1b2884a8693304406c83a7036e2ff41a48251180238f46064349836e2ff41a4862d1c96016c60080391bd2065c5b743498546081c6d88dfd1d160d2470e43a781b22a0c60883a717fa18a41288c0103463032314c2a3040e18a4333862d0c6636c46fe867d1d16394c70e46679c96016c60080350c830a247634629854605d46f48d61180118561af85fc874f303406c83a704a238f460043a786ca036460882a31ce22f140e481fd069f182c088c4f10c09043e0a88079021e036406e80e102222d146208179040e0a8c66a4111990e0a8c103806b0636387434986951bc60d1c6fa8dcb1b6e19f435f8e2904a2387c0888f07000603a402e83a70c2a18a41a7835510aa30ec68c8cec8c532f2468c8bea8c2b308468c8c7e874f2e0468c8bb282233b343838b1f02f22f22087c1510546081c03c810f04a204440de8c87195231ec671814f1c7a05d466a8b448223054408782510546081c03c8111074e31ec6718b450c2a1a64620461586ca3bac5d5845d861a3bb433343a780f20544087825102220a8c103806b0636387434986951bc638dc6fa8dcb1b6e19f435f8e290c82387c30a8629074e1c1c7838003069e01741aa845d10aa01ec5a14855809203b42f3811d061a137417d81ab065e) (ReplayFast.packedGroup 6 0x3ac5804bb3809a08a25d8c04d00652eae1028e1c974f14bc2e84b9f85960cdc042829297330a6c1028264971b106c29d83ac873f109c1cf42d5836a3724095409181b20242167c2d501520b3a364c6a70d91067e1478293033e0a325c0c2dd064d2dbe26f808b035d2d8e4df8b4f8ae624ca5a6c6110bf90486077816a8237048400d811a873f0dfc1df4395872a007c1cf4b4b81b602425a4c04707fa0de41cb4b45899e118423f4b4388be11fa59fc2731ab12cd626883eb09852cc6385870d0dde1c9423a85bb0bc52c7e24a847295b7059c55dc46709892a0e19985fc83df382c1ad41e983de07a405f4183821a060a53ac2730b1d266e27c8604911309cc193488385b20c8a0c0c1db030112de22d84b690ab1b6c6ef8d911bc2002c11c472180da105c36f471d80de035c05f469389be35a419c80bf00de06aa340c4d10991192e77b81de8c8b011c047462386360d4a2f3c049045116466f586d48a57097c293c375079a148e1d684f79d1e017a201c1cb01be3a521d3c7211a9e04b21b1c29f06ae0d2a18ec52d0b190c4614f83570c9a1b041a542cd9d1e0172145c4f704d3119c26141a7839a03d40b541a3897e099a0cec5270be6148a0cdc1cd026905460e082f10249053e23384cd09da130a03cc0ef038e061c0b5401580f200540a8814f198e30c20a7ccbf0c8a0d9406e8abb1d9e2f740e4819b029d054600a807902a2067402a80cb019e030c0d18c4b166230ec5468bfd0546081c0d38043080609a45e480ed18820c6c70e86931bf23ae474581a105de17f409a83670a5509a662082a3040e0c6c17883a6834f3a345c041a384d2069c1668b430346362c0cb8043051607e409085d50a2d0b3667781a7834e2c9c1668d4b16dd069e1518207034e0b347498b1f1b322d14177831b074d0b3615182071b16065c14582650c460c420d3ce63169a0a8c32581a684d32d2c1348beb0282343a134cc150546192c67d419d802a06741348eef17f909a603c801502a20674134831d06c60b3405c85910292179c67e465181c20b422f3c269063a0b3405c8c870636081c1518e1d0d2a1afc59a4591990e0a8c1038c410636387434a86bf166a310221bc03b00bd0b36643859101da04d417782cd0292194467e42cd990e038415182071882313c08782cd083a10da2c8c5911d960c6c1518bc910aa313a1b1c19d00f200540a8826909fe0d8a28fc53519910d8e64382a3040e0d8c243851f029233f4683810f059a106c68a82b30c51147e64380e10546081c6208c45021e0b3420d84379ca23142134c31d0546081c0358c8704d20d8c0e88437040e043c28f81491a1e103c6894363990e1644765820705460c6c70e86931b960d8c5e44269990e179c076813505de09a4328c2a3040e0c6c340426984d231022f3cecb18991646620813d17cd14ae05c8628863b0c740a18e8c8a3f312c2078c4e863b2ed45c042cd86aa013c18d810f1c3a102434a86bf0d1e0bbc09a80270036039476e872d01b205d405f82c90119067600a8079033a352c5b78f03059a07245e28141182d0b366068a8301ba07d40cdc1fd0336066438e419d80f200540a8819d059a0c7406e8e3f01ba07f428c851f0c090c7603c801502a20c740ce451d8a6e174218ec0dd059a0c7429581b10392072c28e8ce28a5707d40ba8ce3040e06f4087872d01d633b453a8be3081e121c678431d8546081c035831d036207240e5851d086f33ec21b8cfe8a3b0a8c103831b021e38743498dcb169e0d8e07582f102590c7606e81f503fa05d40cd8199063a2b6c38e431d81ba0a8c103831b037a043c3968e1d01d61a5435f8e51054619445f5841117e10b36151820706ca179c67141a381ba065c021808f0242136c2ea8888833b0b341b181c90346067406e82a3040e338c18d81bd021e387420486951b6e0c742c88b490a550c76103831d0a550b360ce836501ba081c2c8888303ea07f44cd851d00de0b32441c1c90396399c1518bab16c6220c5db499b8b2203740fa81fd0e3205d428c899b17562edc5d881bd0832043a2c8c0dd01720acc0fa81fd02ea14642c8899b81d2051c3968cfc8b232eac5dc8bb7037a1074087436383462f8a0cec19d040e338c295820705460674671831b1c3a1a546db81bd0346037418e83630172072459f8ed71bd10d8e0ce8ce3063a081c06e81f502ea32d218ec20705460c6c70e86950d7e06f41aa836306960cac1778eb5174e072409a80e90036266a0d1c139174d06761518207033a068c5d58eeb1689068e1b280dd171a0c740e4814f03fa05d426c859103452e3609c8e5e833b011c1b280dd0546081c0ce8e0f034e2cfe1518207063606f40878e1d08121a4c34a8df91b6e2cfc5a481c903962d3e5f5840f17dd2d2603781f5017e013c76b4b3f82720bc45c682511d15067606e80b9056607d40ce832b167e069e0d38baa967f06f4087899b01d22ecc2088bb8967313742fe4b3581c239a253acce319da3394206810e91070c6c42ac0eb05e234ea38ec3170ccb183c2fe45e786363594332454589e2148221bc40f1bfd068e396843701d233745894151802a05446158149195d0546556801500f2054406780c3195a2ce477081a3173105460a88c9686931b741d5415180f200547708b99180e054459c8037069205d44418ca28693)) (q (ReplayFast.packedGroup 6 0x4f46124d0784a6051c5c44c2d80a2013c5ed813d18593406404811c979b0144027814117992026029804f0ff7117c24647f98ff2126c24b87fa8ff3202425087f8978f02cc052804f1a0e05040a48d01178d341e05980a5009e2f9409e8c3d1a03313c0fe478d8f1a04f40a18b5e8f1b2dec09c8bc68cc7198c11f47858f1a07743c24b6f86762dba67fc6a505d533f60738d9c99f718242714cf9816a029416947df86620dc23b9c7730fbd33c665a8e0699df014402782dd061131b6129825118d933b600983b299cb005c011822899c70144027830698f717e463d4cdd8c661b641e38e7c86c706dc1b14cd59b2a04aa30bc6170471087e2e585cf043d332e19983289993134c0d74cc7855608e2662c43d1cb21ba2660cd47077d32a621783be98cb14b42ca4c0f8aa631125efc37907dd12fe25f8d8896db361c122415786362f7c0ab8003001e2db25efc66b1b6e38dc31f8263000a01ea5d6c4af02b92dc60e282ad06a52db614d8bde96c306ec69f4b5b88d20e142e84b5581e2007408b4821854608fa409c04b07ba0e62400c1c102591fae2158587070a0fc23f4c33117011f9e3f387e91082042448547e9820a043445247e790e2238408389b28fbf1cdc3aa810d0e811dce3ef876702121dca3efc107020a1f223edc051048e00a405f47d9866217f23ebc45f0ba11f563098d548f9715fc27147c38b7616f466047bd88ce130c1cf84908f670cec04582928f5f006c755479380ea01cc78045ed829e313c2be8793104217b40578029048a053c3ef8233193d1eae30884e28f4b0ee42af45ed8e8e053c2b285ed10511cfe39f87a4874b0e9402f473f8e7e1ef4308814f1a811e9e01482448f4301bc013801900e204740d6479d89be101a39fc7a10e7e1eba3b2cb7b16da05e4586473f8f42053c23087b30e7e137426a876502a61f0a39fc4610f6601c439f879d0eca054c60784a50f4e0e343d547c38eca1cfc05680a300e21edc0fb81d917f51e7603780710672067c0d687b7020234b43ce87bf8e461a94703414f829e0c4a3d7c79d0e7e0b6c3d7849d02120bac35486ab0de61cac23a8d2d08b631923c1c6ab0e56178a3bac06f00e60a4a3b6c2d7020a0baa3b5c2d705d5067e19c806f00e2067a3b4c45f1d451d5e26a8b428e932dcc0bc8b048e8f15cc3c944cb8ae617820cfc4d903e206aa0a7c5d30c22053c19c85c303e2132c3a3879d06ca0ce4039819e8e8f0ce42e181f106ca18442e98b3900de009c00c807300e204740d684df09a60a4c3d982d70e8e1d243f387eb0ea704241758cb50e851d1e3a987470f6d1d4e70387af02121cfa3a3c7470ea6042440047478ea61aa437987af0e87125c39cc45b08e9132e0378027003201c43ea87470f7e1f6c16c84cb05d61aa43798739023a1f5c0d6849709a611d422d87d88e73174c59c44cb80de01c40808109035a13743eb414f8052009c17386111952053c058802b0ba6117c2468dd109c5118603a8071099e11820a7c0270032045c654807300e21ce426587d50e8e1dac3df87d705b20bac35486730de62d6c3a18b6100ea116c3ec814f198a1f6a3a1c76b015a028c03a81d503ee05fc0a9814f0fb11ce639c87690e8604343ab4769820e04143e547398e721da408487748997132c0138019022e02bc0148245195202b405187750eda0d3c0fb476d8eae01bc0388b55027a1f0a265c0af0052091465484cb0f061db23e1cb7516ae0bc45be47838e72009c00c811700e601c45b88b5a8997009c00c8117015e00a41228ca909961d243e1878305ae0bac35486f310261fa41b28b7116b2094c5ae4b71975a05041788b9a8fd301d4037807116aa053c3f4845b16c3050423a48138e9202b405187eb03ee3312265c0270032045c0578029048a028c65480ad00de01c42658cc7069e07dc5aa8b6102a633144094b6182822dc25aacb5515fe05e45ab4b5b96b62d825d6c14117592d6e5ad831b16a9331e16d80710e861d6417581530d462d545b58df105e20c82662c49703b22e0a660c475197f0bac65ac6ab0de9170e0378027003201c42e181a488c311842644cb180de32b60398294995302b40138134994718343024c8785a60a422a4c5490ba131fe19b8c7d80de0064039802918f708a414a4c77852602bc05182d28a4f104c2934c6b803200a411444cb80ea01c42654c6580ea1ecc0a787b696e301bc0388b7117fe05f45944c51806e0bd602e8e210e1d08262ec82db05d6082417a4c4f8c223502599c17b1665132e23384f90995313615a8215048d312e1588c44843b086c10e85d0988b08341234b4b96960cec047445d86ee1172620c4171bb130ee2a183b098630fc41fa8c2b89a22aea610c06d082a1b7a60cc2a9038a378260bc1410255305628184e898270d941674c1181ba30360e580be981310842284c07855e0a0410782789803116c25943b5876a00ca5f6c04f17d92ff61ba841307960b3616683aa97e32c5c0a08afe97df0c346a04bed80a6123a5f5c42f0c012fa606f80d716292f9e20683c709ef13dc1d84be3809204725efc07b1c2238725eec55904991c860dd80eb02ad0f8e20b82a7019201ec31c8dfd0da20f841f180130e42055470e4bd9879e1c7a5e8c0c300fd2f2632a8deb1e152f16067840b1b392ee66978b12976f13e46c44bb581ce) (ReplayFast.packedGroup 6 0x3e7e65a84769f173e2c3514f9d9eaa02fa7cdc30d05753c5616b8f149f33125c2864be182722f827cbc6091d3a3e562188604888f0074016811c887f10fc2234e2380a6388a7c9c04302393e4616b8752844b01341124a19894228627c7c56519f53e3606f81fd0176114a7c5c6fb09653e2602381ac9f0f165c7a74f8588ce17427c1c42907e13e0608487429eff0ee41ee47c3893a1f0a7bec3b90ab53dee2598f7989c218127bbc50506b936062ec8d811b7d3dd624185d095b713e456d4a21944222a27b9c4950932127444b4a21892e126c5104f7185ae176417948b594a2116c52148a9916a227424988a89edf3d941934f6d8c1a17f27b5c329065601cc7b24f6980e201cc1954f67814602b40fe85c29ecb0b8c1728032978b01b45e24f6383fa06aa7b0c1a9035a035c0fe4f5f855e09ea7aec2b70c05191e19386470ba13d6e2e783029eb315c42f24f57871a1152760cec109653d560f683709ea7116c78b4f5180660b8c7074f4f8c1218027a6c45f09113d2e0ed850c92cf04045a1486192ce1db44304f498a6217427a3c0d901193d162e683269e870b743eb4f4180960e6279fc1010ed53cf62e982dd0ba13cee16e832e9e6f0af479b4f39821211d23e1c1090f8532fe2e2855a88f332fc23c461b85ae176c30d480b9016347a79bc1d506b93cd616b82e89e67171c2fe4f31885602fa797c3311a193cb624a8f2b821a1f0a761c4950f871f0c761480b85ae202a4e0ce0705d60b5c4e0456d8aee15b44ad4f2983b63c9e0eb88b09d9f3b3c47d4f25894a22c2791c49f09462262790c1db10853c7e19b8b4c9e3b182430247f5804a1fd278dc2af04fd220e0a688829e3300bc00f811c9e2f125458f85e4888f111c05f4f1582120baa332c5d30cc9389e71385e29e2704246bc4b1f8e461bbc58f4f0f88560adc13f803107e93c360e68f0b81ea05b2761c5e30e461a943778ec29e13037c22a4f0590161792781c7250bc93c0623585d09df7043408488349de704c4777c46b01fd1b26364835c9ddb007c1144eeb838e0dc268bc3b91a2d2d362e98b4c9dc3144422bc4570bc935d64418d751c053b7638086cf0a2216d41ae4ed7838e02fa76ac493092a289a769c2af05a53b3e0ec888e8edf00943b74ecd83b605fa765c215056a09fa763c0ef023d2f060e381fa97772e0c5dd850717813b0e23a8ec18b820baa439c495092e21ca662c0cf1989055e14f81568a57104c295410f837a043a73bc0cf1ced31be2158c6e99bb033c66e41038196040a60ac40f18292f9e0678be6874f070c1d34623854a188a049c2a901251cc606787309d7700fc03e4bad837e2eb23ebc5d50fad30ee20d8c3a9d730a941314eb788260f92275c1c509d537ee1538dfa9ca7085c7294e11809a384275ac1cf1b79355601e8d549d570acc69c4bdd85722f725a5c0db16952b6e2698ada833703d40cd470f81861c3a6ecc331065112fe0e784be9a8315346ec460f8c1e35020d1c1cf0345191e2c486469d3b18243014e9986f20fc274ac5430a453a4e034806b11053a3621882b7017d39fe10682449cfb0b741804e698562092a733c02d003608a2731ce7f000200341664e5f805a0cbc1938d87066a119c0b64e598736344c1cc4e5385f20922727c20d0491392e00683aa9c7f04f468a4e3d819a148a71dc62d00b9185e21582b70b1616a2291c5230c2d208610388209a2f119c27c8488966713e455d4b2996522ccc5ff419d81c203740ce45698ad215c452b4d099a2e3422715c575144e15cc4a145758aea15c44af4e1f944e159c51144bf81fa12fa70bc6590255384e10182a9046d38461408e2a8243073c0904e0f8ba232f4705c531006537fe2a78ca898df162c618463b842a18ea3fcc7f904a631ba6f6c53307d216326eec0ed05f604d26edc273051d37662e285cb1ba7361c6e8c2b1048d1f560fb87d503e9331e2a18cc69b9306240474dbf88b611ca6dec4c102d936960da8da48c9703143254dbb88b6189a594c17d02ee2ca26d2c0d11b39151630585449b3f0d7428887010d99360e2e783089af706d46bbc0e7024d35a60e181269acb382c2f24d61850e3582277c4ef1b1131be1288c6e9ac3005c74e4d5582fa031403d4d4f89ba2d0a6a5c2f10e29185667c836786ce18526a3c203046d34fe19a816c9a771d5c22a46278c4e11ca679c5e11af60baa674cce907960f1c6794ce999d20f3c6734d1787960f1c1e68d169a5b081c1154d278546376a383c2510e0d2fb62788bec9a1b0b7419447838f06381a684cd09079e0f446864d099a120f4c685402590120f040124d258db2377c6a68de10012049a68cc5cb091934561548e709a27136c5a14025804a005c1cd4d0f87d61632680c2f105520b52310c62107652f1e0dd8d9e90171c8c35282e88f7f1efc2f245238026001429147858c5a1b4c1d545918b2201ea3a6c75d0f1e1e143a68051002e008c5e38229101630b4633836517a70964647480b84a2094c5e9836518e520161868c0a8f0b1d343c2875d016602940fe8017004630b4128822917a51e1605980a503fa013c01080170e761e145e581391a022e0a3a6c74d103220141c6880b092e1d72645c6a50d8e318e162835c8ff3318c12c8c8a8eb7014c027848c8e9b1d3440487f88e9b1d6c3a6880909261d525e9c04f17a6)))) (q (q (q (ReplayFast.packedGroup 6 0x3566039807105ba3562596c17b165942d60bc81e0a16701cc03890b09d8b01cc0388ec4a1630cc41954f8f9f1e20a2835c52d20d542be1cf85ef080d42b6018802f05cd3e7619d8f9c9ed70ccc7b5826f1edd3dae01981691ed542ae13983331bb642a614a90a781b2023a852c5d51bce2b02851d0a315e9423e1e3908f15d1428e1e38ae898f705d42c8455da05a157239fc5c90bf200a4039801900de0cb463d873ea143033c0668ac48477080c128823a9bdf17646f78f34a13f3a3c1d84ee7809a3b9c1cd509d87b2161284dc6d30ded425e0a39096a133059c7975097a12e174c45c4f9d9fd23e7284bc5d5114a12541a788b0a12b3a3c807509383e21492848c2730fd1423e026907ca11b0aac14e8acaa117080c844c29d0471421e1fe839ca0f30f7483c9085880219122c8c0c90b22403a841c1c11aed420606e829683df17640f7507f893e28fa83ec5d51ad51d6e2e3875aa0f70adc147507981b60f7283bc5d30ad515762ae856320eb0ee42c250738a5a163a838cca317ca187a785c4f91e1541be0e58ca2a0db0c940d18646967314b42cd858e897b175419d8b3887070e0c25e83f4a0d7166c2ad45b98b2e16e2768c01d1da141a60258b42a0cf166c30f4be588622f927a7c59b1e9d419627f860498eb166c2ae4c6998d2094c1288c7498d331a412c8c9083c7141c0f15063819a0a6c74d506186ae0a7c1114ed9a07a096476c505f9686012c6ae505d80961d5a82bc5d909952fee139832b064e173407d8eb50b252c9682b8bfb1649416e34290599bd6397a7f1c073056e3f8a82bc17d16492c8e0be8177164508f6154823c9d2b106c74a505586ca3942829c0c300bd3e567ca85a89c0b0adc13f4d1b9a360cfc7024b2f960e2dac0bc8b74964b2cbc0bb8b2497f705ec5fd456b92b615ac4af495b8ae6159c4ad456b8ad6295a3d3c7a7017d40f601d903ca0a3097c031504f8076017234fc67d0d3d3fb61298feca09b361c123504b805a045a824c0f3022d411e19c81aaa08b087413c4bdf88522f7a821c14903663fd2820c5dd0b09368614f8da0a07f15342e8503d84b2016a81dc67d03c940e615486dea06f0dd420983aca06b00dc02e4e99883e3a62817c01b205d0c8616d8320a0673a143f48312a063073c0b5502f805e0e627d9c031005e3eca70cc1b51c320492772c0d31dc940b610a82b5048940ae80a824b01f202e409a50299ec207240d4502790aa0eb4812c00d002608aa811c45f09153bfe1e18efe8d030fac3404f838572092a297c4cf1665132629783bb0abd0e162e584c509920e147c1502188520fba42ec5cf09151c16382885d092a216a4c1c9791306125c4314705894612744ba415989ca05646d78704a03f11ac246501d86620cac1b881c71fc5406e0268bcaa033013c7b580f5006538f614e8e3ca02f100c21084889b9b071c03880df1b9940566c382488ef301cc03782910ef1404e2a9845ca02301cc15a80bea01f104c1ba83aaa01b03a40d98158a01714140dc8102a01303d475a5007838604b27fbcff70d8d40167bc850ca007033402f500189c214327ffc63300b93ff62968a749ff70aa41a54d6f9ade05fa7fbc6b51fed3fe6086876a9fef0b641904ff58196077c6fb805c9fe713746b34ff180a6013c23384f909210bce16d833f05e53fbe0298051009e157c2e6830891130ccc4444fd194ea09cc7a24f5d8612173c2464d7b8ab23eb266ec40d19b904de09b8d7a9e1f134c7ae4ebb8b163c3a6edc3331bb5397e0638eba9b6b13347e84d9b82ee36d209dc13b1b3539161568e4485c70b8c72f4311836e0c4234cc0db0d31341e1288d069fdb1a24319805b000a08e2166c13d19ba0f1c6a687170022000c1664feb80d22f1a364c6c91c0d3fa616582c9017d3f9e2d386029fcb0434703439780960e5a7f1c0df1c013f866be8fdf9ade381a6b9c603056e112419580fb02d907be0f785e088eb116c08384751ae635f25f2c2b318212ea65d4813917c93f76023804b03493d8e038806f1ec53f6e098848d1f8e122a7ecc1310609055e06381568517134c1454fab9b5e18ba145cfab09920a2c0e780be9faf071c6c44fd585c236227e9cc8304a232ea7e8c4ed15750cb6038807306593f3e2fa81ae9ec7028c0568f62979701d45e54fcd862e0c027c2cfbd1f093f2e15782b30b1d3f2615782789c5f3cbc1894bcb86f200ca5b2cbcb170604f45b24bcb8272050c5e5462381d23c1c71786229f8f10b41df4849863621220b0c16109893f1601d8be69f873ef42e84fb580720172636cfb518da31827e0c0f90ba13efe17d848c9f7b0b7c7de4d8f808e363a7dac2591f693ef61708032889f108c2274fad8572091a50acfad1126128c50a4fad893a125444b4a21999a341418d8c1a94333eb47b048a9944222a450c8a4299a7334c1298c9e9f7711ac17085d09a3b137468e8033022611fa3cec08b0f393ee62448fb78b9e0c027dacc6d19113ece1738cbc9f63012c08e40f381e203ca7d7c25f04ae32227d6c1cb03513eae26984c292df081c08748598266124224cc96f0932127442c496f92de129442d4fa9891a0ea42444f5d82ce1322290c5210a5213cc0f44329866a057c19444499eba0c9a220c449088202fa7d3c4dd08fd382e2978e0a9f4b17342ad4fa38df630027d0c4fd0c01) (ReplayFast.packedGroup 6 0x212458441d39bc63ae2006ce450019015e20d8b1c801b06c405c800d188a091c626824b160a448458482ef04b243b458e806b054e2c2c57f80570c520b5458a8b032202033c0e38bb51b8900360e98b1b036202e42a88553163a2c4420d800d15fe07340e48b0f16022c0c1568069019638a46f18d37224b0914816820122473ae45844d37816602b452d824121da0bfc0978bb1160900360e98b1b0aa22c742a98b110836003405380b9048a0834582825916160b4c02bcb0d04b22c2c1b282d5160500365888b1d0a7206c4177812b0cba1b741d883b300ae003400891191b89074e05380b904ba097c5828b0d161639fc17e8aff03a634dc58143c98172091c2a88b1b162e0f2458c81d103962bfc0e98b02879335ec58880b9048a10641e4813315fd446e587820d22420854584821722362c0c0e38b0110930cbc424511b841a4484582803b0196016c31a86a11cda2c2c891911b16322c6c0e881d315fd448e282834f10a14486582825d04b22c6c88d8b0a879306c405c8247048a35ec29c855105de2c4458d812b0792197436e83b0a23b1a5c36c4e45962e2fc40a481c9160534967228b0a8e5f0bbc8168b09054e01ac05c8245041a2c1412581d30e5e2c6c20d855316210b560e98b1b01962c3c0d880b905aa0bbc73f902d04962c1458485530aa22c4458e841b21de37d471c904e85ab074c58d80cb161e02e452d8bb9160a0964585911b163a0ab46928b110aa6091c6268b09119601ac58c841d05a9446e05380b90aa23a941698c4d21c934960d882ad0836349416a806b001a2c241d9853918992ee61068bb283a7032c58780b9016602b452d81d3163a4484891825d160a2c341068e7f1896447417c82ef0a72155458885d1079a446c58c81cf160214fc32e8d4d0dba18cc5d8805d08de001c38883ad162a104c5dc5123a242074c58e80cb161e06c405c912305de1c6c582803b1f060914816805b0ab20804584862d1bea2c4415290ef1bfa106458c81cf04c62c02891c0cb0362448c582803b1c86016a891c1d3163a032c587911d16220f3488d8063163218b40e786530a7e2c02890cb0f036202e4585829f1db20bbc75f4ed9961e0d5c14f80cb1bab39fc76c8b0483a7074c7244557a07a2c120e9c0cb03a62c040e78b1922322c3c05c80b3015a296c6ea825d160a2c341068e7f2236312c17c8b110aae174407e8bb09bab2c6420e8dd505de1c6c582872f223f40b40358b089bab2c3c06581b11baa1b047224ebf81960d5c12f8ebf06a1447605c85591889446e06581b1014e02e41e684191cc60a7c1528b0b161231c614082d083a744640d8806903a62c4429d841b079a1874324825d041a2c120e9c1d5024605340e98a5b1196446405c86490822105c58a8b1318e20dfc05c80b30e8e296c73f804d1a622f2c7de85571e0119260758069036202e43245119855a2c3a638cb0500760974638911785de091288ac747161e444e14f82ad16162c7407084251cf1444629c8e5ca21f10a458c510d8562312c12590ed1609442e06e8cb2a2130ae421785a8a20f002409251058b562c52724c5ad1615198e1e08e4880170704178800b1bc2370c6fc800f047d002e004800b0cc5440e14c82b1160e2c3c10382f1047e19645b04d3d963a02a4208841b083a105c58a8b1116322c4c83983b91abe13b469e4205840a0a8c1288238a193038458a840d081e43245884d939b26017a721cd951c85440652d840d081e2c444658b18a1ff04f487ec13515fd43ee1e980cd0c5a41440a48b030b6e2fa287cc5570ba143de0088013024e196411c50f58db21b6c6a68d91024e43ce007823882d70c640ba816aa1e306dc14f86dea1df01ac1528de09d130a741518b0b1d122c22876c251161a0bf45834bb1997a2ec2875c5b71635365e6cb81e4a1d316bc58550e797d2436412c803b21b5439619b8294a1c716bc58a50e19c2a437e1b28b0ca1bb16dc58550db819e017a86cc3c3162d435e17e8b0ca1ab018412b825d160e434e73f8b049a5b01ac69650d18b5a2c6a867c5430836377c6fc83ad0026331a06ac0d50556094c866c3c71d293a661fb8e98a0fb13046af43a58a7a0e9483e50cb95fe43262438b18874b000400583a49ce32bfc5f88e70a0ff09645824f739bbe0ec271cc3cb162d2d5e07a8b569be716bc58e4c7983362d5e58081bd161d2c961448d8e8e432d8471c8720942b0f5c6ff4983867602040d748a99152258650a8f7320fd233624e84a3147d1d965928764919712046c3485b8282051c0a48b5690af032c6f947058e0a260a416c82d10ae233408488ca90af04140838960905b216c416810d10ad0586269816095ab31e456a50c1832e4302863c1b502554316026839c98a3030c62850c38ba60c5c53050c18086047a85fc0470baa421a85ec04b023d421e1bc9086a0fb0aac12b8e8299a7174c18b8a7098f3425c5384c69a12e29ca62fcc4d18960a525efc04720f924fe00883aa917f22fc63c8251193d22fe12b825d18c1212e7d78cd2905720ac42581dd03b222fa425c93f03ae230a415c8511096076c41544bb98be31a21fdc3fb09762f7a7c7c1db1af91d1e3a38f8ea1771e4c41250b986620cb2632c07500e631925fbc2d30ee91d263a48b6896572cac5fb817b16e5317e12b825f04ba317a85bc33b0b85)) (q (ReplayFast.packedGroup 6 0x296c15682a5163a2c242c48f00a18f0b5414c9027805a0912803d00722322c72803c299005a401c13f8b09054a2c3a803c0270532008416a802f003600b452d8f6508d6091c2aac5550ba13f06665863b065d3a261558b1d001a10947444eab8b121742618c42b0b0e30c250fc39f079e140c50f8b0b1d563afe1eb8b1a9d57033c755904f00c62c1412b8c4b160d3aae20780cf07930f2431b4a1f884e117487543b794b6232c58c8219162e08548098427076e165428183cf1742287a721c57d0ad62c6a388c4110836105c58a8b11162601d438c4557856602fc169843119450d4658181b505de03040518b0b0572003409e80e3161e444c1ab8ebf06a22c6c35e85511bea31142ab465d838204f432e8e4300c3033c030805c8cbb07040678001000e000c01d8125160a19746e58c4b0dba14e43888b110ab22c7460cc411055a3782277cb0f038a06dc58c8b0301ba13ba318cb0900d62c3c3168df50dbe306458c8b0d09df2c3c0e08aff037a2c0407a81b71606003463c83650c620bec0fe818b064e13ba753c2532005391e1708fc09c8b43ac6f98e19885e385e2a7845c9c03102c21e4d3985663802609c0cb02920172384c0e1001a296c583870904a22c345828c1306ca0a1c7234709960e14e45868d39055e1c2458446d78dae37fe0e28b0e98df3a9c58646d7878e033c20d82a700d63a6c36f864f1a9a18b436e8c6f0dae150c5838c4b1cd22c14177803b00be443457f893f200d1b5e03582a70836033c36b4c6f819e193c36e9110976b0ac4168840d085221245898e610db61a6c5da8b09054e16625dac4291626398436e8637078e033c140902d160a00ec02f8b0f21da0ab457f81c10e6109961538264909314e44248b0705620b4c168833718bd212620680cf001a150c58e843105662c3c3978e85017e2c240388207021e2c02397c2a9009e2bfc0e082f1161a3aac67c8b0306aa04f41a886bd0d7e372c8838e9a8d832c2c58d86518b5a2c72131c2f11c2e08f204dcd91104101861e78b16801b2c5c0068b0700c22c5404d840f16322c3c0e88aff05e2072c58181cf176a033c284813f0e5e386204dcb0f00c22c54067826301361944581800d160e06c41548e9b0cfa1b0457f81d11632141c3978e4503c91cbe05380b906aa0d5c1698b0a8d8300345838061162a033c154800a8137018458a80cf001a2c1c034809b1602073457f867980162c3a328c061162a033c0068b07036207240e38aff16022ed4587806905520bc47228dc484c7098c00682d5a0aa2c1a131c53904c62c440068b0701762c5c722845d1636095c16a80010e5d098e0068b0704c62bfc58782a903620734580806900c22c540e48b0301a6074458c840d1d361a5c28384e884c72c5c0308b15081a003458382631606071c5808b0f019e1c9a131c061162a0f0c20680d30a12098c32e83c98d8610f2131c13f001a2c1c34390c680c3018458740939a9a1c5a030c0611636003458381b101720aa40498aff039a07440e48b0116322c0c03480cb1c8a098c58586510cf219dc1e446798362308436f8b13083a106458e8b1107b20dfc6ff465186aa18a2131ce4501262bfc0e48b030196074458c800d160e06c4129835704c60f260f28505162d098e0498aff03922c0c06581cd160201a40e88b19001a2c1c15481b10cf219dc6f186df1092106458e82631621024e722800d160e0bc40d8812b001a2c1c17882a9036202e432d86c11b22024c1298b0b0c5204be1aa83508127003458382f1036202e468a8e131d1603345828b0916160a043284061801a2c1c12b83c901962c0c0e481c715fe2c0458782f11c8a04bc049865b1a9a00146c8863300c214e411e43c9879200345838257036231bc5888541079a409c82ac2a9161d31be7228c6f162601b41e48b1705ab0034583825705aa2c641e980631bea38fe60c8b0e98df0f54637472f9c8a003458381b11b7201a458081cd0e5d34de12b82ab0749349610e827e98df02ec053891c8793003458382570176029c04c82d51632105458983c9078224761fb84508793212458e809905aa2c6420c8b11079218b4722806285ab003458381b103a2072c57f82d5161d212604c809f001a2c1c0d8841d16320744397ce71161d1a1e1788b0e879337f404c800d160e06c45878263163207440e58aff05ab38fc58142638132027c0068b070362138420a8b1306fe39c40e68b0118de2c241038262842f033481e406180b6018406783cd162a34c4588412f8392071c57f868716010036722812f042e072458180cb039a2c04587800d0172016c3168dfd224a435c10b412f842e02e405980ad14b600ec582820d048a0bfc0978bb0842f003457f8217163a0f24722872f05a919262a9824687932bfc00681b10172391416a80cb162e305c6a6863300c6016c1e983cb00762c6c5888c0f1609085e57f80b9042e09141e482ef027a2c0c0e381cb16022ed458c8b0f0c92401a10bc21715fe04f488d8b16842f083410a8b09042e00340538b03038e2c041978b0f161a0c6c82a82911239192632a865d1bc61b743248201042a448a324c2471af614e42a88b11163610641e683b085ab2c0c58781cb1632071c58080b905aa09141e482ef163a1a1c20e82ad0cb6192436080cd1a490b565818b0f038e2c040068217042a) (ReplayFast.packedGroup 6 0x221a126c005162203e4016841b163a0ae41f2824c8caf03e401686c1019e033458a8b0b0cae0ac431482e106060d940658b028d8314e458786c1163615342a88709000a2c4458e841b110f03e457f8069037603948038dc28e1300145888b1d083603e457f81bb00d2401c072802f005a0bbc4438b0b019a09148168e290c9e02f45848daf0dba0c6c0ae84ad0b1e0fd46eb8b128d8305340028b1101f22bfc0108027001a159436082b9182a1c24204840d017e2c545f490ed01c22c0c3168b0b0ca614fc09e82ef1db11c2607c8005029a159436082b9182a2bfc0dd8069200e3a6c6a6870916c11b067d2855b0b9603fa094c4211629001600280f915fe04a43438b06825304a400282ef005a15642a986570d81054607c8aff004e00345e24129805e04a41df815107aa2c525e2c0e1161e39e41788b0682a303e457f8151070707045874151805e04a407c8bf1019e0efc1e08aff200e03940938151178a35342088b130c662c741c18063160e285612b8a1516352d5e23580f909c2122a0a8c02f02520efc1e080f915fe401c0728151024e36746a680011ffd054607c8bf0825303e457f900701ca1024216842708422c645898b15038601b40678bf11b39001607c8aff200e03940028409085a109c2108b1916262c540e1806d019e370a002c005161603340178c31077e14e407c9007162e2fc40948d4d0c663fb4583855316360f4c8284005800a2c540178c31077e0084013800d02a2038438c8d391d0a34f2002c02f18620efc29c80f9200e033c58b8ced02522fc41e78b0b0cb635345ab8d910c662c1c02e8005047d33b658b80f9200e04a432d8d4d17e236441e78633198e2eb45834c3181f20f040948d4d0c6630c45838b5716162fc4663c0cd20a22f768098b1a870703e40168a5b0822103c58e8b1917ba431c170907d070603fa5abc02d001a05441588b56986304a46a686330cb636441e09007175a30c4585809902a130c61e090071682095c75f4b419682017a5d6c2531d4e2d060028236825303e457f80e517e204a20a8c0f915fe401c072802f16820acc15882af163a2c1c5878b09038201ac6e08de1019e2c545d683d9163614f44108d910cb62fc40a84bad877e14e4400865910412d0607c8aff200e03940178021004e003452d80bf0e32030406e8b15160604f40da81251b8a353403480010c662c0402e80fb01fa0f041e88b4116352d5e3888b1d0ab2091a443c2b10e1300b488b466ba00e03940168dc30b2f0bbc12443e585c23bba0e9c66b1c6e446207cd00701ca00bc52d80f501ee03e4580806907ca2d5c2cb8b1d05660adc5858b0f1612033418d81d31622121c58c8c3116262eb420a8da683a70f942cb8b1d05722c1c15b8b09040e03d45808b0f06362d5c07281d302ba19ac71b8eb883a70f942cb8b1d05662c2c80380cd16ae03d45808069095a074c7148413081a2c4c6978b1483a70f942cb8b1d01ea0adc5808b0f16120ae4583820703a5165e5ab83e501ea2c0403480f901ee401c52d8ced16160abc1588b09160e387434285970a72349c12b8b1b0e1235245884709883638a406780cb162a1c2458145979c3a1a141f28ced16160ac458380f516022c3c1578b090636081c07b832f16ae01a4803910d1c52165c5888543198e0154443459781ea03dc2cb8d630c0d387607a8b0107ca33b45858b0f055e2c2418d82b1160e081c8038e1c99db03e407b802d14b633b45838e83162243e409882489d0733b458380cd005a03dc07c8e83161a03d458080f701f2401c01682fd22020922741ca5b04be2c6c58682fd207e0922676c253019a3aac58c841d16ae03d45808069200e37846ef864d1b223a0c588854319da331a741cb5701ea2c04034900707ca02f407c80f7005e296c4b783c116822c6c69bc3d3162d25be7418d370a7225ba755d10d019a2d5c07a8b0100d2401c6f08487162238e4867496f88ba2c6a371c64d0d3616621f2c3e5161d1a561ba83e087cb03d45808069200e06f434a8c1512de102421784310856193c5888b1916261b8c25783e492df1a5407a8b01204e2c1c07c80f7005a296c4b785390a922c6c12b8eab200e081c18d8d270d0a38766f18e1c92df00bc34a8c1501ea2c040349007037a409c58380f701f244443268e37005a25bc8838b092233081c75c496f94b617442c4896e9d572c24755910692df25bc584511194b6444458c8415162630c661885d0a223296c2438b112222104c58951118b5231062c385d0982b0084013800d0182033c05f842516291a5607a8b01204e2c1c0108027001a2c7434a80c1019e02fc58a84210846107c5888b19162612bc620911d09d51a5658e80f5160206f48138b0700d2401c34a910d1d36378434b8ddf182a2c4471c8c3a982b03d458081bd005e0084013800d090e2c6458b84eb182a12b42578b15162617bc21f8d328d2b2c7407a8b01037a409c58380f901ee401c0168a5b0ba214b48838b09040e0c6c34a8e1ca21b03dc07a841d08362c646b18b108d2b01a480380e50d2a378c6db8e2902ba106c20b84ad1622357c589510784fe332c13d5027a1ae409a880ca5b0aaa2c7420d853900d217442a68b1b079a31e430e50ed962a2fa40708b03161604f41e69050a1d700b412350c7805a2f742c38fbaa00f431c58782e1200e))) (q (q (ReplayFast.packedGroup 6 0xec5828c4b1c7e2c1a443c25704ba2c1c6258b0490ab2c2c582884d855e31c2393d10f1625193e5888b07053a033c20485af163a10ac2188b13163201b41ba90d91b56001400681c315fe403c36d86dd1b2218dc3278b408e132c742158b1308622c6486c837500da033c204821516120a6c6ff8daa8c931c242178b1d076e16ac58d43b7876e1922384c679001a1f6a360c00d085a1b0415886790fb51b0658b83cf085a296c585848711962bfc5f88cc70c5a194c12482ef070604aa34dc00d1cf219e633c8e688d0f0ea458c467981ba2c0c0708b150cbb2c3417782fd15fe1974587466b80760304609805f1606096406e8b0a8cb7094c14e80cd000a00346fa8df900c62eb45f8864f85de04d21a8caff038239c2125c3cb1622108422e415d80760a840668e9500be2c1c31680511bfa00341508b991d2a2c248088b06804b05743278b0b16361094586802504962c1c1298b0306a22c5c0a483db10990d463358b16849702a42a8824b05fa0d4457f415d962e2c6c586864f1616196c0128b03019a10940a4866b00c618cc33e83db019a109422a8501161e06dc0ae465b884a003432d4025884a003406f80250cb7094c5838657857215443ed4025962e037c0668425004a19e4584862d1bfa196c58382b90cad19e606f8425000a296c335806300be2fc401a8edf05f60f6c69d8ef48cd70f2c70b8b108cb700146d88e8b05de3b7c3438afe804b037c212800d00e60adc7f18cb300a600945888bf100c63a3c8078b130b163a6232bc00d00a215448088c4516122e64582464f8566038458d842514b618a41688d5707b6165e22884d708a904be0978b0e812b2fc457f8747019a2c2c0678b15001a098c38c8b11079a026404a80970b2e2c6474b8051160e095c2a090f721ea0eb22cbcbf115fe1d1c0668b0b019e2c5400682630e322c441e68099012a165c30a83b100a215045834597879a1b6436e8d4d0c6e04ac6b482ef00064352131c0cd16160acc15882af163a2c1c584853d04ae349c34686dd04c62c441e68c3a84c7033458582b1160e095c1598b1d0a7a0abc5848d270d121a5c35f8b0f04c613ae002800d026a121c1778b1916e213ac75e8319095a165a131caff17e2033458582b1160e2c3c12b82b3163a14f404a82628c2b003406080cf162a1d1c0668b0b1a722c7438c80bf1622107c1fc837516251666369900e8b2f362458043f9879a2e321d3c1b9184105a61ec8b1b0e8e003438c8e4882bb0d5c0f2415181362c64581813d162e141442840f981c234e204dcb03027a026c07c8b0b161e014c58884131626026404f8051160e2c34052840914b60bc43838b051ac2185428983f908a5026e096800d01360acc74b412d800a00a400c802b00ea1d1c5898b1b08262c442a783d9198103e602880f881372c0c585812d0812003405f809b160e0d445878357025a04f404c809f1ba904b615c80f9960e026e6a58b0e800b296c01780051622057458080fb01fa026c204841b0832104c58e8b191626130462083f48137057458080f915fe401c0728021004e00345ab8b19013604b458e8169086202fc0a88b1517d23aa45818b0b027a36920a8c005162243640968b1d16ae2c640a880f915fe401c04d83a702d20e0c73d4151825a2c742cb8b0716ae2c64010802702a22c0c5f282531615054604d812d163a05a45ab8b19074e03e457f90070cad04b604d8b57163203e457f8597160e0e9c8038005025a2c4204dc597160e001458880f915fe401c04d8599163a04b62a18678813702f42cb8b07000a2c4407c8aff01ca025406780cd162a2c2c0a882b3055e04b458e8b090cb6150c04d45998b2e2c1c07c8aff200e039415b8b0f161207041788e908b2f193c29c80f915fe165c1588b0b019a401c15a8b0900d62c3c0e08de11bbe057458080fd01f600145888a5b07620f342cc4657961e07046f08dcb01ca1c5a327c59705622c2c06680f915fe2c3c0e082b5161201ac33545978b2e001458880f915fe039401683c721d614e41d886d91a9a09141778801161d16662e8854d1635165e5ab8b19074e03e457f8021004e2c542018b03036a04f45ab8b1902ba2c0407c8aff200e03946ce806d16260ece2608d2e874f0084013800d0182033c05f8423162905a60ae8b01005e00b4035806d161205a4589424d8a86094c0e941698856162c13f816907e9074e42a9025076505760ae83a7163a03e457f8069000a2c448038021004e00341598c1503a602fc06e80e116062c5409e840d178d074e1d38b1d01f22bfc0dd8069000a2c448038409085610943278b13162a1b741ba90d9075505765858b0f02ba03341268b0701f22bfc3938005162203e457f8021004e0034204840d017e2fa46a58b0282bb03341d38b1d049a2c1c07c8aff0376001458880e5005e02f415b8b0f16120bc418d81d3110e057420984ad1626168c1fa43a7849a2c1c07c8aff074e2c2c0668596874f0e9c0028b11049a2c1c2a180f915fe0abc8818b08874f0014588824d160e150c07c8aff0b321a1c1d3459981f22bfc1268b070b2f0014588841b0376401c034864d0d36150c2cc43e59cc22c4a1d3c005162203e457f80e50042009c00680c1019e02fc58a8423083e2c641d38b12849b00b432b824d019a3744585424d829a195c126802d0b2e) (ReplayFast.packedGroup 6 0x4a605b82b9163a02f404a812917722c1471c815c825309645dc8b04816f014404a80cd001a02dc58a8dcf162601b40aa8b110252104c1ba825f04b200945828b0d163a311473f82fd054214e45878aff038218820aac0b7162a01440068421017e00ac3a38b1b0aa60f642f74129816e2c540288095001a04a458c8423017e1d1c0128b1d02aa0f040ae8b05188a31943cb41559c721e1a094ce39082601b405b8b1500a202540668129004a2c741508dff0c3a396c29c803b188a2c12094c095001a1d1c05f8425163a14ec1508dff0e6502de04a82bd016e437458d40b7812a02dc2a88df2816f02dc5888095057a003487482470e121f6a05bc3b70aa6003421787da812b2c2c04a8b1b016e055458a8129160e0ac42a986488253055458a8b0b016e014c006822b025210442058b1d16260acc03a80be82530994115820516120a8c0358b0d02aa2c540678b0b016e014c094800d1bc237e441082ef050e2c741598e51017e42cc0a74287961604a41028b090546055458a80cf04ca01ac3714265840a2c342778b0a8457081458482070546055458a80cf161602dc204842d085e2c6458e8dff00d6193471b8264840b08141288854840b055458a80cf161602dc0298129001a0a1c7428205081210b4213842f160a2c645898b1d040601b41558dff04550a1e5868155162a033c58580b700a604a404a8b1b001a2c2403582a31a4e37e46c882d3050e02fc204842d0c9a37fc58c428780ea0a1c3ca42d3961201ac06782b3163a2c3c2778c18850f152c2a785950f2d08164268b0a82ab2c2c0068095163602dc21082d3160e05540298e851612081c1ec84550b2e009458e8129040a1a146f18264840b0b3c1028821160a0bbc1438e4d16190b4e15885530fb5055604a8b1b016e10841ec83e4816f025458d80b702aa0b4c1ed83e58b2e155a169c615012a2c6c0aa80b705a62c4c1d6c3db12390b4e588809502aa009458e841b02520dd471c83ad0daa378c16982af1612081c1324155816e2c44094800d162a0f945898155161201cc7428e79160e013c57f838320aa1cc20aacb1102522c541f28b131cc21b6c6c88155160e0a8c41085610e620a9e1778c7915fd05562cc8261162204a458a83e51626398436a86e1016e025458d800d00a2350415887a70cae39e42ca87e9163a01c41538eb716021cc40aa87f08b330f945898b11162a166430ace0d160d16660948e610daa378c1038e5104ca2c721f2cb11162a10341e380cf016e04a41f2859916122c3458784ef1ee643ba2ccc00d19f23a121f2c0b7001a01d473c8b071622103406783e5163a0acc05f872f161d158620680cf04c22c3458784ef05e243bc6fc882087cb10341e380cf0252001400682ab0c2a09445828b0d06ca2c0c58781b7109a2c2431890ef1bbe37e41d68dfb000e0bbc87f805c816f2c4405e856105a639cc2048129012a166458390df1606032c05b8b150d2e2c74218842b07ca2c645898ddf00da38fa34bc2ab0c2a09445828b0d05022c2427786d70e621c9a05bd0df1606032c20480bd016e02c400680251d2e107c7448b1d16322c4c0dc806d1cd5185606790cc87cb009421583e51629166673985fb012a2c6c62f8551163a166430a8b148cc740b438d82948c2b0f6c1ff844d09aa0e522ccc0bd176a2c6436b8b09205a43842c1c65d1605155e52d85568ac302f452d82d30aaf0d9c5864263878e436a094c0951636098c7288b1d02522c1c2a18b110a72117405e82d284c704a45838539012a2c6c1318ea505a22c7405e854309d711745884263812a2c6c13184eb07ae2c42275c09502522c1c16484eb162a14e44248f1d1c8514f601d84f7a12a017a131c09502522c1c16484eb162a14e458d858304c62c444248f1c84c7025458d85390b060034131842d1f0e10bc58e426380a6098c05f44eb8a722c6c0068025163a150c58884210e320f64131c02b077d04a629c82b1189631340948b150c52439416841298a723134584800d04c62c7415887db02522c4436b88491631098e15887db016201442ab40958e8e025429c888704c62c1c34d8c4b16822c1401d8129162214ec1e68b1d00be10ac3168599162504a615886490251098e04a8747001a14f42a08b1d162208ee1598e22825f08ec01d8d92812b04bc0288b0704ae013c04a8b0f05520d42097c747000a296c097825704ba2c1c5828b0d0e36083417c8bb0825f232c58e87470aca0034331812f160e158430a8e85017e2c241318d27161e1a246d886bf0d2e18b469b84ea825f198c4658b1d0e8e1594002800d1cf210241de8b111f4a2dc458a841f084644545898b19025e1c6c58284f7026a0252097c37507f21b6435f806d079a0ac41778dff0c3a032c581812f1c292dc63a3800514b6033c27b8b0516af08345d846638e8e00343318b070d360ac46258b05168213dc58887190c922c525a0c005019602546378b0289ef0f3401d840909ed198e4658b1d0e8e003415586151d0a02fc58482631a4e2c3c3448db10d7e1a5c31686631622106c5a046638cc613ae03184eb17e118561558747001a02f4204861516822c4438c910496830f342914615800a003404a86150db63644778813491971d1c00680f905662c5405f80cf081210bc215843116222c4c58c8e6100da377c2d288870a4e)) (q (ReplayFast.packedGroup 6 0x2c052901b160a002400082ef00262bfc21980b71616038c06a862d0ca6200206ac25900160304055805f21ce0352092c1251b2a40f2094c2ef00262bfc0e0800b01821b7c6f086771b9604a40098aff0382002c0608005001a2c545f480e116062c2c29f835706222c040b588568253004c57f81c10016030436f862d01560294051800514b610cc05b8b0b01c62c3417c8b57160a00ec12c90e71cb6035658883d117b902de00580dd0b050096177801315fe2c3c0e0800b018202ac0128d150e0e095c1298b0516362c2c0708b15012b025436f8de11b8a18b46fc8003001e017411f83c70a7213aa04ac06b1c222c22012cbf10027002c00980dd160600940a48b16804b02dc583815d004a002c00980dd1606030404a8251160a2c3c0db82a90dbe01ac5848c0702520d5406a415d801643240094129816e2c1c04a8251160a004c14082ce812b02dc583809505de009435c800b00260374581812906322c3c0db82a906a504a605b8b07004a36c404a82ef1d162c240098c07160a384c58740d5816e2c1c04a82ef004a1ae4005801301ba2c0c18c8b0f036e3fea05bd0d7012b02dc04a8b06816f002c00980dd160602dc5888487163206e40708b15081e2c5c28483cf033a009406080d502ba0ee44a089c30ffa04a20aec95913a6207c094c22f0dbd0356005801301ba2c0c0708b15016e2c4458b8509090e067458c8025018214e450f8b13074e08c411a8934816f0094369800b0026037458180e1162a030400283c7081a30ec80783b1163a2c4c29c861716120a8c73181b90d0d025601286d30016004c0708b150152296c33c853916da121458890c91cb9009658b800b00260094583862d01c22c5405280a3000a296c1e7866b160a1c6c10682ff1761009637b862d0016004c06e8b0301c22c54060802504ae094458d8b05161a2c5c1e781490a12304c253803508e238445848de705462c4420684ef1cc50096005801301ba2c0c0708b1501822c5c1e7814900c5004e0058b0b012a2c1c12980131622121458b80250c5a43ec58d80b71c8a2c5205bc00b01820294051800514b6037c581814900c640f402d824b160a00d41dd86c4804b2c5c05b83cf004a2c5205bc0131622121c58c8b1716160254583800b0182196c3748025162a103c281843c804b1c0c0098b11090e2c6458b8b0b012a2c1c14e800b0182037c58181b90a0a0e9c58984e909ce10741ea84ad163a0e7c2cd8d5e80272c2c04a8b07053a094c012862d0da636c471c80b702ba08e400983ae816f009431686d31c722c2c04a8b07053a002c1298db1000a2c54071840d0756004c11b82ef1dbd0096002800d026a2c2c04a8b0700160294051800514b60bbc0128b1909062c5c1e5866b160a08ac6a28bb0804b0a74129800b083200940dc8b0317d243641318bad000e0d243464025801603040e9815d162a0f1c0124095800a003486b8134804b39ec000826280172c3c00580d5047a2c42005c025161201cc0058b1501aa2c440298095001a02dc05f82b71be502de04a80d51622002c58a842f1be500960058b15025203545888095016e2c1c14e8253019a01ac6968de10a720ddc0128ca91be5009604a80b7160e0f0432d400b825203545888053012a02dc583829d04a603340068421001600943a380bf056e2c2412682651a59093606a824d1621099629c8d3080170354588824d00162c4c0368265050e2c3a132c095016e2c1c14e80cd00162c4c0368129163a0354588842104a625bc1328b1b0a72092c58b42878252025405b8b07053a094c0668005001a371c17782f121f9099658e85ad01290936587823d83820714865400b963a04a406a8b11012a02dc583829d04a60334587800b073e0f041ec8b1b06a20e9424381c51631002e29c80b701aa2c4404a8b0f02522c1c14e80cd00162bfc243860684570014006813505f62c32094c095016e2c1c14e80cd04a604a4096c351161d04a606a8b1100a6025405b8b0704a600140068a5b026a0bbc2428487162e2c64207841d082a2c5458e8b13004a04b41bf8dcf07a60adc5848e8b1b6218b475380351f7a383c69840d581aa027409440d5816e2c1c06a8b1502ba025414e8253019a38e42914205883e0eb20aec543040904a6094804f0456104c0ae8b128457035458a8095016e2c1c14e8253019a074c12682058a82009458e415d81aa2c540068dcf1c72035458a8095016e2c1c14e8253019a3a5458e8025056e15045848d270d1a36c436e862d075e001c753412981aa2c5404a80b7160e2bfc094853902ba2c7401283cd161e094c178823d0d1236c46a6862d1002000c753415d812a02dc583829d019a0572094c095016e2c1c14e80cd02522c740aec41b049904a606a8b15012a02dc583829d04a603340128541079a1ccc58986171612349c6d8862d17e2018a06ac3a1012a02dc583829d04a6033400680d50c9e0f1c2068b1d02522c2403982b7017e013c57f83830e6a39ea094cb0f016e2c1c103806b081a0f1c04a829d04a6033473d840d078e025405b8b07053a094c09482370d1a36c43168ea7000e0d22094c1c1054d02de04a80b705722c7487180b7012a04a415c8b1d0b5a0f6c58d41558076096402f862d1bfa2e62094c0b705722c7404a90d114b604a458885530bde0e041bd8e531619) (ReplayFast.packedGroup 6 0x178209fc5d9067e0b6c10482eb19e61a8c35586a50d5a37c439586c71ee209541ad813f0ace0c7a088c5f50221084e10982288daf046c82e81168d8b3eec08b465182a6043432846c182a63e2c70346b9809a379a34fc069095e1054750469b81a20b1c34f81e48d2f117c3eb854b09191a362058cda8d1705fc338866d0d4e1bec76046898a961172343ccf10e7119e670381d71add0c8619f83208cd719ac61a85ad18ad19ae2db85ab18711976162843b07c9196e2fc8659a1f20c2232bc5f5133519467ef83828c9f043441a464d83ba075c47946498c9223bc08488328c93043408288808c3b119c27c861c8c63417c246462385520a9464243f587ea281c48a81d71165188641b88f703ba240230ecabb034e122a30bc9031356289c7968a1c8c2b265c4f389ef11ea3cb44fa45ef8b92173c692431f86420c7c71286591a4d166627e8bea8b2f03ec0b844e78366139a0cec2e1033916561998bfa8b070ce47aa4569836a215a2b0c06b20c50e8e0e583a282af06f40ab442f87a210ba1c0c0e107010e7e309839e8aaf156488445438a5a31d22a0c0c3206914fe01b90528a7705dc806453180a24042132c60b04c908be0cb822e8463061c1184173839a05ca295c0db210904ee073813a84fb032c13e428b88ce0a2a171c21505c5148e0de862289f7033429544f3829239da277c2df1e9113ae1ea8eda89d3035c6e4404980921b12273c0c52169112e20f891c885f00ec12e90da884f04540898e0a87eb0fd40ec81dd11f90fd6790889087db128c22b8d7e87cb076c6cf43d989b62a0a1dbc2d50bd50ed627c8f1c875f137c19c8b4c875b068c24643a783ba3e621d2c4d701410e8626c8d70873f13648494383821a05fa1c0c42508a90df6180813482c30a2c1f680bf09f605821bdc59b063909fe296853104fd0d4e14b8291066638121a8c0dd03f90d2624680ed1f510d1e2cd8e9c862330a409e8bd685ab117c5a1804b07320df41bb8489091a07446ee87d68497092c65142cd859a25da169c4f919450b3624b885e855713e42338b34854f10341664287836a0782140ce0305da041408488ee84fb050c6cd426589e61694300424d8916122409883b4849718341b7836d17ca180a0a8c42902a109160258f19073508fe0548c32847b184c3ec4237883214141d5909b094d08d68058df7182507ee05180ad03f508c607781c702d908be06b808f8086023a115c5691c3d088e018827904fa0adc6f641d383a609641288c2683a7307c1298c1c835309cc1998294833b3cbc3f480f5189a0c22094c129149505ae0eb81050d9104a60948ba082d30cec0d4412982520d3c527415d85220a5c2fd83331d76101a0a8c37907e904b669f83268253175c2cd834f14990496017801f022d038e083810911bd035603a805105723cc205bc0750852303204fc1cf1b11026e16e8fd4812b2ea40a0814716bd024e150822280c314b42bd40578a660dea012c2730b25004e08d878c801f05f4830400d86720dc2005c5f31f9d00260698346800b001416a80091606001404f800b01460034587829f22262c2c58a865d001d0026002800b01ba2c2c14f8b0e800b004c00580c1000a00940048be9012a04b4583402581362c2c1298025160d0026002809b0016038c02b8b1316060184588801315fe02a40048b07012618b43298db1016e112c0b48151163902de1cf853921e61c5a02bc01315fe105c20a805681272c0c0048b0700262bfc09e809b0016038c585800500c22c44060805b000634c429c80931fd90026004800b0152434c0098aff027a026c585800b018240f431a86a11cda2c3a012c09b16160014012907e81370024002801315fe002c07080dd162a2c0c04a813d160e2c3c1788b17069e142443a4009800a0184588809d00262bfc00580c105de0024583809b0822102c58e8b1306fe02dc06e8b03027a285434540b7800a0bbc0048b07013a004c57f800b01822c2c1298bf10d15026e0098aff00162c545f480e116061c54585400985de02740098aff001603040048b05012a2c545f480e116062c2c09e8cd5207902560308b11081e104458c8b1d0ab21b02004c00b015201845888c0f16360834123800916161564328406180262bfc005840d0836106458a8be900af2c7404d8b18804b083400580a9048e0024585825f1636303c2a880571621002600580a9001a03843888b15163a10342ac8b10800b004c57f800b018202ac58781c1000a2c2c07080dd162a2c0c09e8009160e0bc468a82570e0e2c6c04a8b04801300145858009161e003e38d8b050076002c0098aff01ba2c0c09e80e1162a0704060902d161243bc6fa8060800b0024002825904a602dc582820d160d001600580c100262bfc58781c1004a37846fc8dcb000a2c1c1788125001e2002002c009000a00ec582820d001602a412240058012004c57f8b0f0382002c06080250dbe18b40548005001a36e487f8b0317d239fc06a8b04804b002c052800500d601b45848b13004a2c14107901a824b0bc411b40b7801602a41298245160d0096004801315fe2c3c12c8025160e0bc43bf4025a23e00260098aff161e070400580c1014a00141778025160e04a4035806d00122c24589821520362c1405b8b1517d203845818b0b027a049205bc00500d62c2410a806d1626))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c70386a90ce635f40ec888d0e962d0c271905f0d2e049402580f116aa00ca126c359041206140a980fd022209341dec3a71fbe3b321d3ce070d5219cc7938d7c849b082407e81110bf604040868b43147e17ec0808b4301fa0824082810d0bea36140ed8893049a213a0c2c20902220ccc19b85f5030a277c4f78d8503b62784126893c8643417c245418586660cdc4ef8111066627bc2fa82091b0a0cec19985fb03b624f463186cd0e0227844f98493087614b44f3850f0fae417c270885c81fb0ccc4cb83590412054c2fa8d850222195c19d8333066e17ec2fc83a7135226740ed8321131203f40fc8869077a125c27189a708be2d0c0c28630877b054c5ff43a7866e269408889b9066e0ccc19d8657022208242fa8d8506b20e9c4dc84a110e10e9e32e81531262076c190892701fa07e45ff4321867e1acc19043598cae0cdc50182090222195c19989b706b2292c08285f5074e128402c893b1c0e1a9438d43a78bea361450d43598cae22b2104c65706762444088833b122617d419d81290412361448c4209866e0cec09488fb04122414422833b03ba128412688c884130cec3b785f5066e04a447d8209077a0e9c25a88ff1076128446088ff06b220ea25ac5f5067617ec2fc845f168618c427181250096152c85d8fc2874f16641d387090e150e9e2cc8471074e12d427086ef0e723d3c4864599892e124c41b44b5874e138438d8f4f10850e9e1d3850b087620da1dec8e31b0a235c41788bb09420d660ee824d858a10ec6cf420986760444489833b025224642fa8337067623ec6c284e30aca231419d833311ea239c19f833b12060b1421d8d1b06b20984365891720e618942dc418580961b141de868882e31764679413f86ee16641df4129827e05c40c282d90c4e195c2fa8e070d461bec1268209096a33cc2dd812902a63dea25ac571027d082670386ab0e560822126c1710c4e061470386ab0e5604fc088833b049a12d42f284a5107d09360b88627030a381c355872b027e082624f8f58827f05c40c286270222195c19d83370bf617d410485bd1c0e1aa4380813f0c2a19243108b4310120e341c8845f11ca1ddc08b8839005a128c0ee90010499188670386a90e021814270864d0c421432326c4a3106d192670386a90e0219cc2fa81db1f1e192430284e10a1a128c44a4649871a28b230ac1710c4e06142de8e070d5219cc1048657067619247c786148c93189c0b8820906763b0c485413f9c0e1aac395813f1a3d18562fa8ec31c0e1aa4380890903b6178e32486c88b7b08240b88627066e3b0c4fb89ff071a0cdc4fd457788b63dea104c171030a189c0888657067617d44898a1d1496054c70386a30df6181427084b308b628fc1c68a2e830b0ccc08889ef0666082419d81110bba18520bfc87b029707640a5817f030a1444067803b199e2d82104c3370666277c199833b022205c431385f5041215dc24f88eb071a23b22bbc5770c9a20ca2d9c38d146915de2d982eb0aee1aa22d9c5bd0bc615dc394420982e2189c0ed82090b660d7471386c70b7a33fa2d9c5b303b6179439487010e21082619984a3093e21f41c6887e82e305c40888657066e189c19985f504122194436886f10ce054c0ed8ecd0cea19cc38986cd06ba192636d8604841305c408883330bea08244ca84a30c921c347bc8d7e8c930ccc0888209132a128c19d8337131a193432b89930c4e1c9432f86f10bc6052c3a186490bae048c4c88769133108260b881110cae0cdc31385f50cb6268c4da81d702a635f4338866d0ce61c9437d86cd06ba181427082088cb705c431384a303b2165c32b833713421c540b883e58b6216cc1f2459783b2128c6be86710cea1c9438985e50b6214420b8c1110676237c0b8849f092a235c46d838d11b105c619d811111be0cdc46a85dd03f220bc0ee870681fb05c407e802f0b2d189e393833b0222189c37180e3066e267c43581dd0946196a393c33b0222189c37180e30bba0cdc439872710ce20bc0ed8b4f0e291c9e31385dd0676044437180e310e60cdc08388d503ba196e32d871481c726c4071886e8cb7189c5a745978b2e05bc78680bb039e216432d83be8e333ef401985350fad189e313833b066e3bec38c86e382021b8a38cc33713fe189e38c81010bf62d0c086894d0cae044408086270bf62d0c38c810d147e042c51d81db0bea054c1ad83410686181427081818302318a2b7c5d70ade178238cc33b0bf604045a1890b0e32044419d89128e371c2c0ee90048e330cec46281090cae0cec41e85731ea51c562f287290e0217d480245778e02401225ac5771185082625985bb041106060ed86c70d9a19bc37e8701030212d4287868d81921a321adcff706b51c462da85108e131bbc6df4707862e30f2371c5fb1685189e08085fb1686189a324c333067604444ca88d3131e076c21d85711dc1189e32485fb066e0ccc19d82db0cae04442fa8627132a234c4c9899108b611cc377870b063d189e199833b0c92195c371810d11e2116c45e85730c4e1792371c333067617ec19b82db0c920ccc19d88ef022227940ed89390ae63594631464986660cec08085fb16860444371864913211b8e24a88f3021a265236dc4e10b6a143a18fcf791e950b6e08088e9131a04345a189da84ab2d0c4ff42098b66) (ReplayFast.packedGroup 6 0x374769401397da1d34009401785ae0404679401380261e643bd873b10123fc400b87890f16008478940238672184c0f88370804317643be401780a601440278f5c8027005c0108bed00262064189880919de3fc401187c10f921f3409f876709be1f12011cbed00420c4c7f88cef1012004c40c80230fca204425180950ee6137c3ff40958f061efc2eb85651fde203a011c49702123b0c3f98687102d008604a801797da004c40c88090e821d543b084951e561cdc26f8750802720242dc802300a2013c0108017002604643b98ce319ca0c242cc85c906cd004e2dc8bed016602940fb8021002e0464028804f06261dcc0098b5f172a0bc45d245b98046183419c875b0bf91666028859904a209645c9459980a22e141298b8889ab2e4c1288b8881431354050402399ca008a05acbe11745008e011878f04a633e42cc402380461d743c780b500a230b46338e1517a5008e3ae878f016a008c6728e150b32094c12c8bcc8ac7051c0a08b5c80471d7401185b90bce158a2dcccf90eba1e3c028814903a516663ae878f00a216640a08c7304a2323a2ccc051009e2f3c1288bd48aef10341d54563809e216a0b8c2d702e1143e19d808b052d0bc6028804f05e20c1c3a24095809e008400b8809023a025225ac52d0b36158a259c04b1f1111de139832a88eb1744192904488e70cc47b4824a877b0ef43a4446d80e23b5a1decb2b02fa05dc590438381c60a5a1adc06700da2c9a1acc40b087a190c03e434382ea3ad21a0c46f08da00ca197c4050c890c86012842b14e90c7e022822885db14ec7d5811085b714d4138858e850305047374255866609cc149412d825a0cba126c0731d1906060348c8c82ff0f1c71e4173814e02ec22a41538baa3c420a5c467091504a63018be50c09042e08581a4822300e4065814300b5042e664817280d701ac14d8de081fb0b344ba40f19d6e3a1c80740e381e20cec0948919022204a432b80f102fe038c199810b13e217ec0a58359020203f20a5ca5102a617d4238810d1fca1a8c35486fb0ce60932085c1290cae03c40bf80e30666076c08581810296322c4aa418181c605fc199818102a604a4078810b021a17d412a86ef0e160c7c24b888a84ab116c23b418181c6042c0bf81db0252195c07883330bea0e0c338866d0d4e1bec2bb814b9fca27b2085c12901e20ccc08589f501e205fc094865701c6052c4aa88af02d70b140b5414b81c605fc0a981db0bf617d430284e112ce1a2a085c17f03b604a432b80f101c60ccc2fa8a3d13d2253c0a9835b06860d040c040f182fe038c078811106760ccc19b85fb0bea095416d82ed0642052c14088810bea0cdc199833b0cae044407880e302fe17ec12a82db05da0c840a5828103b6054c1ad8343068207e408d884f20ca18140b784e102162d9a0c0c60509c21a2c085c10b03010a060ed8651110a052e0ed8105074e07e408d8b7b061a0bbc4f38f81092e1bd437786610cea1aac385814b05010e9e08283a686430cec071817f0bea17ec078825505b6044419b81f9023621040ee890b092e04245c142ed82fe0b6c32b8111067617d42fd80f104aa038c19b8321121207e408d883d03ba042417643218bea17ec19d80f104aa195c51d82db02fe195c088833b01e2038c19b810d03b617d42fd825503f2046c176cb83092e22b216dc65702220cec2fa85fb066603c412a817f01c60b6c4f58951121e28e47f286a50d8e22ac0eb8c6285b717d42fd825513de244c0a982db05da041445142ed8cf2228a0bfc0e301e204a4088865706760ccc19b85fb0bea05fc4ee8a0111f2282412a89fd05b73f94086845b1f3d05fe32b833714060cdc0948a0d02fe17d42fd833b01e2095419b89fe82ff0cdc19d80e3066605fc4ef88fb02a619447f285051f461a8a0bfc3370676038c2fd833302fe3bec343417f85b61ce437a86ef0cc21c2c43d8f9106421bd433a86ab1df6381c176817f11d10c867c0864f0e71061665a873881c703c4088865706760ccc19b85fb0bea061412a80e3133e268446a89a3131a219c09fc1d90641038e2fa85fb06660cec078818504aa044432b833701c604fa12ac25509c5038e0718931125e24a4496884710560c8624b847481c717ec2fa82c5132e0c8416281d706ba1b1c33780e284ab117c5a1863104aa04941eb8fc681c7075c07189b70fce3e3a071c9b501c635f2190c86510de21b40ed815306ba1b1c33786fd1f1e04045a1857710d504fe0c285f509c60cec45d833b0222237c41781dd058a0d7436386ef067620bc088865711ba237c07885fb0bea0c8446d845f0c620f5c09f432188b6125c239425588be0c820c2c129137d03c607881848413073c0b741858bea180c2cd89bc81e30cdc09480f1030a17d4301859b141d06160788129066627d40c281110252195c078820904aa0d621d3cfdf1f1d0d661d38a5084ab076c70386a90e0217d42f1424d9d9a294445a8f7a830b04a407882090bea043437186030b36292207ecb43148503c62fd833706760444104835901fa06142fa80f1049a09540808b43021a0d1c522425582a60ef2126c15304aa381c35186a90df619cc6be8a0509c6141460084b308b227fc3188e191d3903c60c280fd04120d64088833b066e17ec2fa824d01e20956080810d04a903c65028d850fea)) (q (ReplayFast.packedGroup 6 0x33c02e40178142005c43c84a5093a271c4e7838d1395005e050801707ea229c24a834f11650fd62ec86f1002e178439186a5014211941fa875688cb22cc24f889b071a22821facf3f1379005e00b80a109460d3c2ec86f10bc21c8c35287691229005e05084a3093a005c1a78a40802f1764378845f09ba11fc00b89bc8143275c45b846501421bc42ec85df0e461a943ad40a188ca1acc07186f10bb2177c39586cf0e461a944de876d0ed6231c48685d518c602841fa46b388ca1bc42ec85df0e461a943b488fc88cb26144de8a0b0de217642ef872b0d9e1c8c35286b31e2a28ac2ee86f10bb2177c50587230d4a1cac36783150f0e11943be47878de217642ef8a0b0e461a9439586cf0d6625223becf350ed6088408084dd06760d1c3c681d506ba0af4636902d051d1dee14a8f1b052d1dde321879c8d1713fc3454773847e16f23b7c081017d1d6e3ad89bc8ed31db44de475d8eba3ca47678a048c9f02f4327476787821d9a3b0c0d30ec1078e06981e2854f032c15343a18c260e820a5c33302950e8e06f83a286b701a41ad4649a1661922327c0b10c9d119e05c8d7282b306fc0ac416188ce0582068c0d121e100260dc8008825f0944097476787a2423a3b0c40d1dfd078e0dc81e28ce33b14338465b9ed2196a3aec8fb10820774489475b90c223423aac04b07391d461dc845f1f5111a601783bb08d11d3624f8f2481230a24048474b83b214423a4ce8f206d1d160e886048e8717642eb89d48e832cbc5918b2d17f11c46466871088d311a47d4473b8662196a39cc52b052d1cde18984728347073c0d143cd87a20f3467347358b420fba123cc4d048d1cce32b81f3066e0dc2397c1d106111c9e27c84cf0f791c962358fda84d313e413443418682130a123c24705620a3a38ec0a9017a114a38ccfdb022d1c5609883088a4705ec29147139ada03ca388c8b1092a2292313c3890c4d0dbe0f3836e85ff173c17f84908e1b038c14a41d7820a075c5bd431f851e0c7c1494709994610c430f470788620acc05f46ff886219ca2d3c5a70b4a02fa37ac6f50de10c1607683048deb1774715856512b60ee483546f18ae62572371c3331fa1167e234861488cb3cfc3ab41ab8116137c0d5439f873e022c232459d8b3a167c05f46db8526351418f46cb85ba07440e78fc106111b1678683088d4f0cc4651861f20da1fa21f2c5d51fe509be7ca8602809f09bc02785d5142225c41ecc4db1aad09be4fb83e5009e18241ec826f0d890f961a783e5144e3c8c50e43e5869e09bc48186a707ca28721ecc5d514220f644b846c593c227dc4818899135605ac4a146a7944e27dc4818a1d0bca076c3948edd0e5507d605580bb03e909be02785d509ba09bc3068d668d2f057c32b468b89fa02fa232c4dd168a11fc232805088c70ce426e85d51ed9014602881ac873f13745a2847f08ca118c1cc868b008e0142137c04f073e09bc19a85d5069e26147b3869708be344c1c981130716029431085d08d2f261402784dd0baa2d0c34b8113022a0b7465e868884df0e7c19a804f09ba0d3c7b386a71a1a2e040b1826f0d8a2d0c08a838b00651b161cf833505ba013c7b384dd0baa2d0c16a8303022a32f480c46a7873e0d3c02783351ece1a9c04584dd0baa2d0c22f8113022a0d241bb8617215d1ace79a876b0442040429046a7809e1a5e26e845f168604546d98348876f13741db46939f660e621cfc39f0c12013c25e8970873f38ac1cf468b89660e621cfc34f143a289c791839e8a432dbc79b850e873f278451389f7143a22644d585e503ba0b643958f050d9e08841ae8a1112e20af4287438586760e121bdceaf051d0d1e0cd9028809f0dec02783471449013e027837b86f6285a0d1c1a302da0b94323424d873e093427a857e849b1364290401380260932236c01308d90d06009834088e7004c239468980261c62024c013009104a60098128884f004c213416180260582125c013049502de00980b68d0f004c70546798026373a33ac013203503e600980f88ce7004c7ce467180263daa336c0131f85198600990328cbf004c838465d80263f8a32dc0131edd195e0098fe88ca3004c6e6464f8026405a326c01317c91926009901c8517004c145464380262f2a318c0131f09189e0098d1c8883004c220462580263ef221fc013087d18860098f648c2f004c7a846158026383a2fac0131d09178e0098c108b7b004c38e41e9802607a22dcc0130d25100e00984028aff004c74b40bf802602fa28fc0131a4500ce009803286f70dec1a7861686f70d3c1bd8adb066a289c28f8a1d1436116c2bf4599814a29d22bfc971144a2c7c1398d1f17022712290c0130c1614821bdca1106f60aac512451f9daa2872230ce050c050dee50b897108c20dec30485d314220cdc69583a513c2286c4818a1d027e2262230ca1706f628444f089711436174c3048d2b13ee26ac481889903ae19421bdca1706f628921c2c08b05290dee50d8a27070a288c2cd84611c560dec1ef845b0a3e13842588f030dfd147e2cd8606870b289c2b38a271436147c76a83848a3f175c6dd85de88c33b545d08a1c870b0d3c50e42f1866611da0a5c2731e8a009208cc0a50ba102ce2678461070a0296009851e812b13e40a540538b363ff2028cfd7035d013e2bf8cfa8043) (ReplayFast.packedGroup 6 0x42e418c835505de39f41b38369049e329c6488c2f06c61af435d8df51bd6397c59e84bb042e0444435818f1739093e37a82ef0696335c621824f10e6416c6d88b470c5a085c088886b031e2eba1a5c0f50dea0bbc15484bf069607140db8c5b186e120c127811920d2127462c44bf844e0bbc35e8df90976351a1a6c1930dea0cc416e90670fb60bbc56f8ab305520d3435e8df90fd6351a1a6c6f515be0c641aa82ef0699064e848830b130d06362fb9091031a4264353418d897e42448338f2f03260cc40c681950bee0b743ed8646897f0cc479790910be61bbc2fb82dd217205b4133801b005e12fc0ce46ef9caa3baa175c109092e1c6c35286ef05d5170608281d91fc10bae17585c11e7120ae415896c9003173440046318c6204d233ac5d11a8a03ec33a48758196018a439c29d049e351a437c0ed197a0122436c20320b6093c844486b919e07644be4851809a011c3bd42558c1a0954422449d90a2128c24e894a90a3213c24a885090d3120c6a2448189023512433c0451696144a432ced11765218e32986d3083224fc6b44861828e341c0a08b5890b7216c5b24857858a25aa42ac26d052902f605e8e648fd306bc3f481ac909b0d4405c8e14852340b473482908f13006c3c448499f063a720ebc9f9120a22740eb89ac860b049408b86250609211e2188e9e9087325420c8c9c9077312c149482b858a2492335c66b18aa31742d78c3680430a540108296901f134478f47e9838e0d423dec5d30c1234aa399c2e11de51c9602680328dff26940ee88708d3f0cdc125466d85c23f62248c13303963d6c24846618722189a2f6c4dd09650dbe19c836e8ae33ba41cc44c7843a1ef2224c2dd111109fe13f8ecb0abd10ae138838487b3388429f424d89be0cd41ec8f3304990f660b384c6874f0ce4125433f89be31fc19c860d1aae1724194808b16de411c077833f06e10ca630683390652112465186ff0c050cfe3028603039e0acc2bf8d890982101a199c269009109562158254849b0fac7874023849a008a134c0311dd906a6113809a81130ccc13981a901120f7432d41ef8baa0f620a5c3eb0295076e51a89af03b6241c1a78a2f013627ec7968a2904d228b44d7890712e6203c4f183a7113d076e04d81db0aca005c2ee8d5b0ae214b42cd8f7d009d076e04d89fb120e0d3c51789c9002e076c0f7833f13c6203c4b9458394521f0c44f433d81c60cf225fc52d0cd90fa610d846087cb00bc392415584a605521eec53307d10e7e0518732837f0cec1cf417f837e1a7a0aac40d02fd02c60668154813717b405886f50fd2026c1ee82cb0c3e0acc2ee86610672328c2cd868b005201bc3bd43dd8c3e042e2cd89848137187c05882b30e121bd43f483390136042c32f81e70b7a32b2085c2cb0c3e0acc65190b70d15026e2f680b10c3e17742be82b30c1a1bd43f48ca306720b4472a81ed01c2036416983dd01360f942c1409b835e069408585f7013612fc400cdd30611160e78c875487bb328c19c82dd0fb60c24231848707ba0e52058c61f0162166c51a40b18dea1fa430685830c3e00340f385dd0afa02c43ff8a348bdb17b451a424d8592067c12645ed92e6177437a87e90c1a20ec16588430c3e166c2f690650ffd1fa61a78ca309c22004517426b8e12328c19b90911ab21fa4365865704d620ac14b48458b2a1812421cddb035201bc21546978f862912190c02506420fba215c273029642c4371842b0d2d20f62b9892490770ce4189836c8fd72a7c1288ab28c3b0cd45c043418c860d021acc0c906b109a6267861d09f209a47a187eb0c0d147e26e861303e2067c28f48398c1a09ba41bc24f1d7919863848f2f02be1984239459f89ba006c08a80508777167c01985cf0776124238cc45f168641a4092871890673dd418146a78d4e3cba417c10d1f3e3fe2415c60d06e2354c83785bc8d370a7c1ab869a901f42ac02381a88d8b1b14665427584ea1cea3edcc4d064d13367af8326898b13342624779972e09445c546478016203c3e48646816302b405180af01621f6c3bc48218a96346240cc0a501462fda3e4c7c90611205e039806f014602bc643477989761de2408c71d0c51203e00586029013099c786848a9003241c1f6889e8a3b351428e47ff8b46168405f4091808a0242294c60d1fcd147e28f8528898f0fac2688681098e172c2ff8d0e8ffb295448c81db14191fd62cd8ba08fe711046a147f18a660e6239ac7350b251f96523849714a91f661d486048f9b3b4465e85368f93120c30247c582de073c30247c18b421632131c03b04c50a8e15282a31949088e052822300651876267861c8447088c1f447bda1520a3a3d3ca3114251e662d08fa0827f217c4b4897712f625f409f88ce87d30fa42c9478b9cae34223b4c78b09150e6e3b4839a8f2f14b42cfcf010b3e00ca3cac25316b11e3e29687d6893312644bc849b10c51e2e05d8cd88f1300bc1cd4741887625121dec3bd04a21d023c3cc9b02822f5a3becc95078e32623b6c76d04a2094c639476d991e0964633413980960e6a05ac13904a602d209ccb9b02722f6a3b4c3771a111d6e05480b903ed1ace01c803700091a1e06581e4879b0f3467a83c719d5177e06f8452894b0acc2d44465974e1a1c33642af8a1e0e141578d2487eb01cc0378c768143))) (q (q (ReplayFast.packedGroup 6 0x164464a407d98d60cca035c1c90f0d0026208840f1942193464e40018146029c03e8c2903022cdc06881750002050c2ce8b9500860c12000c181166e03646448001193a01f461481b901c23264283871b018201ac6428009050a31b434d8c9280d706e4283840f0ac201ac33e8df503ca0b1443a400983022cdc06c8c890002327403e8c290372038464c8507081e00242e685cf018202a45538475180a324c03483571b4103460c08b3701b232240008c9d00fa30a40dc80e11932103c38d80c1036a19ec33e8df50ac23214068904f00ba318401a8e2c81a300240c08b3701b232240708c9900023274207807d185206e40da867d0ac2321410d80d101ee029c05481430b3a2e5416e804304f2020408b41b583022cdc06c8c890002327403e8c2901c232640f18357192506060008c9d00fa30a40708c990a0e060203ec1b50c7a029c05480ab0b7a01f459b41b5836a2e5405380a9015616f459b871b1bea1504108c147193506d6004804b036a084411441b5814e02a405585bd166e00dc06e871b018231b43ed853e81a3038464c8001193a035c614850701b2322438d80c101562f5c18882870cf619dc6fa886301a232542d7845d0a9e328204ecc9b05021e1a000c0e11932000404e8411081a102c6508c95192e38642438c9b17ae1e1c64f80e1193202ac05480a3036a30a42f186ba836b038464c850901a218b431986530cfa1c5c712810301ca0d0c60240d18e36150443a8b3701b2212a000c0090b9a173c38d80e1193202ac05480a3154e324c0008b3701a230a42f18c89053e326c0da81bd038230145eb8487192a0a042a0862d0da6403c64b867504c50a060a3819b172a0b7403c41b5806e019c004871b0182396c63682111765034664981b700022cdc03380090e36038464c80c1006e326c2848149036a304c31686330ca61b7c33e8623068a139c0818c17180a05d45eb8325034d000638d80e11932030406c80d7191230a41ab81b7193613cc0da800101a106d628481491cea304a004c71b01c232640608c9b07e22cdc06c80d7191230a428481490012304c649863306ae06dc81d400987e22cdc06b8c290012038464c80a3154e000c01c803b172a31842408ca1036a32541538bd7090621ba0dac3f1166e035c61480d91936002438d80c1090e38645eb884b036a0a02240c3f1166e038464c80d9090103460a481b701a212fa1f8c71b18a2028c055800901520fc461485e31936038464c8aa70f0e051c5ca80ed090e120c65e804904c632521f8c0371936002438d80e119321424609862f0c6e37ac361871b01c2326406080a71aaa01ec21e8b950816191a1acc48717ad098e6448c6104c6388472f400981c2326464e80090a06326a004cc9d00122cdc0708c990303103c38d80c1087a1b9c6f5870e8013060464a8c9d0012327464b837501ae30a40dc80d91912038464c840f0e3603041ac8c851b5201aa1acc047192e03640708c9906b238b4131cc6d04c631821acc37501c23264207871b0f0900260708c99081e1c6c060843d01ae30a40708c99081e1c6c37486e51bbe0d64725800886b3036464480ab154e0a8414d8ca1190a162c1fe8b5b07e1060664e8359030105e60bc8c0486b3038464c840f0e360d643748df50e4a322406c80dd166e30a401b8c1319351c9614f8c928303038464c8c9d081e060459b80d706b230a40708c990e36030420d82f486b31c6c0708c99018210f217ac6e90dca37d4004800100b906060708c99193a103c38d80c100ce06045eb81c31a6906060708c99193a103c38d80c1015602a405187251852442c01b8359192e0dfc3bb8181180a331401b871b0182028c636879305e91f6e661862e8f2703d45538485193601240a38b948eef1c6c0708c99018237921acc03701c2326438d83588e4b32740dc806701c23264207871b018234d238dc0e10ddf326435ec3cf1935191e3238c968d7716dc64444818b5e3222070c0e119421204353cc9b0d030f4c1e58c9f1c323252240c48101b6314459b464782ea05e460280ef1b79120606f8c290837052464d407d806e030403e40e181c2322406d8b37006e019c06f8c290902325420d8c9b0796304c31680d1192513b66aa8b9489030f540708c890542036c59b803700ce037c6148aa719360524323848717ae120420b8c9707ee34bc276844c890306d41bb80c1014636e46d28c6d01ca1204392464781be30a464d814901c2322415080db166e019c06080a7193a141420e81b91b463a840ba8179095a2024602459d98520c440a18cd9172912fe33b80cd0a120b140f244bb94f217f219fc33f1aae31fc0f681e70b8a1ffc687446f816e100c3ce4323835a098444141ab9c0e1a8c6f882d906760e142878261057a0c8c364814d03aa06aa1c7c38f006505960b2846f0d0108fe460892d020a213a07fc1f5047e11b465980fe85e31894180416782ce0bc224ec5f3067602048408982887f18344224367887e0e3c3bb43638196368a1a6c7930b390d2e65b825319bd0c662a882b91889093e00e904a847b08f41e383cb18a508f662383cf1891085e0c68984832712bc0ac418d83261bd41989067031a4244185857d044e085c54f8f6c842f419c19882dd0fb60c24797818d03264244113830b20ce15f41a6823d066217f437a82dd0fb6) (ReplayFast.packedGroup 6 0x28c1608c6101223222059c0a1166e065c614818f180a06cc001850100d605d464c80d303c219fc361867b1bea068426c86ef10ea413c63086650146024442583d70b09028e1fe81e2814305d40508c290146326435e81b48147028c6028191014230a40018c9b02ea02ca068c3d5181102ce01b80c3154e01ec289863f193a19f480540a3814230a401b80c3000605d4280806b1dee139a050c03702ea000c0358187180a36d405086ef0e3d0286061850100d614646978c9d1936325c049817f095e325414c8759084207a2008c299017d000e00180b3078201ac1ea8c9500222f5c0508c9700fe403c59b86d90a5635340c7809c8143325464d812102ad004605180d08007028c02580a117ae32640018c9d01660f040358011192a060466e84ad1a9a389460284c101e2325a03cc431017d004664c801119361424614843900f1004664c80b3014603840688bd7002210342058c95192e0f5c03a8c9f00121aea050c0ed02390046070804b014601e464a8011037630140c38ec680f3000c64e81cb00963264059806b00020ddc1eb842d193e1d1c06780bf05323fac60280ef030e01e45e082750065004664d8c9901660f040358d51002218b405040118da6194c1d58011024d038664c8c290096326c05983c102f206640708b3683c7380464b419981a6000404783fd192e102c21e86e90dce37d43708c13000f001c1f04179993230a464d80b3078201ac0ba81b5166e063c60281b31dca19ec6e58179033106d6069806b006e1a0a0bcc1750006327464d8c9900d6063c60281b31dca19f42438cdd1929000e051800317ae03460768fb0800703440ba8c99081e326c28180b3078201ac0e181790ca6078c0938c29000608d2068cc99081e326c281804b0166028c0688c2903fe2f5c0f18179878201ac0bc81b5192a0f5c64f41e3838601ac32987031c4a139460284ad046106d606785030c5a1bdc0318573095505e606781c31aa2218c71d40e1814601ac7638179107d034664c80d3081e326c28180b3078210f40dc80d300d61ba437582f51bea19f42a08063209e1a1c59b82bf18c237a464440c99c1222fa05dc5851c56327a059c0d101763254051806b19360f2c07080c91a9a048464c840d036a033c61480b30dba18dc2a090c1166d02ce05d8c950096028c035900f0756325c0038b4900ba2cdc31780b31bd6301403d8e2502ea07fc5eb41b5881a0f2c3b086e91bbe37d41d5800718250486035840107ee2cdc0498c9681c302ec64a83cb014601ac000839706f2325c049900f166e1b641178645031e19f46148175180a402c0d98c9d1dca113c64c40d181461e22064c63300d60f2c66e85411932100459b40bb8096028c6b540b381de061c85e40a380d6038464c8c9b01660f3c44b80a3192a0ddc23d80e11932326c05980bb17ae0f3c0358001154e14242818c29193a072c7e380c9180a38946a686330a822cdc0cb81f68193012c038818701de185c09040bb9936038464c83cf1936038464c80a3192a02cc0358487193a140c44b40a38166326c0708c9900d600041e181b5017614242818c29193a072c0648d99166e1d3c0fb803702ea028c06841b588be1ac20c0c06b19ba0a9c6a68c291c4a08c460240bb9936038464c83c3016601ac44b40b383020f0464d80e1193211c40358aa7071a0f5c64a81b5022a044c1c48cdd1a9a1a4425385090a0630a464e822f0396061c59b8c050126389464b8bd700ea02ec0598630836b03840c083d7192a0f0464d8c9908e201ac0008cdd0d22129c2848503185232740e581f6833338945eb418181c23dfc15d856b193d02ee1f783f3204202ec3448cd9091d055e000818081c3038400081570303107c229415782ae0f04070800109d6325464d8471192e060464e842308a506061ba806b046e024c614822f166d055e22680e18002038464a84211ead03861c68c9b01b30f2c027409d9c4a3012049c3cb00ff0dd420987850a8101ae000841b185201fc64c8c9b0f0e051c0e48b951b3201ac04981fd061622a422f864f1e11024e20d8c2900fe32643c38c9b028e2e5407686d703322a9c28b406b80fe326420d8c290126146464e84450a02036464487871936051c5ca8d9901da07240358b370186324c1be8fb71f720a7c04e40938002106c614807f193201ac59b87870392326c0a38b9501b232246cc80ed03ee07f40ba818706aa30146498fb702ae193c64285df0cba0e346508be318c231b404940d9883630a43c381c900fe326400080d9088a110c2fa807f1932106c6148519193a14043c38c9b028e2e546cc80ed039201ac59b80c319260df47db8fb90c46027604e84c51a6630140bf8c9681b3106c61487871936051c5ca8d9901da07240358b37018601fc64c800103ee05d40c38c931f6e301432785f50bbe32141c68d2117c63182064c0431c6501fe03f806b883630a40008aa7019208bc0cb8d8b080a01ac3ea407f8f0e106c61481c900fe3364064407f80fe03261088b9480ff19b459b804b01b20384068807100e601d46028c85192e3b2401b80c9086601fc1f1863d1942377c70c8c950efa403a070c037009610cc1bc8377192e32543be8c7b1ab90366025866d193e1d1c37a80d100620ddc64a8d5d1f620f1415d86270716284a068c04b05e1028e1bc8377192e)) (q (ReplayFast.packedGroup 6 0x35dc5e48c04801300f40008c9f0012326403f8bd7011a2cdc0688003172a01ac2a0862d0ca6018a046c401181101fe01e8421193e1d1c0018b950072001c614805b192e01b403580010392121c6598c9d0532105464981c50c0e03e4644884b019a36e2004cc9f007a001c614800917ae0724047400980d6327c1e88003172a00e4067805d0c5a194c6fa84330e8e00f40038c29000235dc71281c3180a3274216800908d900f664a80f100062e54046803d00b6325c64a8007185201ac553807f201e2cdc36e86371f6a033434c8c88811b1df464c80cf00b6325c64a900f0dba18dc0018b9500d63ed201ecc9500b6325c0018b9500d600f464c877d0072033c0ac403d80b6325c64a806b1936024c01e4063a106324a008c0070bd230a2003c0070022326428380d300b6325c20a81b900da000c5ca806b00c637846d1817502ee301405980111932034c02d8c97000e10540dc806d00062e540358377011a33f45eb408d8002004404e8b37008e02347868671034d018e008809d166e011c0318003012e2f5c05080a30167004464c8c9501da016c64b83751bbe00442bb8c9881470ddc72c40a18022027459b804700de001c64c850701a606e4270805b00062e5403580010cf607840f2817502ee0b0c046832f180a3224141828901ea3c341a0821f0985025e14c8011000e326428380d3037201ac0008097191202846e5867b1b2d028600181371729025e0018b9501ce001c0088c990a0e034c0dc806b0586079433d8dcb1ad1018e0508c950782004404e8b37000e326428381b900b6325c0368003172a000464d80a300c6025a050c3c100b6325c1ba80070022326428380d3082a10f43748ddf0aed025e0ba86448023001c0dc8003172a01ac050801117ae04dc6e58d4d0cf618cc05d8299012e077c1aa80b3022102ee003801117ae000c5ca80e700b6325c20a81b900da01ac0658d9c8023028405d8c0500e2073464d80cb00b6325c0038415037201b403580010a0a05e4008836281a30f4c64d40bb8196000c5ca80a100b6325c0038415037201b403584af05da14ec6db8eb31d3619dc14c81df06aa02ce15f86291911028e01c8c131bee040a050c003172a05d40be803d8a562cda003c05b192e000c5ca8c9d1936001c2098417192a32843538039182618b432984870145001e64d803d19421a0401e8ca1192606dc64d8c9d00b6325c0368003172a000401c80cb182602843178633053e188c6f5867d1912004c0598007166e14241418d8f193102ce00184ec807b324c0db8c9b00b6325c0368003172a0ab40598b37007a03140508003172a02cc59b80c519260ab40db8c9b193a016c64b806d0796378464a813b06b102ce64d80b300020f3c1e58c99192a100406840b399260ab40db8c9b00b6325c0368003172a00e406580a19b1a304a04ec003172a05f40ab40918e8e00042db85ab19121c1c65040098172326406780011926070404880090bea43bc6424091993e1aec64c405b80b6048459b405b80062e5402d8c2902fa02440ab8c9d013a0ecc602405b993601ac0508c950796150402d80bb1809016e1ef805b193a130469783df00b6327426080a10396055c0ba826720121232050c3df00b632740e58001016e01d4001837f013a3014260907d0142055c0ba826702da05bc00d80fb04ee1cec07f40a1a0fa072c03a87ff0c3e0e8a04ec003172a05ec07081268123000c5ca803d193601ac06281b902fa141477c405b8186325c64d805b1932140c1e7840f00d6000c5ca80390792017202dc001083e016c1fb845280b70fdc0018b95007201ac048805b0c5a1c0c2808d2f095a1384000844b07aa210c05984e481230004102844b109622fc1ea8091192a2cdc04e80a1180905e60018b95007201ac20f8421192e2ff464a4159a12a01720abcc9b1932000c5ca803d00d62f62093c003172a00f4035871e82430ff400086450006353c023908681db0f0c64d40e18782000435e844b193103260338003172a01ac00080e7038636746bb82990caa11b46f58d55185102ee3178deb00062e540bd8bd0814704dc5eb409d883e140400080a3185211b414c809d01670714649409d80ce030c20c809d1d41028e033841900062e540358001037203140be8da303c20a6433d86791b9607346bb8bd68143000c5ca850102f6000c5ca80e90832056404ec4ad1a5d023e3a380010b6e16ac644823b1941001e0018b9500d607440e581cf17ae30a46028177050d000e0478c9519360f2c0038c99014214ac59b804b00d6150431686330ca61a440018471023e03b4077809d17ad000e64d80030a0201ac253408f8006001c64c83d50c1e02ea003c007166e01ac64d83cf18a1001e64d80a100d60004047852b07fa326464b840b019e0f3c05186e90dce37d4370800700b9028e050852b193200040478c9b0006140406783cf0145018e1fe8c97081601ac1e083d7193e033c05186e90dca37d436f8063053203247d740a181422cdc0cb8c29031e30140d9817500060004059840101a23254280806b0196078433d867d1bea0384630904f01e30f2c64d40e19b1e10045538b25050a219c6448c8510861582059c0a1166e065c614818f180a06cc0348175000614040358c9901a6078433d867f1bea1b0c0598c95081a368c3be8875209e) (ReplayFast.packedGroup 6 0x13c2a5848702fe30ac09a817301ca2eec0908493114903964588a3f13a2292c090810a819f15e41ca40c58c22138c2bc905f09b60c2c308902f0fb102d630884e30af20c2c627846902021f9c689845f073240bc7d4804d0aa6227c3ec803e80f7152c82440418a5a11a4689878f09b641a412780f30c420b9a01fc85b06ca05f2002c03d0042184418584e3008202d40bb838d08be184427183c1189e0c2c2e9835516860f5c1c89015030a12347a68fa903a20fec0138e6701e20d9485383bd0ef200141ad80cf007e233c32b8409018a06dc03d40c584a22dd203dc0c50c9601ec0b690390c71033e5c78b7316d21acc82140b58616056c0cd80b5019e008408d80410ba640ac093822702b239543bc8135005a006c0728fc903020504103814f0e5a3d1c1de414f84a22da2093cc4f061602d4067814f0c22038c1b882cb0592049a0c0cb6b172205b418d888482db2e6c0a48b7482b702d4010811b008200f41e0885b02f2056c628800482b7046c30885d302b609a4022828d080a0e720adc0e30616056c165832f1e3d05061288b86816b0084020830b189e046c1b280b5044e061a05ac0210616313c01e804102360d940c483610782056c7278181000a31440b680b502821e520c0cc4f0ba6035c0c08f1c82b705640ad828e831303c476f4187909205620bdc5890c3d03c60168e6704920562067c021007a0c2c198861109c6174c65180cf076a3a74078817b1bb106160cd83ad091d05ee2e782e502f5033e0718611108a0ed4233826e808300843f38c4f061600f430884e307ae0f6c010818502020f042e9847108be0e345a183911e9a12341fd819b202a033c0208147113d0106020876d06ca429c5948251196e32ac65785911675033e0108c4f0616033c3b68c0306ca09f461240cf989e174c2ee8147007212a434886331f6a304c06080cf0302308a0c2ce670fce117c0bd418186c21452092c12502360efc7e3845f0ed104ee1e7804e824704ec08d402180420ebc09141458eda05140ac417f81ee3c020bec8610ed905e642d885e824718446c283b70729008601083af146500860108539007b18443e5402182fa1eac010830b02f2159442f897712ca08cc0bf86a30d521bcc01e85bf024500f679c8497007905fe185817912ca3c544bb412385ae176c35686ed0c360bdc2a3845902461ac2010c17f0616313c19c8181004228d20c0cf69029d008630890650c3e3e5c010417f8c22174c695417d875e26ba0bdc3d71f5105e622f8fa702ef0f5c09d416f9cce2f8a02ec4d700b905b62b180b482cb16242d4415989aa09641298b8482af0acc74e413b88be0d2205dcd1310c901c605d818903e900a6177807100e601bc60d8ccd16a634140148523178500a667b813b17ea01cc66682fd054601c4510802905de179c65d8c831fa6082c5d5413b80e633340388c1b004e0bbc5b080eb0caa378c6d7813b178634145108f07054a2eac0ba8669190504ee1778071183601bc5a9807302f6288439041378dea1782093c68b1e390486250849b147d041e11f8107021222ea088cb430be617aa010c5a30ce5002e010800a821706143b540bb838e02ea07fce4f0521029e30980a681e3068c10440ed86be1332074c8cd0fc9039e1e08498814f029c1cf40e1821a116c7bc86c081bb2d0c2f984e281a7399c0b640d1a15a015a064c10b0c0502ee0c4877281671ffc2cc40a38c123cf416e87c8814318343ef409d9f963ab204bc2dd0d89024e2fe85c9064d02460f981eb0a52099405f408f8772407c3a8408da0ca19ca035c04301de063c08b40638466000202dc05b12c626bc4de89b300d6018c224814b131636044db406380b626cc4de89af10e2018c080808d136e35e42eb89bb20ce016c4d989af137a018c04689b708b601ac0808b31069e26e437f85110b623c5a046c11b02ca3ec2031c05b132e26bc4de806311c21f9c43882ab136e165c046406380b626bc03587d1137a258c26f833b01162dbc0d681d5038e018c04789a5067e399c028408f8dea1794394872b0e021b3c1ae85b50a2202361a789b880c7022c19d850f070a215406e85f508de1ffc1f386010fe618340fe405b8b060234047805b00c601ac22480890442202c43b87c31399023e34b88b680b701ac047810100b61f9a047c6f50f7d016e2c1808d05b201ac02d822105d21aac39586f50bc9016e5b781d509be0cec3d0807f0a1e1ad415e86c706ba197c02d408d90be1f0c4bb407f89be0cec0458323070901ae1a7871080c722143e189e680b726944ff87c3111d00464c3805b00210176222854480b7217c251803d869e25f2008c82b059e0c5c6684009907a261a003c60d0c320b42001c3f50c49000603580010782000c5ca8039007a0f5464c80cf00ba18dc361805b192e102c1eb8c9f1936001c614843d0a0632740e580908003000464c80cf00b6325c01e80091c32328420b837700062e5401c806b19360f3c02e86370d8610f42818c9d1f8e0c7444d4001807a00042108451154e000401e808d166e108402d8c97001238646508417000e30a40018b9507fe00445eb8487090a327426184550a02145c0318c0503163c32031c0e902f6064a008c001007a023459b842100b6325c0048e191942105c03180111939018e0618003172a00e403581c30192)))) (q (q (q (ReplayFast.packedGroup 6 0x14e4015800300861d5c22f85d50992025c1c980e319621c5430a409781360e64023844d1c561e9c0838cb9190233844368b5080fb00fc0218757005601f426d84dd03f2076c3fe8317187a075c1e98c3e80fb117c021847e80e301c422f80431dd101c600180190baa1f343eb404380060064071845f0baa01c403e801d003e010c3bd8f430a6e196404b407d80e201f204bc0710ff501f60718cb10006117c246848b06ee3f1c22f85d50fae1194213801a80e3038c658800308be1754098804b197a0e64019821d070a00ba01fc5850057038c01585d50c1217f2017c01b022d00ae001801901c6117c2ea85f309b61374267847d09c61f5c65e802f09de361401588510ae100be29b851d003a131a015c54d012d000e00182e105be00ac321802f00de00cc1c5837707120d3c038830b04d2026c2268585007e1e9c71582fb05f234446818d0b18aa2fcc65c80cb00da104c09e8d0080e300ac16f82e1005e01bc019837708be01c424682fb181501c601582df05c200bc0378033069e0e241bb838b062e00fe2268585079a013a017c02b05be0b84017803300320b7407182690ef500be16f802b01c600ba015c2df05ba0064015400385be0b7400c80030057038c4284003869e00ac00184bd03f100ae015869f00060d9416f82dd0032038c22f85d5097a0c7c3ad8d248057000c07180ad005612f47408774805f08a4658402b815e02b401580e30006054c17087571e8200bc28f8116805f0b8422f85d500fa205a001c0e308be00bc309851b09120ddc001402f81c600bc312877506d600fa017c5d50be6355c16f802b005e0b8416e85cd0032038c2ea81f900e202ec0cb80a9017204cc0e585ef060e0eec41d40bb8be607e401782dd0032038c22f838b06ee042c24884e9015307f41a880a9017501c62f982df03f20b7400c80e308be1754038402f85c20b7c0718369007e00bc01940718ef60abc117807106ee042a01fcf6703f500be16f802b06d217cc0fc866107160b5200cc02f05be0b8401f8643005e173416f82e1003200fc071845f0baa16342c98073006611f41bb85fd0bfe122201fc04b00332d1400c802f05ba00fc02885cd072634cc2c6804d1c32076c06e8a36803300fc026803f008e0062030c7350b1d006601f802f01c6215414b801908be0e440278489091a04cc17d857f19d1014600c80e3097a021c2cf804d093a21540b0403f8eae00bc17082df05ba1734071845f00c232c4019838b0712190c1bb858d0b2609b407880cf09ba12f424e828b00a20a0c07281690216079c01f8369069a197417f8c6d045615ec027874119e9042e50c88591ec1039617082dd013e21646c440cf805e0b7c17080e300c232c4019837701e21734321858d07120e2c3ab81db019e07e402787fd01c903c622f8fbf0221033e01782df05c2038c0308cb100660e2c18580ce81cb08f41c08738819f076c51b4061805e0b7c114402f805e033c3ab87d70a6614d43c780e308be3e9c7748b430be603940988bb31962076c019839103f211343e587fd00c208ac07840e5819e117c77487571f4e00bc0fc885b113d00be3eb85351766033c22f8fa701c61754658810b005e0392085c78f07ca0c2c06787570f1e1f5c071845f0baa32c408c83930a6a091c2c0822b020e05ec18f410781361e9c2268c8119722efc67a825106ca214c0a18c5481e31e9c62a40ef80663d9c08b40cf819e038c22f85d500fa32c4025811881cb0e4408c40cf8226006a062c0e308be17541968b3f04e603bc03580490e1900be00d873308d604c42458ea3033a0b4c104401b88d604c424584f1003600b411480c5005e04c480f83d702360e340ed80cf19f61ff2067c131203e0b8401683091af6187a062c02f0262407c1eb83d508d63a8c08d85d50262407c23580c505c200b41848d7b209a1d6c33540c588d604c44008fba805f00bc09c902f0baa04c480f84db0e3211ac1708658817717bc14940b589fe22a468b83b905ba02d47ae83031d46407c12182411f8204b418b827b0652099a05ac2dd09fa13fc45480b51f9a0b744548d170c1a14a46ec89850ce63c3205ac2dd090613fc68b8131025a13f412182411f820bf431d85311e1a11cc1b380b508ca047456a40b58102090400f80b50c0617c42f988330a9a3dfc7c6804b130502d62a88f7f218a20441a940958626092a03dcca30c3e168c345407983ce003202eca710bf900fe0e58078807b25f442f81d9119d0086250805c800b0014010803f0079017621d874a807b251c185861109c601ec689894d012a251c185803d10a624dc16b805d076a255c3a98952812b214c4a3830b0c22138c03d8d13020e36140278095093624dc0858953101e249204ac611128e0c2c271807b1a26253203dc5d30236048c1c6839300f601660928122807f00141d78946804324cc002c005004221c430884e30af201640274021800a008430884e30ba602d44108095007e012c824403f8c22138c22f848d0aa615e46278d13017600fc44f40958c22138c2bc804f00b202d418588a510ee2104417845b012a22b205ac34f0616313c30884e3016a031408d80cf0af2174c07283651dbe1d6c2358e6716da0562072c0f101ca1e241d440e58236066c0278c2b09120394235813502e608f45dd85050a122ef2078c11b0336) (ReplayFast.packedGroup 6 0x38ba00dc01b0c3d0086635865e8037006c01085e91945008601090410f16013a00dc02100360cdc30680411072168400d80690c1a0cdc63f865706e101a6306906480830acc1b840298c1a1924050806b0cb9006e1a789630042006c027856d12ca25f46f7822103b605c408088cf1e5a344c4bb401b8042410437a8ca3069e00a400d806900fe17ec02080910e322582048c03d18b101fe651860d00820dc2034d041035201a400f804f07160e6a034c04f20821c24010807e803706a430f834f07021c240109041009e006c018807e8037187c1a783810e120084820804f00d2006c00f807f877e3422034c473031a0b74076401b8c3e0acc014802105a618343e2826f0446006c3994029869e1bd4820804f0f6e127c01440218042166c034898480432e840104069a1760cdc01082650c1a02441b880930cad0086034804f0bba1834301859b0de21d342f287290e02008439b86f10bca1c8c35289c10fce28d40f7898480d3410402782d30c1a0d54651861f20ce138403f80690f8a025c2ab830907d21d3404a40978c1a0b4c8208069009e01fc65190670a520d5404b4069a0ce328c30680c90d9601a41354097809e1d3427087c504fe025637a82ef1a0a2fd460d8a21199a03ac4f78885054a0fb4718407f80561ca43808ca309c2419c30f86f505de14a416983551e1a121c0e88f2f04fe1d346828c1b1442333401481bd0d1e27bc15285a70d7e142c060843500fd00864708871004226e2049c4f51945023e397860480570d3c0478003026e175c049897f012600ac047800320ce2602049c02b011e000c37a85e5093e013c1c681a88057023c001802a811f0d3c37a87110bc900fe01f8e5a80ff00fc74d4071839e3c72036c005061901ae83780a080d3034c797406782ba076a032cca305961a2a024c049087d01860288a5280b301fc315852080a326dc0288059147622b430482eb069e292a02cc00514050146005897a80930ce4306825504e6181437180810656073c3ff40418eb6100a01fc03f00921c8c09b85d7103e1bd42f2882300821fd43da84a30e79010601f80490e46010409b85d7103e208c00187f5007e012439186f500a21792020c03f00b2012439185d90bc2159c40f80411046014c3dc40598efe00fc02487230ade207c020882300a6415c3cf404180921c8c01f80410fa6176426587808083012439186af104600fc02087dd0bb20bcc2f0822d0aca150c2b3881e80930124020803f06aa00aa024c00b101a016437e806900da12dc03088151046052c35a804880c301b403486fd096e1ad4337882300ce200c3e38e9303061f8c0b3877080b31eb43d4879b00da01a437e84b70f621ad4337882300ce3a4c0c187a3049a1d8a028c81b092a2032020c03f00820144265879080a300fc3fb85d7103e014483389bc80a300fc2eb881f0bb21fdc028861f0b361f82028c051007e175c40f80410fee1bd42f2805900c200fc2ee80650c1a328c1a780c9000602d2030c7f70fde016601f85d720ce207a028ce930d6e1be42dd80510fee01a403688151946138425c405185a61fda024c7cf1d261fb2020c7230d6a1fdc3dc860d066e019441187cf1d261fb412a8273108a42c40ca8092807f209c01f834f0f7201c4304881b0fee1f3c40682eb0ebd00fe0028826806715447d6402b8bba004200cca7714de16bc53d401789a2355a005c0270006038c2ea834f002e002c068803f09ba118c0158019033600cc3f4805101160a0c3f88b390e4e0182019c01901c600fc1a784dd002e118c7b185d50006002c068845f022a044c03580ef009209c4386401981c600fc1a784dd002e118c7b185d50006002c068845f0bda14bc019811301de01242158018806713741a7808e8057038c01f834f09ba005c2318f630baa000c00580d1008201642f6852f005600cc089808f868e28648114059802e00fc23185d50006002c068834f01c6016408a811300d6010c0774059808200fc00b85d50006002c01380510d25010601f85d508be143c1c98ee2807f005c02c878f007e000c01380710baa002c06880e3011e1dd42cd82db006603ec2978095063a010469940958b0a41aa02cc00b002e00fc001802700b1023e01f80030016005c013808f00b31754068845f00b215c2047c2bd007e015c2ea8003002e002c0688071069e166c59c8c650f1e14b416d8261050600cc0bf80fb01e60c540fc878d0eca221441a8d1b106100fe1c98071007e28da02bc0e318fa01c400180948017005c005860d08c62112005c01704e6038c0058089004b0f74026865a8017005c13980e30656005c0478adb0016173401283208017023c0b1801701c60d3c26e8f63097a117c2ea805702320314043804d0015023e00b8273004e038c22f88450be611fc1938f410b9a00961bc802480fb1b6c147407198160014001830c802f000c00b80051009005e52c8003002e038c3068153100e000c0718a59012a005a01fc04d03b5009e00185d5071a0e4401f8751011e00b401380f70f2e28d2021ce35052d00fe01f838d0006117c51b89af1ab6272444f8171020204147d38906807f000c22f800517de17cc5a1834907ae3e6a015c031003314d413880608007000c026845f0baa3b8c001c0190b6601f4038800308be175401585550c3d00ae038803f00fa)) (q (ReplayFast.packedGroup 6 0xf542ea8a9700d200e403f40698ba601a427d40758082003c00685d315822a5412e803b00d2149a01bc0470082003c02e83d5078200342008075006e2b0454a825d0a7900de03a825f00f22a5c52e803709ed01e601d80430c5a18bc3688deb1cbe298c2098694808f01741e08041001a011c1fb840115322b0c03c8a64808f0104007805d07aa00a403983c10e8e159400685d500f6036c83c90bf008e05d45708a9915860e7401d804306e618b431986d30cfa0fe4579842508a602fc28081e90362040c546407b8082003c02e83d5005201cc1e0807b0082076c00685f9052e01aa03dc075001a05d402c8a991586299412d84371c423ac202cc5f70bf217541bc80590eaa12cc32881ae80e715942e282b90ab641da02ec05d001d01b683b800e8053003c2b285c50ba600a2021c259200500fe54f800d1592397c534400f8082020c00783db153d003e04183c1008601b429c800d0076003c5608ae915b20964066829f00be18b431a8db10d42422c555855115d602c403d8ab915ce01cc15a84031cda2a2a007c03b00da010c0418085078214e400685c507b62b2456f855f197e0964066829f001e0ae402f803f01be18b457d86d3016e40dc578403f838a00fa042c3db15f1020e2e980830b0a2be2041c041009e00342fc85d30baa0e54200829701cd010e02185d32139010e57c85f70bf217c4021804b212e12ea01fc3cb083200fa040c00d019a01d4117909714dd01b62f8806d0c0901ee0e2841d007d01e612c83d91cbd01d600680cd0186297a036c5c50be201b40398075015e164c137406d8ba634c403683db0af501b6020800d15922a7c56f8ae9019a096401d800f0bd2100c28c83c10e3a017c200862f20b229a2007c03b001a2b2412c829f0bee17e42f885d5152206dc036841315e242fc1bc83f714d21d5400784ba80db003456480cd007e0f2c57c40698a7215aa032c31f044d01762e98e2a80b317541bc83f70739010e2ea83d51ad50106026800d0bf21754113826904520e7420080428053157c2b5400d80d2010403285c9001a0c041b2805d026204cc1778355005214e42e285d30baa171c0368489108e16141e0807900b2425c03d807f9f6229aa03dd0970baa00ec03d8a8514da2aa40a4811b036e05d47fa407b8406094409780990196199c5454059951e2ac456e8a9d01960aa402c407998d6195c113406d80d200a42e9907480d3010403285c9001a0c041b2805d005217dc2e285f10ba617543d2855f090e1494454806715f1017600680650b920c22006c0410052003403282ef00820d542e985d500ba0d9417e806915be2a4454081b7027a22e4438812b1b9619ec34385691e5a2292034c5d300ca017417e80290b8e3a8c715405d805201042fb85c50bf217c42e985d515ae1d1c37a806b05962d8c7158a4707723df445c810900ba046c78c836f01aa03e43ce881280cf17142e985650f4a38aa032c0410e7e016c16480648083010402d85f907ea39042e9830f005217c456686050c06266c0948fe70afe166c5448ead15a606dc3318a61000200dc154868d02a22b4202dc5d30baa015e02d8986808317242e9804105623f32020ce150052174c3148ead008214e42e985d507820ee418b90c315122b4c567840d054e0ec453f86d5026237ac7d88d5519a501062c28e2b00cd00a62e9857d0be24194034805700d601042f8802880d7174c4c340698ba615ac033c31715ad016610182510c8210da02bc5d500b501062e2807300ea164c412402b82020162013c00b00b5008e06382c68043008402d8a4700da016c6058a46804322944a68023004227fa011c05b000a291a010ca29148a25dc02d8a47136611243de89e702d6242a00dc32b1e1a2172009c33500de0204043847702c6057c059400d8aa2187a003c60d20ca001c00d83390bba183400684df0bfa1cfc18983a6801b06a4011801b0c1a0084378800d03aa07b4015861f0c0a13840098027103a28bc09487b2804f115c286400d80361834013800d0053195c30284310c05008600d860d0042009c00687990cad008600385dd0626006c0f683390c1a0db41648021013632c426f8029017d00ae0058710805302ac69487ff0b8a180421487c0804f0ce463e40238036008c00d81a90052009c5d040298c1a395403c40278c1a07c419c8041033e11041d04007869e006c19c800718fa001c00d8ca30052079c30f81ed0026009c32687b3013609a48624029800e006c30f8709067218342e180410119001e013802b0e521c0465184e10036187c384833905a618340d4821712fa00a4006804109be0ce472a80070b72020c70d809e805317740ea87050a19009e231801b8036009c02b8067069e00a430682d30f8a1c241c3838d20ca046c399813f066e31f403d8657010a010c1c7406780ae00ac391802903b6088435289af1c06278a02bc34f004e177402b859b0a5a157459c4057803600a43a1805b00ae17744b9885f12c625a41c687e701d21e0a013c0270e12187c252860d04de0d3c3ad8371066e2612013c60d20ca183430185a50a5200a4169801b130a0cdc63e85a70cae029c1b8807f01ae009c0338dad04d22e7c8624029805217742398985031a0c4a014cca309fa42cc27f8657066218341b882d308ce1a2c06b861f0052019c23985dd01a6) (ReplayFast.packedGroup 6 0x2062039c0050eb901be002862880db3e5c000406b9b0a0002034cf1d0001019e74e800080cb18240004063800a27fa030c00503f1017e00282ce80bb00144b64053800a247a027c005061a0122025ccfb000101266058000806b000c7734023806a1fe2002c005000100260048406800f036462340038002001440280070006136c4b9401383f21d740e98012800f000c3dd80070006258a003c34f08be000c5a180070046012c0898049000a0404415896d12fa217c0ee86c912d1012679e80a51309001e0018006808701bc3b740358786013a017c3c7009d009e2568d8880130fac004402589a60022011c04b005d006e15b816480272314499885312ae170449e40118ea60bac16c89de801b13e40044007800e261a000c001000f177401380070021002e147809d052900060058043001a000402e898700362962005c043001626fa006c00d002627d2006c053137e0b640068009117229543a98023148d004e0098a588003261c000882900922962000c025000228da012c9bf13ea0cdc3068009004a246451b815301c2291a012c60d0049003601a84d31666003452c4035930e134c01a405d930e29640a58a368017261c4fa82d9117201740058a4701d211e202ec8b90212002c52340538c16261c012c03f146d008e00589868027261c41480530026112412a8a5701fe2764187806312bd0036011814d141a01744df8a37130e0aac071800b0012291c006802513e90036045800d0442380c6ba86a30d521a9413086fb0de61b1c1498c011b7e0af47bb4025811209cc012402380ba14044c3801b055628da00dc919137e002c523810d01c6002401182730b2a006c444405d94aa010e4c380e3008628da00bc0e300510006000801680b700043894059800201f202bc0011a5101460008868808f0004723404380020e92020c0010a9100fe0008d2a8077000417140398002361a01bc001197900d60008d56805700046a24029800217f2011c9190ffa26fc7f089f4803f007400f8536803300047df85d0801f1344004c051001e0024008400f804e0182006c02b03550026003806080030024007800d0ba6008c29c803b0052000455b8aa52142349c6d8862d00320f042ba85851591006600685d5086e017c54a80350072399c08e8a6e8003174c014803b004614e4004800f001a17e401b82271cce0c7c00e820121420004557829d211237e46d8869d0c5a0b1c1aa803f078215d42c28af48003003485085f9044e0c7c100801d1cce14e42fb85f10baa16dc020800106aa010c02f8039023a29b425d801902aa153c53940438c5a18d46d886a121120b1c14d8aa2800301042e9800d0bf2089c18f8201003a399c29c803f0c5a36c48448317000101062e983c10b0a1d9a01fc5d500be00e408e8cd2805300ec0118009001e00a401f800d0bf2089c18f801d052609a473385d30baa428412f8253155e2acc2c2804102de29b40a38ab080830f0455985390baa1ae485f90c515562ab40458e61023e1b740208a6c807f00ec00685f9001200a4113831f003a0a4c1348e67004614e400785d30baa2b1455290a104ae2b242c283c1214a42fc8628ac71586022c01f8e61023e1b7453780418c6e3ed201fc00d0baa051c0b78a6e807700ec1078bb28077008c004800d006e00ec0338ac88077003401b8a9500122a94101803b001e428456285d30052008c29c8585078210dc3168db1047242342a78be7158100de01185d3001200a401b8539001e00342fc90a1007e2abc2db85af15662ad42c289250a9e0f0414b8aab086e18b43698e61217e2ab201fc0230ba600240148037007614e484586851b6237ac3168ea7078215d4021858517be00fa01bc5390012003c5498a9b02aa16dc2d78a97153e153c5504029805209641298a928053003454a82511549008e007800d0ba615f42b58ac90b6a2bd2004c00d0bf2174c004857d0ad631345648023153e0a3c12c8924804700342fc820d00c900260048041008600dc014800f0045010e00785d3078216148514023844e14e4011855115ea2ba454f82591f89008e2e9801106aa089c29c80230b5e2a8412c803b17ce2baa011caf715c62a6c15082590076010c31686350da61a8481b802315da42fc53340418052002400785530ab22bd42d78afc806f00a4004800f006e2b8c57485510b5e2baa01bc029001214e4007800d0bf201042a88af521462ee414b8a9f217e00ec021803715e101060148539001e17142e9855b0b0a0f0400685f917720a5c85f804115362bb401d8749008501062d78aa115e600ec02180379d1e3982014c0090a72003c00685f915922b142a9855115822b2c5dc802914be016c147902d157a0bf455f8a7d055a07043988036805300345dc85f90ba6175403b829700ad00260068009001e2b1429c85ab1596156456083d1001a2ee454a8029085d00de85f8ac28053103484f40098a72003c2d685b715ee15645718bb904be003485085f90ba62a6c01d852715da42fc14b8008801f0174007804107aa00a4039803700b2011c5774059801a17e485f83f700b20a5c0ed806a808f017401b800d158e010454e803b07aa2b9400784fb0a7201b201bc05d07aa0034023803700d201d40658081150d01a6020800f00ba0f542ea80370f5e011c03c803b00d231a42ea8fb080f3))) (q (q (ReplayFast.packedGroup 5 0xfc48d400d869e000404081d5000a003403d8947001e0424010400f800a00040ea834f0102003403d80090016003c010834f092e28ba007cba304a62e6a006c009001600340848925044e0562006c34f147e018c490807906ba1b34034870109c203f42864001800a004c00d80030012019442d80150e8a003403680670002069400b801900a62484175800e80370014004800b00ca216c3a2800d00da019c00081a5002e051400c800f03ba017200cc1a5067641ec021401780d201140288228802b0024005885b001a01a400081d3002e00aa009c049000a002442d82fb001a00dc0328013007e258a009cfdd00060e72006c071002203d45db8068800b01240368067000a006c034800b0096005c22e8018800b000c00a806700fa00140088069001a40c4009800b00ee016400bc4831b0500560088069000a003481880650006004c00b83fb0b25004e1a780610012002c177805f044e20b401e8b7916ce2dd45bb8b7d106e2dca006c00b05c2011c18440058022002c1a78069001a019c002801f00fa084c0094005802201dc00585cd061204c400180670a6a168c00a8089000a013403a401580ce161c0348003069e004400585cd0612069c00a848700c2002417787e700e62dfc5b38b7516ee2df42098ebd040e015408740118016012c03282dd0c0a020c047806d00ce0c242e5804100363cec30e8f0a8013002c032800302360214035801d0012020c30e87990036019a004c011003a021403280030236012c0168973004a00a40d08008805b00b4008834f000625f4032803110bd00b6008896280130f6c00440118006046c03d89af005a000c08d806500ae009403d834f00420044517403180220082016c0030236009e03d889e803b000c042816f00ca01ac78c811b088e002c29b805b01063e4c2308efd1309002e02580670aa2019415c826f0066086410a802d063201a41a7800300fe003401d8447004e00740308077001600f44168b6716ee2df418d8968803b0124001804b00ce00cc034800d088e0ae41a7803908b21544032826f04320854018801d09c20bf41ce8593007e0f7c0bc84b103aa1bf4385897d059a143203fc06520c900061a78081000201fc0d2402b809a00ac114408980be214c112811b105a056203ec07d0949003e1a789228013003c004402f827600bc62440238112008c3b64089869603643fc40878a9e019a003c00718a502160018244800b00141bd4011800a0042009c005002500060ab800080170014005407180e20002041c0a300010206002884c80ff0014756407d800a02f203dc7bd000101e6002885680ef001419e4075800a) (ReplayFast.packedGroup 2 0x3f9c002808100de0034039802f000d0036013885e800b217c1a7800110a60194035800b00060014011844d08020e0a002c00100ca01ac01a40038002021c025400180020014013885f0003000c00689af000a0004006800f069e02040058065007e004c113876c802700341a789b9092e03f2007c0651256)) (q (ReplayFast.packedGroup 1 0x44000806b000a000c003885b00c206fc03d8394800f0124000804b05f6019c03484830081000e000800b000612d44c24005869e0004001806500d6) (ReplayFast.packedGroup 0 0x13c032834f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28864 : (runProg 6 (evenMask 217) (s28864,get4 s28864 0) p28864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4516 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5625,Z811,Z811⟩,⟨(R u98 Z1963 98),Z7314,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z287,(R Z4816 u76 76),Z287,Z287⟩,⟨Z1103,Z6226,Z1103,Z1103⟩,⟨(R u107 Z2226 107),Z7559,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3489⟩,⟨⟨Z440,Z4995,Z440,Z440⟩,⟨(R (R Z1389 u95 95) u123 123),Z6885,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2454,(R Z7786 u95 95),Z2454,Z2454⟩,Z3739⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5294 u22 22) u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z7076,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2716 u84 84) u114 114),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4676 u50 50) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5691,Z864,Z864⟩,⟨(R u71 Z2010 71),Z7405,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4855 u38 38) u53 53) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1139 7),Z6398,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,(R Z7596 u28 28),Z2260,Z2260⟩,Z3550⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5063 u22 22) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6918,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2501 u108 108),Z3854⟩,⟨⟨Z695,(R Z5344 u90 90),Z695,Z695⟩,⟨Z1765,Z7122,Z1765,Z1765⟩,(R u127 Z2865 127),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4745 u50 50) u76 76) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5770 u53 53),Z958,Z958⟩,⟨Z2058,(R Z7455 u95 95),Z2058,Z2058⟩,Z3378⟩,⟨⟨Z334,(R Z4911 u84 84),Z334,Z334⟩,⟨(R u56 Z1189 56),Z6506,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2336,(R Z7654 u95 95),Z2336,Z2336⟩,Z3611⟩,⟨⟨(R u4 Z555 4),(R Z5131 u84 84),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1555,Z6986,Z1555,Z1555⟩,Z2623,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z5425 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z7167 u108 108),Z1818,Z1818⟩,(R u57 Z2947 57),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R (R Z4780 u22 22) u53 53) u76 76),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z7491 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3439⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z6630,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z7725,Z2401,Z2401⟩,Z3663⟩,⟨⟨Z629,(R (R Z5198 u22 22) u90 90),Z629,Z629⟩,⟨Z1644,(R Z7044 u95 95),Z1644,Z1644⟩,(R Z2664 u123 123),(R Z4042 u76 76)⟩,⟨⟨Z780,(R (R Z5526 u50 50) u114 114),Z780,Z780⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7244 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4355 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4562,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z5636,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,Z7337,Z1977,Z1977⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z292,(R (R Z4822 u53 53) u76 76),Z292,Z292⟩,⟨Z1114,(R Z6310 u28 28),Z1114,Z1114⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7578 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3503⟩,⟨⟨Z456,Z5013,Z456,Z456⟩,⟨(R (R Z1393 u95 95) u123 123),Z6889,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2472,(R Z7823 u108 108),Z2472,Z2472⟩,Z3756⟩,⟨⟨Z680,(R Z5315 u90 90),Z680,Z680⟩,⟨(R u98 Z1740 98),Z7084,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2758,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4688 u50 50) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5711 u38 38) u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),(R Z7413 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3339⟩,⟨⟨(R u71 Z321 71),(R Z4866 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z6414 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2266 u43 43),Z7612,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3569⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z5074 u84 84) u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6928 u108 108),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2506 u108 108),Z3863⟩,⟨⟨Z701,(R Z5356 u90 90),Z701,Z701⟩,⟨Z1777,(R (R Z7133 u28 28) u108 108),Z1777,Z1777⟩,(R Z2874 u120 120),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4754 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5784 u53 53),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2071,(R Z7470 u108 108),Z2071,Z2071⟩,Z3385⟩,⟨⟨(R u7 Z338 7),(R Z4919 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z6526,Z1210,Z1210⟩,⟨(R Z2346 u125 125),Z7675,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3616⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1565,Z7016,Z1565,Z1565⟩,Z2640,(R Z3996 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,Z7196,Z1826,Z1826⟩,(R u121 Z2953 121),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4787 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z6094,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7499,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),Z4966,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6646,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z7750 u28 28) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3691⟩,⟨⟨Z644,(R (R (R Z5229 u22 22) u50 50) u114 114),Z644,Z644⟩,⟨Z1651,Z7054,Z1651,Z1651⟩,(R u56 Z2672 56),(R Z4060 u90 90)⟩,⟨⟨Z788,Z5549,Z788,Z788⟩,⟨Z1903,Z7272,Z1903,Z1903⟩,(R (R Z3118 u108 108) u123 123),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z7364 u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z296,(R (R Z4834 u53 53) u76 76),Z296,Z296⟩,⟨(R Z1125 u118 118),Z6342,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7586,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3519⟩,⟨⟨Z462,(R (R Z5030 u50 50) u114 114),Z462,Z462⟩,⟨(R (R Z1443 u76 76) u90 90),Z6894,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7835,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z684,(R Z5330 u90 90),Z684,Z684⟩,⟨(R u98 Z1753 98),Z7095,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4167 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4736 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z5736 u38 38),Z924,Z924⟩,⟨(R u71 Z2023 71),Z7428,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4883 u50 50) u76 76) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z6434 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7620,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u107 Z535 107),(R (R Z5081 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1530 126),Z6940,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2548 121),Z3875⟩,⟨⟨Z705,(R Z5375 u90 90),Z705,Z705⟩,⟨(R (R Z1790 u3 3) u43 43),Z7152,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u56 (R u54 Z2890 54) 56),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4761 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z973 4),Z5821,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2079 u120 120),Z7478,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3413⟩,⟨⟨(R u7 Z342 7),(R (R Z4933 u22 22) u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6546 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R (R Z7693 u28 28) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨Z606,(R Z5165 u84 84),Z606,Z606⟩,⟨(R Z1578 u63 63),Z7029,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2646,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5488 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u4 Z1837 4),Z7209,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z4292 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4793 u50 50) u76 76) u90 90) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z6130 u28 28),Z1056,Z1056⟩,⟨Z2136,Z7516,Z2136,Z2136⟩,Z3454⟩,⟨⟨(R u65 Z421 65),Z4971,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z6666,Z1358,Z1358⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7756 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3710⟩,⟨⟨Z650,(R (R (R Z5252 u22 22) u50 50) u114 114),Z650,Z650⟩,⟨(R Z1656 u95 95),(R Z7064 u108 108),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R u56 Z2683 56),(R Z4079 u38 38)⟩,⟨⟨Z800,Z5570,Z800,Z800⟩,⟨Z1920,Z7282,Z1920,Z1920⟩,(R u126 Z3200 126),(R Z4408 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4650 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5670,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z7385,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4843 u50 50) u76 76) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z6378,Z1129,Z1129⟩,⟨Z2256,(R Z7592 u28 28),Z2256,Z2256⟩,Z3545⟩,⟨⟨(R Z488 u76 76),(R (R Z5045 u50 50) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6898,Z1447,Z1447⟩,Z2489,Z3824⟩,⟨⟨Z690,(R Z5335 u90 90),Z690,Z690⟩,⟨(R (R u98 Z1761 98) u114 114),Z7101,(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,(R (R Z2851 u53 53) u63 63),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4740 u38 38) u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z940 u3 3),Z5761,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u56 Z2038 56),Z7443,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4892 u50 50) u76 76) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),Z7625,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3606⟩,⟨⟨(R u4 Z548 4),(R Z5105 u84 84),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u126 Z1542 126),Z6965,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2613,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1799 107),Z7162,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R u56 Z2903 56) u64 64),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z4772 u22 22) u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,(R Z7484 u108 108),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u71 Z363 71),(R (R Z4941 u38 38) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z6574 u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),(R Z7719 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647⟩,⟨⟨Z621,(R Z5173 u84 84),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7040,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2658,(R Z4020 u76 76)⟩,⟨⟨Z771,(R (R Z5497 u50 50) u114 114),Z771,Z771⟩,⟨Z1850,Z7221,Z1850,Z1850⟩,(R u57 Z3022 57),Z4340⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4809 u53 53) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1070,Z6162,Z1070,Z1070⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z7529 u28 28),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u65 Z428 65),Z4984,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z6694 u108 108),Z1369,Z1369⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7776 u95 95),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3729⟩,⟨⟨Z654,(R Z5275 u22 22),Z654,Z654⟩,⟨(R u98 (R u65 Z1692 65) 98),Z7071,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2700,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R Z807 u76 76),Z5596,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1952,Z7294,Z1952,Z1952⟩,(R u126 Z3206 126),Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4523 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5626 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,(R Z7316 u108 108),Z1965,Z1965⟩,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z288,(R Z4818 u76 76),Z288,Z288⟩,⟨Z1105,Z6270,Z1105,Z1105⟩,⟨(R u107 Z2228 107),(R Z7562 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3498⟩,⟨⟨Z441,(R (R Z4996 u50 50) u114 114),Z441,Z441⟩,⟨(R (R Z1390 u95 95) u123 123),Z6886,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2459,(R Z7789 u95 95),Z2459,Z2459⟩,Z3750⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5296 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z7078 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2717 u84 84) u120 120),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5693 u50 50) u114 114),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u71 Z2012 71),Z7406,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3328⟩,⟨⟨(R u71 Z318 71),(R Z4861 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z6402,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R Z7599 u95 95),Z2261,Z2261⟩,Z3563⟩,⟨⟨Z493,(R (R Z5066 u22 22) u84 84),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z6919,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2502 u108 108),Z3859⟩,⟨⟨Z696,(R Z5345 u90 90),Z696,Z696⟩,⟨Z1766,(R Z7124 u108 108),Z1766,Z1766⟩,(R u127 Z2866 127),(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4747 u53 53) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5772,Z961,Z961⟩,⟨Z2061,(R Z7459 u95 95),Z2061,Z2061⟩,Z3380⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4914 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u56 Z1191 56),Z6510,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2342 u125 125),Z7667,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3613⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1556,(R Z6995 u28 28),Z1556,Z1556⟩,Z2632,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u7 Z723 7),Z5447,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z7168 u108 108),Z1823,Z1823⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4782 u22 22) u76 76),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1044 u22 22),Z6074,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2117 121),Z7494,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R Z386 u68 68),(R Z4950 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1279 121),Z6634,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2403,(R (R Z7735 u28 28) u95 95),Z2403,Z2403⟩,Z3670⟩,⟨⟨Z631,(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),Z631,Z631⟩,⟨Z1646,Z7047,Z1646,Z1646⟩,(R Z2665 u123 123),(R Z4055 u22 22)⟩,⟨⟨Z782,(R (R (R Z5536 u38 38) u50 50) u114 114),Z782,Z782⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z7251 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4379 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4566 u50 50) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z7347,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z293,(R Z4824 u76 76),Z293,Z293⟩,⟨Z1116,Z6322,Z1116,Z1116⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7581,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3505⟩,⟨⟨Z457,(R (R Z5015 u50 50) u114 114),Z457,Z457⟩,⟨Z1427,Z6890,Z1427,Z1427⟩,⟨(R (R Z2475 u46 46) u64 64),Z7825,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z681,(R (R (R Z5321 u50 50) u90 90) u114 114),Z681,Z681⟩,⟨(R u98 Z1743 98),(R Z7086 u95 95),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2761,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4733 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5713 u38 38) u53 53),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2019 71),Z7417,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341⟩,⟨⟨(R u71 Z322 71),(R Z4876 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z6422,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2267 u43 43),(R Z7614 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3570⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R (R Z5077 u38 38) u84 84) u90 90),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6932,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u57 Z2521 57),Z3864⟩,⟨⟨Z702,(R (R (R Z5357 u50 50) u90 90) u114 114),Z702,Z702⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7139 u95 95),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u56 Z2884 56),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4755 u76 76) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z968 u84 84),(R (R Z5817 u50 50) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2074,Z7474,Z2074,Z2074⟩,Z3386⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4921 u22 22) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,Z6530,Z1222,Z1222⟩,⟨(R Z2347 u125 125),Z7676,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3617⟩,⟨⟨(R Z569 u28 28),(R Z5150 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1574,Z7022,Z1574,Z1574⟩,Z2642,(R Z4000 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5460 u38 38) u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u4 Z1827 4),(R Z7198 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2961 121),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4789 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z6114,Z1051,Z1051⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7506,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3447⟩,⟨⟨(R u1 Z398 1),Z4967,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6650,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7752 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3692⟩,⟨⟨Z646,(R Z5237 u22 22),Z646,Z646⟩,⟨Z1652,Z7055,Z1652,Z1652⟩,(R u56 Z2673 56),Z4064⟩,⟨⟨Z794,Z5559,Z794,Z794⟩,⟨Z1905,Z7278,Z1905,Z1905⟩,(R (R Z3120 u108 108) u123 123),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4624,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5661 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z7377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z302 7),(R Z4839 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u118 118),Z6350,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2253,(R (R Z7588 u28 28) u95 95),Z2253,Z2253⟩,Z3521⟩,⟨⟨Z473,(R (R Z5036 u50 50) u114 114),Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6895,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2482,(R Z7837 u108 108),Z2482,Z2482⟩,Z3764⟩,⟨⟨Z685,(R Z5332 u90 90),Z685,Z685⟩,⟨(R u98 Z1756 98),Z7096,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4168 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z5738 u38 38) u50 50) u114 114),Z926,Z926⟩,⟨Z2030,Z7438,Z2030,Z2030⟩,Z3355⟩,⟨⟨(R u71 Z327 71),(R (R Z4885 u53 53) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z6442,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7621,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u107 Z538 107),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1535 126),(R Z6942 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2550 121),Z3881⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1791 u3 3) u43 43),Z7158,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u56 (R u54 Z2891 54) 56),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4762 u50 50) u76 76) u84 84) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z976 4),(R (R Z5826 u50 50) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2080 u120 120),(R Z7479 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3422⟩,⟨⟨(R u7 Z343 7),(R Z4938 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6550 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),(R Z7695 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩,⟨⟨Z609,(R (R (R Z5166 u50 50) u84 84) u114 114),Z609,Z609⟩,⟨(R Z1579 u63 63),(R Z7032 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2649,(R (R Z4008 u38 38) u76 76)⟩,⟨⟨(R Z754 u95 95),Z5489,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1838 4),(R Z7211 u108 108),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u126 (R u121 Z2992 121) 126),Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4797 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z6142,Z1058,Z1058⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z7518 u108 108),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u65 Z422 65),Z4972,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z6670,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 Z2435 127),(R (R Z7759 u28 28) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3713⟩,⟨⟨Z651,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z651,Z651⟩,⟨Z1659,Z7068,Z1659,Z1659⟩,(R u56 Z2684 56),Z4082⟩,⟨⟨Z804,(R (R (R Z5573 u50 50) u53 53) u114 114),Z804,Z804⟩,⟨Z1922,Z7285,Z1922,Z1922⟩,(R u126 Z3202 126),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4651 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5681 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z7393 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321⟩,⟨⟨(R u7 Z309 7),(R (R Z4845 u53 53) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z6382,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,(R (R Z7593 u28 28) u108 108),Z2257,Z2257⟩,Z3546⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5057 u22 22) u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,Z6899,Z1461,Z1461⟩,Z2490,Z3829⟩,⟨⟨Z691,(R (R Z5336 u53 53) u90 90),Z691,Z691⟩,⟨(R (R u98 Z1762 98) u114 114),(R Z7103 u108 108),(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,(R u127 Z2862 127),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4741 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u3 3),(R (R Z5762 u50 50) u114 114),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u56 Z2047 56),(R Z7447 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R (R Z4905 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1177 u95 95),Z6470,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2323,(R Z7628 u108 108),Z2323,Z2323⟩,Z3608⟩,⟨⟨Z550,(R Z5107 u84 84),Z550,Z550⟩,⟨(R u126 Z1546 126),(R Z6967 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2619,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1805 107),(R Z7163 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2940 57),(R (R (R Z4232 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4774 u22 22) u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z983,Z6030,Z983,Z983⟩,⟨(R u57 Z2089 57),Z7486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨(R u71 Z364 71),(R Z4942 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z6578 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),Z7720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨Z623,(R (R (R Z5178 u50 50) u84 84) u114 114),Z623,Z623⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7041,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2660 u123 123),(R Z4022 u76 76)⟩,⟨⟨Z774,Z5511,Z774,Z774⟩,⟨(R u98 Z1856 98),(R Z7223 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u57 Z3033 57),Z4344⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4813 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1072,Z6166,Z1072,Z1072⟩,⟨(R u98 Z2171 98),(R Z7533 u95 95),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),(R (R Z4985 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z6702,Z1370,Z1370⟩,⟨(R u107 Z2440 107),(R Z7782 u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3733⟩,⟨⟨Z657,(R (R (R Z5286 u22 22) u50 50) u114 114),Z657,Z657⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z7072 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z808,(R (R (R Z5602 u38 38) u50 50) u114 114),Z808,Z808⟩,⟨(R u98 Z1955 98),(R Z7297 u28 28),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u126 Z3209 126),Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4530 u38 38) u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5632 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1968 98),(R Z7322 u28 28),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z289,(R (R (R Z4820 u50 50) u76 76) u114 114),Z289,Z289⟩,⟨Z1108,Z6298,Z1108,Z1108⟩,⟨(R u107 Z2230 107),(R Z7568 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3500⟩,⟨⟨Z452,Z5000,Z452,Z452⟩,⟨(R Z1391 u123 123),Z6887,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2461,(R (R Z7792 u95 95) u108 108),Z2461,Z2461⟩,Z3752⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z7082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5694 u50 50) u53 53) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z7407 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3335⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4862 u50 50) u76 76) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R (R Z7601 u95 95) u108 108),Z2262,Z2262⟩,Z3564⟩,⟨⟨(R Z514 u3 3),(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1490,(R Z6922 u28 28),Z1490,Z1490⟩,(R Z2503 u108 108),Z3860⟩,⟨⟨Z699,(R (R (R Z5346 u50 50) u90 90) u114 114),Z699,Z699⟩,⟨Z1768,(R (R Z7128 u28 28) u95 95),Z1768,Z1768⟩,(R u127 Z2868 127),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4749 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5775 u50 50) u53 53) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2067,Z7468,Z2067,Z2067⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1200 56),Z6514,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2344 u125 125),Z7673,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3614⟩,⟨⟨Z559,(R (R Z5141 u38 38) u84 84),Z559,Z559⟩,⟨Z1558,(R Z7003 u95 95),Z1558,Z1558⟩,Z2633,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5448 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z7182,Z1824,Z1824⟩,(R u121 Z2951 121),(R (R Z4270 u38 38) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4785 u76 76) u90 90),Z194,Z194⟩,⟨(R (R Z1046 u22 22) u53 53),Z6078,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2119 121),Z7495,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨Z387,(R Z4955 u38 38),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z6638 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),(R Z7748 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3689⟩,⟨⟨Z632,(R (R (R Z5216 u22 22) u50 50) u114 114),Z632,Z632⟩,⟨Z1649,(R Z7049 u108 108),Z1649,Z1649⟩,Z2666,(R Z4056 u22 22)⟩,⟨⟨Z783,Z5544,Z783,Z783⟩,⟨(R Z1897 u53 53),(R (R Z7253 u28 28) u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4567 u50 50) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5641 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z7356 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z294,(R Z4828 u76 76),Z294,Z294⟩,⟨Z1119,Z6326,Z1119,Z1119⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7582,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3506⟩,⟨⟨Z459,(R Z5017 u53 53),Z459,Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6891 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7828 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z682,(R Z5327 u90 90),Z682,Z682⟩,⟨(R u98 Z1749 98),Z7089,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2766 u118 118) u125 125),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4734 u22 22) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z5726 u38 38) u50 50) u114 114),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z7419 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4877 u50 50) u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z6426,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z7618,Z2295,Z2295⟩,Z3572⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5078 u84 84) u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1498 u125 125),Z6933,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2544 121),Z3866⟩,⟨⟨Z703,(R Z5361 u90 90),Z703,Z703⟩,⟨(R Z1788 u3 3),(R (R Z7141 u95 95) u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u56 Z2885 56),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4756 u76 76) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z969,Z5818,Z969,Z969⟩,⟨(R Z2077 u120 120),(R Z7475 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3388⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4927 u22 22),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1229 u84 84),(R (R Z6534 u28 28) u95 95),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),(R Z7683 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3618⟩,⟨⟨Z599,(R (R (R Z5151 u50 50) u84 84) u114 114),Z599,Z599⟩,⟨(R Z1575 u63 63),(R Z7023 u108 108),(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2643,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5467 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1828 4),Z7202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2962 121),(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z6118,Z1053,Z1053⟩,⟨(R u121 Z2126 121),(R Z7512 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u65 Z415 65),(R Z4968 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6654,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),(R Z7754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3696⟩,⟨⟨Z647,(R (R (R Z5241 u22 22) u50 50) u114 114),Z647,Z647⟩,⟨(R Z1654 u95 95),(R Z7058 u28 28),(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2674,Z4068⟩,⟨⟨Z798,Z5564,Z798,Z798⟩,⟨Z1911,(R Z7279 u108 108),Z1911,Z1911⟩,(R (R Z3121 u108 108) u123 123),(R (R Z4399 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4627 u50 50) u114 114),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z849 65),Z5665,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z7383,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨(R u7 Z304 7),(R Z4841 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),Z6358,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,(R Z7590 u28 28),Z2254,Z2254⟩,Z3522⟩,⟨⟨Z484,(R Z5038 u53 53),Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),Z6896,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2484,(R Z7839 u108 108),Z2484,Z2484⟩,Z3784⟩,⟨⟨Z687,(R Z5333 u90 90),Z687,Z687⟩,⟨(R (R u98 Z1759 98) u114 114),(R Z7097 u28 28),(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,(R Z2771 u125 125),(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4738 u76 76),Z35,Z35⟩,⟨Z935,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z935,Z935⟩,⟨Z2035,Z7439,Z2035,Z2035⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R Z4887 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z6446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7622,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R Z540 u76 76),(R Z5095 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1536 126),Z6953,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2551 121),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5390 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1793 107),(R Z7159 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 (R u54 Z2894 54) 56),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z977,(R (R Z5841 u50 50) u114 114),Z977,Z977⟩,⟨(R Z2081 u120 120),Z7481,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3424⟩,⟨⟨(R u7 Z344 7),(R Z4939 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6554 u28 28) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),(R Z7699 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨Z615,(R Z5170 u84 84),Z615,Z615⟩,⟨Z1606,Z7037,Z1606,Z1606⟩,Z2652,(R Z4010 u76 76)⟩,⟨⟨Z758,(R (R Z5494 u50 50) u114 114),Z758,Z758⟩,⟨(R u98 Z1845 98),Z7216,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u126 (R u121 Z2997 121) 126),Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z6146,Z1060,Z1060⟩,⟨(R (R Z2159 u46 46) u58 58),Z7520,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u65 Z424 65),(R (R Z4973 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z6682,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2437 127),(R Z7761 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3715⟩,⟨⟨Z652,(R Z5270 u22 22),Z652,Z652⟩,⟨(R u1 Z1672 1),Z7069,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2685 56),Z4084⟩,⟨⟨(R Z805 u76 76),(R (R Z5575 u50 50) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1923,(R Z7288 u108 108),Z1923,Z1923⟩,(R u126 Z3203 126),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4652 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5687 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z7398,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322⟩,⟨⟨(R u7 Z315 7),(R Z4847 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z6386 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,(R Z7594 u28 28),Z2258,Z2258⟩,Z3547⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5059 u22 22) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1464,Z6900,Z1464,Z1464⟩,Z2495,Z3833⟩,⟨⟨Z692,(R Z5340 u90 90),Z692,Z692⟩,⟨(R (R u98 Z1763 98) u114 114),Z7105,(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,Z2863,(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4743 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u3 3),Z5766,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z2052 u38 38),(R (R Z7449 u28 28) u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3375⟩,⟨⟨(R u71 Z332 71),(R Z4907 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z6494 u28 28),Z1182,Z1182⟩,⟨Z2332,Z7637,Z2332,Z2332⟩,Z3609⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1547 u90 90),Z6969,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2620,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1808 107),Z7164,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2941 57),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4777 u22 22) u76 76),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u4 Z986 4),Z6046,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2091 57),Z7488,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3430⟩,⟨⟨(R u71 Z368 71),(R Z4944 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R (R Z6586 u95 95) u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2393 126),Z7721,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩,⟨⟨Z625,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2661 u123 123),(R (R (R Z4026 u50 50) u76 76) u114 114)⟩,⟨⟨Z777,Z5514,Z777,Z777⟩,⟨(R (R Z1869 u68 68) u108 108),Z7232,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z3071,(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4814 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1074,Z6190,Z1074,Z1074⟩,⟨(R u98 Z2180 98),Z7546,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R Z4987 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z6710,Z1375,Z1375⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z7783 u95 95) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3735⟩,⟨⟨Z663,(R (R (R Z5292 u22 22) u50 50) u114 114),Z663,Z663⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7073 u95 95),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4130 u84 84)⟩,⟨⟨(R Z809 u76 76),Z5610,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1957 98),Z7301,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4532 u38 38) u50 50) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5634 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1974 u118 118),Z7326,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z290,(R Z4821 u76 76),Z290,Z290⟩,⟨Z1113,Z6306,Z1113,Z1113⟩,⟨(R u107 Z2233 107),Z7572,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3501⟩,⟨⟨Z453,(R (R (R Z5006 u38 38) u50 50) u114 114),Z453,Z453⟩,⟨(R (R Z1392 u95 95) u123 123),Z6888,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2463,(R Z7819 u108 108),Z2463,Z2463⟩,Z3754⟩,⟨⟨Z679,(R (R (R Z5301 u22 22) u50 50) u114 114),Z679,Z679⟩,⟨(R u98 Z1739 98),Z7083,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2757,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4687 u50 50) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5696 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2016 71),Z7412,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3337⟩,⟨⟨(R u71 Z320 71),(R (R Z4864 u53 53) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z6410 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u43 43),(R Z7603 u95 95),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3566⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z5073 u84 84) u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6926,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R Z2505 u108 108),Z3861⟩,⟨⟨Z700,(R Z5353 u90 90),Z700,Z700⟩,⟨Z1771,(R Z7131 u28 28),Z1771,Z1771⟩,(R u127 Z2869 127),(R Z4208 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z966 u84 84),(R (R Z5777 u50 50) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2069,Z7469,Z2069,Z2069⟩,Z3384⟩,⟨⟨(R u7 Z337 7),(R (R Z4917 u53 53) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u22 22),(R Z6518 u108 108),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2345 u125 125),(R Z7674 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3615⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1559,(R Z7007 u95 95),Z1559,Z1559⟩,Z2637,(R Z3992 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5450 u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u4 Z1825 4),(R Z7192 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2952 121),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4786 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),Z6082,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7497 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R Z4960 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),Z6642,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z7749 u28 28),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3690⟩,⟨⟨Z635,(R (R Z5218 u22 22) u53 53),Z635,Z635⟩,⟨Z1650,Z7053,Z1650,Z1650⟩,(R u56 Z2671 56),(R Z4058 u90 90)⟩,⟨⟨Z787,(R (R Z5545 u50 50) u114 114),Z787,Z787⟩,⟨Z1900,(R Z7259 u95 95),Z1900,Z1900⟩,Z3115,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5648 u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R (R Z7358 u28 28) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z295,(R (R (R Z4832 u50 50) u76 76) u114 114),Z295,Z295⟩,⟨(R Z1124 u118 118),(R Z6334 u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7584 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3517⟩,⟨⟨Z461,Z5029,Z461,Z461⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6892 u95 95),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7833 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z683,(R Z5328 u90 90),Z683,Z683⟩,⟨(R u98 Z1751 98),(R Z7091 u108 108),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4166 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4735 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R (R Z5732 u38 38) u50 50) u114 114),Z922,Z922⟩,⟨(R u71 Z2022 71),Z7421,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352⟩,⟨⟨(R u71 Z325 71),(R Z4881 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z6430,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z7619 u108 108),Z2310,Z2310⟩,Z3574⟩,⟨⟨Z531,(R (R Z5080 u84 84) u90 90),Z531,Z531⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6936 u28 28),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u121 Z2547 121),Z3868⟩,⟨⟨Z704,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),Z704,Z704⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7143 u95 95),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u56 Z2888 56),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4758 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z5819 u53 53),Z971,Z971⟩,⟨Z2078,Z7476,Z2078,Z2078⟩,Z3390⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4931 u22 22) u50 50) u114 114),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6542 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2380 126),(R Z7691 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3619⟩,⟨⟨Z602,(R Z5155 u84 84),Z602,Z602⟩,⟨(R Z1577 u63 63),Z7025,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2645,(R Z4004 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5469 u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1836 4),Z7204,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2963 121),(R (R (R Z4291 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4792 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z6126,Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z7515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u65 Z418 65),Z4969,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z6658 u108 108),Z1341,Z1341⟩,⟨(R u127 Z2430 127),(R (R Z7755 u28 28) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3708⟩,⟨⟨Z649,(R Z5248 u22 22),Z649,Z649⟩,⟨(R Z1655 u95 95),Z7062,(R Z1655 u95 95),(R Z1655 u95 95)⟩,Z2675,Z4074⟩,⟨⟨Z799,(R (R Z5566 u50 50) u114 114),Z799,Z799⟩,⟨Z1919,Z7280,Z1919,Z1919⟩,(R Z3123 u108 108),(R Z4407 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5666 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z7384 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u7 Z305 7),(R Z4842 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),Z6374,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2255,(R Z7591 u28 28),Z2255,Z2255⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5043 u50 50) u53 53) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6897 u108 108),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2488,(R Z7844 u108 108),Z2488,Z2488⟩,Z3823⟩,⟨⟨Z689,(R (R (R Z5334 u50 50) u90 90) u114 114),Z689,Z689⟩,⟨(R u98 Z1760 98),(R Z7098 u95 95),(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2825,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4739 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u3 3),(R (R (R Z5741 u38 38) u50 50) u114 114),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u56 Z2036 56),Z7442,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3359⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z6450,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7623 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z547,(R (R (R Z5096 u50 50) u84 84) u114 114),Z547,Z547⟩,⟨(R u126 Z1541 126),(R Z6961 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2556 u114 114),(R Z3974 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1796 107),Z7160,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u56 Z2897 56),(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u4 Z980 4),(R (R Z5855 u50 50) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2082 u120 120),Z7482,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3425⟩,⟨⟨(R u71 Z362 71),(R Z4940 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z6562 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2388 126),(R Z7703 u95 95),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩,⟨⟨Z620,(R (R (R Z5172 u50 50) u84 84) u114 114),Z620,Z620⟩,⟨Z1614,Z7038,Z1614,Z1614⟩,Z2655,(R Z4012 u76 76)⟩,⟨⟨Z770,(R (R (R Z5495 u50 50) u53 53) u114 114),Z770,Z770⟩,⟨(R u98 Z1847 98),(R Z7217 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u57 Z3020 57),Z4332⟩⟩,⟨⟨⟨Z247,(R (R (R Z4807 u50 50) u76 76) u114 114),Z247,Z247⟩,⟨Z1064,Z6150,Z1064,Z1064⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7525 u28 28),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z6686,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2438 107),(R (R Z7764 u28 28) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3725⟩,⟨⟨Z653,(R (R (R Z5271 u22 22) u50 50) u114 114),Z653,Z653⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7070,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2686,(R (R Z4100 u50 50) u114 114)⟩,⟨⟨(R Z806 u76 76),(R (R Z5592 u50 50) u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1951 98),Z7293,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 Z3205 126),(R (R Z4447 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4675 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5689 u53 53),Z859,Z859⟩,⟨(R u71 Z2007 71),Z7400,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3325⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4853 u38 38) u50 50) u76 76) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6394,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z7595 u28 28),Z2259,Z2259⟩,Z3548⟩,⟨⟨(R Z491 u90 90),(R (R Z5060 u22 22) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6911,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2500,Z3841⟩,⟨⟨Z693,(R Z5342 u90 90),Z693,Z693⟩,⟨(R (R u98 Z1764 98) u114 114),Z7112,(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,Z2864,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4744 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z943 u3 3),(R (R Z5768 u50 50) u114 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2057,(R Z7451 u28 28),Z2057,Z2057⟩,Z3376⟩,⟨⟨(R u71 Z333 71),(R Z4908 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1187,(R Z6498 u95 95),Z1187,Z1187⟩,⟨Z2334,(R Z7646 u28 28),Z2334,Z2334⟩,Z3610⟩,⟨⟨Z553,(R Z5120 u84 84),Z553,Z553⟩,⟨Z1554,Z6976,Z1554,Z1554⟩,Z2622,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,Z7165,Z1814,Z1814⟩,(R u57 Z2945 57),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R (R (R Z4778 u22 22) u50 50) u76 76) u114 114),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z989 4),Z6058,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7490,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3434⟩,⟨⟨(R u71 Z369 71),(R Z4945 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z6594 u95 95),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2394 126),(R Z7723 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨Z628,(R (R (R Z5181 u50 50) u84 84) u114 114),Z628,Z628⟩,⟨Z1643,(R Z7043 u28 28),Z1643,Z1643⟩,(R Z2663 u123 123),(R (R (R Z4027 u50 50) u76 76) u114 114)⟩,⟨⟨Z779,(R (R Z5515 u50 50) u114 114),Z779,Z779⟩,⟨Z1871,Z7242,Z1871,Z1871⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4815 u38 38) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R Z6194 u28 28),Z1075,Z1075⟩,⟨(R Z2185 u108 108),Z7552,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3475⟩,⟨⟨Z436,Z4992,Z436,Z436⟩,⟨Z1381,Z6884,Z1381,Z1381⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7784 u95 95),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3737⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5293 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z7075,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4131 u84 84)⟩,⟨⟨(R Z810 u76 76),(R (R Z5611 u50 50) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1961 98),(R Z7303 u108 108),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u127 Z3245 127),(R Z4514 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28864 ok28864)
