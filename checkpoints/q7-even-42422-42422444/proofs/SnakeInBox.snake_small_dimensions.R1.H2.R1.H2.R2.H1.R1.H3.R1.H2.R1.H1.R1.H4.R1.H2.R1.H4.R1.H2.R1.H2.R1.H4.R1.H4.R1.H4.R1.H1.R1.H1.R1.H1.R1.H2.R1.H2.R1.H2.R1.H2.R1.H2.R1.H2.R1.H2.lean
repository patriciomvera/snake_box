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
private def s32582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704883211) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 13758980237) (lf 918844288031850560) (lf 13758980237) (lf 13758980237)) (node (lf 2097374) (lf 1044928579018358826) (lf 2097374) (lf 2097374))) (node (node (lf 112710479126669) (lf 1008911876090232843) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 128655343173672) (lf 97318390292645) (lf 97318390292645)) (node (lf 14161600663) (lf 8486511200076538052698) (lf 14161600663) (lf 14161600663)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 3489988632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 128656283631688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 6125057704176870785044) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 136353133035544) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 128657893621812) (lf 13624729795) (lf 13624729795)) (node (lf 8121032745) (lf 738678305724858400) (lf 8121032745) (lf 8121032745)) (lf 119856096296984))) (node (node (node (lf 1335431) (lf 119855827861556) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 8265096193911231774748) (lf 11611185315) (lf 11611185315)) (node (lf 7449862223) (lf 8265123235300205346880) (lf 7449862223) (lf 7449862223)) (node (lf 3547567) (lf 1044957171689521246) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 119860458373131) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 116561923440680) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 666609714825691148) (lf 66526426767385) (lf 66526426767385)) (lf 3309873)) (node (node (lf 954848892909928580) (lf 116559775957016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 837769590141796404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564942032) (lf 936830092259754004) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440993)) (node (node (lf 121506840682637) (lf 837755296490520604) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295867525) (lf 8486403093894271664182) (lf 14295867525) (lf 14295867525)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999)) (lf 837755301926486044))) (node (node (node (lf 10000375941) (lf 954863185889493046) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 109962706092072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858317001) (lf 8486457146985404858440) (lf 114912858317001) (lf 114912858317001)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 1035947767908483083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 105564659515444) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253867210) (lf 828750301761896460) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162431)) (node (node (lf 2214797335) (lf 864791188308672536) (lf 2214797335) (lf 2214797335)) (node (lf 864795044787617948) (lf 1116994970222805044) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638225061) (lf 7453250300183650320406) (lf 15638225061) (lf 15638225061)) (lf 3424633)) (node (node (lf 6375596055) (lf 981879287236476956) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 8486511180285328752694) (lf 48933703852103) (lf 48933703852103)) (node (lf 663601) (lf 1044936279626416164) (lf 663601) (lf 663601)) (lf 100064618266664))) (node (node (node (lf 1188989886728962064) (lf 981886982677020730) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1342097980609806346) (lf 15703900200) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14295916691) (lf 1008926176989413466) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 14027071633) (lf 136355146457208) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 900822191598796858) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 6272568606372032331796) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 102814874558611) (lf 954868679756480536) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557105825) (lf 116561923440692) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 7453232287984164061210) (lf 128108608413863) (lf 128108608413863)) (lf 11543863320)) (node (node (lf 87045020344130017658339344) (lf 7084369465202851627036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1486230763019452426) (lf 1053952276450312250) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1693419988264484952) (lf 909828290939273254) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 11543150603)))) (node (node (node (node (lf 155659) (lf 100064886702132) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 14832738445) (lf 8486403099391829803072) (lf 14832738445) (lf 14832738445)) (node (lf 2105569) (lf 1044931877553242160) (lf 2105569) (lf 2105569))) (node (node (lf 6346382602072256233604) (lf 1116998268757737483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 954868679756480552) (lf 103915460059277) (lf 103915460059277)) (node (lf 14094483606) (lf 1117021365079048282) (lf 14094483606) (lf 14094483606)) (lf 3309863)) (node (node (lf 46731190542357) (lf 109955994943512) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167352135830) (lf 123158993928288) (lf 101167352135830) (lf 101167352135830)) (node (lf 53332287299617) (lf 828753600833699860) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 88521223397517) (lf 128657088217112) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 7084387493895012302902) (lf 15235375299) (lf 15235375299)) (node (lf 15638257865) (lf 747685504979615776) (lf 15638257865) (lf 15638257865)) (lf 15704612888))) (node (node (node (lf 1597579) (lf 126450682724363) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 8265123215508996046876) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040730831) (lf 1053965470992695360) (lf 16040730831) (lf 16040730831)) (node (lf 3227913) (lf 936857580050448454) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 15705145483) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 136353133035560) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 666609716570521612) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 1252017190694215698) (lf 136350985551896) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 102816351084699) (lf 954863182198259764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214430625952) (lf 7453178242589612261398) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359079)) (node (node (lf 8117414157133615939724) (lf 954848888546983964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 981896881167351862) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 6494001601647080685604) (lf 131407411994799) (lf 131407411994799)) (lf 981870486713761803))) (node (node (node (lf 1220741) (lf 1008906378532012043) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 123156845821992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085524113) (lf 8486484168583169130568) (lf 123709085524113) (lf 123709085524113)) (lf 3227925)) (node (node (lf 3288473613) (lf 1117012563684425818) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 119858310889524) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 7674593209172499939340) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 48930482233365) (lf 1008906378532012056) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211759) (lf 981890277923356724) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 1044936278686892054) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 14966595743) (lf 819740897712701468) (lf 14966595743) (lf 14966595743)) (node (lf 5973286983) (lf 7379562422871689527354) (lf 5973286983) (lf 5973286983)) (node (lf 974899) (lf 8560226089090658467876) (lf 974899) (lf 974899)) (lf 105562176487464))) (node (node (node (lf 352267) (lf 128655343837242) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 900819985864507432) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 1117015866581385312) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 1543675923) (lf 819740897712504856) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 128655344107578) (lf 12550824083) (lf 12550824083)) (node (lf 1576312652513787934) (lf 675621313871790100) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162443)) (node (node (lf 6862900449933387776138) (lf 1116998268757737496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 15705145396) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191)) (lf 100064886702104)) (node (node (lf 106113677910173) (lf 8043600157037493141532) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206375243971) (lf 1008918479200059450) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303956185273) (lf 1044936279760633894) (lf 141303956185273) (lf 141303956185273)) (lf 105564659515403)))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 981896881838440512) (lf 5436465223) (lf 5436465223)) (node (lf 17248821441) (lf 1044943977549987910) (lf 17248821441) (lf 17248821441))) (node (node (lf 139275) (lf 1008916274136809483) (lf 139275) (lf 139275)) (node (lf 846773498580123812) (lf 128655745876008) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 46732801122309) (lf 123151745089560) (lf 46732801122309) (lf 46732801122309)) (node (lf 136902151184567) (lf 128657088938068) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 765693306419363860) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490139)) (node (node (lf 103914386186389) (lf 1117012562409111576) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295867587) (lf 8043618185729653817398) (lf 14295867587) (lf 14295867587)) (node (lf 131407411962059) (lf 792721501253402656) (lf 131407411962059) (lf 131407411962059)) (lf 85770966990876))) (node (node (node (lf 7158066364012550996100) (lf 837769590141796363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1053965468576776220) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 954875284611039304) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 1044949469739286608) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 128657088217128) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 6051225687487578062860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408183)) (node (node (lf 100615985488019) (lf 109955995041816) (lf 100615985488019) (lf 100615985488019)) (node (lf 846779546229620890) (lf 864793387331960884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 720658407912374294) (lf 1859779) (lf 1859779)) (lf 3408241)) (node (node (lf 2214846491) (lf 128653329760284) (lf 2214846491) (lf 2214846491)) (node (lf 1468229558850879559) (lf 8265096208204882935862) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 16040911023) (lf 747687704002871332) (lf 16040911023) (lf 16040911023)) (lf 128653329661963))) (node (node (node (lf 1630343) (lf 1116992771199516683) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 102258474123304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322190992) (lf 1053965471529566280) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277079)) (node (node (lf 663569) (lf 1117015861950873696) (lf 663569) (lf 663569)) (node (lf 864788446912544912) (lf 136350985551924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853149) (lf 101164465717260) (lf 14832853149) (lf 14832853149)) (lf 3473729)) (node (node (lf 1269787) (lf 112162668757016) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 1116998268757737524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029808136231) (lf 1044917583902081046) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 999887088878043286) (lf 112160655441948) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7047159881) (lf 8265006138411358617658) (lf 7047159881) (lf 7047159881)) (node (lf 1859795) (lf 7453250308979743342630) (lf 1859795) (lf 1859795)) (lf 13691346984))) (node (node (node (lf 1400971) (lf 900825487650652224) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 1008906378532012072) (lf 129204361715875) (lf 129204361715875)) (node (lf 1531272257522515988) (lf 8265123246295321624660) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178785)) (node (node (lf 10403094675) (lf 112160655245336) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 981890283426496576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843423) (lf 828747003763834900) (lf 1843423) (lf 1843423)) (lf 3211601)) (node (node (lf 8043618172539877081226) (lf 1008916274136809496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620096835744) (lf 1035944469373550644) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1071984270166769830) (lf 1044936278955327514) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 13691314200)) (node (node (lf 123708011454621) (lf 7379535384781250838556) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 8265096210403906191418) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140754200363192) (lf 891803991590617126) (lf 140754200363192) (lf 140754200363192)) (lf 13691617291)))) (node (node (node (node (lf 1204357) (lf 13690634251) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1008918477186793500) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 8265096213702441074752) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 1044949475108126800) (lf 3350935) (lf 3350935))) (node (node (lf 253963) (lf 1117002668079775816) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 1008916274136809512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (lf 3178801)) (node (node (lf 85771907383428) (lf 102266124582936) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 1117012565899018330) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025113761) (lf 101165002588180) (lf 123710025113761) (lf 123710025113761)) (lf 3277151)) (node (node (lf 88521223348365) (lf 136355146301464) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679561) (lf 8486367065097252634678) (lf 1679561) (lf 1679561)) (node (lf 130857656139946) (lf 101165807894560) (lf 130857656139946) (lf 130857656139946)) (lf 85765396856843))) (node (node (node (lf 303109) (lf 900819985864507403) (lf 303109) (lf 303109)) (node (lf 10847144912193109418018) (lf 11543150632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6510223439) (lf 128656552296520) (lf 6510223439) (lf 6510223439)) (lf 3293453)) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1035951066443415592) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 7453178237092054122508) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 819742003734659206) (lf 123151745187864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 981886979388424244) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 6493992586751244533782) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 2080595991) (lf 864785696924631068) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 8265123229802647207990) (lf 15503777987) (lf 15503777987)) (node (lf 7449944113) (lf 7305703376888051138596) (lf 7449944113) (lf 7449944113)) (lf 11543052299))) (node (node (node (lf 1188972293469110276) (lf 954865384644313146) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 7046832169) (lf 116553870114856) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 1008922878454530132) (lf 6107603027) (lf 6107603027)) (lf 3490073)) (node (node (lf 10805715085) (lf 128658296627302) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 981884785868357686) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 1044912086343942156) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 1035930175722176536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 1008916274136809524) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 7453205266386399789082) (lf 128108608643271) (lf 128108608643271)) (lf 85763786211339)) (node (node (lf 53328528777241) (lf 1035913683047710748) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 7822320309438543102010) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147495) (lf 792724799788285990) (lf 8121147495) (lf 8121147495)) (lf 126452897726504))) (node (node (node (lf 9887580933094851559428) (lf 954868679756480523) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 112162668757032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 9150593983432754987092) (lf 14295916693) (lf 14295916693)) (lf 3326241)) (node (node (lf 12013723795) (lf 1035913683047514136) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 954873083708735560) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 828750302298767380) (lf 1827035) (lf 1827035)) (lf 3375445)) (node (node (lf 15944730714125) (lf 119860458373144) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 1035947767908483124) (lf 1630403) (lf 1630403)) (node (lf 7047274537) (lf 936833390794637338) (lf 7047274537) (lf 7047274537)) (lf 116553869885451)) (node (node (lf 1008911880453079196) (lf 8264979100320919928860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181671612) (lf 8560289140584953397286) (lf 17181671612) (lf 17181671612)) (lf 119858311290970))))) (node (node (node (node (node (lf 155653) (lf 136350985551883) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 7822320312737077985344) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181819102) (lf 101166881636400) (lf 17181819102) (lf 17181819102))) (node (node (lf 95118293049477) (lf 1035933474257109003) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511147) (lf 1116994970222805032) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966907031) (lf 1053965472737525850) (lf 14966907031) (lf 14966907031)) (lf 3211559)) (node (node (lf 1220629) (lf 100059182333976) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1117002670294368328) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 6493992585651732906004) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 981901273039798296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1117015860944044084) (lf 14161600707) (lf 14161600707)) (node (lf 7047028777) (lf 8560027928508030550048) (lf 7047028777) (lf 7047028777)) (lf 123154362794008))) (node (node (node (lf 1597575) (lf 119852807651339) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 8486457122796149047324) (lf 11611185285) (lf 11611185285)) (node (lf 14027448523) (lf 8486484164185122619456) (lf 14027448523) (lf 14027448523)) (node (lf 3383707) (lf 1071984267011932264) (lf 3383707) (lf 3383707))) (node (node (lf 9961593105864873607178) (lf 123158993625184) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449485359) (lf 119860458373160) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210304249880) (lf 7305577262904345001996) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3375413)) (node (node (lf 116558702747780) (lf 119858310889496) (lf 116558702747780) (lf 116558702747780)) (node (lf 1414164371814629402) (lf 864791188308672564) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714698912) (lf 8560226080294565445652) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490145)) (node (node (lf 6936696433977169445004) (lf 864776894657396764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1679493) (lf 1053952276181876790) (lf 1679493) (lf 1679493)) (node (lf 1648378493358686254) (lf 891800693055733792) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 954848891969896476))) (node (node (node (lf 11074117765) (lf 981884780365135883) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 13691617320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573321) (lf 1053958874459701320) (lf 123709085573321) (lf 123709085573321)) (lf 3260687)) (node (node (lf 1187857) (lf 128657490919435) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 109962706092084) (lf 4362477609) (lf 4362477609)) (node (lf 999920078253867162) (lf 7453205258689818394636) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 48930482233367) (lf 900819985864507416) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 900825483422728244) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859749) (lf 792716003695263766) (lf 1859749) (lf 1859749)) (lf 3449251)) (node (node (lf 6375858207) (lf 1008900885000749084) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 9150593966940080570422) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047094321) (lf 7674737337554715590692) (lf 7047094321) (lf 7047094321)) (lf 100059182333963))) (node (node (node (lf 1138699) (lf 1008908580441292858) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 136347495333928) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794259) (lf 128657491853402) (lf 1794259) (lf 1794259)) (lf 3277083)) (node (node (lf 14027202705) (lf 85764591550488) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 112162669690938) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034767) (lf 6493929535256949604372) (lf 53332690034767) (lf 53332690034767)) (lf 3342663)) (node (node (lf 120407060603027) (lf 981890277923356696) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 119860458373172) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 7674593216869081333786) (lf 131407143526599) (lf 131407143526599)) (lf 9060122648)) (node (node (lf 87046200935750735069642768) (lf 7379517370382741323804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1486237360290619402) (lf 9150485882748046737466) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 206716307161192) (lf 936849888703545382) (lf 206716307161192) (lf 206716307161192)) (lf 11543863348)))) (node (node (node (node (lf 286731) (lf 102263641554996) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 918844285615931420) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989769868) (lf 1053952276852965440) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105537) (lf 12348751934) (lf 2105537) (lf 2105537))) (node (node (lf 7526974222789667537028) (lf 954873081225707592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 981890277923356712) (lf 103915728511141) (lf 103915728511141)) (node (lf 14899789974) (lf 9150621011627589025888) (lf 14899789974) (lf 14899789974)) (lf 3326247)) (node (node (lf 46732801155093) (lf 13690535960) (lf 46732801155093) (lf 46732801155093)) (node (lf 828762948696850582) (lf 15705145516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457315920) (lf 7305658332095684329492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 103914654638235) (lf 1117009263874179096) (lf 103914654638235) (lf 103914654638235)) (node (lf 13758963907) (lf 7379535399074901999670) (lf 13758963907) (lf 13758963907)) (node (lf 136904835915977) (lf 8560036935707285307424) (lf 136904835915977) (lf 136904835915977)) (lf 136348502523928))) (node (node (node (lf 1335443) (lf 15703900171) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 1053962170041843740) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 8560226107782356140102) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 136353133035531) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 981901273039798312) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 8191020978444014092300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506485)) (node (node (lf 1252030384833749010) (lf 100059182432280) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 103366643826858) (lf 981884780365135924) (lf 103366643826858) (lf 103366643826858)) (node (lf 1859683) (lf 6125039690877872898070) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 8117414155484147122316) (lf 981870486713860124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468216364308684866) (lf 1008918478931623990) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16040943823) (lf 828753601907441700) (lf 16040943823) (lf 16040943823)) (lf 1008892084880637963))) (node (node (node (lf 1351813) (lf 1008906381418037302) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 15704883240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322191048) (lf 1053962172994633800) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162391)) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 123156845822004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 747674509863337996) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 5972893717) (lf 128655074705432) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 1008911876090232884) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616135) (lf 82469278171158) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 10671579287) (lf 837755296490618908) (lf 10671579287) (lf 10671579287)) (node (lf 7047028807) (lf 918839889582620730) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 1044925280483475492) (lf 811091) (lf 811091)) (lf 105557411561483))) (node (node (node (lf 614411) (lf 1116994971229945914) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 112162400288808) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 128658297159782) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 1812111379) (lf 837755296490422296) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 1116994973712973882) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576312102422429726) (lf 5903651739295679725588) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3195211)) (node (node (lf 8043492070650799079562) (lf 112163608395800) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869298094524989600) (lf 136353133035572) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071984270166999238) (lf 7453277323980437848090) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 102263909990424)) (node (node (lf 123705863954589) (lf 8264961085922410414108) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314784459) (lf 128656552181818) (lf 129207314784459) (lf 129207314784459)) (node (lf 17181909224) (lf 1071957877524906022) (lf 17181909224) (lf 17181909224)) (lf 109962706608200)))) (node (node (node (node (lf 548899) (lf 105562444922932) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1053952274437046300) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 128656552230976) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 1008916277022687304) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 112163608395816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 5682263784414951669772) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 83418980732527781374738436) (lf 15703801880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 1117009267364134996) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212113) (lf 792714904183635988) (lf 123710025212113) (lf 123710025212113)) (lf 3539291)) (node (node (lf 121506572230805) (lf 128657893621784) (lf 121506572230805) (lf 121506572230805)) (node (lf 1679555) (lf 7379562420672666271798) (lf 1679555) (lf 1679555)) (node (lf 131407411962027) (lf 8560081971703559094304) (lf 131407411962027) (lf 131407411962027)) (lf 85771235426332))) (node (node (node (lf 1089541) (lf 837769595577647158) (lf 1089541) (lf 1089541)) (node (lf 10846928735012546469922) (lf 9150593952646429409308) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16040714439) (lf 981896882375311432) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 1695883) (lf 1035944471588290644) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1117009263874179112) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 3424567)) (node (node (lf 10671546515) (lf 13690634264) (lf 10671546515) (lf 10671546515)) (node (lf 102816283967642) (lf 900822184887795764) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859747) (lf 7674566193072293806102) (lf 1859747) (lf 1859747)) (lf 3457393)) (node (node (lf 2214846487) (lf 1116978477548240924) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558850871362) (lf 8486457137089800208438) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1076488969238724782) (lf 8191102056431446442020) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116978478555529244))) (node (node (node (lf 2751668241) (lf 864793387331960843) (lf 2751668241) (lf 2751668241)) (node (lf 7046766631) (lf 105557411659816) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229322158224) (lf 9150593976835685220424) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293463)) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 900819992575541302) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305045) (lf 1044936278015803404) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 50031738724379) (lf 954865381221548056) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 112163608395828) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 6051252716781923729434) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 9060024331)) (node (node (lf 1318945) (lf 954848888547082268) (lf 1318945) (lf 1318945)) (node (lf 12101532535098593321030) (lf 8486367067296275890234) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763)) (lf 116557292929064))) (node (node (node (lf 1663115) (lf 900825487919087680) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 1035927976698888232) (lf 129205167055019) (lf 129205167055019)) (node (lf 186922681647124) (lf 9150566961834990714964) (lf 186922681647124) (lf 186922681647124)) (lf 3211553)) (node (node (lf 12013707411) (lf 954848888546885656) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 1008911881190768704) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321375) (lf 693635712381304852) (lf 15101321375) (lf 15101321375)) (lf 3244369)) (node (node (lf 1286173) (lf 1035937872303685656) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 128657088217140) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1071983720075411622) (lf 909811792090742810) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 13690404875)) (node (node (lf 123708011454609) (lf 918836589034422300) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634004080183119200394) (lf 8486457139288823463994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105565) (lf 936839987864404006) (lf 2105565) (lf 2105565)) (lf 116559775957003)))) (node (node (node (node (lf 1335429) (lf 116557292929076) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 128656551936028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 8486457142587358347328) (lf 7449731147) (lf 7449731147)) (node (lf 3449251) (lf 122058139484248) (lf 3449251) (lf 3449251))) (node (node (lf 385035) (lf 116561923858516) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1035937872303685672) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 6272559594774731063308) (lf 66526963769417) (lf 66526963769417)) (lf 3211569)) (node (node (lf 954848892909928580) (lf 105564659515416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 1117015864433901664) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490593) (lf 81369766543380) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 103914654638229) (lf 94568469299228) (lf 103914654638229) (lf 103914654638229)) (node (lf 1745097) (lf 918844287360761910) (lf 1745097) (lf 1745097)) (node (lf 130857655943338) (lf 1044936279357980704) (lf 130857655943338) (lf 130857655943338)) (lf 85771235524636))) (node (node (node (lf 1409392645) (lf 900819990360948790) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 100067101294632) (lf 100617059360931) (lf 100617059360931)) (node (lf 6510223433) (lf 1117004871196672072) (lf 6510223433) (lf 6510223433)) (lf 3326221)) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 128657893621800) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 693631314334793740) (lf 122610245066907) (lf 122610245066907)) (lf 3440955)) (node (node (lf 18143619768341) (lf 126450682724376) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 1008908577555300404) (lf 12953559213) (lf 12953559213)) (node (lf 15772442819) (lf 6494001593950499291158) (lf 15772442819) (lf 15772442819)) (lf 3252619)) (node (node (lf 4228112411) (lf 900814493943660572) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 8486484158687564480566) (lf 15503843527) (lf 15503843527)) (node (lf 7449747505) (lf 792723700276658212) (lf 7449747505) (lf 7449747505)) (lf 11543863336))) (node (node (node (lf 1188989885655154692) (lf 954865381221548043) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 10920940892388331929636) (lf 119852807651368) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1745107) (lf 1035944476218802260) (lf 1745107) (lf 1745107)) (lf 3522841)) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1035927981396901942) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 5682272796012252938260) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 128655343173656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 1035937872303685684) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 720660608680460314) (lf 128108608643239) (lf 128108608643239)) (lf 85771235328024)) (node (node (lf 53330676293661) (lf 128653329858588) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077641) (lf 8043681238323460374586) (lf 15638077641) (lf 15638077641)) (node (lf 8121147447) (lf 8560081975002093977638) (lf 8121147447) (lf 8121147447)) (lf 126453166161960))) (node (node (node (lf 1206973497100812292) (lf 954868683447631936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913991695816810634) (lf 954865381221548072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120960574963860) (lf 1053968770869805140) (lf 120960574963860) (lf 120960574963860)) (lf 3195173)) (node (node (lf 14161207443) (lf 128653329661976) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 981894681473007688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070879) (lf 720657308400746516) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 18143888187405) (lf 123158993305624) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 128657490919476) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 1044919782925336602) (lf 66527500754985) (lf 66527500754985)) (lf 116557561364504)) (node (node (lf 8265006124671624773776) (lf 9150422815860589019164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14027432139) (lf 9150593969139103825978) (lf 14027432139) (lf 14027432139)) (node (lf 17248936159) (lf 101166478983210) (lf 17248936159) (lf 17248936159)) (lf 123156845821963))))) (node (node (node (node (node (lf 286725) (lf 136350985707640) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 14832771277) (lf 8043681241621995257920) (lf 14832771277) (lf 14832771277)) (node (lf 1949918) (lf 1044936280431722544) (lf 1949918) (lf 1949918))) (node (node (lf 112711552835717) (lf 128655745875979) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 900825483422728232) (lf 97318390292621) (lf 97318390292621)) (node (lf 14899888326) (lf 9150593986731289870426) (lf 14899888326) (lf 14899888326)) (lf 3227943)) (node (node (lf 29139004465171) (lf 102258474024984) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 116561924161620) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018337) (lf 738671708655091732) (lf 53332690018337) (lf 53332690018337)) (lf 3178841)) (node (node (lf 1279039888305586188) (lf 1008922871206674456) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 1117019159478976564) (lf 15235342531) (lf 15235342531)) (node (lf 66527500509225) (lf 6494001599448057430048) (lf 66527500509225) (lf 66527500509225)) (lf 123154631229464))) (node (node (node (lf 1204363) (lf 119856096297012) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1053958871506911260) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448519) (lf 1053962172457762880) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 108857557303358) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 126457528238091) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 123158993305640) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987383320) (lf 7453151215494289850380) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3391797)) (node (node (lf 1237015) (lf 123156845821976) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 900819985864507444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564941984) (lf 1044916484390453268) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 900805692213231644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1745029) (lf 9150485880549023481910) (lf 1745029) (lf 1745029)) (node (lf 16040943847) (lf 936836689329520672) (lf 16040943847) (lf 16040943847)) (lf 954848888546885643))) (node (node (node (lf 1155205) (lf 981884783653765174) (lf 1155205) (lf 1155205)) (node (lf 1035927981061849222) (lf 116559775957032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (lf 3293455)) (node (node (lf 139277) (lf 1117012563415990362) (lf 139277) (lf 139277)) (node (lf 11215908654132681310224) (lf 13691617332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999920078253801626) (lf 720652912099065868) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 5972893719) (lf 112162400288792) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244527) (lf 112163071459380) (lf 35738356244527) (lf 35738356244527)) (node (lf 1908901) (lf 101165136592918) (lf 1908901) (lf 1908901)) (lf 3473785)) (node (node (lf 10805829787) (lf 128654404452380) (lf 10805829787) (lf 10805829787)) (node (lf 5436416071) (lf 9150620988537844842550) (lf 5436416071) (lf 5436416071)) (node (lf 1657385142991847472) (lf 891802892078989348) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 102258474024971))) (node (node (node (lf 106507) (lf 1035930175722176523) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 837769590141796392) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 1117012568046501978) (lf 1728707) (lf 1728707)) (lf 3293467)) (node (node (lf 936845490254913676) (lf 94568469200920) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388627) (lf 954865387127341114) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 828744804740546580) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457353)) (node (node (lf 120409073885339) (lf 1008911876090232856) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 123158993305652) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 747682206444732442) (lf 131407143526567) (lf 131407143526567)) (lf 9328558104)) (node (node (lf 87046201075363972919820304) (lf 918834390011133980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175256455500754599946) (lf 954875283671515194) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 206716307161176) (lf 101166210547750) (lf 206716307161176) (lf 206716307161176)) (lf 100067101294603)))) (node (node (node (node (lf 548875) (lf 102258474123275) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 7822320292945868685340) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 9150485886046581620800) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 127555697705022) (lf 17249018081) (lf 17249018081))) (node (node (lf 7527046280383705464964) (lf 954873077803057163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1008911876090232872) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059885166742) (lf 1117021365481701472) (lf 122059885166742) (lf 122059885166742)) (lf 3457321)) (node (node (lf 29139004465157) (lf 116553870016536) (lf 29139004465157) (lf 29139004465157)) (node (lf 101167352037526) (lf 136353133461624) (lf 101167352037526) (lf 101167352037526)) (node (lf 1585320401457315872) (lf 7674593213570546450452) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 121506840682651) (lf 1008926169741606936) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295834819) (lf 918836590779252790) (lf 14295834819) (lf 14295834819)) (node (lf 16712016073) (lf 765699903489130528) (lf 16712016073) (lf 16712016073)) (lf 136347495104523))) (node (node (node (lf 1597587) (lf 136347495333899) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 9150566931048665137180) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 1044943972181147718) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 981901273039798283) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1008922871206674472) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 8559955859918876213260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522869)) (node (node (lf 1252030385236410391) (lf 102258474123288) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 103366643826842) (lf 1008906378532012084) (lf 103366643826842) (lf 103366643826842)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 1008892084880736284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736546106405347394) (lf 128656552149046) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16040943791) (lf 7305658340891777351716) (lf 16040943791) (lf 16040943791)) (lf 1008892087766876188))) (node (node (node (lf 1237127) (lf 1035927976698888203) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 136350985551912) (lf 2751782949) (lf 2751782949)) (node (lf 8265082710607389065360) (lf 9150566955237920948296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211543)) (node (node (lf 270353) (lf 1035951066443415563) (lf 270353) (lf 270353)) (node (lf 105564995961004) (lf 126455380754484) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853205) (lf 7453250294686092181516) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 5972959257) (lf 864793387331960856) (lf 5972959257) (lf 5972959257)) (node (lf 96111964126363120197550110) (lf 1035933474257109044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 891795195497594902) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 14966579355) (lf 864776894657495068) (lf 14966579355) (lf 14966579355)) (node (lf 5973352521) (lf 7822284280641524072506) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 8560289139485441769508) (lf 679987) (lf 679987)) (lf 109960223064104))) (node (node (node (lf 1155211) (lf 1116994970222805003) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 954863182198259752) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 1117019165116268646) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 1812127763) (lf 864776894657298456) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 900825490133680192) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 6051225691885624573972) (lf 15101321435) (lf 15101321435)) (lf 3342667)) (node (node (lf 8043618172539944263818) (lf 954873077803057176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620096901296) (lf 981901273039798324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1071984270166999206) (lf 936849887898239002) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 109960223064088)) (node (node (lf 106113677893777) (lf 9150404801462079504412) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314800843) (lf 1117004870257147962) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181909176) (lf 91265371193382) (lf 17181909176) (lf 17181909176)) (lf 109962706092043)))) (node (node (node (node (lf 1106053) (lf 109960491499572) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 1117004870659801152) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 1044946176573243466) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 1035937874518523976) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 954873077803057192) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526426865737) (lf 5903624713299868942348) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 117108525670547) (lf 136347495235608) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1008926174841929818) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212065) (lf 101165002375188) (lf 123710025212065) (lf 123710025212065)) (lf 3162463)) (node (node (lf 103914386186381) (lf 1117015860944044056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1745091) (lf 7822284278442500816950) (lf 1745091) (lf 1745091)) (node (lf 131407411765419) (lf 891813892027105312) (lf 131407411765419) (lf 131407411765419)) (lf 94568469200907))) (node (node (node (lf 106501) (lf 864791188308672523) (lf 106501) (lf 106501)) (node (lf 10847144907794660253730) (lf 9150620974244193681436) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 16040845519) (lf 1008918480139583560) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 1302663) (lf 1035944469373550603) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350171) (lf 6272586616372495335436) (lf 122610379350171) (lf 122610379350171)) (lf 3522871)) (node (node (lf 12282159251) (lf 116553870114840) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 112162668757044) (lf 12953559227) (lf 12953559227)) (node (lf 15772475619) (lf 720658409657204758) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 4228128799) (lf 94568469397532) (lf 4228128799) (lf 4228128799)) (node (lf 13893181639) (lf 1053958873251741750) (lf 13893181639) (lf 13893181639)) (node (lf 909393) (lf 8560036937906308562980) (lf 909393) (lf 909393)) (lf 1116978477548142603))) (node (node (node (lf 4899282961) (lf 900822189384204346) (lf 4899282961) (lf 4899282961)) (node (lf 3288670245) (lf 109955995041832) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229187940496) (lf 1117021363871088712) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326231)) (node (node (lf 5436088337) (lf 1117015862219309152) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 112162401255478) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305037) (lf 909804096448970764) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 50031738740763) (lf 981886979388424216) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 954873077803057204) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 6125039693076896153626) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 126452897726475)) (node (node (lf 53330676293663) (lf 981870486713958428) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399367) (lf 9150449853951027707962) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 7305703377987562766374) (lf 1728691) (lf 1728691)) (lf 119855827861544))) (node (node (node (lf 1155085) (lf 112163071459339) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 1116992771199516712) (lf 129205167022243) (lf 129205167022243)) (node (lf 186922882998292) (lf 8486511196778003169364) (lf 186922882998292) (lf 186922882998292)) (lf 3244321)) (node (node (lf 14161191059) (lf 981870486713761816) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1116998272247857216) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 6051252713483388846100) (lf 15101321375) (lf 15101321375)) (lf 3260753)) (node (node (lf 18143888236565) (lf 128656282812440) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 1117009263874179124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 7453376403172240179226) (lf 1908841) (lf 1908841)) (lf 13691346968)) (node (node (lf 864779649745649808) (lf 7822257242551085383708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634058124478226456714) (lf 9150539925943575281722) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105533) (lf 8560226090190170095654) (lf 2105533) (lf 2105533)) (lf 116559776407636)))) (node (node (node (node (lf 1597573) (lf 116553870114827) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1117004868243882012) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1053958873922830400) (lf 6375989319) (lf 6375989319)) (node (lf 3482023) (lf 127555697705048) (lf 3482023) (lf 3482023))) (node (node (lf 647179) (lf 116561923440651) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 128656282812456) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 6493920523659648335884) (lf 53332287234073) (lf 53332287234073)) (lf 3244337)) (node (node (lf 116558702747794) (lf 109962706092056) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 1117019162968784998) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 7674737328758622568468) (lf 123709890896033) (lf 123709890896033)) (lf 3342687)) (node (node (lf 121506840682645) (lf 85765396955164) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646725) (lf 7822320307239519846454) (lf 1646725) (lf 1646725)) (node (lf 129207784521898) (lf 1071957877122252832) (lf 129207784521898) (lf 129207784521898)) (lf 819740903416971292))) (node (node (node (lf 2483134469) (lf 112162400288779) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 102266124582952) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223377) (lf 8043735289215570313288) (lf 6510223377) (lf 6510223377)) (lf 3162383)) (node (node (lf 1695903) (lf 1008926169741606923) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 136355146301480) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 6051252709085342334988) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 1677910037) (lf 15703900184) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 1035930175722176564) (lf 12953559197) (lf 12953559197)) (node (lf 15772442787) (lf 828753600967917590) (lf 15772442787) (lf 15772442787)) (lf 3375481)) (node (node (lf 6375596059) (lf 112161730035740) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 1053962171786674230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 860241) (lf 8560081973902582349860) (lf 860241) (lf 860241)) (lf 9060122664))) (node (node (node (lf 1188989886728896516) (lf 954865384912748602) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1400875) (lf 123151745187880) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 128657089200212) (lf 14698586323) (lf 14698586323)) (lf 3162395)) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 128655075672118) (lf 3557187603) (lf 3557187603)) (node (lf 14832738461) (lf 5903633724897170210836) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 102815008792731) (lf 1116994970222805016) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171377) (lf 128656282812468) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 7453223280784909303834) (lf 131407277777095) (lf 131407277777095)) (lf 9060024344)) (node (node (lf 53330676293657) (lf 1116978477548339228) (lf 53330676293657) (lf 53330676293657)) (node (lf 127557309112518) (lf 8265042167208377647162) (lf 127557309112518) (lf 127557309112518)) (node (lf 7986798647) (lf 101166210334758) (lf 7986798647) (lf 7986798647)) (lf 15704612904))) (node (node (node (lf 1206980094371930122) (lf 981890280943468608) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8633913990596238000266) (lf 981886979388424232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14967005383) (lf 9150621005030519259220) (lf 14967005383) (lf 14967005383)) (lf 3227941)) (node (node (lf 12013756563) (lf 1116978477548142616) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1008916279237279816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827023) (lf 7674566191972782178324) (lf 1827023) (lf 1827023)) (lf 3424597)) (node (node (lf 10477894764999764770828) (lf 126457528238104) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728707) (lf 1117012562409111604) (lf 1728707) (lf 1728707)) (node (lf 57731273269289) (lf 6125057710773940551712) (lf 57731273269289) (lf 57731273269289)) (lf 119855827861528)) (node (node (lf 1008911880453079184) (lf 7379562406379015110684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121510062301387) (lf 9150620990736868098106) (lf 121510062301387) (lf 121510062301387)) (node (lf 17181819102) (lf 1044936280029069354) (lf 17181819102) (lf 17181819102)) (lf 123156846174304))))) (node (node (node (node (node (lf 548869) (lf 100059182432267) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1053947876390469660) (lf 2886000675) (lf 2886000675)) (node (lf 14027432077) (lf 8265042170506912530496) (lf 14027432077) (lf 14027432077)) (node (lf 2105593) (lf 936845485422542896) (lf 2105593) (lf 2105593))) (node (node (lf 112711552966797) (lf 1116998269764829248) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 112163071459368) (lf 95119232770189) (lf 95119232770189)) (node (lf 14899888278) (lf 9150621008329054142554) (lf 14899888278) (lf 14899888278)) (lf 3260711)) (node (node (lf 29139004497941) (lf 105557411561496) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167352135846) (lf 119860459044954) (lf 101167352135846) (lf 101167352135846)) (node (lf 53332689952801) (lf 6494001592850987663380) (lf 53332689952801) (lf 53332689952801)) (lf 3227993)) (node (node (lf 88521223397525) (lf 1035944469373550616) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 136355146301492) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 828753601639006240) (lf 16712016103) (lf 16712016103)) (lf 126452897726488))) (node (node (node (lf 1335435) (lf 123154631229492) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 9150566950839874437184) (lf 14966989007) (lf 14966989007)) (node (lf 3211529) (lf 127550328864830) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 15705145355) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 15705145384) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 10256632915856673923090) (lf 15704883224) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 103916399648939) (lf 112162400288820) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564843680) (lf 1071938082557329428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3539297)) (node (node (lf 8117414157133615939732) (lf 112160655343644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954875284611940484) (lf 954875283403079734) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407411994831) (lf 1044923081460219936) (lf 131407411994831) (lf 131407411994831)) (lf 954848892238331932))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 119858310889512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724066449) (lf 8265123239698251857992) (lf 114912724066449) (lf 114912724066449)) (lf 3326223)) (node (node (lf 2214731789) (lf 1117012562409111563) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 116559775957044) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 828753600296828940) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 2214797333) (lf 954863182198259736) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244511) (lf 954868679756480564) (lf 35738356244511) (lf 35738356244511)) (node (lf 15571108004) (lf 101165136805910) (lf 15571108004) (lf 15571108004)) (lf 3506553)) (node (node (lf 10805829783) (lf 1116987276057837596) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 1117021362663129142) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 936838888352776228) (lf 974931) (lf 974931)) (lf 102263909990440))) (node (node (node (lf 221195) (lf 128655343173643) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 864791188308672552) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728659) (lf 128657894506592) (lf 1728659) (lf 1728659)) (lf 3375389)) (node (node (lf 1204243) (lf 85765396856856) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 981886984891613242) (lf 12550824099) (lf 12550824099)) (node (lf 1576312652513886238) (lf 675621312126959636) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3490121)) (node (node (lf 120409073868947) (lf 128655745875992) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 126457528238132) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 828755800259641370) (lf 127008828350631) (lf 127008828350631)) (lf 100064618266648)) (node (node (lf 87046201075363972919787536) (lf 7822239228152575868956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410282221763) (lf 981896881435787322) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307046488) (lf 999900283486847014) (lf 206716307046488) (lf 206716307046488)) (lf 102266124582923)))) (node (node (node (node (lf 286739) (lf 102263909990452) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8043681221830785957916) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 954875284074168384) (lf 5436465227) (lf 5436465227)) (node (lf 17249018049) (lf 936857586492899398) (lf 17249018049) (lf 17249018049))) (node (node (lf 7527046286980775231620) (lf 1008916276754251848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 1035933474257109032) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 1117021365884354662) (lf 53332287332425) (lf 53332287332425)) (lf 3162411)) (node (node (lf 46732801187861) (lf 119852807553048) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617260679318) (lf 1008922876307046484) (lf 100617260679318) (lf 100617260679318)) (node (lf 1585320401457250336) (lf 747678907909849108) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987)) (node (node (lf 86322065875085) (lf 128657490919448) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646787) (lf 7822257256844736544822) (lf 1646787) (lf 1646787)) (node (lf 136355080093896) (lf 828759099197227040) (lf 136355080093896) (lf 136355080093896)) (lf 136348770959384))) (node (node (node (lf 1597603) (lf 136348770959412) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 8486511165991677591580) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 1117021363334217792) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 936859779073704010) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 1035944469373550632) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 8781316788803793485836) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359031)) (node (node (lf 1252030385236402194) (lf 105557411659800) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 103366643761306) (lf 1116992771199516724) (lf 103366643761306) (lf 103366643761306)) (node (lf 1925347) (lf 828750302432985110) (lf 1925347) (lf 1925347)) (lf 3309935)) (node (node (lf 1302559) (lf 1035913683047612444) (lf 1302559) (lf 1302559)) (node (lf 1468229558448218178) (lf 1117004869988712502) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16040911055) (lf 7674593222366639472676) (lf 16040911055) (lf 16040911055)) (lf 1035913683047514123))) (node (node (node (lf 1368199) (lf 128655074705419) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 100059182432296) (lf 3288670247) (lf 3288670247)) (node (lf 941365585509941392) (lf 8486511190180933402696) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227927)) (node (node (lf 401425) (lf 128657893621771) (lf 401425) (lf 401425)) (node (lf 97318457409680) (lf 15704883252) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853197) (lf 936849886958714892) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 10330573015638421454868) (lf 900822184887795736) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732417495893667069982) (lf 128655745876020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731273252903) (lf 936831191771381782) (lf 57731273252903) (lf 57731273252903)) (lf 3416479)) (node (node (lf 14966579351) (lf 900805692213329948) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 8043645209526441345082) (lf 7047094345) (lf 7047094345)) (node (lf 1666396739890462770) (lf 828755801064947750) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109960491499560))) (node (node (node (lf 1269899) (lf 1116994971498381370) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 981884780365135912) (lf 102816082649251) (lf 102816082649251)) (node (lf 186922882998354) (lf 136355146989688) (lf 186922882998354) (lf 186922882998354)) (lf 3522845)) (node (node (lf 10134659219) (lf 900805692213133336) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 954868685662224448) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321435) (lf 6125012668180596998164) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 8043618171440365453450) (lf 981894675969933336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620096901280) (lf 1008922871206674484) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1044962122311188646) (lf 101165405241370) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 109960491499544)) (node (node (lf 123705863938193) (lf 7084387479601361141788) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314768067) (lf 8043735281518988918842) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712007864) (lf 7674737338654227218470) (lf 16712007864) (lf 16712007864)) (lf 109962706640968)))) (node (node (node (node (lf 1138821) (lf 13691314228) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 954875281658249244) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 8043735284817523802176) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 114361558040656) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 128656283328584) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 981894675969933352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972287513) (lf 6051198665889813790732) (lf 48933972287513) (lf 48933972287513)) (lf 3309867)) (node (node (lf 117108525670533) (lf 11543150616) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 128657491591258) (lf 16644513974) (lf 16644513974)) (node (lf 141302345490641) (lf 936849887495585812) (lf 141302345490641) (lf 141302345490641)) (lf 3211615)) (node (node (lf 121506572230797) (lf 1117019159478976536) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867593) (lf 8043645207327418089526) (lf 14295867593) (lf 14295867593)) (node (lf 130857656139978) (lf 936849888300892192) (lf 130857656139978) (lf 130857656139978)) (lf 85770967089180))) (node (node (node (lf 172037) (lf 900819990092513334) (lf 172037) (lf 172037)) (node (lf 10847144912193109426215) (lf 1117021360918298652) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1712209) (lf 1035940077903855688) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 1433735) (lf 128657088217099) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439131) (lf 828747003226963980) (lf 121510733439131) (lf 121510733439131)) (lf 3359035)) (node (node (lf 12282224791) (lf 119852807651352) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 954865381221548084) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 8560009908611962896406) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 6375612447) (lf 819749700650844188) (lf 6375612447) (lf 6375612447)) (node (lf 15503794375) (lf 9150539923744552026166) (lf 15503794375) (lf 15503794375)) (node (lf 7449944145) (lf 828759099465662500) (lf 7449944145) (lf 7449944145)) (lf 1116978478823964700))) (node (node (node (lf 4899282969) (lf 112162668757003) (lf 4899282969) (lf 4899282969)) (node (lf 7046766629) (lf 13690634280) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 981901280690258004) (lf 1728595) (lf 1728595)) (lf 3424537)) (node (node (lf 5436219409) (lf 128658296324107) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 954863188104085558) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 936825694213242892) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 1008908577555300376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 981894675969933364) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 828750302701420570) (lf 131407277777123) (lf 131407277777123)) (lf 85770966892568)) (node (node (lf 35736342732825) (lf 1008892084880834588) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 918844287629197370) (lf 15638012103) (lf 15638012103)) (node (lf 15168323762) (lf 7674638259462424887334) (lf 15168323762) (lf 15168323762)) (lf 123154362794024))) (node (node (node (lf 9887580933094851559428) (lf 954868683179196480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 900822184887795752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804051) (lf 1053965472334872660) (lf 14832804051) (lf 14832804051)) (lf 3277089)) (node (node (lf 10403111059) (lf 1008892084880637976) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 112163609215048) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070927) (lf 6125039689778361270292) (lf 14967070927) (lf 14967070927)) (lf 3342673)) (node (node (lf 18143888236557) (lf 1117002666804314136) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 7674755346455666966554) (lf 8121032807) (lf 8121032807)) (lf 116557292929048)) (node (node (lf 1008894837821505680) (lf 8043618171436002656284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634058123378647646346) (lf 8265123232001670463546) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810621) (lf 1044926379995103270) (lf 1810621) (lf 1810621)) (lf 119858310889483)))) (node (node (node (node (lf 1204359) (lf 116557561364532) (lf 1204359) (lf 1204359)) (node (lf 1315073083908046852) (lf 8043735265026314502172) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 130854232637528) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 116561923891284) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 828743704692031500) (lf 66526963769369) (lf 66526963769369)) (lf 3260721)) (node (node (lf 116558232961156) (lf 13691617304) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 136355146727544) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 891794095985967124) (lf 141302345375905) (lf 141302345375905)) (lf 3408225)) (node (node (lf 103914654638221) (lf 819740897712603164) (lf 103914654638221) (lf 103914654638221)) (node (lf 1745101) (lf 8265042165009354391606) (lf 1745101) (lf 1745101)) (node (lf 1071985919098699946) (lf 87966836310048) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 837755296490422283))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 105564659515432) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396644407632502259728) (lf 8265096218100487585864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3211535)) (node (node (lf 1695919) (lf 1008926172627337306) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 100067101294644) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410684874907) (lf 6125039685380314759180) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 48929945346069) (lf 136347495333912) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 128655343173684) (lf 12684992669) (lf 12684992669)) (node (lf 1908963) (lf 747680007421476886) (lf 1908963) (lf 1908963)) (lf 3408249)) (node (node (lf 4228112407) (lf 954857689472204828) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 860209) (lf 101166076330020) (lf 860209) (lf 860209)) (lf 3489988619))) (node (node (node (lf 1188989886728962052) (lf 981886979388424203) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 10994520702000933650442) (lf 126450682724392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916739) (lf 1117009269511618644) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 11879587985) (lf 136355146301451) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1116992774689718326) (lf 3959873587) (lf 3959873587)) (node (lf 8265136760400524181660) (lf 6124994653782087483412) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260743)) (node (node (lf 120407194837147) (lf 900825483422728216) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171361) (lf 1117002666804314164) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 828753601236353050) (lf 131407277777063) (lf 131407277777063)) (lf 11542921227)) (node (node (lf 53330676293649) (lf 6863008536317934354460) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 8486403096093294919738) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929)) (lf 136348502523944))) (node (node (node (lf 95118293082253) (lf 981890277923356683) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 1008908577555300392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14967005335) (lf 1117021364676395092) (lf 14967005335) (lf 14967005335)) (lf 3309861)) (node (node (lf 14161240211) (lf 11543052312) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1035937877001551944) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826975) (lf 720657310145576980) (lf 1826975) (lf 1826975)) (lf 3473749)) (node (node (lf 1279039888305635348) (lf 15705145368) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1859779) (lf 1035951066443415604) (lf 1859779) (lf 1859779)) (node (lf 8121032777) (lf 6493992592248802672672) (lf 8121032777) (lf 8121032777)) (lf 119852807421963)) (node (node (lf 1008911880453062800) (lf 7822284264148849655836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832738507) (lf 1117021362931564602) (lf 14832738507) (lf 14832738507)) (node (lf 2097390) (lf 8560199070791429079082) (lf 2097390) (lf 2097390)) (lf 126455380754443))))))
set_option maxRecDepth 524288 in
private def p32582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e07880309f33013c0e3830302713e5e0e380c08c870edc24440a38146190c396871909c91a4634882629c8f01c47234f958c86028a7c9c0e3084a03027c8c0e31eab109c06046198c3201ea327c2b505a5190605186410e76193c7aa81269f1f01a477846dd8146190439d86dd1ebd3e3636c86249f1701ac30b8f629f131b5c36a835a9e673ccc0f343e586ee0f92340c68101453e1e1528ec09f0b038c7c04f838db61bae3a686ea9f0301c415880c087eb01cc1fa463d814618f43a5862500ba00147614f7f81be07da7bec0a30c7a19043a5873b0c4a1b747bdc05b1ef3001c1d543f980e60fe27bbc04f056603027bac0611ee73c4c0f34f6b8376019c7b54f71815a3dbe05f82ce9edb0bdc7654f6b81da0bdc7784f698146190439d86dd1e013d9e01a807a9ecb02b41694f53819e105c7a94f63881e0ddc7b0c3c507593d767ae80a29ebf0f141d84f5d8c823d6e788805c8c8f191c0514f59828204a27abc0a901760b3a7aac2f504813d4e12c83cb0c293cae31e80a29d873b0c11a468980ee3cac3444f51849a00e402c4f4f82820334127829f1d953d360d780a901760d3c7a5c35305a53b2e77e871b0d1208cc00780051d953bf631686531df91a0634082369e93050409646c58e5a1b1276ac0a31daa079a7a3c0a901760b4a330cef90cc13d1638d86969dc301c477046e38d921b8a7a1c1991ced3d06363871b0cc9186630c80a29e7f082c112463f8c7e028a28fc0a3087e147c31e4f3d9e4e0d6a79dc0db05953ce6062807700b63cde78886349e6b03b4093425f863e097a399c04f0e651a36034825e84b7096c34687448d731d3c35c4f339df219d2798c72d0d293c8606d8f209e5f037c169463b8dee1b2431d4f2d8d2e3cae38d86389e530acc1694f0980da036c1468f089e4f1d043674f259e4624f45b9810913b53c8e791810702162892791c989021e23ea790c28d059d3c7e15982408d1b1cd43464eb388b21264759461f8c3e1c02399c2b30e653c7676786928e1b1d3c38642518bb6178c17c825106ad3a8e16183568d6f3a8c35b47418e861d02322c64501451bee3a786fa8d330b6c177468f8d1e1a64162462386ae188c35b4f1b85b60bb275ec0d91d793b6621480c08d23028c76c86909e331d2c3474f17840e154411c4f158e761a12789c6751e231cec3144f0f82820782786c7510d6d3c2e75485e28c671d343194f098086022277ac069040e3c0c13086831ddb1d3434846819dea1a1230cc63d0e9618c230bc6e30146186432346138d021a2430986170c4a1b847764f078c82028a30ac0a30c7a190430986150c4a1b74776ceed00b93c1639d86dc9e07081c11a4f018aa23bfe1bb83b29dfb016400181268d3701dc16286330e9a1a6a77dc0730846030277bcef701453bce77980a29df31cec3274ef78c9e3bd639d86409de7190c73481269de3028c3208eef8c2a193c09746a18c2e1a82776c00707593af603681991d79192e3a5864a9dd700e406681411dd3016475fc0a31d7e1892773c72d0cc53b1e76386809dcb06e40934ee38e961a0232fc74d0cbd3b86105827e8db31d2c36c4edf8146190476ec6150dba0eaa76dc0a30cbe3b663a6863e9daf19c40f14ed59d7e19c20b6c06f02d93b4e0768ed181461904767c6150c9e04a2766c0ef02711946328872d0d0d3b2e09380591d93192c763c74b0c493b1630b86889d871a2405186170c8905c603781709d83081c119417181ee05c275fc74b0c793af602080888e670824120461d8c3a1cca75dc01d005e089275cc06f02e13a0e1d484888d6b126c21d857f1d05188631086b49d3b3a7435b4eb7842608542eb4eb58b1617aa759c4711d631c042f2861f8c3e1d1a757c1d90a193ab60a9817e9d57138421d850a9d233a4435b4ea98e7e1a963a786a48c371d0430d86cf06ad3a9e30783110bd91b2e10780308c47188c3654ea583ba0d62751c6230d960d62750c35905f63a7e36586af8ea21aba74ec7510d453a6e33586fd8e861bf2385c70b0ea2199a74cc0fd0bad196630f86589d2f1c4439286bc9d2b1d443854e938e163a463a8873c9d1f07c42944e8d865a0cbc17382789d1719ac353c7430d4d3a2610c82b904f13a1e19e85f89d0b0adc13c4e838bc23a0628584558e821d0c390444b889602b422a4e7f803200b41d34e7d841a082c1984e7b890611f4080451d8702147273cc07308560e041fc4e7781de046234cc74b0d3139d619b83308d831d2c3604e738c1639c619d85f89cdf02b405e81f69cdb001c001841107820eac0948e6b8dbe39a639686509ccf0ef4732c5590bad398e05980b90061083e106820f0bad39862e884868be3183c2f84e5f838e07da38ac74b0e2907fe077811a83f307fc05481f897ab2bd419b8bd49cbb146472dc42708a5396605d81fa9caf037c72ac36305a5147e3a586ee8a3b01cc21583f08a2f147c28e85f88a27145c28985f88a2b07240fa81f70c2214542fc4e5180e60dec7284e53884a01441ea8379077939461fd842307e1393e26e8e4d867e17e2725c33d1c9313742fc4e47857209ea722c21104ed390e26a85f89c8317540e583089c7f03d407f81a69c7b03fc0b54e3b8b0a126c2f344618bb6179222fc45f08c200c271cc5e50b920bb271bc2df06860c8271ac211056e0922719c43b18d1) (ReplayFast.packedGroup 6 0x17242f2506580ce01a416b82e120a5418e2908609119a181c46d806700d6115c258870f0dfa418422d88b4a0c31244237505f91ae118c29085f309820fac452505d88ba130282dc165209b118c26148298b4217f2290c8a50a421c4c35f8829119a13543ff85f900ce01a419b904ca0ab0cdc2fc41ef9e4e0d620f5c1ef03d60302290c52120aa230282cc10f0305415641488cd09de1802290c829119a4154033806b095e12c42708457090a394c290505580ce01ac26584d320b120a682a88290f5e137445250599182410c45a4829a0aa019c035860109c220a43338e95095e230426788a49053019c03281831052043c45a84d91149415682c886520aa1ebc03380690ffe39cc414888305b6411c1928f0d0ccd41662fc83370ffd415e1368598a0ab17e419f87fea0a70c94432505189f21802827c26d06554136432882920970b6c1925049841609e2823c06700ca41160ed8180a087116425850418dc23c147628f07001608d281fc06b08361ba281ec06d01b2030281dc2eb207300641125037899e131a81ac045011540ce18f83509fd703847f550318c661b6a817c377079640b61d68f559f1a0172735c1c901c23d523a5c74b1cd604ba39dc03b018e40b439d864b0c6140b60bd8078a05714d42cb502985420d5432286c70699409e26b81aca04b3e3402d44f789ee408e23184c0a043072c07b81688a4f12ec71e45238a4e17cc291501f88b6083a80ec1cb0271406e0df82f7024d406623184cb09da130280bc0f1038a061c0b4501581c60b3a331c53d0cc5404e26d85f8a02318342fc4383870a0e0c2eb500f8dc60eaa348c069054e0c7c3484ec79d8e08d279ac2f71e6a1944119500d86fe0e9a805c1a120160d861b483610bf1402e0cf851705a60b5405f808708a1402621283bca00f047c26d81a89fe7037c7f94f5184063d447638232a00b038c169500387ae0ef2800c4130dd13ffe15a85fe9ffb14640fe4ffb86ba17e27fcc6091fef13c43004ff3838e3fca7fac1cf02713fce1b181f49d3f3a7c1ab4ff182f201e27f7c2b5059d3e5e0268f969fdb02ec0fa4f539ea6016a7f5c51903f53fa630585fe9fcf13642fc4fe5863e06ec0ab4263840a098a7f1c5350b393f86284843e9fbf078c7eec0790c6619ca7edc2f5046d3f66297859c8c93192431a4fd7879a14240308f1303c53f567a980589fa70b6c1904cd5829233527e8c6250c963ef27e7c2ed0d4a1b341ab4fcd8a12078a78ec0ed1e393f2e212844c851f0a3c2fc4fc986f20e9a7bcc6e90c8e18943718f7900b93b5e3748ed69cfb39f41124fc782e604627e2c1290cc205627e1c02104493d9e7b380609f8310cc79cc37907791a4e79c86929f7f145c0fe4fbd837203b40944fbb88660302131c26304c13ee6377843e9f6f0f5c7334fb581ea175a7d9c0dd080e023278ecf1d04c11a3e03482050d1d3ec63268faf8c6601ea1bfc37f1f5b0df42eb4fa3837a1ba27c9c0591d923b927c5c6070bd93dae30484f10bf93d9e312864b02513d8635786a29eb30a7c125869b819200f434d4f538c4e18cc03c4f4f8d0e39a40974f399e2a3e1a795c1411dc93bd6076812e80ef081403b4641809e1902347c29d0d1d01de15380768d37019434d468980ca1a2230cc0650c31399e0288e669dd701ac7a94751882e3e2a3a7c1b31dd5097e034825e87cb01ac1f244eb884213aa3a6c2ab1ed51d2e20c8efe8e87019479c473b83663e8a39cc0511f251cde0d98f588e6b06cc7a7472f88223d82396c0651ecd1c961528ef482af019c0ab407b80ca01ea130c06904c10566033815882b7019c0ad43e180d60f821f1c06b07c501e6032807880fb019403e46b38e861aca32bc7430cad19a63a786688e0f1cec38346498e761922374c74b1e551b5e3a586e88dab1b5c36a46bf8dae1afa356c6d70d5919be36b866e8cb71b5c32d47238e4a1c8a388c7250e211c0639287008dcf1c94373466d8e4a19b2395c7350e551b9639a86e48e531d4439b471d8ea21ca2364c6c90e391bde36486f68e371c6c397467f8e3619fa38cc72d0e311c2639687088cef1cb433b467b8e9a19ea2e7c7390b9d1cde39b85ce9dcb03b47724fab808e046278fc04f1e3d3a260388e889d0b01c47424e5d81c239721f8c07307e1023e036808e811b01b40464241809e09021f9c07307e50fde03983f68493013c1244245809e0912121c04f0485091e027824684ff01c413f427780e209da13cc07104f109ee038827a9c8b01c4722427d80e209f21dec051077904e60268138811701b4045408980da022271ec06f1c7905ae037816a82d301bc0b4416f80de05ba71ac04f1c693ea630485f88d1f1a3c1304f75829a078a766c1c70d3b013476646978a120f347ba46638a7600c2314c6290e761a7416246399e462cfa0d2c04d038e04e20d1c1a50bee068a131c67d0d2501de034831f04c61a5c38d86390cc6000c03b4fa78542034c1aa82c48cc701a40dd831f0cc6055a79ac1bb05ee3cd27d2c01f005a0ef2331c66304c53cc619b832e8cc73cc43314ec19dfa1b1e38d86c68d0b17cc2fb836c86e70aac0dd831f1d820d44342873b0d850dae1b985f506d51bb636486ec8cbb1d2c32e4689853e03243448ec08cfb1cec33e821e9f4703a409d81269f430a5c7cfc0db05a53e7603781cd1f21)) (q (ReplayFast.packedGroup 6 0x55c001800f1e59441e3328ee71e8a18dc12f800500f1441619c8e48a20712a40ad510183860abc1a84f2d853a3cb277ac1b91de943fe23283890bad43f605380a506f6012401850fb854a08e287cc1bf025d3f160dc80ed02ea04ec7e25027867e06a481380f11d7143de19a906ca1eb1d5c3bb810f0ec543ce879879702161e8a879c109020e206a878c04f0486009c06041818e160602877c3350bf143ae2ec85e0a1d3116c2eb50e78c2239c2870c5c70b92439a86ec4630982419424650d98a5e099c2cc50cb867e021c14a4fe3871e0e74018408f808a023a7dbc07300e23f8a763c52d19f70edc2b74cf180e601c486e4ce180e601c47ec886899b73b1c02e489f89c2143a431c0270481218617585d68b9f173c380846e90971374205484599f233c40bb8c9e90831cfc3528698851f0a3c18b483385de203e35687490bc92026036807105291ff616c810705dd1fe616c82ee8feb116c32147e389a623323e3ccf502ee325a3b4c73f0d4a3c6a3b0c749099316042f1428f8c1e132419e900703e21da43b087e306c60cf4038828e8ec30cf480381f106c6183c809806d004a005c038806f023e06ac26e84d1052a1fe416c87610ed62174431877582160bbc871879c8ec31d843ba87fc8ec31a643fa810b0ec11dd63e387750216227a3e3c7750d561c043fa879d89261dee22c84708ed301b4012801700de20cc3b4880910960b6c3bd82ef0d561c04809811f108206ac24984d108e21164422477b80da01bc081810b0356136c42044c9804e0094175860f21b21324059802908b612247db85ea8eb701cc03784cd21c11326012801702324364038806f0eb6132441987690f3a202442082db05de1aac336870119c21dec875807308b2211480c90e910951dee3ce80af014a01cc0e981f702fe054c80c88448eb71d6c3e38765021e1dea3e3c109020e207a3adc75b0f36042c3d344c98992009400b81190162009c12090d9015e02943d387c71ff207da3e3c77b00da01bc66d8141101d132605880270482436426487c70f41203e67b8cdd05ee33ea3e3c75b004a005c08c807100de43b467044c9804a005c08c80b1004e090486c84c90ed6203c3e382d905de1aac38090cb10c20d8c8768cdf049e338a876d0ed028a0bdc687486180e601b40378cdb2032218422c90eb828a11c2865c76b015e029443181f721d113260128017023202c40138241014a4364057806d00de13248758ff903ee336c865815321d222fa865c1452195336e66d8c9102ee3372670cce119cd43b60a28d1a99c3338418f8cdaa1d70b7c03787650f020bbc0a986a319b633bc78682f7064543a624981d919fd439e23890e585de438e3568702a00f01b4012801700de401c0d150e188ba131a86fc017004e089286ecfd911c1436e0368071052d436605780250271435e3058600a1ab0b4c14945578aae175a869c29501620294169502f882e40ba868c52d0bad22a603980711fb222a2264c07300de1322866c5db2199433e35c86b0a19701b403790cb19e5433617d85e50c4318843a450cb9ab605ec65d50c988a6102a863c035218b016c79b872c9ec3176c16f82ef1ec20bea861c5db05be0d0c75050c1821e203a85fc0b1014a0b3a2f6c60f0bd933160bc8cc48993118c27c84c8a17b0adc1088242a1770acc85b50b9808a023210cc2170432175a85bc2090485418e831833f0115400e1bc90029e03106c78050b58aa20ec2859c3f307f2133c82650b180d6106437450af84b237a2856c2ab03863c1a855c145025942a628184e8a14f0d8c16650a581be428e0e480c0a1430ac4167509f884a113a84ec2b10502426e1058276a13311642565093809a424a84bc377082e0f24812d0250755425665481451921424e028848aa12310cc2fe508f81c203646534f559eaa0ec2846c047023d3cb603c8f2d0d19422e2b48248a07f06e407681568daf106c15480cb00f218c478c86d707c20f8c009903f02aa1a32844c3cd0e85421e062807c9fe319343198ff0a10b03442078ed0a107081c13050819ca232920cfc19f0bf141fe27c8eb8a0fb03a40768c92a0f703f475c5079809600c283bc2050d1941d629b85d6a0e70a741028260a0e3107c2a583aca0cb10ac8324ef783663bdc09642d581b60232166c2d501560b32837c6a70d9d06760ce85f8851f0a4414a81a1051d41b6170832aa0d7137404381aca0d3183c2fc412381e205a208ec12300320472833c58d0bd541961c083bca0c70374046505f808a10041bd83a6a0a7133422e847a91b705940d548d78ba2151c025837d074d233622d847a91830fac80c48b58d761a9c34c48a584da39d2441c52f0b2d213626783eb09811ffe268816509851ebe29980308eab019c035904308b21c3c37e84708a432294290860b11061824466884d0d7a19b482387af0eaa018c033806b00ca1ffc46b8087116a23041f58fd9197209ac1c983a302c600c245ac84d0d7a1c44033806b20860e7c45a48658a6614c4018484d909a219427c88c090cb148442685fb00ce01a483187ff11ae14bc2eb859905ae09b4829484d8a42181c46d8609119a019c035905f1182219445a904309221c3c3a0884c90cb0e7c452484da0be230483185210c0e236c2fa8461109a41942eb906710ca1814195859311ad419e0338069064a) (ReplayFast.packedGroup 6 0x45aa293c1cd0a4d3a262c98e88a353181c2ff4e45856e39128d3c37b07e546962a88612a347059426185d50661468603380692095467e21a919d857203028cdc5870bd546661048240a32f0b8418351958566091a7becf7d00020034812519380560ccc1958eb70672118c0b5519185fe09128c7c2090489463600683aaa31714bc2a35189828240c28c3c62500b5353621782b90b2a16ca309cd4d0c2543ee10390faa30b118c27c8484a30713e48264cc58c12180265dccbb198a356a8c0c0e301be148a8bfc5770b022a6a6dcc0351b7112ee07f84baa2fb1944096517b84060aac11951798bee09ac14b517788ba130a091c1cd024545d62eb837f22e714e401851718aba44427eac59521653a161088e849b7303147ea4d2b9a56093c6dc516f8a760fa42cb516d84da0a428b5c5d11d6e45a61598242a2cf0114044515b83ee439c0fa47838f0612448ad51158aa2445233ec67d0c6945960c4808aa2c7116423751618e4614428afc4bd02d545660d99158a2bb116430f4cbb82f605d465d515b8b161e2a8acc0d31da1455e1ad85110e461b4a8aac5d5061d454e0d9915181d204a28a7c1c10251453679385e69f870a2c7e1514989de3ae26dcc24d1b713f0e00a8fc2a28f05ec0638078a27f136c46641138076031c089513d85ee1cd2364c4e50d9219527fdd13106cb0d947fd51258e92179a876c33902d51b9e37383d28c3f187c23747d78fae13848494ea98bc63aa41774f51878a3482781c2071d8538c61528f029c5b09347a84def9e161fe23ebc7d71bab13c48494dc38b4a17fa468c165115f0b84196480f901e1a623ebc7871baa162c46888af092a370c1df80b9014e0f141e58e310172029c027854508a637cc3eb8dc69b8737546f7843700a2370c7164def9baa02e405383bf08a637ba715c73f0d4a1fe26f7c051009e37bc6e1ce2b0a8a1f5c6e14e2d80a2013c6f88dc5879a37ba6e1cdc5079a370a715ce2b079a0f3c7164e2b9c520f4471547d7849a1f5a816c6df1e0a39a47838009025137562808dd49f9f14b42a34ed38ba21222373c6e70e8d3756769857508763f3c1e48dd5205940c61558f6ca05b3f3c1e48ed308760efc2c580b9014e013c2298df30a8a371c12687de9f9f10ec1df858b1f9e126c247878711713f3e05c80a700a240b2769c43b077e02e405380511da63f3c1e8902d88a638a27e7c3bf0172029c02884531c553b4e1e483cb08760efc05c80a71c63114c7184e818d4a0bca712c4d91199375674085e6822705ec0894dad87d6165a30bc6170765369e0dc8ed29b131cfc35282ec8c9321042f3411380f219240894d4d8026001481648cb867244f241fc6250db20eaa41bd03100f117c618885f08b17232c30785eb1b12232c7538d4d1b4e162c027804d003e00542c6876d106e20fc69f813d229a43b26c4cd4d0b1610dc0288d890f9936461898f8a919735346d38dad2266232c05a80a703fa02dc445824f0b1a44e41698d909b5b02d405381fd009a007c00a875d227e34d409e8dac9a9b369c2c58fcf1d4e0144027804d078a35346f88dd51c4a015c17b87c09f9f02d405381fd1baa014402683c51a9a05046d14dd588761e0a6d6d14d19fd369e2c587d9086e01446c4c58d07b934de16c8fce9a671a94366884785860d6a41fc587107e10ec4234d2b9b5a09546ea4895858621c241fc5870b1a22523eccd330f0e20fa2c5c58b0fb234aa699c7830eda1e1c24787769a5734ac30385eb0f0e451a695c75d016e029c695824f04a634cc8a482d31c0d34ce05b80a705a63822695c75d016e029c0278df3229237dc12c82d31bb11f6605a858b014e07f43ec8d89009e01340a2814d1a5634cc12991491a6d1f66028888b229e36946d191491b4e44942a782530fb1453e0268141227e353c12991491aa1452e127814b1a0536263c3914a9117013c0268d3f028236222c5c04f0c1e17ac2c5888b229237ca8a6c787023d452605c80a72291222e00f80150f0e047c44591478f061ddc24788cb8b1a1db2445c04f009a05140a58cde8b17183c2f58f8b0622451c2c5878780a2013422d84888b171e1c2c5883f0f061ddc247876c907f20fc24b8493111d20fe457849d11151e1e3c3914b108e124c459822f107d211e423822f1195452e3eb84930fa545262c68452a28f3e2c188860f00a2013400f8015228e353c24485eb08b6047c690813d0b0e1e1a8a3c0b9014e114c8a2c60f20cd1e1e3ae87870ecd450e8a18141028e33928a1ccf9027a34ba7a7cf4f0471450600f8015023d44fe3eb81dd0f9141ae19f906aa27b13440b281a6a2771a941775139911e1db40ee8870a26f03a476851358d4e1c823c3c22f0f0d44ce30385eaa26302dc05382d2a25f094c12c8d84a1eb0cd41b850f3a1e643d2896c4d10bf144ae8718698a253013c02682e1061d36be1298dae9b6f093c1268db6912b20dc1178894a24f004c1d9512580a2013c891c52d0add4486027804d06193dee31586df078a3dea88fcec90259184e30982349d4306e40dd8ea0a23b17442ea821aa2370b8488cc3370659445e26881aca22b0ab411a4f5b887e3d6c37951139cc60ef2888c4330779443e29a859ea21b158485b4d939b26093c6c5510b8b4e14d42b551098802441e1bd83f0897712ec75c4f2d9d6e09020abc31f220e))) (q (q (ReplayFast.packedGroup 6 0x4be2011c0230a5e09b42ce80730b320cfc04384dd0746432c1f48297056a088416980a701be00c40b081a8a5f3135c7d452f782a24bd695884ae80474be497d826d0a5e16742cc842f25ea0cfc03983f100464bda97dc4dd1ce54be62688e72a5ef16b4060815d065d4bd619f807f05920a52979c93509422d52978d2f1092a126448e52f195f2128449052ef89123fd424247eb8fae1faa976c33902ba0cb293cd279065545ce26d847a8a6f14dc8b9482989c220a2975c5d30ad54ba674a9098a5cf438c23952c7a58e1a8a972d26f0181481e16c9206a5c7124c28652e183ba455a96fc2b9235141be752906f05dd4b7630391a9088f10d430044418882111a7ddc0511f754b6e0d381a90082047a96cc2bb1e594b5e16c8774a5ab012c11252d38b1a44ca968c49d18894b3e24b8b58a59b15d489952cb8b42138493152c985723fa2963ce9509594b161618a46a5474a8c961c04503554b062d0926290e321c430391051615488616b9220a57f118c2eb52b58a5a4ad295ec10b0f394aee2b592b98576090295bc3b707b9491624c9244a56b0edc2b552b3895a4ac6270860099f714b42c48cfaa55f07741ad4eb18bb63ac48b152a3834e06ac06c808ca403006c01783a690e321c45854e7d88fe175a44bc4f920b521c61cc8b1f10e2137444b918307460ce49518e7d0a8e4804948c491092a2bf244bc4dd21920e8c1c99291112d4aa6954929aa54f124424a849912e14a4619c85d30a664a441954897963e0ce41d18871112e4a9c2a34e3988de1c0c38086ad0e8e38e244bc4dd0b1e15d486483a30726058444b52018aea179c39f86fb22c62c5a44bc897240249a42f384570c3d21c64388b10a55b176c2ec8bb2a55716042bb8ab8a553124c24b8c52a54f3cfc11282e706552f0e5e1848f17494a9616c85db05f14a8e2e9832ca53f4a7c60c52a1990a116463c51b7a36e2d7c5c1848f16e946de95091b709362d52950cb59092a2dba94fc49b18054a765d88495173d4a6e4ca8977091e262a864c06d00e6029405990c88edb1f5c3b65299a5020caa948d29125054a5e21d8b52a52b0fd4949c42d085e498a948c0b704f14a3e2bf858114a94a1e2bf8b5c90e34a1c1d2839b072a136c19c845b24ce21c4941806f251521c6438928d8c1617e2945c32d065e01c4940528980de01c4197528786a60e941ca8339250a116c933878725054a1605280af03fa401a941c339250200c40b0832ca5030b9c1748030a10b01ac842527f8a66086a93ec1fd03513a3619780711d1949ee0d381ab01b207f2746c60b1d1a0cbc93cc2b90bfd49de1958e890bad49d62ea8308a4e715fc2f351b9a37212b2938c5870bdd49be0f68370a4db0b5c176526b841e0892830c45920c149a601882e722e9499e17385330bad49961bd83f6a4c7181c2fe52618be6180292fce810bcd49760ed850ca4b7040c4664add95ba1ff449352598a72175a92bc5d1047a15ca793c1db1e4d49562e9832aa4a70b84874525182061fe2927c269052d493617085d68c37186c2f1524b85c20cca919c2bd246549261c38484a48f042c2385245821647ea921c02b04f1439687284748e530b642ee87288aa70ea42a9524189222dfa91fcc3f0b0a2ab23d7c54707461eba91ec4950922284291dc463090948e625f85d6a46f042c4774d899b12118291ac075030948ce0e9835aa463076c0eb8938a45f0b6417651a389a20ce48d1522d866a41a2915c335115d48a62489227821e47ea912c0430115488e24891fba1c247ea910c21d05d9487e8dc8472a0eb0b8483a521d870210ac1f94e939d26410a6c4c2d91b11486e74085e4a433076c47d4f9b80e611ec1bd8f9aa42f00b41fc5215867641a2909c1db08761442908c34323a1483e303860090e31f5c43848978fae225a906c1532095482e158827ea0c3124483085e6a41312442f34447888e0302903c10b05dd3cf679e85e49d67042c759438987120fe2830c73f0df64182902c60b0bf9480e21782b904fe00bc1fc52018922125462850eb8aee43aa8ffc1cb23fb03dc0b551fb8bca46ee39f86a50df646ea8fcc0e108a547de6c485e6a3eb04e42464e819d021cfa8f4c10f23d147ce01882e923e3119c2eb51ef821e042c47651ed826a47ae2338100a3d3076c8f3c7f923cb41bc1ad4f2786b63c9c2f151e38d4e1c3a8f0ce930bc5477e0e28370a3bb0edc8c251db892211d28ecc2c90531475e288845588aa179a74ed04b1d3a3c6a8eac5c106b5474e7158460a3a307bc23051cf838a03028e6c10b021e23da8e5c48f092228528e4c2b105a51da63b485e4a38f076c0bf51c583ba239a8e1c211056e09fa8e0c10f03b633fa8dfc0f1024146f60e281faa37711c48dcc5cd05dd46de247849116bd44be2488493127d3d6e0688f5aa04f135c81341578542055a7ebc0d11fad1a460dd86908d2f034434b4fd5885e3f527bdc0d11ef5364e8978d929eeb03347ba50a9882642a23a5c1c10e9540ce15390329e6b0aac79a475181a21d428dac03d00f5440e0de9102a16b107c85a51b3854e097a8d8c41707c913ae0e184ea9e2f0aa478b5191842646428d7c1cd22bd451e01d9146a35b0ad472b508b8576422a831c0dd20c5416e268905aa03b03dc80e4feb83923faa396c0c50e5946ae19a832c8977073425d516b8ab6) (ReplayFast.packedGroup 6 0x2634a1f88f6a8830b0c49289650c1639cc72784d9099e23dc4c2898d287f1164238810f127150f69538985073e25eaa1dd36d00614df621a937ca8731694931543789fe1802a1ac435085a40aaa19c1cd065950c62d2856ca85f118c9a5539f845e4e7a6deceab0c0136d66da824f049a36f26dacdb504aa376aa16c2c31489079628381e4a857033c14e8f948c534ffc12a8628a853132c26b816aa84f17dc14a5425919a012473b4eb189223ac2a11c0490fc548e691c8330a843012408c541f8bb6132265bc26d065e0cac2e980fd235e167233ed41f0cfa32da9c3c07105724e1aa0fc17b196d50760bd8175196508de1558236a34b107c8d2541b86c6193aa0cc0c500b9111e22385b2a82f0ae413f50c18bba08bc9cd46239c6e0d0c3114d5799823262679d0c110b933be6548cf302ee33fa660ccef02ee33da65bccc102ea32da33ec1791aad00f601e867d0191218e43180c0a7ff00e49ff541584b20182a09c03900b534fe1278d3e8d3f19dc34f5411829a05046a35397849e4e5aa07ceb7048550360158118a8173ed408c5409867a06a2a03c21904ed50162169106a807129c0b54ed585423b52a00c55b0bad4ffe12a8058a7fb19dc0f353fb86ee105c1d653f9806a016a8d3c423234d4fde16f8322a7eb3e0487b8316a7e707340b453f180960e5401853ef80d2019c65a5321805e00b49904f3383663ccc09353ed867e4c727e6c0d51f994fae29685870a8d4fa610882b704814f9e93d81c7034d4f9682083ad27c700340098ec2a7c3116c2434fe187823f829efc421082a142a9eec3eb206d4f6e15d8246937b4e8c4de53d9899a460a9ebc42d07e14f562ea84868e2f1c5c492849112414f4e5898b1b092624a238bc49f09322c3a0acc4e502b2197c38b46e78dce17829e8c3ef09814f3e2338488a79b012c9a2460d8c1a17aa9e5c04d251603dc01853c98aa2153470853c79cd6109424253c584e60994438419f8342067a9e1c47d04311eee038806d05261eea9e0c56120054efe03882b701814ef620b837707554eee07581b102b14ee628281b71ee94ede07b91aea76b07040974ce3828e050467153b38a5e16629d2d3a50d9945de2669176a7634ac428653af9bca0bdc70553ad819e01729d5c62b00b54ea629a9056869b0aac1a653a79d1605fa9d2c6b927414e8e08787f8a7430b6c191537f893e4dfa9cfc2df05f14e76028804d08c613e4246539b85be0d0c17c504f80a2013c026856f0ba60c3a451c337209d223e3eb888f0732228a9ccc30f0baa1222901c56926653dee2088f7aa2a704ec8a951b58b2a480a8b6c33722d9032606491b4a6c7132c9b1530389a24c0a767c13f1d9d3d361578f4ca3270b9c8c94ea183623a82814c1b52051402e06e900aa29709348a553978d0e18ac02c8005046940960a08f7b078a39a439b8011000640929cac0671b4d47968f28698a7270b2416380c0a723075c74d538f9cfe4c7a9c6c5b10bfd4e2e0878698a71301241d3538781c23b629c2cead27073a2c34c53818bfe0ae493c832f01fa05aa0f7c1ef0bc54dfe08388329d37116408484711d363ab29bec2b521494dee68c813d1a8d4de614c8297058e09fa9bbc281065d476603f91d8a6eb166472285729eb3380c6df8cd11eb237929b9d359059d49f6037806d24f94dc609a848926a2121a9b7c13506154db699b91f0a62301bc03680a5015e4c420abc0c902ad4a76268929ca6d7151c29883a69127224c24d849f0edd224e3c284a111254c4e32f8626a53b4c4c26384f7039a03025dbd29d176d4da629982210a8d4d9e1728eb89b7336fc6dc824d1bc94d966e5824d1bed4d8e276904ca6c301bc0388330a6bf17d40d6527d814a02bc93e534580e64d129aec31b060d4d6e99b92bea607058c981535985620ad42cc5357856209da99fc52f0a8e012c99f5355841609f296ac20d25a940e60159038a68b0dec0184d359a6a2f7424a8bf09a6b12449a24ce99a6a33fc0a08ce8a6a72ab41178c749a6b04f40a38d34a6970e1c1f8529da53a126c9a550339c06093c6f24f4181d63f947a09032a6a310c41de534f863e24129a6c15f09854d2e5ce8b9f09222e92993d3271a354d2699b85d6a68f00dc02d532386f2444a6dbd3231b6e36aa9a2c49b17b14d0e1808488a6832bf42488af8a67f14bc2ce8f3f0a8d4cf68b18b14a66f0b8c99b4fb3808a3eca99dcb031636123c5895339817a0ef2991c25526454cde1728030889b109c22653358fae1f32999c2bb04854c5698a896d093e30fa98ac499092225c2968ce011c4e0c7c6bd52a9a62a49ea7ebc14d1fad4a6e954929b25a231e2702ce05049e37a2998cfe3265f119c17285d6a65b136c22f8031022a11ea995c087109536e66dc8cd0a65312145e1c5d5060d2ede5e18bb6a53f4a7c6068c1f091e30aa94fd29f092a12446035327827a352a992ce0b1c060d546cc53239b6e374a990c2eb06fd4c7e024811ea63b135c8084fb581e63ed298dc0ad017a07f298cc0ff0bad4c5e12c82531ba54c560e481a6a6271344260531183fa068a987cbc10af229c2986d1d50a1d4c2e09b81d0a613175c07c8488a60f0b0c2e25305840e1a42981c46b09854c0609b848ca5ff2cf4528822f1641008e19f826d0046059419740238a5e09b42cc859d085e008c88352fd867e)) (q (ReplayFast.packedGroup 6 0x6bc05d950f05ea1ccc64b803927b609049f480590ad2080464d86251e22328c15394d51e32107465581cd04be324aa87c0cd035e543c64b80391e920162a87c1d1195e0334650950919460f2ca838061195618940e6864b1e56324aa86cca1035e02ec64e82a11dfa0bd47604efd99420d5415080cd0c5346643148c9683a30744a784567a7fe325a0e8c0cd03a2324c0e68cab2a0a328405d80b5015e3bf412b8c97193e08248cc950721760bfc65185670bae03fc83c4efd9956108477e82f50e66325c3a7950ba7d201a464d4efd994203340d78efd0d8e3d32760c0cd06aa0964760834eaa1302ec2b490b6aa0f03340d780a901760f2c20e8f7d05420a9c64e8c9b1f270a0416741d1aa0a06bc03381d11946152c20f83cb0c2a190412b8209192d07460e9812502a2074475b95050176190420a841b194e32947c98381017602d43e891990096394c9a293370ace47c2320c0ed00ce06bc05d8640aa0b0abc6504f93992e00e412b8f932a070bd412055018fa23284a7fc2a1055e327465780e308523ddaa7ec5491ebd53ee2168caaa9f30acc85d824729a6325aa7bc0df1f2d53d60048126a9e716dc65354f18b7232721c1c38307793ce61df8f38a9df06fc17b8f4f1e0e3bc478a800f04713d3e004800b1e9d53b614d82b31932328410382f729d708e43288ef49cb732bc0558415083e108420d8ca7194632ac6529449076e39e42768e5a840b0814152824d046952b60718ca70822104ca568ca29e933b247a454e98822104c6518eb71955539e0a094e582723242a71c3d1019e1894a0a814d192a170c84754e18ace175aa6fc011002604a43288234a9bb1b7c3708e691d8a04a4a6dc00f0469536618e817302d1535e0da82a10dd1535603482a71e0d3e1614f82a5193a3e1464d54d3849a327c1818c98a0f30dfc83c54d18b8632b27a5cf4b03cd533e2dd8c9ca99b423ca5f825500725302a65c33b052d53262dd8ca6a98f3cbca62c363193d530e2e18c9ca983034402e54bf878232a2a5ec303193d52ee02f825304ae3264a5cd199192d3c0e0348f02a96f16e465654b58aa2107c7828f15075a004c88a54b381ae0ab412794b1878a46928d3c3fb234d522625e8e7899b7153466d9488a95f3244a56c4831955336e000800b19b53db664890951ed952ae12a8c96a9533c141d854a7879232a2a50c0f7294152962dd8caea9474074a50cc9303763282a4fc8b5274140fe1468fb28cc33bd4330903ea93b0f5c8b85315867e01fc0d6529ba5364a9e98a92a72937128424d8984908b23cc47b849111f919f633e88449d6f11f475b4d2f9b3205146974cdd828a052c0a68cdc9e1f03347875499866e0caaa4bc491169612440878a02a92b307c504810f16a14f4e38b93d2a9274cdc1845491a922524c4df810b1369524e0838109158d524649088e5021e245a9a6c4d1269952360cc948ca91f06cc09650c7818a431aa46c0410241522e0248120a9130ab4129863ca90f2404486810f11c5521685e90bb052d381600883aa9b8338146e0824d1bd1381612982571b5536d647c8a23021627624d1d3171c09241e4d18906951b094c6be49a3951a07740ec89a2951b2a340eb89ac920f244448381db11c536a66d48db4a9070ffc2599404a59b076c7564e8d866a3a323e8d2cd07321f42966d2cd290616043e754838afe4b32748c459021211c2677c4611d2238da65dccbb19dd5206036806f09b650223e8d2cd0b021f42887c2db0ee93a5e03680710bea0a5a6a9c33526c133d674b84b099db01cc038910e8f8f1f1c6764cbd997a354c0bc8cf49b53094c12c82571b5143261cc90c8a8ff0b849b04e7580e201bc1708e74997f05e465f52cda8da4b34470547d80e201bc925547b82ee078aa3cc07100de51da798c07100de3cc2a3bc335065d4db629a936ca8eb4194804840aa8e700bc01682eaa87f14b4a1f5471805a11a481b93f309814b9619f92e4a5170cdc945826925314a2e0188167251551be297802d04da0ba482b8fd91cea10bc0b383f0a8db01c40398fd8a8d709b419b916d28d30a5ca33c0db0115519619485d685bb13e42fe410585ba041417754639e6e1cb2a30c92b128f251c08788e8a8bf05cc41b545d8bb63c2c917545b8db21c12a2cc16524554b969c992e4a8af3e349de452583e21492a2ac26d21ed514e09b8486a8a3101c81a4837819620dc9de544f837e45420f7c5db03dd5136513810b13b9512e15c8290a89314d42cc544789b241a28fec4f923f95116194852724ed510e29a94418b4a1662809c33f202550fe9f48572870f0e1c25c83f8a6db16942b54e4b809223323c2c785111e14b4725897b07260e8c492899326d250c42d293b300624db49f4543d8b4a3fa29e5c6072335392e2ba85890b0e24444ca943d0bce1cfc37d8e4b288225ea725c97b287e115c2c389950aea1624a1e85e70e7e1bec9e5860b1c9624e422d8985239a11c29e5c965287e161c4ca87850aea1624a1e85e70e921b5439f86a512720c6c22d8985288a380c16d82d9059a255c4a483a3232e0cdc93a823d07264f2aa1fc587132a24442ba852d0b1250f42f387490daa1cfc37d86a50bae0b5c4bd9441287e510c4b28939288a0e7c4c2544586b6249417781d3020641ac8e6543f89b250fc4c254439ce62492a1fc4cf09ba) (ReplayFast.packedGroup 6 0x81c3488c929def0aac0268c91037e0bdc64f91ad226232541a98141069e1b0c3628ef929ea3e5272acc9d195a1b1e2dc8cae84270bdc8be8236835f3b1487d405f879a32a2006cca9001a326402f8ca7035e104c6558ca1039e324417b81c9192a073483e80d10a12050c79a8f32835f328402f8ca701a2084c72a86c7192a003464c81af05563e5433b8ef71922073c65585071e6a40b40f34f35815202ec1a9835505a6327277bc00d1932017c65380d1055653ba72ac05f194e03440068c9900ce026c64981cb19221d3ea778ca08d8f017c65380d1001a32640d781c7038a3244649907d1942019c15582f7205a3bca109c213001a097e9018c98842715241098ca3001a326405e8ca9205a400c656825304be00043a74213801a32641098c9119420aac0d781cb1926019c02f8ca7038e325406a81cf195610447ca87190a0e13a2109cca900be329c208800d1932084c64a81c519263284068874c8427017c65383c10822035428482130caa19ce37b843e8427050c0068c990c82523a02fc05f194104c6734873680bf017c656800d193206bc05d82ab026232440e581cf038e324c6558c9500ce03348168213193a1b1c72a86710ce539560d790b10dd23294210841d195e328c1ec838122e11b1e1a99004842740b40988c91038e325406681cf1956003464c81af049e0d54109867383ce14146544213826232440e38c95019a072c6498067039e32ac0068c99055606bc33986711dda1ba472a841d195e084c6514131a05a003464c82f7035e04b40068c9905ee0aac0d780bb0ca61b1c7628131049e327480283c786a60d3a098c00d19320bdc0d780bb206245ec7c380cf192e326c64e82812029017e0068c9904a60f1c0668c95038e07146488c9319420bdc81681311e6a194c73480051d8a18ac02f8549046d0f1e1e3800d1932094c0d78ef71946153c1e593e524070aac6504ef7a05a3bdc652806b078e32a412fc00d1932094c12f8cab07a201847889189a15a328277bc3d51ded1d3e816800d193206bc77480671926072c3a74fd584a60ab466d4f4d843209fa77bc0bd01523b921e3c00d1932094c05e80a9012e097c6558419194a0f1c1df8ee587f6113a1e3ce55195e025c12f8cab083a328c1e38625205a018212fc00d193206bc0e781c91922097c6504e55812e02840068c99035e108465581cf0e9f3db4650464185ee32821e3cf19012e003464c81af1942084c65581cf0392324412fd1891929084e04b80a1001a32640d784e1083232941c08f6d0396324c7ea8c9b040e097a02fc05900be03441e58ca71ca6328a098c1c7038a32447728c92801b40b40988213038e325406681cb1926328400680bb00b2189478c950f297a084a098c213017602d40578039192e08241208305026241e2109c00d1922084c65783c7205a1d3c3204a3d8ac2090a1e3cc91001a06bc05d902d0c82033465490ab1cd218ac030805907a20f2401c8cad1946443464b4213992202ec1098241078e0bd40a08c95038a0724649907d1956328472a93b48427084c64881412a0e32a2109c2090422326c109800d015232540e28c930666328464f831f28360a4c51e4e558c9a195477686e31caa0804108950c9cab090c90185490abe328c656841d07960ec2320cc951942072465581c5192602ec72a8241078e0bd46578ee508420abc32986410d8e033c7a64e55992a32840e28c93001a084c108934f1935074677691b2801b40b40064055883e32ba006c1af0176003485b8243217a091c64b950919360bd412a94d3195e01a41548c9d192201548028ef7194e3254a7480d1038a41f4779400d83a232b40d780bb0abe15846578ca3083e003464881cb038e32846498c95055e019c066863f1dda3954a87c24127d20804a86d1b31935395605a80af047a534c182813120f2325a006c1d1195a157c65785611946107c00680a9017609041048c9704aa32741698055993e095464e83631dee3252006cca3195e15240d782f5025a195437183b10766015400680112a0a3bca0e8c0a90176095c12c8c97193e32748cc83031922074472a8c94878f02ec121855f195a32a41e38cab039e072464881d119290f1e9018ca30176090420e83c7026e3242a83cca1041254241088c9b0426541c64a81c519264d3e199934eaa0f0824a848c970072033402c862d0d423e9c64e950d2a0e32ac65681cf03a23242a86c5051ff22442a84cc9704ae0954656950719390f1e0d780bb0486090490185490abe0bd46518cad025a0f1c32a86e30761420638c86dea05b32a484a814d038e32527a6cf4d19391d3e17a93e919360aa403480bb0482082464b824703a21d3c656841f0ac2328a77bc1d1195a033465081af01763bdc17a919927d2091c64b8c9b0ac2157c6518caf083e535478894a728253bde0e88cad019a328405d9081192e095464e9507195e0abc8168ca30ac2090c85e8c9b1d6e01a465584211ded541e05480bb0abe3fbc16990bd299540b60d782af083e40b477b8069001a326c1d98549217942060e88545195907460668ca1017602d405781d1195e5434a878257192e327c10491992176542417f82f50a92159465185d70796541c65581cd19263cac32a8e690dc618ac83c805b08d6001c39783ad194e105c840550faa1a074465780cd1942)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac734862b1de632644ac8c9d212a3d2606794151e034f04656438780a600ac20a8413195e32ac84593ad05ca52241c3810092b300ac0068e7b05662562779c12b1cd218ac3298ec5077e495c7778ef3193a025c73d4ef3877e495c76d825322e13b6e76d805c9ddf093c8538edb800a08ca095c0531922039c84a812a9cf7014c648925701ce00b473d82b505660ac46578c991942326c0df80691dde3c1c0688ca71db60f64656854d21f63b14329909520353b6e1de854921f2194487d4e7b80a6324492b80e7005a007c012800d01821ce406180df194e32540a081b3024e3bcc7348067000218ac649805b01fa03fc1df83cf1cce32b24acc6c3195e15a4121472585661a3601595028ccb495c073802b1de20f9617a824483a30b948f540fb8cca3d148594053a4ae039c01680f701f203ec649806707ca52840298caf056a0ae464e8ca11936033c18f81d11946120c6558f49194a440c20c8eda83a30f940298caf0576326415c8c9b040e03dc6498ca1063e528407381d102b619947a291b283a30f940298caf056a327492b80cf294203dc6498067094e074431f8417082232947288ca683a30f940298caf01ee0ae46498ca119360aec64c820703a1014ea5083e501ee324c03380fb01f2495c7808c9d05620acc64d8c990d1a1a0c02985491c62094c65687251cca328a392c41f0c7e03440668ca70e4a3252029c68d0d060f947808c9d0566326407b8c9319420ac464d831f040e03e419994a100ce495ca68863f1cf6328c2a8911500a6256273dc0f701f2168473d86048d1b03dc64983e51e02327465082b119360c7c1598c99040e495c3464f0181f603e40158f0119323f5465194e1026a09127eacf011932033c01580f901f63f5464f80f7192603e407d925700560c0ca0d82449fab09646568c9f060650041224f01849e033c7808cab0842528407b8c9300ce495c7838f050c8a3b147ea8ca30aa2449c88a4fd5a94203dc649806724ae0f9405f80fb01f200b431e83bf1cce32b4376c3d1195118f631e8fd50a921bb2780d4d1019e528407b8c9300ce495c78384831946529ca5a46eda00632b2220c6450e36168a1f2cca101ee324c03392570376110434a8f01081a10cc21a842f0c8e328c6558ca50dda12a41f24f01888203dc649934f193203ec07c802b1e0215242ab8cad04a642a492b8207063e38c4341868d9dda1a32780c02d08821a5407b8c9300ce495c0dd934f193203e407d8f010c8a3d140159081291e326c859c207236542062eb8593210142a664d90b3291d42069828c9a9e033c046558419194a3d267a485d69e03120c6518f01082e3292780c5b30b2316442eb4695803e009400680c301a203042148ca6888303dc649934f1932007c012800d195e110406180d10182329c21284270846328c6558ca509523c0484084ea888332bc07b8c9303764d3c64c806724ae1a54a688f951e0e1c6478284411946529c85a444181ee324c0dd802d003e00940068483195632a427590a9094e12a46538ca52012110428e4695995e03dc64981bb269e326407d80f924ae00ac2eb8535291e326c103831f0d2a1a32a68c0f901ee108420f8cab1cf6328a34ac06724ae039c34a8eed1dce18fc0ad841f0836129c6518e791949523e13f911904f14d3ea5e934ea83746b4657841f0a92019c2eb855b195a0f2ca518614a7cb329c84780e3192a32740a083cb28294ed60158242a75b00ac8458591265d495e9d68ca105ca495c15782a7195e326c2c991f0a75b097c14d934f8056090292bd2572a0a32ba92bc29b0056495c13f8c9b054e328292bc0250536007c12f802d003200ac9408467048646b62b285d6a2fb446474283329f0b0ab4657800d08523e12859c5930bad3d26217859121650ed683283cd0a060ed464e8f4922e30f5c6564f4981a23d24a098061192e094c85d8c989e93104c06886738ce618ba1dac42b2006534210aceb7195608546548211278210ac1da859f0a060f347b58c509d830b8c92b92588d87105420f841b194e328c65280730e71159e15a80c105a610d486b434f992a06cc17a80c3014a327415d800d0282039465094ff06aa3b041a78cad0d86157c78890b70acd1cbe0df81410e5e3d2402fc0d100be016a397c1bf01a2000400380030072049c64b86551df242ec37185490e5e328c2b48caf229310541578f069fe732840e181b51956325406f8ff2a15b326c0348ca10c4a3c4437490ad1956327c7f9cca1037e32440dd8c9301ee06d464a800d29460d8c7f9830103fa062c1959148a14f093c9d6507da9a25294816c433202b15748014fbf881e10fa76cc2b51db1395e066814d00b51c96071800d19321c941268c9f192e429c1b1828b1f7d1c9664c8549193e395c158872519351b7636e8f998386328279acf99193d1b761e280d1083e0aa40348f950dd2191c73486250dc63cd436e8551193242ec8ca8c9705ea00e402e94f9192238149da46dd80d20aa420f80d10db93cd606886470dc653f2799c2b3059e10442168691194a3d8c370871b1e66326c15485a29e6710b46528f630dc618bc1e280d105024fa464b803900ba3284a6982af192206fc3a8426185520982348c5490d22326415982d3059e0ceca424691882203440068551195e10d415a8ca11dee3e040608c9b00de) (ReplayFast.packedGroup 6 0x329c00682130e72328c1e58097012602541d98cab1f22013c64c82530a9e537ca6e83ac8767425464887d1019e32740688ca7001a084c39c8ca30796025c04983b30ab60ec4027854f19310ece1e586df0dc639a4317812d229e0bd400194ba8427033c64e82b505660ac46578c99193615341298e310d161b8c1098ca3079642d2109c0cf193a0acc64c8253056a32bc2a682b1193638c434387190d8a32841098373800a003409c848305ea32ac88084eb06e60c7425383b28427324484a80cf193a0acc64c8ca104a60ad4657854d0126084a2adc00d0186034465387d1019e327476c8caf0e7203046518423070e0ddc65243fd8db24ef21d9ceb919250e1e1e59070856f06dc85841af87b232b43e8800d0e7253c20b3c35503cd04be0298cab192a05046548505122103ee0718ed880a732540a0805301f6327465080511946105c65280970142013c64c8c9f014e103417b8e2d192e3f0c7fd851307fa1142029c017001a014c15a8f90802f00140138017005201cc3e88ca5195a105c651855d07b2444a07dc04f01f5014e64a8c9d025e103400680c100a632641a78ca106aa04bc0a08097014218a2097c2bb01f73264029d13d194100160168005194603ec64980fd01fe014c206841f083a105c6578cab194a12f42c883f880a703ec64980531922495c073801f004a003472d8cab025e06bc6578167086a030415b8ca7211e3e7464a8c9d0282456215bc005194652fc0d78caf1cb632ac15b80531922495c09783b302ce25647bc42b7835e32bc15b8c991cb632ac00f8025070e32549be824f19390e1e09781af195e059c72d8cab0766014c64892570c8d06be0978e5b1956014c64882b719320ecc92b8005035e328a097c2b71932001465180531922495c097855b195e06be2a8874e825f02fc15b8c99000a328c0298c9101ce024c06880cf194e32741c382b5056204bc6578c9b0ca615440d7455b856e32640298c9124ae039c15c8ca1193606fc17b8f8e856f18fc2a480531922168c1598c9d019e495c15b8c9b00d232840df8f071e0a03ec64980ff01fa001465183b10796156a323cca1037e3c1c77c80e70e6d18fe2d182b3193a033c0298c91194206fc15b8c9b00d219922d1c5a3000a328c0298c9101ce00ac1e293b50a920ec436f8e6904820bd487c8ca08ab7175c2ad8cac8b47396c65583b300a6324400f8025194e39ac64a81b30282396c65580fb1926014c648925701ce3b440358ca507cb12f472843b3803e009400680c301a203042138ca682cf03ec649802d005601a40358c9b02ce32920e8c551049e056a0b3c42f0b2a09fc0b383f882b741049f183b281f703ec1f28caf00a6324403380051946495c00f8025001a0ad434a815b0182037c0718c95194e05042088da682b70f946578053192206e403380051946495c206842f0852191c6528ca70dc60ddca5f83aa81f7327465080fb019e074464c805319221d340028ca300a6324400f8025001a103420880c1211e44f464a40fb819e0f9465781d11932014c64881b9000a328c073802d017e0ae46508c9b05ee0c7c07d868d02b6105c2538ca50b5a0fe21f2c1d11932014c64883e5193a033c2d143e587ca001465181d1193215440298c91056253b464d43e5800a328c0e88c990aa2014c648863f0c820f9231fc0531922074464c85a3800a328c20f81b924ae019c322871b0aa2168a2b5cf6319490f960028ca300a63244073801f004a003406180d10182329c213842319561d2c65241d1805615ac0e880cf22d232720e8c1510ad6074401583e50d1907460028ca300a600ac20f8caf05760744124456b80a600ac2b580d1019e329c64e8f1f05664014172830906c6033464a456b8a9232842b58cad0ab6157c31f8005194632bc20f868d80a6324403381b901ce495c778463f800a328c657841f00a632440dc806724ae039c016802b05ea1c9464e80cf04824fa431f8647017e326c32f86e3063e056c253859907f23bfc652456b82a2001465180531922007c012800d0aea15ac15d86950d1a103420880c1194e423c9f280e3192a189464e864b1e56050417a8efc8d1b014c00281510aea15ac15d8695192206e403392571f2a39a43468ef48ad74bac2b585d1020104ae2128ca6800b00140298c910256190464c412b8256001417a802b0ad2158478f8e54870f014c6488025001a3bca095c02d02560ef41c383d5194d3bce0718ca11eee0bdc64c438780a632441c38959837e32821c3c02d0256014c84a80d1077a0efc648925701ce04a44ac90851cd21054652862b195e0e1c0308c991cf7094ca4e8cac9cb7119c02984e1090d2566016812b077a0efc0298c9124ae039c4ac81291da239a400093aa92b3014c84a412b80a6324492b80e7081a10c421584251956329465381c100d6034484a8ed0800b014c648925701ce00142068431085610946558ca5194e070403580d11de100160028c9d019e00b477983bd0a92014c92b8ca9212a04ac734862b272e32642b08cad07a25052002c005194e00b477983bd003e00940068e7b01c61ce476c8f811cb500160168ef3077a1524029925701a232a47ea812b212a0f3464e86531cd22564762862b1932016c00282389fab32a402992570256194c73490951d8a0f343158f491dde3262779c053077e)) (q (ReplayFast.packedGroup 6 0x10941d68c9906e601447c08c9b040e0f6422983b302ce32bc09582050d063bb41304205859a081464b828b1f510eb6159856121e10dce0498cad02aa10941ec837282ab024c65683bb02aa0eb41ed837387660dca1d6c56b012632b40aa83bb075a32941e3c3db1dc90eb6651809302aa059c657841f02560ddca5383ad0db63bb416982b11936081c13041558776328c095800d194e0f1c6528155193601c47c08f7719320134648895924061d420aacca30256329c1e38ca51ec61b84762815519320a9487d854d0ea20aa617a94a3192105562ad825d194604ac65383c7194a3d8c36d86eb0776024c656800d009e45ac15988630b463ddc2cf90f7195e01bc15491b119261d440aa88688ab70f1c6528ca3194e156c2b5cf291931156e0958f630db63bb4103864f04c232ba1e3cca3194e10441e280d1077604ac1e3855b1936327c6508ff3295253522adc00d22623e021e3c3bb001a01cc7bb8c991946104406883c7195e0ad40608ef71941153620880d104ba327c6508ff305ee535478a90fa878f10441e280d10256001400682ad0ab6093464b8c9f06c6325465081b50e9a326c85694d51e0a3c541d68f17000e0bd4a73805a8777328c05f83bb05a63dbc206812b01260f1c64c94c5192a03342b58ca70ae232bc21a842f0a9a32ac6528f0500d646222b8c2ad0ab6093464b8c9f0502326c7f986dd0ea21d2a2b5d4c5192a033420680bf017202cc00681671f22108c7c28caf195632940db806b1ed1156e06894b08a9b059c217856b194d0f1e7b785f7012632b4a42855f195e153465383c70ab64fa439982968ab717dc002800d047a0f6c202844b285248ac2a293788a9b02fc7998cab0dba326c9f494c707fb199464a43bb817e0b4c1b9c365193d084e1e294c08257024c65682130c9e32bc0958c990aa2328c2a49003017e0b4a109c12b193215240498cad04263fbc1678caf017e15448018ca28427084c049812b19320b1c1b98ca7077e024c65683870c81084e049812b19320b1c1b98ca70a9232b42c7821319461a449074387849a080c01c94c1043e19fc3164213812632b42a4858f001a084c21892c1086632ba109c051042603021b9c549195a00340b38caf0aa2328c212873907b2084e01483bc8257152415990bb217a04ac653900529960b3a095c549217a326c0068213195e0acc878812b19461b743488caa84270acc87880b3009e159a049c7d1012615246d3821319321c6c85d8eb7192e00e40958ca30a960f2c657805d085e18941fe8ca482570acc392812a8427024c3e8800d0a9a153c6578ca3012f0ad47dd4093812e013c64c8253009a024c65082ab0c51025e3e88005012e094c12b8c99192e327c399820905fe41e204bce55195e1f442ba800d1cb6025c64c85710ab63e040608c9b042638c465086871dc61b1438c86250dda0dca04bce5b1caa32bc3e88575000a00347bb840d0776328c9758edb194e108c2139501194a32ac04b8733192e39ac09c8092812f0ddc1c386df0d8a01ac1e582b305ea3e6430a80cd192a025c7974edb8fa200140688e6b192e3b6610490789cb71f440068e5b19321c6c15990bb192e3adc7358ca30e721c946534eb7800a03340498f35192939ae1e58039081a3d5272dce55195e1f4400682ad0ab63e040608c9b042638c465086871dc61b1438c86251cd6328c20f8e5a9cd73ce41b9c06106e642522adc2ad0fa2003405f840d0ab6396c651873929e5396e1e586128ab7001400680930ab61b847628fdb027139563e8800d01f60ad465380c101a21034219842f086a328c6528cab1ec601ac78285af1b4e40bc01c8c972176462464c4da784a6095c64c90bb192d1d3e64e8c970e9b0ac47c9474ba9f6329231fcca319320a7c068840d0b7632bc2178435194a32ac0358377297e3b7c002800d038232449de86e10dc63b14317863f1db51cbe657842f194a10d465594bf06ee01ac068840d0422326c14e8f991dbd1c963928433195e08542db8cac842b085451e47258d1a0034878412d801a10c409682b30d1a43c2096cca9079a10c464e84831d6e324484a8f490c4a192c12282f512b204b238dc00d1eee1a3634691948d2b3fd4655468d81be32540718ca70ccb327c17a830319221cbc65046538072030c72b805d192a095406f8c9c8c8f093c14f80cf000a00347888f1500c23bbc84a863f85ea04e2314cc91037e3db22c8c3c91946109480143c7884640aa1a7c0390546033c8d2805d193218940278f19001a0a8c83991a519364efc64c416782ce0f1c64e8cad0852327c2c8834f1932093c64a8629195205341ed89088c5318fc654434f8156157c1238303069e32420b3cca9195a0f1c64e86290b2232540678429029a18fc030862b0cee0f6c067842908a6140465081b502cd18a6214800d0c511646214800d01c21644314c24f1932168e15d855f21e1164665480e1019e10a42d186471936189478c862919320aec2c84647885218fc02e80390c83151464b463f879240546514629800a3b8c7c382f5034a190464845a381c210a4006807105724e1c7cb80510fae328c84a80611f1a4ef46528595234d1646006804f0abe4efc85b8c9b20e6325a1e3c2b501c632b42149005059e39cc1ed83b3889e13542294097878e3282049d09519221f440678c9d01a2) (ReplayFast.packedGroup 6 0x30c2a483b5194a0adc116823114e1059e04986d9002e004c06f8c9501c6329c0618005078a104485a93bd076232bc65285491a9a326c1528f7d036e1a520aac0930db2005c00980e3194e02ac34685491e5a120465194ad1ebd024e65480170026024c64c862501c6329c05380a5000a0f343298c970e6608241829078812718940498253049a04ae3208cac8127005c00980df192a038c65380c319520f340a680608027005c64e812b1932093c0098ca3090232a4049862529c632b40aa907d194d055600b80c3014e029400280e1192a053403093ff00b2164464b803307721b2a049cca902aa0f340498ca682ab004c6518483195632a464e812b1932005c06186470de6024c65384130a0610fa049c7150026328c2418cab195232740958c99053e005c06180e1192a06dc28282b7194a13a4273842107aa129c65790650b4a39e2009cc9d0256326414f824f0126189436c8ee3294e0554101823500260eba0aac0930c4a1b64a538c9d0256326414f8017049e3b8c0028ca701ca10441d5801304660bd40d24093800a003409c8c9d0256326400b80a7014a001417a8093195611fc65483c90ca6325c103820f20f1024e14f824f002e107404981b7192a423ca5f82131dde001c807868a8127005c061815b0406329c1e280928257001400694bd0271024e7bc80010425005e650801702aa08dc6514017802e326c0388167194e055465180510126003409580c105725292095c09302aa328c0b38ca70866529200bc167194e005c0aa8ca3012604ac64c829f049e033c0348f031e0e15241bc82152222529210ac093025632641df864682cf005c0aa8ca300a2024c0958c99053e093c067800d084a08540b387d101820ae464d826105163c0a130c15504c2328a145c5491ca508560aa8ca304c20854652806b05160aa4650428b812604ac64c829f019e0854652806b002e32bc0aa8ca3084a093c31e828b195a15242c88ca88553005c049812b19320a7c12780cf000a003434082f505ee5392145ccaf0b72024a130cca1046f06fc0e194ae842b32bc00b81551946024c0958c99053e093c0678ca1042a41941df83d9195a18a466d8483038632aa10ac5490256055465180931942005c64c829f019e53bc64884830c09081e002800d02720c0464f4017812604ac64c829f019e093c00b81d18c52328200bc15519460144049812b1932093c002800d02720bd42408483195232ac20984210832329c6578ca502ce005c1c08efb07a20ae464d8f871dc618948538033266e45d4729415582aa027c0e84155825632640aa8ca70406024c14f824f019e529c309420588460f1a101c551040d0746101804d03a2105c1028ca483a3055465380930256326414f824f019e056c0e882078a9e059c657420582aa329c0068efb294e055465380930256326414f824f019e469465781670572153c64d8e310d163b8c3718625075e001c853420382aa329c049812b193232441018549040a32bc0b383cb1942093c17b82370d0e3b8c734862521f2000c8534205812604ac64c829f019e0812101c0930256326414f80cf040632bc102c41f03a1080e0aa8ca7012604ac64c829f049e033c0b3854f07963bac6528d4d193638c47718625212a01820aac3a9012604ac64c829f049e033c00694b30c7e0f142088caf02aa326c03882b90182013464889590ea63de20aacca102563264103806908220f14049829f049e033c7bc8411078a024c0958c99053e093c0aa82330d163b8c31290a7000e403a0aac1bf055104ae049812b057632bca64812b0126055415d8caf0b720f6c656415582560aec6578093296e0554651856120120e147d69191193d055609582bb195e02fc04981550a8a325ca53834e82ab0954320412b809e024c067800d0256329c77d8ca500d6080c6518155082e0ddc12c825502ce325c64f8caf216e466418182a30a92328464881bf0c2d080e0958ca7009e003421280c100521f44656856107b240220aac12b194e013c049800d02aa32ac21380c10fa2059c6578203077e0d3c64b90b719da1f72101d4a70f9d0556a53841700d604ac653804f0126033c0aa8167195e0a8c7cc86151eba152401c90b7192d0556049800d0fa203042148caf0a960a8c7cc8eea8257024c15e812b298632b2095c0930256157ca52412b8256328c04982bd001a533c121872f21e104ae10a8561001a10cc8784093993a024c6568155040a329c0958c9905661584392412b840a329c64e815500a20034130812b082a103c6578ca5056a01cc060412b851609841018c9b054a01a464f8205194e034464e815500a204ac0068f071e2a43ec17a82ad195e0ad432780c128f20a3a156cc9d0256080c64d82a5040a329c068828b00d21102145c203193e3fcc64e42618406326c10382a5040a329c0688c9d02aa10342188433195632bc7cc80690c8a3d141304203840609343a74203840a329c0688c9d02aa0144095800d06e63e04145840d086210ac2198c9719563294657820300d60ab47cc8ec286e7327c1028ca701a232740aa80510256024c656800d193601a41528e311e2a3b141d683730182103421886451f3232aa1b9c07306e61f6a1d6cc9b00d2034415a8caf19423fcc8a443738ab215742cf87dc85171d3464e4205993a00340498cad02aa))) (q (q (ReplayFast.packedGroup 6 0xbe22a6caed05862902274c49309d1152e27c8463109913a62c6891c89cf110457c858d089314049e94441891e12744904429812617449ee440b882240921fec1b303c50f66083810b13fd0f1e78d82f3020e042c4fa43bb8abe4f6a1b7c60b06de0db49be85fe82d305a40b781cd09810ed60558fec876700ac01787af24010ec66da83b10212043c49d43b1930e041c5b843af883a14141d5945b09450eb69dc8f131cad069e0d48041034d0e16023804303550a7e127829f1dd107ee05280af03f50dce07881c502d50d4606c834f8082022a1a6c59d052e10bc8844305805e09dc13e82b922dd0ade15b8255049a361215bcd7f049e35f212bc26d066e0a5a129c2b704ae2a3412985071b5d094e1298db2856f0adc6c18dcd0a0e372215bc2b7049a362c2838df8856f09346fa42a9a45643dc07b90bd061d096e2c084c90586096a11ac28116ee0a0411a85db17723fa42ec8c810c0a177c18d82a906120ab623f90d085530a0411a85db17723fa4610898d156a0b0c2c0860509fe17fc2fa85f30b920b8417281d117ee0a2c51492a902060bbc8f286ad03a61d2496d85e709420e6c623428b83ae041c8f24281846a3daa130c33f034d097e7068dfd063e35c211ac2351ff2320a12cce85061d08de876832a846b17642d28ff9190108ce016801d023108c6084810b13ad08b610a8a1f020e2db210ac10902162752103c073085a428a101c1cd1d7107461709366835f4dec0a2814b19c9059e999859882ab0a8c34d41318a763eb2097c04f1db104b6a088d2e8257043c093d12b08e90286136859c81270fac2ce405f814e03849e6840a80bb04748a1405588024992029c33d06e1005e2f9935e80270354800400f808a4d12006c0db050a4282004c40121710016002825f0012325400280a1002e02940068ca1054253fc64e8ca70cca003a004c005002e037c64e82a1194100160098017018600140298009211e017c0e88c9880a7024c64e824f00aa3262004c0050126005c0728053194a325402e8ca30026324405580091932049c312864b1dc604ac22481af025e32ba095d0650a92536c39b40538026324420d841900a5049e64a80091932004c64881410126005c0728c9d000a017465180c300b2000c729854902624e5a004c009002e02aca5c8013192205040498c9d002e030c9ff862d0d423e9c65040558126327400280552955024e00480050026324400b80e301be329c64a805f0282326465082f719523fe428489488013001402e8ca3013e004c648801701860bd40048c99012610542078caf194a0e0409380df192a050473d8eca824f001417a80091932027c0098c91002e030c64e824f212a3b2a049c0131922005c653908f01c6325439a8c9c80130bd404f80131922005c0618009192e017c653908f01c6325464e8141223e4ffa02fc05d1946104c20a8cab195e15a40964009802e02ac02e8ca3221a32b41048243001232742b486c680bb004c64880170822107c20e8ca7211e014e65780531955015610480170156090c0048c9d04b232b4886855f00aa328a004c0170156003407186c3194e32bc2088569194500160098c91002e030c65081bf000a327406f8c950282002464c82f7025500260028c9d00123284007c733192e00e400b80131922037c64a814101c6329c0df80c327d2326ca6a8f1100bd0016004800504aa093c0938c9704123262002c0170186004c6488ca1037e024c7838f151df2001464c82f702aa003c87c40058012001401c8c970412005c0558240800b00240098c91194206fc00b80c301261ba431280ab000a003477494e7192a423c8cc805d192d024e00b80a7000a01a40358c9b194a024c64b820b2799055617b8232824f005c055824f04823262049c0090026324465082550126326417b87c28127542c004c013192232840df80170186029c00282f501263264101806900d6002464d8ca504224f3464b8155194e423c0718c95193a05040934155800a01a464d821100d6329400b80a7279a325c004800105ea004c648843702aa3274072805d0c4a192c87c405d84aa005c06180ad00ba53340b34127824e3b249ff420385ea004c64881bf002e030c3748f070ce23be41018013192206fc00b80c3000a0034653908f01c6325464e8f2b06aa40a464994d91e1d080e0098c91037e005c06186e90c4a02b405380a5000a10dc0aa8c9d01ca327c17f8ed9192e00e412a94cd1eba059e65183cf1e01055600b80df07f9024e17a8013192232840df80170186024c095d0311c5a094c0954093a12a004e00b801301be3254049814d1951024e0b38c99042a024c00b801301be32540618155049a325c65081b505561ba40348c9b213a081c1a98202842b005ca568012840f059c64c8155049a325c0098281059905560b38c9902aa0bd404986c1002e004c06f8c95040e0c7465081b505560d42103c1671932024c771815505ea3e1c64d8013213a325c8bd8ca08407059c64c815505ea024c36080170026037c64a831d194206d41a64167a97a05560b381551931059e00b801301be32540b38ca3090632ac0db80e3194e104c6548509079a460404980c3040608541db8a99173e2244103421595722f04290820784561ba2101c0170026037c64a80e3194e059c6518ca90a12120c8c08cab0126) (ReplayFast.packedGroup 6 0x211619b833f0bee0cec27187dd066e0cfc4fa8ca717e2076c53d8581229a211a3eec337067e040c2fb88cd194e32ac3ee8b36827f329c19f8337027e2db44228cab892227e40878b3a908b2db42fb833b066e0cfc09f84e3194e17d4655810f108a2cea655c921066e0cfc65389f91d6227da5b6c5f7066e0cfc09f810316da23344fa4b6d8bee0cdc19f813f020623345b64ca989c21704287484588c21d1c3918651a5624972271c10313de2cc408788cd179904fe19d833f194e04fc27194971242176c2f2873f0df6194408791631691194619f833b22c62802271cca7067604fc08185f70bea194446685db0bca1d1c3918c1909c636f460146518bee0cec2ef8ca7119a4a7c271c399181d04fe16f85db068604fc23091d1219a1cfc39e91530d721abc32688451c6d04fe1a182df0bb6040c653833f0bee233427186b91c6e4fdc328835921861b3c09f8fbd0d661934422c2f91dda0a9484146518686138c35c93f70bbe05240ba884489c70d0c2ed86cd0e7e0d5c128c5bf0bc504ee1a182df08c24744866873f0e9204ec0db80e922a61ae436a8ef91c6e4fdc1ab867500d20a740ba8fc501a6456427181e28287176c1a182df1ec20bbc75486a30d5a1a943578f0d0e921b34952825106b2050c2bb8650994f17d47fb44f389e6514a652c14519cd328e16189b299432df475689dc993f16fc7544c9d82a608b264dc11d2846046264cd3511da5325e0a98869821e21a264ad3691fc5324e0a992c70d31324628e934b091130a60589492970f2c844ef810f171d2e0603384a90832028a34fc17902ad0b1606982c50d3e079a5bdce7f291508b61168983021e24da5b9c41b1de12db65b687dd12592db60838109166d1866207861896d305fc33586670d4e3a548dc4b5da2561dea5a7c69903ae4e9a59fcb3f289a04240838b74967f262c47e810f127d2b3e35394950d322d42546c34327ed29c64fe848f140529862e9830893b70b947f149878216346a4acc43b0d0d2526a70830e927b04ac4d849218bea4142434d3830c29218e08788ec905707740eb89f88fbb1f744fa810b11d51f76087810712a51d3623184f90e991f6ea12848885570aac1538dce8ea70cfc1d2940a86470c8c6148a3103ae264a3a8c8ef0e9f27f40ee8a108e9b41348108486849338d412482bb27651b2614e826285bb118c27c82dd27b21b24810848d21ba169490e474b8baa3d32328d3f706423ef43288e308e7313f4848416982d2131a39ac0fd02dd1b9e2bf86e68c5b06c431642a985ca0aa21f3c3e728e11cce19b8cb68e5f0cf4937472580d250aa38dc1c91ff91c6619e91d882af06ec0ab46ed849e42ba292c6110a490a0628082808dc314d4a1846dd818a4fe236dc03528311b2e0ba93ba8d93133482e435183320d421b9c18706e51b1e03293ee82e3072c0b846c581ba5142361c0e91d9d1b0619d93788d430e0492442118422464a34dc1bb1e811a5e0a686968d2b0b8c92c46918d924542346c5970b3a10cc8ce468181b240d2332c3d51f95194e06c9164808f011c365462d818e51ea314c56d077913ae2118ee4887b045c08a853686470c8c0ec81dd140d0c8e90c896683bf127c22a8eae83ab077c21e81d50c52074c19184ea83ab3fe45c0862d169e0754314c68d0ca510f63148665170e3fe45c0868116e612443168b4f08721a349ef86910e8a298430e930683bf19945c38ff917021a045b984910c5a2d3c21e81df0d1a1442191c62d169e18a43328b871ff22e043408b7309221a3432981db13b62b3c2f3873f0d721a542e6845916f6134444b9183167e05441a283228d2b19945c38ff917021a045b984910c5218b42f3873f0df62d3c346865303b6276c238810320d62da2346c6290cca2e1c7fc8b810d022dcc248845489d718a43328b871ff22e043408b73092220ac7ca871909d61154329c665170e3fe45c0868116e61244329851089d73fe45c0862d169e076c4ed868d16d218a43328b871ff22e043408b73092218b45a786910e7e1d143a387490df6187439186d50a162b3c8358a6102060b0c3bd85c509d60d5a348c6290cca2e1c7fc8b810d0248245b9468d9ff22e04329c43b0ca62d72343c1db22ad18a631486658c0e19945b4467f89f2483a332c6651c9e2b3a332c62d169e3fe45c089db03b619942f58a610586455c21d858d16b919967fc8b810c0e419c3328b5c8c5b18b433f8b5d0d0e2dcc1cb8b688d0f18b47fc8b81092624f2316cb690d1a2e1c316868d170e1a1c4ed855b16f62b3c7fc8b810c16404c8308b728d1b1a1c4ed8b690d17137419e90688d0f2da430592b10d0e1c7c7fc8b811d5e24f2343c68116e61bec5678e73099e2dec748893c8d030e7c5b4467f9ff22e04332c49d1279194e1cc8b688c8f149c244464583ba4b8a320c23d043518fe26a8fa88c7b135c74746298c522e1a292c4d70a4918b61cc92868c53160453045f18b0e17c230bc10f08e91856087817e8c270c1c09c45a3a53a0fb4060859f89f64d322c8c5a5205515c629a853904fd15ae22e875b0fc613b49b19019284603c484991a7090e148c7669021090a0b848ba90648ad3037c0fe4561891203bc97744e984ea086a178c2db05e1139e6c381411a7911261618f8886df0dbc86b44418882139c27484488ab713e486b45518bba)) (q (ReplayFast.packedGroup 6 0x14ac1cd839f180114ae91186990d463c3474a82db182e27fc0a9852a8caf04fc1288111194e248419d8657180e30841cd8c190cb3116497386988caf329c447813f04a20b6c08889210d321ab43a486570cb2054c62388bf046a20cc0a18bb90d9232046c18ab48cb304fc08882510d321ab43a48ca7111e0cfc50887ad073628848fd814313d61b245178d831359195e32b813f0222094434c86a31e1a0b6c5468ca7111e248462388bf046a2ee475486c92555195e09f811104a21a643518f0d20963a5465385f50cae097430084e1095e0f7c7ec8c508caf04fc08882510d321a8c74a8ca70bea0e6c1cc8c590c3f116495942518c3e0cdc6538251073e2fa230fc13f066e329c128811117e247ec69a85bf87322fa2128c337067e04fc08882510c3e16fc24889f503b6195c5c785db05b2327c8f346578c3e0cfc19b8251022204fc2df849113ea195c5f985d914f615ec1618f268caf0cdc1288111027e329c30f85bf0922216442e86c91a6916fe19f833723f627d40ed85be8c3f094419b813f02220cec9118bcc8b830de49a84251866e04fc088833b04a2170430f91d31711187e19b833f022204fc19d82510b8227bc17a861f17a6176490d85e50e7e1d1c33486590e4605fe4a6814f83b2053c0bf81850a22034401c8fb11de9187e19d8337067e329c12889ef0222177c0fc894d03b2172418d8cf88b9314b43a945c189362f241cb8bca84a30cdc19f8ca7027e04442fa82510b82126c4f8839713e517062e0882b11d517062e082ef19b61aaa2e0c5c90bca336c3a34251827e04440ed82510b7f16fc1ad8f3d0d9a172489d45bf8b7e076c2f387470e461702128c337093e126c4a7839712a104fe09f8ca712420cec08883370bea09444968937127224bc0a981db238e19bc33687270da60d6c2decca90c01094609f8ca7066e17d41288b3b093e16f439092b11d5d16f619b8ca704a22cec24f833f06762cc44158921167204443a086570dfa17940a7879d108a17640928b370fea2cf2128c13f194e248419d81110bea16f45a58b7703ae054c756866b0cce19b43a08e950da60d6c30084e104a116f609f8111093e076430f892106762d24673813f0b7a16fc343461f83b2127c756866b0cde1d0439385e70b7a144209fcca7067e275c09f849b0922273c4e9839713a104fe19f8ca713ae0cec4e685df03f22522088c791194e0cfc088833b027e1f444138813103e1e6c0ed849119cd04fe09f8791194e248419f81110c3e177c19b833b13b246dc0b781f90462281464e8d5b03b2076c4974a058bbe0cfc19d89cd1293239c0ee8cae82df05bc07f802d129127663c8833f21e6276419f8ca702221e44118833b168e24d40ee849f19ce04fc3c88111140a29624ecc33f194e04443c88231027e177c19d912f13b224bc47381db19ce24042bd86c91275276608885df067e329c3c88231225e0cec08489cd03ba2764673423196de08c449c4a058af61b245b849d982220cfc4ce813f0af61b244ec413f822204fc19f89c90f222ca419d8ca716462cb40ed849119ce160452749498e6a05b48ff80bd039a4c044a483bc8b9f4cdc018853d21d1044608185f7119a0442295c3250b9e4bd2088c33b022214ac19f83d912c1173e1ef825d1fb23072295c33b12420cfc088810f1402116465394970c3e0b6c63d821d0a5615d46bf452b9f9e151c502852b0bb2173a63dc33b12420cfc088810f1402329ca4b861f1e361aac38091628f23040c65546198c32211a088c111021e329c2fb8103195a233430f813f0bea1e4410e8f1b0d561ab435287230e921b3463d8d85256235f26c2cca7111e22c455686c918ea360e2ec857b0bc535f60ed930c98f7043c5d88a6d18b7076c4234791995a1e443c9c5891f9d1e46088810f020632b42fb88cd0f2215d48c58ab10af631ea3c8c5f7119a329c3c8839915411e463c886cf0e82178c2ec839918b51e4642381db07323162088c33f0bee040c65688cd02220e6450b4111995a0444653833f07322862364c5891af90a0e38f81dd2761044619b8921067e17d4088943702da124430f85df194e0a0a190cdbf1c06092c6f24283867e0cec0fc831b264a35bc141831f1bf504460888491195a187c09f833f1b061e4c3c8899f0d9215d41908d7d135d0c8616d85d90bca1cfc3a486a50d721b541908f1a8d93124416d85e723ee1cfc3a486b90daa0c8619086c906ad360e0858921067e23d42c090609aff45742f34d7da6d214b49984d2f8b1e462a673c5e70e8e1c8c2fa93b099b71c8c9d845858b0a26b2256cfd918ed094625685c704a118660ed86cd0da619a43868723208a12bc28780cb0c3132de9d28358995b040c2ef8ca70bee32b4466929a995b336c65b8cac8b8317042884cb783ba32da66dc33f19b632b449088f511de339c47988e322ba38ea68dc6fb22c5339e1cf88f099b732b40ed8cb78676329c19f81f90bbe32be18d8d98995b040c653833f0bee473465688cd130932b6653833f239a040c0838a21195717dc466461f820617dc466861e96db27c4083894e908b0cdc19f8ca71676272c59981db08761f762bf91d68c3f1f742fb833b066e0cfc2718921194e17d430f8b3b13962ce459b845908de1bec38f86508c3f0cdc19f87dd1242211408789f708b226842c0861f0bcd) (q (ReplayFast.packedGroup 6 0x17243ed882b141d1f6e50f81f9023a23d40ee810b0fb517262fa85f7067e11842c289210b9220ac61e8aab00ae260a2e4c4e302de2484653833f066e1184118833b021e076c2fa85f70b0a07e408e882b0b92123c67f482b8bea419a2e4cbdb12de4e2c24985c889c72484653833f0bea17dc19b84610b0a05bc118833b09c62fdc55a8a2918e24e2c35286cd131a075c42344e38bea17dc2c284e313f22fc408781f9023a255c0eb906717ba1f6e24b8cfe89c717d42718a21239a23dc5ae849720ce2842271c15309c61f6c08389848fb72d3c4c2416f846211840888ca712420cfc19b833b0bee17d40b78bd11842280c61585851832138e9c5810f08b24b9a0b7c16f12420cec2fa8111184e419c0bfcc051516015c4b1416f867604440bf816f183e0e7c60a416f8bea17dc19d8337067e0444230817f09c6329c49082310b0a2f340a987db12c2041c0ec81f9023a33ac833816e8fb711840bf833b0bea17dc19f8585183a05fc2fa85f7066e0cfc2308585067646a4490943702da4b743008bcd0222138c0a9887710f616b40608b9518362a249ed822f20ce14bc601843b1ac63fac06e8d5519665074660877b9f6a522a271ca090b0a27fa0bfcca706760cfc11883370bea05fc24784e30fb61dec8338a708fb7419c5e4477b82a6325c9c5850525d21a8a271c33b02222f5419f8a0902a611b42fa92b121322b3c387417f86760cfc11885f7066e05fc8f78b5c82ff138c3bd87030df6196c38f894d25ae1f6c381866f0d5a47bc34c82f302fe27ba3edd2bd10c61dea3cdd0e30ef508c62308ca712420cfc19b833b0bee17d43cd858504622d1c5a489cd16962cc4497875183b21d42118c5f50bee0cdc19f84610f3616146538921067608c442045858b0a17aa118c23114ba296c5288a591202241c3a8c4931d351ade35b882b259e2dba35bc9311272123c49a42318bee17d416186b704622172364c5c52596143a35bcb3b166e076c8338b33091e1d42118c2c303ae0d6c36686690461161622d88cd0fb61b2411983d726a108c60eb823120ce1612118cb7704623ab22c2c1d70b0a2d5c5aa84930d6d21764968939126e076c0a9835b0d9a19a438692cd0206233430f893490831e6c2fa85eb067e21044ce484586863a7c8604841867e329c4eb88e703ba0b0c1ad86cd0df60cfc4738ca7124227544eb84610bee17d442089d308b61f6c1eb813e90831164249846e90672d244e6815316611b2622d86c8905712742498b54903f2a3486790c08f670de49a1479b994e248419f8111066e0cec2fb879b13ba2d445c181db0f661c7c287843b16be0e645b547b3968227745be815316a22e0c0ed86690e1a328484c8103119a2dd23cdc4e10bea18023c8c39f236d17f627087910bf91186230879a8f5b07340b6479b8bea17fc3c8c5a503a914ae35d86bd0dfa19b4388877b0c2a141484c44618676044429584610bea17fc2d28c2e88c314ac088833708c21ecc4ae845b194e2fec3c885f50f360bbc16b90d08f371a94141849d17c617fc1cb85a518dd11863c88ca70222248429584610f5a1e6a3fad38325991e6e3cd8c848f671e446538111124214ac23083370f662fec5fc8bf503b61fd4366835b05862a0a3fac4590df611ca3d9c5f50d321a8c3558e950cda1e9c0a98c850f5b076c34c86ab0e4616f62fa85bc8f4f471c64292a125651e46088852b08c217d408787910bfe169463f47a3919a31e23cdc6990d5619b475681d70f091b26a1284868d6f2d645aa893103b63a6a32bc3430d6e2a322e4c6a50505161624e875088c3248419f8461022214ac51644618222329c19f85f50cae17d419f81110b0a118475a87b70f661b22230c5f506760cfc08884610b9228543cd88fc85130a2482f859c8f370cfc0ee849d0ea226ca2e4c33f0bea0cec08884610f361e8c2e48a0d0ea723cc24e89a9141a1d4c47945c98bee172446647a38f4e1e8c68d871e8f471e9c23686450f46138437d877b28723c8a3d3c493091e23ba3d1c64509c20a0ca1c88fa8c8b1914285843b11dd1e6e4ee8eb5139e239c4ce849d0ea707743a8c2c30876455a390c10b16b916162fa833f194e04442c28657a33628ca2c2c5f5067e04442c2919b13b916162fa833b066e0cfc08884610a5627b42c289fb13da0d0c6518d37043a3f3a2c2c33f022215d42fa833b066e11844fd83431946188c1ab825d0da2162451b94490c3a28542d0843b0b8914ae2fa919a88c3466c5044251908238ea0a1c5db1d5104fe1bc8739077904460a1813f04a20b6c08889210bea1a643518e950a5611842c28ea90b8e08d40a992b28b0b15fc0a144618d321ab43a484608a5704fc08882510d321ab43a48143194e0cfc29585850bce128447b452b827e044412886990d5a1d240a18461893649ca0a1c13f04a204446538921067e0cec2fa86570a56050c230839b0d321aac391860109c21c843a8850c8e43127c47744618d321aac391866d0bea076c966839b0c021384286849f12dd050e09f811104a214ac34c86ab0cda195c490833f02864b343904143822204fc32b852b067e488c12881430d321ab43a487a70f4628344f386c91446360c4d441438d321ab43a4814308c11c862fa92230d321aac3918a1f03b616f62de91e48a57248419d833f0cae04fc12881110bea) (ReplayFast.packedGroup 6 0x14bc0538093074609d419387da85f3005423593d100610bde19c88da85bb046c2eb41f183b625c208dc0150cc502de27c85c8816b16949d440a7899e17e202ec8af062d014626682dc809f00548d187ff04d211aa010c0df239100566ea858b0029007e16c81031d51005600a87df0f7a1d743c3939d003e1f4c3ea80211d65013619e861103e20dc2010c5db0f81007e028804f009a4e6200ac01f0042375400a888f062e1e1c894939d00ba202c40d88210ea21e5c26e881680bb37540108317273a44a43c38015111e017442c88b9093e029c87984dd1135029e40786490bb215d482788b280bb124c085922310d62d744624021910e007e6ea8015111e1e1c3b187770f161244913875709ba1dc200ac78705f202dc00f801500ba046c87991210c1600841b283dc80bb0be46ea80b5014e07dc00f80150236013c026831721e601746728d0905ee345217cc0b70c163a1a010c01500421d9c112422b85be08ac1a582f887bb013c1ee824d04aa341a3b3ce71016d0f760278d01049e340a165cd07049a340a09ec4d31f5102e625a8600816f02e405b87670b1a0c6a05cc3dd01721f5c05a80a7009a04f40fe91390fb233a44458a03049a360209ed1310fd60f7405c8767003e1db43e4813d10ee0b2c6898fab27da0c6a43bc0b90fae22523e4c04f009a34fc6a1476d8fd602e43e482c307ba05140a68767009a34b43b6831a85970f7405c804f059605146dd824d1bb10b2e027804d1a72093469d40b78042005443b80b9009e029c05b82cb044a36a2501c01f0f0e423243bc04f017202dc05382d307ba1d9c3e4804d05860c6c3b68d9310ee338a3b6c0b5014e07f49f681f487bb0f743b3858b06350f763b683dd0b1a1832468c33911a11f3620883aa87bb0c6c3b340b994061f5c05c87cd0b1a1f7a05cca030fbe4cd4028839907ba029c05c860d08a1280e3b385df063527ee085921e82870b640a149f9867e021c14c47839fa21b723b3c8870ece1e1c3bb477d86860d623b3c8871f163754027804d0f161e0c3be85db0ecd1df62f2873f0df64e748b1877c85ef013c02682f70ecf0c343b34887809a007c00a8787023e06ba43ed3af1a8d21de3c391408f931f244fc88870b024e7443e909309e2223c3c3906110ed27e66ea858a93eb16942b943318baa11ac13a833093e7012496149ef84da0cba4f6c5d70652501a4f5c33525120dba4ecc5d30baa15bc96c92ea9367165c2ce82b9280d26b616f82db1659268685e91969337499c8f9494d8a6608242a3462186864e7c3108d828f8f25343e3498380de473a4a6ccbd02f605d46584949821a0a62490c06500d632e2483c4b9085a4d2a431c1d1046e3ae231dc4891da61754415407b881e10fc31d807a90bb01a4032806b19992106161899a8e77335c690873b1b4920ae7d6943a8feb05cc8d747db8bae11ae235846900611e9e20490348f47028421790568ea707644fd46ff8d964c4c2de466b8a7a09ac2cc465b828a3d9a199c33704da0a5211bc23706651946038919e8c3f019c7d14619993239822fbd33b2522138a2e4c463090d16162c281a28b7b00dc066814700b1161688b81708afb01a414e8f0689c711045874473a3623e0c9de446184da4eca118c42f220d05be2778cc4829f054465b411184d614f410d410d867e0cdc2fb8ca7022208c40b7810d029e28cc4fd8461144e233423981dd11f911ce08186990d561c8c2de8a3288c32484086833f0222053c5168459194e28cc2308701143a0e648e5846e88c31aac118810d066e0cfc088814f13f60b6c2308a1d146e0bb41e3c21d068b462c1cc858e829f329c0888921021a05bc1188337029e2fec2fb8345078e040c3d143c7990a1a64355866d1d5a075c4ca4345990a054c2fa846d021e4e2c35186ab1d2a19b43d3414f82222484086816f04620cdc0ed814f078e0d146998ab6878f08c40b78337078e054c088810d029e043c2fa84730df61c7c328849312b911ce22c8472878f08c40a7816f03b60444490810d066e17d430a866b0cce1a9c74a861f068b4e2c5fc414f8222043419b814f068a2a0c4ae805707362f8a1a2c10d02de04444908231068a2adc4c8834785860a2a1a2c23102de054c0ed85f70bea1804270925b16d1053e0b781db022224840868231066e17d46398bf51566054c65b8347068a1862086c16f04621184653833f066e0cec2fb85f50b0a138c2e4857d029e0f1c4a985f506760cdc19f8921194e1184118816f0bee161427185c90afa053c1e381db02a632dc1a3834503f2047448694370c0205b4270810d19d5186630084e116d204360868618878f076c64b814f03f20474833894f091e47020a7c1db020e19140fc811d19f20c4c17a86ff257a124c38186fb0cb619bc356871f029e0f1a37fd06717b2127467f4645820e1fd22bec4e3194e0cfc2fa85f708c216140b78231067607e408e87db077e1d4c118816f066e0cfc2fa85f708c2161427185c91056329c19d81f9023a1f6c02b88410dfe1bec30e871f11f215f424783bf0c8a10ec16184e125821712420c33f046205bc2fa85f708c2161427185c9194e0cec0fc811d0fb6123c8b1482b9342238c88789a88fb71f6c0ee882b0926042c67f482ba0ce28323edd06711dd17260b784e31242329c19f85f50bee11842c282310676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db65028e311a6a176c2f0873d0d5e1cfc35281d515d22e243b64ae99a6a292c574861a971334d42ed85e10e7e1a940ea8a05171221c2502c1d51c6234d42ed85e10e921b5439f86a5140a481c62e85df1a6a176c2f08e310e7e1a943a486d5063238dc5c48df89c6f34d42ed85e11c621cfc35287490daa28145534e319a6a176c2f0873f0d4a07549038c1d073e304a579c1d915e538b629690e88c37176c917861b04964a92707d06b1bf727e401086629aab16246aa4df9a45e1fe410e810309b60cfc4cd914303a60d6c15e8db727d20a426fac29724160a625a6c35b057a092c14893e91b0d288e1178b4c8edb249c9038b108cf713fc511421f8cf6087a198c76d0662273a6eac3b50eed373603f80c09b3348c46cc4add95ba07526e4c7fd03a9202e05f880a8a6314b429846218bb218821d9c027076536ce04d8db29b5f03546d741e581aa0792205c0cd081536f62c492b48c7b184431e43dd866e0f721f3c4cf07cd1c6e070871a89eb182427a492180ce24821a6c34d0b31017e040805e853f033c14f480b8166202a6dac0bb270105660de81588b47118c2d14db381323d3a069c0d329ad004e0db80129b5f10447f041e5836e07926d3cd932675221e7988886902f4a2440b4ae986862ba26ccd1c513ad2b7656e89c49b274d04948849b161d358e2eb837f08f24e22465c02d0772358a3c2c49b09421e1217bd4330c01013e26888cb05ee074c041850d09c2013a291c1870a450236054808c9b173b1c95c92b485ab0a3416a4d858bca3cf439f82bd0cd248d414c49af8aee16044d74d7f8a4e175a69acd35073235fa6c0ca5d092229626bfc581154d355e0ec85109aab0edc9b4852d25763b1a6a2c1451a8932fe0e786009783355ca0e8cbf1aa92dc69208b7097672f042488bb29afb3274231930323e9358e23292ee9a970cd440b4d43867e350a656ccad0521351e08790e49a8727e414c808326d52e860978577174134fe26990e69a77036414a4d39862e236a174c1cd05d10f2e1e783cb1c1d34d62bf8581153934ce5698d89158507460e8830e9a5b4ecc7ec8d1b8b560fc2159d0bd056507ce40781f306760dc268cc1cf061d345601888651f59297e2c08a5e9167083c23f830e825f04bc1cc87d1073a0e3c3ea8d150aea22ca68acd15025e0e6468c4a8f8b022a3a68cc57718d5345609787d10aea14b41db932f224608f43cb4d0789f2133486e4cc188ce4dc2097c12f1989328e1ca8cc0825f15fc2c0852d265e2a4c3e8857507460e4c65187d5025e1b8454e4d039116137a673c4f92045339626b86111d0d32ce23584c097ab406490e8bd4916722cc8c54a5f8aee297a55cc02f1965069e2c08577034e2ae2547c577151d338e2a1882a996700b46594cdb815640d2159c24305660a42662c57f22fd330629683a518f532f69b88118997314bc9974167a17a059a659c7d10f2d22ce3e885750a5e4cbc45985d7073a4cfc79f942f085e1662658c135061d32be121933321b132b6912829499570e94654c7d521d132862e98ca0994f34640a38d9899471f442ba87af87261eba650d2d50a8d14c62988618993f05e434d44f589ea18021c6c38d0fad2abe26585f8834f1244557408d83d20cf4268815f034e0234a044c9d88c6167a64cc33d222d0966170887104b132561708259a45643dc8ff8258990311742eb4c7b88be21da614c10d052d1f0672587c0887b136c2e8843d08f52fee24c8495126115be2e884810add2fde86b84351fd12fce21a82b5018118ee09a863a97ab13b491d4bd3847a15ba5e8c435111516be2d885af01810c2e077830a97971f5441547bd88ca1ef25c4d2510fc514a626a852896d30fbc2cb4b4f867e06a604384dd03512cf62d385a9018110ae2d3910b085640aa0a0cd4b0282367a59cc21904f92b3e8ff830e95670cd486b8fe9288a43da0c0c18109612a0e22385fe94f713647394a7181563962528c5f50bfd07d605680bd03e9293e85e859c945f05744074a2389fa030250fc33d09b64a32508d4371d71281691787f9043a040c4f54a0387d616424f5d06b246627e2331c33f0cc5276e7d08290933740749f343318eda48da174c52702d60ba493b4015802a0cc2328c0150ca1260e00a89828c77005431d47db802a1f6a235c01508d5236e00a89ea9057005441548c5802a266a2e7c0150b9d011e00a804691730054614468d802a1a32459c0151929226e00a89da887b005421e45a3802a168a1b7c01506dd081e00a8206876700541d94537802a14da44ac0151df5003e00a800e911f00549e640fb802a03ea2b3c0150acd222e00a92e4910f00549454877802a4d22432c01510c921ae00a91f290b300549fa4821802a4fc240dc015270d205e00a9298901f00549c9480b802a4f1a3ffc01526f91fae00a92828fbf00549a247d9802a4d6a3ebc01526591f5600a93368fa7005494047c9802a49a23d7c0150f5d1f0600a8f9a8f7b00548ba4797802a3f8a3c5c0151f011e1e00a90a48eef005481e41eb802a07aa060c015018100c600a803088bf005422f4771810203923b6c10f021224c23b3c1d706b51d8e1ab825d057a432a3aed4170bfd1d5e29a93748cc7021c14b46498b4a18122e4c4bb039a41ec2eb458ba6da14742c843dd84da4954050434ba6b23cea193c01528da) (ReplayFast.packedGroup 6 0xd32430c3eb012609ac018846b1d3240da162c2a106aa0b123a6d2011cfe218230bc01f02563b143a6801f2316185c1eb812b0a5e51b47388f1784d61e5c78ac4672611185e00f812b1d8a1d3430b801e9d8b51ac02282569b7f36fc8c54ea1a40239fc17592be84c70a941314e6588ba0e94a2185a51d6a3994135811b01fa4f6230bd18b0bbe163c190c52f1d8904ae00f812b064217de27c86488643007c78a812b073e462c1668db10bbe0c542c48ef10b4a3dac30b85f70641185e2ef85f70bce1cfc37d8ea10c2e291278ac12b003e462c6d88f018a5e3bde77f89f488bf0e548c5852f28da1f4c77b845f0aad3bde1738ef68c2f458c30b8a5a9d4326ac8b189a88edb2a848b18aa282573a8478085d5003e14bca368ef11e2a0e641c983a30fa60d044d9863f07d6364c2f3873f0e921bec36a812b15ae1db4577412ba2c62b9c4e0812b15913c3e2ea852f136634b41f880bf280d3c067808f0f1e2a0e649784f15803e462c2ef83151b62132c5214f0f803e3c0e29790e89e03007c8c585df1e0236fe1df83db062a36c470b8dbf070e3792780c5df1a5e007a72ac52f240239fc70485ad1caa09dc5ea4ea1803e462c2ef8ea093b742f411d89da9dff157428e88829dfb2b3c88c4cdb8d82336c13f4efb84de352a77bd18b1b6213a23ddc53f0f762192195d0bd06553bce3088aae9de315d48c58d3489970b346db44c38996130a348c1c10d2138269d9888304ee02fc883468999b234947008df71c1200ec12786889ddf005c76d8ded24ed3bae80284bf26553b3e135834c949b3b3c52647bb815e029405880b321e21eea772c8650fb53b4e2ac8ed29bdb37b41874ee380e201b405280b121a91eee6d487ba9dbf51b47654d7f8a6a35fc3244edb802e17fa76cce3d23fe121a767c2c315e9399629a85a50dc239942b94ec989a23b248964ecb8b5a16ac0604ec985f217ec08d4ec781b6068a16ac04305a93b162d28eb50b2214742b94ec384321d7275bc60b27193ad62d293e928913ace0ed843b09361442758c32520863abe12e83df1fb13a7e2d285911d3e39ca754c3eb099e4f7426285d10bf636b2751c7970b1d195e0ed8656929b09146d8894c9d430e6c2c74e9f8966481274dd2c921353a3e2d28f6a9d0f030433d930a9cf716742cb85ad213539c6696837b1fb1346e68d859c9cd73fd43004e619c8e17fa72dc4bb0c09395600e801b0b5a16ac13b83f10b3937b623f8600976705b40e6860092f725ec4b542138072084a5b4c2a7054a37b2301c3f1280a180a08dc59b00e2046c5b4803092d307744b44a098eb628224e1c5d90bb62eca3a6c4f924c21d3200ac165002a175a05bd3d9203a02da4b4c1d71385257e4af896903ba28ca719d163160d34c624d8b089413046c640496992d2257c5044941829a0514698456d8a6a1664722856c90fb41947e08596898f250447e446982ca134423483ef098d14ee096887c860b14ec1828e549a8b51a41484c2b9c6630ea4cacd451c15257e0ec81d7185525064ca81db12d107c60f8895e90fb4c9443e894082d300b426683ef02d139662af85988c0716ac3014e5587d2167227bc3ed09ed38de1f48fd89bf33edc6fc4e31a6a20ef46e2cdc5090d38660718427089d384e0e6848a8d1b14bc346469f9c1235ec7008e271a4a1a7c66c4df98a6a1ef247cc22f11f11ef68f887bd006137c683291111105372629a90e89b8b02f434e4dbb88762a925e0c1a100a51f1e3e3824d178125ee21d897a9b634fa41dd93b29b1737940a28d3c97ab1f7c7ec4bb59bbe0f146f14b9181be4dca5c4c2b904ed166e2cc859b00e6046a5a6cb4d049a093c6dd4b4d9bb209546d84ae98792371256ecdf1078a37ca518c4b70bad281e05580bb03ed281606681e687970f2c70c83c51c2126fe070845093630ad42d949899c2637ac2a78e228ad72194654452397aa0e5c3f1901926c613b42b591a70a45259e4fc866305623d3221ec43d24a5252e78d8b90926b2e6c24d8baa8efb01c403690d28edb26fc5878ae503b61df230dc21d28b912862c48d8a85f714b43ed422b86863a8a114c0ab291d07be068805a809f0d0c546817503dd007e027801f1296128424c8ba3176a0e5c5d6401f809e007c114898909223fe44c942298bb634d400f85e30e7e1a94027822b04521f8a115c993093625d41cb897e845349440ea401f803e013c24f8ff90bb634d42f1873f0d4a3724518401f809e127c24c801f1ff231da00fc5db1a6a116c26d847b003e075209ec935092224e2027c04f1296075409e9245176904f6027839f1759013e3b689270eda259c4898d350bb6178439e86af0e7e1a94027895b0686186c0ea404f8eda259c489804f11f634d42ed85e10e7e1a9409e89892746075209ec337027a34d42ed85e10e7e1a942ef83190eda259c489804f03aa48bc10e87490daa0c8c0fc8b4c809f34d42ed85e10e7a1abc39f86b9009e256c16f8343151a4e6c677822b05f63a841148f1c809f26c40ea8989067e1e2469a85db0bc21d1c391873f0d4a1fe408192f91326013c758898e93630cfc3c48395074a1fac13488168edb1db44d88d350bb6178439f86a515b926c63b68a05021a34d42ed85e10e921b5439f86a503aa1ff43fc89b11e46211c09e8322940b1db469a85db0bc21cfc3528dc9140d)) (q (ReplayFast.packedGroup 6 0x169c19d84b306ca0a6402284b7874e40341be87b28967169c7fc800d2316177c2c78e7f263e3bc42f984df0bce044c1b182c9206a12dc868830128da121c24484b309f61a3225bc73f0df6137c22b84b708de32ec50b41138676044a2d3ce7f263e480429785a70b520cf495185f906ce06b485c804501560e9c5ea837d13d916a62d38365231613dc00685df0b5202dc521852f169a0bfc95f45a985c235fc91545a7801a462c7fc852f1de2177c2d384d1016e0b842eb84570bce1cfc37d846f1609169e29784df0b4e4afc23183011366520c24345a785c228c491544f78bbe34ba265ce7d0611117e29783a528da0c861ca8ca884c30cec14c868106e907ce3088fe917ee13d40f98eca82270a643408370816f14bc2c792011c12169c2d4910704ee167200acab3245500360898bad001a0054a36852f072a0e9405b833f08be3b3c3eb40b7874a0e5405b8734802b044c5d68015001a0c841304469873a0e3c3f540159ff2462c089800d0bbe0054234874d0bbe26f45db44698cb2003200ac4d10a5e51b419c816508d227cc3e9801484c32b54089c11304c22a9a22fc39b0a5e399443e84ca84c3177c006845f09ee14bc19f8ecf28da09848c544f7801a13448c5918509ee13e43249002899713e46be445f8226290a16fc73f0df61db2128c73f0df60942095c2df0649044e089800d0256007c26d8e73161504ae08985df231636c41cd858f1e02044c1cd85df231617dc2c74113822631740068113003e339409584910932264a095c11318ba044c0958ef10bb6178439f86fb22c6318a089c12b02260034190c33f0bbe462ca36852f1d9e0986190858f0f2e0f5c78a415f867e068c14283708257044c00684d1025639cc00f412b82263bc42ed800d067e44b42f1845f0e921b5474b812b0bbe462c26589a71c56040c0af81d3108e26f494f415f89a20cfc1308017262a058c0af80831d9619ac76449bd87ae46124d3c33f225a3a5c2d1cc9d0b45132e00681130046462c6d88ef10bb60cfc89685e30e7e1a94268812b0bbe1d3426589a724a209824d3ce9702be168e38c84d1067e168a3a6c52f1b7e3a822d1c4f70b46203c133829089970da41b38db688bf4bf400641139616177c8c58db10226177c006845f23163bc432c84cb09c612445844659867a182c89644cb8bb6178439f86fb1c662c1222fd18b1b623394089412b83aa177c8c5812b09960e6c2c7845f1cca0c82265c5df02560c548c58db10bb60034778865916c2178c39f86fb0e9a12448db8b4b0f26132c5bf80230c422cea3a6c5df0a5e00342378457158a36fc011874c8cb3003497e845f8bbe462c6d88113859a044a095c00d0256287c5b0412b801a11b4672833d0bb63bc45b285e309221cfc37d860b225a0942082c10f21c246ec2f0400d801a2eb4006810518ba3bc42ed85e30e7e1a94095800d2746286a095c1d5001b0414006845f02562e9c4f29229175504ae22f8105001a04ac5d38ad506763b147798659021e279232ccba90cb22e3222fc00d164d094e08792e7274500368c5825307ae0e74297946d0256003419d8f171a8900362ed8ef10bc6117c0828ff91de2176c2f1873f0df61ae48c582530b120e746d8812b158a0cec7628d4504ba2d945b08a5713a22d9c59a849123b62d3411782df064a00340bc8cca926b315c5f2920d142d117e39f86a5020a26f458242538bbe462c2c7810502563fe41298e9f09be39ca129cff9020a462c2ef858f025617dc26f8d3084a32d84126d16316c5044e18b8db6820b0e6c7fc8105126a041422f812b06760e946a293e902263fe477885db0bc61cfc35285df1caa1fe4297918b0206163c8298ef6820b117c095833b074a35149f48ff90896044c0828ef10bce1cfc3a386a50e4609345d58b9b13ca10ec5d6826d171a09444d38f1a849b117c095833b074a35149f48ff90226041412982d91de2179c39f86b90676177c1d28d4504ba09345058c39231609b42c78bd7064a054c74f8c32849b3bc42f3873f0d4a48bc3a286e5089610ec1e983a9049a2b724d3c51102f609541268cc928ce375a129c11305b23bc42f3873f0d72117c095833b0bbe0e946a28ff91432319c12e918b04da163c5f4832502a63a7c6304113964e3fe46dc845f02560cec2ef83a51a8a4fa47fc844b02263bc42ed85e30e8e1c8c0828b53252e1ad4373851109c20ea40e982530b1e14fc4fa81d482273fe45b241059e1e2a4c24d8a6b08be295c7878ff902563c741648ef10bb6178c3a387230e7e1a9416c844b08da1fe454989a708764dfc0828511022640d466b4f1d9de2176c2f18a5708be3c3c095833b052209743a387230e7e1ae435282d90ff22a9c54989a7087645b42888a7902ea0c92787cff91549117e7fc88f115aa3bc42ed85e10e7e1a9456287f902063c3c2ef8b0b1ee214bc8c5935920a60e942c791071fb2165c22f845b280d3c3e7fc88f114862c2c8c58db11699395661c849b18cd36e65b2849b16a534c630590ef1ca923c66988af68e6b116c297946d21d2231478746178cfa23c20d7ce17035e25ea095c5df003e04ac30b831523160e640868db1072614bc1d1839f28da218431f8f19069a3b3c133803108ce3ed439a858f0bae164407c840105320b4c06f91430cfa4a6c6dc47358e6a4c6278cc33704da) (ReplayFast.packedGroup 6 0x328a116c33920d90746585804d0b4a164430284f9280906be3ef8cb2809b06bc1ce838f001a00cc0e8804d067e3b8c3ea85df042a4d72046c31b011907460d7839b16163fe438b8033059a3bc42f381d11ce242f45a682de83a308b400641af9ff20134019800d0bbe098419f81af250a0e942c7854703a221920d7c04d04c213dc7fc8033001a177c900827f067e163c0d78d4324160a5a13fc33f05c241b41bf900d278a4e240418a830532008400b426189ee2c2a10ac9db056501ee065807a809b0854006804d08be3fe41cd8e54842b0034026845f1ff200cc58581d518d604342ec832312fe304c50d81071b09074609a831b14c1023619b89a120d90136026800d0bbe0854046810d231651b42978cb9045a0742128c10f13f908567788261009a04340068ef10a5e3b142f3873f0d721bec116834d04a2085412e8934845b32e4297946d09f2118c95f82e30f2e21f4242421588ea458c10a822d11e9098662e81d5020a286a0e8cecf1d4501365858033001a177c8c5946d0a5e023c02681f909ee0e741c783db059a0c6c3ea80e50bae0c2406b81371d95035e2cb89070c09013601985df059a0c6c0b78e71217a36dc5214033809a1e4c259803301ae0b1c0afc60b1505035e25980d7067a0a6430584fa82bb05c40e840d7809a1e4c7fc80330c163fa45fb89b10b66281c1b8833b1615023662e849912fd013600685df01ae0234026929b1126044e26d88cd022a07b2026c261009902360068bf71fd2035c01985df1ff24a6c08989b102ba0b2481a808c82bb2fdc7f489b10a5a182c85f815f1cc211a465141138c16044c2ef800d0066035c7fc815d2535098631e8e190a49086622d839526e207b61d283950ad50576449815d0b46116c2c78547072a0e949b887ba82bb0b8419a8e2d06c1035e019800d01ae086419e860b1fd20ad40ae9013088e0b3c85f8f5708ee098406d836f0ab609fa0aec00d0066035c7f490d7056a08642ef81ed059248040ae86c100da19ea0aecbf72456057442c88da83db0034019821901ae3fa415a847721ae182c22382cf0a5a07b406d855b0b924cbc98f81a288ef3fe4438427f89b60cf41b19409035a0454431421981ae00cc00684b709660cec16482c7206a0a5c038808d240209fc7f490d70ace0b84a19408d86760a5c038852d074a0e542c287d50d82470c10c8477011912de06b80330c163fa415a844681af00cc00680d70a5a12dc19e84b305220a64404808306420df690083a706fa0de483a91c3282e15ca2d1c52d1946098423444b7801a035c296803309660cec14882991012011419084b68b0b09a463d44b7a4020e9c66d837d20e912ce0198b0a88d30b8c320427d8f7a00c42ea83b909190986742827d1c8e2ce410b8ec109020c3a0afc2e1257e325206bc15f143e035a0afc033001a177c234833b0522098419d815e88d300cc2ef858f0c163fa454182bb1b52290a1b0c2e124560cac56784cd08b6233472582331979035e2ef80d706c2163c6a143618bbe0d842c78ef11c390d867fc803301ae21c40068ef10bbe05cc2c782f5035e151c46b938f0a622ce41818688835f163c022936a81af00cc00685df035e035c19d829104c3163c9b48cda81af177c778858f16f6035a0d7c335002a057e14c90f704d20aa419a947f05c20acc77e80451dc9035ea488d2480670034a36852f006602de1ca8caa811b0d9418340339ff214bca36800d0bbe00cc046815f25360e741c780d70faa02dc9ac833d265e20ac767931f17220b3c3058a111d8d02de2ef80b72535057e046946d0c163fa4a1b815e811b3fe404684df1ce602342ef800d1ff200cc94d839d071e51b429787d5035e175c3058d2d1c8a37b20d7d0f704ea20aa046c5df001a3fe4019918b011a162494d408d8a5e51b42ef858f073a0e3c3ec403380660e74a36800d071e1f543c9852f011a182c69685d7217a37b20afc72f1d95035ea3690f704ea11a205bc39d071e51b429787d8811b00cca36852f071e00341ce87d880673fe4297946d231600342ef92011cfe057c046833b0b1e112c05b81730e32008c0d793590b460d3414280d706d207a41b0818d11162cf420694350b2e1f7c0198cd11c2e387c7058d6f1c36032c03c82af0c3e18c206bce7f05ea4c7c2c280d6835f1c6419d946d0532417c4418b3d03d20daa05bc00d011a057c7fc852f28da3b1405b82c9206a2dec9ac844b05ea09847378f97035d098606b9021194e185a06bc44b228625ec39d8d4e816f182c130408d82be39fc900852f231600342ef80d70b1e02349ac8b911ee20b3c25980b7220e465c2af88828967036c25b8c9926ae43f42ce408da316177c0af808d11b602da046c0d7067a00348c5852f02be177c2c784b7011a13440b98e7f28da0d4c98f92a306d607b40c48b3d276639147ac40d782be48047fc852f231600342ef8b7b09ee112c2d384b70966035a2d3ce7f0a5e02dc170922b0bae39040b540d7a31614bc25b835306d6281c13b93b30abe52448198d131a42341468880d70d1d12de170922b232e175c2af84bf0b2d12ce9ab944082bf39fc8c5800d0bbe4c7c2d3833b0b1e12cc0af83650532020c25b415f80460cec73f852f231617cc268834d1dfe16a41b1828502be16142f0ce131d7116a619d829909f7067c1b844b3801a))) (q (q (ReplayFast.packedGroup 6 0x51b450385a3006108a61c9833f09ba021c0d5816328da14bc21480ff81fe3a620b1d2fd25f6021c26e833f21924c6c1ac839307f20e8c21793690f2611ac0b1859f035615a40fe80f30452432a217d2fb0a8a37ea1acd32b01c20d62214d2fb140e37ea1acd32b0732114a18fd38b0d463a5478690431d5e412a0b4cb1d02d22ff446e8b9118d905a658e831f085e30b40b48bc506862e140a78c6c863f10bc6168169178a0d0c5c28a35063e322c0ed865706b2054c3668c870d4a1a6408190530cb10c7e51a842f185a05a45e28343170a0c7c546815102a6321c2779177174e31f20b4c169191d053e0a781030d321a8c3528f0d0d9a1d8c7e9414f89ba021c19f906b0356074c0a7416982d22c7433588dd18da14bc1d1916f179505a658e88dd0b5616b40b48429067e19146368d4d0b2609ac1d184dd0c7e4cac1c983990d0200c48fc8e3f0bad10a65c28a35063e412c0a98c87163a0c7446e8c6d07ce1cea18fcb850d761a9c34c8c6d073e19620b4c5ad085e30b45c2825d02d2191451a8ff91916076c65b8c6d02a2054c2148c8682d309742d6831f02d2191658e833f085e2374636852f1c6e198c86583a309ba1f5450385d71e5e38fa0b4c42f185a2e1418e88dd146a3fe464581db10d231f43228169190d19165c2842f185a19144cb4ba7a7161a8c78693a102a2054c9b18c86885f31b42178bfd163a23745c8c9a7191d2e063058360885f2e0451a8b1d0676182c5c28c8f18da14bc053863f1fce321c6458c7d02a60bc4217904b043a09741a64b81954e31b20c2c1070ffa07640c24b7b819a3b5a59ec4850916119c0d24b3b9be6093c7034b39987a2d5c0878a0e961312f49eb4b058036503256ecae915b92b3e254815885530cd494694550552516400a42a985525154a1e922b03260cd40c6819705c20cac77742a9866a48aca2a85f3159e0b846a9816b1c7a006401684e905512b3e7ab91de95670e4c0064aa7867a182c7244a9b867218fc83683a30fd609d413488708fd70e4c3f540938a5e008c1368f1901263b12530c45b22e60e54718856094a30cd42e685ff21ae290c4d880ab05720dc414a8515833e1452521c5cd150528c6085849305060bbe35286fb05dd28be30390129437041c0ec93848b9b008c1b042ef85de17349234a1994a241b250bcf511a3d281e1118221006127d63ec813893e7012c85c9225044200ca4f2c5d7041e03f444749db819a01824ecc2bb281e46b42af82ff13b12716077837f008d014e307805287770eec8d44325809601146fa41d18c1607441b042f185b6054c178842f07be0c9412e8fd8937b488487442f1821e054c17891e32085231622d8395074a23124d3c26d074638dc3e994989343184472144999342127c24c8aac934324342488910932711fc10745b988fa083a2dac04320c6144a2a7ca9d1f16153c2c785910b4a2a4c6ce83fb0b6a365a2a7cf8b153e366c69a854f0b4a16e22a7cf8b153e2a6c2ba812f1a6a3bc48c785b91b0e3f042a78d948b73366c6ce85b911060dec8c593b30416012c2978d9b0fa221ac84e45b98b72363a4bfc64b0db21074702914e92f70b0c48d49418392483a0a2c14b2296051466f493599ba33a2483c2c315dd05064a0814084cf099c14b48f991f223a23a6d327029632920d6c1ad0e9a06aa46bc56901763cba45cd0ff07e1226e98d91f890c74f6c8d4474f8e9e07640eb8c06861708cc08c87d5061521666ef841d1bcd1f5e85d82948f77076c28847b384d20be2121c39d071e090c3cb4021852e008414c47af87260e8c29f8bca8f274da401882230f5d090e09a86171172090a3b6cd3b19591d5e26792148e9b07142b4473b8a5e0e8c43047358c0e393a38cc2e523d9117622e804b24d51c5e02580308d1f14bc6d641678412059a0b4c52f190205a41d287d48d1b151c025882a8d1314d47228e588d030e4c1d187d4830b3a2c0c2465998fa043c51a464f9626043c4e346418b4a1d5a31ec33b06dd18c60a98b7c8c2f0b949b7448d826e072493a848c8bef136c4f945c985c216a419b9279150516a617088a28b4f175441545a384d6198a1f4c3e90061165e26e83390bf20594754403389a24c0c0194585a42e3ae2199c60b067a4bb493c90d717a217fa0e8c1d1066504f609e8499093e2dba2b3c5670fd5095ea2193e90dc1021619b826d04ae02142b6ce37102d159e13a88168a5716942b64525938a041458843dd87d60f7227dc02d02d511de173847689eb182427a44f7821a0d0227ac4f51d9617fa274c53510ed13162708648896f1d1c24d916089672fec97944778a7a13a20b4c45d02d111a60168cc085f314e423441bd837a2e02144c52f0511017e26e805e806700cc17c442f821e14aa1bec2e311350db624a810486c31ccc300432385b20b6c532427f81421e8c1f841d184da0f74a3b8461085e28ba05bc33d062e0db2026d47321fd00ce037807309890036019804d03a23b8c296800d016e013429681d100661e4c006827f06461e4c2d2859121b2417c08685f705323d948834323821a48046fa804506fa0e9c6a2829106f201fc169864f047e15ca16fc33f225909fe026852d03a21e4c2a3800d00660b8419b900d1ac6011414b829904ca008416980a9115e4afc17090d11c7a005c76d855f1bd909863ad845d0d2a) (ReplayFast.packedGroup 6 0x357c6e78de11f8e00d4065843700fa1b5c31a8deb1e0a40b46ef8bb52779038e01a8049086e0dec1bc8de11bbe2ed4a2f8e7681a7012430b8de90fa204bc064802f06f2377c73b931f078617bc1c683911875032602481a881870dec1bc8de1106e377a03dc1c71b1500e620a84131bd61ffc6f34013814a02a40698d8700f6331c06481730026051c2778d0900820c2a009c07b198e036c6e980391bce034c6c381b701c6378c2838763018606cc6e78013050e36dc1628ddc836706dc28384130e4a15f433b8f1103ce0b0c4ed401380f6331c06d8dd30072379c0698d87036e038c6f185070826004c2e985d5018602ac4f68d5f1bba019c1aa8ed4819301ec66380db1ba6038c6f18763018606cc33a8f110b8637a406494130a8a36aa064c01300f6331c06d8dd301c6378c01c8de70826034c6c381b7036619dc3928dcf042e032407c80a90156051c2778d0905c2010413b807f023106ce03d8cc701b6374c01c8de701a6361c0718de303ca0d546ee407b8072379c0698d8701c6378c283807a81bf052c6f240d381be034c0d9829d8a8a268a0d9c0a9015602b43bb8cc70ec6518c36d40d3815202ac0568777198e00d406f8763018636dc4fc86da8193038c6f180391bce03646c3850701b6374c3b180c3015a34f427383fd0cea19c4788897f0192377c2dd90030aba37aa04fcde5053a362a01cc0e31bc600e404f84150822103c6f58ddf1bc240b42418de51a7a362c6f480e31bc602b405580a501a6361c3c3866281a7038c6f1850901921894315864b0cee1cdc7de8f7501ce1fd46af40c98ec61b744ed8cc701b6268a01cc0130ba617543b180e31bc602b405580a51bba034c66380391b0e1e1c6e982a11bca06cc0dd81bf1abe34f42418ddf053a1b7431286d9277a37844f280c8853b052c80e8d0905c2405a0d9c0351ba601943b180c31eba1bb42a28db6807337740da80d3198e0194009876301c6378c06180351bca14240a680391cae1894315864b0dd219dc15583490c5a3dd48558d5f02e634f4194902081a71d8c0718de30186036c06c8dd31b0e0d540da8de50d2e00e400080d2807314240a68f731cad004e3b180e31bc6030c6f2829d198e036c06c8dd31b0e14240a680131cae37743158355036a4ff2009c29d198e03646c3801301c6378c0528003006e00e46848dab054637ac0d98ddf081634f423f89c483670a7466380d91b0e036c6f280130ec6030c241902d1a7a268c0d9865a85470a7466380e31bc6036c21040d3829a06d4069846a853b1d8c86380a5015a004c055829d1b0e1e1c6f280e31bc6362c0a58d0901de120c23f837f008e03246ef429d806a3794009876301c6378c2848e570c4e18bc31986f70ec6038c6f180c30152451c03c843f1a12103c2cf4213890634f2064cdd31b56084c79b80c88027038c6f18de70026140c6f240139bce004c66380e31bc601ee2098763018610fc37886330e59004e03d8ddf1bce004c6f38de106ee03646c381b701b6374c0718de308261d8c061829d1b9e3b742be429d9bc2036c0718de301560a7410982872092151499f42139b6e084c6d5429d86ee038c6f184130ec620fa009c0e31bc6104c3b180c3087e03646c380e31bc6104c3b186f30dde3c1414e918d00250a7606d8dd3015a0a8c14e8deb1b9e165420090ff07e501ee6f3861f00f523760bb8d5e8c3f038c6f184130ec6187c3798f1111ba374c06d80df198e361c01a8e571bc923761508ddc80f7038c6f18de7082601ec66380d90c3e361c0718de30ec6030c20f851e8c3f1d8c0718de3018610fa28fc6f30dde3c44009800100b501ee0718de31bce104c3b180c300ca01ec69e81c10a3d01ee0718de31bce104c3b180c3015a02ac05288dd1b0e53dc01a807b1bc20e044a0861f1abe3d6c01a8763018602946db8997218927e67d78626932f03dc2408de5008e052c68449418ec6038c6f180c31f7101ee01a80e31bc61d8c03d48dd9bce06dc03280e31bc6104c3b180c30a3d1d8e071873b9bc61c5e1e68de48b3f167c6f046638b86374a32cc5bb1bc510862dd8dd281c7038c6f584210c8b37942dcc3d1079237a48168dde8843108406e90c7198d167e0b981771abe03c48af442181c2361c20fc14d1bc9038e0718dd301ba331c01a806501c2361c2108ddf083e37941e48e570c4a034c6ee44eda28e3422210c3d501c6374c15180dd198e00d403280e11b0e37940a68421090634f42cf841b1bc20fec72884ed0895167e0d983790186029477491591b6e039c2dc8716884303846c38de5029a038c6e982a301ba331c03280c30152379c2828421036e3b5c051817302ee129c76c8d5e89df361c27381470d3a3422235c671019e142416181e6885f181c8824429a3ba4a6a0a7c343029d0fe62cb8870876b4da42c6920086b325040fe434181060a62198c21d1de10c9e19383930e760d02183c33112da28340838b54845326a452c8107121904060fa83b513063e5c08041a98faa0c1a0b2cedf0b65058e0b1906b067e06a407881650cc60e7c846416582c641ac19f81a901e201bc0b28393140d05960b1906b067e06a4078806f25f627e40b283a3072600c4134822882cb27e4158833f02c606a483580f106b24bec0b28eeb1e9908a67a38eb882c7058c11483590a5e3ed21acc3930746)) (q (ReplayFast.packedGroup 6 0x101c03c8ddf0a0201dc06681e30cea19dc78880df1b56504c071c3c91bc9037e7d98407207e0a1c2da8dd31b9e216439240c9806a331c0cc8d87031e357c0d880030a0201dc0b98de301aa078c33c86f70cea3c4439d89db282636ac06182d50539030e20081f6806b05cc0618d87006a378c38b81f0806b03246af81910186361c0018de502e600d203cc3d5213d00d601a80c500f2144c31b8de70cee4ee2064c0c31b0e00d4062800302e6140403b8fdd0c59030e01a8173000601dc0c38d5f26c6030c39d87428187031428080770a3239446f38de51bc201f40de84a91bbe0a6c3c0842503d5004614d80c08007000c06483bf00ee0f546ef80111a7a030c6f0807b277a331c36f86c51cd2063c04f40c39bbe37940cd80de8023030c0d94003818601240f28d3d1bc6000c6f380c9077e01dc0088ddf02ae3dec2538e691f7a357c25e84731bc100466f180111bca14246c3843902a900466f180c90186038c0d98d3d002210442078ddf1bc20f5c0398de90072198a0f2c0ef023d00460718049018605546ef80110372357c0c391be82ab000c6f381c90092378c064807700260de41eb84311bd21f4406880c105364e546af80f1030e405c8de8efb006100466f28de301920efc03b8e6d002218940f740118db2192c1d580110251038e6f18d870092379406483bf01c607940aa8cc683ef3efc6f041e581aa004c1a784011bc2103c21f86f30de23c443758e57000f001c1f040e39bc6361c6f280c9077e01dc0b981f1198e063c6af81b11f9a19d477c81e501c507c606a8077006a3d4a0f2c1730006379c6f28de300ee063c6af81b11f9a19dc2418f7b1bbd000e06180031a7a06ce077931e8247140c1df8077036e4ee47eb86750cee1c1c7bd84a51bbe16040fb4003824605cc6f184131bca140c06483bf00ee07040d9864b03e204a46c380030759048e6f184131bca140c02480c90186048c6c381ff1a7a07c40d9c3bf00ee06cc0f28ddf03ef0f5c6f441f1838201dc32587151f7a13946af84a706e5079606885030c4a1c140308581094906ce06881c11cda25fc8c34155818601dc8df88dd11ed048e6f180d50826379428180c9077e10fc0db80d500ee1bcc37a851f1e2219dc36e80612826281466382bf1b563c246e940d39e423702065c1f111dd032609180cb1bbe030c03b8de5079205540698e690336378c20881b301a2361c06486e30c5e1b74a468cc68193032c6ef8049018601dc9de83ab1bc2001c82f805b198e189c06486331abe01e47de817303fe34f20d9c411079236bc3798f051e220eac0038e56833701dc20383fb198e01f46f041558196377c1e480c300ee004c9c4837b1bc201f49de8cc70dbe0d4481a818f0cee361c0b98d5f277206c46f38fcd089a378a091c0cb01ea03bc298930881a718ac03b83c91ef61b746f18407198d032e06180d31abe032ca4580f301de34f4091852d23e1048e1bc807720ca0ef49a88de1081a379c7de84a90c9a1bac1f140cb818601241bc83a709ba4324061804906f20e9c0b180cb207201dc7da853f0a5e370448940cb818601241bc83a7006221940b18123076640b46f5820102aa0ecc6f28013059e02fc065900282ab36ac6e98db7007a331c2038658824737941bc80130a8a37a41e8812313462a5454c84910bde2a7a091c2cf017e0ad431440d39bca030c078948b018601241bc83a709ba063c0b19475019749c46d340c981e2061ca4540c380ee034c6f18de507360f344b880c31bbe0de423c80d31bc637941cd80c91a7a0f3403b80130a12140c6c38de703924d440658d5f1f7a39a431586dd198e06640fb40cb809201bc0c380f10f92048a064cde501a6378c1e68de501a6378c0618ddf073601dc2418de70a0625c2061c39b1bca034c6f1807700260f040cd81550a12140c6c38de70392032c7668cc70ede07dc01a8173018603220cdc45b1d05055e03b8f7b081639a46c38fbd06e6357a0aacde501a6378c1e0839b00ee25c2071cfbd1a79037e00980de81a70e7c00980d301bf108c22840d381a60efc1cf80130cca377c6f2846d1bc2037c6f3842708a1037e1bb8077075e01f46c38351198d034e1cf844a813f3ef46af407d879201ee1bb8417107e1b7203bc013083e361c03e8de31bca362c0a581c71a123b3403b807b03fa3a9c94d845b101647e203dc41f1b0e01f46f18d8b1bca052c68480ef1936066c28b407780fa378c20f8d8701a614646f384450a0201dc6e98d8b1bca052c6848ecd01de071c03d8cc7018a37743098bc326520a8404f40d38026107c6c3807d1bc601ec6638d8b038e37940a58d0900ee374c76680ef03ee07f40b9818706a6357c6ee8bc302ae202c6e789bf10360e5c6f5908d1b5636dc0aa4077883e361c6c581c700fa378c0098077088a110c3c5807d1bc6107c6c385191bce14046c58de50296342476680ef038e01ec66380c51bba184c5e193290556027e04f84c30a3a357c0de8de080ef107c6c38d8b1bca052c6848ecd01de071c03d8cc7018a01f46f1801303ee05cc0c38ddd1786357c405878b137e373c1cb8077211a36aa065c0411e8501f603e807b883e361c00980cb06a2066475e840900f6456a03ecd8b083e361c0e3807d0d3a032a03ec07d0197037c684407d8c2e331c02480d301c60324037807100e6) (q (ReplayFast.packedGroup 6 0x3ef40e08d5f1bce10c401c89828077377c07180031a12018401d800f1bc2377c0038d8700ee01ec9de8cc70dc618bc9a380cf2016374a030cbb51bc603440078de11bbe4ef4371862f0006342403b93468077377c0078de10006342403b803b1bc62ed401b80d1024100ee0078de11bbe01dc6f2807d00750116a278ddc8023001c72e8d86800f001c0088de30a0e03540078de1083206dc03580031a1201dc0308f071dae05cc0ba8d5f018600446f180d5001e37840038419036e01ac0018d0900ee0de402291371a7901160098011012e331c022808923fe221c81040618022025c663804500c201b400384e100260a6c03c8d3d013e030c05180951bd5030e0088de31bbe039c0078de106ee3c1400887cd1bc5028e1bc8fc1205a10cc2b180c10902175ca2981331f9e1f4c10682ea813f004404b8cc7008a01b40038de30a0e03540db84e1001e000c6848077002619d40f181e702e605d416080890f4e357c6e98285051a03dc8ff81af223a130203cc29b0022001c6f1850701aa06dc03b801300f2374c04f8ef90cea3d2a04fc00322a6342204ac2af1bb901e60018d0901d2001c0088de30a0e03540db80770582079c33a8ef9229d018604a8ddf077e004404b8cc7000e378c28381b7001e378403580031a12004c6f2809f00c201e204ac3bf001e37841bb80070022378c28380d5083210fc3798f050f9901e60b990348023001c0db80031a1201dc03c80111a7a454c77c8e690cea18ac061829b012a07841a980a30b79030e00380111a7a000c68480e9001e378420c81b700d601dc0668ed0802301e40618d5f00de072c6f280cd001e37840038419036e01ac03b80130a0a048c0088b7a818f0f446f240c3819a000c6848079001e37840038419036e01ac03b84a90dfe1b2c773865d1f2a19c414d81e106a6028e15f90051ba5027e01b8e571e263dd203cc0031a1205cc0bd803b8d8a331a003c00f1bc2000c6848de71bca001c20b841b1bbe37ac32280371cae189432584830185001e6f2803b1bd616e401d8deb1bba06d46f28de7001e378403580031a12004c01b80cd1cae027c313862b05420aac31986771ba6194403c8007198e14241428fb31bc501e600184ec807737740da8de5001e378403580031a120abc03c8cc70076031c04f80031a1201e466380c71bba0abc0da8de51bce003c6f0806b07923c1c6ef86c3042501e66f280a300260f341e48de31bbe101c03c40a39bba0abc0da8de5001e378403580031a1200dc066809f9d7e395a04bc0031a1205ec07a40598fa2004c2e185b71ba62fcc6f540398176378c06880131bba06fc02c80390f1653546e740599bd2198c6f1400f80b2003c66340598006342402c8d8702f6025c07a8de7013e0f946af40599bca01dc0518ddf07921b7402c80c91abd01661ef80591bce12f472883df00b2379c25e80a3039203d40b98e3d276e1222051c3df00b2379c0e48013040e01cc0018381013e357c25e9489014603d40b98e3d02d605b400c80fd04e6352c08040a3a91207240398ecb1fd21c6a04fc0031a1205e406f80f2812f000c684803b1bca01dc06381b702f614147ef4059818a37846f280591bc6140c1e6841300ee000c68480370ce6016a02cc013084601641fd845080b30fec0018d09006e01dc04b80590c4a1c542808e51094e138400984eb07aa216405184e4812f004c10284eb134637041ea82d51bbe331c04b809f1abd048e0018d09006e01dc21184251bc2425c6ef4121a8ae016a07acde51bc6000c684803b00ee4222079c0031a1200ec03b8742801f004c00180f51bc603cc6f28401206a05cc00781a12906361c0918de6801f004c001804508020dec07a8de31bca01cc81a90b90242379c28184130252015428e82310a5e19ac78a800e8253379c0018d0900ee129c64e93030d2221944fa8d3c824310041bd8b092306501207ac0f30802108c72891a707b6462c22885b513e503ce2009035227e417a073c3c11bc9037e1df80130e2e13ac6f140d380ca000c6848077002603a40e08ed122a20a6c32689830c66451c6c340c98c4e18cc0018d0902f2421a061d1531a79025e21185010026030c6c389830536025c051c1c31bb9025e03280c5083a025c05140c380ca10740018d0900ee004c0db80c702f63b5c0f1829b0cea225477c81cb22a234f204fc0031a1214040bc80031a1203ac20e8159012f129c72840358fa2004c2e185b71ba6025c6f540078006342403b81cf0392073469e8d871abe05d41fe40038186377c6f283c9000e378c01a86c5198e012403b86dd0c4a18ac3258709000611b409080ef01e2027c69e40039bca000c28080770945030e0648035000e378ca45839f07aa1094009844e800f001c66380771bca0f3486340079bca00d403b8013069e1b142008de31bc2103c06883cd01861bcc3788f110dd6001c02d40c980ee039c07780f11a7a357c0dc80c9198e04a432a86f7018700d43628de300260d3c6f280030a0203441e680c280c310046f0840f00ee0efc1eb8de901a2030c37986ef1e221ba4030829b01a64c5a064c0ef1a7a03c46af837900ee03241df8782819303bc69e80f11abe06e407a80f301ce379403b81291cd218ac36e83cd07a2378c6f484251ccd00d601a8cc70332361c0c78d5f036205cc00180130192) (ReplayFast.packedGroup 6 0x483a03ac909030a01d40ba87cf14822a7454981d1073e19fc53b8a9501462a5a0c5c37b10d5061e46685f30bd505d60ba8a9282f702d479f944282eb2a7c0ba8a5514820cec0b189a513422a649148a7b152905d60ba8a990c7e043452041758a022a64542890903ba05d40fc831b0a9d05d60b18a4082b331446219229142504f65818163187503ee1b6804e80f3297403c80fb16fe04f459681d5045e253418b800281f70754a1e80fa827b2e0c0ea80fb027a50f45bf413d825e03ec56585d9027901e607d81d515960cec5b29447009e1a2c4eb875716ee183c90a882700f22cb49e585cd073229745bf894d01ce2d641178153135a025c37e852f10fa1014574916281f72d940ea8b4b01f62dfc5658a5d0586058c4eb94430b22280c05a93cb04ba0f7c5bb80e71706054c311839f165a013c749815881f705d40bd8b65030e0e7c5c18acb02c62d64413804f236e43ac39f86fb03aa14bc1d1815501f62dda0c3cacb16ca058c4eb817b01ce05d45a5867f16ee0e7c02780c70d6e4e420bdcb651596209c4d381d482eb0e645b241658c0e17220acc8270a5a04bc2ef85e7265e05640068a07071e1e145ac415987321e4209ec33b0bc61cfc37d860b018e2d947f38aa7014e013c09e89d71d222dda0abc33d0c161cbc1b881c90b5d05561f3886082670544a4f4129a8e604c2091c5ff21ae169427c82588243149ca32410180fa024a07dc49522c503d64bd88fe81e709d417c40eb87261e4a073c5bf01cd03a6303912c81cf2f744ab805714fd038e30d80c881bf21f456e40d395be2b445898253138d03360c48dd481930e7c00640c7818a24cc06384d90191031e06380cd1ff21ada066c0cd279624cc066839912620314305893f24e61d1c39189171ce6135449c843b0bfa142a066c0c5019a24cc0698757122d034e0628933154e239c06680d3125a24dc0a9860b17661d9448b863d120224ec06283111256218c1178d6481a7031430592dd14a2245a066c93f018e24c449d85d9018a033449c86b509c2435a066c0c512661354064ce73122d0316069893f1266031c49880cd24e61d2436a892f0192031448040d3a5a624bc4998931122e1cd448088e705860e7c069863f12721adc4ac40118626218c117801081ab181c92682e11bd9034e086891681a3135482a40cf871e21aa066c39f096503260b18916818f0e6449940c5908e3fe46cc40c399e61e8205bc04b0a8d02ce1708efc8147054c18f409f8212041c59440978e1e1aec75840958bbe0d1400640898732003203ec52f01420884111946f07de00c203dc16307f23394468801e80830104078818f02310186117800280b71354808404f96de013c0308bf100b630643038985161e2ab4161828b1442393c62c4061961e018417088a318ed016e02d806080f30c4431e4061809e01843079067155a261402b8c3e80c32ec45568c19058601845b7804f1a6e0b6410e835727d61b3c63a93530d661542030cb0f009e0d0c5f8860700c101de1118d1480c3173463b405b809e0c44458863d161d013e63c805b1762176c5878b6f00c22fc462c8163144201dca2e8def0bc6087439f86b9009e306419d8e73099e31c40a9904b04ba0a5c20184ac80ef0e6491f406196de016c5d88c79161e018410e945d155a34d42bd80b518e90186587809318ed016e63b8b6f18f204bc02d8bf100c2169463a85d918b2178c39f86a5078e3c6a030c05b17e22dbc62c888307be4ecc12e852f161e22c40b1868f22de0e8c5108c710faa054c2eb904b08ae33d202dc5a9161d016654c84931529011626a800c8077182c7ff82ce807326c405b400f8072003c01d801b005e06a201dc03919f6090c007c03900060bd4037807100c601b403987d119a637f470a8d71018a0a9400780451a92388c0dc80ed16e5003e01c8cfb0076000c03887d11bfa0a940368cd3018a01bc6b880731c2a51b48998045001e238424187891c3a388424f81bc808b02cc05880af014a00e467d8164807751b446c4039877e00e42a483b7007601bc038806d00e61f446698dfd1c2a38446b880c527f6105c7828e0d0376535201dc0390a5a00d410484a1265e1e5a01cc035231e42dc0588209048500d61cc800d231644cc6374013804a00ac31d400fa7922622003c77d0fa9000e03b8011077e000c684803700760f546f180d100b618bc37b800f1bc2103c1eb8de91bca001c6c3843f0a06379c0e48058802300446f180d1001e378401d8035205a37ac20d83790006342401b80771bca0f3402d862f0dee10fc2818de726a240ac4ba40118076004c212844f002600ec0308cc7084a003c6f08035205a37ac20d80071b0e000c6848405002234f424184811bce130422985010a2e00e46af818b23fd00e60758179159d0046009803b00c2331c212800f1bc200d48168deb083600e40088de6807303140018d09006e01dc0e080d322a23fc46af40358076004c6f480351bc600e469e8061198e031c0018d0900ee1b74312864b00890186203909e807300ec2128de90fa2000c6848037000e361c0078de100d601dc00981c709063e5c6f3829b083237740e1860501f6374c4d180cf1dd100d66f4803b000e361c01c8d3d038e00d201cc0771bd20f3c0018d09006e034402d86250c963c4421b87d10076001c6c3801322a2))))) (q (q (q (ReplayFast.packedGroup 6 0x183c2f58ea71eae07a409c401d8bda090c1ae82070c1e3a9c6148111003a079c0e080191cd5079e3078ea7005639aa0e0c5ed1d4e0d7410c86c10a5e21f49908f150061007680e8269065a175407c92ef003a4c8a088c60f058e290c2f680ef18520b1c1648ea706ba08640e081e7042e044479241e78bda14c4753835d04321b0443e932103cd0706753801b00321b0417581c10cf6122a121c94903e2183c2f58ea7048609140d290f4848b3a9c30785eb04860cd480e80f90659090e1148e6b03d3119c0f442298baa03e4a39824325dd07c6a4880ef88b612242e0848680773a9c431805301de08a4122803b1d4e07ac0f885ed06ba094e30780db049f1e9c2fc403b9d4e17b40f5824f048a0d8c1ae860f00760b1c14b8255286e094a12ac02b279e03e478a901d0a5e523a01dcea70bda07ac127824506c6183c7ab82531e2a14bc01d4253a5de04e42318e3d126a1f1c47c424f9d4e07ac0f882458c1e15142f54233846604741de935108b63712056c0a9015a3e9409c401d80320074121d339027108c626a90e68453183c09f40ef80a608c47298379045203bca1042298bda183c2f58d0f1a1a0f3411442318bda183c2f58ea703d6343c68583c9045300440a68cf706c6084e2a281f083d707ac08e41e98a7e175a0e5c1bf189e124c6204053824a014a0a4cb4d029207c20ddc0f923e105160a28b4c824b183c8cd405380a64514345897d00ae30da029d1450426014c09241a1867a4c72029c5ed067a014c1b190070376014c163860f0a922a0a029c54902c63a9c53083b5067a20240d080530a5e008c2eb947305d637c407c93ce834311942338a07068200c2029c5490c1e17ac7268ea714c2058c1da8245067a4fb40e58229090e06840f4805283431a7409c80f90bae150414c8b4d03e206840a482b6845315243078e4d02c63a9c53083b509fa29443ae8bc1284d072e22581cb045e25120e5c0110a92072a092c60f067a0494724891e824b015c75385490c1e17ac530857500222be4569822f04521a8c35581250e02172c6728afd0926491a114c0110216183c34c8ae1220a2bda092c2d90bba1abc38e872905fa155422b81251d050866944828e8377183ca1b8fe925ba06ea077c0ef0c323ed201dc03b01562a0a109c60f0a923a9c19e82071ff201e42a492d31c92298422586b7252e37cc1178b26840f3a9c43142059aee0f146ba41ff9d0213220fbc69901cd07d62c985b283e30b2c12a824f1a0107be15a91a883d7116c2b041e7a79e00c20f2c7390705078e0f188e51236076c49241e392d22bcc4dc41899e36039a066c0cd031207d20bcc67f0ab64d72076c2f500de01c40368d7b1c02336471380ed193e3492076ce1d01da354418080711c020c0c5b4806f25a2009417a8179211a150c87441799bee372c9b2869320ed03b60388e0100de35ec01282f51dea03b43268eed0cbe05e46928e2725a23f94153907702e63eac6e5417985ea01bc6bd806d19b201c40bc92d10cc107864ad81c52266071430385870a5e16344a8854507460e4c09f81e10a9625520f0c76b094e24640868f151d9e00c20e5c13f15b9071e09785e28197176c06541c592a2257406381c511d62464086863f01ce48a41cf8952838b058c48c40cb8d4e1d0491783310bc50046063801112ee25d43b7896b123a269c4a7816311de25d41cf896d2452028c4b888c112dd004600880c712ea247490a833b036e253c065821d12d618fc553875709b225c4477896f05e225b2065c01112ea247490a833b0ede032c14c8267059219ec90740cb881225aa008c0cb279625cc17a80110041032e48e8943018e25d430385a9129e07144b585f90c7e058c2678fe7019623bc4b78c9712d907164ba85a9129e181c063876f067e23bc4b5839f064e25b4051896e83870cec7f341c18a5e3eb46f841bf893a125c02741bd84520424085899c825b04b46db8020837716b444540f589ae3932010c021121623fc086863e804303d4486802112224b4c02c848f2266161c0dd88e3122623fc33f890f018e521c0dc80a31206059448241bb9216058c47f4021804203d61cf890a8043242c48a8499121a2444063922911c62a9c0b1831b059a03d470140178042005a0dcc79b0ff106de30585cc820351b408040cd838a033203dc59700f5004e00c8012836b14e45e941b386d614ea0d7c2e90f5906a61cd8218833b17546f6419b8c060fda0c8cf010dc1050617f832a82670aa412c4113821e11649588c9280b324247fc8a9902662a1402c817514aa01d43e786071462044c54a413380b23a9c0ba4059948205d40998a851212183c52a80751ff219fc96e8a2f2796016454b8a950e42294453b413394d204cc03a81750686181c53b9105152504ce4848191153205d452a80750f9e05040998a9509b6116c23d8117022a3a9c0818a8520de0b5c16d82dd14ee21c421e81648267050452a8191153201d4085819b152e134427c8132833729540ba92bd0e063a9c36a8ea5150904ce52a813300e905060ba8141241d04ce82d904d026629da0a0c19b00ea26540a0874d06260d9c1af819c8337064452a807508fe120c2b09173152a01644c34075934a05d40c88a9903362954753807514d1066e0c88a8512122a4c54c81750c0e0e7c54a8a3114a906460ba818f89e2) (ReplayFast.packedGroup 6 0x79c02385a3019903be26d8ff90261027e08680851ff2136c0248a1f24fa001c00b8129013e03bc2fb93d9023200c408a813193364aa49f040ef821a02147fc84db0092287c93e8007002e04a429790e901fa0bac503826b0521027e0b18085809203bc6e48085000e005c094810d026220242d2866b006203f49ec81372056027c28e4137a8861694a1f40ef802e0124003839b01dd04c6003801700920e6c09880ef81de14bc11490e882630af40428053000e012400b812900a23fe42d2944319da372429a866b04ba0a1401881bb01fa3ed4078c31903f2450c33e81e111da188c47440858092001c00b801b00320bac78140838a5e175a029c049021a51b4028800700a5005e02480170c16287c1b04017809209b40868017010a38dc0258816802f0124136810d065e01240d28897002e174c09b827e802f06940b08049021a3fe426d927d2026116c09882dd01e2020c0258016834b116c0248ec5041e069426693d90f82339a0d2c04904da39c209bc37b014101467c5801d000e0c4a024c007005200746c840298052001c00f810d0c163f9c4548007021a00a4029801e8053022c7fc839b021a04dc3058fe70896001c08681370c163f9c1cd81e900a200a400c8a111ff2012418b8c2b1ada345c51b81a5133107a609b80071a7100a60038317005105de40b84fb065d00a608681370c163f9c7fc839b08b6236c7618051176607a4615844b06ea519c6b681770052333a0f4c10d286e3dfc3b641a5820e06663188b40826f001c1cd813718aa015c55e4177889630ac6cb4025804e00940f34137803e266208cc02f019b14f41358206800f001c086845b21d243442a190db035102be30385f8805305dc51b400785ca001c03681ec800f00a400382e505c2117c22d80af09e61f8c2919027023102be00382e505c60b8422f810d03da0e6c6fa87d10eb61514076877d1d4e520444988c90f1e2354437882f14361eda014c2e305c2117c014400785c60b8422f800700530434192400783d2001c08680af0052404c7bf88088053043400384d30bf1001e086845b0052184428d848506f2001a014c10d00521f54404836903f500a62f98e7305c600a410482e505c2174c22f810d03f203340f88199034a02ec09b81c90e960c3413e87d683e317cc0fc820905c2117c086845b07220de40f8848d0ca606960fe856901560692066c5f305c607e4170845f021a116c066420985ca0b8c086836703f6082401840cd9bea259c1a880cd06f207c20fdd28503f5082601481e880e701cc1f442079a3616620f8d2a9260249ea0f5c2e505c2080c9808eb883d30b940f641e780624a1408c40c580f203146cc81d9139903c6086845b26c2229413680f10082011c61441c1967e33e20dcc95f098d06d63408ce2834b1d2c14a41a1873222a401a419b9a5a2c2a0a2cb11248a249a099c44100f104962f985f5070904465fb90d70c160cec407829506e2036428a40a5873a0e3c3ea83b70b1214b40da87bc806b0e741c787d525a60e6401a87d910560294696820b04d6003458640a5806a0e741c787d510564b4c1cc80a50442003463740a587322c2a01ac5430069003e94d800f014a00d629f8034814b4a6c007839d071e1f543ec929b0732175c1c780a502220c6c9ae84cb0c0217d410a93d28223182c7f48bf70336067415d8a4f0b65003e1ce838f0faa15142a1868d0bae0824007831b0c160672052c3b70b120e64009838f073a06d47318797256e029422840df89fe4a6c8ee83b705c2037c9cc83090c864f3c11f823d22fa08dc18d8279066638f206fc2e1055902b62ad8132811731bc0b18b1e80a70c5c1b7403b893a044200ec01d0042183c75385eb00a6037c04580ad1c4a06f42c68059007626a453687f90d561c8c7fc804f037e044621d8d568077183c2f5858d00b2161c010808b1d4e02b471281bd092e044409284d5099e125c0d081b916ba299401d8144834329bc55a87f908761aac3918d56828b291c0dc8a3a824b008402c84971d4e48b41918d468223267c0dc867f135502b608e81eb072e0e84056812481173c3c280860f0bd60084753858d0b0e0164225849d0876044409f808a824b08cc0f54111804204740de8d2081bf007406f868b03422a9206fd1450c1e17ac00e8ea701be1a2c2c38a611541037e00e80530d163a9c5358021067a183c89692d71545014e00e8a57003a1a2c30785eb0b1a183c2f58ea700a607ac2c3823280a7016430785eb0042014c06f8a59037a125c6908a17205a349c52b85ed0c1e10ec2dd80791a260d8c29440df9c4a295a029c6c500b2267430785eb00423a9c06f80530116296424b8cbb1cba2cf2045c45b25de022c24440df8b0e394a00ec125003902b62ac940a813f14d44658e251b9213647258b051f6a1f4c175408fa7b638d42cc4053a03a191c245403b821a183c1b0867f1b6a2a0a00ec60f20ce014c30785eb0076151400e405ba8c2027c4f3810b1391007600e808f021a094c02d408b81f207a202dc0ad003a023c307810d1d4e0dc408680d9034a397c00c805b011502b608180ef07623a9c00e8207028a031c4a3822f060e14c436280df1e49023e00e810329223894047401d803a07c400e85ed04860d74753901d02220cbc19685d501f24bbc05690a08223090c753801d0452)) (q (ReplayFast.packedGroup 6 0x15ca000c00b0002026c033806b124235746b08285047235ac341824b043d0246002800f06a6007c0e385d90a420bd4048809d0132026c033806b017e0ac42d88605015e35746b58d611b66092c694815b090635d2016c005001e0d4c00f81c70bb21484016820b23864d547709417050e02ec05f815d124202be73c83890ae500b6002800f06a6007c0e385d90a4234d4031806b00d200b40b88013077239e46ff885d1da615740218e5b10ed004e0b880130bc100b6002800f06a6177c0338069002b0c6c6b3400f800a00b400784c90bc615fc2bb85210f7e34d42ba80af00ce01a48c5821d1d3a001469a85350aea02dc8c5805915721f141cc820704fe3cfa007c005002a1764290800f287a0752007c0050bb214842ed8015001e3fa42d2884e801f003c00285d90a4200b400a812f0bce03a408080050bbe018c30590d71ff2048c00380de8203005443380e9800a1764a1e8520801f019c03480e91d3a0874002802d025e179c00280c9000a177c0318ff9001d03a68d086bd0e2200142ed85c7015e019c03584b1108502be2ad8014810f468440e407b8e1a1ae4033806b00f602bc8d08086815f1c3435c885b234201ea043d04310bd01ee033806b015d00b639f870d0d720054033806b005a01ec3058e7301de06dc0748087143e0b7c8d080ae81d31ae4033806901d2201c095880c81df1c3407788c3099e229a077c06700d6410c02088b681d31ae48d086a50cd20014033806510621e7c9179059043a032442d40cb90ae0e7c42d407b80ce001439f870d0d7219a403580650fca032c00680c90fc21fcc8d0905920861f9c3ca807b0fed032e39f86a5043a48bc3f040bda87a0252057c81d2086208a016c02d0029027e0ea91a110cd00b601687e10e7e0754002812f0e1a018c033806b0c16435c0f984e100f2031c25781df10460b7c3cc402d8e7e1ae48d0802c810f058c42b402d800a04bc39f870d0bbe018c033806b005a219c30590d709c21f9c0f980e7038a12bc0ef885f05be1e7a016c063066a0b8487b922b0552182c7f490d724f2111c29688010666048200ac7e9005a1cfc35c8015030a16a4442402d800a005409785e71ff2001c440849110f1005640887e9106a001400f806301961aec0c289a710e900160028015005a1fa2002c02d0fc20014016806700ca1d7c0eb810702fa19b436988470f71001601680050f2900b601680511ff2021c002801500ce01ac032809f104620443cc8079103a11640ed8180813f3fe40168607010e001400a806700d6027c0fc811d015e22b402788790ef2411c0ed81070cce33ac74a92f6815f02bc45e887f14621dfa057c06700d6019408b409f9ff2021c00287a90f561e9408a8758810f19fc01640858202215a016c80311be00b404386671e1a021443683dd1155021e0168015111200143da904702de234a016c0050f6a0054444806700ca231c016904711a6060c08180870fc622ea043c0050f6a019c0328131005b019c03586671d2a410c04f8802800b0014401882d010e231c05787130d7e00b48d0886c805b00140168851100616a404540af80ce01ac821809f808222ea043c005005a214404388d110d9021e00a8005111220b4401806700d246840778e9d0d72040c10e86cd13d622aa016c005105a0014401800511be0014016802310d900b600280151112053c4554005802a3fe40168005063a027a041c10b009d00b6907802d000a020c04386c7252613e488440878c0e39842ca91a8810700b4949920f097a073425d907b01061612016c005005a181c033806b00d246a40438d691ae639147308b891d123584105819f069635746ac8d6b04960d543e54087800a00b43038195032e17e2016c60700d601940348ccd1242398490791a909763a244d94005a41e03a40438005017a07340e481cf12422d3c648400581d20014043806700ca01a439a80af27ae00b41018cb5236a46a2057c06b00ca01a466689211d7241ec25d802b0bae181c297875c800b10bc074800500464a52002c08700ca02bc0028921067e01ac03286070bf20634661877300d6019466a40af826e021c4908193067e02ba09bc0e9026e10b40118160826f008c1fa40e9867e03a2043c33f0c0e44b40d28607026e01fc043806700d628bc1da819f035a4f2c2978caf03760a1c8c5858d0896417c43e82051aee35841c38d5c83770ed40d6852f00c63f64103859921fe4a4c2d68e8728e506b6303806700d601a494a875d1ad1069609b8087067e27bc453418590a6468440841378c0e04da0b0c6a107ed04de0cb8e4c802b007400a8802822f410c3859058802b045c00a8611067634fc45d8aaf0f6a019c0358065118e410c389866f02634164416411799ca005600e80150f1902168d0882c802b156c042801d118e20b408a80151175045608584930ea90056042855b003a231c4168065143e014c3da81851436214400a886c81df22d48d040cd8abe4cca04fc7f1085e1f9a042c01d11a501262678e72808f07dc03c40418736001c0868ff90092005c094808509b6287c04f80cd203a01040d68087050a14bca218d07040d0106066810d010a3fe426d8049143e49f400380170252116c08b81150082079c023826b1851033608680851ff2136c0248a1f24fa001c00b812908b617dc9ec80ef022a) (ReplayFast.packedGroup 6 0x5de29781771cf6119c44741778a5e40ec2eb41719f92448a00ac55b001a005474d8ebb033505b679f820682d70e64662416188aa143200ac5df1ff2236c00a82a9062d032e0658ac482bb14940ea415ba45e3c6c5c64157831201e20a7cd190c0104060808a52826f1a9437d813713be2e3c0828b20826f3c6c59491631655048e06f852d05c239d4056882a81af14bc06b410d825621ec5a38c1d181e2bbc2978163074616a44ff8155179a305c16d81530246307c04d873f0d4a1ae4176904b043a0974086834c8257303c5778163022a307c091c1071ff2013a08acb95168e0b64091812b1836177c08a41318672159a095d3cb183e2e542ed81231806007c2d286051d1e138435a804e8247048c9698c1e8247022410e8b9515121604a2e8b46822f220c65c800d07461f7a08aca890a92307c2c78d830e7e1a94176821d23163072083c50122662584083858d1805041e02789ff168e0f640df81d9023a07e467f410194462c8a077c0b71e7d03a61d18ac481bf08843d940d7866e09b43d180a1134e48e445c40cb9e362b8a05dc5a50a5a0b8406b90d081373fe409785e7013606841cf800711e102b6111809f8746003204dcff9025e179c0d092a68133204c01a8b42802b182c19a90d71d1a156c4388db509fe05ac92180148003000414f40678c0e0792022c1cd241d00e60428099013a00e47fc804500ce30cc04d8023013d026e006821d015a51740d08ba880cf0e6404281631ff2311c5079229073e30f2022cff900720214022816300ce311c5079229008230f2022c08500723fe4619800d043a026c05d80cb0d5a1d2426485e5008a2ad2065d22f129502ee0e380af8e7e1a9478d8be68137176c04d85890b16027a033c09f01120874056806728ba026c1cc85890b1502b62c0839b015e2ad204fc1a1003d019e044821d0736178c39f86a51e3627dc0338bee808b12440208aaa8073011401c8085013e039c056922900822fba056c9f702c62f9a04fc085008a0cec04f8089043a182c78d86ad0e9202b45518ab51fce2a9c057caab245226aa056c5810992179c11a849107360e6462b409f810a182c022833b00f6311c0ba809f043a00347f38aa7187a2ce4911409f810a3c6c3568fe90e92312c2d28d831891011601c833b010a0a040568bdb1ce62684022821d013d02b669f8281067633944d08089043a027c53e89f717de1604033409f9e361ab43b08aa280733cc4007807b189600e4798800f0676182c6da8a830342355201ccf310676182c86b85ff086a393c01c8eb702ae222c0e69377001900e686b860b0bfe10d4798809f001e00e204fc2e10665003e0078b80813b01ec626839918c9026e2ec81a11775026657d8399160d0246a2e8ad8810f3fe4056408596ae0e645b1407ba5a601a603d8b5700d230f44b7860714623fe4623407b803a3012035d2c515e101a6020839b15f5019e087922905e608d4785406588764b82026c04d07e1018e08582ee80ab3a8c2a3402d95aa5174562401994ea15dc539401582da05ac00c8176801f0cf430581d104da1804230807f065e0734765400b933226040058991018e003c0f0801511fa028c1cf898a802b058c494400f8f1e269c494400586360012005c46309f226044268998800b04740fc81b90381000600a8001000a002c39f800f038e1764290853500c6510c2c8826b005a16241be8399016e10ac17d88b8805b0014005873f001e071c2ec8521005a04bc2f38001000e3a3c4468491112100b6000800500161cfc00781c70bb214842d28f6b000a003c005873f025e179c0e385d90f0a148200ac00500161cfc00781c70bb2148400085a51d1e36f43fd87ed1c761ee2007c00b0e7e0004002800f002a176c2f185750aee148429a8ef1016e05ea00ac7c3000a002c39f8d830a42003c00080b5283e1f92007c00b0e7e001400788310bb613243e2400f80161cfc3588001000a003c00a85db2736178c11385750dc215dc290401580161cfc000800500ce01a44038e9d043a00542f185e70bb2148474788490936022441c4015900e01a40338e9d043a3bc4002400b802a1f84016800b0d72468423680ca805b00b4002800b001a1a9410e8543245e494c41e402d873e002a00ac0410015004e049821d05da0b5c451400b8d720004031800b0026227404389a710b5004e03580670e1a410c00586b90002018c297801502c60e8c00940158002206445091a10109004e4d3815500f5002e3f987f10fc201ac033870d20861fdc35c8669000201948d090590fce165c3ca400180021cfc35c809f00021cfc334800f10020cdc0778fa9119e411c3d88163114d0006002800f06a6007c69a81c70bce17642908ff9001600041708005034238b4953400b8bbe09842144001800a003c1a9801f038e176429085df00ce01a4016800105f2002c02a8091002a001400783530026007a048c0051a6a01ac0348e79147a37fa02ac005001e0d4c00f81c70bb20bd4035806900aa05c40098e791a8236cc6e8405580ce01ac0328069196a01546b4400b800a003c1a9801f038e1764290806700d601a405d80bf0b6208fc0ae80af1ad10006002800f06a6007c8e18001001602ec0ae400b82e2470c3a5830e8003470c0168005001e0d4c00f81c70bb2148417a809104f615c40008e79236a))) (q (q (ReplayFast.packedGroup 6 0xc10e807728ba01340488105136d00ce297946d00663f6402d80b70315016e2ef80310b1e15d401980310492177c7fc8015005a022410e83150006016c16680770302013404881051082380a02dc089276651b40168ff9134e035c03e833709be17e42fd832f23fe4f52019c02d002a09b401882490bbe3fe4a36852f0066022410e80750aea016c16683150bce000c39f86a500ee51741798091021e40cc4cf4077959a2afc1178a3880eb02dc067405b811208742ba8133009b270c2f1873f0d4a51741798091021e26da019c03104da14bc2ef80950b1e03ba018c02d1ff2177c29680330b4a33b4a21888300ea013403b943f070200c413a886b013e02dc10e857528ba2edc02d925e806300cc2d2944300ee50fc03a8031005a3fe400a85df1c8a0b3418a808d04ee19245388483253606ca046d3c30c9101de018803300ea005401685a5009a510c29685df00ee391404682e326b90236722809b0e7e1a942ef8117043a49b49ae40778b4a370c30285f5024222ba018c03300ea00b42d2804d0a5a220c6768461015a19ac018809b179620ac08b873f07de0ee423281eb0d4a01da018c0330b4a19ac29680ad08c201d400a802d009a510c12e85df1ff21dec4418ced0252095c6fc80310aea0b5c07c80fd011a0874006840112920af4078408d8bbe0bb4a2e86ad176e449203ac5a51b7901362ef80331ff201e400a802d0b4a510c8db804d287e0ea403a928f011a2c8c5a185db08761b9a046c1db098a058203acff90bbe46dc019944304ba00b400a89cd139233bc4e580b51369013603c801501361d1c3a487230daa013421d84c50a15013603c89cf0132316c03a403383aa3fe4016817b034205647fc8145002a05ec04d87470e4634d40168033028a026c39f8a2500c623ea019c0fb2452484c086402d811a00cc19c817b28da00b401fc3a30ada09d43f5402d811a00cc01f800d043a05ec0268575005901362978339231602dc650933f20723cfc2cd92390b5615b4883403f804605ea019c03f0bbe02340bd852f006601341f58a031cf60d12026c03f011a05ec2978033001a39ec1f6804d285e083a026d039044a0bac2eb84b9097e0494300403382f6058c056800d044213e4019403f8bbe3fe400a808d02f6013401f8163001a046418a8241043a000c0c880bb017e032c2f385e514be171c71c40cb8e7a1abc0658b3502022c9c5b390c114ad032e39f86a502b502fe5f292ad0ed22d8205dc1a71386178c39f86a502ae12445f28f1b16c100fe7fc808d007e02ec2ba80cb0bc602fc10e80891b25032e0bd8ff90bbe176c4e18bb71d6a33ea05fc73f0d4a055c248811081773fe401f8145011a05ec026918b2642087484d8d2d073205da01fc08d02f6013401f85751de214ac10e909b264234b41cc8577159a36242bf8ba0807f179c01f873f0df63fe499e804e807f179c3a486d50e7a1abc00a808d017604540888ae515ae2b1c2ed814319de4e6c115803f04c502ee2f3873f0df6023400a915d007211bc23a85c70d6a2b64573813b15e10136046817b015602fc2d690d90a5e4ecc4418271009a17fc26e83a30bea01cc7da84670bae03f400481aa811b032c046822d1ff24f1417080150bbe03a400680bb216e4d72074d47d1535032e7fc808d01361cfc37d80cb02c614bca368305023603a404f80890faa175c22b8d9308dd03a6065808d02c60c14a36809b0e7e1a9410e818505ae1f5417680e8830b032c04d873f1ff20874046852f02c6046c352815709221bec2eb845708dd046e7fc804f0a5e177c04d87450dca1cfc352812f15ca2b1c78d821d0a8e02242208af908760f4c1d486410689032e7fc808d030a003410e809b0e7e1a94065946d0a5e026c39f86a5043a055c24886fb044608840c6824d05be1f6c01985fb05ca046a0c6c09b0e7e1a94176818985ae20aa0c2c09b0e7e1a945b08be51e3608740064145892a526a046c145002a177c0c281230119061604d873f0d4a058c0c2800c8187026c39f86a5001a08740654077843a0bb478d82f305ae040c061871900ed061610e81d51e362faa0c1d46d1e360bcc1768b8705ae035a0c0c115151e51744f08b9914ce043c2ec81fe82fb362456a417b802a007a088cac70123517456b406f9b76016200acff90122005473985df00de0c5c342406f802a0b24163860b0bfe18040888091067650dc33d865100de1f44670828f21b6151412f41118122177c69c4091802a0cec305809105c249e40918a428123182c00a8091001a08840bd875d286e22a4088417b81223fa45fb80151ce6156c305946d0b5a001ca1b8d028123182c2ad8aa7176600540e185df03420474048871928da50f4076c58f01d502463059437034200540e1812f06764a9c048811121b6151407640919d86470c0ce4015802a02441cf8145828a075205ed229171d02460488fe90b5a50f42ef8015068a42dc86b946d0a5e00d42c780b725aa22cc0da4091a87a0054553855b0bbe182c048833521ae17fc0d791ab194215141a24091817a50f404885db0bb22b6a048c60b012218020bbc5df1b4e34ca048c01502ee156c0bd8ff90a5e50f40b58aa70ef6082c10784571cf60f7c10e860b1766177c270847d02fa00e41df858f07f60ffc20083cb06ca1a7c04891b682fb4784255417ba03e) (ReplayFast.packedGroup 6 0x3222008c08500fa01cc0478b49184e2e5c610922902560044071408f8072023c5dc8bbf03b6024621d849b0fb9023e01c808f16fa01e42ed857f0bc6076c21d84b6811f00e455b808d803215fc071408981c60062042c07d00e627544f48085145a007c4d580038b02038c00140859456181c2e689c080fb01f41708085190a46a4907808d1629021603e80850112076c0478c890b522c62047c03908760b8403991a9241e138428787270daa0d6c035808da236526405981650aca0482044ca2b0b522702042c073184a16a4578407d8032001c01c809b0e8e1c8c0398af1162a3acc4e04073803a005600a805880d351b465c83a50b9d016e335807280b3027455b805700150136087839f18e500462bf839b001f3fe4007805b00d201345ad845b0d2a2054651400f80b60134007801100b23a9c6044059802201a4007805b0be24fac296887300960c82008c00f2796016c0078011009a0212008c011043a01a402d804d001e4fac0038afe8023016478d86a50d9a01f416192af002101f6034839f186901a6034805b009a003c03e8b5b1882312400881cb02162d74042cbdf02ca2bfa03ed3cb001d01a633f800e80b7003c02d8d90809b016c03e8aed00b601f40268ff9180d013602d804d00fa003c2a48165179200445a188730c0e300439a89fd143601a40538327181501f6007805900b601f404286cd01121cd400888471ff21d3a044c0850e621b3403e800f00b20b0c2bc805b059a211c0e991a90fde2c042d085c5086e00443b392af13762bf43b884f4810b01f435286fb010a2b0c008839f13f62be2042c07d009a003c2a48165011202341d1800f0e6a273c59988150cd200441cf81d7060e3ab40ea815501090236026807d001e15240b280890a5e0752044c00f0e6a0164044852f14262f841a380108113003c39a86fb074602245f0885502aa00e4008839f16da2f643ce8ff901cd022600787350d4a1a641cf830680fb003c026854915ee05945eb807d16a6003c02c86a50d3200441a3810b141628bc618407d801e181c02c8af70d9a00441618767255e282c07a8c34809b003c026805100b62bb4569805b009a01642a688450fde2c04570852f118901360268ad300b60134007854900b2218c2a682cd0af208bc6ed8dd908823fe457e404d809a058c03e8023187101f6026816300b22e6c03e82c3108a2f5a03ec05b18010136007805900b6181c03e804d168621cc08689fd1816300429789a707462f240aa81130071013600786070a920b0c422804d1ff246a49078089011a27c48f480e6811b415419b8a43057236d405c832e809b0b0c4228b33009a0752044cc430e662f6203ec00f0c0e2c945ce89e300fa2e7c0b7803902262e2c82a84d5173501f65ce8b2513c6043c5c982c31076316c0ed8b9b0d9a47943528b8b134e07545098ba32746310a03bc0b128da2a0a02dc01d001d00ce94b8078801f3fe40198b010066003c6288c3902c60e7c509805b188500ce019852f00ee003c04d873f0d4a00644de80c880ef003c03a8ac2806700cc569800f00eb010400c403380660164007941f0e921b54115858100ea032410e945d1586013459940758032003a019c175001e00cc2c0807516862bb4a2e8143043a040c00680c91c1e09440864075802a003a026d46d134e2d4a019c0151725003e5af800f027a2852007c00f1ff2314a007cc550a5e00cc18e817311322c0c0078c3b07460552007c00f181a31540198c4d02a6028c32b8c4508be2e92019cbe300662c0a007cb031876315444c800f17c6182c19d8b5f009a28540248fe7189a044c622404d954e30ea019c89918aa269c61d40318ffa44d401d401980623fe400180190066016c55d403380623fe400180190066013402dd22903a90136001817b1a6a3fe400a807901f60684603403382f6026c3a486d50e7e1bec352884703b601e4087921e8063000c0bd809b0e921b547fc8015021a00640278c5b15610066016800303aa2894001817b006200542ef801905c24d7485e906d143217d415d8446803300b47fc800302f6068491e80310bbe163c00a809b0e7e1bec3528d3509ee49148fd86391e3608742a383b30ba6458c0ae82b302f223d2001c00301361cfc3528031012a087400c80150a5e0bb416b85df02ce4d7200cc031012a000c04d87490daa1d04a36852f005a3fe400a8079003202b411085a9006604345988b4502aa2d244198189012d00ce016800301361d2436a8ff900f21d1c3918033133a36043dd81db23a900ce01680150006026c3a486d51ff201e400c85a90a5e02b439f86fb28da211c0ed89d313a212440aa916313a9006651c8ac118b626d2001c5df1ff20054018802d00660c5404a894d00060874026805b00ea006403b817d05b605ac8fb40758bbe0c5400181810201016e07392ff1b1202f44ef4019802a3fe401680310066013404a821d0bbe016c78d8d8905b61a948fb86cd135e006462d930e80b714bc05680151ff200b40188033009a025410e946d00f2297c2f3873f0e921b5402d8b2702aa04da02dc22b2422076c4ce404d812a08744e181a70bc61cfc352815709220454088804d16e236045948621166d0136a2e8182806700cc13a93b30b5600b400a946d05ce035c7ec92671ff200c4a1785df0a5e023c18a809502d6)) (q (ReplayFast.packedGroup 6 0x35e01d8600807f008c057809f06724be401f887081a71164044406d80da3732068c09b0586014a011c023003101565038054801f0f0400740cf878a003a065c3c9001d015e02b800e819310ec00740c3879a003a060c3d1001d02f6247800e815b160c007409d894e3ae2001c3eb000502461f78002811f12d4001408d89a2000a038c4630005019606f806480a301c4028408b857207d202dc18f06b100e675a894c806b51b44d3401183aa016c2d280b7013a012405689a7007205cc29783a302aa02f40618091011e00d41a2881f0442023465c80111795016e0618091013a01240ea80ad134e023c1d180390d1e016c05e808b0e261afc54680c08117027402481d5015a269c01c868f11060f7c05e80032086010404540c3813a01240ea80ad134e023c29783a3007205cc118807902aa39cc00184d901161d440054039807201240b1809c818332e404640bf8a96000a01dc4f900050036006803a800b0034002400b801a002a05ec00d033102ee00681b88173003406940b7801a05a2059c00d0c9d02c60068a4c815f003467840ad801a20ba053c00d18bd02960068bae813f0034586409d801a2daa04dc00d182902660068c68812f003450e4095801a28ca049c00d138d02460068b50811f00345a0408d801a2cba045c00d16e902260068b12810b003458d407d801a2bd203dc00d100901d60068bec80e70034575406b801a2fd2034c00d15bd014e0068aa8809300345684039801a277201ac00d14c500b60068a26803f00346374019801a002c00c8c2f003e2ffc46d88e1157a0c5c02b8035001d007e0068019185e007c0298b1e803f003400c8c2f0c1607540098a3718fe01ac0068029003230bc0248c6e803300340ea801f00720b84014911902a2004c51b8ff9191a076c00c8c7f0c2a19b4369802c8073003400f8039191a182463780d1163d00e600681d5002628dc00c8bc718fe4e8c35286cd005b316c55e4029801a2c7a00fc00d003e3fe4646401f801a2ffc0ea8013146e076c00c8c7f192e21a40018151230613e49304019801a00a458f4013801a022a008d46d071603b2006c075001a01cc00f8581003251b404a839f2072004c0448ad5018611740088820802700641cf8ac4801b01cc747807328da00b4052800f01361cfc3868cb9025e0bd429a8549001a462c05b81ed028a004c1c980eb036a13a43ec933f1e7e080411e84570ade000c1ef8d511c0237dc25882a529d5004e009900d05fe05c2006c069001a012c034800d00e600b429a803900fa01ec0b64039801a0874a3680a5001e026c3a387230e7e1a9465c8123000e08845038157028a00e41dc8eab0909016e02d888280d301cc0168069003101f675d8ab280d30e44034407b8a82437c75d87d880e700640208019073e2c2a00fc01f00ea292a00fc0730a5e0064929801e80e700641cf800d043a01cc00f809b0e7e1a9478d8a7880e700640208a3880d7044c0014065866e0b84110826924fe43dc10a4059837a521a028d2df018101360b7800280771d4c07340398ba2169a018d3430bad00b600c801f808205ec1cf801f0a5e0e541d2802d0056082c1068a09040d00b61d28224803f032400c4015899e000a009c00f08963f241e5400380260074001817f077e00e2001c01500062b240b18b62802f127400740159ff2004c1a9807b002a2c5403580171245005600986070006058c5178c6112f228c462b401380262c5c02c801f002a29bc52d808d0071005602c801f002a00b45cb941f0e7e1a9400a805900062bc40b18023001a087401d402d80b2160400f8003005a032410e80310bb6517412d8ac9044e08bc0b1819116f100c60018ad902c62ea200fc003003e008c018403b802a2d2478d8bce8063000c0b18b6300b2003410e80af0135007e02c809b0e921b5439f86a5002a000ca368af1148e211c583801f043a462c04f834515661a04098868926b9007e56482f3028e248a009c07500b1004601782751a59000e7fc8011000601cc0098b4914022f3c01c8031184e007c083938b0d561c8c01d8962803f01cc00f403180e6006400fc39f1821004e008801313aa076c01c809108762df490784e10a1e296c22487268027000c0088013002200e44d582c311ea005e24e80648027076c01c843b0122004c00b86870a220b0c38f86a514fa4e2c555839f1545005e21d848f226615d400b81db18b60b0c36886d30c3a1c8c364401795560144523401397f2319402681db23ca0b0c55b4011800626340398c2100f228a407383471569000e00188bf162a31844d38c8280070044001808500e600e4303843b00262d245458583002e041c9d1810f091e438435486ab0e561c04391850b08e213842f584570b96498c2c384850b42154c611401780e6004c00b8af0802702140088039003e00c44c78085002200e4001801f03b6004c352922f043a4e8c21d80732316024c0358687160e0e7c271401f904a07545b189a71591004e38f8039241e10ec44f4011810a01f40398b2b172e2ee45378c5b0d9a1a940098bbc8007021403e8073003e00440018b2b172e2ee462d86cd0d4a004e0098ad88007007c0088085011e025c0018078812f507c3a486d500e6000c62d8b48811f007c0088073010a309c5be8c8518b61b3458c86a50025007e039807d003e) (q (ReplayFast.packedGroup 6 0x264c68a4009803600340018935005200b40478011056e120c02380090029006e0068003004624d415b802d0122023c0d1847f003500c60068ff9003e02540428031126a32fc0168087006e3b2c0ea4031801a00e40489003005200d400a402980523692016c045004e03dc83f808e803f00740488087003e022c04780030072011c8018030803f007404780271ff201cc00680030072021401e932f27e600fc003801f0076011c2eb8031060241947ec8935005a078408988fa808f11fc8aa403d8a7e00e200fcff900e6003417a80c700f2007c05884931b1a33fc6ad8d9f02121a6a013c003007202141708601015e053c0488087061e17442ab808b249608b48fe400d800e003401c40038072021c15d80cd004e023c33d8035000500de07080dd034500be01d808e804b0214a1b40119ff2028c05980a1034500260258085002200242a1838f00ee21da011c0b30125006e7fc80dd008611440b1926a80330084042806305060172008c01d13b2021a005c045013a02b4a0140018072006c01780270faa000402c80668013016489140018006480429980851ff200740448001220a008c03280af00b600440a040018072000c0138001014e08ec33d808e8003000c90080470072151400780490002058c00c800b051209ac14940018006480401c8545008e003c02480850402014406480131be638a47038dc7006e00f466b800922ce067c7178e49004a105c0ca8147000206c46bc4049808e15140428049088201467fc8a488093058c04b824f1291011e059807a803300640ea893d1501008e01c80030036151404c8533005e009c3e98477043609bc1348075001e292a001c003015208440234003805602ac05480030046011c02480390a8a014400d802710ca02ba028c2470272014c096401180225244009401180220052024c039008e036c2a28055066e493a023c0390046000c0558007010a01242a29201008e025c2fc840901ca01548bc8a82809302a4015802f0036009c020886510ee01c404e8007023e02147fc800301ba112c0d18097080a17e2023c163010201540724023808208f400d802f004e1f540158537061e175c23f808e802b030c0678da2800700e402c8ff901b203840e980ab005e00ac013801b10ca010443b807308ae001c001400f8092003c5a640039ff20214900816301d2212c1ef8a83011e000c27084ab0e1e1c4c35386fd0daa008c02380150042211c03540238046020ca16835a80932cec0658d2a804b01a46d24013810a01240128007001b14fc006401180260042002c051000902ce0f78004808b0114002406780ce0012058c013018902be06a8004815b10bc002405b800a004c02d40a787760012052c0131135028e00988d68143004c7cf409f8026241a04dc0131e8d02664318004812f004c27b409580264c42049c0132009024696e8004811f483c0024089a3360012043d1a90009021630380048107004c086407d80262a1a03dc01305a501d600982d080e7004c0fc406b80262592030c01314a501760098a9080b3161c002405580260b32029c013062501360098a3e809317ac002404180260c4c00e403f8b1a0012012c00525a6009201cd13300090096690802501963472012c005007200740128d230bd204fa01cc005004a161c69140258aea009201ad2d30009006600c89a8805b00644794029829a052c67e401f8032274a00ecf8b0009003e0078d2a8033006400292d300260014056810d0586181c0c7804f03b6316c06486d10da6187439185c51052143a00cc005004201640c78013000a4b4c08e810d03ae013c0fc801719fd00560418078802700740024011866e0ce40f1400d9f6a4c7a002c007000a0042005c52f044209ac02040059ff2002c00c8005003e058c01f810b003e004c03986990d561c0405f92bd0109001600c800d012a005407380050226035a002c60b00090056014800511b6012418b400d803e002c00c810b0926003401a833511b6435c01684e1002a4af437c8e952132054402e4035823a07e405d8cfe805b182c877400d8032002c24980630e3e003400580190216049a00cc00b003e013c0448039005a006401a806b143602fa01cc163003d003600f800d01ce14441cc80c8804702f48b1401f815e007c04f852f004600e403a88a3014202d4a3782e70122015201cc023009a0264008807d0072026c068800b021607748f2403980fa008c04f80111ce601ec04680968047007c0088023012e00e403a8007014500e604f801f0b5202d40db80a5062a00e405b806100a5008e03e809f067e4be404c8011004601d416d8775001501f600380a680f7182c08980c080d3032c6d04049866e0b84753803f245643dc0248e7321ae3fa430582f7011e0484a0185651961012687b82650552057a014c03f0052021c03440298052001c02480b3012601ec034809f00fa0bcc10e918b0f5e03cc1a2407d80fa1a9436680b10ece002a034c069009202e47fc800701260224042807d016247a205cc0070182034c05c40c18076435a020c29708021672012cd210182348a003c04101be00746c880e3000e0e6c2c3846908b60e941ca853f0ad6009c88980311f15001e071801d000e116c30685eb030e17cc2fa8ca1072a392c01290d10351038e00380df873e027a051c0a3014d) (ReplayFast.packedGroup 4 0x10401c80590002009c00f800d0072021402a809b016602840088e4d067e023404e802b01fe15042978df4800300e42a28035003e001c19f8163000600040108ff9010a112c0128949001e0a4403f87390009001e01c803f08d2000c0008021003e003401c8085007e00bc003813f001d001e7fc80a508963ecc00581a28003001c004805b01c23fe4051801f0006004c00a8001002e00d435b40179ff22cec01a80328003007c0048013002a016c0708ff90146000c01c80851c9e005c5a69039007e000402f401780263fe403c80390926138a00ac08514ae393c51c40139ff2002402d80e10146074c00f801502c6005c00c8013006a01ba00cc10b1541005e01a8056802b00340018039002a042c009821300a200d406440159ff200e40278083148a027c1ad86d3011e1c8c27084e30a19002600f801b002e001c0068ff9012a021449a8009197e00b404880870022068c00a8019009a29145188050802f006c00f800d1ff202540018085126a32fc0168091010e00440d180150292006402881dd002d00660d1833f289601b200bc00d1ff2025401c803f002e01f41cf808101063b2c00c4015803a023c1808014803700740068ff9003e02540018079006207740308935060200b404780110346052400ac043026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32582 : (runProg 6 (evenMask 217) (s32582,get4 s32582 0) p32582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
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
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4239 u22 22) u53 53),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z4983,Z811,Z811⟩,⟨(R u98 Z1957 98),(R Z5587 u38 38),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z7683 u108 108),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z288,Z4443,Z288,Z288⟩,⟨Z1103,(R (R Z5111 u53 53) u84 84),Z1103,Z1103⟩,⟨(R u107 Z2230 107),Z5818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3498⟩,⟨⟨Z436,(R (R (R Z4752 u76 76) u84 84) u90 90),Z436,Z436⟩,⟨Z1370,(R (R Z5254 u22 22) u53 53),Z1370,Z1370⟩,⟨Z2454,Z7082,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4857 u38 38) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5399 u53 53) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2684 56),(R Z7407 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4282 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z897 114),Z5014,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1997 7),Z5625,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3339,(R Z7766 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),(R Z4523 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5138 u38 38) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,(R Z6892 u95 95),Z2262,Z2262⟩,Z3550⟩,⟨⟨(R Z491 u90 90),(R (R Z4774 u22 22) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5313 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2501 u108 108),(R Z7163 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3760⟩,⟨⟨Z693,(R Z4907 u84 84),Z693,Z693⟩,⟨(R u98 Z1756 98),Z5449,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2825,Z7469,Z2825,Z2825⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R Z5061 u22 22) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2057,Z5667,Z2057,Z2057⟩,Z3385⟩,⟨⟨(R u71 Z333 71),Z4631,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),(R (R Z5195 u22 22) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2342 u125 125),(R Z6936 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3606⟩,⟨⟨(R u4 Z551 4),(R Z4800 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1547 u90 90),(R Z5338 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u114 Z2590 114),Z7232,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R Z4929 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5489,Z1823,Z1823⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7529 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4392,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5084 u53 53) u84 84) u90 90),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2119 121),(R Z5725 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨(R u71 Z369 71),(R Z4716 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R Z5223 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,Z7041,Z2401,Z2401⟩,Z3649⟩,⟨⟨Z631,(R Z4828 u76 76),Z631,Z631⟩,⟨Z1646,(R (R Z5363 u38 38) u90 90),Z1646,Z1646⟩,⟨Z2649,Z7326,Z2649,Z2649⟩,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z779,Z4953,Z779,Z779⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5528 u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7591 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4256 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1968 98),Z5593,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7728 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z294,Z4463,Z294,Z294⟩,⟨Z1110,(R Z5117 u84 84),Z1110,Z1110⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5833 u53 53),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3505⟩,⟨⟨Z453,(R (R Z4756 u76 76) u84 84),Z453,Z453⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5261 u22 22) u38 38),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2472,(R Z7097 u28 28),Z2472,Z2472⟩,Z3729⟩,⟨⟨Z680,(R (R Z4864 u53 53) u76 76),Z680,Z680⟩,⟨(R u65 Z1704 65),Z5418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2695 114),(R Z7419 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,(R (R Z4036 u53 53) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4295 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,Z5029,Z919,Z919⟩,⟨(R u71 Z2013 71),(R Z5634 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3353,(R Z7823 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4540 u38 38) u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5146 u38 38) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R Z6897 u108 108),Z2310,Z2310⟩,Z3568⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4782 u22 22) u76 76),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1490,(R Z5317 u90 90),Z1490,Z1490⟩,⟨(R Z2506 u108 108),Z7182,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3784⟩,⟨⟨Z702,(R Z4911 u84 84),Z702,Z702⟩,⟨Z1765,(R Z5456 u38 38),Z1765,Z1765⟩,⟨Z2864,Z7490,Z2864,Z2864⟩,Z4091⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4343,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z969,(R (R Z5066 u22 22) u84 84),Z969,Z969⟩,⟨Z2074,Z5682,Z2074,Z2074⟩,Z3415⟩,⟨⟨(R u7 Z337 7),Z4644,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5200 u22 22) u90 90),Z1222,Z1222⟩,⟨(R Z2347 u125 125),Z6966,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨Z559,(R Z4806 u76 76),Z559,Z559⟩,⟨Z1558,(R Z5344 u90 90),Z1558,Z1558⟩,⟨Z2613,(R Z7255 u28 28),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u71 Z740 71),(R Z4937 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u4 Z1827 4),Z5509,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2941 57),Z7559,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4408 u53 53),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5090 u84 84),Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R Z5736 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨(R u1 Z389 1),(R Z4736 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5231 u22 22) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7049 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3661⟩,⟨⟨Z646,(R Z4836 u76 76),Z646,Z646⟩,⟨Z1652,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1652,Z1652⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,(R Z3992 u76 76)⟩,⟨⟨Z787,Z4958,Z787,Z787⟩,⟨Z1903,(R Z5535 u38 38),Z1903,Z1903⟩,⟨Z3115,(R Z7595 u28 28),Z3115,Z3115⟩,(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z5600 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3306 126),(R Z7752 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4487,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),(R (R Z5123 u53 53) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,Z3519⟩,⟨⟨Z460,(R (R Z4761 u76 76) u84 84),Z460,Z460⟩,⟨Z1427,(R (R Z5273 u22 22) u53 53),Z1427,Z1427⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7114 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z684,(R Z4881 u76 76),Z684,Z684⟩,⟨(R u98 Z1743 98),Z5423,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2757,(R Z7440 u108 108),Z2757,Z2757⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4315,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z5038 u53 53),Z935,Z935⟩,⟨(R u71 Z2021 71),(R Z5653 u38 38),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,(R Z7844 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5153 u53 53) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6918,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3574⟩,⟨⟨Z531,(R (R Z4787 u76 76) u90 90),Z531,Z531⟩,⟨(R Z1498 u125 125),(R Z5327 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7193 u95 95),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3827⟩,⟨⟨(R u7 Z707 7),(R (R Z4917 u53 53) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5466,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u127 Z2869 127),(R Z7497 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4363,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R (R Z5074 u84 84) u90 90),Z977,Z977⟩,⟨(R Z2080 u120 120),(R Z5689 u53 53),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3427⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4666,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1232 u120 120),(R (R Z5206 u22 22) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2384 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3617⟩,⟨⟨Z599,(R (R Z4815 u38 38) u76 76),Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5350 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2632,(R Z7288 u108 108),Z2632,Z2632⟩,Z3881⟩,⟨⟨(R Z754 u95 95),(R (R Z4941 u38 38) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1838 4),Z5514,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2961 121),Z7572,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4422,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,(R Z5095 u84 84),Z1062,Z1062⟩,⟨(R (R Z2159 u46 46) u58 58),Z5761,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R (R Z4740 u38 38) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5239 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7058 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3690⟩,⟨⟨Z651,(R Z4842 u76 76),Z651,Z651⟩,⟨(R Z1656 u95 95),(R Z5377 u90 90),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2664 u123 123),(R Z7360 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z800,Z4967,Z800,Z800⟩,⟨Z1919,Z5544,Z1919,Z1919⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7614 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R (R Z4211 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4271 u38 38) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5005 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z5610,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,(R Z7761 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z308 7),Z4508,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R Z5131 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2258,Z6888,Z2258,Z2258⟩,Z3545⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4770 u22 22) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5290 u22 22),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2489,(R (R Z7133 u28 28) u108 108),Z2489,Z2489⟩,Z3754⟩,⟨⟨Z689,(R (R Z4899 u53 53) u76 76),Z689,Z689⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5438,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7449 u28 28) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4323,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u3 3),(R (R (R Z5057 u22 22) u84 84) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u56 Z2038 56),(R (R Z5659 u38 38) u53 53),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3378⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5173 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,Z6926,Z2332,Z2332⟩,Z3591⟩,⟨⟨(R Z540 u76 76),(R (R Z4792 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1536 126),(R Z5332 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),Z7204,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R Z4924 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1805 107),Z5481,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2885 56),Z7515,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4382,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u4 Z989 4),(R (R Z5078 u84 84) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R Z5710 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3437⟩,⟨⟨(R u71 Z362 71),(R Z4696 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5214 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),(R Z7032 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨Z621,(R Z4821 u76 76),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7301,Z2642,Z2642⟩,(R Z3975 u76 76)⟩,⟨⟨Z771,(R Z4947 u90 90),Z771,Z771⟩,⟨Z1850,Z5522,Z1850,Z1850⟩,⟨(R u57 Z3020 57),(R Z7584 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4431,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1072,(R (R Z5104 u38 38) u84 84),Z1072,Z1072⟩,⟨(R u98 Z2171 98),Z5772,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3475⟩,⟨⟨(R u65 Z427 65),(R Z4746 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5248 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7072 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3707⟩,⟨⟨Z657,(R (R Z4851 u38 38) u76 76),Z657,Z657⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5392 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u56 Z2673 56),(R Z7388 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4011 u76 76)⟩,⟨⟨(R Z807 u76 76),Z4972,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1923,Z5564,Z1923,Z1923⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7630,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,(R Z4224 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4247 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z5588,Z1959,Z1959⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R (R Z7693 u28 28) u108 108),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z290,Z4451,Z290,Z290⟩,⟨Z1104,(R Z5113 u84 84),Z1104,Z1104⟩,⟨(R u107 Z2233 107),(R Z5819 u53 53),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3500⟩,⟨⟨Z440,(R (R Z4753 u76 76) u84 84),Z440,Z440⟩,⟨Z1375,(R Z5256 u22 22),Z1375,Z1375⟩,⟨Z2459,Z7084,Z2459,Z2459⟩,Z3715⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4860 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5401 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2685 56),Z7409,(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4283 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z909 114),Z5016,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2007 71),Z5627,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3341,(R Z7768 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4526 u38 38),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5140 u38 38) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u43 43),Z6894,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3563⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4776 u22 22) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5314 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2502 u108 108),Z7165,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3762⟩,⟨⟨Z699,(R Z4908 u84 84),Z699,Z699⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5450 u53 53),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7470 u108 108),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5062 u22 22) u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2061,(R Z5668 u53 53),Z2061,Z2061⟩,Z3386⟩,⟨⟨Z334,(R Z4635 u53 53),Z334,Z334⟩,⟨(R u56 Z1200 56),(R (R Z5196 u22 22) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2344 u125 125),Z6940,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨Z553,(R Z4801 u76 76),Z553,Z553⟩,⟨Z1554,(R Z5340 u90 90),Z1554,Z1554⟩,⟨(R u114 (R u98 Z2596 98) 114),(R Z7244 u108 108),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R Z4930 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨(R u56 Z2897 56),Z7547,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z194,Z4396,Z194,Z194⟩,⟨(R Z1049 u53 53),(R (R Z5086 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5728 u38 38) u53 53),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3446⟩,⟨⟨(R u71 Z370 71),(R (R Z4733 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R Z5224 u22 22) u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2403,Z7042,Z2403,Z2403⟩,Z3651⟩,⟨⟨Z632,(R Z4830 u76 76),Z632,Z632⟩,⟨Z1649,(R (R Z5365 u38 38) u90 90),Z1649,Z1649⟩,⟨Z2651,Z7327,Z2651,Z2651⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z780,Z4954,Z780,Z780⟩,⟨(R (R Z1895 u38 38) u53 53),Z5530,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4192 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4258 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4991 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u118 118),(R Z5594 u53 53),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨Z1113,(R Z5119 u84 84),Z1113,Z1113⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5845,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3506⟩,⟨⟨Z456,(R (R (R Z4757 u38 38) u76 76) u84 84),Z456,Z456⟩,⟨(R Z1391 u123 123),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7100,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z681,(R Z4866 u76 76),Z681,Z681⟩,⟨(R u98 Z1739 98),Z5419,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2700,Z7421,Z2700,Z2700⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4299 u53 53) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z5032 u53 53),Z922,Z922⟩,⟨(R u71 Z2016 71),Z5636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,Z7825,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R Z4547 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5149 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6898,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4784 u76 76) u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5319 u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2507,Z7189,Z2507,Z2507⟩,Z3789⟩,⟨⟨Z703,(R Z4913 u84 84),Z703,Z703⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5457 u38 38),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u127 Z2865 127),(R Z7491 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4095⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4344,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z971,(R (R (R Z5069 u22 22) u53 53) u84 84),Z971,Z971⟩,⟨(R Z2077 u120 120),(R Z5683 u53 53),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3422⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R (R Z5201 u22 22) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),(R Z6967 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨(R u4 Z561 4),(R (R Z4809 u53 53) u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,(R Z5345 u90 90),Z1564,Z1564⟩,⟨Z2619,(R (R Z7261 u95 95) u108 108),Z2619,Z2619⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R Z4938 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1828 4),(R Z5510 u38 38),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2945 57),(R Z7562 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4414,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R Z5091 u38 38) u84 84),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R (R Z5743 u38 38) u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨(R u1 Z392 1),(R Z4737 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R Z5233 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7053,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3663⟩,⟨⟨Z647,(R (R Z4838 u38 38) u76 76),Z647,Z647⟩,⟨(R Z1653 u95 95),(R (R Z5371 u38 38) u90 90),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R Z2660 u123 123),Z7347,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z3996 u76 76)⟩,⟨⟨Z788,Z4959,Z788,Z788⟩,⟨Z1905,(R (R Z5538 u38 38) u53 53),Z1905,Z1905⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z7596 u28 28),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩,(R Z4206 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4264 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4998 u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R (R Z5604 u38 38) u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),Z4488,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R (R Z5127 u38 38) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2255,Z6885,Z2255,Z2255⟩,Z3521⟩,⟨⟨Z462,(R (R (R Z4764 u53 53) u76 76) u84 84),Z462,Z462⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5275 u22 22),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2482,(R Z7124 u108 108),Z2482,Z2482⟩,Z3741⟩,⟨⟨Z685,(R (R Z4885 u53 53) u76 76),Z685,Z685⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5431,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2758,Z7442,Z2758,Z2758⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z35,Z4316,Z35,Z35⟩,⟨(R Z938 u3 3),Z5040,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2022 71),(R Z5655 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u71 Z326 71),Z4570,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5155 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3575⟩,⟨⟨(R u107 Z532 107),(R (R (R Z4788 u38 38) u76 76) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5328 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7197,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z4919 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5468,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2874 u120 120),Z7498,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4114⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4371,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R (R Z5075 u84 84) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2081 u120 120),Z5691,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3428⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5210 u22 22),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),(R Z6999 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3618⟩,⟨⟨Z609,(R Z4816 u76 76),Z609,Z609⟩,⟨Z1606,(R (R Z5352 u38 38) u90 90),Z1606,Z1606⟩,⟨Z2634,Z7293,Z2634,Z2634⟩,(R Z3903 u84 84)⟩,⟨⟨Z758,(R Z4942 u90 90),Z758,Z758⟩,⟨(R Z1839 u34 34),Z5516,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4424,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z5097 u84 84),Z1064,Z1064⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5766,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u65 Z421 65),(R Z4741 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5240 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2434 107),(R Z7064 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3691⟩,⟨⟨Z652,(R Z4844 u76 76),Z652,Z652⟩,⟨(R Z1657 u95 95),(R (R Z5378 u53 53) u90 90),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2665 u123 123),(R Z7364 u95 95),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨Z804,(R Z4968 u38 38),Z804,Z804⟩,⟨Z1920,Z5546,Z1920,Z1920⟩,⟨(R u126 Z3202 126),(R Z7623 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4274 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5008 u38 38) u53 53),Z859,Z859⟩,⟨(R u7 Z1993 7),Z5612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3333,(R (R Z7763 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z309 7),(R Z4514 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5133 u84 84),Z1129,Z1129⟩,⟨Z2259,Z6889,Z2259,Z2259⟩,Z3546⟩,⟨⟨(R Z488 u76 76),(R (R Z4771 u22 22) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5296 u22 22),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2490,(R (R Z7141 u95 95) u108 108),Z2490,Z2490⟩,Z3756⟩,⟨⟨Z690,(R (R Z4904 u22 22) u84 84),Z690,Z690⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z5443 u38 38),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7451 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R (R Z5058 u22 22) u84 84),Z954,Z954⟩,⟨(R u56 Z2047 56),(R Z5661 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3380⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5174 u53 53) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,(R Z6928 u108 108),Z2334,Z2334⟩,Z3593⟩,⟨⟨Z547,(R (R Z4794 u76 76) u90 90),Z547,Z547⟩,⟨(R u126 Z1541 126),(R Z5333 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2550 121),Z7216,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z4925 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1808 107),Z5483,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2888 56),(R Z7518 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4383,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z992 u28 28),(R (R Z5080 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5712 u38 38),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3439⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5217 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),Z7037,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨Z625,(R (R Z4822 u53 53) u76 76),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z7303 u108 108),Z2643,Z2643⟩,(R Z3976 u76 76)⟩,⟨⟨Z774,(R (R Z4948 u53 53) u90 90),Z774,Z774⟩,⟨(R u98 Z1856 98),Z5524,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u57 Z3022 57),Z7586,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4432,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1073,(R Z5105 u84 84),Z1073,Z1073⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5779 u53 53),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3489⟩,⟨⟨(R u65 Z428 65),(R (R Z4747 u53 53) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5250 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2440 107),(R Z7073 u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3708⟩,⟨⟨Z663,(R (R Z4852 u38 38) u76 76),Z663,Z663⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5393 u53 53) u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2675,(R Z7393 u108 108),Z2675,Z2675⟩,(R Z4012 u76 76)⟩,⟨⟨Z808,Z4977,Z808,Z808⟩,⟨(R u98 Z1951 98),Z5570,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 Z3245 127),(R (R Z7648 u28 28) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩,(R Z4227 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4248 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1961 98),Z5590,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z7695 u28 28),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z292,(R Z4455 u53 53),Z292,Z292⟩,⟨Z1105,(R Z5115 u84 84),Z1105,Z1105⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5821,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3501⟩,⟨⟨Z446,(R (R Z4754 u76 76) u84 84),Z446,Z446⟩,⟨Z1381,(R (R Z5258 u22 22) u38 38),Z1381,Z1381⟩,⟨Z2461,(R Z7091 u108 108),Z2461,Z2461⟩,Z3725⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4861 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5410 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2686,Z7412,Z2686,Z2686⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5017 u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5628 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,(R (R Z7778 u95 95) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),(R Z4535 u38 38),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5141 u38 38) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2267 u43 43),Z6895,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3564⟩,⟨⟨Z493,(R (R Z4777 u22 22) u76 76),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5315 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),(R Z7168 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3763⟩,⟨⟨Z700,(R Z4909 u84 84),Z700,Z700⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5452,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u127 Z2862 127),(R Z7479 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4083⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4340,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z967 u84 84),(R (R Z5063 u22 22) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2067,Z5670,Z2067,Z2067⟩,Z3388⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4642,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1203 u22 22),(R (R (R Z5197 u22 22) u38 38) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2345 u125 125),(R Z6942 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨(R u4 Z555 4),(R (R Z4802 u38 38) u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1555,(R (R Z5341 u38 38) u90 90),Z1555,Z1555⟩,⟨(R u114 (R u98 Z2602 98) 114),(R (R Z7248 u28 28) u95 95),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3862⟩,⟨⟨(R u71 Z733 71),(R (R Z4933 u22 22) u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u4 Z1825 4),Z5501,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7548 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4403,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5088 u84 84),Z1051,Z1051⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5730 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3447⟩,⟨⟨(R Z386 u68 68),(R (R Z4734 u22 22) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1277 121),(R Z5225 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u43 43),(R Z7043 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3656⟩,⟨⟨Z635,(R Z4831 u76 76),Z635,Z635⟩,⟨Z1650,(R (R Z5366 u38 38) u90 90),Z1650,Z1650⟩,⟨Z2652,(R Z7328 u108 108),Z2652,Z2652⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z782,(R Z4955 u38 38),Z782,Z782⟩,⟨(R Z1897 u53 53),(R Z5532 u38 38),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7593 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4259 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4992,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z5596,Z1977,Z1977⟩,⟨(R u126 Z3302 126),(R (R Z7739 u28 28) u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z296,Z4475,Z296,Z296⟩,⟨Z1114,(R Z5120 u84 84),Z1114,Z1114⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5848 u53 53),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3512⟩,⟨⟨Z457,(R (R Z4758 u76 76) u84 84),Z457,Z457⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5266 u22 22) u38 38),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7102,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z682,(R Z4876 u76 76),Z682,Z682⟩,⟨(R u98 Z1740 98),(R Z5420 u38 38),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u114 Z2706 114),(R Z7430 u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4307 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z5034,Z924,Z924⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,(R Z7828 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),Z4559,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5150 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6899,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4785 u76 76) u90 90),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5320 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7191,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3823⟩,⟨⟨Z704,(R Z4914 u84 84),Z704,Z704⟩,⟨(R Z1788 u3 3),(R (R Z5460 u38 38) u53 53),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u127 Z2866 127),Z7494,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z5071 u22 22) u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2078,Z5685,Z2078,Z2078⟩,Z3424⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4655,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5203 u22 22) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2380 126),Z6976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u4 Z564 4),(R Z4813 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1574,(R Z5347 u90 90),Z1574,Z1574⟩,⟨Z2620,(R Z7274 u108 108),Z2620,Z2620⟩,Z3868⟩,⟨⟨(R u71 Z746 71),(R Z4939 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1836 4),Z5511,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2947 57),Z7564,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4415,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z5092 u84 84),Z1058,Z1058⟩,⟨Z2136,(R Z5745 u38 38),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R Z4738 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5235 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),Z7054,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3670⟩,⟨⟨Z649,(R Z4839 u76 76),Z649,Z649⟩,⟨(R Z1654 u95 95),(R Z5374 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2661 u123 123),(R Z7357 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4002 u76 76)⟩,⟨⟨Z798,Z4964,Z798,Z798⟩,⟨Z1911,(R Z5540 u38 38),Z1911,Z1911⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R Z7601 u95 95) u108 108),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩,(R Z4207 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z5606 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,(R Z7757 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),Z4494,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),(R Z5128 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2256,Z6886,Z2256,Z2256⟩,Z3522⟩,⟨⟨Z473,(R (R Z4766 u76 76) u84 84),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5285 u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2484,(R (R Z7128 u28 28) u95 95),Z2484,Z2484⟩,Z3750⟩,⟨⟨Z686,(R Z4887 u76 76),Z686,Z686⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5433,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2761,(R Z7446 u28 28),Z2761,Z2761⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4319,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z940 u3 3),Z5049,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2023 71),(R Z5656 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u71 Z327 71),Z4571,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,Z3579⟩,⟨⟨(R u107 Z535 107),(R (R Z4789 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1530 126),(R (R Z5329 u38 38) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2544 121),(R Z7198 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R Z4921 u22 22) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1796 107),(R Z5469 u53 53),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7499,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4376,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u4 Z982 4),(R (R Z5076 u84 84) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2082 u120 120),(R Z5703 u53 53),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3430⟩,⟨⟨(R u7 Z343 7),Z4668,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5211 u22 22) u38 38),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R Z7023 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3619⟩,⟨⟨Z615,(R Z4818 u76 76),Z615,Z615⟩,⟨Z1614,(R Z5353 u90 90),Z1614,Z1614⟩,⟨Z2637,Z7294,Z2637,Z2637⟩,Z3955⟩,⟨⟨Z768,(R Z4944 u90 90),Z768,Z768⟩,⟨(R u98 Z1845 98),Z5519,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u121 Z2963 121),Z7581,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4427 u38 38),Z247,Z247⟩,⟨Z1067,(R Z5100 u84 84),Z1067,Z1067⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z5769,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u65 Z422 65),(R Z4743 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5245 u22 22),Z1341,Z1341⟩,⟨(R u127 Z2437 127),Z7068,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3692⟩,⟨⟨Z653,(R (R Z4845 u53 53) u76 76),Z653,Z653⟩,⟨Z1658,(R Z5380 u90 90),Z1658,Z1658⟩,⟨Z2666,Z7377,Z2666,Z2666⟩,(R (R Z4008 u38 38) u76 76)⟩,⟨⟨(R Z805 u76 76),Z4969,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1921,Z5549,Z1921,Z1921⟩,⟨(R u126 Z3203 126),Z7625,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4275 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5010 u38 38),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z5613 u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3335,(R (R Z7764 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z310 7),(R Z4515 u38 38),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R Z5134 u53 53) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,Z6890,Z2260,Z2260⟩,Z3547⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4772 u22 22) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R Z5305 u22 22),Z1447,Z1447⟩,⟨Z2495,Z7153,Z2495,Z2495⟩,Z3757⟩,⟨⟨Z691,(R (R Z4905 u84 84) u90 90),Z691,Z691⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5444,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7452 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4327 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5059 u22 22) u84 84),Z958,Z958⟩,⟨(R u56 Z2050 56),Z5664,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3382⟩,⟨⟨(R u71 Z331 71),Z4623,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5188 u53 53) u84 84),Z1182,Z1182⟩,⟨Z2336,Z6932,Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4795 u53 53) u76 76) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u126 Z1542 126),(R Z5335 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2551 121),(R Z7217 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R (R Z4926 u22 22) u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,(R Z5484 u53 53),Z1814,Z1814⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7520,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4384,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1023,(R (R Z5081 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R Z5713 u38 38) u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z5218 u22 22) u53 53),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2394 126),Z7038,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨Z628,(R Z4824 u76 76),Z628,Z628⟩,⟨Z1643,(R (R Z5359 u53 53) u90 90),Z1643,Z1643⟩,⟨Z2645,Z7314,Z2645,Z2645⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z777,(R Z4950 u90 90),Z777,Z777⟩,⟨(R (R Z1869 u68 68) u108 108),Z5525,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u57 Z3033 57),(R (R Z7588 u28 28) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4438,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1074,(R Z5107 u84 84),Z1074,Z1074⟩,⟨(R u107 Z2226 107),Z5781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3491⟩,⟨⟨(R u65 Z430 65),(R Z4749 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5251 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7077,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3710⟩,⟨⟨(R Z673 u30 30),(R (R Z4854 u38 38) u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5395 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2676,Z7398,Z2676,Z2676⟩,(R Z4018 u76 76)⟩,⟨⟨(R Z809 u76 76),Z4979,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1952,Z5579,Z1952,Z1952⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7650 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,(R Z4228 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4255 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4987 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1963 98),Z5591,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7723 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z293,Z4462,Z293,Z293⟩,⟨Z1108,(R (R Z5116 u38 38) u84 84),Z1108,Z1108⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5830,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3503⟩,⟨⟨Z452,(R (R Z4755 u76 76) u84 84),Z452,Z452⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5260 u22 22) u38 38),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2463,Z7096,Z2463,Z2463⟩,Z3727⟩,⟨⟨Z679,(R Z4863 u76 76),Z679,Z679⟩,⟨(R u65 Z1703 65),(R (R Z5413 u53 53) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2694 114),(R Z7413 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4288 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨(R u71 Z2012 71),Z5630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3352,(R (R Z7792 u95 95) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4539 u38 38) u53 53),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,Z3566⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4780 u22 22) u53 53) u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1478,(R (R Z5316 u38 38) u90 90),Z1478,Z1478⟩,⟨(R Z2505 u108 108),(R Z7169 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3764⟩,⟨⟨Z701,(R (R Z4910 u38 38) u84 84),Z701,Z701⟩,⟨(R u98 Z1760 98),(R Z5454 u38 38),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2863,(R Z7484 u108 108),Z2863,Z2863⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),(R (R Z5065 u22 22) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2069,Z5680,Z2069,Z2069⟩,Z3390⟩,⟨⟨(R u7 Z336 7),Z4643,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R (R Z5198 u22 22) u90 90),Z1210,Z1210⟩,⟨(R Z2346 u125 125),(R Z6961 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨(R u4 Z557 4),(R Z4803 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1556,(R Z5342 u90 90),Z1556,Z1556⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z7253 u28 28) u108 108),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3863⟩,⟨⟨(R u71 Z736 71),(R Z4935 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,(R Z5504 u53 53),Z1826,Z1826⟩,⟨(R u57 Z2940 57),(R Z7557 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4407 u53 53),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5089 u84 84),Z1053,Z1053⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5734 u38 38) u53 53),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3451⟩,⟨⟨Z387,(R (R Z4735 u76 76) u90 90),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5227 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z7044 u95 95),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3658⟩,⟨⟨Z644,(R (R Z4834 u53 53) u76 76),Z644,Z644⟩,⟨Z1651,(R (R Z5368 u38 38) u90 90),Z1651,Z1651⟩,⟨Z2655,(R Z7333 u28 28),Z2655,Z2655⟩,(R Z3990 u76 76)⟩,⟨⟨Z783,Z4956,Z783,Z783⟩,⟨Z1902,(R Z5534 u38 38),Z1902,Z1902⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4260 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4994,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z5598 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3303 126),(R Z7749 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z298,Z4486,Z298,Z298⟩,⟨Z1119,(R Z5122 u84 84),Z1119,Z1119⟩,⟨Z2253,(R Z5864 u53 53),Z2253,Z2253⟩,Z3517⟩,⟨⟨Z459,(R (R Z4760 u76 76) u84 84),Z459,Z459⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5270 u22 22),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7103 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩,⟨⟨Z683,(R (R Z4879 u53 53) u76 76),Z683,Z683⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5421,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7434 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4308 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z5037,Z926,Z926⟩,⟨(R u71 Z2019 71),(R Z5648 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,(R Z7833 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5152 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6900,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4786 u76 76) u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5325 u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7192 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3824⟩,⟨⟨Z705,(R Z4916 u84 84),Z705,Z705⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5462 u38 38),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u127 Z2868 127),Z7496,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4355 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z976 4),(R (R Z5073 u84 84) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2079 u120 120),Z5688,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3425⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4659 u53 53),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5204 u22 22) u53 53) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R Z6996 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨(R Z569 u28 28),(R Z4814 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1578 u63 63),(R (R Z5348 u53 53) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2623,(R Z7283 u108 108),Z2623,Z2623⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R Z4940 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u4 Z1837 4),Z5513,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7568 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,(R Z5094 u84 84),Z1060,Z1060⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R Z5748 u38 38) u53 53),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u65 Z415 65),(R Z4739 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5237 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),Z7055,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3689⟩,⟨⟨Z650,(R Z4841 u76 76),Z650,Z650⟩,⟨(R Z1655 u95 95),(R Z5375 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2663 u123 123),(R (R Z7358 u28 28) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4004 u76 76)⟩,⟨⟨Z799,Z4966,Z799,Z799⟩,⟨Z1914,Z5543,Z1914,Z1914⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7613,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩,(R Z4208 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4270 u38 38) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5002 u38 38),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5609,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,(R (R Z7759 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),(R Z4498 u53 53),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R Z5130 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2257,Z6887,Z2257,Z2257⟩,Z3524⟩,⟨⟨Z484,(R (R (R Z4768 u22 22) u76 76) u90 90),Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5288 u22 22) u53 53),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2488,(R Z7132 u28 28),Z2488,Z2488⟩,Z3752⟩,⟨⟨Z687,(R Z4896 u76 76),Z687,Z687⟩,⟨(R u98 Z1749 98),Z5435,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7448 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4322,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u3 3),(R Z5052 u53 53),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2030,(R Z5658 u38 38),Z2030,Z2030⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z4575 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2328,(R Z6922 u28 28),Z2328,Z2328⟩,Z3589⟩,⟨⟨(R u107 Z538 107),(R (R Z4791 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1535 126),(R Z5330 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z7200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u7 Z714 7),(R Z4922 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1799 107),Z5471,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2884 56),(R Z7512 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4379 u38 38),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,(R Z5709 u38 38),Z2083,Z2083⟩,Z3434⟩,⟨⟨(R u7 Z344 7),(R Z4695 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5212 u22 22),Z1235,Z1235⟩,⟨(R u126 Z2390 126),(R Z7027 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620⟩,⟨⟨Z620,(R Z4819 u76 76),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z7297 u28 28),Z2640,Z2640⟩,(R Z3974 u76 76)⟩,⟨⟨Z770,(R Z4945 u90 90),Z770,Z770⟩,⟨(R u98 Z1847 98),(R Z5521 u38 38),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7583,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4430,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1070,(R Z5103 u84 84),Z1070,Z1070⟩,⟨(R u98 Z2167 98),(R Z5770 u53 53),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3472⟩,⟨⟨(R u65 Z424 65),(R Z4744 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5247 u22 22) u38 38),Z1358,Z1358⟩,⟨(R u107 Z2438 107),Z7069,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3696⟩,⟨⟨Z654,(R Z4847 u76 76),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2671 56),Z7383,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z806 u76 76),Z4971,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1922,Z5559,Z1922,Z1922⟩,⟨(R u126 Z3209 126),(R Z7628 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4276 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z887 u22 22) u50 50),Z5013,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,(R (R Z7765 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R Z4516 u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,(R Z6891 u28 28),Z2261,Z2261⟩,Z3548⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4773 u22 22) u38 38) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5308 u22 22) u53 53),Z1461,Z1461⟩,⟨Z2500,(R Z7154 u108 108),Z2500,Z2500⟩,Z3759⟩,⟨⟨Z692,(R Z4906 u84 84),Z692,Z692⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5447,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R Z2771 u125 125),(R (R Z7457 u95 95) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4067⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5060 u22 22) u84 84),Z961,Z961⟩,⟨(R Z2052 u38 38),Z5665,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),Z4624,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R (R Z5193 u22 22) u90 90),Z1187,Z1187⟩,⟨Z2339,Z6933,Z2339,Z2339⟩,Z3596⟩,⟨⟨Z550,(R (R Z4797 u76 76) u90 90),Z550,Z550⟩,⟨(R u126 Z1546 126),(R (R Z5336 u53 53) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z7223 u108 108),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R Z4927 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7527 u28 28) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4391,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1044 u22 22),(R (R Z5083 u84 84) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2117 121),(R Z5715 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨(R u71 Z368 71),(R Z4715 u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5220 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2396,Z7040,Z2396,Z2396⟩,Z3647⟩,⟨⟨Z629,(R Z4826 u76 76),Z629,Z629⟩,⟨Z1644,(R Z5361 u90 90),Z1644,Z1644⟩,⟨Z2646,(R Z7322 u28 28),Z2646,Z2646⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z778,Z4952,Z778,Z778⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z287,Z4439,Z287,Z287⟩,⟨Z1075,(R Z5108 u84 84),Z1075,Z1075⟩,⟨(R u107 Z2228 107),(R Z5784 u53 53),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3495⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5253 u22 22),Z1369,Z1369⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7078 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3712⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4855 u38 38) u53 53) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5398 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u56 Z2683 56),Z7400,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4019 u76 76)⟩,⟨⟨(R Z810 u76 76),Z4981,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1955 98),(R Z5582 u53 53),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z7676,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,(R Z4235 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32582 ok32582)
