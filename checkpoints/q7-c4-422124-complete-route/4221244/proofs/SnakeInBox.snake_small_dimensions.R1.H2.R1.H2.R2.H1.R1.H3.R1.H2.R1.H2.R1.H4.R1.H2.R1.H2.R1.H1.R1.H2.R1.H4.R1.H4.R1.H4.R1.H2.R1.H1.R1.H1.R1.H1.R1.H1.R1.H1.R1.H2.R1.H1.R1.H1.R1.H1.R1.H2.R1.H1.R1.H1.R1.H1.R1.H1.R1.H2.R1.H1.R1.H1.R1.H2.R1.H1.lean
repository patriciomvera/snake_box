import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2080911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 6912532487) (lf 56630687948871) (lf 62129789829200)) (node (lf 2751668233) (lf 11611185293) (lf 6510223439) (lf 140754267586798)) (node (lf 46732801122323) (lf 3959857203) (lf 549490837693284378) (lf 3309873)) (node (lf 86322065875085) (lf 106115557073053) (lf 60480052314150) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 876628) (lf 4630585349) (lf 4630585349)) (lf 26391030841352) (lf 5369266184) (lf 9445818464107210014896)) (node (lf 86321394720901) (lf 16040468655) (lf 132506252353741) (lf 3260675)) (node (lf 702645114753925252) (lf 9002857885867424759972) (lf 1576312652513886286) (lf 3293511)) (node (lf 10335993998) (lf 1564847) (lf 128108541542568) (lf 12886179904))) (node (node (node (lf 1105927) (lf 15772450916) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 1679437) (lf 2007219)) (node (lf 113811198713999) (lf 26941055115281) (lf 12470404365078758055954) (lf 3211543)) (node (lf 118207768879239) (lf 105565532881064) (lf 140752589652176) (lf 3342687)) (node (lf 29140078370853) (lf 141300197695665) (lf 7584194637) (lf 15033172003))) (node (node (lf 13356032135) (lf 1532079) (lf 8707854109071898083468) (lf 2056315)) (node (lf 936845489248256140) (lf 132504104607919) (lf 119311441748167) (lf 3260709)) (node (lf 119309428007049) (lf 16845856923) (lf 130307497681061) (lf 83572547584016)) (node (lf 125905424130181) (lf 5704818693) (lf 13503521126143666798638) (lf 131952670539816)))) (node (node (node (node (lf 286739) (lf 1597524) (lf 286739) (lf 286739)) (lf 127004935774343) (lf 127008023109831) (lf 141303419363565)) (node (lf 92919001325703) (lf 15906218125) (lf 6510223437) (lf 140753999085758)) (node (lf 46732801122309) (lf 12550840499) (lf 16846119067) (lf 3277117)) (node (lf 121508719730843) (lf 864795044787617948) (lf 131407143526599) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 876635) (lf 9445818463007429755056)) (node (lf 95118293049477) (lf 12819226767) (lf 1080987069898670284) (lf 3350935)) (node (lf 1677910035) (lf 9002857885867424645268) (lf 53332689952801) (lf 3244363)) (node (lf 35736342700049) (lf 35738356162593) (lf 893035) (lf 15033663584))) (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 7315496973) (lf 2023603)) (node (lf 927837190414786694) (lf 62125695672337) (lf 5704925252) (lf 3326231)) (node (lf 1253401) (lf 1531963) (lf 13060772241828668530722) (lf 3178861)) (node (lf 55528088969221) (lf 1153027620231151792) (lf 110016382146554406048989228) (lf 1925155))) (node (node (lf 1140924423) (lf 1417261) (lf 7449747535) (lf 2056411)) (node (lf 1543675923) (lf 132503030833321) (lf 972895731106496662) (lf 3211559)) (node (lf 972878684850667656) (lf 4362575931) (lf 9003074085041039229092) (lf 98965710602256)) (node (lf 125906229436549) (lf 11953940565911115702276) (lf 132507192058031) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 126455515504774) (lf 1035941177349128326) (lf 132507192074417)) (node (lf 92919001391241) (lf 4228259887) (lf 7584096337) (lf 17248821441)) (node (lf 10182981059645083369476) (lf 33538661720085) (lf 123160135155916) (lf 3277119)) (node (lf 990895282651873428) (lf 4362592303) (lf 9076843046387410583718) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 1794253) (lf 811091)) (node (lf 918828891648401540) (lf 1450033) (lf 1080987069898653840) (lf 3211535)) (node (lf 5838675991) (lf 4161159206) (lf 6510215200) (lf 3178833)) (node (lf 1297071879269580816) (lf 292768064666468384) (lf 1941739) (lf 1925276))) (node (node (lf 10134560903) (lf 385059) (lf 15906513101) (lf 1859795)) (node (lf 44533509529617) (lf 62126769446929) (lf 1761367) (lf 3178785)) (node (lf 18143619751945) (lf 8254890043) (lf 59930162520133) (lf 3162479)) (node (lf 88255274414894044227608610) (lf 1630403) (lf 130307497500845) (lf 13087604776))) (node (node (lf 13745036271621) (lf 4094009381) (lf 14027448519) (lf 999532)) (node (lf 5570224147) (lf 106114751733905) (lf 1108003719927611542) (lf 3195179)) (node (lf 10537361555) (lf 4362575917) (lf 9003074085041038983332) (lf 117657408552976)) (node (lf 1368103) (lf 125357547602052) (lf 16040911023) (lf 12080472116)))) (node (node (node (node (lf 106662426886276) (lf 14362001492) (lf 106662426886276) (lf 106662426886276)) (lf 26940786663433) (lf 5436383241) (lf 141303419347153)) (node (lf 1155085) (lf 7449600047) (lf 101553901350691461298487312) (lf 3187075)) (node (lf 86321931657349) (lf 32988905898004) (lf 123160135041180) (lf 3178821)) (node (lf 12819062935) (lf 12953575599) (lf 128108608659625) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 101716705222793) (lf 1925327) (lf 2023669)) (node (lf 96216999387271) (lf 35737416622097) (lf 5704933395) (lf 3277077)) (node (lf 10268893331) (lf 106115288703145) (lf 141302345441489) (lf 3244383)) (node (lf 319523) (lf 141300197744825) (lf 1941613) (lf 12885426211))) (node (node (lf 11208351879) (lf 10994736881380318609442) (lf 13758931085) (lf 16443547829)) (node (lf 114908697059465) (lf 106114751783081) (lf 51682885648454) (lf 3326241)) (node (lf 17593863929864) (lf 12819341499) (lf 59380406698052) (lf 3342703)) (node (lf 95119098552453) (lf 5704884293) (lf 1957999) (lf 125355600674856))) (node (node (lf 2751537157) (lf 11879686309) (lf 13893165199) (lf 884796)) (node (lf 7748434236364146507923) (lf 8855301943827497320616) (lf 15034163352) (lf 3326251)) (node (lf 120407060603027) (lf 106115557187741) (lf 61029808136231) (lf 9664552976)) (node (lf 6912548903) (lf 5302181895) (lf 62129856946257) (lf 12885590080))))) (node (node (node (node (node (lf 155653) (lf 12885778496) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 56630151012359) (lf 62129789829168)) (node (lf 79790579942186610048679940) (lf 15906218149) (lf 7583965263) (lf 1153058960071049406)) (node (lf 29138736029701) (lf 3557187603) (lf 14832853203) (lf 3326257)) (node (lf 103914386186389) (lf 103915996946589) (lf 131407277777095) (lf 92369177608216))) (node (node (node (lf 1409392645) (lf 1925204) (lf 1409392645) (lf 1409392645)) (lf 26391030824968) (lf 647245) (lf 8892402629997261095088)) (node (lf 95117487743109) (lf 12819226791) (lf 123709085556881) (lf 3293443)) (node (lf 810731505810817156) (lf 9002857885867424759956) (lf 1576312652513853518) (lf 3342663)) (node (lf 12751945878) (lf 1581121) (lf 131957033582760) (lf 1597596))) (node (node (node (lf 1543577607) (lf 131956697071716) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123428) (lf 5436448837) (lf 2056439)) (node (lf 11745222791) (lf 62125695672361) (lf 14698602707) (lf 3227927)) (node (lf 14429642899) (lf 105565532881048) (lf 140752589619408) (lf 3228003)) (node (lf 55528357437477) (lf 869299194305118384) (lf 7584194605) (lf 15301640227))) (node (node (lf 7305658333200028598407) (lf 1925295) (lf 1695823) (lf 1007707)) (node (lf 936845489248256136) (lf 132503030849681) (lf 119311441748119) (lf 3309861)) (node (lf 828746454143238280) (lf 9224227824150620029082) (lf 130307766132901) (lf 10470162448)) (node (lf 99517413499013) (lf 6778560517) (lf 13503516619794991923246) (lf 105565196386356)))) (node (node (node (node (lf 1161947396767268868) (lf 14362894422) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005338427527) (lf 118211393151111) (lf 132507192107185)) (node (lf 84122371432581) (lf 8707709976289488437388) (lf 7583965261) (lf 137455464202430)) (node (lf 10182836929063844724740) (lf 12148170899) (lf 1126020867820241050) (lf 3309885)) (node (lf 121508719730829) (lf 864795044384964764) (lf 131407143297191) (lf 10201235480))) (node (node (node (lf 2508919334607006007301) (lf 126458199326806) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128105521160359) (lf 1486246157188972620) (lf 1007715)) (node (lf 112710479093893) (lf 16040583343) (lf 1008921229322190992) (lf 3211529)) (node (lf 47830433718291) (lf 4228276247) (lf 6510329936) (lf 3260747)) (node (lf 53328528744465) (lf 35738221944865) (lf 909419) (lf 15302099044))) (node (node (node (lf 4764917767) (lf 16107044971) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034107016) (lf 486432745389064204) (lf 2056419)) (node (lf 1187857) (lf 35737416572945) (lf 5704925204) (lf 3195163)) (node (lf 18143619768341) (lf 4228358203) (lf 15504023779) (lf 3244397)) (node (lf 55528894341157) (lf 1153027620231119024) (lf 132507057823949) (lf 16107044899))) (node (node (lf 22541666164743) (lf 3288703013) (lf 6375989319) (lf 2056379)) (node (lf 1812111379) (lf 106114751766673) (lf 1108004270019068054) (lf 3227943)) (node (lf 972878684850651272) (lf 4094124085) (lf 8707908163813707907236) (lf 105562780467216)) (node (lf 810742502202318980) (lf 125907840311429) (lf 16175194319) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 1597547) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 5436399685) (lf 141303419363537)) (node (lf 684626317392527492) (lf 7449485359) (lf 6510223377) (lf 141303419248833)) (node (lf 86321931657363) (lf 32988906012708) (lf 123160135155868) (lf 3309887)) (node (lf 990895282651873420) (lf 1432179870104240174) (lf 9076870068535266164902) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 128104984289445) (lf 1925325) (lf 811059)) (node (lf 918828892453707908) (lf 35737416622121) (lf 1728595) (lf 3178773)) (node (lf 5838659603) (lf 4161159190) (lf 123709890961617) (lf 3211601)) (node (lf 1297089471455625232) (lf 35738289045536) (lf 1958123) (lf 16107405424))) (node (node (lf 11208302727) (lf 483375) (lf 14027432077) (lf 1859763)) (node (lf 2951695233922430500872) (lf 91880723694654925561987088) (lf 52232641470487) (lf 3211553)) (node (lf 17593863946260) (lf 4228341811) (lf 59930162520101) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 1080994218402152620) (lf 11274977320))) (node (node (lf 22541129293829) (lf 3020201997) (lf 16040730831) (lf 8188166204)) (node (lf 10134659219) (lf 132504104607913) (lf 123709622509721) (lf 3244331)) (node (lf 12550643867) (lf 4094074925) (lf 1892455) (lf 123154966773776)) (node (lf 3154452519) (lf 1630279) (lf 16040714415) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 15033172052) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 5369282628) (lf 141303419314385)) (node (lf 1206988890464952324) (lf 11879702695) (lf 132506252353743) (lf 3195139)) (node (lf 99516339658901) (lf 101716973740197) (lf 53332690034775) (lf 3293509)) (node (lf 12819062927) (lf 12953575599) (lf 132506789404841) (lf 1277987))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 128105521225897) (lf 1794243) (lf 2056437)) (node (lf 113809185431687) (lf 62126769446959) (lf 6107619411) (lf 3293461)) (node (lf 118207768879251) (lf 106115288703129) (lf 1153045214430691536) (lf 3277151)) (node (lf 417827) (lf 141300197744817) (lf 7584194661) (lf 1597475))) (node (node (lf 13355835527) (lf 1433773) (lf 15906611405) (lf 2023655)) (node (lf 114910844559501) (lf 97318524493969) (lf 51682885648406) (lf 3178789)) (node (lf 119309428007063) (lf 12685107355) (lf 59380406698020) (lf 3252619)) (node (lf 125905692598437) (lf 6778626117) (lf 62129856897103) (lf 126455112319016))) (node (node (lf 22541666230281) (lf 12685025453) (lf 16040714383) (lf 17249034479)) (node (lf 1220629) (lf 8855234388183685070992) (lf 1794139) (lf 3178801)) (node (lf 120409073885339) (lf 103916399665309) (lf 60480052543558) (lf 15771762704)) (node (lf 56627600613383) (lf 6912925767) (lf 62129856946225) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 56630687883271) (lf 62129789599792)) (node (lf 84122371432583) (lf 12684992653) (lf 62128917192783) (lf 140754267586750)) (node (lf 46730922074117) (lf 483379) (lf 16846135515) (lf 3178813)) (node (lf 121506572230805) (lf 864795044787683500) (lf 131407277777063) (lf 98966247473176))) (node (node (node (lf 2483200005) (lf 16107044948) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 745549) (lf 9445818464107209818288)) (node (lf 95118293082253) (lf 11745419407) (lf 132505178579089) (lf 3318163)) (node (lf 810733704834072708) (lf 9002839869819446395028) (lf 1576312102422495310) (lf 3162443)) (node (lf 12751945870) (lf 35738356260913) (lf 131957033566376) (lf 1278036))) (node (node (node (lf 2617319431) (lf 15435915366) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 7315529805) (lf 2023651)) (node (lf 13892706439) (lf 35737416605713) (lf 14430134419) (lf 3277079)) (node (lf 14429642887) (lf 101716906541208) (lf 1859683) (lf 3309923)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 7315693645) (lf 15435874339))) (node (node (lf 1122313) (lf 1925307) (lf 5436465223) (lf 1007675)) (node (lf 936845489248239752) (lf 106114751766697) (lf 135804250415303) (lf 3326245)) (node (lf 972861642219094152) (lf 1548349) (lf 128108474179749) (lf 9663963152)) (node (lf 125906229502117) (lf 55531042086981) (lf 16175194343) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 95668787273862) (lf 127008023044231) (lf 141303419363561)) (node (lf 92918464454789) (lf 1433647) (lf 62128917192781) (lf 17248952545)) (node (lf 10182981044251920580612) (lf 12550824083) (lf 123709890977949) (lf 3211583)) (node (lf 846763051944411276) (lf 1564735) (lf 9076870068535266394310) (lf 117657945423896))) (node (node (node (lf 9463472261) (lf 14362173526) (lf 9463472261) (lf 9463472261)) (lf 128104447402121) (lf 1695949) (lf 1007699)) (node (lf 112711552966797) (lf 16040452239) (lf 1080978823360118928) (lf 3178765)) (node (lf 1677910023) (lf 3422871575) (lf 6510329888) (lf 3293515)) (node (lf 53330676293657) (lf 35738289143856) (lf 876643) (lf 15436316774))) (node (node (node (lf 4765048839) (lf 16108052592) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 14027432133) (lf 2056403)) (node (lf 44532435656713) (lf 62126769446953) (lf 46734747664404) (lf 3277083)) (node (lf 13745439023113) (lf 4094124083) (lf 1053968771944571074) (lf 3309933)) (node (lf 55528894275589) (lf 1153027620096901296) (lf 132507057823917) (lf 98967321215016))) (node (node (lf 1677795335) (lf 4094042157) (lf 7449731143) (lf 16846119099)) (node (lf 3422724115) (lf 132504104607917) (lf 9076770979996205891734) (lf 3309863)) (node (lf 155035032051730) (lf 35738221977645) (lf 9003056068993060733092) (lf 13087408144)) (node (lf 1026915284316102788) (lf 125358017388738) (lf 16175194287) (lf 125356405981236)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 4765294601) (lf 141303419363505)) (node (lf 756683911430455428) (lf 4228243495) (lf 7583965201) (lf 141303352131776)) (node (lf 99516071190675) (lf 32988906012692) (lf 1008927827197264028) (lf 3326271)) (node (lf 990895282651824268) (lf 12953575611) (lf 9076870067985174806694) (lf 10201423896))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 128105521160357) (lf 1695939) (lf 679987)) (node (lf 1216014783430647814) (lf 26941189333009) (lf 5839167571) (lf 3195157)) (node (lf 5838659591) (lf 3355754518) (lf 141302345474265) (lf 3162451)) (node (lf 1297089473536073744) (lf 35738154827808) (lf 1925347) (lf 11274616867))) (node (node (lf 13355786375) (lf 483363) (lf 14832738501) (lf 1728691)) (node (lf 2951695242168969035784) (lf 91882494582086001678942224) (lf 47834326425623) (lf 3244321)) (node (lf 13745371906056) (lf 8254906427) (lf 55531981545509) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 1080994218401956012) (lf 117659019165736))) (node (node (lf 22541666164741) (lf 7315234853) (lf 14027448463) (lf 999484)) (node (lf 10403094675) (lf 132503030800529) (lf 15034163414) (lf 3260715)) (node (lf 14698127515) (lf 11658630518499585720364) (lf 61029808365639) (lf 125353990062096)) (node (lf 25841275035655) (lf 5839118407) (lf 8855513644349823500462) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 15301640276) (lf 1409359877) (lf 1409359877)) (lf 26391030841380) (lf 4698177544) (lf 141303419314353)) (node (lf 1207006484530069517) (lf 12819243183) (lf 123709085573265) (lf 3227907)) (node (lf 99516071190661) (lf 103915996881045) (lf 53332690001999) (lf 3162439)) (node (lf 12819030159) (lf 1581247) (lf 132506789388457) (lf 11275567144))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 1925339) (lf 2007267)) (node (lf 11745239183) (lf 62125695688721) (lf 5839151123) (lf 3326229)) (node (lf 10268893319) (lf 101716973658265) (lf 123709823844560) (lf 3293535)) (node (lf 811043) (lf 141300197728441) (lf 62129722662989) (lf 688163))) (node (node (lf 11208417415) (lf 1532077) (lf 14832738445) (lf 2023639)) (node (lf 792713258540826760) (lf 132503030849705) (lf 47834259308566) (lf 3195173)) (node (lf 119307280490633) (lf 12819325083) (lf 55531914428452) (lf 3187075)) (node (lf 99517145063557) (lf 5167947781) (lf 62129856897071) (lf 11275165736))) (node (node (lf 1677860873) (lf 15906250925) (lf 1071971074416623758) (lf 17249034431)) (node (lf 29138736029715) (lf 1466419) (lf 6376087635) (lf 3211569)) (node (lf 14698111123) (lf 106115557138605) (lf 60480052543526) (lf 131951059927056)) (node (lf 3154436103) (lf 5839052807) (lf 62129856716849) (lf 123158187999296))))) (node (node (node (node (node (lf 286727) (lf 131954281152576) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 12027736550504854511622) (lf 62129655382064)) (node (lf 92918464454791) (lf 15906349229) (lf 53331750412305) (lf 140754267521214)) (node (lf 46732801155093) (lf 417811) (lf 14832853147) (lf 3244349)) (node (lf 121506572230797) (lf 864795044787683484) (lf 135805324288199) (lf 105563317338136))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 745551) (lf 9445818464106941382832)) (node (lf 112710479126669) (lf 16040452263) (lf 132506252353681) (lf 3326211)) (node (lf 1237015) (lf 9002857884217955877012) (lf 1843297) (lf 3195211)) (node (lf 12751913102) (lf 35738356260897) (lf 1925227) (lf 14362574934))) (node (node (node (lf 4764803079) (lf 15772467302) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 7315497029) (lf 2023635)) (node (lf 13892968591) (lf 62126769446957) (lf 14698569875) (lf 3293463)) (node (lf 963853893275631750) (lf 105565532782744) (lf 6913040483) (lf 3342691)) (node (lf 55528894308389) (lf 1153027620231151800) (lf 7315693613) (lf 876579))) (node (node (lf 13745036271623) (lf 128655344124076) (lf 6376005711) (lf 8255135803)) (node (lf 1204243) (lf 97318390276241) (lf 1108004270019068102) (lf 3162407)) (node (lf 972878684850667668) (lf 35738222026805) (lf 9003074085041039229124) (lf 92368640737296)) (node (lf 125905692565637) (lf 55531042021381) (lf 132507192058063) (lf 12080283700)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 963883583311200390) (lf 132507192074449)) (node (lf 92919001325701) (lf 3288719399) (lf 53331750395921) (lf 17248952513)) (node (lf 10182981059645284720658) (lf 1482805) (lf 123709890863261) (lf 3244351)) (node (lf 990878240020267148) (lf 4362592315) (lf 9076870068535266394278) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 15772336214) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 1679555) (lf 1007667)) (node (lf 774704907479523460) (lf 8781505959783715618958) (lf 1080987069898670224) (lf 3195149)) (node (lf 47830433718279) (lf 4228177943) (lf 53332622835744) (lf 3342667)) (node (lf 53330676293649) (lf 35738289143840) (lf 1007723) (lf 1278059))) (node (node (lf 9597689991) (lf 483373) (lf 14832771277) (lf 2056371)) (node (lf 44533509398537) (lf 62125695639569) (lf 5704810516) (lf 3293467)) (node (lf 18143619768329) (lf 4094124059) (lf 1876069) (lf 3342701)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 132507057627309) (lf 105564391079976))) (node (node (lf 2751537159) (lf 7315267629) (lf 7449862223) (lf 8255283261)) (node (lf 5570207763) (lf 132503030833297) (lf 1108004270018969750) (lf 3162411)) (node (lf 155037179535378) (lf 4362575925) (lf 9003074083391570215076) (lf 9664364560)) (node (lf 1026919682631049348) (lf 112163408068740) (lf 16040911055) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 5436399625) (lf 141303419347177)) (node (lf 756688309476966532) (lf 7449468967) (lf 62128917192721) (lf 3162371)) (node (lf 99516339626131) (lf 29140413874196) (lf 121510666272924) (lf 3350935)) (node (lf 10403111055) (lf 12953575611) (lf 132506789404901) (lf 15771828248))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 1794255) (lf 67076786634802)) (node (lf 9731956871) (lf 62125695688745) (lf 6107603027) (lf 3227925)) (node (lf 10256777027746147745798) (lf 4161060886) (lf 141302345474257) (lf 3211615)) (node (lf 303139) (lf 141300197744829) (lf 2056427) (lf 12080021539))) (node (node (lf 10134610055) (lf 876603) (lf 15906480325) (lf 9224480056518695862450)) (node (lf 114908697059469) (lf 91882494649641645491191824) (lf 52232641372183) (lf 3293473)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 59930162274341) (lf 3285391)) (node (lf 99517413531813) (lf 1613893) (lf 1067481769849749676) (lf 123156577386536))) (node (node (lf 1677795333) (lf 7315365933) (lf 16040714439) (lf 8188166204)) (node (lf 10403111059) (lf 132504104607889) (lf 14564376728) (lf 3309867)) (node (lf 102814874558611) (lf 106115557187765) (lf 56631493189671) (lf 126453501706256)) (node (lf 2751782919) (lf 6912860231) (lf 1974385) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15435874388) (lf 2483101701) (lf 2483101701)) (lf 22542538801160) (lf 5369282568) (lf 9445818464107210014928)) (node (lf 1207006484530044932) (lf 11879702671) (lf 132505178595473) (lf 3252619)) (node (lf 99516339626117) (lf 6936804533563976614036) (lf 12913153249393756520526) (lf 3211591)) (node (lf 104463940632718) (lf 1564859) (lf 131957033582820) (lf 12080873524))) (node (node (node (lf 7231862348606289805445) (lf 15301697636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160329) (lf 1053962173398220994) (lf 2007251)) (node (lf 13892722831) (lf 35737416605737) (lf 6107586579) (lf 3162391)) (node (lf 14429659287) (lf 106115288604825) (lf 140752589652184) (lf 3318163)) (node (lf 1351717) (lf 141300197728433) (lf 62129722662957) (lf 14362001443))) (node (node (lf 13355901063) (lf 1925293) (lf 15906480269) (lf 16577781975)) (node (lf 936828446616682632) (lf 106114751783057) (lf 51682885550102) (lf 3227941)) (node (lf 119309428007061) (lf 12550824091) (lf 59380406452260) (lf 3219847)) (node (lf 125906229469349) (lf 6778691653) (lf 62129856700463) (lf 15771959336))) (node (node (lf 2751602697) (lf 12684992677) (lf 1712209) (lf 17248936127)) (node (lf 46730922074131) (lf 434227) (lf 8255168603) (lf 3244337)) (node (lf 981886983818403986) (lf 106115557138589) (lf 56631426072614) (lf 10470227992)) (node (lf 6912598055) (lf 6912794631) (lf 62129722499121) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1362427c3fb09b1 0xca2428c4010a3a 0xe0c18fc31f0c82 0xc7a194c11f03c6) (w 0x136a429c11f03ba 0x18b42644855896a 0xe6c13348578ce2 0x11640584397872e)) (q (w 0x216e083831490b3 0xcec191485d85fe 0x1974273485f86fe 0x15fc319833490c3) (w 0x21961fd84de90c7 0x219e03580750015 0x15ae2b5863d0ae1 0x54a2b8c2ad0191))) (q (q (w 0x193434048698262 0x18d426d486b8c8e 0x21be17f833290db 0x13aa438c4b50995) (w 0x21d609f88738cba 0x21de0b881170319 0x21e609c813d0031 0x13a6274864709dd)) (q (w 0x1f3a277c2a30421 0x15ea323c33d0676 0x17b4157487b8a8e 0x21fe3af872690fb) (w 0x99a440c6910a7d 0xe7434248838742 0x221e318855c910b 0x191c3c183390f0d)))) (q (q (q (w 0x77c42082669113 0x814133488b83ae 0x1b2e3af86ca911b 0x4da447c6490645) (w 0xb9413348918d82 0x225617f83169127 0x1f32352c6a50d8d 0x1b1e32387e3067e)) (q (w 0x10ac37b873f0e59 0xc2c191489784b2 0x226e17983c49133 0x1be244ec39d0795) (w 0x69a37cc2590d52 0x18cc2ae489f873a 0x1f5419e87e89143 0x1c3c3ad86c29147))) (q (q (w 0x1e9408d87e68d87 0x1b2635486c88e1f 0x1332452c27904cd 0x1bdc12c48a78c6a) (w 0x131c0bc850a8def 0xb940eb824a82f3 0x4fc4058878898f 0x21e640488789153)) (q (w 0xf0a455c5bb0cf1 0xed2456c2a30536 0x4640b548af85a2 0x22ce33686569163) (w 0x1d4a45ac6350629 0x1d8245bc42b10fe 0x1d6c34e48b980fe 0x22f600586f31177))))) (q (q (q (q (w 0x159c2b682830ba9 0x2c45d8728917f 0xbfc18948bb8856 0x230e315855a9183) (w 0x1a9a462c2ff0661 0x18c42ac46a78d52 0x159a463c4c90d53 0x45c44c48c987ae)) (q (w 0x232e0e3821c9133 0x3ae26580eb02d9 0x15720b6c6310999 0xf7c3ff48cd838e) (w 0x23461b283c8919f 0x14c2469c4b509b1 0x173c21f48d58922 0xf44313862108e2))) (q (q (w 0x189c13e861e91af 0x236e30f85d711b3 0xed246ec66b04cd 0x170c33948df86de) (w 0xf2c1c0839691c3 0xf7c26448e3879a 0x239e2dc867091cb 0x23a634f869d0015)) (q (w 0x19d2475c1730345 0x1ec0ab48ed86ca 0x22ce26188b291df 0x1fb2478c0810839) (w 0xdbc33a48f387be 0x23de093815291eb 0x133a47cc4470ce1 0x81c13348fb81f6)))) (q (q (q (w 0x23fe248841e91fb 0x5cc0c949018102 0x241608388949207 0xc5245ec8bd04b1) (w 0xdbc08389078c5e 0x1f3c3e6890991ea 0x23d41b789069217 0x2436248841a920f)) (q (w 0xcc2379c6f304b1 0x18b4338490f8c66 0x18ac2ac49118996 0x1ca6394842a9227) (w 0x99a48ac37704cd 0x1e8448bc38306f6 0x18b433a4919900a 0x106a48ec4c91237))) (q (q (w 0x5d4285491f87be 0x17442b449218cd2 0x249601880969247 0x1e7a493c107062d) (w 0x2941454929820e 0x24b617e83269257 0x24be040807d0ecd 0x1a7634f869d10cd)) (q (w 0x2a34fc1ad0f41 0x68a34bc6990d2e 0xd941e1469982e2 0x24c609884dc90cf) (w 0x249a46ec5b711b9 0x1dc2499c1b70376 0x4b40ab493580f6 0x24e61c68336926f)))))) (q (q (q (q (q (w 0x55a49dc2ff0669 0x18d419a493d80ca 0x40c0ac493f89ba 0x250e0e3821e9283) (w 0x19d24a2c0a501c1 0x252618a89478c5e 0x1a2a4a5c2ef01c1 0x2374133894d873e)) (q (w 0x254604580de929f 0x6824a9c09101c5 0x19420f495581ea 0x256607d84ca92af) (w 0x195a4adc5bb0ce1 0x19ca1afc36106be 0x58a1b0c5c306e6 0x21fc39b495d80ca))) (q (q (w 0x254243fc5250856 0xd6c1c249518142 0x2536335894c86b7 0xed24afc2a50191) (w 0xdf448a49618596 0x254e17a8952922b 0xe1e1c3825d0715 0x18821c5c4710a79)) (q (w 0x8824b1c62708a2 0x18c42bd49658102 0x24524b4c4dd12cf 0x25ae1e583c705be) (w 0x38a4b6c495083d 0x2940ca496f817a 0x25ce2f8826692e3 0x13324bac4c309cd)))) (q (q (q (w 0xc7a4bbc3df110e 0x18a24bcc3cd04f2 0x99a4bdc6250b0a 0x15ba4bec3790702) (w 0x233c266497f87ae 0x260e0df831e9303 0xf2a4c2c6310afd 0x18ac2bd498785c2)) (q (w 0xf3417683969313 0x126c2a1498b878e 0x263e2dd8672931b 0x59a4c8c3f30b29) (w 0x10824c9c169005e 0x265e03f8995892a 0xe5c48a82eb0799 0x13724b5c96b0736))) (q (q (w 0x5cc1b14999930a 0xbc018831e9337 0x267e2c5868a933b 0x8324d0c0fb1305) (w 0x13724d1c2a300ba 0xa7445249a587f6 0x269e02a8590914b 0x168a4d4c0c3034d)) (q (w 0x194c19049ab8b2a 0x194c19249ad8c7a 0xa8434149af8c7a 0x1a9e353800a9363) (w 0x10824d9c65b0b1d 0x125430349b580fe 0x26e61fd8580936f 0x38a4ddc0bd034d))))) (q (q (q (q (w 0x7a419249bd816e 0x151c2be49bf8cb2 0x260e1b289829383 0x1df24e1c5d90d15) (w 0x3924e2c2cd0596 0x151c2bf49c7894e 0x1a0a4e5c3fb1393 0xb3c41249cd91ba)) (q (w 0xe5c1e549cf8ede 0x4c006812093a3 0x274e15088dc8243 0x201a4eac54b0b19) (w 0x23724ebc76b059e 0x276634486850bda 0x19a42ca8811087d 0x276e34085b70c96))) (q (q (w 0xccc4eec38d0d09 0x27624efc62f0cc2 0x196c2f2894d1106 0xdf417683cc9107) (w 0x99c1cf868493c3 0x190c34449e391ba 0x11ec2b846878d0e 0x1a2601b88588ae3)) (q (w 0x17d242cc05912bd 0xf4420845f58b66 0x15361ea854c8823 0xfb2207c3d1081d) (w 0xf3c1f743ed879e 0xfc61e783f087df 0x174a2eac5b10ba9 0x16c42eb45d38b62)))) (q (q (q (w 0x217e08d885e8baf 0x80a2e4c5a90b91 0x6dc0e742038372 0x17862d585e0839f) (w 0x15222f1c5ab0bc5 0x6dc0e945498b5a 0x7560db81d483a7 0x131a0e8c1b703a1)) (q (w 0x97c46b44c78672 0x1a8e351800a91af 0x2a34dc69b0015 0x1bbc12c400b8d42) (w 0x1bbe37882588d43 0x10aa12cc6f504b1 0x1c9c21546f18e4a 0x1c96395842a8deb))) (q (q (w 0x10aa393c72d0855 0x1cd4260442b8e5e 0x1cae3a185488983 0x1522396c7470a91) (w 0x1d7435f45498e8a 0x1b9e3ae86e68d7f 0x1d4238ec75d0e39 0x1d74350472f8eba)) (q (w 0x1bc63ae86f08d43 0x1aba260c75d0981 0x1d7c35a46af8ebe 0x1b763af86dc8d6b) (w 0x1bba34dc75f0d35 0x1d7c37a46ef8ebe 0x1ade3ad86b68deb 0x1baa36fc75b0dbd))))))) (q (q (q (q (q (q (w 0x1d6c39546eb8eb6 0x1b863ab86e08e57 0x962005c7570015 0x1d5c39242598eae) (w 0x1aee39f86ba8e4b 0x1b5a367c73f0d9d 0x1cfc38d46d78e7e 0x1c8639f87208e37)) (q (w 0x1a8a39ac73f0e79 0x1cfc39346a38e7e 0x1c5638b87148e4f 0x1af2372c7170dc9) (w 0x1c5c36c46bd8e2e 0x1c0e38b87028db3 0x6238bc8150031 0xf4c00c4435886a))) (q (q (w 0xf3e1e7801887a7 0x6239ec7bb0031 0xf4400c473f9026 0xf561ea801887a3) (w 0x62217c42f0031 0x1f4400c443b8876 0x1d1640780188e87 0x623a3c8090031)) (q (w 0x205c00c47518fee 0x1d6e40580188eaf 0x623aec8110031 0x203400c475f8f12) (w 0x1eee3f280188f13 0x623b6c76d0031 0x5c21f40198f46 0x46008843e802f)))) (q (q (q (w 0x1cb200ac015087d 0x6f42a4443f837a 0x1cae0de872a8a93 0x1cb633c85b90add) (w 0x1e8e0e388a10625 0xc0e18183011179 0x1f462e584a10c3d 0x1f960ef830b0649)) (q (w 0x1fde16885bb136d 0x16a41378447112d 0xeca404c55b0aba 0x126c29d480b85a2) (w 0x203603d82228a77 0x203e343827b13a5 0xe741e583c70d0a 0xb3c40648118cba))) (q (q (w 0x204e0e38312901b 0xcca40ac98f0c5e 0x6b446a481785fa 0x257e01c83209143) (w 0x274e2ad862b0ce1 0x22ee25c84b71175 0x15724f2c4910841 0x3ec318831f037e)) (q (w 0xc524f3c4cf0992 0x7c410e49e9914e 0xbac16f826693d7 0x27be09488e893db) (w 0x10aa4f8c1f90af9 0x5524f9c485091a 0xcda4fac221065e 0x27024fbc1550432))))) (q (q (q (q (w 0xc244cd49f983f2 0x55c197822093f7 0x27fe18288bc93fb 0xed2500c39d0791) (w 0x16ac3014a03859a 0x6dc10e4a058b52 0x3fc45e4a078372 0x27d40e181c903ee)) (q (w 0x3e24fac2230442 0x5c418584c50286 0x1041ea4a09822e 0x28450487449417) (w 0x283e0a58332941b 0x205c1934a118996 0x1a9a40bc0fb0296 0x55c08280ff025a))) (q (q (w 0x3fc0a94a1382b2 0x1ac3534a158252 0x284e50a8a1300ea 0x4a450bc3070665) (w 0x286e01484ce9433 0x181250ec38d0d0d 0xcca50fc68b0bb2 0x2dc0d34a218c6a)) (q (w 0x27f434e86f29447 0x7e42bf469d8722 0x5400b8750944b 0x155c3034a278022) (w 0x124421082231453 0x2840724a2b8102 0x28be09384ea945b 0x6dc19a814f043d)))) (q (q (q (w 0x1082518c1b90376 0xcd2519c08107be 0x7dc4ff4a3583ee 0x27dc19b8333020a) (w 0x29406e49f79432 0x180251bc0b713ff 0x180251cc5a90b56 0x4b44f74a3b88de)) (q (w 0x55251ec33513df 0x28f419583070222 0xcae35b821f0392 0x156251ec08102ad) (w 0x16bc3394a3f8b76 0x1c141ba4a418b52 0xd44522c6a11487 0x16ec33c8671148f))) (q (q (w 0xd4437c89f29493 0x19e433885310cc6 0x29362dd89d29497 0x132a527c1b70f86) (w 0x18bc31683350296 0x29342dd82150ce2 0x41407f88e894a3 0xcd426586f303ee)) (q (w 0x294e317862d0cca 0x294c33a834b1489 0x116c14549f793ee 0x47c0ca81e3148b) (w 0x1d1450682670022 0x2fc05e817502e6 0x21040d381a3016e 0x49c4fb4a539412)))))) (q (q (q (q (q (w 0x1eac1ce8a53107e 0xac41878a510eea 0xb0c15b82cd059e 0x198c4f94a51949e) (w 0x17fc33885af14ab 0x293c5288a130a62 0xdfc45587aa949f 0xcc2527ca4f06ca)) (q (w 0x86c10a86f30656 0x274c31783510657 0xb0c15b86790ce2 0x20742dd88210f7a) (w 0x1994195855a94a3 0x2942195c62f0c56 0x2922527c30f149e 0x293c3ff87b91006))) (q (q (w 0xc3c16682b70586 0xd443788a429493 0x19c4242848d0cc6 0x16ec0e186070cf2) (w 0x372246ca05149a 0x63419381970062 0x5143a28a0d023e 0x27b431d864f14a6)) (q (w 0x2824420894d0d16 0x28361ce865d06fe 0xd2c1c982590e21 0x29462488604949f) (w 0x1dd43d58a0d0bb2 0xe8c18781ab091a 0x1ffa506ca4911aa 0x292a52bc1ad091a)))) (q (q (q (w 0x180c1d98a4b8532 0x29342dd848d0386 0x285434e448d940a 0xed41d9836906e2) (w 0xc3c52b848d0ffe 0x292a246ca05140e 0xed41d9860306e2 0x20743fc85bb035a)) (q (w 0x281c5028a0d091a 0x16bc523448d9492 0x19c234ec6790ce2 0x198c43f4a0d8b5e) (w 0xc1431b4a478cea 0x292e33286749493 0x295e0ea86a30dc5 0x1a7252cc65d0d15))) (q (q (w 0xc3c16682b70586 0x28ac41485bb0f7e 0x882246c48d1052 0x18b45084a2b83e6) (w 0xd1c18f4a118c5e 0x55c024821e94b7 0x1a3c5004a5d80d6 0x298625b88e494bf)) (q (w 0x1bea531c3df118d 0x297a532c2d70d42 0x1bc43984a6786fe 0x1a5c35981108e63) (w 0x29ae16587f894d3 0x1a6a496c1bf1259 0x18cc2bf4a6d87c6 0xa44147833694df))))) (q (q (q (q (w 0xb5a4fbc9f714e3 0x1a6c10f86fd051e 0x4b426783e70aae 0x27dc0a7814b0252) (w 0xa4434e49f784de 0x19e4338826d1422 0x28442d489f69423 0x6ac0d6830f1462)) (q (w 0x284632e84f093ef 0x52c096802b11d1 0x2742a88553029e 0xd3435786370666) (w 0x299450c86fd0dfe 0x154e1378a4f05ae 0x4b400581c9043d 0x286419b8709029e))) (q (q (w 0x94c148828f06ea 0x291c33184fd0aa6 0x28c413785c510fe 0x1c2614883308d5f) (w 0x9b4317832b042a 0xcae33c867113a6 0x154c5278a190981 0x299437d86650cea)) (q (w 0x13062e2826f05ae 0x7241ba88e90e0d 0x4b4317821f0cea 0x286419b8331029e) (w 0x29ce1298291051e 0x9bc35784270982 0x2832195ca310656 0x27dc19544c18b52)))) (q (q (q (w 0x130418781ad0356 0x6e40db821e8657 0x27de13686788d5f 0x298443f4a0d8b8e) (w 0x119c53bc4c114eb 0xf944634a798a62 0x29e453ec5c514f7 0x2a0604086ae94ff)) (q (w 0x101a541c3691495 0x41f188f113f2 0x5640ab80e90222 0x1cbc088c5e10102) (w 0x1bf437d86b50e3a 0x14c42338a0d05ae 0x1c8c20388f08d6b 0x155c09689f90d4e))) (q (q (w 0x55c10f81290392 0x21fc33186710102 0x1c7629884670982 0x171422189130ce1) (w 0xa4c147871c950b 0x14c4542830f0d6a 0x44235aca810656 0x1be435d87210eb2)) (q (w 0x14c423384c10dee 0x1ad41598a811506 0x4461958a0d061e 0xd9435aca5f1049) (w 0x291a38ec6650cea 0x1c74350870506ea 0x1abc53584c1061e 0x44403d82cb056a)))))))) (q (q (q (q (q (q (q (w 0x14c42338a7f150a 0x2834158848d0656 0xcae25988728223 0x29ca38ec1bf14b5) (w 0x29b42ae4721941a 0x12fc198821503ee 0x154c37a8a4f0c62 0x199418284810cea)) (q (w 0xb5c34e8a650dfa 0x6b450684c10e42 0x14ac5188a850356 0x123418781110a5a) (w 0x12fe025857e8223 0x154e149828f1381 0x1c8603a810502b1 0x132c26783e51175))) (q (q (w 0x11ac237857a941b 0x29ae04081589463 0xcc225fc049097d 0xd541c94a6d871a) (w 0x29fe2f2862694e7 0x1a1a543c5470ab1 0x151c25f4a898bca 0x2a36040841e9517)) (q (w 0x107a547c9130ce5 0x3a45344a918902 0x2a5607d83269527 0x87a54bc06b126d) (w 0x75452e4a99804a 0x1bdc37986a30dbe 0x18dc25b852494bb 0xcc41a881f9087e)))) (q (q (q (w 0x1d041c78305075e 0x1c8450a8a1314ba 0x14b42988467103a 0xc3c0d682b3057e) (w 0x1d12509c7c3107e 0x28560088017002a 0x27da52ec5c90ce1 0x299c3d549f784de)) (q (w 0x4444218a130ffe 0x21ca088c48d0562 0x1a52509c64d09f2 0x299e342868b0bca) (w 0x2a6e0e480750445 0x2a4a4fec08113f9 0x8840ab81590092 0xc3c54d8081140e))) (q (q (w 0x282405b87469527 0x2a4e0888a92953b 0x56411180fb0e39 0x2a7e0df82228e3b) (w 0x1ad254eca9d01c5 0xdfc412876f05ee 0x49c27446b58f4a 0x84c0a4871c9543)) (q (w 0x289e4028a268e3b 0x2a8e2218445118d 0x49c552c3f309d1 0xf7c27c8157083a) (w 0x2a9e29381490102 0xcca554c6610d15 0x1c1c1ba8aab8696 0x19c433a88e904ee))))) (q (q (q (q (w 0x132c31a862d0972 0xc3c0358151029e 0x2abe54d87b9155b 0x2a6e54d81ad1559) (w 0x52c199834b13e9 0x1324267891d0c6a 0x13040f9869d0aae 0x27d611181c30442)) (q (w 0x16b42ac4a9b9536 0x2a9c5494aad8b52 0x1fe455789f49527 0x4440d687b9061e) (w 0x6ac35a49f59526 0x6b4246830f1536 0x44450389f51526 0x2fc24f80e08d6b))) (q (q (w 0x2a4e204847c93eb 0x2a6e05f849f0bce 0xed41b280810e39 0x1ad43ff8111035a) (w 0x110c22288568223 0x276417683c88e3b 0xdfc553c68f073a 0x1722557c65d0f56)) (q (w 0x210a3a6c7270e9a 0x123435a8111155e 0x1ad64d184f08223 0x22f2557c5b90c51) (w 0x198c33a4ab186e2 0x12c45d84c89567 0xf7c2408489083a 0x2040ab87211466)))) (q (q (q (w 0x20a441687bf1032 0xafc37b4ab58222 0x543ad4ab78566 0x2ae641780170022) (w 0xdfc55dc2f714bd 0x6ac3d387fb0ee2 0x4444188ab5035a 0x13e42754111891a)) (q (w 0x2ad6325868a891b 0x276255ec4b70991 0x273255fc68f072e 0x1a3c17682e1072e) (w 0x2b061ce8686939b 0x87a561c3e30839 0x11b42bf4ac583f2 0x2b1e0fc854713f2))) (q (q (w 0x13c2564c4670a59 0xf5c20e4acb898a 0x1a04325858c959b 0x2b461d089d8959f) (w 0x180a569c383122e 0x16ec3034ad58bc6 0x2b6623b868a95af 0x99a247c48f0a61)) (q (w 0x1a0256dc2ed05c2 0xc9256ec5b30b6e 0xfcc2784adf8c9e 0xd9448e4ae1824e) (w 0x231a4f3c9e715c7 0x19843384ae58b76 0x2ba61b883b495cf 0x832575c1750319)))))) (q (q (q (q (q (w 0x2bb62c8858d054e 0x19e22a6c5b50a99 0x257c1914aef86ca 0x6fc0fc821c92bf) (w 0x2bce15585f495e3 0x236a57ac4c507a5 0x29c0ca48db8bd6 0xb8c05e80e095ef)) (q (w 0x2bee05b80dc95f3 0x14ba57ec723080d 0x99a57fc41b08d6 0x195c184831b1256) (w 0x179433d89170a9a 0x73a18dc6230bda 0x156421583e30dca 0x19e4315866304e2))) (q (q (w 0x2bfa33dc67113a6 0x29d43e9492b8902 0x14b429884810912 0x29c41d94a758fba) (w 0x2dc050875c95ff 0x2c0650480e301ca 0xcd2581c7770f5a 0x55a582c1b90376)) (q (w 0x154c1d94b07882e 0xf6c2e285589613 0x1dbc08f8a9c9617 0xbf453c83270f4a) (w 0x13f4523863706ca 0x2a14260887f0cc6 0x151c298852d08ce 0x8d429884931606)))) (q (q (q (w 0x186c30e823f0b36 0x5241a385270d2a 0xb743bd894e94f3 0x253e31182e905ea) (w 0x23418d8a0907a5 0x2c0c3bb87ad010e 0x253c30a85e50b66 0xc6e32e853108fe)) (q (w 0x18dc2bd832d160d 0x176418d89c10a8e 0x16e433184fd129e 0x444187867b10fe) (w 0x2a1423f84c10cba 0x14c4249852d08ce 0xba416e82668637 0x1a52196c623129a))) (q (q (w 0x5241a385270636 0x222c54a431b94f2 0x1dc17e839f02b2 0x49c4f7833114a6) (w 0xe441d98a71051e 0x1d243a586a1051a 0x9dc1b285c90f56 0x198c17a86710cea)) (q (w 0x124c240887f0eea 0x2a0c298852d0912 0xc6c41f87c30ffe 0xd1c29386950bee) (w 0x151c518431b8292 0x294e518852e8c2b 0x14c2196c5e50659 0x7fc1984a799592))))) (q (q (q (q (w 0x80419a4a958722 0x1bcc35189ef153b 0x11942bd4ac98dee 0x294e5298b0388d2) (w 0x1d42196c59b0659 0x38c07280b70142 0x21c0468750960f 0x2c3e1f9841a961b)) (q (w 0x13e43fc84e7119e 0x129424f8a270986 0xbd45868b0708fe 0x1a7c3e7876b1412) (w 0x52418d81ad0356 0x149c32e86950222 0x44453a87d88637 0x253c2dc867a94eb))) (q (q (w 0x2a14260847f0926 0x1d7233dc59b0bca 0xbd45048b01010e 0x10640ac494f8eee) (w 0xc8407d81bf0aba 0x151c31b82fd0646 0x13f41b28853129e 0x130443f8a470cc6)) (q (w 0x14c42498a8508fe 0x1d4c2f0494f8a5a 0xc3c33d894e948f 0x44453c85310cba) (w 0x1d1404389bc8cf7 0xbd433a836510a6 0x21fc50487750cc6 0x14b423f84890926)))) (q (q (q (w 0x19ec41f8a790a62 0x38c01680e08cf7 0x166c2f28622929f 0x119c53e8a76937b) (w 0x1e943d585310a5a 0x1a5418d8a750cf6 0x9d40e7467b8a4e 0x774446843a94eb)) (q (w 0x92c4a68a2703ae 0x184c252849f0492 0xbd45868b070c36 0x1f3c402876b1412) (w 0x19ec0d681ab0d3e 0x197434a81110636 0x414267431b8a4e 0x17642be461387ce))) (q (q (w 0x1984315868b0cf7 0xdbc339469f8cea 0x29de23b8410911b 0x144e28c84310a25) (w 0x2ca28cc4930a5d 0xb607080e3005a 0x322580c11b0645 0x2c1e0d181a10552)) (q (w 0x1a441cb837d12f1 0x2c36346862492f3 0x27324f3c3df13cd 0x1e72588c65b0bca) (w 0xf7c20e4b1386fe 0x13cc09f84ea962b 0x2c662dc856a962f 0x15aa4d3c053134d))))))) (q (q (q (q (q (q (w 0x12442974b1b8b96 0x2c7e24b8530963b 0x15ea590c08b0e85 0xbea591c5db07ee) (w 0xe5c1e342fb8542 0x1440b54b2593c2 0x26bc2b64b2782ce 0x2cae05280e49653)) (q (w 0x213a596c0c9034d 0x7942b44985930a 0x12442954b2f8b9a 0x44c08c87429663) (w 0x2cd62a585689667 0x120459bc6bd0855 0x46404581629673 0x2f414d80dc9677))) (q (q (w 0x45c3a14b3d841a 0x2d062488606967f 0x1ca25a1c1070995 0x2d1e0e78b458dbe) (w 0xf1c34382a112f9 0xf0a5a4c8e3073a 0x6fc4e94b4b93da 0x2d3e03e8994969b)) (q (w 0x13325a8c2d10c09 0xf7c26746a98d52 0x2cfe08f8b3e96a7 0xed25aac51b0a59) (w 0x132a5abc37113ee 0x6ec1984b5989fa 0xd744524b5b8372 0x20525aec3cd078e)))) (q (q (q (w 0x23c4584b5f86de 0x2d860d681529163 0x69a5b1c5ed0d0d 0x15025b2c687055a) (w 0x77c18f4b67894e 0x17943404b69867a 0x196c1964b6b8cb6 0x2db6112858e865b)) (q (w 0x1f925b7c5eb0d0d 0x1a442a047e58cb2 0x2dce179889c96e3 0xc7a5aecb5d063d) (w 0x18da5bac1df0672 0x2440b14b778cc2 0x2dee16583b296f3 0x1a125bec5d90af5))) (q (q (w 0x17c2754b7f8332 0x102c2744b8189ce 0x55a5c2c1451707 0x2bcc3424b8780fa) (w 0x3ec18a4af38d02 0x2e2e31783329713 0x2e025c6c3970785 0x4925c7c6430c9a)) (q (w 0x2e460b481650676 0x5625c9c37f16e9 0x131407c4b9580f6 0x2e5e09d81150616) (w 0x17525c1c1411705 0x152c2b64b998512 0x2e76334850a9737 0x23825cfc4730d0d))))) (q (q (q (q (w 0x75411148e186e2 0x2e8e287853c9743 0x2e025d2c2870ba9 0xb343024ba78986) (w 0x2eae1b783129753 0x2eb625280a701c9 0x15aa5d7c6b70e0d 0x84c2d04bb1837e)) (q (w 0x2ed62f586269767 0xcd25dbc41109cd 0x4fc0b24bb9824e 0x2ef626184ea9777) (w 0xeb25dfc1af1015 0xa5c2f04bc1871a 0x2f1626288729787 0x19640ef81150649))) (q (q (w 0xa0614081ea978f 0x236a5e4c36f075d 0x236e346842d0936 0x1d1a5e5c86d0669) (w 0x208c00a8011002e 0x27ee1cf89fa979b 0xb8c13388dd122e 0x4743a34bcf85de)) (q (w 0x103457a4bd1822a 0x2bd632f84e909d6 0x2f4e08981190e8d 0x2f5628780a7031d) (w 0xcd41c780e91179 0xc825ebc331152a 0x224a5ecc1df0612 0x12d426e489385b2)))) (q (q (q (w 0x2f7632d858c97b7 0x17942c9c65b0b25 0x7ae01e81ea97bf 0x2f8620f814f0a5d) (w 0x1a9a5f1c6911021 0x1d7a5f2c1010212 0x1e5c0088015002e 0x2556079895497cf)) (q (w 0xcca5f4c35d02fd 0x99a436c13110da 0xc0c18a4beb86b2 0x2fb632e89748607) (w 0x19d25f7cbe90341 0x13d40b34bf186e6 0x1364209852a97e7 0x9125fac4b5123a))) (q (q (w 0x76604681d905ce 0x224a5fbc5d10add 0x194c32583c91336 0x4d451a81d297f3) (w 0x1bdc37986a30dbe 0x2ff613a867897f7 0x2ffe156847b0be9 0x30061b98bfd0625)) (q (w 0x4d419a804d09b9 0x6dc0dd8baa9807 0x27e224809e980b 0x6f40dc83fb0afd) (w 0x15741ef87bc980f 0x281a604c1bd036e 0xf7c2ae4c0b859a 0x303e0de81b7181b)))))) (q (q (q (q (q (w 0x1f02608c37f0f35 0x46c3cd4c138d22 0x302660487c2982b 0x150a60bc6550649) (w 0x196c3424c19894e 0x441f74c1b8f8a 0x307e60387c4983b 0x13c2610c38d16b5)) (q (w 0x2c12611c6570b12 0x309e3c08c258262 0x13c2614c45707dd 0x30b63458c2b8c9a) (w 0x19342754c2f87e6 0x6ec25a86369863 0x21c43de4c33837a 0x124c2984c3581f6))) (q (q (w 0x2de43b28c37835e 0x6e419a8127067a 0x2ddc3454c398376 0x14b40de81bb09a6) (w 0x1f2c3e283a90bca 0x1ed46058c07140e 0x6ec19a8c351872 0x2d6c1c68c250f02)) (q (w 0xcf45bc44d38372 0x134c32d8c1e96ef 0x23c044873c89a7 0x306a39ec33d02c6) (w 0x302c3e58c070d1a 0x2d6c1c68c330cc2 0x1e6a269c4d30f82 0x134c3da873d02e2)))) (q (q (q (w 0x2d6c093838d0346 0x30540dd81b9066a 0x1f12269cc270f7a 0x1a1c2ec85e50afa) (w 0x6e460587cb0d1a 0x1764617473d837a 0x6f40dc857d0afe 0x115c60e479b8cba)) (q (w 0x16640ef856d0ad2 0x1f2e3de8c0f0f86 0x193433484f10812 0x19743e4863b0c96) (w 0x99c0ec83ee9817 0x15b41af856908ae 0x303c3e1865903be 0x69c0d187bd0ae2))) (q (q (w 0x162420685830b16 0x1f2a0ecc7c909e2 0x1f2431f86510986 0x1a2c2f881d90bde) (w 0x1e6c3e2865d1816 0x134c3df873d0f6a 0x15a42e688dc83b3 0x192c31d81df040e)) (q (w 0x2a043da435f8b2e 0xc6c2cb858f06be 0x1a2c343863b0c96 0x1efc32e83a30bca) (w 0xe340ec87c109a6 0x6e419a812716b6 0x284c342431b8376 0x19741d1831b0d2a))))) (q (q (q (q (w 0xe340ec84d30f7e 0xcd4093878116b6 0x19ea0ecc1bb0372 0x15fa18dc1bd0372) (w 0x1a2c32684f107e6 0x1efc32e81bd0636 0x49c5ad838d09a6 0xc6e0dd81b9066a)) (q (w 0x76618d81d90f89 0x17641f9865d1859 0x15f42bf8127071a 0x6e43e2833516b6) (w 0x134c3df81bd0376 0x14c423385248637 0x19d425b83a70a5a 0x1d0453386610c6e))) (q (q (w 0xe3409b86c90f7a 0x6e43e0833516b6 0x6f400480070376 0x197c0ec81490746) (w 0x6ee26987bf0636 0x5943da8065043d 0x2bd44c9811d067a 0xc6c0db81b9027e)) (q (w 0x76426987bf09e6 0xf0c3dc41b78376 0xddc5ec41b9836e 0x6e20ddc3390cb2) (w 0x30840db87b91822 0x1ee40dd88930672 0xf0a0dcc7c9036e 0x6dc3dc8a070562)))) (q (q (q (w 0x1ec4dd8764837b 0x6f409389150d5e 0x6dc3dc87c9160a 0x58a0dec1b90f6a) (w 0x1abc0328127182a 0x7660dc87b5160a 0x7643c08c210379 0xcec5408780837b)) (q (w 0x1ee40dc87b5037a 0xe5c4c341b7836e 0x6e659289e1122a 0x9220dbc1b71811) (w 0x18020dec2f30b36 0x30143db41d98bb2 0x304c342431b836e 0x1c941fa84d90a3a))) (q (q (w 0x132432d871107b2 0x301c3dc83930f8a 0x30cc18d86610cc6 0x9541288b5b071a) (w 0xd7e3de84b50f8e 0x6de0db89330f6d 0xed2269c2db12dd 0x23c0b54525835a)) (q (w 0xfcc4ab4589867e 0x225233dc1650b17 0xf41f746af81f6 0x1c463308684807b) (w 0xe4a39ec0650841 0x2c145ad81370d86 0x94400480070636 0x1ef40db835f04aa))))))))) (q (q (q (q (q (q (q (q (w 0x2622f8b98800f 0x2f1a0dbc68d0a75 0x10e446d4251867a 0x6e634781b884ab) (w 0x308a18dc2c715d1 0x196c533435f8cbe 0x12c421684ae8a77 0x9461858250895f)) (q (w 0x22e2258c5b517f1 0x12fc45e46c38102 0xc4c148834b01d2 0x231419a821d062e) (w 0x1d9600381f905fe 0x1d9410e826d0625 0xc5a3b2c1f905fe 0x1d9617f8765003a))) (q (q (w 0x2d9a3c0c1cd062d 0x4ac26e479b8d1a 0x1ede1fd87b5897a 0xcc23dcc4f70a7d) (w 0x15f23dec34b069a 0xa4c14887bf921e 0x151c1fd857a8f83 0x1f1609881548f87)) (q (w 0x30623e3c8411429 0x18c426547c989e6 0x22e631983168f97 0x49245ec33d1601) (w 0x1482092c013001a 0x156246dc6f50e6e 0x243e31883db0b7a 0x24ce32e84c309e1)))) (q (q (q (w 0x4cc4c3c3070669 0x281e47c84c89377 0x132433a80271561 0x178a509c0070996) (w 0x1acc0854a15852e 0x2fca533c0070d2e 0x9ac0ea4a81867a 0x2c0636d81d49563)) (q (w 0x41408380ff14ad 0x88410f815504d6 0x59a52bc0070102 0x2f2a582c13b022a) (w 0xa9c1204b258262 0x2d9e2f8859296b7 0x263a5ccc5f10d15 0x16cc4b948c39186))) (q (q (w 0x1db24b9c65b0b2a 0x1dec00a8011002e 0x4cc09a8a66978f 0xf8445d4bd98262) (w 0x1c2e084cb099e 0x1284287854097f3 0x301e27e852a980b 0x302614782970c09)) (q (w 0x2faa605c3710ce9 0x63c0c882a9050a 0x4da5f5c1a30342 0x303e19983310092) (w 0x3046028805509d1 0x4242dc30110b5 0x2022609c4a3093a 0x1c34b4809800e))))) (q (q (q (q (w 0x2e003800a8d2f 0x22ea34dc0070d35 0x1c35348bb800e 0x23a600388e88d4f) (w 0x1bda351c0070d45 0x1c37c46f7800e 0x1bce00386f28df3 0x1bba350c0070d41)) (q (w 0x1c12c46ef800e 0x28360038a0c84b3 0x225a34ec0070d39 0x1c55b4897800e) (w 0x29960038a64956f 0x293a534c00714d1 0x1c4f74a4f800e 0x2b260038ac893df))) (q (q (w 0xc0a5ebc00717ad 0x1c5f24303800e 0x1e0038bfa97cb 0xf6e44b83db0ab1) (w 0x1bb635186ed0405 0x10aa5fdc6a30ded 0x1a8c3714c1597ca 0x543c44c1b83a6)) (q (w 0x307641c80170022 0x2ada60fc6a70855 0x30861d783b5071e 0x308e19a86330af9) (w 0x1e42612c1c7062d 0x19042dc85bb0ade 0x171444b46418ca6 0x19d433c86650cc6)))) (q (q (q (w 0xa2414381948b8b 0x5046088164984f 0x2bd420884e8985f 0xc540128c1a9867) (w 0x17942564c1b8626 0x10fa61ac4710822 0x30e61fd83fd17ca 0x197c104840d0b21)) (q (w 0x30f60748a669877 0x30fe28e851b0e51 0x310622d84510a79 0x2642621c3d9183d) (w 0x4c4199499183e2 0x15a2623c2ff188b 0x16c42198567007a 0x7c42ca403d8b6a))) (q (q (w 0x312e02a840e9893 0x58a626c5bb0abd 0x231409382170d5e 0x1abe03282ff0666) (w 0x3112627c5970b1d 0x2db2622c32105fa 0x2db62da85b30466 0x31462c780610b19)) (q (w 0x1ec2629c5b50b66 0x19244af4c558236 0x7e41104c578c72 0xbfc0fc833098b3) (w 0x16dc32e868098b7 0x18fc2784c5d8b66 0x31860df897e98bf 0x16d42d882230842)))))) (q (q (q (q (q (w 0x319603f8c5898c7 0x2f1c3ef8c678562 0x10cc21e843905ee 0x31ae083815498d3) (w 0x31b62d985b70d15 0x168a637c39d0c72 0x8740df85690ae6 0x31c63ef85b50b62)) (q (w 0x31bc63881f90fbd 0x31a64208c690562 0xe74637c5b30d0d 0x31ce2e1889698e3) (w 0x2d02592c1f91649 0x3074347884d0b76 0x10f421984390d22 0x31a61588c6918e2))) (q (q (w 0xe742d983c10d0d 0x20e43488c6e98eb 0xac42dd8607092e 0x10f421c82f1178e) (w 0x31a4179884d0866 0x21544114c77873a 0x31ee01d83ee98f3 0x14ac60e4c7d8ade)) (q (w 0x31fe21e84330872 0x1fcc640c36b1291 0x5fc0b188bd01f6 0x69c06480130112) (w 0x10e413282630346 0xdac1894c83887a 0x6c62b81d30fe6 0x320c09c813d0e2e)))) (q (q (q (w 0x1b7c31c8649060a 0x146c61f868b112e 0x170c2ee85db18fe 0x169c30386050b82) (w 0x125c2db85b30426 0x2f1c6378691183a 0x315e219843d0872 0x31fe2d985b714b1)) (q (w 0x315e63f8c57105d 0x315c5f381ab0a61 0xefc3488c1d092e 0xbc45e382b118de) (w 0x2134219843d0872 0xe7463a8c6905e6 0xfec20d4bc798ee 0x31a632d868298af))) (q (q (w 0xc7a63acbdb1045 0x16c4219865918fa 0x16ec3014c778b6a 0x832641c84d18fb) (w 0x18d44984c8598a6 0x7ac2b34c87866a 0x16d42d8825f0ad2 0x3216642858e83d7)) (q (w 0x31d2644c4b51045 0x4044114c75824e 0x323607d89489917 0x16dc647c65b0d15) (w 0x2f1c423839d0b66 0x324609984da978f 0x324e02f805b034d 0x321264ac3df1081))))) (q (q (q (q (w 0x196c13185b50b66 0x325e25a88e4990b 0x26ec64cc1f112e5 0x326e2da826504be) (w 0x326c533836f0f45 0x1bc1ef84b5099a 0x31a23d1c08100f2 0x239431a8331071a)) (q (w 0x20bc32f859503e2 0x16d42d985b70f46 0x165c42088050c3a 0x2f1c12f82f9190a) (w 0x8823d1c7df04c6 0x16d413287a31932 0x1e8e12f87df0562 0x1e8c2c3861d15b9))) (q (q (w 0x98c5e3825f05f2 0x15a22c3c823190a 0x99413188411116 0x1c5a3d1c5b50b62) (w 0xc7c3d8811f022e 0x1a2c1c683ad06ca 0xac42d985b70cb6 0x89c1048bc7100a)) (q (w 0x24c2642c587044a 0x26ca510c1311442 0x26ce2da85b3190a 0xac4642c36f0759) (w 0x323a64ccbc7100a 0x323e2d985b7071a 0x323c4d98c990fe5 0x1034510882e9367)))) (q (q (q (w 0x45c08d83d10f2e 0xc7c3d883f310a6 0x2db42ca836f0fe6 0x8ec11485b50b66) (w 0x161c4d983ad06ca 0x2f1c4028c8f0562 0xc841b787f28453 0x8a411986390c92)) (q (w 0x26cc11d83ad06ca 0x201464785870562 0x22f43d84229978e 0x2694423458786ca) (w 0x19744178c890452 0x214c19789ca90a7 0x18e43d1865d105e 0x320a429c229108e))) (q (q (w 0xcdc3bd857905ea 0x1e5c51081310352 0x214c1d983ad0b0e 0x8a442382b10f46) (w 0x18e432e882f0c92 0x17122c3cbc7100a 0x23a425e84dd0802 0x169c37983350402)) (q (w 0x4d41978bd690a7 0xe3c0e581cd10a6 0x169c1d68313062a 0x211c17f8a950562) (w 0xdbc5e388050452 0x2eaa429cbc7100a 0x214c4208569037e 0x20bc2c387f305fe))))))) (q (q (q (q (q (q (w 0x16d42d886390cba 0x30322c3cbc7100a 0x2c0c20d4853837e 0xdbc40248bd87ee) (w 0xe3463649b3978e 0xac44d983ad1607 0x26ce5e388050b0e 0x1c5a5b6c38d0d15)) (q (w 0x161c6364c8383ba 0x2f1c40282b11782 0x210432c87a29783 0x272426b83368f47) (w 0x18dc1838a129933 0x7fc5e388050b4e 0x326e11488470402 0x231c2ad83e7039d))) (q (q (w 0x1bcc36f8c9b0cde 0x151c2d38c9903fe 0xda41b88229108e 0x84c4278bc7100a) (w 0x16dc5b68229108e 0x213e64488230b66 0x2f02463c025039d 0x1fcc41787a3109e)) (q (w 0x156a5e0c5871366 0x58a64cc27104ee 0xcf408d8c9b827e 0xf8c0e7855a993b) (w 0x6a424c8a3f0b76 0x2a1464e8797035a 0x1b7c3f982130f62 0x169c37787330de6)))) (q (q (q (w 0x181c2ee85db1932 0x21341b485bb0c06 0x1e5c0d688390d1a 0xac456e87b1193a) (w 0x151c3f98bc7100a 0x2c0c1d98229108e 0xeb45e388050562 0x2f1c40282b11606)) (q (w 0x26cc3f987a30b0e 0x6a43bd47339782 0x46c38b8797010e 0x267418f87b1022e) (w 0x2c0c1d683b306ca 0x1fcc39982390462 0x201415885871366 0x19745814239978e))) (q (q (w 0x201415883ad0b0f 0x46c1c44733978e 0x99412f8321064a 0x26ce1b888968713) (w 0x21025e0c69b1121 0x19742b4882f1396 0x327e2da85b10c72 0x15fc34d83fb1121)) (q (w 0xcdc1988633060e 0x22461148847071a 0x1a2a4c2c3fb1309 0x1e40408c9f1122) (w 0x87411081bf00de 0xac42d985b703f2 0x8e411488470fbe 0x101409a89988473))))) (q (q (q (q (w 0x26660fc89849123 0x1c5a64fc1ad0765 0x4e45bc4ca18226 0x1b7c3794b798226) (w 0x19c2652c1cf1947 0x10cc1f74ca78cc6 0x19245b683ac9953 0x31dc5b6c32506ca)) (q (w 0xac42d985b70076 0x19642b78bc7100a 0xc7a655c5b50b62 0xac42d985b716da) (w 0x2db632c8bc7100a 0x19642b78cab07dd 0x16d42d884331957 0x25240a8841c995b))) (q (q (w 0x15bc41783d707f6 0x16dc34586390cba 0x211c2da85b10b66 0x31d40b14caf8452) (w 0x20bc1fd8c8d18eb 0xe3465787970e66 0x1fcc1b783b5075a 0x8cc11d859f195a)) (q (w 0x97c30e82f9047a 0x2f1c40282b104c6 0x187611c8229108e 0x1cce5e389071009) (w 0x196408e8ca90add 0x1fca654c5b50b62 0x31d407d8ca90e66 0x20bc114884707f6)))) (q (q (q (w 0x32ac3f94ca998ba 0x16c421980fb0e66 0xe3465747338b6a 0x1fcc1b783b5075a) (w 0x2014158873316da 0x8ec6548797178e 0x187411c823d0466 0x1cce0408c58847b)) (q (w 0xcc25b6c5b31439 0x211c537c1f914de 0x20bc1fd8b6d0452 0x1f7c114884718ba) (w 0x168211ec61d047a 0x18e442742298452 0xc7c08d8797188a 0xd941b787f30f62))) (q (q (w 0x20145b682b1075a 0x8a411d8233178e 0x187462e882f0472 0x13a2114c23d1082) (w 0x2041114239827e 0x187637c8758847b 0x13cc427c3fb105d 0x31160df8312978f)) (q (w 0x137a654c5dd112d 0x2f8624883fb17c2 0xeb43d182cd0fbd 0x41c4f44cab931e) (w 0x4fc4c98af4995b 0x32c602d8410995f 0x107a659c07d083d 0x1dec03e8c5d109e)))))) (q (q (q (q (q (w 0x1a3c638484f88fe 0x213e253884e996b 0x1bca65bc07713dd 0x4a40a94cb993de) (w 0x157453a85589977 0x32f6180831294eb 0x201265fc3050661 0x14c2660c84d196a)) (q (w 0x16cc3118cc388fe 0x6b442682290b62 0x208a662c7971982 0x331e3cb8cc11212) (w 0x184c5ab8b470ab9 0x6b42d383df157a 0x151c52988231616 0x2134109859d1082))) (q (q (w 0x1d3c52e4cc9835a 0xacc44b86f90cc6 0x2a0c345838d0766 0x16cc2db865d16ae) (w 0x4c44174a5d8b4e 0x14c4244848114ba 0x1684040854f02ae 0x33146638cc90fbe)) (q (w 0x33043cb81ad0ae6 0x16c466189bc8b43 0x2a324dec1ad0452 0x188c5ee847f07e6) (w 0x8a42da85b10b66 0x250c19783ae94bb 0x250e040815706de 0x250c3f981310221)))) (q (q (q (w 0x55c52e85971082 0x211c4de87df0102 0x330442681ad0b42 0xf7c4f445a18f2e) (w 0x2a2c3514943820e 0x297637181ce937b 0x88a661c6a10e91 0x1262662c1c3057e)) (q (w 0x1a3441c44998e62 0x15722d0c84d0b42 0x1dea398c1c907ce 0x6b40d48839094e) (w 0xb2c5b683b2998f 0x189466384a70ef6 0x332611485b10b66 0x3324665c5311071))) (q (q (w 0x16cc3128cc708fe 0x211a664c2290b62 0x33243ef859b109e 0x16cc11486210c4a) (w 0x331c665884d0b62 0x16cc2d0862508fe 0x330442682290b62 0x122429845a18f2e)) (q (w 0x213e34d86fc8c43 0x318a660c2970df1 0x41c5d04c638102 0x2d6436d802702a2) (w 0x169c44b86a1157a 0x331e04084209743 0x332637981f711d1 0xe34665c2cd0759))))) (q (q (q (q (w 0x333e0988854999b 0x334e32e8cd1905e 0xd1c63b8081153d 0xeb41b2836f0fe6) (w 0x31b4348838d100a 0x334c667882f18ba 0x334254fc7df0f2e 0xb34402869118ba)) (q (w 0x16843ef8797153e 0x211c1fd8930953f 0xcda63bc4b50cb6 0x16ec0988ba11812) (w 0x181423785c10b86 0x16841c683ad06d2 0xe341d987970fbe 0x16cc2db8c770d16))) (q (q (w 0x5445154cd18f2e 0xeb41b488711742 0x31dc345838d0766 0x16cc2db8cd108ce) (w 0x1e5c2e085c30b76 0x1a02515c5a10fbe 0x28ac402869118ee 0x2a7c3cb85b30b6e)) (q (w 0x28ae2d085bb1082 0x119c4b281f31741 0xdbc3f9865918c6 0x20141d983ad06d2) (w 0x31746368691071a 0x170c515882f0cba 0x2a7c3ef87970b82 0x28ae2d085bb1082)))) (q (q (q (w 0x20145d0c69118e1 0x16843ef8a2b059a 0x196c59288469457 0x31fc4174b259606) (w 0x2c961c68b2518c7 0xe340fc8c69108d 0x16cc2db886d1796 0x7e44234c6d8262)) (q (w 0x208a63bc33718e3 0x2c943cb4a2b9456 0x31b44174b258fbe 0x225a636c69118ba) (w 0x2041108a6103e6 0x169c54f871d1082 0x28ac303860308d2 0x208c3cb87df0b42))) (q (q (w 0x2c941d6836906e2 0x1f7c41c8c6d100a 0x31b440282cd0f2e 0x168441c87970fbe) (w 0x1bd438e8822953f 0x329c2d385210e6e 0x28ac301846f0c0e 0x28ae41c8a9f0b42)) (q (w 0x2a7e32d813118ed 0x1a1c340882f071a 0xb34402869118ba 0x16cc2db88391456) (w 0x28ae3cb87df0b42 0x31b642a814b10e1 0x14b46368a59105d 0x31b641185b30b6e)))))))) (q (q (q (q (q (q (q (w 0x4ae095812f0d4d 0x327c402839d18d9 0x2c965158797164a 0x181c14c82750ded) (w 0x18cc18289f30afa 0x26ec19a86a30d4e 0x7e403a806b043a 0x211c28d813118b2)) (q (w 0x1a2c32e865b105e 0x169c2d985b7071a 0x168451587df0f2e 0x2a7c3454b25964a) (w 0x2a7e2d985b7073a 0x197463bc39d0d15 0x201454f8cd1905e 0x16cc2db8b25193e))) (q (q (w 0x28ae51587df0f2e 0x2c96332836b0ce5 0x4c40fc89470669 0xe34345865b108e) (w 0x16cc2db8a9f149e 0x201466888050b4e 0x28ac16682b70586 0x1e5c2d985b70fbe)) (q (w 0x333c41149478b42 0x161c4174a2b8f2e 0x16646554a9f9456 0x21744c787f31082) (w 0x32ae3cb85a1128e 0x1e8a669c95b0b41 0x1fcc66988410b32 0x1e8e4a38cab06de)))) (q (q (q (w 0x2104655c3df147d 0xcc40f8858f0b32 0x16cc3d1862f0c56 0x1e8e4a385a10b6a) (w 0x104429a819909d1 0xec0068195031a 0x10e421983ef006e 0x32aa669cc7f18ba)) (q (w 0x19642b74cab8a8e 0x222e420888b19ab 0x1fcc3d88cd31956 0x16c433a836506de) (w 0x1e8c42389470b6a 0x99440285a11046 0x19741318c5d0d22 0xdc416383ac99a7))) (q (q (w 0x1fcc0ef8cd499af 0xa41f389051082 0x2b2408284cd07ae 0x18bc3168665152a) (w 0x251c2da85b10b4e 0x335c669ccd30f2e 0x201441187a3108e 0x286462e865d0d22)) (q (w 0x28ac41785a11072 0x2f22515ca9f0f2e 0xe744024a9f835a 0x28ac636852d035a) (w 0x1146434a2b8f2e 0x236a636c131008e 0xf5c4454cd98b4e 0x98c6538abd0b76))))) (q (q (q (q (w 0x251c2da85b104ca 0x18bc601488b8b42 0x336439b8a070d36 0x12d4498846b0a42) (w 0x1e5c08280ff1456 0x1fcc41788711116 0x336e37786e89117 0x170466ec3a70cf1)) (q (w 0x11ac237896899bf 0x33666478cd9108e 0x3362445c88b1045 0x4c46238cdf1566) (w 0x1e5c4178a2b06de 0x19c266cc88b0b42 0x1a443434cdf8b82 0x33644028c47071a))) (q (q (w 0x1e5c41788390b66 0x31141204cd99116 0x1a44402834306de 0xe340f880650d0e) (w 0x4c4623833502ae 0x222c1878cd905fe 0x1e5c11485b3105e 0x208a445c839128e)) (q (w 0x1e8e2c3865f0f46 0x1e8c4238cd31045 0x1e5c2c38cd71432 0x1e8e44588390b42) (w 0x3172669c65f108d 0x20e43d188050d22 0x336c10147a39116 0x336666f88969117)))) (q (q (q (w 0xce411488ed0785 0x17dc2d986870d2a 0x251c3d185270b42 0x27cc2e0860091db) (w 0xe4c38687150dea 0xcd449882950af2 0x23b4317862d0cca 0x196c34a88470746)) (q (w 0x16dc1c6868b0d0e 0x149c2fb85a70b66 0x4c428d851d0b42 0x251e3cb8a2b0f46) (w 0x20140ff88e119b1 0x7c44b9839d108e 0xcdc1f988ed060a 0x251c5108b8b0666))) (q (q (w 0x97c28e851b0262 0x28ac2da85a704ca 0x23b62d087970f46 0x1a04345839d0d29) (w 0x16dc476882f0cba 0x1e8c29385f70b66 0x293c33a48ed8b42 0x169c515c361128f)) (q (w 0x17dc34386950746 0xbfc19a82950a4e 0x1a2c32e882f0262 0x1fcc2d985b7071a) (w 0x1e8c2d0879711da 0x1c3460086ee99b3 0xa5466c86650726 0xe8c17f8131066a)))))) (q (q (q (q (q (w 0x1a1c32e8695105e 0x16cc2db838d0d16 0x1e8c29385f70b4e 0x23b43f985a10f2e) (w 0x20146238cd08b43 0x23b43f985a1153e 0x1e5c2d985b70f46 0x1e5e25a8a068b43)) (q (w 0x1c5a3d1cc550b41 0x16840b489931822 0x107c1fd884691db 0x1a34253897a98ab) (w 0xb34165884d0ef6 0x1940298221041e 0x7c411485b104c6 0x196401e420f8fbe))) (q (q (w 0x211c2d18cab1082 0x21024bdc84d1046 0x1a243fb803519aa 0x66c071877b0162) (w 0xd943d88191032a 0x323c32d83ad0d16 0x14d442682cd12f6 0x16dc12f868d0a72)) (q (w 0x16d42d884330b66 0x5843ef88050452 0xfec53746898b42 0x1a0432d884719a3) (w 0x2db62d985b716da 0x196c1078c4b0b29 0x1a34344897b02c6 0x10e42d987df16da)))) (q (q (q (w 0x1e8c2d084d10b6a 0x11fc5864689900a 0xf7c3fb8421109a 0x1dec38b82511082) (w 0x1940448091011e 0x168411485b10b66 0x25cc0f88336961b 0x25ec1f98cd5991e)) (q (w 0x2db4093868d09ba 0x99412f87df0d12 0x1a2641184b50b6a 0xfcc5e38cd5108d) (w 0x2c340b18c75024e 0x208c3d18689067a 0x16842da826504be 0x312c4b94689900a))) (q (q (w 0x97c5b6868d12f6 0x13442da843904ca 0x594402820f0fbe 0x2102107c7a30b42) (w 0x272c10f841d18c2 0x165442381f907f6 0x16c421c85b31896 0x25ee03284d10b6a)) (q (w 0x268c19b859518e1 0x16cc2db868b071a 0x2f1e09387df0b6a 0xe3c1c8862f1425) (w 0x10144dd8337066a 0x2f1c32d884703f2 0x169c25a8bdb07e6 0x83c41181270fbe))))) (q (q (q (q (w 0x83e41c8689100a 0xcf40b58b0d1045 0x168434487a3041e 0x2272107c8051072) (w 0x8a4107833b0d22 0x1a2a107c8390b42 0x16dc346884d199a 0x7aa344cadd0b66)) (q (w 0x18e432d88410b46 0x2db434481c70d1a 0xdbc17f83130fbe 0x306a0f5c7f3100a) (w 0x84c64b86899802 0x2524601810103d6 0x1fcc402836f05fe 0x20e441184b5041e))) (q (q (w 0x18920f5c8391742 0x21343bd868d094e 0x16c42d982cd0596 0x19944c7420f8452) (w 0x169c6008c1b0de6 0x2db64728840961b 0xa3c02488e91619 0x941d688c50666)) (q (w 0xdbc4a482ff0626 0xc9c0188716961b 0x1ec408d8c2f02ca 0x1f7c10783ad06ca) (w 0x195426288ed067a 0x13cc09f88750c7e 0x201463f838d0b42 0xeb243acc5d0d22)))) (q (q (q (w 0x2c32107c36f041e 0xdbc10789490202 0x31fc1c688750fe6 0x208c346884d100a) (w 0x7ac4178c5d0d22 0x18ac2be41eb9072 0x7046458006841f 0x25241898025038e)) (q (w 0x26ea41cc2ff0b4e 0x211c003887583f2 0x2c3631c859491db 0x2e862c68c53081d) (w 0x211a5e3cbf51045 0x192432d832715e2 0xd9456e8af18c72 0xb34637838d075a))) (q (q (w 0x1e8c293884d0d2a 0x7aa5fac1eb100a 0x9d45fd4c5d978e 0x316410e8679003e) (w 0xe441c785a70752 0x3186647884703f2 0x1c9c29884450cf1 0x22444dd8c611842)) (q (w 0x146c647884703f2 0x7ac2d38c5d0a3a 0x186e30d80e298bb 0x163c4bd840f00b6) (w 0x9942d9825f12e6 0x134411485b50872 0x16430d497b8cb6 0x25ec106805318a6))))))) (q (q (q (q (q (q (w 0x8a4131865b00b3 0xac351461b8fbe 0x247408782150432 0x1aec1988c030266) (w 0x18bc5c584470892 0x19d433c8ab7112e 0x147428d8a831236 0xafc2d081490b4e)) (q (w 0x2f1c0f583ad0566 0x43e0f587df18ba 0x1e8c1d28af11605 0x2db4411444986ca) (w 0x2b724bdc6591912 0x211a30dc97b0c36 0x1dec578861b1332 0x7ac3d181af0756))) (q (q (w 0x7ac29687df06ca 0x8a413180588c37 0x24b410e40598fbe 0x16442381f90662) (w 0x1dec578868112f6 0x16cc2db81af0756 0x11241b281eb0f46 0x188444b40598fbe)) (q (w 0x146c02c83b30566 0xdc4224861b0a3a 0x1fcc2d3810f06d2 0x39202cc7df03d6) (w 0x4f438b80a10952 0x1dec5bc809116ee 0x10e421981af0f62 0xcf40f585270452)))) (q (q (q (w 0x320c1c4410f8b42 0x18e43248139027a 0xe343bd868316ee 0x16dc1da83af05a2) (w 0xcf440287a30b66 0x6fc52643898b42 0xd945b4831f1082 0x1f7c19e810f0712)) (q (w 0x21345fa86950f46 0x20143f985270b42 0x166c108410f83d6 0x1c5c0ee824b0482) (w 0x2ddc5bc8389827a 0x6bc3d8877b0122 0xcf40f5822904c6 0x4e41c444498b42))) (q (q (w 0x8a4131809116ee 0x7aa131c5a1067a 0xe3c44b43898a32 0xebc14882c50c37) (w 0xeca162c5a7076a 0xdc437c82b90722 0x123c21582c506d2 0x1dec1c4851d0a36)) (q (w 0x1643d1844904c6 0x7ac2d38805021e 0xa6430240598fe6 0xf0c1bf87b0821f) (w 0x168419d8229073a 0x20e202cc7f300b2 0x1641d6838f0722 0x2014166805906de))))) (q (q (q (q (w 0x23a2131c7df109a 0x26ec5e582b9826a 0xe2652881ea858b 0x1a9c2958a550ce9) (w 0x169c4dd8bcb026a 0xfcc47f444983d6 0x85c423865b0b2a 0x71422481f103f2)) (q (w 0xbfc2da85b30626 0xe22341c1eb00b2 0x169c52782b70532 0xb3c03982228713) (w 0x1b4c35181b1038a 0x4cc0f986ef0dee 0xe241998331026a 0x169c341836b06e6))) (q (q (w 0x16417f85a10292 0x18ac14c89468713 0xcd426b857f0b02 0x196c4238c5b03f2) (w 0x16dc1c4868b1802 0x16417f85a70b66 0x1a0e29681ea8713 0x160431582991455)) (q (w 0x7e419a84d70afe 0x1a2c32d884718b6 0xe8c1ce83890d06 0x16cc2db884d04c6) (w 0x1643ef82ff0b4e 0xe261c786f284c7 0x23b2131ccb504c5 0x169c1c78391191e)))) (q (q (q (w 0xeb410a88c489af 0x71c0e084d70d07 0xdbc17f8313038a 0x1643ef8263100a) (w 0x135e1978c7884c7 0x1bcc16382751681 0xe3c1c884d7058a 0xc5418980250b4e)) (q (w 0xb1602c82ff03d6 0x27cc2de83e50895 0x18dc42886670e52 0x26c0868547096a) (w 0x1ab435986f70406 0x1a9c35188e90dd2 0x4cc60d869b0d2e 0xb1c16882bb026a))) (q (q (w 0xb141d688c50666 0x84c2d081490b4e 0xc54189802504c6 0x26e02c82ff03d6) (w 0x16cc2cd865b1741 0xb52162c5b50872 0xebc37e826b035e 0x4cc197869b075a)) (q (w 0x2a544c2820110ca 0x26c42682c5108e 0x134418a8313004a 0x98c109805905fe) (w 0x424265409b83d6 0x169c54a86f70d46 0x5a2162c4b505fe 0x2f74115822d09ea)))))) (q (q (q (w 0x4cc162884712e6 0x215460183f3024e 0xd9c41184b511a6 0x16cc12f809b06da) (w 0x149c2d085b504ca 0x7ac02c82ff09a2 0x125c62a409b84c6 0x244625877b12e6)) (q (w 0x11240f8824100ca 0x16d421c826504be 0x201419f84d10452 0x6fc13185a10136) (w 0x7ac18a8313004a 0x2272115c05905fe 0x219c115422d8452 0xcfc116868f109a))) (q (q (w 0x8a404d8805073a 0x181a04dc2630b42 0xb1c13a83b50a52 0x8b610088908457) (w 0xe34132c6950d0d 0x7ac29385b3058b 0x16f453d810c8873 0x1a5c60d8c3f0d66)) (q (w 0xccc09a813311d2 0x169c426822b0872 0x98c10985a10292 0xc4c01288050136) (w 0x16417f81eb062a 0x1b7c2e281d28457 0x300421cc5a70de6 0x112617f838f0722))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17614299400529598587940015374877212676),(4,16108069005),(5,220453289377796),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,85771705958532),(22,62871669684270893469147278),(30,134156191072485),(44,15771295796),(77,15771353175),(79,1207024626471903236),(117,1270061829666062363),(135,508950742586228783),(136,8412530502476195242009),(144,85772108734599),(146,98966516703367),(149,1842020078028251140),(182,54431530385428),(188,1126020867819806867),(219,1085491220020134095),(220,1085496166010257589),(221,1031430430090764457),(222,72846303896839356083912840),(231,10773132750418941878276),(232,10773348927599370633253),(233,10773348923201055662084),(234,10773348927599370608644),(236,131399223705680),(245,1925216),(257,10847144907794660253702),(263,67627347927078),(276,1925297),(277,1080993116070797372),(278,6912925703),(284,118761685827737),(286,26391030824985),(296,1031423831812808851),(298,1085495068847775951),(300,1806001728584532012),(305,15771959383),(306,1080994767486582974),(320,810740302977540228),(348,1787976882365546500),(354,1080994767486582847),(381,8855513613009849483408),(385,262461424171356899302904479748),(397,62126769414176),(399,846777897163456660),(404,828761848849604741),(405,118761685434451),(406,8892393621698427617449),(429,864795044384964763),(431,619043772936270746787901751446),(432,67077793030189),(451,105565801316508),(452,14610298723676822290476),(453,1013430876934627527),(459,128655814025388),(487,108311694327940),(488,109411205955716),(489,116008275722372),(490,124804368744580),(493,2190762711011701818879266796191788),(502,15302492357),(503,13691822212),(504,15302434948),(519,117661570228358),(520,126457663250566),(533,1837526928123871308),(535,112709740839044),(538,113809252466820),(540,4766559393640298392672251043684356),(541,120406322233476),(543,224307217989731),(548,4766559395151640197686617193095172),(582,9076807008793224478870),(583,53331481591825),(588,277330608876325199904686833680),(599,131956429430928),(600,77379628146444925622624413),(607,56631425687559),(608,107),(611,8560158544446727987336),(617,936844941103079560),(628,118761685827734),(631,126456656355462),(649,15034196124),(652,53332622442513),(658,436884902009765913),(669,1126026915469590718),(676,222108194734179),(678,15436906723),(681,56631627227183),(693,1062977070777794724),(696,131401304367238),(707,15772344383),(708,7969862727489610219653),(709,13355786320),(713,1071984270166769830),(720,1925272),(740,13429734148748914294828),(745,131957302001836),(746,131957301805228),(747,130307430383788),(752,1648379043718479918),(753,1648378493358686254),(762,1080995317645164718),(777,55531041660933),(778,56631627604047),(781,262470492037476332243771572268),(782,1652879341253935148),(784,6510190624),(800,59243969834169126936748056),(803,833265447134036008),(829,7969889740291080093776),(833,2398355985748044619813),(835,17181819070),(836,30225359338372845239681030),(843,213856219611140),(844,104464141959315),(845,216055242866692),(846,486423947618140204),(847,1107989968850485286),(848,1751958533056086060),(849,222652312633348),(850,3318039),(851,224851335888900),(852,486444290798026772),(855,6789090903956520247305),(858,74356870952116175569748135),(859,3252501),(861,3318037),(862,3350805),(863,3186967),(865,83572547723273),(867,833250047998459944),(868,3350807),(869,3219739),(871,3318043),(875,3318049),(876,3350817),(878,3219749),(879,3252517),(880,3285285),(882,3350821),(883,3186983),(885,3252519),(886,30829305680793252013326340),(887,1769972931565568044),(888,1751958535203831884),(889,1783483730447679532),(890,1769972933713313868),(891,1819512527466643500),(892,1842030525603495980),(897,3350833),(900,27491079413798),(903,84122639433780),(904,140753998692475),(906,3350847),(907,129202415255684),(909,3318085),(910,5704917069),(912,382828510462550021),(914,1806001730732277836),(915,1824016129241759820),(916,1783483732595425356),(917,218259904036963),(918,9003042556542897651772),(919,3187055),(920,454917444138770437),(921,56628070391833),(922,3318111),(926,9194569796),(927,80273342496875),(929,756685010740740136),(930,1026900988382969956),(931,80273342496852),(934,277331515939669833294834925612),(936,864771401797632064),(939,1080944183911415920),(941,963850593599782998),(942,1035908187637710950),(943,684627416702812184),(946,32040334690448760589549577),(950,657604719426961424),(960,454892702778163205),(964,1008886589873487968),(971,67076048461901),(973,132506252443793),(977,15772065941),(986,47833453633555),(987,56630687506451),(988,1153045214430675096),(989,810728206269186100),(990,4094124070),(991,60480052248614),(992,56628137549862),(993,60480052568151),(994,47830433693704),(995,1026940575633997924),(996,9445818456958974501009),(997,6644473876),(1000,77380144857964065217847501),(1010,8449437547607555735699),(1019,62129185497105),(1028,250093509938992619872183500836),(1029,508942496181780497),(1030,508929300297359377),(1031,1153059506068365489),(1032,140751918342328),(1033,454896551270432809),(1034,508962287257034793),(1035,604171565363247440830805516309),(1063,167676731244548),(1065,90716488089685),(1066,51682885672982),(1067,7248453700),(1068,113260906021007),(1069,382838957635182617),(1070,46733271146521),(1071,9002880402216092672153),(1072,118761685926086),(1073,56629546762262),(1076,47830903496724),(1077,17181819091),(1078,51682885484569),(1079,4161183766),(1080,5839167508),(1081,118761685926038),(1082,56630687637523),(1083,846776246285262988),(1084,84122774044756),(1085,60480052568134),(1086,8892186424225972928654),(1087,3911137635074820390988),(1088,123709823844545),(1089,1153054011463360684),(1090,140754267586753),(1091,55530907795492),(1092,833265441161150488),(1093,262474118076930293647676858374),(1094,67077457584181),(1095,9113790554088039424148),(1096,56630687612935),(1097,1053948428160475305),(1098,3557064724),(1099,32039854985043497118449708),(1100,9002857885867424587923),(1101,77380144655278989490192553),(1102,140750441873584),(1103,12953239694),(1104,62128917061657),(1105,7896039713597162946600),(1106,1053947328648847525),(1107,46733808001044),(1108,84122774044758),(1109,7584129084),(1110,869298094524981415),(1111,508942496047562769),(1112,7969822195093232361605),(1113,74357940935341591244529842),(1114,45633759518740),(1115,1652879343401680972),(1116,54429382639636),(1117,32039670540121858879045636),(1118,56631426146372),(1119,604187283354563639420124758212),(1120,4026966052),(1121,508966138299252772),(1122,4161183782),(1123,10773132750418941878293),(1124,9003074085041039228997),(1125,454892702644117542),(1126,454917442998018089),(1127,1026926273861558336),(1128,1153027620231053373),(1129,51682885673030),(1130,7584096288),(1131,633898146676441616215547707565),(1132,9445818464106941382829),(1133,3911142141423495266380),(1134,16845750444),(1135,35737685065760),(1136,67077793128493),(1137,9445786914167316676765),(1138,6778691666),(1139,1941626),(1140,218254266122244),(1141,104466155282582),(1143,184665178586136593),(1144,38487470710809),(1145,1026919676791791668),(1146,8187813941),(1147,83015275585556),(1148,8187912261),(1149,9999917124),(1150,8634116660276118233255),(1151,62128917102600),(1152,508960088904769561),(1153,990895284665163916),(1154,46732801245209),(1155,4362510356),(1156,46733606690841),(1157,7084360464602075824153),(1158,62128917102660),(1159,62129185644621),(1160,7248453652),(1161,67627213692996),(1162,1053948428361834670),(1163,1053946228801650845),(1164,864795044452089920),(1165,679996),(1166,5704810556),(1167,55531042111558),(1168,120960977617053),(1169,73753035317191154129543332),(1170,756695457309204614),(1171,382835108740366361),(1172,810733700538114069),(1173,53331616104480),(1175,92368640614409),(1176,47834259308569),(1177,120410953269398),(1178,7895855029175781105673),(1179,17593863831559),(1180,12818104342),(1181,3557081110),(1182,75318694191126),(1183,47833453740054),(1184,238708374114467845),(1185,454910295635566617),(1186,7674638263315883761806),(1188,4026966036),(1189,8892267487367984693388),(1190,16510730427),(1191,936845489248256133),(1192,7674552683927042113669),(1193,8892267485169498333326),(1194,10000425102),(1195,9194569798),(1196,9999917138),(1197,8188207205),(1198,828746454143238153),(1199,9002857885867424759941),(1200,292766963879641105),(1201,9445818464106941358256),(1202,26391030841369),(1203,60480052420678),(1204,495452589698629654),(1205,9445786914167316717713),(1206,62127104729096),(1207,936845491261546632),(1208,8117414164280441471121),(1209,8523413684433733386406),(1210,1108005919353659590),(1211,55531041751060),(1212,70730462351588719811010708),(1214,1053948428361777309),(1215,9003074083391569952837),(1216,8412580035474758303764),(1217,828761847171096613),(1219,2550317075),(1220,67627347927110),(1221,9445818461905300717752),(1222,1153054010859258063),(1223,67077793423420),(1224,9076870067985173766183),(1225,972878684850667653),(1226,62126970511368),(1227,62126970707985),(1229,9224227824150620029085),(1230,846777897163235461),(1231,9224480049370058178727),(1232,846777897162416149),(1233,105014636109975),(1234,56630687973398),(1235,9076843046387410083975),(1236,104465349918855),(1237,609139043659283615057878253734),(1238,1022420481855627428),(1239,1022418282630906004),(1240,9445859000898815402159),(1241,262470492037476332243637452846),(1242,43985028849681),(1243,62129655119889),(1244,60480052453414),(1245,5838782483),(1246,14942326625993236824068),(1247,8449437547608159715461),(1248,60480052568102),(1249,137455463809135),(1250,1080943079768596521),(1251,8892344050210917417096),(1252,56631627399206),(1253,56631627538470),(1254,9076883582632884445361),(1255,1080943081043664937),(1256,9445786914167316676780),(1257,7248584740),(1258,9076870068535266418886),(1259,8855301925678172479529),(1260,1153056760711856300),(1261,633899657833599033215055872102),(1262,140754267586623),(1263,140753998143510),(1264,9445818439364708311213),(1265,1153056760241963180),(1266,62128917086216),(1267,101167217287253),(1268,382843355748802580),(1269,91812442480676),(1270,1053948428160475281),(1271,218254736023556),(1272,60480052543529),(1273,15053052129185513554001),(1274,1085481321462112396),(1275,401453),(1276,60480052568105),(1277,1126003273486475421),(1278,283753167555133465),(1279,6494033123002691993736),(1280,140750441906352),(1281,508942496047636512),(1282,7584178224),(1283,67075914219597),(1284,118209647976595),(1285,124804368728071),(1286,32040260844939413081341956),(1287,279250666902462485),(1288,118211594469526),(1289,2474716440626531517944666303643654),(1290,1648378493358686247),(1291,4160929811),(1292,4160954387),(1293,46731727372293),(1294,17181818943),(1295,9224480026824297545776),(1296,47833453936665),(1297,104463672156295),(1298,56631426072617),(1299,981897982156210240),(1300,4169419068205819101221),(1302,7674638254518985359493),(1303,1108004270019067927),(1304,56631426277455),(1305,454910296977645593),(1306,27490542338055),(1307,6494033123002691944583),(1308,7584178256),(1309,508966137896763471),(1310,22542136057878),(1311,62129185767492),(1312,876604),(1313,14314961665113761153068),(1314,66800715545551981398753420),(1315,1765472634030112814),(1316,67076786634811),(1317,491579),(1318,7584129060),(1319,3910998008641286946860),(1320,62129789739056),(1321,463924644199129120),(1323,30226281621526737112449030),(1324,137454927143102),(1325,58035376132517817715196052),(1326,14905203422929881440260),(1327,132504104698032),(1328,6778740821),(1329,7248584789),(1330,277330607695589446404865884176),(1331,1918569481602930360324),(1332,3099287203109908037636),(1333,22542136057876),(1334,12818202662),(1335,56629546958889),(1336,3288719382),(1337,1432212305764409390),(1338,88255311515560969450618884),(1339,131407076188294),(1340,6510207008),(1342,6778691661),(1343,9445818460808339390640),(1344,67707741920127233027129492),(1345,532539),(1346,6778658893),(1347,59380540940356),(1348,140753663484094),(1349,56631627014151),(1350,43985163067417),(1351,59380406452284),(1352,53331616120840),(1353,8781690628811129479310),(1354,56629211316271),(1355,22542136057863),(1356,184668476852469765),(1357,1085494518219399313),(1358,56628204453895),(1359,436884902144024601),(1360,118761685827607),(1361,55531042119757),(1362,118761685434439),(1363,135256105033916),(1364,135255903682683),(1365,33539064479766),(1366,7181475908),(1367,9445818460806795624557),(1368,10773348927599706152964),(1369,745532),(1370,135255903985854),(1371,14905446628855839596585),(1372,981902380337037398),(1373,132504104698001),(1374,6107603012),(1375,1108018015189344428),(1376,17181819073),(1377,55530034888709),(1378,56627600588808),(1379,56631627472937),(1380,2150190451166439119284305637031940),(1381,1108003719121911955),(1382,13221019656),(1383,9445840982105078423750),(1384,1153056760711733420),(1385,77380329338916698022387869),(1386,110620881945344067928195118),(1387,62129185620016),(1388,1126035160666005694),(1389,1085496166010273969),(1390,17181884651),(1391,9261364504478491115668),(1392,1108003719926571031),(1393,12684271684),(1394,62129185660996),(1395,2056300),(1396,35737349496864),(1397,986391683024453772),(1398,74357498236005667501834374),(1399,1548396),(1401,9445859000902171279566),(1402,1040450275608019076),(1403,8117490733720443977873),(1404,1085481871150817420),(1405,792713258406576263),(1406,15053002578593220976646),(1407,292768063793922070),(1408,14315123789751604518916),(1410,7969961814929628668051),(1411,927826195701170310),(1412,3800484178484821090336),(1413,6778798157),(1414,9039976579837755703462),(1415,13355319364),(1416,1085496168560468145),(1417,869298644079411240),(1418,55531042029576),(1419,1108009217821393049),(1420,1044961020786016365),(1421,8892375604549394137252),(1422,62128917299232),(1423,62128916791313),(1424,50780529785106249844572200),(1425,62129319985231),(1426,7248240693),(1427,972878684850651271),(1428,604184865318294815096062640276),(1429,7674638263315883761800),(1430,7600914337965114785926),(1431,73753367372096930460377261),(1432,7584096350),(1433,6198813158030546354216),(1434,9003074085041173471396),(1435,1247555376938336332),(1436,10219973651727947276364),(1437,6789108968389319204997),(1438,6198858189628169584774),(1439,6678478045741919027240),(1441,46734747541529),(1442,1319612970976264268),(1443,2150158270771006055183735801028612),(1444,1153050160420815005),(1445,70729281746455554384396433),(1446,11073847397),(1447,62126970576913),(1448,508967236401635345),(1449,6778691604),(1450,53332421566496),(1451,4362444832),(1452,52232909922324),(1453,72240106916522971331068040),(1454,633896029395852146904122220692),(1455,508962287592579113),(1456,436884899660742676),(1457,140753663148207),(1458,140750240473238),(1459,1044962120431952038),(1460,8449455562006065258644),(1461,140754267545831),(1463,140753663287486),(1464,123709823779009),(1465,1153054008711512233),(1466,8449478083853298245780),(1467,6678482547142590365841),(1469,292768063391268881),(1470,131398552535110),(1471,1153058960070369431),(1472,1108004270019068039),(1473,972895730904801415),(1474,118761685901447),(1475,17593863946257),(1476,81917643235378),(1477,8254898198),(1478,8633945524590595145900),(1479,138003206561927),(1480,534848433398153968827640119428),(1481,8449478080004202143892),(1482,184665178586120209),(1483,968373436022988947),(1484,1126035162276544687),(1485,9003056070092773687460),(1486,120960977617050),(1487,140751515803838),(1489,1013428677374484637),(1490,131957301805245),(1491,1108005919353659527),(1492,508967236401635369),(1493,35737685082148),(1494,8892253978219175354504),(1495,2597141),(1496,1062977070777794597),(1497,128108541542441),(1498,9445818460806795878576),(1499,74357424381469331744735366),(1500,10133848102),(1501,972895727280881800),(1502,1108005919353659542),(1503,508960088569397265),(1504,3172948079714691497988),(1505,1648379043718479911),(1506,118761685434515),(1508,35738289086496),(1510,119860593524820),(1511,8892384585358490443921),(1512,815235655193903188),(1513,707149264137011284),(1514,8301958157414907936913),(1515,2150190453282059294599408634609668),(1516,391841756427231236),(1517,47834460635158),(1518,1071984270166999238),(1519,1085495069048881318),(1520,4169428084752600719385),(1521,123709488111800),(1522,1842018980395655174),(1523,981897982155882520),(1524,981889732597473426),(1525,8634067104736090439828),(1526,120411020517574),(1527,8043640689438166761614),(1528,8187715629),(1529,8265105216507475050644),(1531,73752924623204367514050724),(1532,34156176271749637847810054),(1533,32038674249289996760563716),(1534,4026900517),(1535,131957436235919),(1536,3557179437),(1537,47834259144711),(1538,1153054010859167901),(1539,53332421533776),(1540,62127776063527),(1541,8187813933),(1542,55531914567716),(1543,10256777048638680662034),(1544,118761685328007),(1545,8634089656273022886021),(1546,262470492295739762521602695174),(1547,9002961468658854166676),(1548,1153054010859258001),(1549,247606143699950350403966746630),(1550,1008926177124515936),(1551,32039854985043494433767428),(1552,14905446628855973748768),(1553,60480052051990),(1554,454892702778335252),(1555,1067474069576982676),(1556,15906414724),(1557,1130538760830238870),(1558,9076870059187202670742),(1559,972895727280881799),(1560,1130538760897486998),(1561,7969961827022176043140),(1562,8818485031718827982982),(1563,6510092305),(1564,30226798337552225449451541),(1565,8560329705974398263431),(1566,1918569482702643314692),(1567,14610298741271156154444),(1568,130307229155533),(1569,262470492295739758670963064836),(1570,90713736257586),(1571,47832916992025),(1572,9076870067985174806567),(1574,62129185521700),(1575,74357830308926942525276326),(1576,9076870068535266394247),(1579,56630687957060),(1580,56628070391816),(1581,56629010014249),(1583,1108020212937572502),(1585,15772139606),(1586,56628070391825),(1587,97313691607057),(1588,1153058959534121150),(1589,382835107062530056),(1590,47830433603591),(1592,129208051638311),(1593,279807396018195551251155337262),(1595,137455464202433),(1597,13691822229),(1598,62129789771824),(1600,3959857172),(1602,35738289086512),(1603,391851653038546966),(1606,9999712309),(1608,51682885648403),(1609,13356220551),(1610,129207917781061),(1611,6778708053),(1612,55531914371117),(1613,968375085223280776),(1614,7932915196146931146888),(1615,436884902143983641),(1616,8670676863907626270852),(1617,1319612968828518444),(1618,262460819671553603842240454660),(1619,884827),(1620,2292187139941694766760776815820844),(1621,62129320009813),(1622,382843355748802585),(1623,1040450275608297625),(1624,126457663250575),(1625,43985162936337),(1627,218254736023561),(1628,32038674249289997230465028),(1629,17593863929875),(1630,32989308690468),(1631,4161232934),(1632,15089936610131060293671),(1633,1643872141999194156),(1634,454899299512557576),(1635,43985028849689),(1636,262460819450183666109136388100),(1637,508942496182009897),(1639,51682885672985),(1640,56630687809577),(1641,135805458374758),(1643,62126769553453),(1646,59377990492193),(1647,8188207181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d4099884f05a9 0xccc147826b035e 0x11241d683af118a 0xc4c012822b0bee) (w 0x84c02c82ff062a 0x201404d851d04c6 0x164402836f03d6 0xa5414c857c8457)) (q (w 0x18ac33284390893 0x211c28e82130cea 0x16cc2db868b0cb6 0xd9418a8313004a) (w 0xe74114809b0786 0x98c2d0822b067e 0x112e02c82ff03d6 0x199419881ff0871))) (q (q (w 0x9460086750896 0xd9442383150626 0xcfc34583c30cb6 0x26c28e822b073a) (w 0x16417f82630426 0x168411485b30b6e 0x854189405983d6 0x26e17f83ad118a)) (q (w 0x8ae607800b0d89 0xc4c02480e9004a 0xbfc4a4886f118a 0x1dec0488c9d0fe6) (w 0x5241d781af0f62 0x20bc2c381eb0b42 0xcc1f7426380b2 0x10e62d0843302c6)))) (q (q (q (w 0x2102225c05918c5 0x23fc1ef884d0b2e 0x16542c783f3083a 0x7c40fc88470cbe) (w 0x20bc0f585b50b66 0x325421044d780b2 0x1dec38b849304a2 0x19404780910112)) (q (w 0x23322d3c1eb0b42 0x17160e383df1172 0x181a333c3e1099d 0x1d9410f483984ee) (w 0x195a3b2c1c70a8e 0x16dc262830b0cba 0x213602c882f0b6a 0x213e47283df110d))) (q (q (w 0xbf42068c710661 0x16d42db865709e2 0x285a428c059105e 0x13241f08a67187a) (w 0x219e20a84c890cb 0x221e02c8a09105d 0x107425c806f14cd 0xfcc1ef88e516a6)) (q (w 0x18fc32c84f11082 0x20bc2d081490c72 0x1dea45cc7f300b2 0xcc405084d700fe) (w 0x16dc32b82fd032a 0x7a442045b78b6a 0x1954259832711ca 0x233432e85b6919b))))) (q (q (q (q (w 0x161c3d1801b1172 0x10f42888059105e 0x1f7c3f985270866 0x135c10f443383d6) (w 0x22e442080790392 0x132a21ec7f30cb2 0x16de2d0814910ca 0xcc442881f919a5)) (q (w 0x10f42db86350966 0x221c21987170082 0x1fcc02c882f0b0e 0xcc2219c7b10fbe) (w 0x18bc5c585b70092 0x161c1b286751236 0x135a21ec059105e 0x10ca2dbc5a112ba))) (q (q (w 0x4646504433887a 0x6bc5bd443d8b42 0x214620685948f47 0x16dc423843d0cbe) (w 0x161c4628c5b03e2 0x10cc18787b10682 0x16441785b50b66 0x15427844338fbe)) (q (w 0x213432486550e2e 0x26740f686590646 0xdfc08d8163063e 0xcec02c882f04be) (w 0x97e21987b10b42 0x1abc32f83b915b9 0x231462d84d7108e 0x16441785a1071a)))) (q (q (q (w 0x97c3f987df0896 0x58a12fc8230866 0x168419e811b0b4e 0xc442ae43b984be) (w 0x10ce4728b530c62 0xee43f9836f04c5 0x98e3d8880504be 0x9041c681f11189)) (q (w 0x22541b281bf0786 0x10f404482ff062a 0x168419f822901f6 0xf411b856e8453) (w 0xf7c27888410c72 0x131420f842107e6 0x2243bd87170926 0x58c032808f0122))) (q (q (w 0xee43f982290872 0x16441785b50b62 0x1684131833f03d6 0x4fc41187b104be) (w 0xf602c882f0b42 0x88202cc10911d1 0x119c30241eb809a 0x45c3a2422988de)) (q (w 0x6a44054237823e 0x13640258c3c84bf 0x88a131c4b510aa 0x8a446d43b98392) (w 0x10f601482228873 0x2f6a225c1f70d35 0x7ec20282210086 0x135e1f284c883f7)))))) (q (q (q (q (q (w 0x12d42c3c3df0999 0x137403581ea8b43 0x10aa0f5c12b0d4e 0x19ca2d3c6a714c2) (w 0x2ab42d345b18b8e 0x11ac51983df1546 0x8822d9c0ff020a 0x7dc03583370752)) (q (w 0x24c42d085b3152e 0x16d60988855096a 0x16de286850f144d 0x87a357c06b02a9) (w 0x1ac26e8717809a 0x19941ba477b825e 0xe4a3d8c6790ce2 0xa443efc6ef0e1a))) (q (q (w 0xcdc18282210386 0x7dc601806b0ef6 0x12d449885a10b66 0x19ca2d0c13110aa) (w 0x180442545b38cca 0x4c404081548fe7 0x202e2118520900b 0xb341104823884a)) (q (w 0x1a9c558877a905f 0x245a420c6e503d6 0xbf42ca83230be2 0x152c32d863703e2) (w 0xff4400843f14ae 0xd1c29084ff07f6 0x5243ff87a10cb2 0x137423583f301f6)))) (q (q (q (w 0x4c44208741199e 0x325c402810501fe 0x211e01e84b5061e 0x88c13a82710ced) (w 0x7cc18286f7156e 0x10fc3518a570c6e 0x13fc04083fb07fa 0x11ac42385210852)) (q (w 0x21043a08ccf09ba 0x201408280ff0262 0x211e25a830f192e 0x10aa0ecc1d90d15) (w 0x11ac401884d87b2 0x3fc098884109ba 0xc3c64b8805020a 0x333c28d84b50992))) (q (q (w 0x6b451e4865908e 0x4c44238865110f 0x88c13980d2908f 0x18dc18286f70582) (w 0x2d4290842909fe 0x1ac436981b503e6 0x10fc34d86a314ae 0xfec20983fd02ae)) (q (w 0x137423584c90102 0x41407f88410e82 0x2d61d184b5061e 0x34e10f8ab10441) (w 0x181c15b89f70d39 0xf64260842a84e7 0x211c05a851b0992 0x4c426e846b1082))))) (q (q (q (q (w 0x333c402810501fe 0x2d664b830f096a 0x4c426e841502a9 0x67a214c4b5099a) (w 0xa3450946b182e6 0xbf41828323122e 0x152421584ff0c6e 0xfec1fe86a30d4e)) (q (w 0x19643ee84b5068e 0xf43e7846b0fb2 0x137442a814907b2 0xb443034847896a) (w 0x3ec64b884690cb 0x10a43ce80ff020a 0x12d426480b50262 0x143c5cf84ac908f))) (q (q (w 0x32c29f8543154e 0x6d41ce86910cb6 0x1f6c0ab869b0da6 0xfec20a83fd09ee) (w 0x3fc082814909a2 0xe8c09884b509ba 0x1e7442387d706fe 0x12d426480b50852)) (q (w 0x30fc1fe88e88197 0xdd412683929173 0x1a6c351870d0e16 0x19945c58c030e1b) (w 0x111c3cb86790c5e 0xe8c06588b90992 0x4c442a84dd108e 0x1f74214810501fe)))) (q (q (q (w 0x2d625a830f016a 0x16a42d7888d1005 0x211e00b87ba8197 0x22e6553838113b1) (w 0x41c3f885b50b41 0x16d63dc87ea8b43 0xff450981f314ad 0x11ac29084ff1506)) (q (w 0x1fc43f181311262 0x333c2d088410e82 0x21c407f80b5020e 0x5442348cd896a) (w 0x16d42278b9f0022 0x13ec34884f70a86 0x16d601e87eb09a2 0x10ac23584671519))) (q (q (w 0x5242da880b0fe2 0x2104466839d0e82 0x21c408380ff0b42 0x168666780b5096a) (w 0x168408280750f89 0x13242ab87b08b43 0x1dec1358157035a 0x1c1409581eb00d6)) (q (w 0x30fc378842b11d2 0x41428d851d096a 0x333c3f8887101fe 0x14c20f5c4b509ae) (w 0x2aec3b444d7835a 0x14c43fa83650356 0x135c3f182730cf2 0x10ac2648443088e))))))) (q (q (q (q (q (q (w 0x41407f81eb1082 0x147425a87f110e2 0x168405a8ccf0a36 0x10a20f5c4b51686) (w 0x2d40f587cd020e 0x9ce1b885b0816b 0x1ee2214c5750c6d 0x75410e45758d22)) (q (w 0x16c61b485b28b43 0x16d61f083f5183d 0x2a62382c2cd1409 0x94111477b803a) (w 0x21403147b1803a 0x126421047b9816e 0x16bc2d686369017 0x119423686008b5f))) (q (q (w 0xad615a86f29083 0x2f72423c0b700c5 0x23362cb85e50a96 0x1bca476c7270a91) (w 0xad2496c2c3056e 0xdac65e42b58582 0x1ef4496821c8583 0x25760f9821c928f)) (q (w 0x25ee08481c51129 0x18dc331884d0991 0x12d417f85af1872 0x1a9c25a88e507ea) (w 0x4cc09a887112f6 0x266632d8884930b 0x2662515c3550c6d 0x18bc33849998d22)))) (q (q (q (w 0x21c405a826294ab 0x215425a84d9130a 0x215401384c890ab 0x98a42ac4b510e2) (w 0x98e25a84c9004e 0x16d24c2c33b063d 0x1c5a2dac3d907fa 0x10c10f4717808e)) (q (w 0x1c5e38b84dd0092 0xa0252bc4470c0d 0x295c2154035806a 0x194110428193e6) (w 0x29ee09984dc94af 0x316c2c082990bc1 0x18dc61c854903f2 0x12d417f842709fe))) (q (q (w 0x17946344a998eb2 0x2a9e11485c89547 0x10c20f4add8856 0x2bc6235846709ba) (w 0x300433c844715b9 0xdbc5418ab71566 0x2b763a784b50b5e 0x313a581c4ff0c6d)) (q (w 0x2d0632d854b0bca 0x106a5b6c1f90b01 0x251a5bcc46b08ce 0x10fc55981f90622) (w 0x1a8c27f8a990c6e 0x2f944bd810111d2 0xbfc2d78c0310e2 0x257437b4947896a))))) (q (q (q (q (w 0x6c4188836b056a 0x111c2988c010cf2 0xbfc21585210886 0x2a9c33c42b58e82) (w 0xbfc18981c10436 0xa4410e4a998846 0xdcc37b81f3118a 0x18dc3328a990622)) (q (w 0x11bc20f8b6d087e 0x251c15a846b08ce 0x1d3c36884c915ba 0x2f9434b86a311d2) (w 0x215405a88710202 0xbfc60185af12f6 0xa4446242b5896a 0x1a8c37b81f31196))) (q (q (w 0xc4c080836b06e6 0x300c15a81c7112a 0x12d417f897b0b5e 0x34c02484dc856b) (w 0x1c9c37183fd00de 0x159a465c00115e2 0x4cc50b49478b2e 0xa4010821e942f)) (q (w 0x1fd254cc9bb0d4e 0x2a9e3f687ef1682 0xf419d8979078d 0x2bc6166860695bb) (w 0x17643198a6d0d0d 0x2dee0fc8b6d0afe 0x251a5d0cbd909b9 0xf41cb49478a96)))) (q (q (q (w 0x99e01e8266872f 0x245a471c03d11c5 0xf445f4917807a 0x245601e8914917f) (w 0x262a4bec03d12f9 0xf4441498b807a 0x229601e88a49107 0x278a4e8c03d13a1)) (q (w 0xf400849e3807a 0x27b601e89ec8023 0x5a00ac03d0029 0xf44e64017807a) (w 0x2afe01e8abe939b 0x25e2569c03d15a5 0xf41964979807a 0x25ae01e896a865b))) (q (q (w 0x6e256dc03d15b5 0xf458841b9807a 0x2d2e01e8b4a9623 0x2d225aec03d16b9) (w 0xf44494b49807a 0x2f1e01e8bce9127 0x2faa5e5c03d1825 0xf45c64bcf807a)) (q (w 0xf601e88fc971b 0x18da47ec02714cd 0x1dec5334a7394e6 0x3b45398a1697b7) (w 0x9c54c86a703e6 0x30fc39588cb0e2a 0xf6428d851d0856 0x84c15a8855096a)))))) (q (q (q (q (q (w 0x1b840ea48cb8982 0x9d40ea4a738d72 0x12d446584c89533 0x4d41fe84dc9197) (w 0x8725fac4b517d7 0xd2c33a4c139532 0x18dc21f87150726 0x285c0f988db09fe)) (q (w 0x2fd453380ed1376 0x12d45ec84dd08d6 0x84c0f582b510aa 0xf6426080271196) (w 0xf2c15089148e2b 0x232e348833b15ba 0x1c5625a87150991 0x42a524c6651491))) (q (q (w 0x10ac35e89a501d2 0x1b8455846bd804e 0x299c35c871703f6 0x7ac15a84b50216) (w 0xd9455941fb8426 0x25e446586868d73 0x49c4d246e18d22 0x7ac5ed4ab182c6)) (q (w 0x26ec4488213056a 0x58a38ac71503f2 0x1c54265489192ae 0x1a445a44715896a) (w 0x2f6e00887ba92af 0x7ea5fac65910bd 0x7dc47e41fb90ea 0x19e243aca17066e)))) (q (q (q (w 0x10541b882231532 0x1c9c44b86df156e 0x2a0c28d851d187e 0x111c66e853091fb) (w 0x21d41c888fd0886 0x13040138bd909ba 0xad442a84b50992 0x21d638a821303d6)) (q (w 0x1438b8a730215 0x1cac58185208e2f 0x7cc12c86f30e76 0x1c5c53380ed1376) (w 0x9665ec84dd08d6 0x2acc33c844711b5 0x2a0c43a825906e2 0x2f6426e846b03f6))) (q (q (w 0x7ac15a84c9004e 0x84c42a84b50e2a 0xe4437b41eb8982 0x12d40f584ca83f7) (w 0x274c4c1867883d7 0x325c0f542598b76 0xad6021822083d7 0x2ab238ac6a11485)) (q (w 0x2d43c1471787be 0xddc44940b583d6 0xe7434883cb078e 0x1a44347883a8e77) (w 0xf946018c1490ab 0x1e14264887105fe 0x2d0c3c343e5896a 0x1a3c5b948758fc6))))) (q (q (q (q (w 0x260e37087d691fb 0x1eca4e9c2ff1805 0x119c51d4a739692 0x274c5f24a3b91b6) (w 0x12d44ac8982955b 0xdf41cb498383d6 0xf1a581c3cb079a 0xb9448a8b43872e)) (q (w 0xe5a581cb0305b2 0xdfc3d94c038702 0x305607d884316ea 0x3fc0a885b5083d) (w 0xc9432086789897 0x2dd40ef865906ca 0x23542948c4b0f22 0x3ec28d80b50672))) (q (q (w 0x313e25a84c907ae 0x77c2ce86591651 0x30543478b029653 0x132c05a8339189e) (w 0x1ea260acc97096a 0xce439d88331726 0x199438a4b9381f6 0x325c5c980b4989f)) (q (w 0x2e4e25a84cb182a 0x1a1c52f85ed12f9 0x30561ce868f05e6 0xa34332844718e5) (w 0xd944be86750cf2 0x6c415e86f698a7 0xa0462ac6d506d6 0x2f9447486a31836)))) (q (q (q (w 0x235417f89d31802 0x4043bf8c150f32 0x12d43c284c90212 0x312a62ec0b503d6) (w 0x30543fa88d50a52 0x317449481070992 0x2d425a851d0a36 0x15b431c89e29897)) (q (w 0xb6411d822f05ca 0x306c1b283c90962 0x274c1ce8b491802 0x1a443c281eb05fe) (w 0x1e4426483d70f1e 0x4043bf84b5016a 0x325c5c98c4b0f0a 0x2f6e00a8bda8963))) (q (q (w 0x2c643014c5d802e 0x3186158823b045e 0x314e1b28ab318a5 0xf1c1e682e5072d) (w 0xf242ec8c6098c7 0x314c631839d0d0e 0xf5c2358c150fea 0x1fb434884c91262)) (q (w 0x12c449481070fd6 0x2e4c05a8c971896 0x2d625a84cb096a 0x4e43a18b131339) (w 0x13d40b3816b164e 0x134432389830a4e 0x12d40f584cb01f6 0x182c30885668963)))))))) (q (q (q (q (q (q (q (w 0x19142f6897d14be 0xe7445c86870c72 0x182e3ce83d70d1e 0x6c4034c069083d) (w 0xa0436c8be50b6a 0x315460d46118202 0xbfc4e988e90d46 0x2354294861113ee)) (q (w 0x1324013851d0a36 0x7ac25a84cb0202 0x15240ff85809307 0x180c33784130c6e) (w 0xf242ec82b10c0a 0xe741b286a30d0e 0x1a8c60d836b0dee 0x1a4417f89d31802))) (q (q (w 0x182c3f089830fae 0x9c25887cd0202 0x12d43ec84cb0992 0x2d40a48c9703d6) (w 0x4f404787568963 0x1a441538a810482 0x193c1cb86850d16 0xc941be89150c92)) (q (w 0x77c32c8b751126 0x134442182510376 0x22c43d542a7867e 0x4e409e874509ea) (w 0x16e40ec460b89a2 0x15bc1db86490c9e 0x19645ba89af064a 0x2a04581860b03be)))) (q (q (q (w 0x13241eb88d50a52 0x3ec25a84d10a4e 0xf5c39641d9867e 0x2dd44d783650992) (w 0x76441981df0cb2 0xcfc07d86e1096a 0x76447e82a683b3 0x1a2a0ecc0fb067e)) (q (w 0xd8c09e86490ae2 0x23740b981a3034a 0xb6417882e51126 0xa9e1ce833f0786) (w 0x13d426e812702cd 0x149c28d84c90b6a 0x182e19f84b509a2 0x404305885514e5))) (q (q (w 0x182e07d833f0fea 0x1a3c179833f1139 0x2d425881d90c16 0x23c3dd460b992e) (w 0x59c0b58b270272 0x1842370c0fb09ea 0x5241ce83c30562 0x12d426488d5067e)) (q (w 0x306c13582808c23 0xbfc4e9831317ca 0xd9408081eb096a 0x1b8425a84c90c22) (w 0x147428d88d50a52 0x76419f84d10a4e 0x182c64b80b50962 0x182e158822883b3))))) (q (q (q (q (w 0x318c34882a70f51 0x49c44842a7867e 0x236c235846709ba 0x19d433c84ff088e) (w 0xa9c1b2833f0992 0x12c407d81d9096a 0x17342b540b5816a 0x1cb20ecc59d03b6)) (q (w 0x21c2153c9af06ca 0xa9c18f40b5816a 0x269440042a78cb2 0x12c63ff87cf0b32) (w 0x194c2dc8aef064d 0xf5c258856d0ad6 0x1e1c07d81310992 0x19640f587cf03be))) (q (q (w 0x2d43ff84b510ea 0x12c625a84cb192e 0xa9e32381df054d 0x12d44e98be51099) (w 0x3ec1eb82a70fc6 0x146c26487cf0ffe 0x18460f584b50a3a 0x68c0c683590709)) (q (w 0x49c3a880b102e2 0x269404780910112 0x301444188011562 0x3ec25a8b290f42) (w 0xf5c0ec87fd0d1a 0x13fc51888da8163 0x9d433b43858c56 0xd8a323c3131836)))) (q (q (q (w 0x278c0b9839f0c92 0x1bcc146826711ba 0x191c1b2836b06e6 0xf644418801070a) (w 0xbfc4e987a111d2 0x76405886c70202 0x12d426483d7004e 0x1a343ff81eb0f9e)) (q (w 0x12c430887fd100e 0x1602058c0b5192e 0x30e42a481ff0bba 0x13fc3378a3a870b) (w 0xdac37983850c6e 0x300447486a31836 0x9c1ec82ff13a6 0xf5c15387e30202))) (q (q (w 0x3ec05884b50992 0x18440f587cf0ffe 0x132c2588c97016a 0x224c1e140b1896a) (w 0xac430240b5872e 0x4400b8742854f 0xe5c44983ca870b 0x15261d08b628963)) (q (w 0x4f40628bef034d 0x191e31c888e8c23 0x23a233bc4b51559 0x3fc4f7815718da) (w 0x29c2363c6770f0a 0x285c1d988e9026a 0x2d5c37b46e18722 0x30fc363842a8e5b)))))) (q (q (q (q (q (w 0x146c28e84430a52 0xbfc34446c7804e 0x1e141b789d30202 0x7ac36384d707ca) (w 0x1324438851b0a3a 0x2a0c39643e5896a 0x18bc622856a8d13 0x1a22363c6750b72)) (q (w 0x1af410146898dc2 0x1450b89bb0722 0x30fc35b86eb0216 0x1ade013851b0a3a) (w 0x146c28e842b0cee 0x1af61b786788cef 0x1e5c33c83a71715 0xe9c5ec8b8a8dc3))) (q (q (w 0x111c3cb85310cf2 0x52433b46eb8886 0x2c425a84c910e2 0x11c26e467783d6) (w 0x3fc09581570d4e 0x10ac35b84b5035a 0x1324013851b0a3a 0x111c37046b7896a)) (q (w 0xc4a370c4b50992 0x1bac35b472d8c5e 0x132401381eb061e 0x1ade0588871096a) (w 0x2c435b867707c9 0xf9625a84c907b2 0x137233bc46b1741 0xcda35bc4b510ce)))) (q (q (q (w 0x1acc02686a10722 0x10fa375c10b14ce 0xe442a885770df2 0x3b450b89bb0c6e) (w 0x2f6426e86eb0aa3 0x236c27f8ca71816 0x1ce439a86888aef 0x9c5ec85210dc2)) (q (w 0x12d426484250846 0x132401386768847 0x1812212c871096a 0xa5c2d385c90826) (w 0x1344748a130e96 0x55c1d383ab066e 0x154437585a78d6e 0x2acc6058bd909ba))) (q (q (w 0x109446d84ff194e 0x1324013830f07ca 0x2c45418871096a 0x2acc60585a68aa3) (w 0x169e46d84ff194e 0x15de0a484250aed 0x12d426483d90aa1 0x19de2cc8b9a8aa3)) (q (w 0x300418985571835 0x274c17f86bd06de 0x12d426484cb0202 0x24c409885a68d13) (w 0x9c3c2842501fe 0x2a0c25a84cb0992 0x7ac34485770162 0x132c264802707ca))))) (q (q (q (q (w 0x2c42a88a83096a 0x111c35e842283d7 0x132426583e503d6 0xeb2058c4b50162) (w 0x7ae1898c1b04d6 0xf961b3836d0ded 0x108e3c781070fd5 0x1572212c5571181)) (q (w 0x2ffc0d345518a8e 0x99c32d839f0d0e 0xe845b2457793c6 0x1e6408387f48b4f) (w 0x1ade494877e8d13 0x1b8632d83a11731 0x1bae1d0839f04cd 0x15da39cc5d90d0d))) (q (q (w 0xe844d445778b4e 0xf8420d474b84ce 0x21361b483ae8f2f 0x19de32c81df0ced) (w 0x318c1bc83810961 0x99a258c69106f3 0x99a433c2dd05d2 0x1b6c0e9487582e6)) (q (w 0x12d413184ca911f 0x22c623b868084c7 0xec247ec171179d 0x198c28043b18aa6) (w 0x24a616887608aa7 0x98e0588ccf04c5 0x260e1b681cb0625 0x18da4d2c49516a1)))) (q (q (q (w 0x23942da8c390cc6 0x12d417f84d90992 0x21c413181010162 0x98e00a83848163) (w 0xeca1c2c5dd0c09 0x80a25ac3910576 0x15c0d145b5852a 0x5cc05a4871834a)) (q (w 0x2d41cb8870816b 0x3d607a81a2816b 0x21c6044813d02c5 0x90247ec13911f9) (w 0x310a4d4c2050112 0x4143534a1387c2 0x9d41894a3b81fe 0x2a0624d854094e7))) (q (q (w 0x2c2556c27103a5 0x2401f40b18982 0x2a40c64ab18ad6 0x17a62f4858e95df) (w 0x27ee13388dd13f5 0x256a51bc087146d 0x4e43a249139226 0x46c48b831e9627)) (q (w 0x15a401d8c289653 0x75c1334b518ada 0x245c191831f0612 0x28de1738a3696c7) (w 0x2d962ee81ff0af9 0x1eea5bac5c118e5 0x143c00b4b938272 0x30243764b998a1a))))))) (q (q (q (q (q (q (w 0x181c23486029737 0x2e862f9868a88d3 0x278a5e7c3ef117d 0x11fc5874ad195a2) (w 0x14345cc8bda961f 0x5525edc50f17b3 0x1940aa4be580da 0x30562ec859297df)) (q (w 0x30a60d38bff0d15 0x133261cc02913d1 0xa545274c3f8aaa 0x1722622c3351887) (w 0x1b5c37b4c4b9986 0x31560d58b1e98a7 0x22ba475c39f11d5 0xd9442e48af8352))) (q (q (w 0x31be4be83cc98c3 0x10162028401183d 0x3052638c20117f5 0xdb40e94c1587e6) (w 0x99a639c315062e 0x74a63ac2e705b6 0x1b743554c799946 0x320e23f841a98ff)) (q (w 0x7ea644c40f0b29 0x124c20f41fb871e 0x4c40838b609917 0x32561588222991f) (w 0x15ea64bc4931369 0x1fc47f4c9d8c66 0x23be0d588ee9943 0x2e5265ac9ed0791)))) (q (q (q (w 0x1742c84cbd8356 0x33362f8858e9987 0x2ab64828aad10b9 0x196c133803d1999) (w 0x25be171896e807b 0x2cd260ac1f11829 0x53c3c74b358b2e 0x37c14f82f8999b)) (q (w 0x121c297429f81ca 0x333e35183e4890f 0x1332669c06b02ad 0x1bc47f4cd58826) (w 0x336e15d83e499b3 0xc4a654c5db1951 0x1bc1104cdd8382 0x30c1568c8899c3))) (q (q (w 0x1a343e44c89818e 0x221634888848f93 0x1cea4fdc91713f5 0xce4581473b8672) (w 0xde619f83789607 0x184256ec69115b9 0x16a45ba46118026 0x32a62d58ca896eb)) (q (w 0x1f02644c2a51911 0xe7445c47c183fe 0x1c361a5870c9173 0x1842657c4f3195d) (w 0x44c47e4611886e 0x22e634788b891fb 0x2fe2140ca050501 0x1e460f4bf98b52))))) (q (q (q (q (w 0x1f40ac4c1f8916 0x2f40d24ce38352 0x106c60f841c99cb 0x187630e85e2983f) (w 0x68a673ca130999 0x71418b4ce982ea 0x67e0c1819e99d7 0x55a676c1ad0efd)) (q (w 0x2e8203dc07b0352 0x22c0b24ba18742 0xb1c15d86f899df 0x33ce22683ee99e3) (w 0x33d6074814b14cd 0xf643388d70079 0x306a5b1c11b16c5 0x2e4a67bc24f06ce))) (q (q (w 0x1c6c0fd4b93827a 0x33e624e853c8e37 0x336e1d78cdb0765 0x5d40cb8bcb01bd) (w 0x33ee05f81a6832f 0x65a67ec29d04cd 0x16bc37741978142 0x80c37686e9097a)) (q (w 0x7c63682710696 0xcd43e28949052a 0x4c417f8895188e 0x33fe05887e698db) (w 0xeba680c2cb0445 0x5c43a34d03835a 0x6460c881950142 0x334a682c4430839)))) (q (q (q (w 0x704003412f825e 0x6a45c34007838e 0x1e17f800699a7 0x5a683c4a31799) (w 0x12540344d0982f2 0x12ec26d40698366 0x1a5c359810c89b7 0x342c01283129a17)) (q (w 0x324625e8c909a1b 0x343e16682d10ecd 0x28d2688c0b701bd 0xcfc4384a35826a) (w 0x1b6636c81b29a27 0x204a4bfc5b912fd 0x2f443e481385fe 0x34560fc833490fb))) (q (q (w 0x34660988d1785fe 0x1572477c13111dd 0x1a1a1f1c1c907c6 0xc145fd455d8736) (w 0x34760988c869a37 0x17cc2ae4d1f83f2 0x25a41c687388abb 0x295a690c1311442)) (q (w 0x12845e64a578562 0x1d960fc87649a47 0x1782680c07f1a01 0x34963a989f9158e) (w 0x2f5a693c54714a5 0xa140164d298ef6 0xb8c133402d81c2 0x34ae6488d0a85c7)))))) (q (q (q (q (q (w 0x7ea696c01f03a9 0x34be1da83af058e 0x285a698c08502c5 0x1d40954d33871a) (w 0x176c200887a8257 0x1c16382884a9a6b 0x168a69bc9c30c05 0x6fc2b7856b0a96)) (q (w 0x181c11183d70b72 0x26d6167807f136a 0x24e269cc6510add 0x34344a4493983e2) (w 0x4ce09982b89a1b 0xae62d587c31089 0x1fce2d485ab0fe5 0x272c37a8297148d))) (q (q (w 0xfa215cc2b90f86 0x272e20f841b0042 0x29ea523c38f0ddd 0x2640ca4a7b897a) (w 0x1aac53d869a8133 0x106c20f80210106 0x1a9a53dc3fb045a 0x343269dc10301fa)) (q (w 0x11342b34d0d85fe 0x1dc5614d3d88a2 0x25a419785809a7f 0x33de1808cf69a83) (w 0xf746a1c0770839 0x148446d87370d36 0x137c25d85ab08de 0x4c4116893112d2)))) (q (q (q (w 0x103a1eec7b707f6 0x236e2c6858f00c2 0x1d8a498c0e91a15 0xd9c1894d45835e) (w 0x1bb437481cd0dde 0xccc09a89830406 0x73617f88c5142e 0x1442101c3df15c9)) (q (w 0x113c2998d478a0e 0x35260728195031a 0x1fce42584910fe5 0x16b62d685ab0af9) (w 0x15022f3c5e713a9 0x18fc27349d58d26 0x353627c84e89a97 0x87245ac8b50995))) (q (q (w 0x7cc6644d4f803e 0x35462dc888c9993 0xcd26a9c4470b91 0x3f40818cc913de) (w 0x1841064d5585fe 0x266a6abc58f0b1a 0x2b6a321c6430c92 0x27844c589d106ee)) (q (w 0x27865c0841093a3 0x35660ab8ae1083d 0x1fb26adc65d1109 0x1fa26aec8f30d52) (w 0x1dba6afc7e70162 0xf7c5434d6180fa 0x359623b86249ac7 0x359e1f985d91355))))) (q (q (q (q (w 0x2f326b4c92f02b1 0x139a5e6cab90162 0x542084d6b8ca2 0xf4c2734d6d88e2) (w 0x13cc29f4d6f87a2 0xf441e988609ae3 0x35d627985429ae7 0x14426a5c6391a95)) (q (w 0x10245ee4d778cd2 0x16ec60d4d798bde 0x740a94d7b8b86 0x2a0c3794d7d82ae) (w 0x10c5064d7f96ae 0x2836309815302b2 0x360646680611681 0x22ea66ec37319b9))) (q (q (w 0x133c26580430042 0x15fa6c1c15302b2 0x2a2c0ab8045008e 0x247454189b29b0b) (w 0xc140228bfa9367 0xccc19b8d7d02ae 0x139a5fdca1915fe 0x19c26c3c6490caa)) (q (w 0x1fea627c679189e 0x26d26c4c7f90162 0x198c5ba49b5892a 0x25f41e34d8b8cca) (w 0x363e58588969b1b 0x364630284950ee5 0x6fc3178d510ad5 0x35461b78319062a)))) (q (q (q (w 0x1f326c9c0b11035 0x36563f388f3198e 0x1d1a5d1c4a31745 0xb3463e4d978162) (w 0x404084822a9b33 0x11ec616422b85fe 0x366e0d3865d08f2 0x160202cc10100b1)) (q (w 0x132a6cec20107fe 0x11e40d04d9f8972 0x13c2583c4e9160e 0x1a1c32685eb0822) (w 0x10426d0c65d0d0a 0x246c2654da388e2 0x35d63488d749b4b 0x32de0a98cb702b1))) (q (q (w 0x215a2e2c1070b89 0x3926d3c3d90b82 0x36a61f78459089a 0x2a3a6d5c4831175) (w 0x2e52547c5bb07be 0x16ec52a4b958352 0x36be27982389b5b 0x36c63e385990e85)) (q (w 0x36ce0aa85870102 0x4146d68cc91b61 0x1cfc1ea85911b66 0x10bc21a83d10876) (w 0x36c6182863503e2 0xf8403b81050055 0x1b6c351809d03a2 0x7e435086f70d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1d74655820103fe 0xbfc1828a071b62 0x286419b83330c6a 0x197450881271716) (w 0x335c1e983d10e7e 0x13cc3af87470352 0xae1e983d110c2 0x19741e983d109e1)) (q (w 0x30740d68be71152 0x10bc21a843b0056 0x22a4278402b89a2 0x7463308674813b) (w 0x19d26d8c5d90d16 0x181430184831b16 0xea432e83911b62 0xae015838d074e))) (q (q (w 0x1cfc697837103f5 0x4140ab806d0d46 0x2844093815301fe 0x13cc3af802b07a6) (w 0x19741e887471ade 0xaec1b486f29b63 0x36c41d983af058e 0x4140ab806d11d2)) (q (w 0x13cc3af815301fe 0x28446b781270e8e 0xac1e983d10e7e 0x13e4273402b8cba) (w 0xf4c1e8809c9b63 0x36c404ec65d09a2 0xac32e83d307a2 0x3fc08286a28057)))) (q (q (q (w 0x36d60408c6a9b67 0xf440a485271b61 0x2f9a6d8c65d07a6 0x10d42688db11152) (w 0xf44278842f0876 0x1eea5f3c65d07a6 0x8ec39d83c918c2 0x245465a4c618d22)) (q (w 0x168c4da85f10eda 0x17dc6308743068a 0x19ac31d875f0e8e 0x20441ce8687110a) (w 0x2f9c60e84f30d22 0x10bc0158a2709ce 0xf4c1e8843b086a 0x221431d88bf0cba))) (q (q (w 0xf542fb8be7183a 0x10d40158a27079e 0xae32e842f0876 0xac3a282030e8d) (w 0x289e052818c8057 0xd841b981cb0e59 0xa4c1d58c4e97cf 0x19bc300860713ee)) (q (w 0xac6cb8ab8989f 0xae21d8435085e 0x19a4335803d17b9 0x2dac2f2859b0c96) (w 0x18b426e403d8d1a 0x2ae60fd83b289bb 0x318608a811d0eb5 0x1d6a6cbc11b02c5))))) (q (q (q (q (w 0x1d6a6d8c08b010a 0xec26dbc089011e 0x32921d8c5470892 0xd54404821b04d6) (w 0xc1d883b5075e 0x17844e043558a8e 0x2a140e7821715e2 0x225c33787590db6)) (q (w 0xd4400186f90d42 0x151c2248b0886a3 0xd44337855a8763 0x13fc1aa8c990762) (w 0x3f407686370b5e 0xd462a3815702a6 0x1c9a1aac1af12c1 0x10242f3480987ea))) (q (q (w 0x39423a80dc8bcf 0x2706166821c92c3 0x21ba542c2cd1909 0x2d945ba4b09988a) (w 0x311623b84e896cb 0x2bb2652c0811589 0x10242734cc39986 0x9bc1da4db98cbe)) (q (w 0x1b449b4dbb84ee 0x3cc07b818c926f 0x36fe1b58cc89b7b 0x230466e80fd0206) (w 0x370617f8335112a 0x24926e1c2ff1755 0xd6c0ca4dc580a2 0x110c1f4435b831e)))) (q (q (q (w 0x9b413583188887 0x37263468a7e9b8f 0x31726e5c71d0a61 0x5926e6c4a3093a) (w 0x4ec3dd4dcf8232 0x50c6b74dd18282 0x31726b7caf5028a 0x14fa6e9c49b0942)) (q (w 0x2f664c68c0517b2 0x10720f7c2e503dd 0x25f41e44dd587fe 0x37661828cc89baf) (w 0x376e1f988f311e1 0x31726eec1750349 0x129462e4ddf82ea 0x262c170897c9bc3))) (q (q (w 0xb0c30342e191c6 0x378e4ad87ec9317 0x1fa432e88b90f3d 0xc3407c4de58162) (w 0x179e32f85e681f3 0x10426f3c5cb128d 0x23a26f4cbed174e 0x357a6f5c07700da)) (q (w 0x5c428a4ded89e6 0x1eec5c981a102fa 0x113c06c808b010a 0x23346c0840e81b3) (w 0x1456286879e82fb 0x12a46f7c4370a21 0x16d26f9c44f1be3 0x1a6c19a83330dd2)))))) (q (q (q (q (q (w 0x2a3403686350972 0x1f9c35b81550996 0x31741f981270a1a 0x15cc6dc84e709d6) (w 0x197c6b7801b0f0a 0x317423986809beb 0x14cc6fa864d0986 0x11fc32f8df30a6e)) (q (w 0xcd26f9cd5f089e 0x37d631a84b91992 0x2c43f4865f162d 0x113c62e85030fce) (w 0x2c344da45039be6 0x7c42ab87ed0a96 0x88411189950c0e 0x1fd43e682cf00fe))) (q (q (w 0xaf41648d8e961b 0x181c31586630cca 0x2f72164c5bb12b6 0xb243f6854b0b32) (w 0x11cc231847f0fe2 0x2c3424e876908e2 0x11cc238849d0ed2 0x37c43fa847f0a06)) (q (w 0x14145b542c9889e 0x140e16485371ba6 0x2daa586c4d70fc5 0x1e145868d8f8d1e) (w 0x2c3632f8bbd027e 0x23cc55381d91679 0x35c20d83d707be 0x68413383f3081a)))) (q (q (q (w 0x4fc4a686e11266 0x141c32f85f70ae6 0x1f9c58684f901b2 0x10dc255847f0fd6) (w 0x140c28885050bca 0x35e6af82c9089e 0x368c02f80b70341 0x141c27c8bed01b3)) (q (w 0x6ac3b4849f18ba 0x14c4293844f0292 0x24ca0ecc47f01ae 0x3174283813f01b2) (w 0x1e1406b844f093e 0x37bc25540d983b2 0x366227852701b2 0x2fb2092c125185d))) (q (q (w 0x374c09281d99b46 0x1fac29b853317b2 0x284a092c0d701b2 0x12e41ff82c987ee) (w 0x1f426584cf083e 0x1f9c09287850d6e 0x374c5ec876909f6 0x1fac29b8533094e)) (q (w 0x1fbc23f87f101b2 0x21ac43040d981ae 0x31746b68473024b 0x35c22785370a2a) (w 0x35e06c844f1be2 0x36406b85331be1 0x49206bcd5f089e 0x2a7206cc47308e2))))) (q (q (q (q (w 0x50c3dd4125897e 0xb7c05e802c8957 0x140e08c879e805b 0x1332282c0bf18b9) (w 0x14560ea83e1004a 0x179a299c3d90991 0x21468845e78b2e 0x2c36240852a953b)) (q (w 0x2ca516c08d1459 0x12dc16440b3850a 0x132c267857f0972 0x58c07d870f0f96) (w 0x22419f80410fe2 0x8243f7805d03e2 0x30c0cf8b8c850b 0xb645c988710732))) (q (q (w 0x1e7c19f800d04b6 0xf0c17280b4833f 0x67c3cf897d067e 0x9040ed8396816b) (w 0x22419f80b50776 0x2d63cf8379050a 0x67e12481ef048d 0x2d40cf868f0b3d)) (q (w 0xa14044833f001a 0x30ea05ac79f06f2 0x1fb20cfc54b0b32 0x2c43f4819f0406) (w 0xa1405a81bd0fea 0x2d63f3833f0112 0x67e2a180d70a7d 0x6f608288bb0991)))) (q (q (q (w 0x288a0f7c65d157d 0x6ac3b48145073a 0xa16348819e848f 0x157a1bcc1450955) (w 0x6ac5c3439984e2 0x68c05f8dde8957 0x25f44814871834e 0x2bca481c2df13da)) (q (w 0x1a3c5444b3d8cd2 0x2e1e63a87cc9513 0x6c25eccdeb0e51 0x2fb6110896500fe) (w 0x2fca6efc4e50d15 0x11641f74df1867e 0x16ec6ae4037806e 0x16ec35444598fda))) (q (q (w 0x9ec67e46a987be 0x18bc66e4cfd86b2 0x7c44a4d5d91c2 0x1ac24a0c9410206) (w 0x16921cac9ed072a 0x164c2ca86b18a96 0x17f41f9822103e2 0x2041098cc7083a)) (q (w 0x8842ec8c488b27 0xcda6f9c2cd1752 0x37de62c81f90752 0x103a15cc5730571) (w 0x1964597440f95b2 0x1d5e015875695b3 0x19640f483eb0add 0x37e63358972965f))))))) (q (q (q (q (q (q (w 0x20be3ea882f1061 0x2fde32c81e517ed 0x37ee08b811f0ead 0x1f4c6fec0b10fa9) (w 0x8844e289d69bff 0x1d3c6a946c38d86 0x154e25b8552938b 0x19e41488445112d)) (q (w 0x2d5c54183b5075e 0x11c022893e888b 0x275e19d83c2927f 0xaa698c13d1a61) (w 0x19640f483230616 0x18d45f54e01863e 0x201c01e87ce9c07 0x2f0c43d4e058ffa))) (q (q (w 0xa7446e4bc39392 0xcd214ecdc916d6 0x161a2dac3330b6a 0x1b8c34b8db30972) (w 0x381e03680770db6 0x15e43f7854b1be5 0x107c5d48d9507e6 0xb344b280810426)) (q (w 0x164c2bc87ee9be7 0x36ca2c9c5f70bb2 0x2a0c26586f303ea 0x1b8c36f86f1096e) (w 0x1fc413a8a990db6 0x1b6c39785e283eb 0x28ec3ac472f83aa 0x7dc1978a1502aa)))) (q (q (q (w 0xa5c3978271075a 0x8f44b281f50c06 0xf841ec8b15059a 0x20420f8483083a) (w 0x7d6166808118b2 0x104c3f7865f0b25 0x164e30186070af2 0x15e46f9865f0fdd)) (q (w 0x1cbe16689650bf2 0x1bd451d84b70999 0x101a50ac71f0e46 0x120c2098a1518b2) (w 0x164c39786050916 0xb344b281f5009a 0x2046af80b10fe2 0x6f426741f58f0a))) (q (q (w 0xd3c2918552837b 0x1bcc54a8374869f 0x17e42bd8633069e 0x170c05887f10922) (w 0xaec1c24553994e 0xdd2397cd7f0b27 0x54446a872f069e 0x170c33a8553083e)) (q (w 0x1fc42138ca70cc6 0x28ec3a088e90162 0x41407f8db30e16 0x302439782d2869f) (w 0x160403e815113ee 0x176c20f8a8d0c0a 0x1fc41a7842b0906 0x3fc4748a3b1b4e))))) (q (q (q (q (w 0xd3e6d98701020a 0x19843158b7d0d15 0x154e26287ba884f 0x1572380c1730349) (w 0x1274683455d8d22 0x1d0632f8d6e8e5f 0x274250ac64b1bf1 0xe4457f49d18d26)) (q (w 0x2df62608d7e95ff 0x111251cca39189d 0x84c4da44458982 0xf5c36386bc936b) (w 0x9fc0ca46c786de 0xd6a01ac03506b6 0x355a613c009184e 0x313e311858f0536))) (q (q (w 0x341e346866916d5 0x163a4eac50d13a9 0x196c32588dd0536 0x35be25085408537) (w 0x196c34389390b1d 0x35fe00887569273 0x18da6f9c17502e2 0x20722d7c5af11da)) (q (w 0x4b451d48ed8162 0x32ea6fcc15902ae 0x1dc03686a71476 0x9fc01f4cbb9bf2) (w 0x113c226835b032a 0x156e135855a84ff 0x2aaa384c7090439 0x4744c2434d869a)))) (q (q (q (w 0x382632e8b809557 0x7a40ef8cf3189d 0x251c59a854b0cbe 0x552679c6590b2e) (w 0x30ca705c075020a 0x13cc4c9816900aa 0x207a4c9c13f1b5e 0x37ac3794e0d8162)) (q (w 0x3836706882a9c1f 0x692708c10719c5 0x25540b8818d19fa 0x97413082f892ab) (w 0xa5414c858084c3 0x384e06c854285f3 0x385629f844f0a85 0x1ca445d8deb1ba9))) (q (q (w 0x375625b84b9117a 0x23724f0c9e11a95 0x28ac50c4e178be2 0x1a8434b830501de) (w 0x9413a8a750db6 0x28ae2a38551150e 0x142e0ba850d0a15 0x95c127838f17f5)) (q (w 0x103e207897284af 0xf2a5fdc86b1421 0x99a70cc2f3067e 0x19a43424e1b814a) (w 0x387e22e80e09c3b 0x29fa49fc043127d 0x18ec56f4a7f8d1e 0x305e31f8c1695bf)))))) (q (q (q (q (q (w 0x132c25b84b91425 0x4ec5e24e21899e 0x36b416b4bc589e6 0xcd41358a7101a2) (w 0x32ec0fb8221043e 0x10ac47489ef0e06 0x28cc47884650e52 0xf7c4168a7d14c2)) (q (w 0xb5e07f81050102 0x2e540ab804b1475 0x119421584990352 0x23c453e8a611466) (w 0x2a3c381c08107be 0x17143f48111105a 0x31f43814b958a9e 0x2adc3798965052e))) (q (q (w 0x36cc4748b9506d2 0x17143f48111105a 0x3fc0408cc50a9e 0x1344174b95820a) (w 0x20b438188f10bee 0x44404083df0426 0x2e542a785c50fd2 0x20bc3548702905f)) (q (w 0x17143f48111105a 0x2bf216bc2d70a9e 0xb5c5a945c59476 0x54c095815885af) (w 0x20be15f8ae88257 0x14b428d89f30a61 0xa2422f85d693e7 0x117e66087588513)))) (q (q (q (w 0x1bd46f58d05083d 0x17862f087530eaa 0x1a1c6e988d90539 0xa7634685e51a0e) (w 0x1d565d38b8318b9 0x2ba662e841112e9 0xa163f582850fc5 0x17142a2804115d9)) (q (w 0x116447885590906 0x84c2d288f31b2a 0x197c05885bb0bee 0x1fbc6af854f1bb6) (w 0x2a42576c7850fce 0x312410f43f587ea 0xf8e1f181c90a8a 0x1a02171c2ef05c5))) (q (q (w 0x18fc4f042ef8c76 0x12745d38ae893c3 0x1bda548cdcd0946 0x6b42964ae99b66) (w 0x2e5622d851095fb 0x2712624c42d1bdd 0x172465349c58df2 0x252a660c74f0856)) (q (w 0x1b74609494b814a 0x331625c810a9827 0x10843918465080d 0x1c8e0a68a3b083a) (w 0x1dc703863114e9 0xaba682c1590b0e 0x1e45614d958be2 0x1e41f983e29587))))) (q (q (q (q (w 0x267c27843e39586 0x2b0e01b828a933f 0x33ba297c4810a5d 0x6bc28c4dad8232) (w 0x111622285308a33 0xa4e14782930b01 0x240a6edc2f90766 0x37be06e80df01ae)) (q (w 0x1f9a711c2b10479 0x2b342304de59bca 0xcd4570857e959b 0x2b8631a84b30c62) (w 0x135c2988c3d1bed 0x37de1ff8413082a 0x2a543388c0b1389 0x37dc2bf86330c56))) (q (q (w 0x132c47284c90ef6 0x2a0c3f881f915c2 0x239c4a3457f8fce 0xa8c345863b0cc2) (w 0xf5c2cb854b1aae 0x239426487ed154e 0x1fbc2f285f70fce 0x2a9e1c886a0938b)) (q (w 0x354c66487490662 0x313a6fbc3e107be 0x165c2a588cd161e 0x24ac44b4c4f8bca) (w 0x33241988391074e 0x313c3f68a7d07c6 0x19c460585b91bee 0x18b425b84b91236)))) (q (q (q (w 0x1fbc2f289c50c6a 0x17dc3f8865d0afe 0x1f343f38a831abe 0xf8e3f58de50fc6) (w 0x13c407d83f31121 0x21ac43f813f16b2 0x294429585d908de 0x1fc40fa84911b4e)) (q (w 0x1a5432e82cd0162 0xd043f187eb0fea 0x1f341f187e71abe 0x18d425c8c0e8aff) (w 0x7dc03780d29123 0x10f2037c6df11d2 0x1b5c5f6443d8042 0x1c541ba82b70e16))) (q (q (w 0xd32495c7f10f7a 0x7dc0f9871519ea 0x2acc5ac83e11256 0x14ac29887f1157a) (w 0x1fc443f49c58922 0x19943774bed8a56 0x24ac0d886750da6 0x86424885310fe2)) (q (w 0xb3c15b8901083e 0x27145f6822908d6 0x24ae248852b0162 0x24ac4c5c5c31315) (w 0x15fc1d18da70922 0x1fac3f383e30fea 0x127c6f043e38f9a 0x15fe3478e18893f)))))))) (q (q (q (q (q (q (q (w 0x39407180a70a09 0x107a282c2f50122 0x14121fec3fd127e 0x1a643dd449f893e) (w 0x1eec07a81628a0b 0x134c70d40f59726 0x31d4295847f01ca 0xf8c048813f11d6)) (q (w 0x1fa43cf85190ed2 0x1fd2269c7eb19fe 0x1f8c1ce857f1662 0x134e1f187eb09a6) (w 0x28b4282c3790a09 0x1da43cf839d05e2 0x14ac0d5824708fe 0x1fa41f187eb0a5a))) (q (q (w 0x6ae269878519fe 0x1e140d58afd0fc5 0x36120d5c7eb09a6 0x2b244748cc10c66) (w 0x2d5c5418b7d0df2 0x134e6c180ff020a 0x134c1c887c10765 0x22843fa832d0fde)) (q (w 0x119c43f8ca70b72 0x1fc46e584d708fe 0x6b40d58cff07c6 0x1fac3f187e70f0a) (w 0x134e46a87ea865b 0x14a43388a390cf1 0x24ae3f581ab09a6 0x141667f85050fd1)))) (q (q (q (w 0x25f414588750325 0x28406b8def017a 0x141404681e1145a 0x24ac2dc85bb0fda) (w 0x134c123879f073a 0xf8c62a876905e2 0xcb467f87e90f0a 0x379419642478fd6)) (q (w 0x1fd2123c2470fea 0x154c278432d89a6 0x374432e84790176 0x134e1238cff0fd2) (w 0x134c62e84fb10fd 0x254c51680e5014e 0x124c3b4809105ea 0x372c298847f08ce))) (q (q (w 0x1fac3f8879f065a 0x91c3f381ab07c6 0x46413f432d99fe 0x11d447e84a90f76) (w 0x28dc07280dd01ae 0x24434a8577014a 0x1fa409f88eb18ea 0x1da43cf824719fe)) (q (w 0xcb43f587e3035e 0xe746cd427f87c6 0x140c07a4475827e 0x1fa409f839d02c6) (w 0x9fc05a833f19fe 0x2b2a07ac3e3048e 0x107c6e887bb07e6 0x2d407a8065011e))))) (q (q (q (q (w 0x91c32e83e304fe 0xcb42948cff0fd2 0x379405ac7eb0356 0x1bac06b8b2a81eb) (w 0x4fc2618ce91242 0x1e7c04882f5093e 0x3d43f181af0ed2 0x1fa4123832d016a)) (q (w 0x2d63f583e319fe 0x2c43f484f3033d 0x2d434680f58fce 0x6ae6f680b4833f) (w 0x165c3f687030fcd 0x2d429387f1053a 0x67c3c287e30bee 0xfcc50842478f9a))) (q (q (w 0x49c0988a250fd2 0x21ac19883370c66 0x277213fc1f9143a 0xcc432e8a110c9a) (w 0x4c41f986330fd2 0x308c2c0857d024e 0x7e43c2827f0bb2 0x1f3434682470fde)) (q (w 0x6f2123c19f016a 0x21ec1fb87e711e6 0x1fc42a785471616 0x1fbc6ce819f0f0a) (w 0x2d434689e284ff 0x14c108429d8cba 0x16740ed82430496 0x9fc3f6421185d2)))) (q (q (q (w 0x67c1a1829d0422 0x8462f685d9048e 0x1fbc05a852707b9 0x8446af427f8fd2) (w 0x67c13f87848423 0x1fb46b187e6833f 0x189c312859d0b72 0x19ac33488671ba6)) (q (w 0x8440cf865d0d02 0x1fbc12380b50d1a 0x8465308cc0833f 0x2d4123803d033d) (w 0x4b45f2403d9bca 0xd12123ce21033f 0xf241e3866b1126 0xdd213fc39d110a))) (q (q (w 0x1bc33a8707069a 0x382c4c5815501fe 0x1fd40fa8aed0102 0x278a037c149007a) (w 0x357c32e856b03b6 0x2e745bf8932853b 0x31741f986690986 0xa741eb844d0836)) (q (w 0x17642f886010b72 0x152c2cc89391af2 0x1f9c03787cd01ae 0xf43fa865d13be) (w 0xa7623f85731abe 0x181c1368e07039d 0x2a3c62681050842 0x1fb422c88f30b76)))))) (q (q (q (q (q (w 0x11fc3f3806f053a 0x357c32e89df0ae6 0x2d2037c03d0fea 0x1bc3c240f581ea) (w 0x24843cf406f81ea 0x334c3b48dcd0986 0x1a443f18d5f01ae 0x373a14ec0b500de)) (q (w 0x4fc3a08341011e 0x1e143cf832d995e 0x1bc3488539053a 0x2d2037cd5f016a) (w 0xa766af865d1522 0x1bac3e681db0add 0x317461481f9089a 0x193431f865110c6))) (q (q (w 0x1fb41f98471177a 0x16ec6d7813f162e 0x1da416886070b72 0x149c0d58285053a) (w 0x11fc6af865d016a 0xf43fa806f0fde 0x220466987e2850b 0xa143c280d7016a)) (q (w 0x35e037829d0ed2 0x1f8c33a836504fd 0x277c142878519a6 0x197405a80d70a72) (w 0x127459e42859abe 0x14e414287691b9a 0x2d401e806f01ae 0x2cf2037cd5f0cba)))) (q (q (q (w 0x10541a740d7886e 0x1fc40368e21037a 0xdd2142c03d0fea 0x36cc38586f70b26) (w 0x1fd43f883ff0826 0x8041a7429d807a 0xd3e01e87f510c6 0xd3c1ff829d0379)) (q (w 0x3174231828502aa 0xd342e1879f0a1e 0x369c2a086750ce2 0x1fbc03787f10fce) (w 0x1fd44ef80f50f0a 0x2d46af865d01ae 0x166435a4285807a 0x24e42ca868710d6))) (q (q (w 0x152c32e85ef0812 0xa745ed879e853b 0x2d44ef85411bc6 0xf43fa8d5f0cba) (w 0xfb21f1c28500de 0x175401f86510ad2 0x8bc11d88611a96 0x39423c834105ce)) (q (w 0x464050895102d6 0x1d5462e87bb0116 0x14f43cf850f0a1a 0x2d401e81ab178a) (w 0xfa117cd5f0cba 0xde4050808d03c2 0x1fbc1a783f309d2 0x357c0fa87cd0b32))))) (q (q (q (q (w 0x13241eb85350fc6 0x1fd426586b701f6 0x1a441178785007a 0x22fc03780b507c6) (w 0xf5c35b850f11e6 0x12cc32884c90996 0x1bc348822f0c7e 0xfe05a83e3007a)) (q (w 0x7d44a7894d170d 0x143462e80bf08ee 0x197401e87f50a1e 0xde43cf80b51abe) (w 0x197401f887309ce 0x1a4411787e31abe 0x2d41f1853500de 0x166458c403f8fce))) (q (q (w 0x17645ff84590c06 0x253407d803b0072 0xac41738c7506b6 0x2840468a2d01be) (w 0x1fd40fa87cd0cba 0x357c3f387e3007a 0x3ec5f7403b845e 0x5c4052818f01ca)) (q (w 0x2dc05e87bb04ce 0x69c4a286ea869f 0xde44758c75069e 0x1e7c0fa87cd0076) (w 0x8bc3c2803f0fce 0x357c1f186910fc6 0x1bc01e87f5016a 0x13cc6698784807f)))) (q (q (q (w 0x1f8c01f87690a7a 0x2d46af806f16e2 0x54c07f87e680df 0x1c403386f311d2) (w 0x55c12b8aff0636 0xfc3b487f10352 0x19ea033c03d0fea 0x1eec08c8daf027e)) (q (w 0x1e7c2878755092a 0x19c3c281ab178a 0x1fd46af865d016a 0x1bc01f8769007a) (w 0x317414e8284807f 0x256c3f6850f0a1a 0x1f8c348865d13be 0x1bc05a8d5f007e))) (q (q (w 0xfe3cf803d0fea 0x32ac3c2812d0e45 0x1fb4479845901ea 0x1f9c268803d0fea) (w 0x1bda033cd5f007e 0x52c6d9884d096a 0x383c0ac406f825a 0x2442038c84d096a)) (q (w 0xeb41b2828b0b72 0x8bc1d58da4845f 0x2940ed806f00e2 0x7d43b487cd05ce) (w 0x1bac3f1826904be 0x3d43c28a19073a 0xf43fa87f100ce 0x322033c03f0fce))))))) (q (q (q (w 0x15040d38dcd00b6 0x11dc62e850f0b4e 0x1a1c326866909e2 0x197405a80670d0a) (w 0x19e01f81271abe 0x2dc0b8803b0f75 0x69c0d1850f0946 0x1a4401f812710e2)) (q (w 0xfcc56640f5816a 0x131468484f10ba2 0xec07087bb017e 0x357c01f81270cba) (w 0x29433e80b50d22 0x2ef201dc0f50dd6 0x197405a8dcd0a72 0x8be01f81271abe))) (q (q (w 0xec3dd80bf1731 0x28dc1178a2d01c2 0x31d407a86eb014a 0x1c43e688eb029e) (w 0x1bc0fa876908b2 0x1fc40a48a1904be 0x1fd434887e319ae 0x49c3f38067007a)) (q (w 0x168a01dc0b5007e 0x22fc0b38165047e 0xf5c47980fb0812 0x143c26484cb18ba) (w 0x2ef427487e7007a 0x1944259863f0cba 0xfc09381ab10e6 0x33c0b51abe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2150150837085292667578302660231172),(4,16108069005),(5,220453289377796),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,85771705958532),(21,80273342496881),(22,62871669760841434258440337),(26,66498004439269212054331540),(27,1613965),(29,810734248750645273),(30,16174710836),(31,12080021526),(44,1787975784867209222),(51,995394484232724532),(52,87046828408798008286838791),(61,292756517445353489),(76,990895282651824141),(77,292768064666509353),(78,968358042323173508),(79,1207024626471903236),(88,712789),(89,918838238302544004),(90,15033860148),(101,12885778485),(105,88255274414892394825711620),(107,1153056760645075163),(108,1153040266292764879),(117,1270061829666062363),(122,9482482236782493704244),(124,7748474768760792842387),(135,508950742586228783),(136,8412530502476195242009),(144,85772108734599),(146,56631425908743),(149,15089828488004130512916),(151,391835709717291015),(153,218258896773124),(182,54431530385428),(188,1126020867819806867),(190,1085494519158980814),(200,66497856761722834489753684),(203,68007870329103000978653317),(207,1677885447),(213,119309092462644),(219,1085491220020134095),(220,132504104665269),(221,1031430430090764457),(222,32039670517602760693850118),(230,2150187988283678254020764377661480),(231,10773132750418941878276),(232,2056252),(233,10773348923201055662084),(234,10773348927599370608644),(236,8486488680986473799814),(245,2028401911310838193864330094723078),(247,132505581133996),(253,1819512527936544812),(257,7584129109),(263,67627347927078),(264,1010192925890939131861572091948),(276,62128782958640),(277,25995041347459373445849094),(278,6912925703),(283,8412530535465772695652),(284,118761685827737),(286,26391030824985),(291,477428294980149268),(296,1031423831812808851),(298,1085495068847775951),(299,292766413519790102),(300,828761847171522661),(303,508942496181723153),(304,1080969476235993256),(305,981897982156013608),(306,1080994767486582974),(307,12483674284),(313,67076987822125),(319,77380329266836563928973464),(320,123314603001751481291939888),(324,15906668685),(329,56629546852399),(333,9261337509272361509036),(335,594274090083926928477748560008),(339,97314363261008),(346,216195324652478471),(348,33853723433401847286186060),(352,3959857188),(354,1080994767486582847),(356,262474421489152473253202247686),(363,7895661374394757095449),(368,1153054008711512221),(369,132503634845841),(375,140753999143150),(380,56629546967087),(381,8855513613009849483408),(385,262461424171356899302904479748),(399,846777897163456660),(404,828761848849604741),(405,118761685434451),(406,571996308197160829222080716953),(422,4094124054),(424,17115859204334154003858513770737483795),(426,436884902009708561),(429,66498004439271410540642444),(431,619043772936270746787901751446),(432,67077793030189),(450,508963388110798895),(451,105565801316508),(452,14610298723676822290476),(453,1013430876934627527),(458,7121240435907661799566),(459,12953575596),(460,486444289657118765),(472,463926291318824992),(476,454889953395015685),(487,108311694327940),(488,109411205955716),(489,116008275722372),(490,124804368744580),(493,2190762711011701818879266796191788),(494,56631291994137),(498,14905446628856040955950),(503,13691822212),(504,15302434948),(506,53332153065480),(510,5839126535),(514,262474421489161483201370275844),(519,41543364913037729693884424952357372038),(520,126457663250566),(529,8264952076524132671509),(530,490947889351589941),(531,1107989970193014854),(532,4501505510174121058354),(533,1837526928123871308),(535,112709740839044),(537,454910296172503093),(538,113809252466820),(540,34156065546254697680699440),(541,120406322233476),(542,37936372719621),(543,224307217989731),(545,11953940565911451246596),(546,3579073717151432409120),(548,56631426015279),(549,1769937196162367492),(559,13540410107939457957927),(564,62129655373872),(570,118211393101977),(579,436900846203306001),(582,9076807008793224478870),(583,53331481591825),(588,277330608876325199904686833680),(597,53327991848977),(599,131956429430928),(600,1013416031379857565),(602,62126769430560),(607,56631425687559),(608,107),(611,8560158544446727987336),(619,53331683188761),(621,51683154124822),(622,67625804152854),(628,118761685827734),(631,126456656355462),(645,1126023616599310493),(649,15034196124),(650,88255274563533723457126437),(652,53332622712849),(658,436884902009765913),(663,53332622827552),(665,5704925261),(669,1126026915469590718),(676,17181843631),(678,15436906723),(680,56631627382820),(685,486444291670286381),(686,123708951240879),(693,1062977070777794724),(696,131401304367238),(698,1013430876800295064),(699,140753595891862),(703,1085473625820438681),(707,55531042127892),(708,7969862727489610219653),(709,13355786320),(720,722987208006830026910370938884),(723,17181302934),(726,7181492262),(727,302088200883787143912926838834),(728,7248289851),(729,7248248891),(730,10847144909993683369990),(731,8302030241949530955840),(738,252565763055637102942576877574),(740,13429734148748914294828),(745,131957302001836),(746,131957301805228),(747,130307430383788),(752,2271904730337563426943317527699474),(753,1648378493358686254),(755,1085494519158989007),(756,74357830281905344559308966),(762,1080995317645164718),(773,97314363138127),(776,113809923711111),(777,55531041660933),(778,56631627604047),(781,262470492037476332243771572268),(782,33551602663459632861003820),(784,6510190624),(800,59243969834169126936748056),(801,1112493574183149725),(803,1112492474403037332),(819,5704417285),(827,1040457421158785193),(833,2398355985748044619813),(835,17181819070),(836,8855247886883912065045),(843,213856219611140),(844,104464141959315),(845,216055242866692),(846,486423947618140204),(847,1107989968850485286),(848,1751958533056086060),(849,222652312633348),(850,3318039),(851,224851335888900),(852,62129185660948),(855,184661330094096391),(856,1080992019177562280),(860,1548379),(861,3318037),(862,7248289845),(863,3186967),(865,8855301930081587634214),(867,1044961012262379573),(868,3350807),(869,3219739),(871,3318043),(875,3318049),(876,1842025026367455248),(878,3219749),(879,3252517),(880,16779108527),(882,3350821),(883,3186983),(885,1564844),(886,30829305680793252013326340),(887,1769972931565568044),(888,1751958535203831884),(889,1783483730447679532),(890,1769972933713313868),(891,1819512527466643500),(892,1842030525603495980),(896,104466155282574),(898,131948576514089),(900,225205822643552292),(902,19345137678335519978733572),(903,84122639433780),(904,140753998692475),(906,32038895677780574549164076),(907,7181475925),(909,1463728157374275628),(910,5704917069),(912,382828510462550021),(914,1806001730732277836),(915,1824016129241759820),(916,1783483732595425356),(917,218259904036963),(918,67623992074276),(919,1013429776952729684),(920,454917444138770437),(921,56628070391833),(922,3318111),(924,17181425775),(925,123708011618473),(926,9194569796),(927,80273342496875),(928,127008090284164),(929,756685010740740136),(930,1026900988382969956),(931,80273342496852),(933,102266125336711),(934,277331515939669833294834925612),(936,864771401797632064),(939,131951194325124),(941,963850593599782998),(942,1035908187637710950),(943,684627416702812184),(946,477438192128532521),(950,657604719426961424),(957,22542538678277),(960,454892702778163205),(964,1008886589873487968),(971,46734613463045),(973,132506252443793),(977,436884902143926289),(984,26391030702085),(986,47833453633555),(987,56630687506451),(988,7305658334849832984711),(990,4094124070),(991,60480052248614),(992,6912614447),(993,60480052568151),(994,47830433693704),(995,1026940575633997924),(996,1085491219684073617),(997,6644473876),(1000,77380144857964065217847501),(1007,3910998008641085620268),(1010,8449437547607555735699),(1017,16107004001),(1019,62129185497105),(1026,47831507476500),(1028,14942340130749100425287),(1029,2271892347914856024107295610896392),(1030,508929300297359377),(1031,1153059506068365489),(1032,140751918342328),(1033,55529364168745),(1034,508962287257034793),(1035,604171565363247440830805516309),(1041,192420978090061),(1047,35737148137504),(1052,508950742452011053),(1056,62129655373895),(1059,7305658333200229924999),(1063,6778691620),(1064,74357719596934553157288071),(1065,90716488089685),(1066,141300197097568),(1067,7248453700),(1068,113260906021007),(1069,382838957635182617),(1070,46733271146521),(1071,9002880402216092672153),(1074,508966136890007569),(1076,47830903496724),(1077,17181819091),(1078,51682885484569),(1079,4161183766),(1081,118761685926038),(1083,846776246285262988),(1084,84122774044756),(1085,60480052568134),(1086,8892186424225972928657),(1087,3911137635074820390988),(1088,123709823844545),(1089,140753663484076),(1090,137455464095937),(1091,436884900734509078),(1092,833265441161150488),(1093,262474118076930293647676858374),(1094,67077457584181),(1095,14315123785353289572356),(1096,10256777061285279285272),(1097,106115355779241),(1098,3557064724),(1099,32039854985043497118449708),(1100,9002857885867424587923),(1101,77380144655278989490192553),(1102,140750441873584),(1103,12953239694),(1104,62128917061657),(1105,7896039713597162946600),(1106,105015844151461),(1107,46733808001044),(1108,84122774044758),(1109,7584129084),(1110,869298094524981415),(1111,508942496047505425),(1112,1153058960070795463),(1113,74357940935341591244529842),(1114,46733271146516),(1115,1652879343401680972),(1116,135256105033885),(1117,32039670540121858879045636),(1118,56631426146372),(1119,73753330478608783041462468),(1120,4026966052),(1121,508966138299252772),(1122,4161183782),(1123,10773132750418941878293),(1124,9003074085041039228997),(1125,72241619626106456322023572),(1126,132506655170758),(1127,1026926273861558336),(1128,1153027620231053373),(1129,51682885673030),(1130,7584096288),(1131,633898146676441616215547707565),(1132,9445818464106941382829),(1133,74357719601440902302318798),(1134,16845750444),(1135,35737685065760),(1136,67077793128493),(1137,1153027619828400285),(1138,6778691666),(1139,1941626),(1140,218254266122244),(1141,12550643862),(1142,15301640279),(1143,436896995362414609),(1144,38487470710809),(1146,8187813941),(1147,83015275585556),(1148,8187912261),(1149,9999917124),(1150,120956816400531),(1151,62128917102600),(1152,508960088904769561),(1153,8117436684477601554572),(1154,46732801245209),(1155,4362510356),(1156,46733606690841),(1157,7084360464602075824153),(1158,62128917102660),(1159,62129185644621),(1160,7248453652),(1161,62129655554116),(1162,106115557138606),(1163,103915996954781),(1164,864795044452089920),(1165,679996),(1166,5704810556),(1167,55531042111558),(1169,73753035317191154129543332),(1170,756695457309204614),(1171,382835108740366361),(1172,5608458778880814489624),(1174,14610330271413866733609),(1175,92368640614409),(1176,3099161103420054618116),(1177,120410953269398),(1178,7895855029175781105673),(1179,2147688455),(1181,3557081110),(1182,75318694191126),(1183,5838544903),(1184,29139205824517),(1185,454910295635566617),(1186,7674638263315883761806),(1187,9003096605238333579460),(1188,4026966036),(1189,8892267487368790024334),(1190,16510730427),(1191,936845489248256133),(1192,7674552683927042113669),(1194,797223455573524620),(1195,123708011643037),(1196,9999917138),(1197,8188207205),(1198,26391433519140),(1199,9002857885867424759941),(1200,932341889620869256),(1201,9445818464106941358256),(1202,26391030841369),(1203,60480052420678),(1204,495452589698629654),(1205,1153027619828441233),(1206,62127104729096),(1207,1085481871150817416),(1208,8117414164280441471121),(1209,8523413684433733386406),(1210,1108005919353659590),(1211,55531041751060),(1212,8301904132913090699412),(1213,46732801286149),(1214,106115557081245),(1215,9003042556540749717573),(1216,8412580035474758303764),(1217,454899300049502253),(1218,7121289988698641997972),(1219,2550317075),(1220,67627347927110),(1221,62127776047145),(1222,1153054010859258063),(1223,67077793423420),(1224,9076870067985173766183),(1225,1013428127484280985),(1226,62126970511368),(1227,62126970707985),(1228,137454457462977),(1229,9224227824150620029085),(1230,846777897163235461),(1231,619044377103960588578977013910),(1232,846777897162416149),(1233,105014636109975),(1234,62129789476881),(1235,9076843046387410083975),(1236,55617081744409742328144007),(1237,609139043659283615057878253734),(1238,1022420481855627428),(1239,1022418282630906004),(1240,9445859000898815402159),(1241,262470492295739762522609688622),(1242,9003092097782495125521),(1243,62129655119889),(1244,60480052453414),(1245,5838782483),(1246,14942326625993236824068),(1247,8449437547608159715461),(1248,508942494772543524),(1249,137455463809135),(1251,8892344050210917417096),(1252,56631627399206),(1253,11953940565911384195142),(1254,1108018015457779889),(1255,1080943081043664937),(1256,1085491218207932597),(1257,47834259169287),(1258,8892344073854645706909),(1259,7121298999747328475289),(1260,1153056760711856300),(1261,633899657833599033215055872102),(1263,140753998143510),(1264,9076901592632139636942),(1265,140753998561452),(1266,62128917086216),(1267,101167217287253),(1268,382843355748802580),(1269,91812442480676),(1270,106115355779217),(1271,218254736023556),(1272,60480052543529),(1273,15053052129185513529376),(1274,1085481321462112396),(1275,401453),(1276,60480052568105),(1277,99517480665245),(1278,283753167555133465),(1279,6494033123002691993736),(1280,140750441906352),(1281,508942496047636512),(1282,7584178224),(1283,67075914219597),(1284,118209647976595),(1285,124804368728071),(1286,32040260844939413886803988),(1287,279250666902462485),(1288,118211594469526),(1289,32039855016569794759639046),(1290,1130530513351966886),(1291,5838979091),(1292,4160954387),(1293,46731727372293),(1294,17181818943),(1295,9224480026824297545776),(1296,47833453936665),(1297,104463672156295),(1298,56631426072617),(1299,6936754980772325261457),(1300,4169419068205819101221),(1301,17614360282423753031277945581752983558),(1303,1108004270019067927),(1304,56631426277455),(1305,454910296977645593),(1306,47832111587335),(1309,1842018978516606982),(1310,22542136057878),(1311,62129185767492),(1312,876604),(1313,14314961665113761153068),(1314,66800715545551981398753420),(1315,14499618259234564980780),(1316,6577340475),(1317,491579),(1318,7584129060),(1319,3910998008641286946860),(1320,62129789739056),(1321,463924644199129120),(1322,884787),(1323,97315973308454),(1324,137454927143102),(1325,58035376132517817715196052),(1326,14905203422929881440260),(1327,132504104698032),(1328,6778740821),(1329,7248584789),(1330,277330607695589446404865884176),(1331,1918569481602930360324),(1332,3099287203109908037636),(1333,22542136057876),(1334,12818202662),(1335,56629546958889),(1336,3288719382),(1337,490925348289396781),(1338,88255311515560969450618884),(1339,131407076188294),(1340,6510207008),(1341,3800421136334898528272),(1342,6778691661),(1343,8892375605649107067056),(1344,1153054010859290831),(1345,532539),(1346,508942496181952553),(1347,59380540940356),(1348,132506654875838),(1349,56631627014151),(1350,43985163067417),(1351,62129185660988),(1353,8781690628811129479310),(1354,56629211316271),(1355,22542136057863),(1356,10773389486384832880644),(1357,1085494518219399313),(1358,936832844864520327),(1359,436884902144024601),(1360,118761685827607),(1361,1153058959735447742),(1362,118761685434439),(1363,14352044306644888666156),(1364,135255903682683),(1365,7121289988698641997957),(1366,88255274563517779733061636),(1367,9445818460806795624557),(1368,594281345004011761899538546821),(1369,745532),(1370,135255903985854),(1371,14905446628855839596585),(1372,14905446628855168466976),(1373,132504104698001),(1374,6107603012),(1375,135256105033900),(1376,17181819073),(1377,8707750515283405938852),(1378,56627600588808),(1379,56631627472937),(1380,2150190451166439119284305637031940),(1381,1108003719121911955),(1383,9445840982105078423750),(1384,140753999110316),(1385,9445840983751459774621),(1386,110620881945344067928195118),(1387,62129185620016),(1388,8892375604550803300525),(1389,132504104681649),(1390,8301904131263621701780),(1391,1130504673687797908),(1392,1108003712746020902),(1393,12684271684),(1394,62129185660996),(1395,2056300),(1396,262468980142196931472677576710),(1397,986391683024453772),(1399,6936754980772325261445),(1400,508966136890007593),(1401,9445859000902171279566),(1402,1040450275608019076),(1403,8117490733720443977873),(1404,1085481871150817420),(1405,792713258406576263),(1406,53332622712857),(1407,35737282281494),(1408,14315123789751604518916),(1409,140750441849001),(1410,7969961814929628668051),(1411,7969961798434873802886),(1412,32038895677777825635860502),(1413,6778798157),(1414,6510329935),(1415,14027382852),(1416,132506654875825),(1417,8412404431376664789092),(1418,55531042029576),(1419,1108009217821393049),(1421,8892375604549394137252),(1422,62128917299232),(1423,62128916791313),(1424,50780529785106249844572200),(1425,62129319985231),(1426,7248240693),(1427,972878684850651271),(1428,6789217066326187810969),(1429,7674638263315883761800),(1430,7600914337965114785926),(1431,8707894651364148945029),(1432,7584096350),(1433,6198813158030546354216),(1434,9003096605238333579428),(1435,1247555376938336332),(1436,10219973651727947276364),(1437,6789108968389319204997),(1439,6678478045741919027240),(1440,132506655170726),(1441,1153027620096901292),(1442,1319612970976264268),(1443,2150158270771006055183735801028612),(1444,140750441873565),(1445,7121298999747664085137),(1446,11073847397),(1447,62126970576913),(1448,9003056068993060470933),(1449,6778691604),(1450,53332421566496),(1451,4362444832),(1452,52232909922324),(1453,72240106916522971331068040),(1454,77378373745326616231501972),(1455,508962287592579113),(1456,436884899660742676),(1457,73751264213558706180432025),(1458,34156176258245986597060666),(1459,1044962120431952038),(1460,8449455562006065258644),(1461,140754267545831),(1462,60480052314153),(1463,140753663287486),(1464,123709823779009),(1465,1153054008711512233),(1466,4169455102501000265774),(1467,6678482547142590365841),(1468,6375989316),(1469,140744401141801),(1470,217707664752672),(1472,1108004270019068039),(1473,972895730904801415),(1474,118761685901447),(1476,81917643235378),(1477,8254898198),(1478,869298094524989612),(1479,138003206561927),(1480,534848433398153968827640119428),(1482,130307162087642),(1483,968373436022988947),(1484,1013431426018943123),(1485,279805279438555332391464910852),(1487,140751515803838),(1488,137455463948463),(1489,1013428677172764817),(1490,131957301805245),(1491,1108005919353659527),(1492,508967236401635369),(1493,35737685082148),(1494,8892253978219175354504),(1495,2597141),(1496,1062977070777794597),(1497,128108541542441),(1498,9445818460806795878576),(1499,74357424381469331744735366),(1500,10133848102),(1501,972895727280881800),(1502,1108005919353659542),(1503,508960088569397265),(1504,3172948079714691497988),(1505,13503521121745284743238),(1506,123709487784083),(1507,1085467027878158481),(1508,35738289086496),(1509,1013429776952729733),(1510,119861130412236),(1511,73753330478608783041462404),(1512,815235655193903188),(1513,707149264137011284),(1514,8301958157414907936913),(1515,2150190453282059294599408634609668),(1516,32039854985043494903627785),(1518,1071984270166999238),(1519,1085495069048881318),(1520,4169428084752600719385),(1521,123709488111800),(1523,62129185398829),(1524,981889732597473426),(1525,5839142919),(1528,8187715629),(1529,8265105216507475050644),(1530,8449478080004806123673),(1531,8449626711987857039533),(1532,4169455099752220884998),(1533,1153052360920580246),(1534,4026900517),(1535,131957436235919),(1536,3557179437),(1537,106115691421853),(1538,1153054010859167901),(1539,53332421533776),(1540,62127776063527),(1541,8187813933),(1542,55531914567716),(1543,10256777048638680662034),(1544,118761685328007),(1545,973053817796476423029286813700),(1546,1044962114592628775),(1547,950360688592978068),(1548,1153054010859258001),(1549,247606143699950350403966746630),(1550,1008926177124515936),(1551,2292174755704676207218333193486342),(1552,14905446628855973748768),(1553,60480052051990),(1554,454892702778335252),(1555,72544293924466172028493972),(1556,9224480054319940878486),(1557,1130538760830238870),(1558,9076870059187202670742),(1559,972895727280881799),(1560,1130538760897486998),(1561,7969961827022176043140),(1562,8818485031718827982982),(1563,6510092305),(1564,3136216737647807332357),(1565,8560329705974398263431),(1566,1918569482702643314692),(1567,3726688205987186515988),(1568,130307229155533),(1569,3910998008641286930471),(1570,1076479072627450006),(1571,47832916992025),(1572,15034196175),(1573,277331515939669825596911108140),(1574,62129185521700),(1576,9076870068535266394247),(1577,1301598570319036460),(1578,62128916733969),(1579,56630687957060),(1580,56628070391816),(1581,56629010014249),(1582,981897982156111924),(1583,1108020212937572502),(1584,7896021699202881994838),(1585,1153027620096901289),(1586,56628070391825),(1587,97313691607057),(1588,1153058959534121150),(1589,382835107062530056),(1590,3763527633344072458260),(1591,9445602261634255274141),(1592,262474420308385197304903254020),(1593,722987208486467894123423760388),(1595,137455464202433),(1596,262473513614020486333089488900),(1597,13691822229),(1598,62129789771824),(1599,2400521),(1600,3959857172),(1601,14026326084),(1602,35738289086512),(1603,391851653038546966),(1604,9076838540038198648975),(1605,53331011706888),(1606,9999712309),(1607,3579060210200840937497),(1608,6308945939),(1609,13356220551),(1610,97309530816520),(1611,53330877685777),(1612,55531914371117),(1613,968375085223280776),(1614,60480052314163),(1615,436884902143983641),(1616,508960088904769553),(1617,1319612968828518444),(1618,56627600588825),(1619,884827),(1620,34156250045217882449068076),(1621,62129320009813),(1622,382843355748802585),(1623,1040455223410622617),(1624,126457663250575),(1625,43985162936337),(1626,9445602264933595562129),(1627,218255205802004),(1628,32038674249289997230465028),(1629,224855832395801),(1630,436871705521192977),(1631,4161232934),(1632,123314566148801228077367340),(1633,74357498236005667501834391),(1634,83419017873729301663358980),(1635,43985028849689),(1636,32038674240281149647765508),(1637,508942496182009897),(1638,8264825944944012353545),(1639,262462935623810849065494691844),(1640,56630687809577),(1641,35735805804561),(1642,382851053739630612),(1643,62126769553453),(1644,508960088904769543),(1645,122105677222655503794348064),(1646,29140413947945),(1647,8188207181),(1648,26391030841351),(1649,35735805788177),(1650,104465349951633),(1651,262470492295757778017409187846),(1652,120409275211926),(1653,238718270792957957),(1654,702645111263600673),(1655,7969682573058819367045),(1656,15089945617330784911409),(1657,72846562344937014544752821),(1659,30225543832836829366861830),(1660,1013430876934627473),(1661,113812205387921),(1662,12819341489),(1664,35736879661073),(1665,436884902144081945),(1666,250089580118305029597088129044),(1667,132506655138011),(1668,9224362942036186472595),(1669,3099161102320341663748),(1670,3099323249499515797510),(1671,756683909819277361),(1672,936828446482432135),(1673,869287647083921543),(1674,56628204609558),(1675,56628405936150),(1676,463918593932075033),(1677,32038415994872964826841092),(1678,47833453740057),(1679,463918595072925721),(1680,1152978135294722073),(1681,8892344073304957108308),(1682,14462751813578181165097),(1683,463926293466570784),(1684,2150190453282059294601059043024902),(1685,28412966872728175315566596),(1686,10773348927599370608649),(1687,14905478176593689411616),(1688,828746454008995975),(1689,12818505747),(1690,508963389520404559),(1691,9224480026824297775152),(1692,9003074083390563582116),(1693,1842001386330562566),(1694,9003056068993060839629),(1695,55530035027973),(1696,495452589698629695),(1697,38487470579717),(1698,702640713217089569),(1699,123160135041179),(1700,537322803057337987338282827912),(1701,134704671678662),(1702,1008924527319777430),(1703,216195324652363781),(1704,8560320682272401825812),(1705,13429734148748914237484),(1706,982956429866872753465600450581),(1707,74357719601440902301991080),(1708,74356870952051293712228360),(1709,137454054727873),(1710,508942495577907241),(1711,14362771508),(1712,79170474549257),(1713,59380540940373),(1714,77380144848943670346965168),(1715,609139043474784617235405987911),(1716,756683904383131668),(1717,1108010317400170694),(1718,1035947775090065607),(1719,1153054010859290829),(1720,1153045214430683289),(1721,972895726811005060),(1722,1013428127618572441),(1723,138003743482060),(1724,1044962122311327951),(1725,279807394320928447888084844550),(1726,17593863946245),(1727,8855419053362740609158),(1728,132506655170695),(1729,32039670517602758277931028),(1730,3800484196624749502471),(1731,118761685827763),(1732,14362869824),(1733,554004883889045550),(1734,9445602264933327028381),(1735,137455128600769),(1736,8264789925498010206256),(1737,15033172055),(1738,8523251542751781896334),(1739,6789217056979600720008),(1740,508967237810921513),(1741,118211393077398),(1742,7382818823),(1743,5704417299),(1744,77380144821925919732187270),(1745,126457864577158),(1746,5704744980),(1747,7583998029),(1748,887305893347131524),(1749,279806488549036065635348561924),(1750,7969700589106730508421),(1751,123709488152729),(1752,7895895594564756512854),(1753,1824004580007124998),(1754,382835108136296470),(1755,7895967656007152246870),(1756,1040450275608510671),(1757,59927746158624),(1758,846763051743076492),(1759,262461726402802794112951140356),(1760,3910948456949080072214),(1761,4362510372),(1762,756695457309319305),(1763,29140346839060),(1764,8892375605650248040624),(1765,53332018831392),(1766,8302016732799110881332),(1770,2150190463256988754166538337198084),(1771,9445602264932790157469),(1772,32038415985864117714042884),(1773,463909248888594464),(1774,120409275211918),(1775,9224444012877531635902),(1779,9003096602489420095684),(1780,9076834032590415126734),(1781,218254735982601),(1784,67707741974170428555575444),(1785,8855365009064546492550),(1786,262468981064588178354757353476),(1787,152464613262168889760484444403974602563602),(1788,1842018978986401800),(1789,1080963426908545158),(1790,117659019157544),(1791,14362673192),(1792,69217939977471082215030897),(1793,5838888967),(1794,8523260514761362112552),(1795,1319610221861216265),(1796,118761685926023),(1797,382828509992763397),(1798,15436791910),(1800,382841706011369489),(1801,1153045214162247887),(1802,140752589619405),(1803,138004750196908),(1806,140753998930110),(1807,8154397742013869072526),(1808,477428294980108294),(1809,97309530816537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc0b482350f99 0x1fb4032807f0ace 0x107c3b48c41089a 0x11fc6e68c5d123e) (w 0xfcc033853d0716 0x13a45de863f0ca2 0xec3c281ab10e6 0xfc09387e70cba)) (q (w 0x1e1201dc0b51abe 0x13c458b83f31966 0x26942ec868b0c9a 0x1f8c07a8769092a) (w 0xfc093865d0d22 0x2d46af803b071a 0x32201ec03d0fea 0x69c20685411b9a))) (q (q (w 0x31742d387ef0a1e 0x13c41f984770b02 0x1a1c32686690bb2 0xe34197803d0d0a) (w 0xfc093865d0076 0xee3cf80b51abe 0x2d2a01ec4791961 0x12a201fc18d02e6)) (q (w 0x38c06e84530c22 0x1c22033c0b7010a 0xcec0dc406f83e6 0x2d64cc882a80e3) (w 0x3162038c0710075 0x32615882f7126a 0xea07ac9150075 0x25f43d341ab8376)))) (q (q (q (w 0x152c2cb8ad88377 0xdf417583c883eb 0x8fe32d8e1c845f 0x10d2142ce031469) (w 0x10440d0808f02e2 0x59c617803d0682 0xcb4646813f02ca 0x23b44148daf09e6)) (q (w 0x30a214ec30f0746 0x37dc1c685f70a76 0xbde17f83a30d06 0x1afc3508391181d) (w 0x197417b81d30db6 0x1e4441f84d1027e 0x132433286611b86 0xbfc60086750c5a))) (q (q (w 0x2c441442f78d7a 0xbde080810905ee 0x43450b83910711 0x74c37186df0d76) (w 0xbdc40e431b804a 0xdbc0a4829d1292 0xd9404c429d8f56 0x56407d88af01aa)) (q (w 0x26616881a900fa 0x11f217bc13d1625 0x36e2f982af01b6 0x5e4186818b1335) (w 0x1f1c13387450cda 0x29405f80bd016e 0x36a0bcc0a1014e 0x1f1c3a2805f00ba))))) (q (q (q (q (w 0x69c0ba817104ce 0x2940bc81a50e02 0x29437580a1014e 0x24241ce87fe81b7) (w 0x45c01d81130f22 0xa743c84113903a 0xec3ff881d1212 0x44c0c6891712fa)) (q (w 0x6840b880db017a 0x12745cc411382e2 0x1ffc0d6815682f3 0x1940bc88331806) (w 0x25540c780dd01c2 0x6740798dbd0f22 0x36c089812705ee 0x339448b411382e2))) (q (q (w 0x5e640e8c8f0076 0x20cc5cc80bf0349 0x1e440c7882902f2 0x36c17b80f30286) (w 0x5c40d1811302e2 0x33944be40f38226 0x44c0b880f30ffe 0x3cc6de81a281e7)) (q (w 0x3ce06d81710226 0x2424089ca5b0075 0x6140b987ff114a 0x69c0d0839519fa) (w 0x2a7402880870f22 0x2fc24e80e101be 0x5e6286850f0f8e 0x27b417583970e01)))) (q (q (q (w 0x63e1a3899c8317 0x22c0c581a50312 0x3844aa8745011a 0x1f1c05f849d01be) (w 0x67606d850d0a1e 0xec0ce8cfd031d 0x22c04687911212 0x1ffc4aa80df0e8a)) (q (w 0x36c24e80e10316 0x143c28687c7017e 0x1eac3ba80db02f2 0x8c04f41798352) (w 0x8344d5402384ee 0x62e37d82d2813f 0x1d5a0c7c3071bb1 0x71c6e041398272))) (q (q (w 0xcd414a8c70833b 0x2ef214ec2ff10de 0x344c09c42eb8cba 0x4e64c281dd1be2) (w 0x29d217bca791419 0x116c2eb430d8dc6 0x1e9c05887a4869f 0x16e41eb8bb086f3)) (q (w 0xe2e0f18aaa8713 0x216a1f1cd93104d 0x3f460d43ed86ce 0x24244124415862a) (w 0x11ce23984a888b3 0x21fa22cc4590f31 0xfac008447988d6 0x124e317888c87d7)))))) (q (q (q (q (q (w 0x1be2229c45308e5 0x124c18a447386e2 0x127e48b83228927 0xea269c12b13e5) (w 0x127c3ce41118222 0x16ec461449f81f6 0x143c286801089f7 0x141648481108a07)) (q (w 0x6322a9c71d112d 0x2141e945939a8e 0x136a2e8c1651b5a 0x16ec48944db8a36) (w 0x73614781cc8baf 0x7ec09a80250d45 0x26ec18983151306 0x4d617f88c5066a))) (q (q (w 0xccc19880490455 0x5043ab466d85fe 0x19f61c8861c8cf7 0x1ad6199818f066d) (w 0x15c235bc5ef0d0d 0x1d040d3800d1b5a 0x32641ed46bf827e 0x1bee33d8af487b7)) (q (w 0x16de3d085b70a7d 0x2bd2381c3731b7d 0x1c0a37dc6fb0276 0x1d5a384c1010212) (w 0x82c4b9472381e6 0x1da61ef87d28eab 0x1e1605e83a10349 0x1e7e4fd8917144d)))) (q (q (q (w 0x45e08b81710f0a 0x19a40ba86e10f3d 0x63405289fa8f3f 0x2e641e847bb8f0a) (w 0x441e945038a06 0xe0c1bd87548f8f 0x546bf4755922e 0x143c5cc850d0f9b)) (q (w 0x1f3600b87cc8fc7 0x13a23f3c4a30a79 0x26823f4cd6b1986 0x2a3c3548c4d06ca) (w 0x2fac53447eb87be 0x29523f6c635060e 0x1fbe19986b50b86 0x2f7a3f8cd6102ad))) (q (q (w 0x128c2a047f583e2 0xdcc5398672909b 0x25246aa86f290b7 0x2782430c2ff19ba) (w 0x218e31d8d4b1162 0x2702433c3d71aa1 0xe3c553487183f2 0x1f8c230826290eb)) (q (w 0xa7c07280bf04fa 0x24bc64548b181be 0xdfc01d48c38ece 0x16ec2e089ca91e7) (w 0x7941be83209227 0x1a8c3718aac922b 0x121428e852a9243 0x189433088e6890b))))) (q (q (q (q (w 0x22e43ce48e78d02 0x1a62495c7e10cba 0xea34cc39d0286 0x24e61b2837f10ba) (w 0xf0c0ca8dfb0689 0x182c43f49039206 0x3ec0178b5901ca 0x116c3298b2e8c17)) (q (w 0xd1432c81e9064e 0x240c227860b007e 0x1f4c10187d91272 0x2ac0a484d10fba) (w 0x1a643a1839d0a56 0x12443ce85f70882 0x31543b3403f9256 0x353201fc92b007e))) (q (q (w 0xe740a281a700b6 0xfe0a48527007e 0x31543b380a11205 0x1d0c3e98c491272) (w 0xe746cd8699028a 0x98c0a485f70a4e 0x217202dc79d1256 0xec31a85c31612)) (q (w 0x3ec6fd84cb1222 0x1d0c2b880a1031a 0x49c0a281a51272 0x5d434587d30d32) (w 0x16c334839d19d2 0x1e741d187dd007e 0xfe49585f70cba 0x1d9c33682bd149d)))) (q (q (q (w 0x6fc6a488c1112a 0xa2c01d816102be 0xac42dc89d70786 0x2b42488a510c02) (w 0x1afc4be826704d2 0x1a2c61485d9055a 0x197426883a30fba 0x69c475892b0bee)) (q (w 0xe7409f8ce904c6 0xfc3c187d308ea 0xa34527405b8f3a 0x79c44a82670cda) (w 0x1d0c1f5856f037e 0x324c13b87d90b72 0x19d44ad86710076 0x193c330885f09e2))) (q (q (w 0x16c31d864b0c9a 0x1a643e98ce911d6 0x1f741ce8475027e 0x24ac32e84d10746) (w 0xfe3ce803f0f06 0x1f4a02dca71021d 0xfc6ff40ab8162 0x43e56d8a5e807f)) (q (w 0xd120afc95f0075 0x5861e483cb06fe 0x150c4408b9f0fc5 0x582156c39d0d22) (w 0x17646ff84f3054e 0xab4348839d0d0e 0x58601f87d70bee 0x18ec3278279064d))))))) (q (q (q (q (q (q (w 0x280413f8267030a 0x6946d78d5b0cba 0x11dc3ea897d0e02 0x1f8c058855d08f6) (w 0x58423f85410fa6 0x1f5c348839d0d0e 0x5863ce85f7007e 0x9fe0ff820115d1)) (q (w 0x204452f837d0689 0x7bc17686910292 0x1f5c3e980b10faa 0xa9e0b087e1007e) (w 0x98c6838ba703b1 0x13cc6ba898d0942 0x1f5432e82a70f06 0x1f5c34887d30162))) (q (q (w 0xfe0b087e1007e 0x1c520b0c8890075 0x155c26741d98f7a 0xab62628742854f) (w 0x18cc3188c3f124d 0x1546d142bd820e 0xf4052894501ba 0x120424481bc86ff)) (q (w 0xf7c58a841b00da 0x2be448b8a5a88ef 0x1d0405081e9023e 0x11dc27c87d50fb2) (w 0x1f7401d87d30162 0x22843f081490a4e 0x230c0d6853108fe 0x11de1f9803f0f9e)))) (q (q (q (w 0x11dc3e981071b05 0x14c424484810fba 0x1e7401f87cf035a 0x1d3c5458d5288ef) (w 0x225c37c88e9194e 0x3a45418b5716fa 0x18842488481004e 0x107420f815902ae)) (q (w 0x17222aec1ad1bb6 0x13f4653874f06a2 0x122444b86f91bd6 0x2a0c5ab8b7d0902) (w 0x5340d688a10a62 0x1f6c2ae81ad1bb6 0xfcc01f87cf08ee 0xac41bf43518fba))) (q (q (w 0x69c1c686eb0766 0x230c23b803d0f3a 0xd440a9812707e6 0x14b401f87cf035a) (w 0xd4601f87cf035a 0x2c8223bcab30a41 0x59c0b58b270276 0x148601f87ce89fb)) (q (w 0x14ba2aec7b717b1 0x46c01d452f8a3a 0x182e21b8de88237 0x225a185c30b0075) (w 0x2dc6f946bf8b62 0x33ec0d181a71746 0x344402881a68e03 0xd1c1904811816e))))) (q (q (q (q (w 0x13dc508863f0caa 0x2044452853d0246 0x34009818502e6 0x3841ca8055153a) (w 0x68405b8d1100a2 0x4e05b8d1100a2 0xea091cabb0edd 0x9ac396433b8676)) (q (w 0xdb46dd83b5111a 0x1b6636c842a872b 0x1cb647c848b0841 0x3666ba869101b1) (w 0xea1c1c3830075 0x75c01d41e383c6 0xc86190803a83af 0xea192c3250075))) (q (q (w 0xc8c01d43298652 0xdde1bb803a8647 0xea1bec37d0075 0xc7c01d4327864e) (w 0x204643b803a863f 0xea08fc11f0075 0x47401d4115822a 0x196632c803a823b)) (q (w 0xea19cc3390075 0x77401d433d867a 0xc26184803a83bb 0xea1bdc37b0075) (w 0x79401d41df83be 0x7a60f4803a83cb 0xd0a1a2c30f0689 0xc3c1a04343861e)))) (q (q (q (w 0xe1e18783868683 0xea18ec31d0075 0xc3c48544c7898e 0x21de48c803a90bf) (w 0xea444c9170075 0x26fc01d488d933a 0x240e4d6803a9187 0xea485c9af0075)) (q (w 0x205c01d49179412 0x1f963f2803a902f 0xea48ccad30075 0x6e401d492b92f2) (w 0x254e59f803a8373 0xea4aacb690075 0x2e5c01d495f96ba 0x260e5e8803a92f3))) (q (q (w 0xea128c2510075 0x2ddc01d4999978e 0x2676582803a9337 0xea4d0c9e70075) (w 0x8dc01d49ab95ba 0x96612c803a846f 0xea211c30f0845 0x2fd401d48cb9196)) (q (w 0x19de33b803a935b 0x1a224d7c9fb0075 0x1cec01d4689861e 0x26fe581803a8e77) (w 0xea323c6470075 0x226401d49c19652 0x27164e8803a9133 0xea4c2c9850075)))))) (q (q (q (q (q (w 0xc3c1ad49cb9b2e 0xd6187803486b7 0xea4e8c9d70075 0x2fdc01d49d7965e) (w 0x279e56c803a93bb 0xea4fdcdfb0075 0xc3c6134a099c02 0x289e679803a941b)) (q (w 0xea516cadf0075 0x4e401d4a37982e 0x28e6630803a8273 0xea187c30f0659) (w 0x8bc01d432d96c6 0xe2e1c5803a845f 0xea24fc49f0075 0x25ac01d41f583ea))) (q (q (w 0x45e08b803a92d7 0xea3cfc79f0075 0x1d5401d47bb8f76 0x1fae3f5803a8eab) (w 0x1e0201dc9150075 0x348a1f3c3e7114e 0x13cc6ba80d90c16 0x84c41283450cba)) (q (w 0x1e0407a8a5e8f03 0x2afc176825b0bee 0x52410983470cba 0x229e279860a8f03) (w 0x1aba48ac2cf0445 0xe5c1e446af825a 0xcfc25887a694b7 0x29ce09385768963)))) (q (q (q (w 0xf2417982e51612 0xd941b98691073a 0x20b41d182ff10ba 0x1cec258878d1032) (w 0x15bc0f28a728963 0x1a4432c8b410a96 0x1cec1ef88288e77 0x1cee2dc881907ae)) (q (w 0x18ec3278279064d 0x2214500810f0aee 0x196c39d84cf01f6 0x49c0f881f91056) (w 0xdac1a687bd0d3a 0xe8c1a4824f04a6 0x1a4425887d51032 0xe8c38a473b86ca))) (q (q (w 0x7cc13b873b105a 0x27ba53cc4b10faa 0x132c44a8891038a 0x1bcc40c8a790e12) (w 0x1f540f986f70d4a 0x1cec13b882d0962 0x224443787149123 0x1f5441683a303e6)) (q (w 0x224613b873b0962 0x4b46d9870b06e9 0x132c07d89ab0f1a 0x231419883370c6a) (w 0x20641d182771122 0x2d2385c73b06ca 0x2954330833103f2 0x12c43ea870b0ce2))))) (q (q (q (q (w 0x1c2e08d89aa816b 0x15d423d810f0fc5 0x69c1bc868711d6 0x43e0938691073a) (w 0x43e087870b06f1 0x43c23dc8f306f1 0x15d65258cc8821f 0x2524084810119ba)) (q (w 0x19d2385c2ff118a 0x2d4385810f1716 0x12c43ea8819105a 0x36cc2e186f6816b) (w 0x232c2f2878d1062 0xa5407d882b18d2 0xcd426581f703f2 0x18bc330862d0cca))) (q (q (w 0x206441686750cf2 0xe3434884b10faa 0x15d419a410f816a 0x2524084810119ba) (w 0x2064416810f05fe 0x132a087c4b10faa 0x1c2444a81c51bea 0x9c411e457586e6)) (q (w 0x15d419d878d0e2a 0x206441683a3052a 0xf1c1a584b10faa 0x43c1b283c90562) (w 0x15d634880b5071a 0x1ac13886971485 0x1e347058221043a 0xcd417f83070676)))) (q (q (q (w 0xf1c1e482b10aea 0xe8c08783650696 0x1a4425887d51032 0x24d2035c0b5071a) (w 0x17dc5398221045e 0x1ac19784b10faa 0xcec3c683c90562 0x1a4405a838d078e)) (q (w 0x2c44064882a821f 0x1e3408788310193 0x1f541e383c90676 0x2d41c686910962) (w 0x295c0b1410f88f6 0x25f465a447b8796 0x1a1c2d388eb0ae2 0x49c3488041113e))) (q (q (w 0x24e41a283c68aeb 0x3c426547098292 0x2064087806b0202 0x3c44bd8bc081e3) (w 0x43c3d385750e12 0x1a4405a838d00d6 0x1ae40c84b10faa 0x2d60848c390631)) (q (w 0x18f40f88d670ad5 0x6fc2dc8605083e 0x12544da822107ae 0x1fc4ca8915136e) (w 0x3c610985f7059e 0x43e1108991083d 0x172c314844d0ad5 0x15d60818cea8963)))))))) (q (q (q (q (q (q (q (w 0x195e33583090cad 0x13ea384cb4d063d 0x1c262dd870906ca 0x1cee4448971135d) (w 0xdee184837b064d 0x15b2016c02d01e9 0xda423948919216 0x1eec3c2888888e7)) (q (w 0x332467086a28f0b 0x170c6518a988f77 0x3ec0aa489f8b76 0x2456286879a9197) (w 0x59a137c26f0ab5 0x7bc412455b9306 0x19743348680926b 0x1ffc4678a3e92e3))) (q (q (w 0x247c4878daa9307 0x200c3ff89811a7e 0x22ec5098d429303 0x12dc25c84830916) (w 0xf844908676932b 0x12e44ca841b07ae 0x4a42da49218a9e 0x2ab436d86e70d2e)) (q (w 0xf5c1f0867705fe 0x200c3e78921099a 0x24862a7819f0ae6 0xf8447486d50369) (w 0x55420e84950252 0x24840408a8d02b2 0x284a490c19f1302 0x282424183651566)))) (q (q (q (w 0x19dc3e78347151a 0xfcc40183d7119e 0x3ec4038149081a 0x6f24c0c0ff020e) (w 0x260420d84830916 0x201c29389211006 0x328a245c7f907e6 0x34c14883530586)) (q (w 0x7dc19b83350442 0x1ffc1eb86770f9e 0x4b40368b15083a 0x248408381050916) (w 0x201c1f988030ff2 0x13cc18743538a4e 0x18e43248324861f 0x1bd439b851e8917))) (q (q (w 0xcd40928bc08a3f 0x220233bc6350972 0xee239bcd75089e 0x4fc27843b980f2) (w 0x24864da88309103 0x223a4c0c2df0785 0x19b4460888f90ea 0x1b1c48e49958212)) (q (w 0x345252bc36f1487 0xc92539c7d505fa 0xa644624a79837e 0x301c2144a91852e) (w 0x11b4393861d1b16 0x10a62e186f70b82 0x125c3d38643143d 0x224c413877111ba))))) (q (q (q (q (w 0x1a4415882f105ca 0x20c40dd83c70786 0x22a224bc39d0afe 0x162627a8bf30b12) (w 0x19e433285bb18f1 0x1622321c6751802 0x16261b282ff1712 0x162454cc8f30f4d)) (q (w 0xb641e583c30d22 0x6c224bc39d092e 0x1bdc21486d71942 0x8a46c5867506d6) (w 0x2a44298852b0c0e 0x20b41588a510922 0xbfc66e83a30292 0x1ac41384970faa))) (q (q (w 0xa3433287de8853 0xd944be86750e16 0x20b43d384290786 0xbfc66e839d0746) (w 0x1812214c4970faa 0x20622c4c2b71522 0x49c23d44298852 0x25240fc80fb1276)) (q (w 0xf1c58883651056 0x1f541ce868f0796 0xf1c2148830878f 0xc244b943c7892e) (w 0x19642a5805f0646 0x1c24414405f9412 0x7e40b1882b00be 0x88c10e806503e2)))) (q (q (q (w 0x261415881bf04f2 0x6e4418839d0786 0x1e9a02fca990faa 0xf1c02f81b98236) (w 0x6e44aa405f892e 0xf2e0f488a8878f 0x1d6c6988d010ee1 0xc8c0df81e90616)) (q (w 0x6e41b28659063e 0x10a41e387d48853 0x167441843c786ca 0x10a615882d10496) (w 0x1dc40f88bb91335 0x36dc15884290482 0x6e419282fd04a2 0x1a2a214c1df0cb2))) (q (q (w 0x1e9c120832d0542 0xeb419a838d03e2 0x9446db83c7024e 0xc9417e848b145a) (w 0x10a40ef86590372 0x9446db81b902c6 0xcb600688a884a3 0xe3420783830f4d)) (q (w 0x7c4539882b0612 0x49c19982fd066a 0x242c2458a2d063e 0xcb451c832505fa) (w 0x20c2196c65904a2 0xf2c196440f9682 0x87c1858a78865b 0xf2e0b180651b62)))))) (q (q (q (q (q (w 0x103a0dcc1b91a61 0x7e4111882b059a 0xc941e581bf03e2 0x58c0328db10616) (w 0xcb412887d50cb2 0xf2c0dc8a388797 0x1a1c34689208373 0x272c0d3804f0ae2)) (q (w 0xeb441387a7071a 0x6e43b882cb06aa 0x9443ea83c70cb2 0x17c3fd41b9865a) (w 0xe7454441b98372 0x2f040258b7a84a3 0xd944a4877b01d2 0x7e449d81490d1e))) (q (q (w 0x1f5403882511056 0x1dc2196c39d0afe 0xcb455d8a5f18ce 0x15fc3ea82511056) (w 0xcb641887fb073a 0x1a3c1ce81bb0791 0xf1e41882f30377 0x1fea1e5c1d7072d)) (q (w 0xf1e41885ed078e 0x6ee2f681bb1061 0x1fec34783c71581 0x1a3c34343c79062) (w 0x3243ea440f873a 0x3240dd840e8193 0x1e3441887fb078e 0xadc1c240c9865a)))) (q (q (q (w 0x1a3c1cb889a8377 0x17340f2856a865b 0xf1e3228ab4870b 0x103e2b08ba50225) (w 0xb416f80bd1c3d 0x17e44c4402d81ea 0x34ea16fc6790cea 0x1362095c12b025e)) (q (w 0x14742ed840112ce 0x10065a281d2825f 0x2dba214c5a70e75 0x78c193447b8d1a) (w 0x79419344978706 0x3f4564888a89b3 0x95c17f893b072a 0x2844fa425795fe))) (q (q (w 0x2c8407245619332 0x1d2c3a1457f953a 0xb8c2bf80a1014a 0x17e609f88fd11d6) (w 0x6bc3c187671bfe 0x14ac296847f035a 0x191601f87cf0f3a 0x19163228b310fc1)) (q (w 0x192c2d18d3d0a81 0x35bc216865d15e6 0x6dc131470b8ae6 0x6de32e84f3114e) (w 0x11fc13184c31ab1 0x24bc2a08a810352 0x6dc3c1879b0ece 0x6de32e87cf0ae6))))) (q (q (q (q (w 0x11fc24e80990ecd 0x35c43c1474b8a82 0x98c3ce874b8e96 0x1c2c0db87e101ae) (w 0x6de32e87cf0ae6 0x13cc3058cf904c5 0x368c273470b8cba 0x168c69e86511c12)) (q (w 0x226e32e84f30a7a 0x1d9c29e847f0131 0x8c06a48fd8fce 0x35a44978495136e) (w 0x23f43e740238ece 0x125404c40d58f06 0x23f655988968133 0x1f8415d83910759))) (q (q (w 0x1f7454188fc9217 0x198469b49218882 0x23842e182c70dd6 0x242c490492f84d2) (w 0x248632e87e1125e 0xdbc0ca801313f5 0x120c490895586ca 0x1f3c04c8767014e)) (q (w 0x1f5c34687e10f3a 0x1f3a490c03f0c8a 0x19346ac495592aa 0x3945ff80650d16) (w 0xebc158838d01c2 0x16ca4b3c65d076a 0xfdc23088fd0b72 0x1104210841f07ae)))) (q (q (q (w 0x2f44a9873a9313 0x54406f8d110606 0x2624032807700da 0x25544b3892f1216) (w 0x2643b380a71242 0x226c3c180d50a72 0x1e7432e87cf0fba 0x1f5c0db868d0fc2)) (q (w 0x1de2b9803f0c8a 0xeb42b4838d078d 0x2ffc158827904fa 0x1f3c06f80e5053e) (w 0x15ac506840e81ab 0x2494019802f0ada 0x19442784097812e 0x340288055179e))) (q (q (w 0x22946ef4097812e 0x15ec07185d904c2 0x9862b983f3007a 0x13c40a281430e85) (w 0x192c328854504c2 0x28400488bf0ad6 0x168c04b80d5006e 0x1d9c0a4865d0a7a)) (q (w 0x1f843ce87cf115e 0x3562b981b70d1a 0x14e424e860b04c5 0x22bc3b380d50607) (w 0x1a343f0865d0f9e 0xc0a06ac1b70ae6 0x22643a143038cba 0x13c40a2840f868e))))))) (q (q (q (q (q (q (w 0x192c328854504c2 0x28400488bf0ad6 0xc0c0a4865d006e 0x2634685730b46) (w 0x9e413e8c7b0ad5 0x24072829f032a 0xc0c29e85a3012e 0x6dc346879d0cba)) (q (w 0xdbc1b281490ae6 0x1a82004c7cf01aa 0x8c4d286ad0bba 0x1d9c0d48d0f0fba) (w 0xdc41b480090047 0x1a343f087cf01aa 0x35b411c4009836e 0x1e0c279853d114e))) (q (q (w 0xfc2b980770012 0x1de32287d70cba 0x229c6a58d6d0a79 0x278204bc65d09e6) (w 0x1e0c2798097085a 0x19742b987d31c22 0x41c4338cac812f 0x1f9c38540d586de)) (q (w 0x168c06a878309e6 0x196404b87670f36 0x1f3c2b987d300ee 0x37f432287d7007e) (w 0x130c28540778fa6 0x9866ff80978cd2 0x150404c84a30ecd 0x37fc130874b04c6)))) (q (q (q (w 0x32e2130c03f0f9e 0x16e40aa828d0b62 0x27742308065135e 0x152c1eb83e11162) (w 0x1f7401f87cf0fa6 0x133c25180a70862 0x1d9c6ff865f125e 0x1f3c3e987e10132)) (q (w 0x37140d34303807e 0xe8405e829f145a 0x3ec39d825b0dc2 0xd1c05384a30606) (w 0x1e743e780990ece 0xa7e3f08783007e 0x31c2f9849d1525 0x31e3cf873b04c6))) (q (q (w 0x1d5429c81810025 0x103405b87410342 0x31c4fd811f028a 0x9846ff854b053e) (w 0x1e743e780990ece 0x24243f08783007e 0xfc3e787830fa6 0x31e03b87db0027)) (q (w 0x986050811f0329 0x1f5c58e81ad0a41 0x31e3c187e1018e 0x98a14fcafd0a41) (w 0x1794683868d0fa2 0x2c43ea85e70b2e 0xa7c3eb83038fa6 0x1dc3ed8783018e))))) (q (q (q (q (w 0x1f5423f85f8818f 0x1f4c3ce88d30a56 0xfcc3eb85190ece 0xfc46683030f9e) (w 0xa7e06380770fb6 0x14f45e5813f05d5 0x1f5c6ff84f30df6 0x1f6c14f87e11662)) (q (w 0x1f1a218c0c700ee 0x103420484c313ae 0x36bc58b8741061e 0x13cc32f854b178a) (w 0x1e742dc83a31bfe 0x1d9c68784950c0e 0x2cc43eb80c70862 0x1dc3ed829f0fc2))) (q (q (w 0x119c66040778a42 0x372c5ab8cbb018f 0xa7e45081ad09ae 0xeac2dc88c91239) (w 0x124452885310c02 0x295c32c85e50fc2 0x10c62ec87d30a96 0x1f82285caa90ce1)) (q (w 0x159c51383d7121a 0x295c32c850b0b72 0x163c1f98d570546 0x152c3e784310b1a) (w 0x142e01f87d30cbe 0x4c370864d162d 0x17e610687d70cbe 0x17e2322c4830c01)))) (q (q (q (w 0x152c2c78c510a16 0x142c3eb83030cbe 0x179458b80128607 0x142c3eb865f0c7e) (w 0xd42b445f98606 0x13cc37d8119141a 0x152c01f85e50026 0x17e4181850b0fae)) (q (w 0xf5c64140358f3a 0xfcc0f4856d0a7a 0x4c27987e90df6 0xc0c2fc80350bca) (w 0x197c2a5850b0fae 0x25d45e5853c806b 0x197c00984f30df6 0x211a181c0350b2e))) (q (q (w 0x1d0c3c180850282 0x99c32b84c509ae 0x12a422689d713ba 0x1f5c248803f0f9e) (w 0x1d0a226c5b90fc2 0x195c26284e30f72 0x16e42b781e504ce 0xc0c3eb84910c02)) (q (w 0x1f3c2ec89a50ece 0x16142f887e1007e 0x1bec2a5865f0b06 0x36a2271c0350b2e) (w 0x124427183d70e7a 0xc0c3eb8a510562 0xfc3e789a50ece 0xd42cb87e10b06)))))) (q (q (q (q (q (w 0xdc07244e38bb2 0x138c0f4808b0ade 0x294422685b90562 0xc0c3eb84910c02) (w 0x1f3c2ec89a50ece 0x17c42f787e1007e 0xd42cb85830b0a 0x23da226c54b0cbe)) (q (w 0x6b42748d87093e 0x1f3c3c184f9068e 0x1d9c181844d0fae 0x17642c185f1134a) (w 0x1f3c01a85970fc2 0x46c39d444d807e 0x149c132879d0742 0x127e01a8597007e))) (q (q (w 0x1bec08e808b1775 0x165c24f87d709e6 0x268c2ca449f806a 0x99427c835109d2) (w 0x152c3c180130fae 0xfc01a85970cbe 0x149c1628bbe89c7 0x10244eb84ac858b)) (q (w 0x13cc6d786fb0a7a 0x181c2dc82c50fae 0x127c3b38d0f092a 0x1f842a5844d09c6) (w 0xfc3e780350b2e 0xb1465787d6889b 0x38444d287830bb2 0xfc3e787d30fc2)))) (q (q (q (w 0x103459984fc858b 0x165c009830309e6 0x3ec4834013806a 0x2140a081628607) (w 0x2cec15684f0893f 0x127c09f81630b16 0x12443ce865f0606 0x2a845b042ad8fc2)) (q (w 0x1e0c27c810706a2 0x1d9c00987d7055a 0x11341a0879d058a 0x1f3c3e980350b2e) (w 0xe3433642ad807e 0x21744a480130a76 0xb143ce836f0ece 0xab431d86590682))) (q (q (w 0x1f4c01a859709a2 0x19b2009c03f0f9e 0x122420d4035820e 0x17dc3a642ad87b2) (w 0x2acc2d182750a66 0x295c35e891b1182 0x1f4c2a787dd06de 0x312c146873a858b)) (q (w 0x329c60580fb0f3a 0x1f7443f84ff16b2 0x1f4c01f87cf1506 0xffc00e8a668607) (w 0x108426784b909ae 0xf642998489055a 0x4fc08d8428855b 0x228434a87830f3a))))) (q (q (q (q (w 0xb1415683030bee 0x1dc2a78c370ece 0x1f3c00987db09a2 0xab63e98527007e) (w 0xdbc1d38c3d0665 0x1f2c1f080450cea 0x2de420f86330c56 0x14c40d685810af6)) (q (w 0xab4237846b0902 0x4c3ed80770fa6 0x168a156c03f0f9e 0x19642b381b70d1a) (w 0x19d4338836f0b72 0xab43eb803f0f9e 0xf5c162c0130fb6 0x15ec5bc862b0a8a))) (q (q (w 0x11ac23780130fb6 0xf6428f430380ee 0xdbc3c18cad1566 0x6dc431865909e6) (w 0x197426880770fba 0xab43eb803f0f9e 0x1f4c00987db0606 0x8c57b8008836f)) (q (w 0x13fc6058a830f3a 0x1964559836501f6 0x2af42d18b590d8e 0x1a343f08da70a3e) (w 0x1f742688303036e 0x1f5c01f87cf00ee 0x1f4c00987db055a 0x299c5e28a0a8013)))) (q (q (q (w 0x18dc07680090f06 0xb142b5854503d2 0x1b1c1eb83e10b72 0x13fc5ac8abd194e) (w 0x168c6d3851f096e 0xc0c0db868d0fc2 0xfc3e782ad0fae 0x1f4c3ee84d10026)) (q (w 0x263e98dfd00ee 0xdbc1eb81e90ad5 0x170c5ba88fd157a 0x26944db85dd0b72) (w 0x2a0c3ee87671a1e 0xc9a009c7d31b4e 0x352c6c3888903d2 0x13f401e80c10682))) (q (q (w 0x1f6c2d1801312a2 0x1d0c59983a308c6 0x1f8429b8b83178a 0x14341318e130d1a) (w 0x1f5427980090a1e 0x11f2009c79d0156 0x17bc2ca809f054a 0x4c2a584091af2)) (q (w 0x1974709868d0a6e 0x2ac3ea84f31706 0x1e74287850d04c6 0x195450840138012) (w 0x68407d81890646 0x1040a280c51c42 0x2e84133402388c6 0xca4324864f0612))))))))) (q (q (q (q (q (q (q (q (w 0x254c03bc7431186 0x1f741a389170046 0x1964287850d04c6 0x1f541d1800910be) (w 0x8e3e987830162 0x19d433085f30d01 0x388204fc3651112 0x1f7407d89530082)) (q (w 0x7a420740ab8fa6 0x1394205809f0226 0x1f5432c85350046 0xe8c42f80ab0162) (w 0x98c23180130f06 0x1e743e9850f0a1a 0x245c03b40238012 0xe8c3c1885f068e))) (q (q (w 0x2ac0118b850fa6 0x98c23180b10faa 0x1e7442f850f0a1a 0xe8c00987830012) (w 0xf645a240138fa6 0x133c01481d3096e 0x8e08389050996 0xd3419b81fd0e29)) (q (w 0x1244374077825a 0x4c2904049918a 0xbfc60089948027 0x8a204fc36f120e) (w 0x12042e4852b0576 0x1b9435086f10e9e 0x14cc35e81d30db6 0x18b433186651182)))) (q (q (q (w 0x4241b7854f0cea 0x18bc60040ab920e 0x2ae1b786750156 0x1f4c3ee803f0f9e) (w 0x15da060c0130fae 0x7a40f280b11152 0x16e44a3856f0d2a 0x196448e867907ae)) (q (w 0x1e0c00987d30746 0x15da062c0c10a96 0x4fc2dc856f03ca 0x37fc29883ab0c0e) (w 0x19643f086950922 0x1e0c00987d70746 0x3b606280c10a96 0x314428389790e85))) (q (q (w 0x10c428881e911b6 0x3b42cb8de70ada 0x4c0048c490fae 0x152c06086590f06) (w 0xdc22a859281db 0x196c07641138a26 0x46c06283650226 0x4c00485130182)) (q (w 0x19746ff40c58f06 0x245c4cc857e81db 0x141c0c38263089e 0x46c3c287e11bfe) (w 0x159a0c4cc370ece 0x192c6bb845b08aa 0x17dc34a85a315e6 0xe8c06280ed0312))))) (q (q (q (q (w 0x1e0c0048c490a26 0x4c3eb80c10cb2 0xa7c29640098a42 0x2401f87cf035a) (w 0x4c3eb854f0fba 0x23ec19340098fa6 0x1af4212891c8027 0x146404140c186de)) (q (w 0x1a6c39486ab16f2 0x2d4c083810100b2 0x106c02385bd157a 0x4241f340c58922) (w 0x242dd87d881db 0x243ec87d314c6 0x6de5bc8b0c8313 0x940e786db0de2))) (q (q (w 0x29f4267884f06e2 0x1f3c55e80c1123a 0x1f643b487dd007e 0xe6201fc7d30012) (w 0x29f43e941fd84ee 0x2972131c0090fb2 0x2a2c14fc1051b66 0x202a152ccd319c6)) (q (w 0x3414266814f096e 0x22f42a88a8b053e 0x7c6ea429f8a8e 0x1322156c4cd02aa) (w 0xa7c15681051baa 0xfc0c487dd054a 0x154413a854704c6 0x1f643b48a870fa6)))) (q (q (q (w 0x375426641898012 0x1f740c4810701da 0x151c13187690fa6 0x27a2076c0090fb2) (w 0xc4448e418986de 0xfcc6d741898312 0x1b9453a801f162a 0x1e0c0c48abd0856)) (q (w 0x151c2a888bd01da 0x1f643b487d30fba 0x98c01f87d70012 0x7c2038b14807f) (w 0x1b9438f8a750002 0x303425b842b0dea 0x119458a40018c62 0x11419a40ed8842))) (q (q (w 0x73c36d86970086 0x9d400080ed003e 0x18c425c8c0d0ab2 0x13443e987dd0c6a) (w 0x98c00487d90ed2 0x33c1da403f807e 0xfc26440cd819a 0x243ec87690fa6)) (q (w 0x1f4c1b7891c807f 0xfc00487d90ed2 0x1aa004cdff0a42 0xcfc004403f8162) (w 0x98e1ef8432819f 0x2072162c717107d 0x265c24a880d1452 0x20943b789cf136a)))))) (q (q (q (q (q (w 0xce40ee831e8607 0x91c1ef8790867f 0x1eec37b4247899e 0x98e131894286a3) (w 0xe66022804d1629 0x21bc3748391148d 0xbfc00280e90b6a 0xe441c78350800b)) (q (w 0xf9e1fd8b7a86a3 0x225a203c36f1155 0x180c30082bb0906 0x15ea207c7951952) (w 0x18ac1078059009a 0x2a0c33a89490de6 0x3274189420f86de 0x42402c81d30806))) (q (q (w 0x11c53343138dbe 0x100e210841b003a 0x1e1a20dc8dd143d 0xe0405a88c1111e) (w 0xe06134879506ca 0x1096094812d0d2d 0x24ec63580450b69 0x2ab436d86e7084a)) (q (w 0x10a622c8806808b 0x1ff2089c1130329 0xfac58d443186a6 0xf5c58744338022) (w 0xbfc022444d8a7a 0x1dbc058877088b3 0x11f624a886488cb 0x1fec244c33b00bd)))) (q (q (q (w 0x92e1258008895b 0x20ea271c8f30f51 0x20cc19d80710fd6 0x138c08e898503d2) (w 0x24ac34244e59036 0xc4516848b0d22 0x47427284f302d6 0x1d5a272c4890676)) (q (w 0x13cc19d899d00e2 0x20cc3f5885489fb 0x206c4af83230cb2 0x1e2408a830b12f2) (w 0xcec24484e509fa 0x122427284fd09c6 0x18f4329832289cb 0x2d9c358897289fb))) (q (q (w 0xdf41bb80f500e2 0xf0c0df8c9486ef 0x14c0048377063e 0xcec0b180650112) (w 0x13fe08d87a886ef 0xdde0a0840d06ee 0xb643b98c650011 0x1ea2283c2b11302)) (q (w 0x8740df850b9382 0x143e158833b03f2 0x147e04484ff02c5 0xf0c283850f0012) (w 0x5041bb883509c6 0xeec63143778676 0xcec0a0851e89c7 0x270442988328a0f))))) (q (q (q (q (w 0xbf431987a9135a 0x141c00481f90662 0x20ea283c38d0676 0xac41678c6f0c1a) (w 0x14c4d382230b2a 0x13f40df877300ca 0x46c4e0849f02c6 0x103432f81410676)) (q (w 0xddc28388350f52 0x138c120449f9036 0x2404483cb0412 0xddc2838835093e) (w 0x13b21e5c81b0676 0x18c32884fd02ba 0x50432f840d0b2a 0x2245628008893f))) (q (q (w 0x77c00444e380ca 0x25dc537883303bf 0x58c03180fb07e6 0x2612271c1bf09c6) (w 0x127c41a84e309fe 0xf2c45682ab0552 0xcec1bb838d0282 0xaa624484e51036)) (q (w 0xddc154837d072d 0x5a2154c4e50912 0x50415484f31822 0xaa6244833b09ca) (w 0xac1f9813b1595 0x1c43d942ab91fe 0x21404582ab06ef 0x1d8a155c65d00ca)))) (q (q (q (w 0xaae1558377059e 0xaac479839d0785 0x122415880090676 0x369440e42ab8552) (w 0x9d466487b10392 0x290433a86790cca 0x261419283650cb2 0xcec07381150616)) (q (w 0x23cc4c24377837e 0x1b8461443cb8236 0xdf407a839700e2 0x474446848b145a) (w 0x13c224fc13f0676 0x4fc19d848b146e 0x122c0ae82388917 0x25624f809500aa))) (q (q (w 0x1d1c4d08b410e89 0x2141bb87570eba 0x6fc0f8849f012a 0xaac111822118b2) (w 0x2403284890676 0x4541858324812b 0xaae1be838a8473 0x1b1409b834d1be9)) (q (w 0x52402083e10016 0x132c25c84cf0b52 0x18b433a801904ee 0x47407d89110996) (w 0x24387811b022a 0xd3419d8c9a869b 0x19ea04ac489012a 0x19ac1b1816301ee))))))) (q (q (q (q (q (q (w 0xf0c44982310612 0xf2c19f81d7072e 0x3de19d811b11e6 0x3d41df8b5b0d15) (w 0x23c19f8397145a 0x5043ab82ab03ba 0x26fc32e833b0276 0x17c42f984108557)) (q (w 0xcfe32e868b09e2 0xcfc28484750f99 0xedc05785d308c2 0x149c257837d01ea) (w 0x2be3ab8979098a 0xc7c0eb82311719 0x1d5c3f283f1015e 0x58c044808f0122))) (q (q (w 0x3dc289833b0556 0x1532057c527137e 0xc2432e865706be 0x2ffc03142318cd6) (w 0x8c432884e11876 0x8cc335865d0d16 0x18e1848321044a 0x13c4205840d0be9)) (q (w 0x19ac34580630c7e 0xf0c44982d90356 0x195401d40638cba 0x1842cf84f10cb2) (w 0x75c26382410412 0xee32e83970776 0x3d418e83bf1351 0x2245c8803b00c6)))) (q (q (q (w 0x47408a87570282 0x3dc19d89bf015e 0x1a3c19d8b728077 0x122404a82a90076) (w 0x18632a83208077 0xc241b140638c7e 0x372c43f852c812b 0x266459589ae815f)) (q (w 0xcb409c40f592de 0xec268833b03ae 0x193c19140f7930a 0xcec38441158c76) (w 0x26844124139837e 0x261403888ed0272 0xec19d83230cb2 0x268403888248273))) (q (q (w 0x1c442141ab8676 0x26c41e240718356 0x1c20d5c39704ce 0x17dc34781ab03ca) (w 0x261419d81150c8e 0x31da038c1390612 0x6ae19d81150c8e 0x27445a5827905f5)) (q (w 0x26ac19d80f7073a 0x1c409c8309130a 0x7e461140718356 0xee058803a81ef) (w 0x1c603888f30f4a 0x3c44db85bb1065 0x2240044139859e 0x1c401d870e8113))))) (q (q (q (q (w 0x110c26a8c1e8077 0x162438c893b0906 0x71c00386970e06 0x12f417f8a35038a) (w 0x1072038c36b0976 0x1e4013872d1012 0x22540378d0b0dee 0x12ec686836b00e2)) (q (w 0x337451a862d097a 0x362c56a407185fe 0x1cac3ac82150c6e 0x1c37986f91376) (w 0x6ae0e381c505fe 0x5f458884710c4d 0x165c34788cd0bca 0x35e43258d8e82fb))) (q (q (w 0xfcc0f88c86838f 0x896098858d0b1e 0x288419b83f30fe9 0x4c411283c7071a) (w 0x2312112c65b0bca 0xbb414541cd839a 0xaa63478a5a8463 0x24c206cc4f301b1)) (q (w 0x21bc02482ab804a 0x6543cd89fa85f7 0xcb667687a8863b 0xcee3b081ad0ee5) (w 0xcfe0d481af0f1d 0x36d21a6cdeb083d 0x2c8c0118e21097e 0x22d45a987cb04e2)))) (q (q (q (w 0x5521afc107120a 0x1ca47108deb097e 0x2d6459184b907b2 0xd8e3e584cb099e) (w 0xdde33680491c41 0xe2e19b877b1879 0x4e48e83650025 0x2f321dbc65d1101)) (q (w 0xcfc19d43bb813a 0x35e32e80d68677 0x182a007c00f01e5 0x13cc39b40f38cba) (w 0xf2e32e88a6867f 0x2b421f8c5ab0c39 0x16a462544118cba 0x110e32c8890883b))) (q (q (w 0x19f223ac5a90e99 0x18e443144898b56 0xb6479802c8917 0x227a249c36f0925) (w 0x196c4cf449f8b52 0x1e0e28006895f 0x36120e2c1070455 0xb94004422b8a8e)) (q (w 0xb9e173800885cb 0x22174c2e90011 0xb6400441d783ae 0xbc6178800885b3) (w 0x22179c2f30011 0x166400444bb8b3a 0x13562cd8008898f 0x2219cc3390011)))))) (q (q (q (q (q (w 0xb7400442f585ea 0xb6e16d800885bb 0x2211dc23b0011 0x8cc0044227844e) (w 0x24604880088467 0x22047c08f0011 0x21c004408d811a 0x7760ee8008810f)) (q (w 0x2211ac2350011 0x81c0044205840a 0x8261048008840f 0x220edc1db0011) (w 0xcf400441e183c2 0x90e1218008867b 0x22120c2410011 0x91400442498492))) (q (q (w 0x836109820c8013 0xd1a0f6c21303d9 0x84c2d242458426 0x138610985a2868f) (w 0xd021a2c2130689 0x17dc4da42138426 0x138e2d585e08683 0x185c272c5cd0821)) (q (w 0x1d7c65281bf0ade 0xf3c1ea8659013a 0x1d5c25d85970eba 0x24241db875e89db) (w 0x1d1c1e983d109da 0xd1434982e089db 0x1d5c00c809d09f2 0x6fc272856e813b)))) (q (q (q (w 0x1d7c27c8ca50d26 0x1d4404e86590076 0x35cc1e783d509da 0x1d5c2cb875d0976) (w 0x217452788c4813b 0x15b432c87471212 0x31640df826b0f82 0xf5439f81f9194a)) (q (w 0x2743af8081079e 0xb861e983d1076e 0xf4e1e888cd0ead 0xb861e982e10eb9) (w 0xf4e32c81df0ad9 0x2e32154c3650551 0x24141b2875f019e 0xbcc0df81db1182))) (q (q (w 0xaa433c44e58eae 0x13942b585b90b9a 0x1d5c52b875105e6 0x1d1c1ea83cf07a6) (w 0x73a04ec2e1013a 0x2d4c37281070222 0x10ac42781fd0c26 0x153c55e8a7d123a)) (q (w 0x29ec23f80f48553 0x33c47140f58122 0x13960778d0a85c3 0x2a4433a836f149d) (w 0x2db462d8cdd0c56 0x13b617f83fb144a 0xf4a27fc2a30419 0x2ce420145078976))))) (q (q (q (q (w 0x23940e480ef0216 0xf7c4278a6116a6 0x2c43ad450994fa 0x24741888b528a1f) (w 0xeea188c3df109e 0xeee217843b086a 0x1632217c09d0e89 0xf543ab85e507a2)) (q (w 0xeec131875e886b 0x10d221dc09d0e8a 0x1d1a21ac75709aa 0x196c21a443b8876) (w 0x1d1c21d850e8a27 0xeec0ab875e8a3f 0x1a1c2f28da08a43 0xe3429081270d1a))) (q (q (w 0x30343a245218eae 0x1b8c55b8507118e 0xdc431987471b66 0xebc198815906d2) (w 0xf3c3ab873f0766 0x55c096851f07aa 0x14861dd875f0a42 0x1a4c1ce8a891b41)) (q (w 0x55c09385210ea2 0x55e1dd875f0eae 0x165c3a38b150e89 0x197c2ca858f07e6) (w 0x1d1a290c3d50eae 0x5643a28a2b07be 0x7e40ff82010a0e 0xf541e787570e7e)))) (q (q (q (w 0x55c28f83bb0ebe 0x17941e885948a67 0x1d5c32e85330eba 0x55e0ab81f107aa) (w 0x1c9a1e8cdb302a5 0x1bdc5858a6107ee 0x151c1d8874710f6 0x1d742ec8b571506)) (q (w 0x197434684350c4a 0x39414487450e7e 0x1db417a84a700ca 0x55c040850700fa) (w 0xf5428f83bb0ebe 0x14ce3a88757079e 0x39422e88f30165 0x1a4c19c8541079a))) (q (q (w 0x129c032851f0a66 0x20403e876d05ea 0x1d5c1dd875f02ae 0x147c4e287568167) (w 0x8840fb81bc82af 0x28cc076849901a2 0x149c1ef8a7d14c2 0xac39f842f0102)) (q (w 0xce405983bb0ebe 0x276a015c1570a3e 0x10d454d820d0a06 0x1e6c32e875d0bca) (w 0x30142a481a90eda 0x1d443ab80190d1a 0x2cc1dd875f0056 0x14543e08ca28033)))))))) (q (q (q (q (q (q (w 0x31644d08ae104d6 0x20412281f9194a 0x22f46ce88ba81a3 0x151c47286130bb2) (w 0x1d1447383df14fa 0x64068850705ea 0x129c32e868d1506 0xac3a881a90eda)) (q (w 0xf541e787570e7e 0x2cc28f83bb0ebe 0x2acc22240198e8e 0x442015c53108ce) (w 0x1e24268851f013a 0x2ce1dd875f0032 0x8ac1d888e916f9 0x1d7432f843481a3))) (q (q (w 0x6b417b80ff01a2 0xce43a287510c26 0x1d5c39f80b30a0e 0x1d1c28f83d5079e) (w 0xeec3af80190f12 0x147c4d087448167 0x14b2059c0b30e8e 0x27405940d18056)) (q (w 0x1d1c059c50f013b 0x1dbc3468c1882af 0x1dd2115c4f71036 0xc5a007c7ab001e) (w 0xf3e0818155003e 0xf5617481db0011 0x28c173808d01c9 0x165410684d48147)))) (q (q (q (w 0x2dac2f2864b0b1a 0x18ec08f8496841b 0x17c4132442f8c9e 0xe0c57744358742) (w 0x66608f86eb0332 0xca45168ba1135d 0x367c351445d823e 0xce41e244979b66)) (q (w 0xba416e82668933 0x1b6c00181d28a07 0xdb435286a1026e 0xc5418b83e506ce) (w 0xcc401a83330402 0xf4440431785fe 0xd9e61481a70c9a 0x19121b6c13f0cba))) (q (q (w 0x13c07043e58bb6 0x385c342404f81ca 0x940e945078d0e 0xdac18082c1062a) (w 0x25f2160c6dd0dde 0x5dc07c43018be2 0x143e1c6853a81f3 0x17643198a6d14b1)) (q (w 0x14ce0fc8b6d144a 0x14de08e81dd063d 0x1ca22a6c2e90495 0xb64133455187ca) (w 0x75c159895c8aff 0x7340f54581837e 0x1241d68a17152a 0x7361c882ff0136))))) (q (q (q (q (w 0x7ae01480271129 0x16ec5f38b250fbd 0x25241b580068b07 0x7ec65f4585912a) (w 0x33222c5c2bf156e 0x20d22c6c36906e2 0x164e0f881f91682 0x16661b48c530365)) (q (w 0x2942cdc08715f5 0x168e3db8dea8b3b 0x20ec3fe82511069 0x16a60f8893a8b4b) (w 0x22e2238c4711ac9 0x16d63d485ab8cba 0x17641c689cd0791 0x17260fc80f7066e))) (q (q (w 0xe5a2e9c0f7103d 0x103450a45e183ae 0x75c125420b8416 0x14e102805304ce) (w 0xce424c85e1063d 0x135410385e88933 0x17a60fc87be8bc3 0x17d603f82cb18b1)) (q (w 0x132c7108631097d 0x15aa25fc08102aa 0x2eda2fcc4bb03be 0x2722305c65d1c12) (w 0x22f40de839907fe 0x233c3ff854714fa 0x18e417743999006 0x21ec22f8bc285df)))) (q (q (q (w 0x236414d445f9392 0x24a14dc5e51b92 0xcfc3e6402f805e 0xb94133409381ae) (w 0x1a1c1e4866b0be2 0x76c491460d8d0a 0x19ac3e685f104ce 0x1a1411f86870c76)) (q (w 0xe7411f46138a96 0x185e06c833f0f9a 0x1f3230ec0d90125 0x147a11fc6b7047e) (w 0x189e0088017002a 0x1e4231cc0d90796 0xfcc02a887b07aa 0x24cc61a860f0bb2))) (q (q (w 0x15648a89d512e2 0x189a19fc33f0c71 0x197423d86850cd2 0x17640938bfa87ab) (w 0x2dec2f4833707e6 0x14c121460f83f2 0x54008815680a7 0x258c24d8011802e)) (q (w 0x341c26a82f314fe 0x17450840158bca 0x21ac32d820d0b2a 0x5e5b5864b0bca) (w 0x83625085cf0c49 0x5c20486278022 0x13dc20480168c73 0xe6c01d849b0a86)))))) (q (q (q (q (q (w 0x287419b46278c4e 0x37231ec5d30bb2 0x181415880e308a6 0x147a229c5d917fe) (w 0x336a28fc089011e 0x18cc63946458d46 0x1bcc59183130dbe 0x20a2189cca9112e)) (q (w 0x2ae05880c10156 0x22843c546479032 0x1fcc21486470162 0x33c421544299b12) (w 0x2a545a983168c8f 0x20e2324c03505fe 0xe3401a426d84da 0x27e060809e8ca7))) (q (q (w 0x197e3f984d10292 0xbec331c38d06d9 0x52432f8dc3120e 0x19b63e58b228cbf) (w 0xdb41c6803506ee 0x197c3fc8801100e 0xdde26881490fe6 0x5241b6838d0c91)) (q (w 0x1ff441a883709a2 0x36221bbc3771036 0x29ea055c7f30156 0x209440c8491186e) (w 0x36240a480ab103e 0x167a055c37707c6 0xdde120824903be 0x13ba2cfc9c314a1)))) (q (q (q (w 0xb9c343837700ce 0x27046a2809108a6 0x4fc2bb85a703ae 0x19e19e84910a62) (w 0x77c2d389c10f65 0x1a540338843027e 0xc32033c33d1342 0x2af44f28727003e)) (q (w 0xf7c60685bd1646 0x6e441485471ac6 0xcf4033882b1062 0x2702033c0b10fe6) (w 0x169c3d2830d83ae 0xcf409f86950aee 0x32a22dec0ab00ce 0xed428d8277071e))) (q (q (w 0x11f44d28bbf088e 0x315c0d782d10a32 0x12442de881914f6 0x524033881f104a) (w 0x21ac1db40678156 0x5fc0d08bff007a 0x169c4e0823904ba 0x1ffc32c81df0aee)) (q (w 0x4fc34a80d71342 0xcf403387f91b12 0xdb441340678156 0xe84285417f9b26) (w 0x1fac41981df02fe 0xcf4033881b1076 0x242404f40678156 0x5fe26887f30157))))) (q (q (w 0x1dbc0948ccf115d 0x49c49e425d8fe2 0x142e3458c2908a6 0x241a28cca190c89) (w 0x1934439812704ae 0x97428c838d0a16 0x24dc4a08a950922 0x1e2c40f8825035a)) (w 0x1fcc17f84f902fe 0xd7c3c3417f8cba 0x5fc3fc8801100e 0x5fe03384290fe6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,144296673280160487534162332966706013962280),(2,262474118335216235877002027027),(3,262469584605138265085242023954),(4,8560081975006121230376),(5,220453289377796),(7,125354191388688),(8,14631420108),(9,9002812838869591425076),(10,9445818460258180800552),(11,9445818460257509753006),(12,1013428123457339524),(17,262473514610288786449551917081),(21,436901395019825184),(22,8154397735417671721012),(23,684629066641383558),(26,387356301359226901),(27,1613965),(29,12953264180),(30,15436669071),(31,123709421002837),(34,252569994295893152610138660868),(36,4161183751),(39,936845489248239751),(41,574460400068223070638363279400),(42,1569455792011512724973626516187136120684354349602408038424),(44,1787975784867209222),(45,508950742586220566),(47,963876435478650966),(48,9002961470858078748724),(49,950362887817560116),(51,8855473106453068455976),(52,87046828408798008286838791),(53,123709421002838),(55,27490945146916),(56,279806488622827546627782549528),(59,262462633429285465652918951943),(61,292756517445353489),(67,79723788034088),(68,84121834545192),(70,79723788017704),(71,84121834528808),(72,84122371432488),(73,633897844149807280532712071321),(74,9224227824150619832372),(75,123709756727453),(76,8117274519700469129233),(77,292768064666509353),(78,118207298977924),(79,32039707442610057184083992),(81,936843839980740648),(85,3911097099927985496104),(87,32040113293509223950958624),(88,712789),(89,80273342496853),(90,46733271146501),(96,55531041988661),(98,1260140484443277444373002052502276237535813636),(99,1010192925890979669755977891884),(100,117655261069376),(101,12885778485),(102,364827307971584009),(103,106115288473640),(104,53330676514848),(105,88255274414892394825711620),(106,8560320621249506484249),(107,1153053461439013079),(108,1013428127551463577),(109,1026907036435193956),(117,1270061829666062363),(118,454910296910757896),(120,1108011409998159889),(121,126458535805143),(122,40046178090181843366192262777848135696),(123,60480052076566),(124,7748474770410060284051),(135,609138438938087785239549386760),(136,8412152194057900466201),(137,8265028657513101426828),(138,1130506872912248884),(139,86321528971316),(141,86321931657268),(142,84122639835188),(143,86321663090740),(144,85772108734599),(145,1085473625685524496),(146,56631425908743),(149,15089828494601804316697),(151,508963389251969103),(153,218258896773124),(154,32040260853939468195242022),(156,9076806952710480142353),(171,9798992004),(175,9002857885867223064628),(176,833201118925619224),(182,54431530385428),(188,564568668145398015521043259417),(190,1085494519158980801),(191,72544035688063533033365544),(196,382843356084346917),(197,117268165906562138230816784),(199,3910939451399428431876),(200,66497856761722834489753684),(203,68007870329103000978653317),(204,860273850625073204),(206,3911164636328599166998),(207,1677885447),(213,1260136400389976404344214264434485898888159269),(219,6510207044),(220,8449572657244570042420),(221,508963388110790697),(222,32039670517602760693850118),(226,3173222820734786772998),(227,8892375605649576943809),(230,3911101592532161044527),(231,10773132750418941878276),(232,2056252),(233,10773348923201055662084),(234,10773348927599370608644),(235,95118829191208),(236,32038895677777275611611174),(237,125905692565544),(238,90718635196456),(239,125905154768936),(240,125905155432488),(241,95118829854772),(242,125905692565556),(244,125905155432500),(245,4630945797),(246,1026915284114505769),(247,132505581133996),(250,1085494519158644788),(253,1819512527936544812),(254,55529901105197),(257,7584129109),(258,96218475716648),(259,127005338427432),(260,127004801294376),(261,9261305974725362942087),(262,77380144857960215316136109),(263,272378848977415569041116217388),(264,1010192925890939131861572091948),(265,105565531840553),(274,1085495069047971865),(275,101716705206312),(276,62128782958640),(277,8892294497417588015120),(278,6912925703),(279,9445602264932588593204),(280,72846488364282292471103628),(281,128104984256552),(282,128105521127464),(283,8412422444675662381108),(284,9002839860471919697972),(285,128105521225768),(286,26391030824985),(287,1153053461505999038),(288,6789194543930004275240),(289,8560118009300832780328),(290,105565532651561),(291,8412399903034737016852),(292,8560118009300832550952),(293,8560118009300698333224),(296,16175128769),(298,1085495068847775951),(300,828743702880755764),(303,508942496181723153),(304,8117414155483543019572),(305,55531041890329),(306,1080994767486582974),(307,12483674284),(310,62127776178221),(311,55531914272813),(313,67076987822125),(319,262474421304563420480747544597),(320,123314603001751481291939888),(322,5838807047),(324,15906668685),(329,56629546852399),(333,77380513806356338425209040),(334,262474420308416722501153996804),(335,83818033488076481926328495810368469039482829881401360),(338,17115859179570214324092283072542875665),(339,490947890425143316),(340,262473817284501594267361771545),(341,3099219650765100589062),(342,17614360275001251615841819186943934484),(346,216195324652478471),(348,33853723433401847286186060),(350,454917993894682649),(352,118780872937270045722378280),(354,15301697621),(356,262474421489152473253202247686),(363,7895661374394757095449),(364,106114751782952),(365,97318524297256),(366,132503030849576),(367,508963388178087996),(368,9445602257234933522472),(369,132503634845841),(370,106114751766568),(371,97318390079528),(372,132503030833192),(373,120411020517526),(375,17181876462),(376,106114751537192),(377,132504104607784),(378,132503030603816),(379,32040260898986457705947156),(380,56629546967087),(381,3099332256699643002901),(384,1076487317488115869),(385,9003092051051304787993),(388,12550823988),(389,12013690932),(390,55617007948419650426404904),(391,69823768085957487675777077),(392,6778691637),(393,692767312497774936834540354365620622258285736348243787780),(395,144296839413377551044330620661747855720472),(397,17614299400537457159160823277521403925),(398,557139515535182844889492668468),(399,846777896022474804),(400,9002857885867223318580),(401,9002857885867223187508),(402,9002839868169239298100),(403,9002857882567748780084),(404,828757449729155124),(405,118761685434451),(406,1008892088639037473),(412,106115287646248),(413,1008889889078911009),(414,101715093651496),(415,8486515702033005355061),(416,1099004210743418897),(417,105565532651573),(418,101715026550825),(419,131957033566249),(422,1787973037229023250),(423,130307430523052),(424,262462935697575306264228020228),(425,594281042625068493289894182937),(426,436884902009708561),(429,66498004403234366580424757),(431,4169441598849413455897),(432,67077793030189),(433,34156065577779894736330772),(435,74357793379401199376343190),(438,1080990368836075673),(443,594280738880804917057249771560),(444,1753244),(445,9002853371271070253108),(446,106115557072948),(447,8486398587000874836113),(448,31406520646039184442822202248969650200),(449,103915459944500),(450,8892375604548789968948),(451,105565801119797),(452,1044961014946766885),(453,18740268850078895055216646),(458,35737685041184),(459,12953575596),(460,8412580045370564280345),(472,463926291318824992),(475,118211594469529),(476,55528558764037),(477,84122438516868),(483,15973769406),(485,1035951624051941529),(487,238718269719232517),(488,14942245523266927247366),(489,8560320698773867495464),(490,77380144799407922535186485),(493,2190762711011701818879266997616686),(494,56631291994137),(497,15034138720),(498,62129655570511),(499,140744401281065),(501,1031444175261311109),(502,382841706414252057),(503,13691822212),(504,4095636594410358423596),(506,53332153065480),(510,5839126535),(512,2150183033198643116695807202729988),(513,2951785325157102559250),(514,262474421489161483201370275844),(515,62129185497141),(519,25257624099624795870183698841601409048),(520,140753663353004),(522,247606143699950350403966803974),(525,74355948452768604620455984),(526,33853944789819433645621292),(529,8264825944947502260245),(530,213856689512452),(531,1107989970193014854),(533,1837526928123871308),(535,1130498624762978356),(536,594281042256061550366932074521),(537,72846340952475784269037701),(538,1080990919195885743),(540,34156065546254697680699440),(541,968354193227153461),(542,37936372719621),(543,224307217989731),(545,70126147029240944149037108),(546,3579073717151432409120),(548,56631426015279),(549,1769937196162367492),(550,1013430876934561989),(553,594283460661215665991413801040),(556,30831298131822893934518276),(558,74356575687098711925628980),(559,277330609134629154882717171756),(562,14362476560),(564,62129655373872),(568,9445818463005751959728),(569,1842030526073380910),(570,33853944789827131569438764),(571,1576312652513787964),(572,3911137635074820374599),(573,132506252337342),(574,62129655259153),(578,62128917241935),(579,436900846203306001),(580,33551454981413505637761068),(581,1153056210218057943),(582,9076807008793224478870),(583,53331481591825),(585,59377990410260),(587,1824004580007002116),(588,77378373745322215969554472),(591,34156176055558711644823556),(597,53327991848977),(598,963854438668697652),(599,75566387090065758589608086),(600,77380144830940816575168676),(602,62126769430560),(605,132506789388328),(607,32040334631915709328990228),(608,107),(611,128108608659496),(617,279806488991775915809702092820),(618,132506789404712),(619,53331683188761),(620,73752924452052736723288116),(621,53332421566486),(622,67625804152854),(624,131957033582633),(625,277332119812184740061650296850),(626,3099426816347825291268),(628,118761685827734),(630,477438191189008425),(631,126456656355462),(637,62129185456164),(638,1022420481855356980),(639,105014568730665),(641,132503634845736),(642,68912350773740464171720729),(643,1153056760040767660),(644,32040260898986459048255512),(647,1126026915469590591),(649,1040411787265081384),(650,88255274563533723457126437),(655,689131016530862120),(656,589329282098771385193415606280),(658,436884902009765913),(663,53332153065504),(665,1126018111255396393),(667,6936804518167793008680),(669,1126026915469590718),(676,17181843631),(678,72846340749789059206938664),(680,119687825592455987439812684),(681,262470492295753274420332183596),(685,65288783350142315902173236),(686,262474421489161484301217505289),(688,8892262974972264226868),(693,1062977070777794724),(696,131401304367238),(698,238718270792998917),(699,140753595891862),(703,869296994543566888),(704,779213449606889519),(705,34156065568755651575193646),(706,32039744191972570361397266),(707,55531042127892),(708,508950741915131945),(709,14905446628855235551270),(710,32038932571259375246786564),(713,8892362090994416820263),(716,2150173122121915136655680252084240),(717,792713258406567976),(718,6494033123002691936296),(719,9224480026824297685040),(720,722987208006830026910370938884),(721,1787985682753593353),(722,1008867896028037184),(724,11207614486),(725,132505581133981),(726,7181492262),(727,302088200883787143912926838834),(728,7248289851),(729,7248248891),(730,1085490669928587360),(731,9445746394416530587712),(738,252565763055637102942576877574),(740,633899657944220942059687976982),(744,534853873601235722806479700113),(745,1035888393072222230),(746,131957301805228),(747,7584129092),(752,9076883578784056729640),(753,1648378493358686254),(755,1085494519158989007),(756,60480052248617),(762,56629211242513),(764,8892393618947298459688),(773,1035946675981140174),(774,77380329293858161827479592),(775,1153039709019553833),(776,113809923711111),(777,5192905997578265542211120242606120),(778,56631627604047),(779,77380107932946871176667289),(781,262470492037476332243771572268),(782,77380107928443271549296793),(784,6510190624),(787,348489191548199489154535234823042492637236),(796,42540184515161070453434489000730935469),(798,9445768839835825782806),(800,59243969834169126936748056),(801,2292174746636810132820841663340548),(803,279806488733480985624790384689),(809,860234813532446741),(811,9076897086833086128180),(812,16443547700),(817,1080990368835772479),(819,5704417285),(822,508963388446597140),(827,255045269948591727322652147716),(833,2398355985748044619813),(835,17181819070),(836,8855121764102300934165),(843,213856219611140),(844,118210453282963),(845,216055242866692),(846,486423947618140204),(847,1107989968850485286),(848,1751958533056086060),(849,222652312633348),(850,3318039),(851,224851335888900),(852,62129185660948),(855,22541666254855),(858,3910988990995329368068),(859,140752992198846),(860,1548379),(861,3318037),(862,7248289845),(863,267427088340627182875799044140),(865,8855301930081587634214),(868,3350807),(869,3219739),(871,3318043),(875,3318049),(876,262472305868936625201118117904),(879,3252517),(880,16779108527),(882,3350821),(885,1564844),(886,30829305680793252013326340),(887,1769972931565568044),(888,1751958535203831884),(889,1783483730447679532),(890,1769972933713313868),(891,1819512527466643500),(892,1842030525603495980),(893,8855477605656192819332),(896,72543851184592903434584209),(897,32038784961277988551409668),(898,131948576514089),(902,19345137678335519978733572),(903,84122639433780),(904,140753998692475),(906,32038895677780574549164076),(909,1463728157374275628),(910,5704917069),(912,382828510462550021),(913,72543961599320227121758308),(914,1806001730732277836),(915,1824016129241759820),(916,1783483732595425356),(919,1013429776952729684),(920,454917444138770437),(921,56628070391833),(922,3318111),(924,17181425775),(925,8117351105088961257524),(928,127008090284164),(939,131951194325124),(946,477438192128532521),(957,22542538678277),(960,596756620472184342478569414681),(962,707149813825806388),(971,46734613463045),(973,132506252443793),(977,436884902143926289),(984,26391030702085),(986,47833453633555),(987,56630687506451),(990,4094124070),(992,6912614447),(993,60480052568151),(994,47830433693704),(996,1085491219684073617),(997,6644473876),(998,131956026753228),(1007,3910998008641085620268),(1009,1080987620459790493),(1013,828724460621832244),(1014,3210111799784886149124),(1015,4169441576306472042500),(1017,16107004001),(1019,62129185497105),(1026,47831507476500),(1031,1153059506068365489),(1032,846763051474583604),(1033,55529364168745),(1034,508962287257034793),(1035,604171564735598769665130831893),(1041,192420978090061),(1047,35737148137504),(1056,62129655373895),(1059,7305658333200229924999),(1062,1153045214430601361),(1063,6778691620),(1064,74357719596934553157288071),(1066,141300197097568),(1067,7248453700),(1068,113260906021007),(1069,67073766473773),(1070,46733271146521),(1072,32038748090314436808876057),(1076,47830903496724),(1077,17181819091),(1078,51682885484569),(1079,4161183766),(1080,508963387104108580),(1081,118761685926038),(1082,1751958533525987372),(1083,864795043981426740),(1084,84122774044756),(1086,8892186424225972928657),(1087,3911137635074820390988),(1088,1108003719927611545),(1089,140753663484076),(1090,137455464095937),(1091,436884900734509078),(1092,103915527053364),(1093,262474118076930293647676858374),(1095,262473513872351464558688509956),(1098,3557064724),(1099,32039854985043497118449708),(1102,140750441873584),(1104,62128917061657),(1105,7896039713597162946600),(1106,105015844151461),(1109,7584129084),(1111,508942496047505425),(1113,74357940935341591244529842),(1115,1652879343401680972),(1116,135256105033885),(1117,32039670540121858879045636),(1118,56631426146372),(1120,4026966052),(1121,8449437545956878884916),(1122,4161183782),(1123,10773132750418941878293),(1125,81915294171144),(1127,1026926273861558336),(1128,1153027620231053373),(1130,7584096288),(1131,633898146676441616215547707565),(1132,9445818464106941382829),(1134,16845750444),(1135,35737685065760),(1136,67077793128493),(1137,1153027619828400285),(1138,6778691666),(1139,9445840983754748330160),(1141,12550643862),(1143,436896995362414609),(1144,38487470710809),(1145,106115556941876),(1146,8187813941),(1148,8187912261),(1150,32039412254169732741447724),(1152,508960088904769561),(1153,1022420481855488052),(1154,46732801245209),(1155,4362510356),(1156,46733606690841),(1159,62129185644621),(1160,7248453652),(1161,11953999126450703827014),(1162,1085491219952541841),(1163,118208037281844),(1164,9445840983751459577908),(1165,679996),(1166,5704810556),(1167,55531042111558),(1171,382835108740366361),(1172,5608458778880814489624),(1174,14610330271413866733609),(1177,120410953269398),(1178,968380034300379220),(1179,2147688455),(1180,869298642468118553),(1181,3557081110),(1183,5838544903),(1186,7674638263315883761806),(1188,4026966036),(1189,8892267487368790024334),(1190,16510730427),(1191,936845489248256133),(1192,7674552683927042113669),(1195,123708011643037),(1196,9999917138),(1197,8188207205),(1200,932341889620869256),(1201,9445818464106941358256),(1202,26391030841369),(1204,495452589698629654),(1205,1153027619828146228),(1206,62127104729096),(1208,140753462059223),(1209,8523413684433733386406),(1212,968358592548855860),(1213,46732801286149),(1214,106115557081245),(1215,9003042556540749717573),(1217,8412580050868995006528),(1219,2550317075),(1221,62127776047145),(1222,1153054010859258063),(1223,67077793423420),(1224,9076870067985173766183),(1225,1013428127484280985),(1227,62126970707985),(1228,1085464827512627252),(1232,101161848447028),(1234,62129789476881),(1239,95669055627316),(1241,262470492295739762522609688622),(1244,60480052453414),(1245,5838782483),(1246,14942326625993236824068),(1248,6789185535630768283700),(1251,8892344050210917417096),(1257,47834259169287),(1260,1153056760711856300),(1262,8449626711987856973876),(1263,140753998143510),(1265,140753998561452),(1266,62128917086216),(1267,8892375604550803234868),(1269,91812442480676),(1270,106115355779217),(1271,218254736023556),(1272,60480052543529),(1273,15053052129185513529376),(1274,1085481321462112396),(1275,401453),(1276,60480052568105),(1277,1080950232232017972),(1278,283753167555133465),(1279,6494033123002691993736),(1280,140750441906352),(1281,508942496047636512),(1282,7584178224),(1283,67075914219597),(1284,69217939977452939333476404),(1286,72544293924466170484916277),(1287,279250666902462485),(1288,118211594469526),(1289,32039855016569794759639046),(1290,1130530513351966886),(1291,5838979091),(1292,4160954387),(1293,46731727372293),(1294,17181818943),(1295,9224480026824297545776),(1296,47833453936665),(1297,104463672156295),(1299,72846562344937014544752692),(1301,17614360282423753031277945581752983558),(1302,1130504672546816052),(1303,1108004270019067927),(1304,56631426277455),(1306,47832111587335),(1307,950360687451996212),(1309,1842018978516606982),(1310,22542136057878),(1311,62129185767492),(1312,876604),(1313,8560320621249506541621),(1314,66800715545551981398753420),(1316,6577340475),(1317,491579),(1318,7584129060),(1319,3910998008641286946860),(1320,62129789739056),(1321,463924644199129120),(1322,884787),(1323,1044961013336121397),(1324,137454927143102),(1327,132504104698032),(1328,6778740821),(1329,7248584789),(1330,277330607695589446404865884176),(1331,1918569481602930360324),(1332,3099287203109908037636),(1333,22542136057876),(1335,56629546958889),(1336,3288719382),(1338,88255311515560969450618884),(1339,131407076188294),(1341,3800421136334898528272),(1342,6778691661),(1345,532539),(1346,508942496181952553),(1348,132506654875838),(1350,43985163067417),(1351,62129185660988),(1352,7449518127),(1354,56629211316271),(1355,22542136057863),(1357,1085494518219399313),(1359,436884902144024601),(1361,1153058959735447742),(1362,118761685434439),(1367,9445818460806795624557),(1368,594281345004011761899538546821),(1369,745532),(1372,14905446628855168466976),(1374,6107603012),(1377,8707750515283405938852),(1379,56631627472937),(1383,9445840982105078423750),(1386,110620881945344067928195118),(1387,62129185620016),(1392,1108003712746020902),(1393,12684271684),(1394,62129185660996),(1395,2056300),(1397,986391683024453772),(1400,508966136890007593),(1401,9445859000902171279566),(1408,14315123789751604518916),(1411,7969961798434873802886),(1416,132506654875825),(1418,55531042029576),(1419,1108009217821393049),(1423,62128916791313),(1425,62129319985231),(1426,7248240693),(1430,7600914337965114785926),(1432,7584096350),(1434,9003096605238333579428),(1435,1247555376938336332),(1440,132506655170726),(1441,1153027620096901292),(1443,2150158270771006055183735801028612),(1444,140750441873565),(1445,7121298999747664085137),(1447,62126970576913),(1448,9003056068993060470933),(1449,6778691604),(1450,53332421566496),(1451,4362444832),(1452,52232909922324),(1455,508962287592579113),(1458,34156176258245986597060666),(1461,140754267545831),(1464,123709823779009),(1466,4169455102501000265774),(1468,6375989316),(1469,140744401141801),(1472,1108004270019068039),(1477,8254898198),(1479,138003206561927),(1482,130307162087642),(1485,279805279438555332391464910852),(1489,1013428677172764817),(1490,131957301805245),(1492,508967236401635369),(1493,35737685082148),(1494,8892253978219175354504),(1495,2597141),(1497,128108541542441),(1498,9445818460806795878576),(1501,972895727280881800),(1502,1108005919353659542),(1504,3172948079714691497988),(1506,123709487784083),(1508,35738289086496),(1509,1013429776952729733),(1510,119861130412236),(1513,707149264137011284),(1514,8301958157414907936913),(1515,2150190453282059294599408634609668),(1518,1071984270166999238),(1519,1085495069048881318),(1520,4169428084752600719385),(1521,123709488111800),(1523,62129185398829),(1524,981889732597473426),(1528,8187715629),(1532,4169455099752220884998),(1533,1153052360920580246),(1534,4026900517),(1536,3557179437),(1538,1153054010859167901),(1540,62127776063527),(1541,8187813933),(1542,55531914567716),(1543,10256777048638680662034),(1545,973053817796476423029286813700),(1546,1044962114592628775),(1549,247606143699950350403966746630),(1550,1008926177124515936),(1552,14905446628855973748768),(1554,454892702778335252),(1556,9224480054319940878486),(1557,1130538760830238870),(1558,9076870059187202670742),(1559,972895727280881799),(1560,1130538760897486998),(1561,7969961827022176043140),(1563,6510092305),(1566,1918569482702643314692),(1569,3910998008641286930471),(1570,1076479072627450006),(1571,47832916992025),(1572,15034196175),(1574,62129185521700),(1578,62128916733969),(1579,56630687957060),(1580,56628070391816),(1581,56629010014249),(1583,1108020212937572502),(1590,3763527633344072458260),(1596,262473513614020486333089488900),(1598,62129789771824),(1599,2400521),(1600,3959857172),(1602,35738289086512),(1604,9076838540038198648975),(1605,53331011706888),(1608,6308945939),(1611,53330877685777),(1612,55531914371117),(1613,968375085223280776),(1615,436884902143983641),(1618,56627600588825),(1619,884827),(1620,34156250045217882449068076),(1621,62129320009813),(1623,1040455223410622617),(1627,218255205802004),(1629,224855832395801),(1630,436871705521192977),(1632,123314566148801228077367340),(1634,83419017873729301663358980),(1635,43985028849689),(1636,32038674240281149647765508),(1637,508942496182009897),(1638,8264825944944012353545),(1640,56630687809577),(1641,35735805804561),(1642,382851053739630612),(1643,62126769553453),(1644,508960088904769543),(1646,29140413947945),(1647,8188207181),(1648,26391030841351),(1649,35735805788177),(1651,262470492295757778017409187846),(1652,120409275211926),(1655,7969682573058819367045),(1659,30225543832836829366861830),(1660,1013430876934627473),(1661,113812205387921),(1664,35736879661073),(1665,436884902144081945),(1667,132506655138011),(1668,9224362942036186472595),(1669,3099161102320341663748),(1672,936828446482432135),(1675,56628405936150),(1676,463918593932075033),(1677,32038415994872964826841092),(1678,47833453740057),(1679,463918595072925721),(1680,1152978135294722073),(1682,14462751813578181165097),(1683,463926293466570784),(1684,2150190453282059294601059043024902),(1685,28412966872728175315566596),(1686,10773348927599370608649),(1687,14905478176593689411616),(1688,828746454008995975),(1689,12818505747),(1690,508963389520404559),(1692,9003074083390563582116),(1696,495452589698629695),(1698,702640713217089569),(1701,134704671678662),(1703,216195324652363781),(1705,13429734148748914237484),(1709,137454054727873),(1710,508942495577907241),(1713,59380540940373),(1724,1044962122311327951),(1725,279807394320928447888084844550),(1726,17593863946245),(1728,132506655170695),(1729,32039670517602758277931028),(1731,118761685827763),(1732,14362869824),(1733,554004883889045550),(1734,9445602264933327028381),(1736,8264789925498010206256),(1738,8523251542751781896334),(1740,508967237810921513),(1741,118211393077398),(1742,7382818823),(1743,5704417299),(1745,126457864577158),(1746,5704744980),(1747,7583998029),(1751,123709488152729),(1752,7895895594564756512854),(1753,1824004580007124998),(1754,382835108136296470),(1756,1040450275608510671),(1761,4362510372),(1763,29140346839060),(1764,8892375605650248040624),(1765,53332018831392),(1771,9445602264932790157469),(1773,463909248888594464),(1774,120409275211918),(1780,9076834032590415126734),(1781,218254735982601),(1788,1842018978986401800),(1794,8523260514761362112552),(1795,1319610221861216265),(1796,118761685926023),(1797,382828509992763397),(1798,15436791910),(1802,140752589619405),(1806,140753998930110),(1808,477428294980108294),(1809,97309530816537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c3fe89090f1d 0x1baa0bfc06702fe 0x19742748c2906fe 0xbf40ee832684af) (w 0x51419989fb02ae 0x1a1212ec917024e 0xe341d381d183a2 0x3114444825c8853)) (q (w 0x19743408af30be6 0x19d41b2825c8a17 0x142c326866110e6 0xcb432e86590852) (w 0x80c298878d0f22 0x330228cc4911142 0x2d5c23381bd07be 0x24dc29684d71b96))) (q (q (w 0x14643cc81ad1976 0x1fcc0bf84f90d2a 0x209228cc0b100ce 0x19c28c878b1142) (w 0x169e46a88068a33 0xffc1b2870d102d 0x5444ef841f0cea 0x77c0a580ff020a)) (q (w 0x122c598839906c6 0x124432e85a70d2a 0x200440387871b12 0x13e428c88030ff2) (w 0x139a28cc17f00ce 0x1a1c3268b8f14ee 0x2722d3c65d0d0a 0x1bac285842f171e)))) (q (q (q (w 0x1a5424585a7071a 0x2c441387a9122e 0x13e40bf85191036 0xdbc068406780ce) (w 0x3465d68010813b 0x1eb441e81df1381 0xa341c883b30f82 0x268419e8cc10df2)) (q (w 0x14b454184c108ce 0xcf46e58b570a62 0x5fe03385f7013a 0x122e6cd8ce90021) (w 0x524285c0cb013d 0xf5c57145198162 0x12ec0ef8443063e 0x17ce0488c9a8b7b))) (q (q (w 0xcf42de86458eea 0x16e41eb85f88b7b 0x244426787ab0c93 0x26842de80fb0236) (w 0x268441445bd867a 0xcf42de81b90cbf 0x2c40bf81af0a32 0x2c4055417f80ce)) (q (w 0x19243c840ab8196 0x21fc5308abd194e 0x2ba28cc4c10162 0x17dc28c8cbb0422) (w 0x2d5c6e584c10162 0x2be298852d08ce 0x1044375860914b1 0xf4c2fc83850c96))))) (q (q (q (q (w 0x3ec08942118976 0xdc48e84cf06ca 0x945a3411387ae 0x2d4c2e388bd070b) (w 0x29845318547181a 0x8443c883df14fa 0xcb40d687930226 0x2ba1e9c4c1015e)) (q (w 0x2ac1e9878d035a 0x2be0bf80670162 0x223c2968615112d 0xe543108ab3071e) (w 0xbfc54a836f1792 0x5fe4838dc3004a 0x2441c68bad0915 0x1dbc3d282fb05ea))) (q (q (w 0x241c09f817f035e 0x207c0a488211b86 0x92c047815682ff 0x27041bd82dd00a6) (w 0x196411c84bb0236 0x7ea11cc1df067a 0x11cc1da83af04de 0xeea125c42b0e4e)) (q (w 0x1dbc29b8d31022e 0x92c5598c3706ca 0x20742a383b114a6 0x18843d2811b0472) (w 0x17ca125c33d1042 0x92c0d7876f0e1e 0x207c033817f067a 0x3d43d2417f815e)))) (q (q (q (w 0x1afa07ac1af0ede 0x376c5aa82b908ea 0xfec1ca86210a5e 0x942948d2a84df) (w 0x370c483822d14f6 0x524410826f035e 0x9bc07a824a84df 0x17dc0a4817f1032)) (q (w 0x3d6057881f00ce 0x1f40938aa51915 0x349c160417f8956 0xa4416a86fd0dea) (w 0x2a7c46f83951566 0x55a125c1ad06de 0x4421984a5009e 0x77c108803713ea))) (q (q (w 0x562137c2f50976 0x117c20b84131456 0x294c541853116ae 0x9bc40e85470762) (w 0x1dbc1258937122e 0x3cc31087a502fe 0x13e441080670bee 0x207c07a878b035a)) (q (w 0x11cc222424b815e 0x376c3108b550856 0x92c40c83fb0a5e 0x207c07a878b035a) (w 0x492057c0af1042 0xe1c14540f58c56 0x76c2b580370226 0x49625d82e90b9a)))))) (q (q (q (q (q (w 0x99c01e85ed1859 0x4fc37588eb034e 0x1ffc09287a10cba 0x1fe46c480670622) (w 0x8e43d04125815e 0x49419e89a10ffe 0x49605787f900ce 0x24144888389099d)) (q (w 0x245c137424b820e 0x5fc3d0876b04df 0x3cc1cc84bb0496 0x362409284f90f0e) (w 0x19c05787f91002 0x223c4de829c815f 0xe541d7838f03f6 0x290a092cdc306de))) (q (q (w 0x622125c36f0976 0x370c125883307be 0xf6420e41898ffa 0x8e611c87a88497) (w 0x1be40018305181d 0x1b240fd828d14ea 0x10ac39389c10dca 0x1ea445e85c7037e)) (q (w 0x29842a38d63181a 0x8e441983df14fa 0x20dc0a48189067a 0xe41a80b10ffa) (w 0x98c41984bb01a9 0x172c2b440d58ffa 0x118c45e8c1d0a8a 0x9fc17e8bd68313)))) (q (q (q (w 0x2d5c00984cf0036 0x10ac22083ef1506 0xf5c55e89371976 0xcb4137833a8473) (w 0x8441eb81890472 0x20dc25d81df0cb2 0x206c05888270f1e 0x1b9446382ac8313)) (q (w 0x171c152842b053e 0x151c6b18c0d117a 0x20cc1ef8a7d14c2 0x1e3c07980d50312) (w 0x2c4413800309f2 0x20dc40d88350ffa 0xe03385f7015e 0x241c033c0fb1775))) (q (q (w 0x2be5e284f30a3e 0xe5415d8a830625 0x22ac55980b511be 0x190a06acda706de) (w 0x383417f8dc3152a 0x2d406580af1062 0x3ce00180b106de 0x147c27980671291)) (q (w 0x594259895880cf 0x2f1428f84f310e6 0x1640e988948313 0x6c35086f30db6) (w 0x21bc00c82950402 0x62409381411276 0x32ac033837306d6 0x36244008807178a))))) (q (q (q (q (w 0x3ce00180f31006 0x49c26684b31421 0x18cc22483128313 0x320424983150b86) (w 0x19e211cc36f1566 0xffc03442638b86 0xc4c1608cf70da6 0xffc6bd406986de)) (q (w 0x112417c840f0c66 0x404131806904a6 0x369c1b78ab30472 0xaec2ef860480d3) (w 0x1b6c37886a10906 0x124c18c827503a6 0x2a3c6d3810707da 0xdbc55988490f26))) (q (q (w 0x32ac034831683a7 0x242454a868901aa 0xdbc05a82ff120e 0x2d40e980b10a4e) (w 0x3cc00180cb06de 0xd84591840080d3 0xc5418c862f0c66 0x2d66d380b51566)) (q (w 0x2d41b9866d0045 0x201c3c381071956 0x3cc03488031002 0x83c2e08ca880d3) (w 0x253c0a28018816b 0x32e05e82db034e 0x6206ac33d0371 0x46c617816b011e)))) (q (q (q (w 0x14f2079c33d09e6 0x36bc4c986111b46 0x28dc30541b989e6 0x145c6d2842d01f6) (w 0x13cc3d581df0372 0x2f14079833d0796 0x50404481688373 0x6e41b285370032)) (q (w 0x2f1419e84f31956 0x2f1407987b30f5a 0x682044c00300d2 0x27ec0c180c3028a) (w 0x2ec3e641419112 0x2ee02780e3014e 0x2ec251849d0f99 0x193401e8a108177))) (q (q (w 0xf632e8c29034e 0xac4168859d0ec1 0xf41c686eb075a 0x6e63cc89fb028a) (w 0x38c05280b904cd 0x35c6f48539009e 0x197404380bb086e 0xeb439d8928809f)) (q (w 0x65a05cc38d0742 0x186a06bc785011a 0xeb42e182990bb6 0x38e168847d134a) (w 0x245c0a280d70031 0x1f8c24e894481af 0x1bac05c819b05ce 0x6e43c280d7007a))))))) (q (q (q (q (q (q (w 0x369c55980e30ec2 0x1dfc3ca87990f26 0x38e653840e8173 0x27ec336804117f1) (w 0x18c4591404181f6 0x1bdc55e84c90e4e 0xbf43208a9507ae 0x1dfc0718041064e)) (q (w 0x2e41b2837106d2 0x1e440ef86591b4e 0x1e543cc87931956 0x2e60a2803c8083) (w 0xf8400540e393f6 0x5bc0a786cd0842 0xc141ab85ff0666 0x286455986650b62))) (q (q (w 0x1bcc1fb834c832f 0x3ec6d241b98f82 0x23f4241860483a7 0x369c5598a411952) (w 0x109c66a8606841f 0x83c47085c30c5a 0xe3c1c681530752 0x15e419a41538722)) (q (w 0x170c31784270c06 0xe3c1c6820f11c2 0x120c0dc42398722 0x8e416386470373) (w 0xf4093815301fe 0x2904559865d0eee 0xe3c1c688af1b4e 0x18b41f28ce682a7)))) (q (q (q (w 0x170c0a5812d0252 0xed4107823911c2 0xe441c78ab31482 0x94e06b803c8473) (w 0x1040e9838d02a6 0xccc1008d1a82a7 0x64093801b066e 0x245c3bb80b9007a)) (q (w 0xe0c40b8da484df 0x77c32c826f0dd6 0x9be50c8a410eea 0x16c40cb85fb1b39) (w 0x65c0dc88fc832f 0xebc66b8da71482 0x65e1d682bb1432 0x66c00c8bcb1289))) (q (q (w 0x5d401e804f0dd6 0x245c3c280d706f6 0x65c41e81df0cb2 0xeb415882bb04de) (w 0x74c0a98cd7075e 0x54e02088af151e 0x27ec66980d70ef9 0x6e601e80b9024e)) (q (w 0x74e2868bcb0145 0x294027831d0032 0xe0c0d482b10efa 0x1bac1cf83af075a) (w 0x54c48b81b9071a 0x24dc1e841538082 0xb1c1d4812703f6 0x65c1c68239007a))))) (q (q (q (q (w 0x29040a987ad0f66 0x94a0a9c0410cba 0x127405140e381c6 0x29418e80190fc6) (w 0x28c173804e8147 0x245c07186eb073e 0x1bcc6d98cb6809f 0xe9449b8a0503f6)) (q (w 0x56211cc391074e 0x1bdc3798db31bd6 0x94e25a893702b3 0x67e0cf866d1c41) (w 0x67c0a5827f066d 0x1eb4027877684df 0x2864137825284ff 0x9be1b883690472))) (q (q (w 0x9bc3d7804f0ef1 0xd9411c825f04fe 0x56213fc36906e2 0x286449b83b30f82) (w 0x6a4027877c82b3 0x1ecc0dc838d02b2 0xda413f884b1092 0x1040a9836506e2)) (q (w 0x10603480030112 0x33e424e81871a21 0x1446ee81a50f9a 0xe34380814700ae) (w 0x119408b8ba3032e 0x3543c688af06f2 0x2c44188cab1052 0x35427b878d04de)))) (q (q (q (w 0x38344168cab1052 0xc05880411062 0x3cc3d0404180d2 0x83a044c787178a) (w 0x284a079c6a10316 0x5541ff83f701fe 0x125403e8b4f083e 0x49c4fd80d70ed6)) (q (w 0x200c1c6803d0172 0x201c40087a11566 0x120c3cb41478112 0x1b34392800b07ee) (w 0xd5c199816f025a 0x2e50c8665060a 0x1f45a782c9083d 0xa3443b412d892a))) (q (q (w 0x4b43b580f3009e 0x2c50c8ca91b3a 0x369c55987a1028e 0x200c40088070112) (w 0xf40938b8a8017 0x9a42e186eb0ce6 0x2e40381470016 0x38240ef865900c1)) (q (w 0x14dc3f580190ffe 0x1e1c0b08bc509e6 0x660058365100e 0x125419a826d1885) (w 0x35c193876b05fa 0x2e401e89fb024e 0xe341b288071006 0x1ffc3d0865903be)))))) (q (q (q (q (q (w 0x2004403800b1956 0x22620c84cc80c3 0x284206bc04f0ed5 0x329c1f985b91a72) (w 0x2d3c096841f07ae 0x1dc06b849500fa 0x97401e86eb04d2 0x19643d080611432)) (q (w 0x6465587ff03be 0x2004403800b06ca 0xc02088031b12 0xe0c375400b80d2) (w 0x19a00cc04f01c6 0x15e42134041978a 0xea46bd86730c06 0x24ec4378201071a))) (q (q (w 0x3f408181250296 0x1043c582ff1292 0x207c32e88251042 0x102c2ad404186de) (w 0xcf46d7813f1326 0x1fe4020806189e6 0x1e92033c0030016 0x1dbc020838d01c6)) (q (w 0x1dbc00c87a480d3 0x2094033878b115e 0xc00587f90082 0xf40938cd28033) (w 0x1dba033c38d00d2 0x1e94033825f009e 0x641b280610f16 0x20943fc80030082)))) (q (q (q (w 0x9432140198016 0xbfc4a488c1039a 0xdbc41288191042 0x244c2e1871a8083) (w 0x29ea027c49508fa 0xfec410804f05be 0x7c44dc406187ba 0x29ec04885fd06ee)) (q (w 0xeb415882d10ede 0xf743c5833d00c2 0x10440f88250a4e 0x6440c80030ff2) (w 0x329c1ed40618016 0x34d42a385bb0bba 0x1c3c18f40678f86 0x77c1ee878b067a))) (q (q (w 0xda41b28067103a 0x6440c804100c2 0x1fe4410881f104a 0x2e00185270016) (w 0xf2c4c68e150021 0x169a00cc68d09e6 0x2c434684f30ca6 0x301432983d480c3)) (q (w 0x24244a480610efe 0xdbc058800b0d1a 0x4f42b840618006 0x2f346748ddd122a) (w 0x11ec3468c050d0e 0x1e3401a838d00cf 0x2c41b7885d1292 0xc005806106f2))))) (q (q (q (q (w 0x11ec70e801080c3 0x6400540698d1a 0x2b414540778006 0x75c33480110b9e) (w 0x1a3423d89d90d0a 0x126c5da40d78cba 0x12ec0ef84b10022 0x2b0c10840e38d1a)) (q (w 0x3ce0eb82e90b9a 0x22f422f83ff0379 0x1042092ca7d0a8e 0xf7c48e412d8d1a) (w 0x1dfc1c180f30f22 0xe14123412d825a 0x29842a3884f117a 0x1e543c883df14fa))) (q (q (w 0x51c0798410828f 0x1e4c096836506e2 0x184001800b0d1a 0xc141ab407780ee) (w 0x1b2c377816f0cca 0x161a096c2d50dfa 0x20f40a583310c6a 0x4b43e08a71051e)) (q (w 0x28641d783ad0352 0x246406b80f3071a 0x2904559865d0bee 0x1dc20882e904d2) (w 0x2c001868d00c2 0x51e34681d081af 0xeb40d487c10259 0x51c1c68a19075e)))) (q (q (q (w 0x104413480d70f5a 0x1a342fb8ab31482 0x1dc32e80030016 0x126c2f588e681af) (w 0x301404b812d8022 0x4920a3c65d0d1a 0x51c3d687ab07be 0x104417480f3058a)) (q (w 0x35c1b2837106d2 0x2c34685f700ee 0x197a03bc0610006 0x356058833d01aa) (w 0x150c286849b1799 0xde43468c050a7e 0x18403b80d509ee 0x1e92030c00b0006))) (q (q (w 0x1a3420882e9028e 0x1de03080030016 0x20640338d331a15 0x252401283790292) (w 0x2064116836f1b86 0xcf418689ae80cf 0xe3439c8d4081ab 0x19c06a837881af)) (q (w 0x1e2a033c68d0a92 0xfec03380f39a42 0x18440f80771032 0x186001800b0d1a) (w 0x1e8420882e9028d 0x2c34680611b12 0xb945a140038006 0x1860f882428017)))))))) (q (q (q (q (q (q (q (w 0x19741ce813f06cd 0x154203bc00300cf 0x252408080591af6 0x19d202cc2ff1566) (w 0x3d617f805901ea 0xac417282d90835 0xb644d741258786 0xe740a9c3c305ca)) (q (w 0x5be1b18b3082b3 0x1f2c5ac866d16c9 0x2a446ce41879222 0xd414e8bc1149e) (w 0xdac0c381010212 0x1e645988da701ea 0x3d617f8c010fe6 0x1f2c2408a310a55))) (q (q (w 0x300407a81070046 0x8e17f87f30622 0x20ec3c78423033d 0x1dfa011c023106e) (w 0x12441ce812511e6 0x3d619c865d0f32 0x361c50986b90645 0xfcc1ff83f71a96)) (q (w 0x3fc0a889e5083e 0x2cc446a836301f6 0x23cc1e141878922 0x1df43d9839d05e2) (w 0x1fcc07a817f030e 0x23cc0a940f58672 0x3d41ce83390f52 0x13e426883a30046)))) (q (q (q (w 0x11640f584ce8047 0xe741e18339020e 0x1ddc3d682f11272 0x21243c9820318aa) (w 0xc03b8023106a 0x3d6067889c8047 0x8c0a9c68f05e6 0xe742d341878006)) (q (w 0x1a3c0c3818b89f2 0xf32011c0030046 0xce434888f30016 0x19ac172857e8017) (w 0x1620c3c6850792 0x61c2ec83651b3a 0x1e546d3839d0d0e 0x16634887990f26))) (q (q (w 0x21741b2839d030d 0x1663488059032f 0xdf433a83970e21 0xce45f1419f86ca) (w 0x187432e8059034b 0x16600180230d22 0x49c0f880550259 0x375c1c6886f118a)) (q (w 0x19743c9877f180a 0x7bc12d82f30d22 0xd9452f4055867e 0xbcc02a885d025b) (w 0x156001802300b2 0x484277802f0481 0x75c4b583c50932 0xec19c800b06fa))))) (q (q (q (q (w 0x15400182f30d22 0xc011805903de 0xbe2ec8a588047 0xb9416c8a5111ba) (w 0x225202ac3c30562 0x7ac4f2801f003a 0x7c428f8240803b 0xaac685893b01ce)) (q (w 0xefc4608949037e 0x166067814906ca 0x39e32e8c3104ad 0x368c0dcc64d09cd) (w 0x28422980e50d16 0x39c0a2843b011a 0x1dbc178839d0d32 0x13e43c587a502fe))) (q (q (w 0xc412849100ee 0x1de011881b0cba 0x1dc34781530315 0x361c19040778006) (w 0xe5c1bf81d71a96 0xbc419c88f30786 0x1e2c0bf876f0f4a 0x1dc01d84f91036)) (q (w 0x105203bc0230006 0xd841b28d9d131e 0x1a1c33081870bb2 0x209417f8d5b073a) (w 0x1e920a9c6910cba 0xcfc3c581531172 0xc03b881f0cba 0xc03b81a50046)))) (q (q (q (w 0x1de416816e8047 0x1da02fc0cf00bd 0x20ac02f878d020e 0xc05888271062) (w 0x2c406440778046 0xe8c03b85f702a7 0x1e9203bc0230006 0x5a40b5813d17a6)) (q (w 0x124420f8065019e 0x371a09ec3fb1036 0xa4c46a82d302a2 0x146c35386ff0502) (w 0x1ed403e85a300da 0x8409e878b17c2 0x12440978c57083e 0x861fd881b0746))) (q (q (w 0xbcc34780f501e5 0x20641fd8021104a 0xc27a8077103e 0xe5c6c640218046) (w 0x1a4447182e505b2 0x1a440798379019e 0x383403580b107f6 0x8601180030042)) (q (w 0x2c43d388f302b1 0xc01083390046 0x107c47c855c80d7 0xfec248812f18ae) (w 0x1b423784e280db 0x1edc26d84dd09be 0x4c468e81ff12d2 0x206440d878b07f6)))))) (q (q (q (q (q (w 0x8c0358821103e 0x1ae00180210076 0x84035800b06f1 0x30a2001c0030046) (w 0x2c44184021824e 0x33a467d80108047 0xbfc600831a80d7 0x1532036c9071b86)) (q (w 0x166c391407783ae 0x36e06d81dd0466 0x181a079c1af163d 0x3d665384690aa6) (w 0xaba097c9af06f1 0x17b416e82050186 0x7744d786eb02ae 0x2c441340c383ae))) (q (q (w 0x54617883c2827b 0x566479833902b1 0x2254640837318f1 0x5643d241699292) (w 0x2e00587a482d7 0x12a2062c0c514c5 0x3944b0828b08a2 0x19441db416f814a)) (q (w 0x62e18887fe830f 0x27e16284d1013e 0x31421041a5898e 0x31600e849107be) (w 0xd44628c0902d1 0x7434a8613071a 0x1fcc2a7865b0922 0x6942a58d7909a2)))) (q (q (q (w 0x295c40341698006 0x27c00181a502d2 0x184c3298906813f 0x196c2a58d790d2a) (w 0x61a0b4c7fd09a2 0x20ca0c3cd790812 0x1ff441d8169080e 0x27e00181a5013e)) (q (w 0x5a608381ad05ed 0x5a20d2c01b0e81 0x69422c854f058a 0xc2b9814909f2) (w 0x12cc517886e82d3 0x5a441d85870472 0x2174138865b07da 0x69422c8107112a))) (q (q (w 0xc2b9814909f2 0x5a44c1880682d3 0x69422c854f057a 0x15cc04f814909f2) (w 0x131c52b409f8006 0x31441441698006 0x5a416280b11062 0x27c6c4809f07c6)) (q (w 0x18fc1f5856c813f 0x4fc062c87305d6 0x6f627986fb03c2 0x9a41c080491835) (w 0x15ac01b835b032a 0x3ec08081bf141a 0x1f8c4838dc306de 0x153c04f82ff0efe))))) (q (q (q (q (w 0x27c0de8003098e 0xc2a584c71af2 0xc3c20387aa837b 0x744203879083a3) (w 0x744060884283a3 0x242404f8003037a 0x16442268ab0837b 0x1e840f881190fc6)) (q (w 0x78406281271276 0x2f1427986fb0a3e 0x152c2638d790cb6 0xa40c483ce818b) (w 0xd4c083892708b2 0x15cc2a780c50f0e 0x175c3ff402985fe 0x6f44038029119e))) (q (q (w 0x3622014c09f0006 0x20a204fc02902d2 0x3624418809f080e 0x142a014c0b10052) (w 0x2cd204fc90909a2 0x18ec46e81db0b9a 0xbfc198838d14b2 0x152c5a085e103e2)) (q (w 0xc01485e50cb6 0x3622014c09f0316 0x42014c0290156 0x192c14d8d790942) (w 0x27e683868d16d6 0xf0c17288dd0d15 0x163c103897d019e 0x80c3c840ab8cb6)))) (q (q (q (w 0x2e6a08cc799018b 0x287a0b4c01d0922 0x198401a86430522 0xd9433a8da51182) (w 0x130417f84d100aa 0x5a201ac491003a 0x231402481c51b3e 0x18ec01786008093)) (q (w 0x7842b5856d0b72 0x44c3a0854b098e 0x33c27c877f0f22 0x1164024838d006a) (w 0x15cc101801d0922 0x134401480030cb6 0x99c09f88ea806b 0x17c44be83c305ca))) (q (q (w 0x182024c0cf0156 0xe5c46282e503b6 0x33c0248061871a 0x1162024c4c70a96) (w 0x1e6434489271436 0x15cc18888430092 0xc01a87b305fe 0xac46c840358052)) (q (w 0x17c44be83c302a2 0x152c06780ab0bb2 0x33c2638061098e 0x1e3c0d284588093) (w 0x80c419804909f2 0x15cc01a883b0f52 0x11201ac0290006 0x244426785bb03d6))))))) (q (q (q (q (q (q (w 0x17a022c2ff020e 0x1143c640498162 0xd402480b11062 0xd601480030ae6) (w 0x1a3c4b881c70021 0x41c48840458bca 0xc12880348093 0x5430b40358052)) (q (w 0xe74309405f8d22 0x65c08c40619af2 0x196c3488015098e 0xa401a803f00be) (w 0x152c03040ab8006 0x1a4400a805f0232 0x196c34881970cb6 0xc0148035007e))) (q (q (w 0xf5c42b40158156 0x19642b4856d0b72 0xc92014c54b03be 0x17845a882670612) (w 0x152c0fa81df0cb2 0x31fc041403589aa 0x11b42df89a5039e 0x7c48f884107f2)) (q (w 0x1861ef80ed0906 0x2041c8b70bc5 0x2394427890f00c2 0x392030c3df1142) (w 0xa2055c0a505ce 0x9643224029898e 0x1eaa0a8c33d0236 0x3cc19e81511342)))) (q (q (q (w 0x3cc450811881e7 0xf7c0db800081e7 0x3cc4218a7d11ca 0x15cc01484c109a2) (w 0x1c1a079c0150006 0x231c08cc3750dbe 0x19e448886651932 0x2b942dd895b0aaa)) (q (w 0x201c01487ff149a 0x3ce00a800301e6 0x54600a80290005 0x8e436d84250665) (w 0x1e3c319802502d3 0x16c42af8371118e 0xf7c354833d0ab2 0x20cc3f585bb151e))) (q (q (w 0x1ff441d801502a2 0x196c56740f381e6 0x178432586e08313 0xd94015418b8cb6) (w 0x35140ae852d063e 0x14c048808f1866 0x35413381d700ee 0x61c4a6818b0a06)) (q (w 0x179426a833d027e 0x1204201402b8cb6 0x23945a984b90002 0x14e3c883df14fa) (w 0xb7464f88dd0a1d 0x16e431182b105d2 0x11fc233887f194e 0x6b426b852d1b96))))) (q (q (q (q (w 0x23e26084d50bca 0x13442b9802b00a5 0x134404784c10052 0x5840db82a88057) (w 0xa43ff88cf1342 0x134400a802b1006 0x99a015c00301e6 0x152c0fa85e1129a)) (q (w 0xc32d80150bca 0x81c44484fc80a7 0x13542f28bdf17ba 0xb74103824882bb) (w 0x5dc4bc416189aa 0x270413381dd0a26 0x2c54032807702c2 0x46c0ae83f3081a))) (q (q (w 0x1de26a833d0f52 0x13a45de84090021 0xa2c29d85cf0332 0x75c17480a9085e) (w 0x62c4d787411112 0x20cc03b84f90f52 0x196c00a80f300a6 0x20a2015c02b0006)) (q (w 0x2c4162883100c2 0xc2b98d890052 0xac1f1802b002a 0x197c451878c80a7) (w 0x5401480b1011e 0x362400180530056 0xa601583e30056 0x2d4422b8ba5063d)))) (q (q (q (w 0x77c32c85690ada 0xae19c854b098e 0xac4d081590f55 0xc00a80290672) (w 0x13544b180448057 0x116179868f0bca 0xc01482510055 0x21c0a288468053)) (q (w 0x26ba015c40d0412 0x3b437840538dc2 0x940e786db1c0e 0x1eac3f587b280c3) (w 0xe3409384ae80ef 0x19540f88331066a 0xc9c00482fd0c9e 0x9f414383ef0066))) (q (q (w 0x15b45a884570baa 0x131c0ef86590ad2 0x32ba004c0030a96 0xac3ba4033867a) (w 0x21e07d823719c6 0xc7c08a81d700a5 0x28b406d858e80a7 0x81c3708775078e)) (q (w 0x222445786eb0be2 0x21c02983650706 0x23e32d87eb0f22 0x27ec671802b0ef9) (w 0x77428940db81f6 0x22243708a2d0416 0x245c06d80530706 0x1e42029c08f0f32)))))) (q (q (q (q (q (w 0x1da047c7990fd6 0x1fac3ff405380a6 0xc9a029c0531c0a 0x163c31d864f046a) (w 0x17c410386e1078e 0x1de32d89af0dd6 0x26604c873b0ee9 0x118c12980ff1b05)) (q (w 0x2643f181791506 0x1eac6d3825b04d2 0x1dd45e580ca8133 0xd9410588af0a26) (w 0x26bc37580770dc2 0x25c48b80870132 0x94a043c2c50f56 0x8e407f8633141e))) (q (q (w 0x1aa451f837106d2 0x31404383df151e 0x37e42154087858a 0x1f3403e81a908c6) (w 0x65439d80ad0efa 0x118c000409984b6 0xf7c05887e311ca 0x1de04c80768003)) (q (w 0xabc03e80bd0ef9 0x163c1f9823b162a 0x17c410383c70b2a 0x1dc1c188890dd6) (w 0x1ecc04b80db0002 0x1e644218a7d14c2 0xb1432d8573010e 0x31340fe80608003)))) (q (q (q (w 0x369c5478a610d52 0x38143ff88cf0f0e 0xb1429380530002 0x5400180090066) (w 0x18cc0b440018052 0x156401281cf0f1a 0x1aa41b8884f1146 0x16c454787eb07be)) (q (w 0x54441480150b76 0x2c40008d891062 0x38c11380348003 0xce683865b1682) (w 0xd741ac819306f1 0x140c1a78aa30512 0x258c46c829b0c3e 0xcc12a80110942))) (q (q (w 0x1354683868d013e 0x5400180010bca 0x2f8c01f40018052 0x5401480010672) (w 0xbec43a86b28003 0x34ba00ac025021a 0x540d689370d46 0x10d44f18269000a)) (q (w 0x2084001865b0ae6 0x370c4838025104a 0x206c3fc836f0d2a 0x1400a40298002) (w 0x58a002c06d0396 0x1540d1851f0306 0x33c1ce813f0d32 0x401488251036))))) (q (q (q (q (w 0x492019c0010f4a 0x12440678b4900b2 0x12441fe839d003a 0x400187a50cb6) (w 0x209440d80331032 0x99a019c0290002 0x64c01c817302de 0x2f4227897d0322)) (q (w 0x258407280dd0952 0xac3a080a1011a 0x13e40bf876f05e2 0x1e2c3d280290006) (w 0xd6000881b0066 0x18b433a8bf11885 0x24ec14a86ed13a6 0x4c4623810301fa))) (q (q (w 0x1e2c01a881918da 0x208400185730066 0xa601483a30002 0x163c42c80911759) (w 0xf1c24581a70a06 0xbec1c68187129a 0x241c6e18149027e 0x196c26a85e50f4a)) (q (w 0xa402280010ff2 0x27bc2d440338006 0xe3c15886f30486 0x2a7c29283950722) (w 0xcc3c58343035a 0x370c48381bf004a 0x208402287f906de 0xa426a80011036)))) (q (q (q (w 0x1448340338006 0x208400185731b86 0x1600080331032 0xbcc34782e10f49) (w 0xa40a480050ff2 0x8943c540058002 0xcc40c8005006b 0xc01484d50002)) (q (w 0x17c05787f8800b 0xa600280010006 0x2c9431689d31115 0x16ec5f3898f026a) (w 0x203c306403386de 0x196c1ce8885113a 0x1043fc80cf0d22 0x400280030052))) (q (q (w 0x5c41f585128053 0x28345ea80a708c2 0x131c6bc87e30022 0xe601580970a96) (w 0x1cbc01c84071039 0x22bc07d876f012e 0x20941d1836f120e 0xc0430640398f4a)) (q (w 0x1fe4348839d0d0e 0x14001865b0072 0x4014878b0f4a 0x2eac019888e8073) (w 0x131c309403385fe 0x160c348881d0d6e 0x18b442d80330ff2 0x24ec14a86ed13a6))))))))) (q (q (q (q (q (q (q (q (w 0x4c41c6810301fa 0xe440c8c4718da 0x15cc17f80290f16 0x1441080030cb6) (w 0x235a014c001104a 0x253444181890a06 0x341c26a85e50cb6 0xc00280290d1a)) (q (w 0x1e9421a80d4800b 0x41d180050006 0x1e2c450881a8053 0x441280290002) (w 0xa40b587f88053 0xaba014c001000a 0x81c1d080bd05b6 0x222405140338be2))) (q (q (w 0xcc3d28917135e 0x20943fb876f0056 0x140148009103a 0xaba004c0010006) (w 0x163c5168c890466 0x81c1d086e1078e 0x196c06a811b0be2 0xc3d2802b867a)) (q (w 0xe60008009000a 0x166c18e81d30a25 0x26bc44482e7014a 0x1dbc1bc8033022e) (w 0xe43c5813119a6 0x206401480050006 0x1fe2004c0010012 0x401480090016)))) (q (q (q (w 0x3e41334009800a 0x75c2f084c50276 0x14dc18f84fd0a26 0x2222005c11b067a) (w 0x574206800b0316 0x14004833d0236 0x2aa005c0030cb6 0xa2c3b78619011a)) (q (w 0x2a4444817f16d6 0x140c13380c3085e 0x253448b87410316 0x1e94005878b09f2) (w 0x179426a809f1036 0xc32d80050012 0xac01a400b8002 0x2c40c84d50f4a))) (q (q (w 0x400180050012 0xfcc61586848003 0x345c5bd838d024e 0x280a001c65d18b6) (w 0x19741b78a850852 0x1600083a30d2a 0x1af454a8a830169 0x20ac1b78cdd1566)) (q (w 0x1c1417f80b1000a 0x92c48e40058002 0xdbc66e86bd071e 0x21243b28a9518b6) (w 0x438282ff000a 0x261ff8cd8800b 0x14ca005c66318b5 0x13ac274864d07e6))))) (q (q (q (q (w 0xae27c80298cba 0x345c093800b0002 0x177c528400b8002 0x125c45d82b10dee) (w 0x1abc26583c30b82 0x24e402485751902 0x19c3c98345020e 0x200466e839d0f5a)) (q (w 0x4002800b108a 0x4046cf400b85fe 0x2400e8bc08067 0xd7c01980b11a2e) (w 0x2c4005882b105a 0x19c01540098002 0x2c40648d17024e 0x40048849100e))) (q (q (w 0xadc4b24009800a 0x19c3c7885d149e 0xbfc0fc8c5b19ba 0x20d441d87fd027a) (w 0x40028009106e 0x3643488092800b 0xe34093803c8013 0x2e0008c5b1a2e)) (q (w 0x345c015c1270051 0x3ec09f8166806b 0x13cc4008213120e 0x2f8c40040098012) (w 0x243c983451212 0x2600280010016 0x7c0e08bd7120d 0x345c62c88710086)))) (q (q (q (w 0x1fec16682ff03f2 0xfc7068831105a 0x400280b10012 0x87414b83f0800b) (w 0xd42004ca510452 0x337454281010212 0x1c14005c2ff120e 0x2ca01cc001059a)) (q (w 0x1f346848933081a 0x293a020c7cd0cd2 0xdac525404584da 0x2f0415b82b480a7) (w 0x3324462893b0fbe 0x1304019805300ab 0xbfc0a484d119ba 0x166000897b0072))) (q (q (w 0x10a202fc43f1491 0x1861d1809d0d2a 0x1f7c54882b714a1 0xcc66488c500c2) (w 0x196c0298cdd0982 0x44bd82ff000a 0x2594094870280cf 0xf0c158806d9b6a)) (q (w 0xd9448487fd073a 0x19c41b878f10ba 0x402c897b068a 0x2f041488ce080b3) (w 0x231449d80610fbe 0x25ec0298c011992 0x40a4803305fe 0x212c26880050cb6)))))) (q (q (q (q (q (w 0xcaa030c0591076 0x13e46da84cb024e 0x16403087990d12 0x1a4430b40598002) (w 0x1841098cae80c3 0x402c800500c3 0x1b44f7892c80cf 0x21742ba8c811b6a)) (q (w 0xbfc3c38803020e 0x19c1a2803917c6 0x201a01cc0590002 0x1e641a2890917c6) (w 0x402c803900ce 0xe34330859e8073 0xb341b78a850cea 0x337402a40598cb6))) (q (q (w 0x16402982ff12f6 0x20b400281490066 0x40588039104e 0x2cc423c8900800b) (w 0x12426585c1096e 0x209c002878d020e 0xe400080b1105a 0xb34416800a800b)) (q (w 0x2c4002803f0ff6 0xe401180010072 0x2e6648330800b 0xcdc07b838d005d) (w 0x1974010802f83f2 0xca427c87408043 0x12661e84ca8073 0xfcc2b38a6f1079)))) (q (q (q (w 0x21ac34083b70c96 0x2bc42ec85b905de 0x1974101849114a2 0x127c07a4055859a) (w 0x31642ee801f00b3 0x335c16685e910e2 0x1384089805480cf 0x130454180670f5a)) (q (w 0x1a5446a865d0852 0x15600080050746 0x10a402a80670f25 0x6b454184c10cba) (w 0x41d1869511aa 0x30f44c34055800a 0x17ec52a406d94ce 0x11c07b833518b2))) (q (q (w 0x132c3bd806d0096 0x1a540fc8b7b15c2 0x140a4803b1002 0x1b602a80010cba) (w 0xb0c07b85fb0d39 0x132c399814b056e 0x20043c381f915c2 0x15ea03bc8d50cba)) (q (w 0x18c443f85db08d6 0x24442658b590b82 0x1ef4136871480fb 0x12440dd839d0d3e) (w 0x130432e879303f2 0x21fc2358a8c810f 0x13444888b590b82 0x11e2046c52b0982))))) (q (q (q (q (w 0x1146d389011566 0x52c08287ef00b6 0x1344260852b011a 0x1b403b88d5010e) (w 0x1244000800500aa 0xcdc0218c3c80ab 0x2d643bd806d8442 0xfc42e0887f03e6)) (q (w 0x2ea4578852b08de 0x10a466b8491059a 0x19742688a8300ef 0x25fc65340878982) (w 0x25fc300408d957a 0x23443f846f16f2 0x152c32c81e50123 0x15dc1018da70ffe))) (q (q (w 0xec268852b027e 0x15cc0a480870982 0x1401d86950922 0x24e46a80550002) (w 0xe8c0d68695010d 0x1d040f48090810f 0x152c2688da709f2 0x24c29584c10cb2)) (q (w 0x266002809180aa 0x70c33282b70e29 0x29344ad8ad70cf2 0x130404c87910b76) (w 0x15cc46a8093010e 0x1244000800500aa 0x154048811080ab 0x1244002800109a2)))) (q (q (q (w 0xdc41b4805880ab 0x1661668a03096a 0x19e665836900cd 0x19c1c683a70d3d) (w 0x21c462c801f00b2 0xec3fe82cd03f2 0x21c2043c8370cba 0x13e45c0409180b2)) (q (w 0x256c41940938eae 0x24c08f832703d2 0x18ec326864f0cc2 0x23cc1ce8021122e) (w 0xb3439940218ffa 0x1e3c3d480210133 0x19740028835010e 0x20ca010c0550002))) (q (q (w 0x18ec32788dd09b2 0x14ec2dd811b0be2 0xe3407a87a904ca 0xecc1b2837106d2) (w 0xb3441b84b51406 0x4002803b0ffa 0x20cc2ec8d98810f 0x166204ec65905de)) (q (w 0xe34665833103e6 0x20dc17e864f0a76 0x2a0c37740a38ffa 0x6cc19386d30b02) (w 0x52441b811b1112 0x1ea4134803b0ffa 0x15dc13481390146 0x21c04e813f086a))))))) (q (q (q (q (q (q (w 0x52401d87fd0d2a 0x154010865d000a 0x125c0fd40878002 0xb3450183b306e2) (w 0x1f3204ec721152e 0x2bac0ca83c1148a 0x78c054811f0652 0x28c05e89ae8147)) (q (w 0x2a662f83268147 0x91421a803913c5 0x1400086950f52 0x28c4a740398cba) (w 0x144422789ed1402 0x9840ba81731892 0x4e408f87730f0a 0x197400084f90e82))) (q (q (w 0x21c01c800511e6 0x1543d480550042 0x19a46dc80108043 0x1944b640398c9a) (w 0x17440b2877707e6 0x197401484eb09d2 0x1408d8001027e 0x1560108bc509e6)) (q (w 0x2222043c13f0051 0x195401883270dc2 0x21cc0b2864d0c7e 0x13cc08d8c2f0eae) (w 0x2ae09f80a3978a 0x156010800500aa 0x13cc09f80290f59 0x2fa43708b2c815b)))) (q (q (q (w 0x2c1c204864d0986 0x36bc58b813f19de 0x2b437d800d023a 0x13cc5e2865d0002) (w 0x15602a80050042 0x2b632c838309b1 0xe5c0df8e230791 0x196447980ad064e)) (q (w 0x17bc2048bfa815f 0x30e1cb8506816b 0x222439d890316a1 0x11741f540c58cb2) (w 0x32e4fd80b30886 0x2f405b88890639 0x33e24581a7014e 0x19fc19488510a41))) (q (q (w 0x245c32e80cf0dd6 0xe3405c80ca819f 0x19c04b8917037e 0x1e4c3c3808f10e2) (w 0x8432e80050f2a 0x402a824509c2 0x3140c2831e81ab 0x2dc1d081a11112)) (q (w 0x245c06580b9028a 0x6fc3bb883d012e 0x2043f5823d18b2 0x914270865d000a) (w 0x1c14166809d0352 0x35400080550042 0x183c29a80c481b3 0x514073838d0742))))) (q (q (q (q (w 0x1ffc06582b10172 0x32ac0df89650d86 0x25c48b8ca503f2 0x91406a80d91002) (w 0x8402a865d000a 0x26ba062c00109c2 0x1a1c15080b3085e 0x356c1ce8a010172)) (q (w 0x31434888f3122e 0x1eb205cc021000a 0x1dfc3d082cd0e66 0xf409380f6818b) (w 0x183c1c686870bb2 0x15406286910f5a 0xf605c80010042 0x3ec5d480890445))) (q (q (w 0xc8419185d9037e 0x193432a84b314b2 0x27ec5044089859a 0x6fc4f585948173) (w 0x195404483210cfe 0x37a044c2cd0cba 0x14429c8973014a 0x13c4273805700ba)) (q (w 0x103432e80890cae 0x1f8c426804080af 0x15c05c4041816a 0x1d5a02bc6590a96) (w 0x1b84516820b03d2 0x245c1c188890282 0x340a2804080bb 0x1d8402e80b900ae)))) (q (q (q (w 0x1e1c04786590682 0x91401e8021000a 0x1b82006c00100aa 0x15e4448141145a) (w 0x49c508863f0111 0xc7c4fd88cb081a 0x8f40df80811206 0x232c5164089859a)) (q (w 0x17c41c6832f14b2 0x2241b288891996 0x2044b2823d037e 0x4166803d000a) (w 0x49c0318a108113 0xc7c4fd88cb081a 0x332c2f88a1c80c7 0x6fc03183651112))) (q (q (w 0xb34040823d0112 0x154122803d000a 0x1182044c00d0002 0x4419181810946) (w 0xc2404a817b0fc6 0x17bc33f85630aca 0x16542c88973142a 0x6fc0f2821f03e2)) (q (w 0x152c040865d00c6 0xc24459408f8cb2 0x7c402889730176 0x8f410f80410562) (w 0x23c0df81e503d2 0x1dac02e80630172 0x1ffc2a586590682 0x22421880810fd6)))))) (q (q (q (q (q (w 0x149c32e8245001a 0x14010803d0002 0xe74117400d80aa 0x18141a38c1480a3) (w 0x12540788965151a 0x514508405d859e 0x19342178757081a 0x30c044c9171ab6)) (q (w 0xf432e800d0d22 0x332a006c0050042 0x4a4197801b0b1a 0x48418581550eae) (w 0x23e18f832101f6 0x127c51d84690855 0xe3c1978e0b02aa 0x23404783651996))) (q (q (w 0x8f40fb81f3037e 0xb342a5865912ca 0x1fac3d787a10f56 0x343bf80811b4e) (w 0x1541228005007a 0x1443b1408f8002 0x30c32e805d0d22 0x19743bf808f0d22)) (q (w 0x8401e800100aa 0xba006c00d000a 0xffc1c540218056 0x2b845bd838d0996) (w 0x7e40a4865d06da 0xfcc0dc402f9092 0x8632e8b7b0042 0x1442017c695005d)))) (q (q (q (w 0x1e1439d89dd02ea 0x30dc421877d0a96 0x23ac13385090226 0x20ec425813f086a) (w 0x340178149100e 0x1ecc002811b0002 0xac51e402f801a 0x20ec0d6879909f2)) (q (w 0x201c000802f0f32 0x1954049402b801a 0x22240f283290642 0xac4248435135e) (w 0x44432c87b3122e 0x40178799048a 0x20ec32e84d1000a 0x9ac0ec402b801a))) (q (q (w 0x3164652869f0f82 0x2e52017c08103f2 0x284130856f15d6 0x152c3a0811f03d2) (w 0x23cc089802f1092 0xe740bf87b30efa 0x1e6408884f90cb2 0x20ec01583a30076)) (q (w 0x197426880050002 0x21a015c00d1096 0x36cc535402f89e6 0x52c25f403d952e) (w 0x17a4537833708da 0x25942c5803d0752 0xbc3cc805183f2 0x2ac017c84b1092))))) (q (q (q (q (w 0x4002800d0056 0x259202ac00d0f66 0x3fc610858d0b16 0xf65358721007a) (w 0x33a02bc05700c5 0x284402086510a6a 0x245c059840d028a 0x2f2c01880e48083)) (q (w 0x1043a040318142 0x87c15881f10062 0x1df402b81bf047a 0x914040803d0352) (w 0x1401787b3012e 0x1e6442580010056 0xbe006880700aa 0xac43d988f31401))) (q (q (w 0xec3cc808118b2 0x30c04487b28063 0xbc42a80311092 0x1974006802b0a4e) (w 0x19e2006c0050002 0x2a0c1d38391093e 0x316400f805900ce 0x20b40028871059a)) (q (w 0xae00080b1001a 0x14ac07b814b00f9 0xb0c34e85ff0bf6 0x1e3446a8733056e) (w 0x14415802b095a 0x2c40068827105a 0x2c403b402b8002 0x1434a88d51506)))) (q (q (q (w 0xac32d8573105a 0x2c400688270746 0x27f464f402f8002 0xb340178031835a) (w 0x4058800d104e 0x6fc0fb821e805f 0x21fc5ac808d0b8a 0x24046d38b3108d6)) (q (w 0x44432c854b0102 0x15cc01784ad0f1a 0x20b400288270056 0xae00680010162) (w 0x21c462c801f0121 0x1ec4333402f859a 0xc1c25c8636807b 0x10401e83508083))) (q (q (w 0x16ec337802f087e 0x11cc1b8836901ea 0x20b425a83b50766 0x2c401f87fb059a) (w 0x34002802b0002 0x1c7406686d8805f 0x127c5598af108d2 0x7c1c78391074e)) (q (w 0xb344388c5900ce 0x1bd4241898a8083 0x3c40d986d30dde 0x2a3c1c783911052) (w 0x2c44168ccb1566 0x34b410e40559b4e 0x1ca40f986df0442 0x166653846901ea)))))))) (q (q (q (w 0x7cc1dc806d0d51 0x1666d380f500b2 0x6cc0f98c130da5 0x20a401e80f10b32) (w 0xdc41b480590b76 0x2c44168055074e 0x104415865b059a 0x149c4168005005e)) (q (w 0x2c4015803f0ff6 0x20a002c001001a 0x2bc423486030e3a 0x11b45d4402f859a) (w 0x2dd40408483083e 0xe3c1c88099005e 0x144168ccb1566 0x4058803f0ff6))) (q (q (w 0x1632017c00d0056 0x10650c8965007a 0x1404e802f074e 0xac01f87fb059a) (w 0x3400080b1105a 0x2402002c00d0046 0x1e2c40d84f9154a 0x10fc0778636801b)) (q (w 0x1a1437c810d0cc2 0xe3c1c887b10d76 0x241c00181fb071a 0x2d7c17f8d5d150a) (w 0x11c2cd0cba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,1153039709019480105),(2,1966165),(3,262469584605138265085242023954),(4,2292164854300609243746050737774628),(5,262462028818752161754506215428),(6,67707778683000543207129129),(7,125354191388688),(8,14631420108),(9,9002812838869591425076),(10,2150143411560677130612855170834450),(11,9445818460257509753006),(12,1085493969134739609),(14,62128916963333),(16,1153040266291896361),(17,5192829206907785834243709947158552),(20,972895727079186473),(22,8154397735417671721012),(24,436884901204402201),(25,5704687635),(26,972895723924660265),(27,1613965),(28,1130530514560278732),(29,12953264180),(30,46732465741829),(32,262468980400523415446041731097),(34,34156065474180059400478766),(36,25692699167039334635323396),(39,34156065492197756579078161),(40,3911173661121650696217),(41,483381),(43,4868350298161102692216441000894472),(45,508950742586220566),(47,1837524729771737147),(48,72544072586067928221655081),(52,1108018014585454782),(53,918838788125540497),(55,27490945146916),(56,279806488622827546627782549528),(61,292756517445353489),(77,292768064666509353),(79,1085495069049102551),(81,594281042625068470197533458484),(84,4990005136563968486235993072107572),(86,8449410521610939695156),(87,5192863893410058877139007255683097),(88,712789),(89,80273342496853),(96,55531041988661),(97,1153056760040792236),(99,1010192925890979669755977891884),(100,117655261069376),(104,72845824340035835939397768),(105,88255274414892394825711620),(107,1152978135294722111),(117,1270061829666062363),(118,454910296910757896),(120,1108011409998159889),(135,609138438938087785239549386760),(136,8412152194057900466201),(139,86321528971316),(140,10810080291108946346028),(141,86321931657268),(145,1085473625685524496),(149,15089828494601804316697),(150,132504104599613),(151,117659422523444),(153,218258896773124),(163,1085491219684262045),(169,117655261061184),(171,9798992004),(175,9002857885867223064628),(182,54431530385428),(183,4868332958840008307124918115508360),(190,1085494519158980801),(199,3910939451399428431876),(206,3911164636328599166998),(207,1153056757490622516),(213,1260136400389976404344214264434485898888159269),(230,3911101592532161044527),(234,10773348927599370608644),(242,125905692565556),(244,125905155432500),(246,1026915284114505769),(247,132505581133996),(250,1085494519158644788),(253,1819512527936544812),(262,77380144857960215316136109),(276,62128782958640),(277,8892294497417588015120),(278,6912925703),(280,72846488364282292471103628),(286,26391030824985),(287,1153053461505999038),(290,105565532651561),(296,16175128769),(304,8117414155483543019572),(305,7583793197),(307,12483674284),(313,67076987822125),(322,5838807047),(324,15906668685),(339,490947890425143316),(341,3099219650765100589062),(363,7895661374394757095449),(369,132503634845841),(375,17181876462),(385,9003092051051304787993),(400,9002857885867223318580),(403,9002857882567748780084),(418,101715026550825),(424,262462935697575306264228020228),(426,436884902009708561),(446,106115557072948),(459,12953575596),(476,55528558764037),(477,84122438516868),(499,140744401281065),(506,53332153065480),(514,262474421489161483201370275844),(520,140753663353004),(526,33853944789819433645621292),(530,213856689512452),(535,1130498624762978356),(540,34156065546254697680699440),(542,37936372719621),(549,1769937196162367492),(562,14362476560),(568,9445818463005751959728),(569,1842030526073380910),(571,1576312652513787964),(573,132506252337342),(574,62129655259153),(578,62128917241935),(579,436900846203306001),(580,33551454981413505637761068),(581,968386082822660246),(582,9076807008793224478870),(583,53331481591825),(587,1824004580007002116),(591,34156176055558711644823556),(608,107),(617,279806488991775915809702092820),(621,53332421566486),(626,3099426816347825291268),(630,477438191189008425),(637,62129185456164),(639,105014568730665),(642,68912350773740464171720729),(644,32040260898986459048255512),(650,88255274563533723457126437),(658,436884902009765913),(669,1126026915469590718),(676,17181843631),(688,8892262974972264226868),(698,238718270792998917),(699,140753595891862),(705,34156065568755651575193646),(706,32039744191972570361397266),(708,508950741915131945),(709,14905446628855235551270),(710,32038932571259375246786564),(713,8892362090994416820263),(716,2150173122121915136655680252084240),(720,722987208006830026910370938884),(722,1008867896028037184),(723,1153047962941317310),(725,132505581133981),(726,7181492262),(727,302088200883787143912926838834),(728,7248289851),(729,7248248891),(730,1085490669928587360),(731,9445746394416530587712),(740,633899657944220942059687976982),(745,1035888393072222230),(755,1085494519158989007),(756,60480052248617),(762,56629211242513),(775,1153039709019553833),(787,348489191548199489154535234823042492637236),(796,42540184515161070453434489000730935469),(798,9445768839835825782806),(812,16443547700),(827,255045269948591727322652147716),(833,2398355985748044619813),(835,17181819070),(843,213856219611140),(844,118210453282963),(845,216055242866692),(847,1107989968850485286),(848,1751958533056086060),(849,222652312633348),(850,3318039),(851,224851335888900),(858,3910988990995329368068),(862,7248289845),(871,3318043),(875,3318049),(882,3350821),(885,1564844),(887,1769972931565568044),(889,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(897,32038784961277988551409668),(902,19345137678335519978733572),(903,84122639433780),(915,1824016129241759820),(919,1013429776952729684),(920,454917444138770437),(922,3318111),(925,8117351105088961257524),(939,131951194325124),(957,22542538678277),(960,596756620472184342478569414681),(962,707149813825806388),(973,132506252443793),(977,436884902143926289),(984,26391030702085),(990,4094124070),(992,6912614447),(994,47830433693704),(996,1085491219684073617),(1007,3910998008641085620268),(1009,1080987620459790493),(1014,3210111799784886149124),(1026,47831507476500),(1032,846763051474583604),(1033,55529364168745),(1034,508962287257034793),(1041,192420978090061),(1047,35737148137504),(1063,6778691620),(1067,7248453700),(1072,32038748090314436808876057),(1076,47830903496724),(1077,17181819091),(1078,51682885484569),(1079,4161183766),(1082,1751958533525987372),(1084,84122774044756),(1086,8892186424225972928657),(1088,1108003719927611545),(1089,140753663484076),(1091,436884900734509078),(1092,103915527053364),(1099,32039854985043497118449708),(1106,105015844151461),(1120,4026966052),(1121,8449437545956878884916),(1122,4161183782),(1127,1026926273861558336),(1128,1153027620231053373),(1134,16845750444),(1138,6778691666),(1141,12550643862),(1143,436896995362414609),(1144,38487470710809),(1145,106115556941876),(1146,8187813941),(1152,508960088904769561),(1155,4362510356),(1160,7248453652),(1163,118208037281844),(1165,679996),(1166,5704810556),(1178,968380034300379220),(1181,3557081110),(1183,5838544903),(1188,4026966036),(1189,8892267487368790024334),(1190,16510730427),(1192,7674552683927042113669),(1195,123708011643037),(1202,26391030841369),(1213,46732801286149),(1214,106115557081245),(1221,62127776047145),(1222,1153054010859258063),(1224,9076870067985173766183),(1227,62126970707985),(1228,1085464827512627252),(1234,62129789476881),(1239,95669055627316),(1241,262470492295739762522609688622),(1245,5838782483),(1251,8892344050210917417096),(1260,1153056760711856300),(1262,8449626711987856973876),(1267,8892375604550803234868),(1270,106115355779217),(1272,60480052543529),(1273,15053052129185513529376),(1275,401453),(1276,60480052568105),(1278,283753167555133465),(1279,6494033123002691993736),(1280,140750441906352),(1281,508942496047636512),(1283,67075914219597),(1291,5838979091),(1292,4160954387),(1296,47833453936665),(1297,104463672156295),(1299,72846562344937014544752692),(1306,47832111587335),(1317,491579),(1319,3910998008641286946860),(1320,62129789739056),(1322,884787),(1328,6778740821),(1330,277330607695589446404865884176),(1332,3099287203109908037636),(1335,56629546958889),(1342,6778691661),(1345,532539),(1346,508942496181952553),(1348,132506654875838),(1357,1085494518219399313),(1359,436884902144024601),(1367,9445818460806795624557),(1369,745532),(1372,14905446628855168466976),(1379,56631627472937),(1386,110620881945344067928195118),(1387,62129185620016),(1392,1108003712746020902),(1395,2056300),(1400,508966136890007593),(1408,14315123789751604518916),(1416,132506654875825),(1419,1108009217821393049),(1426,7248240693),(1435,1247555376938336332),(1440,132506655170726),(1445,7121298999747664085137),(1461,140754267545831),(1464,123709823779009),(1469,140744401141801),(1494,8892253978219175354504),(1495,2597141),(1497,128108541542441),(1504,3172948079714691497988),(1510,119861130412236),(1515,2150190453282059294599408634609668),(1521,123709488111800),(1534,4026900517),(1538,1153054010859167901),(1541,8187813933),(1543,10256777048638680662034),(1554,454892702778335252),(1558,9076870059187202670742),(1569,3910998008641286930471),(1571,47832916992025),(1580,56628070391816),(1581,56629010014249),(1598,62129789771824),(1602,35738289086512),(1605,53331011706888),(1608,6308945939),(1611,53330877685777),(1615,436884902143983641),(1619,884827),(1630,436871705521192977),(1634,83419017873729301663358980),(1635,43985028849689),(1636,32038674240281149647765508),(1638,8264825944944012353545),(1640,56630687809577),(1643,62126769553453),(1646,29140413947945),(1647,8188207181),(1661,113812205387921),(1664,35736879661073),(1665,436884902144081945),(1667,132506655138011),(1669,3099161102320341663748),(1675,56628405936150),(1676,463918593932075033),(1679,463918595072925721),(1682,14462751813578181165097),(1684,2150190453282059294601059043024902),(1685,28412966872728175315566596),(1703,216195324652363781),(1705,13429734148748914237484),(1709,137454054727873),(1713,59380540940373),(1726,17593863946245),(1728,132506655170695),(1731,118761685827763),(1733,554004883889045550),(1738,8523251542751781896334),(1740,508967237810921513),(1752,7895895594564756512854),(1761,4362510372),(1764,8892375605650248040624),(1765,53332018831392),(1798,15436791910),(1802,140752589619405),(1808,477428294980108294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080911 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2074340864f0159 0x12445288ad70bb2 0x1974412811b0aee 0x20840a4813f0046) (w 0x1441287a5059a 0xc43c540238002 0xe8c16686950046 0x1440d8001104a)) (q (w 0x79c045816e8047 0x25f44f682670776 0x2dc05e88eb0d32 0x1e9409f839d034e) (w 0x1fe432e80f10ede 0x400288250046 0x21bc07487028057 0x204c2c18c25118a))) (q (q (w 0x742c4802b103a 0x208401d82ff0922 0x209401187f91036 0x17a015c001000a) (w 0x1f7c0fb86a70966 0x21bc49d80fd09ce 0x16240aa83f3033a 0x2044808035024e)) (q (w 0x197427c800d0922 0xbfc2ba8cdd0046 0x209440d802b0f16 0xbe00280011042) (w 0x1e9405783bd064d 0x3ec6c381e91186 0x50c0aa83f30eae 0x2044808127028a)))) (q (q (q (w 0x8c3fc84f9001a 0x134401781110cb2 0x209440d802b0f16 0x34a006c0050002) (w 0x1dec212814d0db6 0xd4030881e8047 0x4002800d09e6 0x241c07e83508057)) (q (w 0x2f8c3fc82cd150a 0x3417f8cdd1042 0xac3c58575068a 0x1400082ff104a) (w 0x207c05187a48057 0x34279813f0052 0xa600080050056 0x1e940df8057103d))) (q (q (w 0xb34122823d18b2 0x204412802b0746 0x14014878b0002 0x150401683c8805f) (w 0x19ac181872f13da 0x356c1ce863b0cd2 0x3401787f90d22 0xa43c580010056)) (q (w 0x4ac4f9400d800a 0x147468b81aa8053 0x139415581cd071e 0xdbc54280251a56) (w 0x337451a89071b86 0x146c2d7402b85fe 0x1704242852b1b16 0x1c417f8ad70c0e))))) (q (q (q (q (w 0xb624885891042 0xbfc51a8d0b0b09 0x11410a88c0805f 0xb40178a171376) (w 0x124400e84ed0b12 0x206440d81490056 0x144108825001a 0x2f46ca401d8002)) (q (w 0xd244f68b4b12fa 0x33740d687f90fbe 0x1e940f881f30052 0xe3449d881f0ede) (w 0x311c0988d1911de 0xbfc00e878b068a 0x206400088251042 0x7600680051036))) (q (q (w 0xd4424f80091921 0x49c35a805b071e 0x43c032807902ca 0x176440e865b0a96) (w 0x262c5788ad7103e 0x12441f38a5109ea 0x46c34a88191042 0x1fe441287a5059a)) (q (w 0x206c000801d0076 0x1e12004c00d000a 0x4c4443402982ea 0x36642d0402b8f16) (w 0x11cc3d88299052a 0x27cc26983710dca 0xb3464f81ad0a4a 0xbe47987a4805b)))) (q (q (q (w 0x1d4202862f19bd 0x316468f89bb066a 0xc609884db03f2 0x111c6c584bd0b5d) (w 0x29a41fa81f3031e 0x262c56b86070f62 0x2041428965198e 0x4c426d8491100a)) (q (w 0x243c58031003a 0x209400688191036 0xc600080051042 0xcdc19a83050fbd) (w 0x19942e085ae806b 0x1f7c25e84fb0b66 0x1fb435a8a69008a 0x12441fa8421004e))) (q (q (w 0xd40fb81f909b6 0xd410a82190f8a 0x4c401882b70586 0x74004878b005a) (w 0x441288211036 0x26002800d1032 0x32444118ab30871 0xe3c0fd80070e6a)) (q (w 0xdbc5428dc3039a 0x1f8c0ad8cfa800f 0x1dbc3d2839d12ae 0x11fc5b88543092a) (w 0xe7434385d90c0a 0x337400387f90d22 0x149c410878b05fe 0x209400688190012)))))) (q (q (q (q (q (w 0x1fe200ec001000a 0x33743d2800712ae 0x740a482ff068a 0x206400485271042) (w 0x40028825001a 0x17fc1f48420800f 0x1a5c59287190b82 0x86c46289bb0fbe)) (q (w 0x25244608025042a 0x28d45008365102a 0x3440c882105fe 0x1a4416182b70562) (w 0x209400382cd0ff2 0x1e00480050002 0x122200ec07f0441 0x13c2fa85c308da))) (q (q (w 0x20841c7847d134a 0x2094003803b0ff2 0x98a012c0050002 0x943c5402786e2) (w 0x10f44cb4025800a 0xb4664801c805b 0xeb450b83691042 0x1fe4166802519ae)) (q (w 0x209400688190076 0x143c580070002 0x4cc6a78220803b 0xeea016c32f004b) (w 0x1f8a018c8791446 0xc44a88261017e 0xa4501872f06ca 0x1e9438781b3022e)))) (q (q (q (w 0xec3fc8527104a 0x11da01ac76f0f16 0x1b4401a403f8452 0x24000882110ea) (w 0xec3fc838d003a 0x9c002878b000e 0x1c3c5803b0ff2 0xcda01ac005104a)) (q (w 0x6cc0f986d5004a 0x335c1d983ad0b32 0x1fe4166801d006a 0x149c410878b0076) (w 0x209400688190012 0x760038001000a 0x9603a87b10f89 0x324401f83a713f9))) (q (q (w 0x1cd41c782cd1992 0x1a8a01ac02703f6 0xd44dd8221127e 0xb34012802703f6) (w 0xb3401380250d6a 0x11544ee40278262 0x8fc2a58b710186 0x174c40e847f0cb6)) (q (w 0x1a1c2ec8c7d0c0a 0x1fe43488131000e 0x2064293801d004e 0x44108825001a) (w 0xd61c68009000a 0x170c0fc875315a9 0x11ac026869b049a 0x21b450c86b5066e))))) (q (q (q (q (w 0x208401280351442 0x20640988001104a 0x9600e8005001a 0x1c1c6802f0791) (w 0x1fe401282b10d22 0x2064293801d004e 0x44108825001a 0x6d2003c009000a)) (q (w 0xc146be86f70dae 0xb0c00383330d6a 0x9c01282b7059e 0x149c410801d0262) (w 0x209400688190012 0x1eb2002c001000a 0x1072003c8010b56 0x1af448e8cdd088e))) (q (q (w 0x261b782ff0182 0x2ff2006c8751601 0x87400f800d06e2 0x19e200ecc5903f2) (w 0x14c2012c91d1aa6 0x9e6e5852d018e 0x1be43a48025074e 0x13041c8838f10ea)) (q (w 0x26645d6806a805f 0x1e4c3bb87ad027e 0x88c032853b006b 0xd5433c866104ea) (w 0x7401783711816 0x2426083a3071a 0x142fb838f0722 0x1304284401d8002)))) (q (q (q (w 0xe44004801d007f 0x400285f7071e 0x153c1b8802e803b 0x134400e81110a4a) (w 0x17dc1c783910012 0x3200ec001000a 0xe441c786ef1a4a 0x153c088803e808b)) (q (w 0xe3c1c88009005e 0x7c443e402f8162 0x1e9c4cc821d135e 0xd5433c877104ea) (w 0x2c4017826906e2 0xe44004801d071a 0x400285f7071e 0x10c0408bc0803b))) (q (q (w 0x24ec110803312f6 0x14c0198cdd1992 0xbe260897b05fe 0x1a84372851500dd) (w 0x18bc33287490e9e 0x130433a80251236 0x87408c81d4807f 0xfc1a584c11886)) (q (w 0x155c03787de807f 0x247433c862f0cca 0x2442026c4c10cea 0x3a419a404f854e) (w 0x2ebc0854055860e 0x874027805506ea 0x444026834b1886 0xbc260803f0a9e))))))) (q (q (q (q (q (q (w 0x6c4298403f807a 0x125c026c41900fe 0x7dc1c987130dae 0x19e413a821d0446) (w 0x934127803d123a 0x3fc36b804c809f 0x7dc1c9870d0e26 0x874111891110ae)) (q (w 0xf4027827104ee 0xbc01f824d049e 0x400285f709a2 0x17dc00e8153003a) (w 0x27c441a401d800a 0x18ac345853b0bb2 0x7c006402f8cc2 0x23d42c98221043a))) (q (q (w 0x20dc00080051066 0x3b410b8054807f 0xf7c42784b9099a 0xbc01f883706a2) (w 0x741c6865d0746 0x3ac280404d8002 0x1342918897096e 0x1cd43678391071e)) (q (w 0xfc53e883703f6 0x209c32e83a3005e 0x136000838d003a 0x10f439887b102d9) (w 0x4017803f009a 0x209c32e83a3071a 0x87201fc0b1003a 0x19cc41982750b26)))) (q (q (q (w 0x209c32e802f04e6 0xe8c00080050162 0x16d43fe803f06e2 0x1400e80b1104e) (w 0x3314267401d871a 0x1eb201fc3df11ca 0xdc118404d980a 0x17dc20e8670806f)) (q (w 0x27e4026404f8882 0x19843348011009e 0x1a1c34285d90bca 0x1423d868d0cba) (w 0x241c006404f8002 0x11c319801f17ae 0x2dec2be89f9043a 0x17947068c5903f2))) (q (q (w 0x13c41686870bb2 0x1a341c6838f0722 0x169a006c001000a 0x1a3434385e509e6) (w 0x11e0f28320803f 0x20043ff82450006 0x27740f2803680ab 0xd1401bc5cf1766)) (q (w 0x1541768629078a 0x433a8365003e 0x1984327864b0c76 0x173c25086870bca) (w 0x11ec34286690022 0x17dc064865d13b2 0x7e002868d0162 0x200433a82ed0259))))) (q (q (q (q (w 0x19844ec800113f2 0x1a1434385e50bb2 0x2c42fb80c90cba 0x7e00f80050d1a) (w 0xe3400e80b1001a 0x1a3432e89d8801b 0x8740e0812e80ab 0x15244418e0d03f2)) (q (w 0x1a34006826900aa 0x14000838d003a 0x10c5708048801b 0x7601e8c5903f2) (w 0x245c04580850165 0x1eb43c98777006a 0x10e0458bac806b 0x3c3ba80b31332))) (q (q (w 0x4451385090f56 0x13e420684090b72 0x19a427584f10ce2 0x179429d864d0cc2) (w 0x1ad4093801d006a 0x327c3d184c1007a 0xdbc1d1865d000a 0x3e0068001075a)) (q (w 0x17641f981271859 0x7e42f48a6f066e 0x164c41940358cba 0x912024c21d109e) (w 0x6fc19383210236 0x14ec31d864f0092 0x3c3d48035106a 0xdbc1b283a3000a)))) (q (q (q (w 0x3e0068001075a 0x231402980331991 0xdc4f340338982 0x192c33481110022) (w 0x1a1c34287930bd6 0x1a3c0f7819f0076 0x197400280011002 0x213c0df8012806f)) (q (w 0x16e451387ff119e 0x18ec32786610ce2 0xdc2f28a890a76 0xd42d2803d0066) (w 0x405880050bee 0xca007c00d001e 0x16d43fe401392f6 0x66c227894a8093))) (q (q (w 0x63402ac0290a22 0x1bac052811b032a 0x15e3c987770f5a 0x1665a08d8109fd) (w 0x46c3c280550e75 0x1bac1d087ab0eea 0x15c02c85090f22 0x1e8c32e8005003a)) (q (w 0xd9464f84c106de 0x1ad40068001075a 0x400784c1007a 0x6fc0544055801a) (w 0x8741f9812705fa 0x7e453783370662 0xcdc08d8ccc80af 0x16e62c81f900ae)))))) (q (q (q (q (q (w 0x132431a84b90015 0xda441b83df0772 0x16c41a80591066 0xeb41b2836f0f52) (w 0x3c006865d0766 0x2e02a8001000a 0x132a02ac39d1001 0x7e400e814d15c2)) (q (w 0x21ac246401d98b2 0x16e32e868f0076 0x303c198844b0d81 0x133c26480e90c6a) (w 0x164088805b119e 0x1400e80550bca 0x3401e865d0162 0xf435a81270002))) (q (q (w 0x3c00680130982 0x2c024800b0002 0x20446d8400b800a 0x1cea007cbad014e) (w 0x3c288806b0742 0x46c35a8029024e 0x1e9c1b7803d1332 0x1e8c1b2878d0ee2)) (q (w 0x209c41683ad193e 0x17dc000800b0192 0x2e058800d000a 0x2c00683710759) (w 0x4e17f8cdc801f 0x7633a82770ce1 0x3240f7853b006d 0x1bac01bc0050bee)))) (q (q (q (w 0x18bc330833103f2 0x9a40068013003a 0x4058800f0016 0x17dc00780c90092) (w 0x1a2005c0b1000a 0x1794026400f8cba 0x3e3468687001e 0x211400c80410f25)) (q (w 0x7670a80388033 0xa0c00b84710021 0x22940f6825b041a 0x13cc122815f0642) (w 0xbbc327866b003a 0x1794683805916d6 0x321400780190d1a 0xe8c002868d0c1e))) (q (q (w 0x400583ad06ca 0x17a4706400f801a 0x400285d90bca 0x1e3408d8326802f) (w 0x8740a782fd037e 0x31640fc83370662 0xfc5308b368033 0x118c53e82d7007a)) (q (w 0x341c02c8bcd1052 0x1a1c17780191c1a 0x20b4002868d180a 0xecc1b287a7190a) (w 0x3c00b80b1075a 0x3e006800b0002 0x1a34279898d0b6d 0x26441104017800a))))) (q (q (q (q (w 0x5c3c3808111e2 0x179402c865d119e 0x7c02a8b6b0c96 0x32400680010c1e) (w 0x1a3405885f7001e 0x18e200cc0050016 0x641cb8b110736 0x7c02a85e51a0e)) (q (w 0x1a3400780c90c1e 0x17dc00080b10016 0x1072005c00d000a 0x1e42006ca55140e) (w 0xeac013400f8076 0x1a8437c8749004a 0x243ef40199506 0x25ec02980330522))) (q (q (w 0x1422004c9f70982 0xacc00c854f0a0a 0x664fb84c10162 0x142fb800b0012) (w 0xc14006401d8002 0x292a006c62f0c6a 0x3419887df149e 0x27dc26081f90f82)) (q (w 0x1e0038004804b 0x444398867711c9 0x7e4012854f0a8e 0x2400e80c9000e) (w 0x400580050bee 0xbc33a40078162 0x1ff432e838d074a 0x740068330803b)))) (q (q (q (w 0x1ff415f87c103f2 0x2b1c5308726804b 0x1ff42c5802514fa 0x20d441385b503f2) (w 0x17dc0588007106e 0x1e000800b000a 0x289c2dc8ae7006d 0x17942b9805903ea)) (q (w 0x2400c80c9000e 0x142fb80010016 0x3c3ff40258162 0xcc41488a64801f) (w 0x325c10a86350f7a 0xf7c42788e5123a 0x640128111001e 0x400484c113ee))) (q (q (w 0x2c400580050bee 0x26cc10d80ec8013 0xacc1ef884f14c2 0x74341400f94fa) (w 0x2c2da8dc306de 0x15cc00285f70b4a 0x40588827000e 0x19a429d40198012)) (q (w 0x16451385cb0022 0x20ca00ec5e50bce 0x16d400c801d001e 0x2441b88270b4a) (w 0x2c2fb80010162 0x1e00280070ae6 0x153c6b18bb3155d 0x179468386388013)))))))) (q (q (q (q (q (q (w 0x1eb2007c25b0d1a 0x843bb4019828e 0x1434687c909e6 0xe9434f40218002) (w 0x7e4307838d004b 0x142013c65d0f26 0x9c00c81f90b5a 0x84002868d0562)) (q (w 0x1c00580010596 0x189422d85408033 0x165420480110942 0x1a1c32588dd0546) (w 0x17946838b6b001e 0x1434682b10032 0x66003865d0016 0xfdc0068d291c41))) (q (q (w 0x240fc8b7b07fe 0xacc34682b10bee 0x129c058882d057e 0x1400582cb08ca) (w 0x640038e0d0002 0x225c03280ec8013 0x16c44e38a7d07be 0x16e41448829194e)) (q (w 0x17946e486250b2e 0xacc34682b10012 0x129c058882d057e 0x4165801908ca) (w 0x2600280070016 0x1a34307838d003d 0x142fb80090192 0x3600080070162)))) (q (q (q (w 0x240068055003d 0x3c0f7400d800e 0x1e1c1f988f08033 0x237415180170b2a) (w 0x192c00c88cf001e 0x27c5b586870b2e 0x1a3400582b10bca 0x24064865d0002)) (q (w 0x1c05880050bee 0x10c0184007801a 0x5c42fa876f05c6 0x4fc47581a30916) (w 0x40038005071a 0x22242c580568013 0xc1c09b83a10d4a 0xcdc198811b0096))) (q (q (w 0x2401a88c514de 0x197426888210292 0x1c00087a503f2 0xe3c1b788608013) (w 0x1d4022400b8722 0x940fc8c59043a 0x142fb838d0016 0x20bc0fc80071042)) (q (w 0x11a005c001035a 0x1bac1b282fd0cb2 0xd468183310222 0x1e2c122800b153e) (w 0x13441d180070012 0x206c00081f90cba 0x241a004c007103e 0x34646e18013002a))))) (q (q (q (q (w 0xb2c0398c588017 0x68c0b880310ede 0x1dec434878b10f2 0x2ae2006c1f90036) (w 0xe3466840138b16 0x20bc00986a3001a 0x8b40fc89bb1042 0x342006c0070002)) (q (w 0x27fa009c5610116 0xeec375819b010a 0x1e1401480130062 0x4e4cc81170236) (w 0x6bc0d6876f0f16 0x143d2800b001a 0x207c0fc89bb1042 0x2440c80011036))) (q (q (w 0x198447a4009800e 0xdbc341838d0a76 0x400483a31b86 0x1dbc03f8c8a8017) (w 0x55c21788dd017a 0x193444083f3081a 0x206c000853b034e 0x196c09f8917000e)) (q (w 0x113c4cc80e0801b 0x1cec05280110336 0x1dbc0148a9b0f0a 0xe341d086eb0f46) (w 0x4443c5811b001a 0x1440c87a5003a 0x440d800b0012 0x121a004c3a3000e)))) (q (q (q (w 0xb426d87270a3a 0xda41c881fb0de6 0xb2c1aa87a3091e 0xaa006c1af105e) (w 0x1e94006876f0026 0x2084002800b0012 0x26003881b0002 0xe3c1c88269009d)) (q (w 0x1a343078411071a 0x2e00080050012 0x2dec00583fb1031 0x14004868d000e) (w 0xdbc04d400b8002 0x9ec13c8320801b 0x196c58b800f048a 0x193c2f282ef10d6))) (q (q (w 0x882007c68d16d6 0x1fc1d681c90b1a 0x145a008c2cb1a02 0x4c3cd82e3041a) (w 0xe3441080110ede 0x8aa008c68d0d0e 0x443c5813100f6 0x340078819142e)) (q (w 0x220c1c68059103a 0x17946838687129a 0x1c005881f0cb6 0x1a3429380010746) (w 0xea004c0050012 0x1fe4000868f0006 0x2e00280070012 0x17240118cbd0245)))))) (q (q (q (w 0xc088837d0a9e 0x197449a800b0f16 0x1434785f709a2 0x7e400380090ff2) (w 0xf9c40c400d8002 0x14347881f001a 0x206c00080090ff2 0x944002400d800e)) (q (w 0x3400380090ff2 0x20641fd80d6801b 0x1a3c01d800b18b6 0x2400087f9000a) (w 0xbb41e1400b800e 0x24d43c0837d071a 0x1a3c2fb80030c1e 0x207c00487f9000a))) (q (q (w 0x18f2001c001000e 0x1e2c00188190262 0x1434781f90016 0x3400087f9103e) (w 0x204a001c0070012 0x1fe401d839d11a2 0x1a1c31383968017 0x2c3c58131033a)) (q (w 0x341c2f2868f1042 0x640be881d1032 0x3400280031622 0x400380090ff2) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h27 h28 h33 h36 h44 h46 h52 h58 h59 h60 h62 h64 h79 h80 h81 h91 h106 h111 h126 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z956 27),Z1782,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u36 Z161 36),(R u85 Z1108 85),(R u36 Z2016 36),(R u127 (R Z3258 u111 111) 127)⟩,⟨Z469,(R u57 Z1242 57),(R (R Z2299 u46 46) u173 173),Z3550⟩,⟨Z702,Z1540,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2907⟩,⟨Z284,(R u85 Z1159 85),Z2051,Z3323⟩,⟨(R Z507 u106 106),Z1336,(R (R Z2406 u15 15) u63 63),Z3649⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u127 (R u79 Z1599 79) 127),(R (R Z2697 u100 100) u124 124),(R Z3946 u14 14)⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,Z1036,Z1905,(R u121 Z2934 121)⟩,⟨Z336,Z1194,(R Z2086 u33 33),Z3424⟩,⟨Z547,(R (R Z1442 u91 91) u124 124),(R (R Z2485 u80 80) u111 111),Z3757⟩,⟨Z894,Z1650,(R u62 Z2767 62),Z3999⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),Z1957,Z3105⟩,⟨(R Z403 u80 80),Z1217,Z2198,Z3493⟩,⟨Z611,(R u85 Z1493 85),Z2574,Z3895⟩,⟨Z925,(R u36 Z1727 36),(R Z2830 u63 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4082 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z972,Z1808,Z2887⟩,⟨Z175,(R u85 Z1112 85),(R u36 Z2022 36),(R u127 (R Z3262 u111 111) 127)⟩,⟨Z479,(R u121 Z1268 121),(R u101 Z2322 101),Z3602⟩,⟨Z707,(R Z1550 u126 126),Z2632,Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u37 Z1885 37),Z2911⟩,⟨Z290,(R u85 Z1169 85),(R Z2058 u100 100),Z3328⟩,⟨(R u27 Z515 27),Z1340,Z2444,Z3665⟩,⟨Z794,Z1614,(R u37 (R u21 Z2710 21) 37),(R Z3952 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1040,(R u37 Z1915 37),(R u121 Z2938 121)⟩,⟨(R Z349 u69 69),Z1198,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3430⟩,⟨Z565,Z1447,(R Z2511 u33 33),Z3810⟩,⟨Z899,(R Z1656 u80 80),Z2776,Z4006⟩⟩,⟨⟨(R u36 Z148 36),Z1076,(R u37 Z1961 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u1 Z408 1),Z1221,(R Z2218 u111 111),Z3500⟩,⟨(R Z616 u80 80),(R u62 Z1504 62),Z2589,Z3901⟩,⟨Z929,(R Z1737 u33 33),Z2839,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z988 u81 81) u91 91),(R Z1814 u100 100),Z2892⟩,⟨Z184,(R u21 Z1131 21),(R u36 Z2028 36),(R u127 Z3300 127)⟩,⟨(R Z484 u14 14),Z1305,(R (R Z2376 u106 106) u126 126),Z3610⟩,⟨(R Z720 u80 80),(R u27 Z1558 27),Z2644,Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨(R Z296 u69 69),Z1182,(R Z2063 u100 100),Z3384⟩,⟨(R u27 Z522 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3689⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1630 u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),(R Z3956 u14 14)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1049 21),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨Z373,Z1202,Z2170,Z3469⟩,⟨Z576,(R u21 Z1456 21),Z2547,Z3818⟩,⟨Z905,(R u101 (R u65 Z1698 65) 101),Z2798,Z4021⟩⟩,⟨⟨Z152,(R u21 Z1081 21),(R u101 Z1985 101),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z421 1),Z1225,(R Z2222 u111 111),Z3519⟩,⟨(R u79 Z645 79),(R u62 Z1515 62),Z2593,Z3908⟩,⟨Z936,(R (R Z1762 u100 100) u106 106),(R u127 Z2850 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4114 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z995,(R u36 Z1831 36),Z2899⟩,⟨Z247,(R u21 Z1144 21),Z2035,Z3318⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2381 u106 106) u126 126),Z3632⟩,⟨(R u79 Z762 79),(R u79 Z1587 79),Z2677,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1032,(R u101 Z1896 101),(R u121 Z2930 121)⟩,⟨Z332,Z1190,(R u57 Z2074 57),Z3417⟩,⟨(R u79 Z539 79),Z1431,Z2478,Z3753⟩,⟨(R u21 (R u1 Z842 1) 21),Z1639,Z2753,Z3987⟩⟩,⟨⟨(R u65 Z126 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u121 Z2981 121)⟩,⟨Z386,Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3475⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨Z921,(R u36 Z1723 36),Z2806,Z4026⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1103 85),(R u101 Z1997 101),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z455,Z1230,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3525⟩,⟨Z651,Z1529,Z2613,Z3912⟩,⟨(R u27 Z945 27),(R u36 Z1772 36),Z2862,(R Z4068 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,Z959,Z1784,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z162,(R u85 Z1109 85),(R u36 Z2017 36),(R u127 Z3259 127)⟩,⟨Z473,(R u57 Z1245 57),(R u101 Z2307 101),Z3551⟩,⟨Z703,Z1543,Z2626,Z3922⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4119 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2908⟩,⟨Z285,(R u85 Z1166 85),Z2052,Z3325⟩,⟨(R Z509 u106 106),Z1337,(R (R Z2407 u15 15) u63 63),Z3651⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z1606,(R (R Z2698 u100 100) u124 124),(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨(R u79 Z343 79),Z1195,(R u121 Z2102 121),Z3425⟩,⟨(R u79 Z551 79),(R (R Z1443 u91 91) u124 124),(R (R Z2486 u80 80) u111 111),Z3769⟩,⟨Z896,(R Z1653 u80 80),(R u62 Z2768 62),Z4001⟩⟩,⟨⟨Z139,(R u85 Z1068 85),Z1958,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z404 u80 80),Z1218,Z2200,Z3495⟩,⟨(R Z612 u80 80),Z1496,Z2580,(R Z3896 u14 14)⟩,⟨Z926,(R u36 Z1728 36),(R Z2832 u63 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4084,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z981,Z1809,Z2889⟩,⟨Z178,Z1128,(R u36 Z2023 36),(R u127 (R Z3263 u111 111) 127)⟩,⟨(R Z480 u14 14),(R u121 Z1271 121),(R Z2325 u111 111),Z3603⟩,⟨Z717,(R Z1552 u126 126),Z2639,(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4126,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1024,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2923 57)⟩,⟨Z291,(R u85 Z1170 85),(R Z2059 u100 100),Z3352⟩,⟨Z516,(R u27 Z1353 27),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3666⟩,⟨Z795,Z1620,(R u37 (R u21 Z2716 21) 37),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1041,(R (R Z1931 u46 46) u166 166),(R u121 Z2939 121)⟩,⟨Z353,Z1199,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3443⟩,⟨Z566,(R u21 Z1449 21),(R u121 Z2516 121),Z3813⟩,⟨Z901,(R Z1657 u80 80),Z2791,Z4009⟩⟩,⟨⟨Z149,(R u21 Z1077 21),(R u37 Z1969 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u1 Z411 1),Z1222,(R Z2219 u111 111),Z3501⟩,⟨(R Z617 u80 80),(R u62 Z1507 62),Z2590,Z3903⟩,⟨(R Z930 u81 81),Z1757,(R u127 Z2840 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u36 Z1819 36),Z2893⟩,⟨(R Z189 u100 100),(R u21 Z1133 21),(R u36 Z2029 36),Z3310⟩,⟨Z486,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2378 u106 106) u126 126),Z3611⟩,⟨(R Z721 u80 80),(R (R Z1577 u15 15) u63 63),Z2645,Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨(R Z298 u69 69),Z1187,Z2064,Z3412⟩,⟨(R u27 Z528 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2472,Z3690⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),(R Z3957 u14 14)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1050 21),(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨(R Z376 u136 136),Z1203,Z2183,Z3470⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2548,Z3820⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R Z2801 u126 126),(R Z4023 u106 106)⟩⟩,⟨⟨Z153,(R u21 Z1082 21),(R u101 Z1987 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1226,Z2256,Z3521⟩,⟨(R u79 Z647 79),(R u62 Z1518 62),Z2594,Z3909⟩,⟨(R u27 Z941 27),Z1765,(R u127 Z2852 127),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4115 u106 106),Z35,Z35⟩,Z1001,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2902⟩,⟨(R (R Z268 u5 5) u14 14),(R u85 Z1156 85),Z2045,Z3319⟩,⟨Z497,Z1316,Z2383,Z3639⟩,⟨(R u79 Z764 79),(R u127 Z1588 127),Z2680,(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1033,(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨Z333,Z1191,(R u57 Z2076 57),Z3418⟩,⟨Z542,Z1432,(R Z2482 u111 111),Z3754⟩,⟨(R u21 (R u1 Z847 1) 21),Z1641,(R u62 Z2764 62),Z3990⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1060 85),(R u101 Z1939 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z395,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488⟩,⟨Z601,(R u85 Z1481 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z922,(R u36 Z1724 36),Z2812,Z4027⟩⟩,⟨⟨Z158,(R u85 Z1104 85),(R u101 Z2000 101),(R u127 Z3239 127)⟩,⟨Z459,Z1231,Z2276,Z3545⟩,⟨Z654,Z1532,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3913⟩,⟨Z946,(R u36 Z1773 36),Z2863,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1785,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z172,(R u85 Z1110 85),Z2019,(R u127 (R Z3260 u111 111) 127)⟩,⟨Z474,(R u57 (R u27 Z1248 27) 57),(R u101 Z2310 101),Z3598⟩,⟨Z704,(R Z1548 u126 126),Z2627,Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u37 Z1875 37),Z2909⟩,⟨Z287,(R u85 Z1167 85),Z2053,Z3326⟩,⟨(R Z510 u106 106),Z1338,(R (R Z2408 u15 15) u63 63),Z3661⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z1608,(R (R Z2699 u100 100) u124 124),(R (R Z3950 u14 14) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨(R u79 Z344 79),Z1196,(R u121 Z2106 121),Z3427⟩,⟨(R u79 Z556 79),(R (R Z1444 u91 91) u124 124),Z2488,Z3773⟩,⟨Z897,Z1654,(R u62 Z2770 62),Z4003⟩⟩,⟨⟨Z141,(R u85 Z1073 85),(R u37 Z1959 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z405 u80 80),Z1219,Z2204,Z3496⟩,⟨(R Z613 u80 80),Z1500,Z2583,Z3898⟩,⟨Z927,Z1729,(R u127 Z2837 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z983 u81 81) u91 91),Z1811,Z2890⟩,⟨Z179,Z1129,Z2025,(R u127 Z3298 127)⟩,⟨(R Z481 u14 14),(R u121 Z1280 121),Z2359,Z3608⟩,⟨(R Z718 u80 80),Z1553,Z2641,Z3930⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4127,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1025,(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨Z293,(R u85 Z1171 85),(R Z2060 u100 100),Z3372⟩,⟨(R u27 Z520 27),(R u27 Z1355 27),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3668⟩,⟨Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨Z371,Z1200,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3446⟩,⟨Z567,(R u21 Z1452 21),(R Z2537 u81 81),Z3816⟩,⟨Z903,(R Z1658 u80 80),Z2792,Z4017⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨(R u1 Z414 1),Z1223,Z2220,Z3505⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1511,Z2591,Z3905⟩,⟨(R Z932 u81 81),(R (R Z1759 u100 100) u106 106),(R u127 Z2841 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u36 Z1822 36),Z2894⟩,⟨(R Z190 u100 100),(R u21 Z1140 21),(R u36 Z2030 36),(R (R Z3316 u124 124) u126 126)⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2379 u126 126),Z3612⟩,⟨(R Z723 u80 80),(R u79 Z1582 79),Z2646,Z3934⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1030,(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1188,(R u57 Z2067 57),Z3413⟩,⟨(R u27 Z532 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2473,Z3697⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z3981⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1053 21),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨(R Z379 u136 136),Z1205,Z2185,Z3471⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2551,Z3821⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R Z2803 u126 126),Z4024⟩⟩,⟨⟨Z155,(R u21 Z1083 21),(R u101 Z1988 101),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1227,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3522⟩,⟨(R u79 Z648 79),(R Z1521 u14 14),Z2606,Z3910⟩,⟨Z942,(R u36 Z1770 36),Z2855,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4116 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2903⟩,⟨(R (R Z271 u5 5) u14 14),(R u85 Z1157 85),Z2046,Z3321⟩,⟨Z499,Z1331,Z2387,Z3642⟩,⟨(R u79 Z767 79),(R u127 (R u79 Z1589 79) 127),Z2686,(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u101 Z1901 101),(R u121 Z2932 121)⟩,⟨(R u79 Z334 79),Z1192,(R u57 Z2080 57),Z3420⟩,⟨(R u79 Z543 79),Z1434,(R (R Z2483 u80 80) u111 111),Z3755⟩,⟨(R u21 (R u1 Z849 1) 21),Z1645,Z2765,(R Z3995 u106 106)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1062 85),(R u101 Z1940 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z400 u80 80),Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489⟩,⟨Z606,(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨Z923,(R u36 Z1725 36),Z2813,Z4028⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1106 85),(R Z2009 u111 111),(R u127 Z3241 127)⟩,⟨Z462,Z1235,(R u37 Z2287 37),Z3546⟩,⟨(R u79 Z657 79),Z1537,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u27 Z953 27),(R u36 Z1774 36),Z2869,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4075,(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R Z1791 u33 33),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z173,(R u85 Z1111 85),Z2020,(R u127 (R Z3261 u111 111) 127)⟩,⟨Z475,(R u57 (R u27 Z1251 27) 57),(R u101 Z2311 101),Z3601⟩,⟨Z706,(R Z1549 u126 126),Z2628,Z3925⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u37 Z1879 37),Z2910⟩,⟨Z288,(R u85 Z1168 85),Z2057,Z3327⟩,⟨Z512,Z1339,Z2435,Z3663⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z1609,Z2700,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨(R u79 Z346 79),Z1197,(R u121 Z2109 121),Z3428⟩,⟨(R Z562 u91 91),(R (R Z1445 u91 91) u124 124),(R u57 Z2490 57),Z3774⟩,⟨Z898,(R Z1655 u80 80),(R u62 Z2771 62),Z4005⟩⟩,⟨⟨Z146,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),(R u57 Z3124 57)⟩,⟨Z406,Z1220,(R Z2217 u111 111),Z3498⟩,⟨(R Z614 u80 80),Z1501,Z2588,Z3900⟩,⟨Z928,Z1732,Z2838,(R Z4039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),(R Z1813 u100 100),Z2891⟩,⟨Z181,(R u21 Z1130 21),Z2026,(R u127 Z3299 127)⟩,⟨(R Z482 u14 14),Z1288,Z2370,Z3609⟩,⟨(R Z719 u80 80),(R u27 Z1554 27),Z2642,Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨(R Z294 u69 69),Z1180,(R Z2062 u100 100),Z3373⟩,⟨Z521,(R u27 Z1358 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),(R Z3955 u14 14)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1046 21),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨Z372,Z1201,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3447⟩,⟨Z570,(R u21 Z1455 21),Z2541,Z3817⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2795,Z4019⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1080 21),(R u37 Z1972 37),(R u62 Z3167 62)⟩,⟨(R u1 Z415 1),Z1224,(R Z2221 u111 111),Z3517⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u62 Z1513 62),Z2592,(R Z3907 u106 106)⟩,⟨(R Z934 u81 81),(R (R Z1760 u100 100) u106 106),(R u127 Z2849 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u36 Z1825 36),Z2896⟩,⟨(R Z191 u100 100),(R u21 Z1142 21),Z2031,Z3317⟩,⟨Z491,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2380 u106 106) u126 126),Z3613⟩,⟨(R u79 Z761 79),(R u127 Z1583 127),Z2674,Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1031,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z331 79),Z1189,(R u57 Z2070 57),Z3415⟩,⟨(R Z534 u15 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2475,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),Z1636,(R u101 (R u85 Z2746 85) 101),Z3983⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1057 21),(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨Z383,Z1206,Z2188,Z3473⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2560,Z3823⟩,⟨Z920,Z1712,(R Z2804 u126 126),Z4025⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1085 21),(R u101 Z1996 101),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R u65 Z443 65),Z1228,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3524⟩,⟨Z650,Z1527,Z2610,Z3911⟩,⟨(R u27 Z944 27),(R u36 Z1771 36),Z2859,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4117 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2906⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1158 85),Z2047,Z3322⟩,⟨Z502,Z1335,(R Z2403 u63 63),Z3644⟩,⟨(R (R u79 Z771 79) u80 80),(R u127 (R u79 Z1595 79) 127),(R (R Z2694 u100 100) u124 124),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,Z1035,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121)⟩,⟨(R u79 Z335 79),Z1193,(R u57 Z2083 57),Z3422⟩,⟨(R u79 Z545 79),Z1437,(R (R Z2484 u80 80) u111 111),Z3756⟩,⟨Z883,Z1647,Z2766,Z3997⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1064 85),(R u101 Z1941 101),(R u121 Z3039 121)⟩,⟨(R Z401 u80 80),Z1216,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨Z607,(R u85 Z1490 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩,⟨Z924,(R u36 Z1726 36),Z2816,Z4029⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1107 85),Z2011,(R u127 Z3246 127)⟩,⟨Z463,(R u57 (R u27 Z1239 27) 57),(R u37 Z2290 37),Z3547⟩,⟨(R Z669 u69 69),Z1538,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3918 u14 14)⟩,⟨(R u27 Z954 27),(R u36 Z1775 36),Z2875,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
