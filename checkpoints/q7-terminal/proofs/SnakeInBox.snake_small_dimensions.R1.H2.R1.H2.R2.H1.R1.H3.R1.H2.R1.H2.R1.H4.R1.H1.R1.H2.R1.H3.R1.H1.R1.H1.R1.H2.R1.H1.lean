import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit133445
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
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 39 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 39) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 39 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 39, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 39, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 39 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit133445
namespace Q7.Orbit133445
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
    (ports : Ports p a b c d e len = [0, 39, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit133445
namespace Cert133445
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
end Cert133445
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert133445
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (leaf 92919001325701)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793767399558) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 95118293049477))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980976582794) (leaf 14)))) (.fork (.fork (.fork (leaf 142) (leaf 3154370575)) (.fork (leaf 668511196964823405281633452038) (leaf 11745353871))) (.fork (.fork (leaf 62266099888738968980766854) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))))) (.fork (.fork (.fork (.fork (leaf 28038955950083) (leaf 45631141994499)) (.fork (leaf 14844950634499) (leaf 45631276212227))) (.fork (.fork (leaf 45631544647683) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416425328771))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (leaf 15944596496389)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 47830433718291) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832446984211))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 6715326495144419672198))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48929945346057))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48929945329673) (leaf 48930482233353)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 88520954929289))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 101715631349909)) (.fork (leaf 119307817394325) (leaf 101715094446217))) (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313)))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50029725442067))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987)))) (.fork (.fork (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957989897410068490) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 33537051025429)))))
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 18143888187405))) (.fork (.fork (leaf 51129505521685) (leaf 51129505521677)) (.fork (leaf 51131384602653) (leaf 51131384569877)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 103914654638235))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 88521223348365) (leaf 103914654638229)))) (.fork (.fork (.fork (leaf 121506840682645) (leaf 121506840682637)) (.fork (leaf 121508719763613) (leaf 121506572181645))) (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 18144022421519) (leaf 34636831121423)))) (.fork (.fork (.fork (leaf 52229017165839) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 34636696838159) (leaf 52228882882575)) (.fork (leaf 52231030431759) (leaf 86441664369572614550798358))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 88521357582479)) (.fork (leaf 105014166282383) (leaf 122606352326799))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 105014031999119)))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592719)) (.fork (leaf 8191210140627843104918) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 53328528793625)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972919787536) (leaf 88521357631641)))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 123708011454621) (leaf 123708011454617))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8264866511433774596240)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 28040164040707) (leaf 54428443107331))) (.fork (.fork (leaf 28040432476163) (leaf 54428711542787)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (leaf 29140078370853))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 56627600613411) (leaf 30239724216359))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540137507)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 127004935774371))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 6715398561535624495238)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 31338833174565)) (.fork (leaf 22542605918217) (leaf 57727112241189))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 57727112241161) (leaf 26940786647049))) (.fork (.fork (leaf 57727649128485) (leaf 57727112224777)) (.fork (leaf 31339370061833) (leaf 57728186064937)))) (.fork (.fork (.fork (leaf 57727649128457) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 101716705222823))) (.fork (.fork (leaf 97318121824393) (leaf 128104984289447)) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 97318121808009)) (.fork (leaf 128104984289445) (leaf 101716168319113))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 128105521225897) (.fork (leaf 128104984289417) (leaf 128105521160329))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))) (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (.fork (leaf 90068884532267570048622602) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147)))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 33538393350187) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 33538124898341)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59926403964941) (leaf 33538393350181))) (.fork (.fork (leaf 26941055082509) (leaf 59926672416805)) (.fork (leaf 33538393350157) (leaf 59927477755949)))))
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926672416781) (leaf 33538124849165)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (leaf 97318390292621))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304007577741) (leaf 103915460010125)))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349391)) (.fork (leaf 26941189316623) (leaf 34637904994319))) (.fork (.fork (leaf 61026184060943) (leaf 25841409253391)) (.fork (leaf 34637770743823) (leaf 61026049810447)))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61026049777679)) (.fork (leaf 61027123585039) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 97318524510351) (leaf 97318524477583)) (.fork (leaf 105015240155279) (leaf 131403519221903))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 8781505959783715651750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 62125695688745))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 62126769446957)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))) (.fork (.fork (leaf 91882494649641645491159056) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 132503030849705)) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 7084346957107568115856) (leaf 8855234388183685070992))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 92484965266054652776169490)) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (.fork (leaf 33538930286643) (leaf 31339638579221)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 134702859493557))) (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 134702859460757)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 34638441930803) (leaf 31339772796967)) (.fork (leaf 31339772796951) (leaf 34638441930791))) (.fork (.fork (leaf 34638441930775) (leaf 31339772698647)) (.fork (leaf 65424767508503) (.fork (leaf 34638307680295) (leaf 34638307680279))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 101717107957927) (leaf 101717107957911))) (.fork (.fork (leaf 105015777091735) (leaf 135802505339063)) (.fork (leaf 101717107859607) (leaf 100617327796375))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 31339772715033))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776779288)) (.fork (leaf 94300641436780481642561560) (leaf 106115288719541)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))) (.fork (.fork (leaf 9150449853405433594008) (leaf 9150418326558640242840)) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976)))) (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 34638710399003) (leaf 67624193466427))) (.fork (.fork (leaf 33539064487979) (leaf 33539064487963)) (.fork (leaf 33539064422427) (leaf 67624059232283))))) (.fork (.fork (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 32439015923739))) (.fork (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979))) (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399648939) (leaf 103916399648923))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393243)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931)))))
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95507501207548606221221916))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95509714830349899919687724) (leaf 95509714830349899919687708)) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 95509714830349899516968988) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741)))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 7084401006900703232156)) (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076)) (.fork (leaf 9298023808193998979228) (leaf 1564735))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672815) (leaf 69823216672799)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96111964126363120197550110) (leaf 96114251527134608856825886)) (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 1581121) (leaf 35738356260913))) (.fork (.fork (leaf 35738356260897) (leaf 70922862583869)) (.fork (leaf 35738356162593) (leaf 70922862583857)))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 70922862567457) (leaf 70922862469153))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 106115691421881) (leaf 106115691421873))) (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 106115691389089) (leaf 141300197744825)))) (.fork (.fork (.fork (leaf 106115691323553) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 106115557171377))) (.fork (.fork (leaf 106115557171361) (leaf 141300197728441)) (.fork (leaf 106115557105825) (leaf 141300197728433))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 106115288670369)) (.fork (leaf 141300197695665) (leaf 141300197695649))) (.fork (.fork (leaf 141300197630113) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))) (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1597507))) (.fork (.fork (leaf 39037293846531) (leaf 41236317102083)) (.fork (leaf 45634363613187) (leaf 54430456635395)))))
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 41236451319811) (leaf 45634497830915)) (.fork (leaf 54430590853123) (leaf 45634766266371))) (.fork (.fork (leaf 54430859288579) (leaf 97322144410151951708749891)) (.fork (leaf 109414629007491) (leaf 111613652263043)))) (.fork (.fork (.fork (leaf 116011698774147) (leaf 124807791796355)) (.fork (leaf 111613786480771) (leaf 116011832991875))) (.fork (.fork (leaf 124807926014083) (leaf 116012101427331)) (.fork (leaf 124808194449539) (.fork (leaf 8338874188302428700867) (leaf 1613893))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734143692867) (leaf 55530236715075)) (.fork (leaf 46734412128323) (leaf 55531042021443))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943860034904068)) (.fork (leaf 117111478853827) (leaf 125907571876035))))) (.fork (.fork (.fork (.fork (leaf 117111747289283) (leaf 125907840311491)) (.fork (leaf 125908377182403) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172896167501956)) (.fork (leaf 1630279) (leaf 47833655337027))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 56630687883331)) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821735768226848774) (leaf 118210990497987)) (.fork (leaf 127007083520195) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 127008023044291) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466157489772093574))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933703852103)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 48933703852101) (leaf 57729796874309))) (.fork (.fork (leaf 44535120437257) (leaf 57730333810761)) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 114912455614661)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 114912455598217) (leaf 128107668971721))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311039013001) (leaf 128107132035209)) (.fork (leaf 8560262138234951729288) (leaf 1663051))) (.fork (.fork (leaf 58829040083011) (leaf 58829979623499)) (.fork (leaf 58829979607107) (leaf 99739700883462732043010058)))) (.fork (.fork (.fork (leaf 99740291179273090748661770) (leaf 99740291233317385855918090)) (.fork (leaf 99740291233317385788735498) (leaf 120410282221763))) (.fork (.fork (leaf 129206375243971) (leaf 129207314784459)) (.fork (leaf 129207314768067) (leaf 8043708269824413548682))))) (.fork (.fork (.fork (.fork (leaf 8634004080183119200394) (leaf 8634058124478226456714)) (.fork (leaf 8634058124478159274122) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (leaf 59929625501773))) (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 100344827939107644646129676) (leaf 114912724082885))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121510062301381))) (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 130306960662733) (leaf 121510062301325)))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 8707854107422429315212)) (.fork (leaf 80) (leaf 208))) (.fork (.fork (leaf 5436448841) (leaf 6510223437)) (.fork (leaf 7583965261) (leaf 6510223433)))))
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7583965257) (leaf 7584096337)) (.fork (leaf 831929559864864450957208518672) (leaf 14027432137))) (.fork (.fork (leaf 15101206733) (leaf 16174948557)) (.fork (leaf 15101206729) (leaf 16174948553)))) (.fork (.fork (.fork (leaf 16175079633) (leaf 72543814259588357871435920)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530563)) (.fork (leaf 63227623530515) (.fork (leaf 63228026216531) (leaf 63227757748291))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757748243) (leaf 63228026183747)) (.fork (leaf 63228026183699) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691523) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909251)) (.fork (leaf 133605092909203) (leaf 133605361344707))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076883))))) (.fork (.fork (.fork (.fork (leaf 48933972369477) (leaf 48933972369429)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307530437) (leaf 119311307530389)) (.fork (leaf 121510330785989) (leaf 121510330785941))) (.fork (.fork (leaf 117112149942421) (leaf 121510599237829)) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 134705007206549) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721043) (leaf 48934106587207))) (.fork (.fork (leaf 48934106587159) (leaf 52232775721031)) (.fork (leaf 52232775720983) (leaf 48934106488855)))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 52232641470535)) (.fork (leaf 52232641470487) (leaf 47834326425623))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)) (.fork (leaf 122610110881991) (leaf 135804653084887))) (.fork (.fork (leaf 122610110881943) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 122609976631447)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769369))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189267))) (.fork (.fork (leaf 52233044189259) (leaf 52233044189211)) (.fork (leaf 51133398278219) (.fork (leaf 51133398278171) (leaf 51133398212635))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909905995) (leaf 52232909905947)) (.fork (leaf 52232909840411) (leaf 50033349713947))) (.fork (.fork (leaf 104576584825608357357961290) (leaf 104576584825608357357961242)) (.fork (leaf 104576584825608357357895706) (leaf 104576584816600607743361050)))) (.fork (.fork (.fork (leaf 104576584825607806998102042) (leaf 122610379350227)) (.fork (leaf 122610379350219) (leaf 122610379350171))) (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245066907))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675210) (leaf 8191345281055680184474))) (.fork (.fork (leaf 9224371956933029675162) (leaf 9224371956933029609626)) (.fork (leaf 9224362949183415074970) (leaf 9224371956382669815962)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605901))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398229021) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766861))) (.fork (.fork (leaf 121510733389981) (leaf 139103053766813)) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 105785658228184424395685918) (leaf 123710025195735))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051153))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 70925010329681)) (.fork (leaf 53332689952801) (leaf 53332555800657))) (.fork (.fork (leaf 70925010313297) (leaf 53332555735073)) (.fork (leaf 70925010280529) (leaf 53332287299617)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537184)) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 141302345490641) (leaf 123710025113761)) (.fork (leaf 123709890961617) (leaf 141302345474257)))))
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 141302345441489)) (.fork (leaf 123709622460577) (leaf 141302345375905))) (.fork (.fork (leaf 9445746397716005191840) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403459) (leaf 63228697403427)) (.fork (leaf 63229100089443) (leaf 63228831621187))) (.fork (.fork (leaf 63228831621155) (leaf 63229100056643)) (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564419)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782147) (leaf 133606166782115)) (.fork (leaf 133606435217603) (leaf 133606435217571)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 55531981545509))))) (.fork (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 57731139018789) (leaf 59930162274341))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029942616135) (leaf 61029942616103)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 61029808365607) (leaf 56631493189671))) (.fork (.fork (leaf 108203214782563847118798918) (leaf 108203214782563847118798886)) (.fork (leaf 108203214755541699262988326) (leaf 108203214782563847118569510)))) (.fork (.fork (.fork (leaf 108203214782563297027211302) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407277777095))) (.fork (.fork (leaf 131407277777063) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 127008828350631))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394310)) (.fork (leaf 9076870068535266394278) (leaf 8781695141208057757862))) (.fork (.fork (leaf 9076843046387410583718) (leaf 9076870068535266164902)) (.fork (leaf 9076870067985174806694) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 57731273498665))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642281) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205353373736)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659657) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 61030211084363) (leaf 61030211084331))) (.fork (.fork (leaf 59930565173323) (leaf 59930565173291)) (.fork (leaf 59930564976683) (leaf 61030076801099)))) (.fork (.fork (.fork (leaf 61030076801067) (leaf 61030076604459)) (.fork (leaf 58830516477995) (leaf 109412288176133265261609034))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 109411845445267746617638954)) (.fork (leaf 109412288176133265261412394) (.fork (leaf 109412288167125515646877738) (leaf 109412288176132714901618730))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004750246123)) (.fork (leaf 131407546245323) (leaf 131407546245291))) (.fork (.fork (leaf 130307900334283) (leaf 130307900334251)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411962027) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498250) (leaf 9224444023324234498218)) (.fork (leaf 8781713157805590528170) (leaf 9224444023324234301610))))) (.fork (.fork (.fork (.fork (leaf 9224435015574619766954) (leaf 9224444022773874507946)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 59930565189709)))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478797)) (.fork (leaf 68726792478765) (leaf 59930564993069))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429645))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348)) (.fork (leaf 110016824881924623227781164) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350669))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639757)) (.fork (leaf 139104127639725) (leaf 130307900154029)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438324327) (leaf 61030076833839)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (leaf 132507192090855)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (leaf 140203773485231))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 62129856716849)) (.fork (leaf 62129722695761) (leaf 70926084186193))) (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 62129454063665) (leaf 70926083956785))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 132507192107217)) (.fork (leaf 132507192074449) (leaf 141303419363537))) (.fork (.fork (leaf 132507191877809) (leaf 132507057856721)) (.fork (leaf 141303419347153) (leaf 132507057660081)))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 141303419117745) (leaf 9445818464107210014896))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))))
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (.fork (leaf 112434676557187076642734132) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215895) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376855) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (leaf 70926621139049))) (.fork (.fork (leaf 66528440295513) (leaf 70926621122665)) (.fork (leaf 70926621122649) (.fork (leaf 70926621122617) (leaf 66528306077785))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528305946681) (leaf 70926621024345)) (.fork (leaf 70926620893241) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))) (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))))) (.fork (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745))) (.fork (.fork (leaf 136905641238713) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504219)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665179)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 70926889607277) (leaf 70926889607229)))) (.fork (.fork (.fork (leaf 70926889492573) (leaf 70926889492541)) (.fork (leaf 70926889361469) (leaf 68726792364093))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (leaf 141304224768189))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 141304224719085)))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224719037)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 139104664527069)) (.fork (leaf 139104664395965) (leaf 139104127525053))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 70927023824959)) (.fork (leaf 70927023792239) (leaf 70927023792223))) (.fork (.fork (leaf 70927023726655) (leaf 70927023595583)) (.fork (leaf 69827243663423) (leaf 69826438225983))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358985919)))) (.fork (.fork (.fork (leaf 141304358953183) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 140204578824415) (leaf 140204310257855)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 116061638510497148122693696)) (.fork (leaf 116061638510494949099438144) (leaf 141304359002361)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 9482770506747171700960)))) (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3391749)) (.fork (leaf 3416479) (leaf 3424517))) (.fork (.fork (leaf 3449251) (leaf 3457285)) (.fork (leaf 3482023) (leaf 3514795)))))
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3227913) (leaf 3260681)) (.fork (leaf 3293449) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3358995))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424531) (leaf 3522835)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3277077) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3227927)))) (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925)))) (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3440927) (leaf 3522847)) (.fork (leaf 3178785) (leaf 3211553))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244321) (leaf 3277089)) (.fork (leaf 3293473) (leaf 3326241))) (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3424547) (leaf 3522851)))) (.fork (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3375401)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))) (.fork (.fork (leaf 3162411) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3309867)))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178801) (leaf 3244337)) (.fork (leaf 3309873) (leaf 3227955))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))))) (.fork (.fork (.fork (.fork (leaf 3178809) (leaf 3211577)) (.fork (leaf 3227961) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3178813)) (.fork (leaf 3277119) (leaf 3309887))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3359043) (leaf 3391811)) (.fork (leaf 3424579) (leaf 3457347)))) (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3408201) (leaf 3457353)))))
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3391821)) (.fork (leaf 3440973) (leaf 3457357)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3260753))) (.fork (.fork (leaf 3293521) (leaf 3342673)) (.fork (leaf 3162451) (.fork (leaf 3195219) (leaf 3342675))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215)))) (.fork (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287))) (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3359067) (leaf 3391835))))) (.fork (.fork (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3490139) (leaf 3539291))) (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3277149) (leaf 3342685)))) (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (leaf 3408225))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3195235))) (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231))) (.fork (.fork (leaf 3424615) (leaf 3457383)) (.fork (leaf 3506535) (leaf 3539303)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3228009)) (.fork (leaf 3260777) (leaf 3309929))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3506539) (leaf 3539307)) (.fork (leaf 3178861) (leaf 3195245))) (.fork (.fork (leaf 3309933) (leaf 3162479)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091)))) (.fork (.fork (.fork (leaf 3391859) (leaf 3424627)) (.fork (leaf 3473779) (leaf 3506547))) (.fork (.fork (leaf 3539315) (leaf 3178869)) (.fork (leaf 3252619) (leaf 3375481)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 3178881)) (.fork (leaf 3277185) (leaf 3309953)))) (.fork (.fork (.fork (leaf 7) (leaf 135)) (.fork (leaf 11) (leaf 139))) (.fork (.fork (leaf 17) (leaf 145)) (.fork (leaf 1245208) (leaf 1277980)))))
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1376296) (leaf 1409068)) (.fork (leaf 1474612) (leaf 1490998))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 79) (leaf 207)))) (.fork (.fork (.fork (leaf 1736788) (leaf 1753174)) (.fork (leaf 1785946) (leaf 1867876))) (.fork (.fork (leaf 1884262) (leaf 1917034)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert133445
namespace Cert133445
open Q7.Orbit133445
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 39, 6, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert133445
namespace Q7.Orbit133445
open Cert133445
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
end Q7.Orbit133445
namespace Q7.Orbit133445
open Cert133445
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
end Q7.Orbit133445
namespace Q7.Orbit133445
open Cert133445
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 39 6 56 = [1, 3, 3, 4, 4, 5] := by decide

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
end Q7.Orbit133445
namespace Cert133445
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.pinC 6 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 6 1 (by decide)), (m.upC 6 0 [14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [14, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)), (m.upC 8 0 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 40] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [8, 11, 13] (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 25, 41] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [8, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 0 [13, 8, 28] (by decide)), (m.upC 12 0 [13, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 8, 28] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.upC 13 0 [15, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 9] (by decide)), ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [10, 6, 30] (by decide)), (m.upC 14 0 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 24, 0] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [20, 24, 0] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 20, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 0 [16, 19, 25] (by decide)), (m.upC 17 0 [16, 19, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)), (m.upC 17 0 [16, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [16, 25, 49] (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), (m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)), (m.upC 17 1 [16, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [16, 25, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 16, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 16, 50] (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [16, 22, 26] (by decide)), (m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 16, 22] (by decide))⟩, ⟨(m.upC 18 1 [19, 16, 26] (by decide)), (m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)), (m.upC 18 1 [16, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 3] (by decide)), (m.upC 19 0 [23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [23, 3, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [23, 27, 51] (by decide)), ⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 16, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)), (m.upC 20 0 [16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 16] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 16, 28] (by decide)), (m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 16, 28] (by decide))⟩, ⟨(m.upC 20 1 [22, 16, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 6] (by decide)), (m.upC 22 0 [23, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)), (m.upC 22 0 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [18, 30, 6] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [30, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 55] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 16, 56] (by decide)), (m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 0 [26, 16, 56] (by decide))⟩, ⟨(m.upC 24 0 [26, 8, 56] (by decide)), (m.upC 24 0 [28, 16, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 16, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 16, 56] (by decide))⟩, ⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 27, 29] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [27, 24, 30] (by decide)), (m.upC 26 0 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 10] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 10, 58] (by decide)), ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 30, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)), (m.upC 27 0 [26, 11, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 30, 12] (by decide)), (m.upC 28 0 [29, 30, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)), (m.upC 28 1 [29, 30, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 14] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 0 [28, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 22] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), ⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩, ⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 0 [33, 36, 0] (by decide))⟩, ⟨(m.upC 32 0 [33, 40, 0] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 36, 0] (by decide)), (m.upC 32 0 [34, 40, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 40, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))⟩, ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 40, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 36, 0] (by decide)), (m.upC 32 1 [34, 40, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 40, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.lowC 32 1 [33, 34, 36, 40, 48] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [32, 35, 41] (by decide)), (m.upC 33 0 [32, 35, 49] (by decide))⟩, ⟨(m.upC 33 0 [32, 37, 41] (by decide)), (m.upC 33 0 [32, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [32, 35, 41] (by decide)), (m.upC 33 1 [32, 35, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [32, 37, 41] (by decide)), (m.upC 33 1 [32, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [32, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 32, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [32, 42, 50] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 32, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 32, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [32, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 51] (by decide)), ⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.sepC 36 (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 32, 52] (by decide)), (m.upC 36 0 [37, 44, 52] (by decide))⟩, ⟨(m.upC 36 0 [32, 44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.upC 36 1 [37, 32, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 32, 52] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩, ⟨(m.upC 36 1 [32, 44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.pinC 39 0 (by decide)), (m.pinC 39 1 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35] (by decide)), (m.upC 39 0 [37, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 55] (by decide)), (m.upC 39 0 [35, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [35, 55] (by decide)), (m.upC 39 0 [47, 55] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 47] (by decide)), (m.upC 39 1 [37, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47] (by decide)), (m.upC 39 1 [35, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55, 7] (by decide))⟩, ⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 32, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 56, 8] (by decide)), ⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 32, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [42, 56, 8] (by decide)), (m.upC 40 0 [44, 32, 56] (by decide))⟩, ⟨(m.upC 40 0 [44, 56, 8] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 32, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 32, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 32, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [40, 43, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 40, 10] (by decide)), (m.upC 42 0 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 58, 10] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 40] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 46, 12] (by decide))⟩, ⟨(m.upC 44 0 [45, 40, 36] (by decide)), ⟨(m.upC 44 0 [45, 40, 12] (by decide)), (m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 40, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 44 0 [46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 46, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 40, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 40, 36, 60, 12] (by decide)), (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 61] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 37] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.upC 45 1 [44, 47, 41] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)), (m.upC 47 0 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 15] (by decide)), (m.upC 47 0 [45, 43, 39] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.sepC 48 (by decide))⟩, ⟨(m.upC 48 0 [49, 50, 56] (by decide)), (m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56, 32] (by decide)), (m.upC 48 0 [49, 56, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52, 56] (by decide)), (m.upC 48 0 [50, 56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 56, 16] (by decide)), (m.upC 48 0 [52, 56, 32] (by decide))⟩, ⟨(m.upC 48 0 [52, 56, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 56, 16] (by decide)), (m.upC 48 1 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56, 32] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56, 32] (by decide)), (m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), (m.upC 50 0 [51, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 34] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [48, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 54, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [48, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 55] (by decide)), (m.upC 51 1 [50, 49, 59] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 35] (by decide)), (m.upC 51 1 [50, 49, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 36] (by decide)), (m.upC 52 0 [53, 54, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [54, 36, 20] (by decide))⟩, ⟨(m.upC 52 0 [48, 36, 20] (by decide)), (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), ⟨(m.lowC 52 0 [53, 48, 60, 36, 20] (by decide)), (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 54, 60] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.upC 52 1 [54, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩, ⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 36] (by decide)), (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩, ⟨(m.lowC 52 1 [53, 54, 48, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 52 1 [53, 48, 60, 36, 20] (by decide)), (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 49] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 61] (by decide)), (m.upC 53 0 [52, 49, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [52, 61, 21] (by decide)), (m.upC 53 0 [52, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)), (m.upC 53 1 [52, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [52, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 50] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 62] (by decide)), ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 50, 22] (by decide))⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [52, 50, 22] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 63, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [51, 39, 23] (by decide)), (m.upC 55 0 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨⟨(m.pinC 56 0 (by decide)), (m.pinC 56 1 (by decide))⟩, ⟨(m.upC 56 0 [57, 58] (by decide)), (m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)), (m.upC 56 0 [57, 40] (by decide))⟩, ⟨(m.upC 56 0 [57, 24] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [58, 48] (by decide)), (m.upC 56 0 [58, 40] (by decide))⟩, ⟨(m.upC 56 0 [58, 24] (by decide)), (m.upC 56 0 [60, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)), (m.upC 56 0 [60, 24] (by decide))⟩, ⟨(m.upC 56 0 [48, 40] (by decide)), (m.upC 56 0 [48, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [40, 24] (by decide)), (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 58] (by decide)), ⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩, ⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩, ⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩, ⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩⟩, ⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 49] (by decide)), (m.upC 57 0 [56, 61, 41] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)), (m.upC 57 0 [56, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 25] (by decide)), (m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [56, 50, 42] (by decide)), (m.upC 58 0 [56, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 43] (by decide)), ⟨(m.upC 59 0 [57, 63, 27] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 59 0 [57, 43, 27] (by decide)), (m.upC 59 0 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 56] (by decide)), (m.upC 60 1 [61, 56, 52] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 56, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 52] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)), (m.upC 60 1 [56, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 63, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)), (m.upC 61 1 [63, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 46] (by decide)), (m.upC 62 0 [63, 60, 30] (by decide))⟩, ⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 54] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 47, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 5 (by decide)), (m.bitC 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 1 2 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), (m.bitC 5 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 3 (by decide))⟩, ⟨(m.bitC 6 4 (by decide)), ⟨(m.bitC 6 5 (by decide)), (m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 8 2 (by decide)), (m.bitC 8 5 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 3 (by decide)), (m.bitC 10 0 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 10 3 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), (m.bitC 12 3 (by decide))⟩⟩, ⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩, ⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 14 5 (by decide))⟩, ⟨(m.bitC 15 0 (by decide)), (m.bitC 15 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 15 2 (by decide)), (m.bitC 15 3 (by decide))⟩, ⟨(m.bitC 15 4 (by decide)), (m.bitC 15 5 (by decide))⟩⟩, ⟨⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩, ⟨(m.bitC 16 2 (by decide)), (m.bitC 16 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 5 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩, ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 (by decide)), (m.bitC 21 1 (by decide))⟩, ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), ⟨(m.bitC 22 1 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 2 (by decide))⟩, ⟨(m.bitC 23 4 (by decide)), (m.bitC 24 2 (by decide))⟩⟩, ⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩, ⟨⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩, ⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩, ⟨(m.bitC 27 2 (by decide)), (m.bitC 28 0 (by decide))⟩⟩, ⟨⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩, ⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 28 5 (by decide)), (m.bitC 29 0 (by decide))⟩, ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩, ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨⟨(m.bitC 32 0 (by decide)), (m.bitC 32 1 (by decide))⟩, ⟨(m.bitC 32 2 (by decide)), (m.bitC 32 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 0 (by decide)), (m.bitC 33 1 (by decide))⟩, ⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 2 (by decide)), (m.bitC 34 5 (by decide))⟩, ⟨(m.bitC 35 1 (by decide)), (m.bitC 35 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 0 (by decide)), (m.bitC 36 1 (by decide))⟩, ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩, ⟨⟨(m.bitC 36 5 (by decide)), (m.bitC 37 1 (by decide))⟩, ⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩, ⟨(m.bitC 39 2 (by decide)), (m.bitC 39 3 (by decide))⟩⟩, ⟨⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 0 (by decide)), ⟨(m.bitC 40 1 (by decide)), (m.bitC 40 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩, ⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩, ⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 43 2 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩, ⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 (by decide)), (m.bitC 45 1 (by decide))⟩, ⟨(m.bitC 45 3 (by decide)), (m.bitC 45 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 46 5 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 48 1 (by decide))⟩⟩, ⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩, ⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 3 (by decide))⟩, ⟨(m.bitC 50 4 (by decide)), (m.bitC 50 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 51 2 (by decide))⟩, ⟨(m.bitC 51 3 (by decide)), (m.bitC 51 4 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), (m.bitC 52 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 52 4 (by decide)), (m.bitC 52 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 4 (by decide)), (m.bitC 54 0 (by decide))⟩, ⟨(m.bitC 54 1 (by decide)), ⟨(m.bitC 54 2 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩, ⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩, ⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩⟩, ⟨⟨(m.bitC 56 5 (by decide)), (m.bitC 57 0 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.bitC 59 3 (by decide))⟩⟩, ⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 61 0 (by decide)), (m.bitC 61 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩, ⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩, ⟨(m.bitC 62 3 (by decide)), (m.bitC 62 4 (by decide))⟩⟩, ⟨⟨(m.bitC 62 5 (by decide)), (m.bitC 63 0 (by decide))⟩, ⟨(m.bitC 63 3 (by decide)), (m.bitC 63 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 2 0 (by decide)), (m.unitC 2 1 (by decide))⟩, ⟨(m.unitC 4 0 (by decide)), (m.unitC 4 1 (by decide))⟩⟩, ⟨⟨(m.unitC 7 0 (by decide)), (m.unitC 7 1 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), (m.unitC 13 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 19 0 (by decide)), (m.unitC 21 0 (by decide))⟩, ⟨(m.unitC 25 0 (by decide)), (m.unitC 26 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 38 0 (by decide)), (m.unitC 38 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 41 0 (by decide)), (m.unitC 42 0 (by decide))⟩, ⟨(m.unitC 44 0 (by decide)), (m.unitC 49 0 (by decide))⟩⟩, ⟨⟨(m.unitC 50 0 (by decide)), (m.unitC 52 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert133445
namespace Q7.Orbit133445
open Cert133445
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 39, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit133445
namespace Packed133445
open Replay
def s0 := Cert133445.trie
theorem start {f : Nat → Bool} (c : Cert133445.Roots f) : Good f s0 := init c
end Packed133445
namespace Packed133445
open Replay
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,52349276165,43759800326,52350259207,28589718409225,46181904453642,81366276542475,151735020720140,151736094461965,81369497767950,151738241945615,310099059052561,362875617185810,362876690927635,433245435105300,433251877556245,46981419031,249064399554955874580762648,59379802542105,182526178594842,340889143185435,393665701318684,464034445496349,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,499222576205870,376077810765871,393669996810288,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,156149175390267,182537454456892,217721826545725,437658516033598,446454609055807,446455145926720,464048405712961,499232777801794,60404568132,213330760208453,213330760077382,283700041322567,213330758242376,283700041257033,213330221371466,283700041125963,213329147629644,283700039290957,494840100851790,494840098885711,565209381900368,494839562014801,565209381769298,565209379934291,248519427788884,248519427657813,248519425822806,283704336748631,248518888951896,283704336617561,248517815210074,283704334782555,31947657308,33021399133,31410196574,31409672287,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26577834088,26576785513,22281818218,3664450022650534889795930886251,66311589996,67385331821,65774129262,65773604975,65772556400,67385397361,66311000178,66310475891,66309427316,67384742005,67384217718,67383169143,60941766776,60940718201,56645750906,302267762492004626020765819,274910391472252,266113224183933,266113223659646,266113222611071,274909317206144,274909316681857,274909315633282,257312835670147,257312834621572,257308539654277,556419732115590,547622564827271,547622564302984,547622563254409,556418657849482,556418657325195,556418656276620,538822176313485,538822175264910,538817880297615,279308438048912,266113761120401,266113760596114,266113759547539,279307900653716,279307900129429,279307899080854,261711419117719,261711418069144,261707123101849,560817778692250,547623101763739,547623101239452,547623100190877,560817241297054,560817240772767,560817239724192,543220758712481,543216463745186,279309511921827,274910926442660,279308972953765,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017926656173,552017925607598,552013630640303,3723878398533908730531425292464,3723878398533908728332402036913,295012731618624758158037172,2416744297419810179582448144567,24989077518643758166367118157287608,2416735833167915194939288621241,170826325396298505237168364133011820732,2416735827854622320786284351677,2525695103050705262469591109829,2436495720376259463441191571654,37635789718500081963225,33797930334414243959005,212695059805520153130821520931770077411,295011993694757048844161254,295009779833293012843761896,20528215258356764188438848204869868,560802207338738,27747218134252147839220,3723878398533872701722058199286,168164867578382261744826546696288342274,110876004611,135204780247999487831008955497707008274907452805381,227305210955804590183977222,295005647204103766481146120,15741011936721846200185857597640972,191337842970893,6302379005791967124251575593365228988270290682988891705663,3525793483219698919154666082625,305890850151293329282339139,2476144861367694263810946142539,560802207469905,309521760167618547120083284,302259497341767517918794070,309522645683402679970107735,309521760167585557207355737,38075268793209763008859,3495149591802810717,38960820573146229903711,38960820608330601992545,38960820608334628688227,3675280381415919973,3675315565788008807,3675315569814835561,593748628017517,46712951153,336089347386791491111817586,26861305980577678692723,31583672463447323906420,31584104822205691007349,340930363831959589640278390,27451601799733551108471,32173968282603196322168,32174472690159508328825,348184804301455891679154554,33059466045735098388859,33060024498686499099004,355432160788891122726408573,355439244338615427194229118,26861594246142497984895,33945143970446965805440,33945288098829181194625,360275537912893099765469570,360275538129070279925764483,27451890065298370400644,34535439789602838221189,34535655966782998516102,367522894778619702247952775,367529978328344006715773320,367529978598566581964640649,35420937552734740287882,35421207775309989286283,35421207775309989155212,120960507810189,129756600832398,129757137703311,120959970414992,120959969890705,129756063437202,129756062912915,402469848453524,411265941475733,398071264547222,398071264022935,411266478346648,402469311058329,402469310534042,411265404080539,411265403556252,48110946171231213261214,442057099481503,477242008506784,512426380595617,442057097515426,477242008441251,512426380530084,442056560644517,512430675628454,477242006475175,512426378564008,48701314078767449182634,3927587530309964204,204529834561965,239718501880238,239714204815791,49586865893890972717489,191337842971058,186939259064755,191337305575860,472847183614389,481643276636598,468448599708087,468448598135224,472846646219193,472846644646330,481642739241403,481642737668540,423142632912737698654917053,33060583070399651058110,37487819673483569205695,226526510551488,222127926120897,222127925072322,226525972632003,508035851194820,516831944217029,503637266764230,516832481087943,508035313275336,516831406297545,516831405248970,442483380261475680100225483,442485446314837330269508044,37488107939049464074701,35422054577399292957134,37488107939049462239695,37488107939048388497872,110337102289,551988661916115,4630248007552471509,2476144861367694263810943947226,102284038620,10385831804612796554405292660101602,37783417923231691837924,424462765625830,37783417958417406104040,459429742229202728121930221,252568005337581484426898824344882745843,424462765494773,2535602258997208576270645039610,305894981898014571919806973,114634297854,295005647204108173386060287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7161078443615580465803888634518942293455423157905447324217419756933818764280208631062480098179240054402792104733500418319428461162234233470541057412465892642446707815723585859989842105417135323064465656061927812083061078237771978125265467289037276688975134611307860675041245672208613525499099735118345922311826083864417787986407766052169885133406004244108115864510891522012285416158214770571888078974947657184064782154349443881915483489012485764365734551278443977119384258077564691473315678742705994848362011688316502914385153748765727801227787453163926697724059768437132527546482906470585451485976341540569651450018676485619776595733244803928461040306068130820155454917719843679666757703960206189218487815078236326864398552838385111986313228414953462739645869460178323350082033750236343942559961740103195850947405627093040401640479573949898304523019633305231271211177399324755540834429356174373609381176239399189439795728220574017469336373385066775134765851653109215034893346969324299008928970661520045977279441987786006862337051869877846104614205790229953555766186009841408738226712168985870531946423383221795795210376686283008928450716415090044996746022808135386413465540994818624190263030244356675393126735466696983484898081056899270197695548070035264046050394056253368439411586774012628592360347456780049935853057926073979471791918729717682304849925268408347701546731330641553934103021002604173841092455513329184368646839648897493029116864646586039444198156789244132684994653677932834346478111174747709554185196459940737509670422460358131363896746536489088844459442595701007210440258517237733953432101804313313095880767406103767795973134805705928755709745649213447474967685550568582317739938554659361713204235558176893923479808134940973157246999363156938375416783034505895669093285409282385084940779288197402886115982014724441884075030488573170473084692445327843116233229096885353385760095923049374030855179349426908272883021834669076383963320646008234860373554596114927099854707858421687142802572147685737157468437685267176703734614726754320158495576979353349833165017701625310332073492897761973988686115726344644060506278541970226438294725775475537858959294701029346088080176308933158039451315025794650734299180539986127590269732766852010569601673448774666781667015087711588236114133485125200164227727135337646365939695964618257042981042578258474218073883530040453174065502560755142382301500996776203354081709330256352792790157305238279903903234538034063916978178453325092367728616202080709802477686616959567840790745869899047054737355543728638466482492311054660110864075546083048745994100017729565084261454924952050453635070780418144177630628398891261621897165979380795050206169045613192653388516214917680373202295846955707197512414827923520533653753264156292349649720715492622075183630091742819572532918888350659790882183033033709929482338462025781664606953149469595003698587141878414566060078701450252742628440908254720482577658435575881050729991855973929359042502916261026217095522384361102936114144372802283105224354529349850692357454532911564327161678695374357370149382550966481289013854360553703359396124042792387287243186017083050274046111787794621809781827190539629057511459252816171015321292951359984965896737201625768623124058317041209334971244118565708048530653684640502887680291673062520162071150590818521921029365783487519550136736283747053337854388695029479310970766149535781039573370748813295342975367489220270441167402090046595349863103915684449401942827446191057285511291254670564862625740745169384969197955359434187653764035966292042705362844891602796812141468526145147615831576182101168117937686081203834061535531670526068911012343358345803376865691275880128224477772963454364955857801968607882979125117911839171917120432774964164043688097713964820312841524740715664925716498842426823792036969351839963484120143950859663268188331226194081928440963959990999917872856685846735054276322229974354851367851239295485373886723641501072819066178022933310254532293752910558506088372590893051913309344125012922523520337765862990107240788995759595457253791084924971564606982979586)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2505833662088422027065470259726,110875611663,295005647204108173386060304,3367337155829698741366789116433,3367453216250228667713392874002,4558164018255499832,204721639496670498505683745761158369853,6130550931679190519998742130196315040893330976712008962623,101211345473,3733767407458171298338078069314,696978715322273213097510593123601095463491,115708039749,4268572015819476077876124324422,28383391822681349675901722902095253071078838675922536643792706393955275421,2416744297419269468320873190048,24989741192331213057467363187364535,20528215263192024294679633137406652,33059466041336783442621,28383391822681349675961588932386630747136106831598175500603382375096685283,376077810602739,305890849557049109738230536,4233794912984699657,166168915966490290139852170406266737423,305890847827435921559163664,422945496777912224470996691769162278569767664108711435030133380005,111413072806,696978715322273232442242402471338898133931,170159358411083247937815052924868105132,302259497341747723753034669,95841588143,658863766345693713197981289656494737462195,37340696032472481895348,389271950136245,3188915816285049782,2535598624693243963167122985915,382673269658561,170160413096382637824875289554914743236,297430878387738208871060422,91546620872,70000468035447106036289796209852178625949518901778213066447732945781031526554657488099583215992214507,93547390185967141658425242807845174112063075455983,757358561957230724613600742412562858479906389300122623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1087711253770876895989400108505519494061412258296091602589864359340342244002499837583645762866715558292360387110832810604424161500315522142548750865914618933943048315669967266914312571468716671472492103552520369552985047320922964619020020229911478881605409507967904416026330093105225119545756522106577846902596374731692990685862183488757687745209267066164526136673083001382836302634728009621988820127816620319803023026829114634579261244720100127600089940105412894292308899980305170119882192800007557074057720309480851154568233530877998024185114522309764195457875728215741279976503396351945931107680313335782913710645961916107996063993374628514963109963879174424284121041839629640187813799895089923069056942182030678410283608571874219363598632396602297704746013182237911420296016429352665925528043228791745342811738536941332978623344674385541239839585173943217053559247612473537746984168885019779150248374513161061506767690305985150094055202797793232624050358896433748677117162189106231422449026273943551618792639867594295162605961171253161216815670230873145946628488942660947180475395062048080888215719618031250235538052473882177566574622148862820422640898188115111069888513321767942172140185273568538467383207225974904942525427748609024639185202990374596457360742627088900486753630866949020135388890023601360766810266474750549690035311973472908679517380821997717198359407103489630654238652984164171478645849848663840608976240684577976530486087461406230536518960034138366282190500017755770005490099911091997753583232334494580024798220693496388695974050257208409722855204252558146243415728175179561258598614233821497525848325688560670595827060146240730074108489553827073954231661744867948994366372722507324058571549038218674297174607729765426452208276055675859499152307992165475989709329377107503437974335215005579404347305501532523382440565991440685779304857141531443657629127385361118446987551868412255271739795120343780168767254761388005210724326605323985418136445072394107978073275031496229962391283050519836436170125605495280354932318932386267894624077379698961565906899529623075800764474412555837022779348123626337192279793003811734280024938940146977942220854440670346773837293391621059067054648273534635065541108578614253793842456009331623406902879078697456770953297090094157190051208955023716197005782866899081432676721528649403489623580115228815445953612097885663193763102961502375197107261344489976292948523286315663521270616445110503162308641557976066963369693543639629183450686900714580597686167781927318627222921697663925622328125999015292007691873166085770609115522839987057803671201568410081626048504724966454138007122466905500672409903627190671699894399233424087449335230407385661724005945786699719735973950341255086120647762774770662504397863402524334239324904452641643050218236482017876963527937004885745557966547427358654250856207761968)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297430878387738208871060540,305890849106689129548911680,3367343204000643734258934486081,3367453216988530785022095529026,3410844678551382029873923186569233258634988043794689569946732787045521,33060546916242468639890,112483800211,82955900052,37044485240394988852374,4110107227867452187326191244440,275159607235239617199951386381386388636,309521168916921917546140847,3367337155829698736959615800496,275159607076763946997125635692680582323,2535604669322342036312996517095,37340479534194119316713,295012141214655439283819754,766340221116974119332152406403851791756248486121477443,3297006606999295300,9220600771409246614411905397070417508953457531567163446598,28042366043830084113759,116242683232,3377240671420984715371491235170,30019174585553181907322048366581091,50825301094129371095750317994677659542918222729186939631474163,113023030772,6204251390826832834332219455036195908672749632054606337535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 48307147690048819802533496226500038336158757392413574814774886793258276434632967394097472641523797759801742158356682922225124192643557146633711800838391678332752962379459088554849740710558763604281435928977173444526081653526073319760046126533891640268959218292793232964073546964709362449598531532004736757919927824136319526559259408869361999342505284851829659487113434797574817662045499083743780107332402253356905657439857389865375176574915368806171402358708363454953844726119698775862462017729497228703866467067965815709854177306482540374589551616332710233907033297950373343904071419834874256977847253086518562586822368738467854260576710277596173884150681017319353636970186767854335351501988675541476342777749486989171835145982385400402557982002040935131466897194082828098788807160573590009716160498052744500166450918203200374824571782271887424251514902558542155712818811486028412351582618464456965969263374435493518150950596915709569677549130649790357711923064614076056232634045550394205648519729944322933739052985717984211502747174421575543278977860716033110892095351369312131773411069788080853970071275023548317378816786532223147599301664730866840071579026791676706957029673083547950958701801924884745136867561218315737298274849293544629206971253703915205633839601478471096993917114914591883610548721633463680981874532093699614056834043508797307198804315406003838391435789548002779899791086857084015800380504312991221217547435612427937207564272348556176715567826772678968908884226451746162118226579140891889988858445120633017308693892868965967868954628147860821470381238568144045718329385056009851012741146864623721848092303040695308669090295925631520323914626425895840273109320854854459262442075679372112219877691373252031558397650295539458084334782917374213153186659442669283017886699985733012265860679682569801662043197869737404095991007005211816172162527817509062075789068107507912327306426068301881454854388764534998135350107014630578191008333667965614365143055335225079211364566655900059223079272078271762896807110662875146396323970447308652416469626983017939385429101651046020576676584276194286076238687991792349058196118895554989523924030006584883275999946602483382708640785619991904313786321830866213643630865939165753586492091634295146926682691527304454396984826369515121009086239680486529362179965504533344108801848129737253081942324818993777372493395072932965443288516290955931852033935156931324306463224728457364017904481200267564439018742914628242280454739574365511341696331572095135291574413429750812292404995259514696741237057528134861889711564929094470486455945840581170445380084962446502240661663832927903115477164410013726452473083127414322080950770610416680808062644734821036167438257884374679339825712858373860591581715959041423119173246310808010882729153359991490990514466066941)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249905248999749882156587609855086532101,19797929666754312025852861617870358,4558164019866113560,3723878398533908693135144031861,297430878405763610013013629,37044485240394989377152,295010370147111172987033239,295010370147111142921770648,1911609144309572045046792853186,4060590835221856577763650639622,757356003571221733203090052712855605438306810933974832,101211412278,302264220284781508074215313,36159041524856930899859,10385792185696870062278184732497852,4558164037853321149,114096838595,757356003571221733203090062633300881195953818572855290,4143687735260190716,27599409963693104764927]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 270350096161314622222063766292322830938353804562087750323551801952757647054716795438729891529140972280416276751285270313403156081874950300685330173583014045831777729654445849896487590837847339586337230153598064357623745012906896717200377976815539051635981826546101375770192770143965220356634039210881311299421449972998558401844272533634921231932625415812357214758575706887444370870919767561061720814597810593524730600236288016770024239990059158104574910299210936037124371165394703698233964054893169366331257553736556984414210343501398264078818649655685304897245970442274477299777525783972463501974697093995573120209030079205362244121252760573466667204483208534208927096388027274134012786789279907199430503214078375705207335225610286633331858804073693261525610276205240815276191321833083971970015709105006384726930988219526872373310175256897174357867794894559060600973333084323044482255524565849270047628207588275117063626205560205775277057593790106633626947171931708445473490656708096188683490093098586319313687481244313287122001141244767957597684667228195590095246400927947591729201837642154850087856824648494277588010518981398698988008129412376892398870904603238091539654477685945876138615414753899250126522318825792029057493809267572680389392961908424062979574923999577735231244006595019923780824625507147351756680175968968307449731286254395019363621007292286365462141778315790741248703943747601775768130955604238901463113613397821446927064266201203319193564953138086837131573402479381258149791565374021077044763925120346437718333050178468378329080375550715736404940818574973327079877862807648858293094988885666488792451681159365637050443264400688596210196971324224863419738118612640439834521253247451056124168949728318172574096810662230171830234862847200224338217965061475515184727212964205799944210825860109136132580088568783460687940849997894838118676521663932626415682074051807355351600574693320285093513243084443229888476015604980016528819177360192665266423627405489987829726195663521196259011739831060159720159237582883836086841261554632243428898255665429635052436843867346193398591468867577824972816519674637024519291226265157382671551515777656116083551744174470746869233015499486485122958332670255018481537415006515285287933136116464246705463149558862322545662046437444119852671928392886121816589193667975322062385663862321201327659960979964686019251169827883282806539280901834409438089496363220908834988205485462885909275477730068421027653262510458572862000276523646363377971264693917507560016182536642539509675812888192830952346069795144440852464980672315207597857708347388099188850183929942969022966850262112677655295234278301795595964321699247206055904976934546054827960635693428956499694599026222055570843554196673028560833215349079088379311235128791687194487593281718723312894751557295990217116905)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34535655966782998681646,162184396351985054653791871044833417265,285334240503047360043423794,92450684029690152978892828697199946878925029677144,372367600248352166950606939,264782796933714012697696348,3773381483992360453135567820893,3525793483219680904740856797279,284125610047548079492995169,105504938082,128152926073697919178840165,3723878398533872699523302987879,2436545287220325404174139562088,34093060229596624230507,3723878398533872666546276145260,30506893365324092436534244784478319,295011403236843491831715952,556420264433777,101210298483,305890702469599640033040501,309521759861241826231228534,309522350427382521453516920,4090301396164705704361229621369,110874171514,37783526084392492177532,25151356629110853625134670737610877,1029092311432568960873129787233581675452548,302264220284781517201021061,302264220284744117965887622,111410911367,6204260381255448411164493852175915078322948090354123708557,420059349457038,560817235499152,3837530919917459602,20528066682578326272843604669831324,2505867515406112694778504812710,4125668937894860967,2436545287220307378778097260712,295012141268731628753131689,19797929666753426852461062468540586,2505867516881636036898039404716,110876399789,305892030166734806952057011,295011402660312362194180276,111411239093,696979375635865440794415236072799187310776,111413270713,102822942906,309522350157115935939172542,103894128831,37634726994360536996033,14274132101703157327924381157029590517823740116,1713513347334207395030744602838,79197346008,28485069856414278293723,309522350535468912777795804,302259497341767517918271709,27599103485792448583910,2486010904538577139145221511414,86177913079,7058734151157772961433577119193338,10304078169458791172989369095231742,111950076159,102284433664,86177650946,2080007879580807646696615268203131519113477,302259940045597693493188871,302259054493789160862652680,20527789348948021463822173332347152,1361277029841975522937827631293876716837145,37634654943363300268317,367532487355760606463662397,49587172167257499638080,1005811286198826235658091190386978431651306111859300674,92450684029690152978843308677776892438670715296071,3763491271455589190032745699657,27009078087144321030490,3370353739270689369230269072238762862502956043931042248545632082991461,4467854538446903654,48213143994909846193155985090363632576231728165302578657007980,32322497081878637582701,691536856232068149970167837660586129234287,3060342538362460707106332809585,113023687026,101210691955,3179184781248341435960600041844,6130559910779473431075445322112508668633862565843417307522,81881700740,3441161381789243781,91874677397934038213443530282901546353797056518485852105116549221315044491087807054198053824631282101,27767679745029048784843234893691034136330582058768010442083451435960200787485007640786246624202297207859013312700603993299419,413766763774893176290791459855394831191265238927726805028470646485961259976342168821630433800982344296748209515174399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1278009006459726897567103446623168506163377677495681811838876452086529896159815170362131509009369718261893201223180320376533240636288911690887422112020073962347666751273556345135955855025680915583330633554530176950140331549993762915530459462816225336010917124472542649464568899298151627522818696552233040655257263977344700194401382346162706456053073118509784566972518142838318426903926849601722621195661626668949327051807766067420245567770366672775832664860327110999358215084176846521434705867811888906363105951435675346128333407539805758812961565776094623810612368931061425287315649591890366378190005105065377025902898999695860861590325019512217731939616560380097706642219853189730586322650148649698856963136781279827082573876573994615916339764247384648732114347089478404233341736258571223671028634763768483358882637358492815317189765547663423274319510622004416959672631974782727547704575964363007173463160685486473097334757099059157626625087776720993832776492163617745451452461850664172138950413636115367054974145586300374275605967473316749076877276153253340933066285030519220428756329361370563946252697619414989369118436295067288153771788431726659356949330119654208939637984618737218908634481692641045111508573584989015470325360853829715056386767530670455263322314168984116900903071760844535295943032620985571089461399579009551341370708200025633791030581165874709595873417719447343786966135116394500755475696316123671982073465214866522539799293470876199138591930816302641484878101022489146238033098479097414499509534187080294461023282875448272261281039153834797626358302656336961241721958628091562411337896343640601921216561352644383518145450724802344941397857747699618323602546637336995415787732452905182345549786873564187862756541667609836805732412639400841026631839701976026851387934157036719495510334745577961233532593172288761775020443202486103847564308848737221464061881038697504307592412455662614245265580557694034400837258460353137378296457772546746841784320981304499403583320424424811670802388948241975132270860668811721784437941217605534073607927300428298654139445581854829028983680636486074275415079462661650779721120793987725990681191618340297901309598962255259285771493634075580485132033650995159482720506368960277508024494097105292483918363486083541726952406423041830569858827985389025809808776678115003845474762633233963117402878976850091362130313297255859895693428284321424109473299065485831982354429391836092214060081149735635470646651699744502187773216300687633947045769728913909957364474252691425231136890422334463624929058920517124249167379681467111751515569092464662604174384958260085426149594234629769886439592408085754158443774390764610424738967427457060840092223444549073087524419407537624307859214131033080132074467423428395704088606238217066724101158794339092121200193699236490976823360609773533160373762736428046504477714383251906883383521403134492700889479646941349617851390751217360599690371778752826312577606209028506314025108064076335760611994856024201390451113055102782775399152687658072813254015891859942662175873855150539116937852817674341673)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3235529323365717930147897634416696579654069580048198451890047229795084,115168156429,3367303305168825683815955045135,36896965337597373913872,309522350535433726526888721,30507289554499599320766981722610452,3050435380791761079496077875990,560802744474392,4486097646648498969,3377247933536326666019334069019,309521317409637418506394396,2505892906980521346705449622302,3525793483219680904748104555301,3525939764424445895595655306022,3525928884092087371734522665767,3525934945249684307706268228392,30507289556917450959996240072022826,2535609513438380739717872163627,102286269228,302266581756288516842920750,302266581756145547311455024,302259202175839138057362226,30507289556926305397151620656798520,4630256836665088825,3297006606997461818,4558164054496123707,556420263910204,25962742190879372964783418978081597,30505982130228837687531035611110206,103895571263,538817878301504,1125518863953649527792207782608148443378821927966350148,115169991511,309521907741522755330186084,2535534551182082530048075471739,3260977809441561468,301050571450086498612485001,3235529323365717930147897634416697910180298037132027759024727207877563,4558164037853322172,525612465724349,222469064901398921115245503,4120175154270810457555168402369,525617834433474,4558128831200369604,769333371028366787382769221492895964626385926311713739,305885241440401392973814747,372358007887384040822152157,36306561434251078343649,114096774114,416350219666702524284495302233467871916157483854133310176505502718,236611995288145156260775444624662731775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 156859589833646710389503869630111569175638389573812270319987061120447867086495678721860592844952084204395646263870986680898124568232116624133940295205038587887680055912442601342820955056290530710326431586414499825631662049685283498083243854711709910485992748496846076295807107323749923339456723951775909950376401194907422763755706796542966833781755039019641277340910399132875833185856170908117318165557904854912816957044107100108641650935624484426021282831377528849478657674117473474755489508481141146576840805539862829490506512267154703986305796953825881579885981851565250375856309674809663694792536158352298769706571034808388057848007265754634953805332221649354732111948811820391074819943811053128470570514992524842277105650970659130715400348088700608767617301373883832491739752218525114034882664483268161294676706674513030664143748446176118301457354627664326535654154183446630139142262879954481874243486968369154694016715864031280479293408382740368053822555404431152268316686915964875824573879168953458976366465772181607350435378035357816274822549336566392424165875485735420788321079841797254635310222167906573825804787254100069085037124024509851793005216493911773287561430665182746270681503614692865114690841574619060220505268222940802472426331996212108156868001504441455146530375440936353699344540248137868365611507502076213506667546687616779928420097850462140587919911201369218549012794825368447342991017075402468005354484233536451559380593863147040854448858112842070313193768588766960071903292059981466447945814602327979531645121785998914019694447316207880548572911957533641090742434624370909208693496999902127400740524571610507769702332513488582887889189577429204207872134621762478551842204526488391624901987702394599647158583786542443594263220985571932502046607468714568899671201991699084792698228970475300524706180269967948301868423013636936589644126630541226787671587179445534966540314330175986457681984413337351007230643093082553069980180724165538586328610787123692656724113823225880592532249296099174792104416622806452487274197689473997713894460762671292724958366684480963440944959273512330184092894505992705418293378721725401837957387246903185475284169471168820982060005155415959991501900243412140367497116873436061533233323710502141015447442383642556972618520494086788261683138666427329572702089411112513823311521071244059901674402561313907047030702117702390581051701508381822097772947250764786464904399334093172214270039974374237002968954400097178538361678562072946149229228789525199988345707446724725746878186625848532165379699608587169314232524718646041622462862916567171486935108531248212618664106019332039000527536914267953729016539237704926456842877215020685452271764504567915003096401684460840511743718040702480323952221765471680709921191099959747566505015472816791904801351586659965664510126814162623225932748131153957774503045111252540762201970627231541200122110933717140292746207790417677127084068690512662065090005513560941)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [116242881550,36749283292020107582525,36749283289817326230590,394962075606166739520007035451256906696053415533191316885410585725,309513495017344054816709762,1399409255779554689429230941960204286827656,3477168186423909523,170156843362579415745483772752447839384,24341397401552581287024190825045170,2535534551182082530048612277430,27941504741131569033105297656557071922416913334523297994913631650156256519,225988962712649822295285877308207537417,3525793482629385094389398904074,348189674241891351000784139,37549328860267394590399367218078567819934581828231386174799687253257231636,302264220284761710151933205,2519892803774959588859204521004920589538513154981297022696031646173892380960628004,2535602256783815497629397982502,23124452805992144227799110521593133,4060585991253355815747913456942,556420263910703,112484326704,231612119494076378844029899738313110049048272906263747288382577217445577497932,766318296362252512344050342407452860357203584298130772,6964426073163739284338191649187106166113036669887982214488,249904681062567996982391918669844487513,15209767090494107580343505154443565971357867360,1377628526490403041720671450340206392810860,848835325664621,15603934663329514554494269879413210638001112235630568574225801575172532702962296069530,103778035609664949464435867131539497991435289238943,173312764198689175250155545159485772733782870182244998859705960738037288645918242741937254594668093257790805450553072192063839743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 142632068275319207256711270835218876467479467009740381561050640162204665866392340534200346210614686302469508642918066681101011730127694785935009667855600102402756863124063458093207074979090032335335067951465195056873180426944884290723100648524843110797801418959233773218844599396800512644893278681292305264594280722221587747463092808186529921253707532183793255896714562776125342877194230812953391760687485444542004857522211893414656471776070738557513196371673158098854093408689199536165422029393119232855722540539802914288869678730409595246941225149147196225821649514780134313348219567899875604806254676389708803726821187157738940917069141866005438542613389646251980537368718324359118490639930569124046517947573221834884724370112954089871097019400558405402452124679207286849695405027737515152363510355964265529149252753708180374144417543225225187062471293761875646981640526644361258926393536610795175431861188252532172140596477289280889417277470422361634013467890026693428049447310232441828458003434682607774247794533347728834450258389533540703022598777952396443036678227709630140789403420485312362106354227925088357922556522151270758366981026363070331283679889298218677433097387909690213363707855119039361761914317227359518115135246564512317380685248240183776664337609064575480256227826907065151126470657417461901942879433014935880669637838494139020636365296467994534180752936872735656048479440207086316157583090569711324967644374883301092047204919119943383618520245205440873004668899362932646571771734792277937788803249117216274240505905993264497899064982574843625617403505391034503532140267926460451655660156327087644079943357949470279516262716383271114849056002917667461270695555269544320365227683556979951878135115762192747542050586400794241630433491694384878585041212671873309506756428758131671620301337304730048814454630105426874138409009471554956134378411612672064056709374876525140528462367896820408013369803735244545441987749861581007084493646464190206176765516301280866927524354211826368775653744663276419400881997723033947605748864143524788200396756839892437860554103694810061569198356794154151319943071734948721464159613211510722513875911830388458586569820860789299316084066025459499431212370584336499015463978145985804616474107110158307895860001557618290854919355972117415915185254132304385237233697128382272925250957623352145561066716453487528486438884947358316044511080649649942413083716994861017222702554053087939374341045282047828212406465371305705393299701341405918420344169170708437790258279158144696780241820242489973863876561678993060979823422348665955770592729095451863244263066986110374874790519172889350316408335547020131083299478384464724825531009785638480306510795422296739625351334978286003620838985874996430674771606884913899868985161038972974275223681994860861115332299990683361507657478695272322007258196931141113437241764)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [18580678037877940945609069802298919,3477185772706831915,154205377107749691160969843295613263405,20771693258129254581605861172223536,309522349868650262688505393,309522347941096425349848626,309516889416123898327113277,26505456217011961725178184772964933425831243238717713071538350612969332612,4642578793283630015149732088058638616907486468199435711067011184249966940970363468114387017457970766462230527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 103088937238089330790874861329358594614899167900849376905524827115702432343392149023893492211703131416917317516013460778309261745555443621930384125383926219287284466795013847810925482215123611236595315645010468360446400570721638057452438368376993110353570937887353568945108641212867513989594367472722870986638812227842821333870944614191882744337069561156186880342931989442398429991179087661828715876386351114715383118927089129654443528907712244701027115749831379163587314234094550138830928566904459912038386573268076640018396369451621767458017156797358694365974996692757250829306484017426559184165096495436555465096637642087631609015846720733314019189882990549377615756756318814932244531447579339366700343686312041992367415217799139604695786898009872641634385706591077809998760605385830991530122201156138087206709586604357298149295710062207532421928021399325159535142427863588513314016893306409275456438895995837050372062516488550737137612038585922278593239710056171649298899922380414223334287237409844897663148560607200678409575899529357739544116186783377465035985814456898419837839200637485949712358174439049936998972489106147060001430436658500715131266235570757107686702760762385811542185976115414598819055428116161671670662052323373165795200667318269009152946714182241053839190841065943654188654851957686760790033132470703613865782286798774847571188402173891654601267054556665580849889512559632217543033976321541988109133641359296605397092318988748410388692791300608340978738964522236637490927963692275171900719752506255180024650793511405418096491183622914783955959868850226319741878826878242909016288524087310143842529269857991797690301029820822767503633564477892200138439952757664026321812008175672597589244649037719390771807429161540579410346557662792228904316740372709745041976718614132776474647303514754324365201210381287378609739347038545760702950897456049786661765125797955801078992899085123145572857794186595119461663730214227477845301698450750298560797857298351629329095607264683355813902206038498089607950154703969347145516334508529824742838467226453537851288879765967256516302885734008967203179158639319717272060418314388577006650430768828592285566484427320326233584261008409719065850752316555200243358481171611057391235926431469224635336437948606513945717354239876247682249724032500813598223693720606016814446348025377119906533342639045401605756328460878700163136165074700244501999859065068520758895582244459480321637319478253214787311340588885639720341067528454556378249140524934403914757146408458605038533339183515109517797608439947721056602378684572538188495799549881437042210313014183595213820986441761227491237354214525651681548364683720540094275248782158481727246963575287284800811530489221228669877160319241299802209134749613548186801428493594928657766071363264617709571837)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3235529323365717984030540133418570974832915422322163936512698338156560,556420262862865,3050362845242548135563302150162,36749229174024230871060,3464655950303772844314423706681989214160816835723923158201194372538430,309522350535433719812595787,20771713134087214172995318522617936,36306507316255201632339,297423793991242611088367700,23041728512204031320828364357771351,398071260979288,3819318589717717088,1778751056525949523460241888266764633507745134489306806924783444432332130764366050,383167002414207952024024022901933364040995227887247614,114094940501,1904765416472706610142351769536108556333426189535144844042217924181691630983750080,9220451037643498783299617717658836124924667159243569537483,3367343199720872966578720350668,33994388154503175721937485483614671,199404727513518746641388117970764833234,124345380631101721117287828444919590111339798790276987482486947763840551924828136188060159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 68547543729520934939472930310675303739066290771157887507072519613222675656483283571844185497637193292406745362860798934001645000305943582140216619840915056328420186402629807538446369249185363170536742132642459357691361362363517641605401901916280860092170794579188565222471573564972114044252659457247747254214735557358378688341858371603302737693096563419425007640612535842460765701593500263594516740155659515006690691612096627322609975295933885112529179066552258018304484055704059817299549110125951089606082680541806573772522071952397043645391089109871446094116232474116200726911487725072662650601526071592068957924459063867327966259319983194381700281688329205468605331454518672872899641586629126634876019274687238820647608883222287246723117954850170999646542854630271846865203443443026771072165095650893158581086986886380023546787793316035886923050702509260771838307806326599743253630396089901717195545291819400879418114673800894655696244010627767970055181271974601913543464386771732632132404378516107732135529968830019035005774692345030134371109786391998177624286396002606116738043928465870977365154922927119710600496038293951709336496684961513942907857733797488508589359183309337759988429829135243611974266374624804217474022876508287565315785924649580395478036956259640804231689344420511825135673978678600455128030674491520928907840743500059365010505861228221732995156180893709445770357791982840986445972082877878049805291443886117040811254370216755694913060890705512240266109965578446290568158329206871946948464630121612429812745742367732348414722995262288364267406454144920217931157006948378472311083434584061458391122534400183181917223619883111249802282174502666558968167363774941122347814105362736212912293162355332053342769126590390554252679329143007199961097493052241968250766089447788223231484644352331332615071223994390245712739286463656486974808802518146163499254041193754434881101262670549568991739809985464020199558993832422944856176331633622582124355935996223493578300027672479185650379875737530530182422413172821036048039836036661305275762160915856279302205341607524023149614171820357880852961704183126789290751760817459648010973991632482362241669127740153187739459419214301811810379833099499386373334891404993853214064176078145300191392233871511644755050807163880542011218345729453194635384345416029504863798469620620683816591368010818401114645463266322526875958155557035029683228415515654305724575534871390961737678673155534115057429081575979778226359269851248101672983309018175254392330167255271617667291096055836055645532148612641868196435714989370711228526525027749859293885941242601507509891289129177396124159759367453713400107545994410887182969415133318329187852519419058484507934106227446890542475513372111349964114561510520376940179208957740642463460714195966944146660500048005025788030258532343501472103949829794298492870665745603259279772026780270632)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [217132697329827815456208113209847962841481754688846721219582419536474666082925,27586543299884011492598830340907647,4558058453864948417,25151356648453666738968737533436673,309521760131561170316043019,217132697329814651419749543561510723088021295884806859332657350897567877210927,19473411068359431344913098601669426,110874043187,86177981236,421299188604365488196631416218274865566105507174894723262510834495,295012731618481804732932991,112484983680,3733781910583041524623105074049,696978715322273208258412699375977610355586,295012731618629172310713219,92451085639100388026001003948755041139039852471191,51629088962149312940576304290028170547758992788989569203184558,556420263912367,276875449492844469414929328,4060590826956706340654743364529,4642601200573780211702762048631782702568998568071025835222290916517285894997063143492567532663781465503474687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 630190602654241616429401098791975281519810645828109331884541917565809956901767145457195339048655203813310502137770454278767572118692320078772427327591297113232772996991371247954322113508030599379002322772157769413514463071110825168710209771682071530174165621050844012116923483262682879912218501371993994650538984925245299805817576475504272524556700039497088871671944978840432046071135297078318073994554800314039092293358506832999447119761385356974913317453976480480520886198592984284712815290984010875263359750530927811726900975080416496180046942285725890543112094527936536895051666058056098204130461463697413322313210257878109582699625387985581202538862506915903710102891775640667538208689167664453094631126404619180730031901169101838820150792417616283903978086504713619307262509483780245302179187628876862255904855329130225233063600909097252258155875579633707591439443840175336358100739528498962931262709102098322318035060036510508429933480521660323301301043459036401826743401191665448955449264703417718824749961714236923916692190637148660316929195062100899469514473886864421807096761531406155468300877298873792131345804542818144747181897059426743388915648213565738936702021974987791523499073843689020358327266857071134282585394217498032237987599666897563023578730981947996149555793147474879449102436860259818669871062141164769701181424525562086789590831089780679451892590533779328849804670913843112311836259831003811001793388435868938224113391178517269546032912027407771355008467239575122992672283556023582965963139735311765151723188529716209209224610795234966190132658639598163865085441174920437788493911375169258416528912717549541717284028149841130277193003001284907244202389599012980188605882672634153640016054386278127937494930203903086274451909329911214441498676326446032881596790134461249282155484722867043286748994244877008713025598634192910095316094754005198012512903484476447131706721212737903862228478717373218656709490890249436434208260645967469391945937794690751483867929943261317315235878749567435704222419867242935112636680559525446343630133260567616412443737263470878727156595168264540278491475159261194299657326261397405633083591002370249825566206250328869278268300985600319784045657460484610447917262000419610226826911405453590676265066295350036614568826041590621497888864988736810259873798566368456981162260458527220584071704617367054670432414677346638074552629859857931374582554888993742658377680416478557246304486039626693168093554154274435637490956728975813700077614884413108567046242354129088839257899902351394879720327125489389220137000009138401870689097342592504193782152442324175951398612615522727577060982319660677359640207453628854437924609362620195295671833122194228385365315978695821808885950808766660559166923592548800882613663962502256958341570681312715066336476872868195153117826678395390)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [279289906678977981116523589,4486097662754628678,308312833230977064569087047,308312833230972658197931080,302266581756268709793834097,302266286428096384206185586,2466234086612419232978899838067,93547211899800231961187169478857418157346771313792,36305462417371856413832,394962075606166746097478043630196652181457235086054839909924119700,3525954288801622707424866739350,62074088023433058618496044566237487956764561940082232173929653,2416681425749801515345052083394,2069045076066631457016824010853710035854539,3773381488715285452732582470863,2069087616879955783038728306013241714058451,12668217197626057896065488973365901043737961689,398071261111514,547623098328351,295005647258153567937766692,3367459260879236662264548959562,15165862542252026687679409875355437591960364372,57260711428554146194773,420058275718507,420058275816812,90985301768647535284892867667563469383886619420037,1257191388006559218411933111379531090692747629343155592,8311302440364575093185345474787095852539706692510976135082223115537734506535146292059868558960124,103777723116073368850456788578529868970815887123967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 142127123818728767568981951391979692125082988379510461438534320495512961129410666762890943735010606473815362154578394768597957504142333124321983505985715557676437257789775722284504339435845327824719205424363406985237310973591374676337201705088966347614151121387994605975862606614477633181577446013672229694403900507307633582477953572257511075743949200509704809953889083376156287303988587961786160373608522216550121401235493864165965584053370079144370293543620484414577136012967757173350414578352073204931762967587393546062072796779129547915654649754669624594829221651697923013188597898491711350862385512058112935598484521062290100444204219429394941341361766792631075630075442786828412547847950771786310262707424834909033960198236269575577993999798932415647377382351812949453657570867451439243970607912445738482306183148732535661001400654936499988336403653732173400011644592290621044019426676013124821809375521116107695760837318231241094554356061080571892645518543442794517366370512504485269266397798576952386604703504107466205810923645680889498346328454078046059682755453750307796853826327445316264246561081277826570759695657105432412158011009106618622179469322782527449556131762971609080780543110797565089778768321734169579695405120475319646478926679562145338064433607427565054835144965282226138128746743344203593634853768606958328419914680485966493629420736409619791067696211017481934934499905867147483519107263155244437538391256691712264238962967748138735095711625480103505109597546390651234273170327122748657005479862749081303303917150792082329193452614754400304759926324446780939443420295691697073465796608974677193838186585766806280798894723323317982776128873112931772965403410056423592187735613093669808655528400684810171074781573247188040041584017792892661597686165015067586848868257807045695097522897581127928417816286825881112911699174475689378038569367072804434803383269094820442678051519987842821135223025149806052978388267101888371051770316115855038057589165853973983007512502995490576487761651979331894234338960479322193366821757977586217320801763554988063973442254247140554775930267356506221363471128016928429341710262991882497427646912251885711987428356598984480504999523305517479755095095607528027655040879968417866742504333605928405451413207621527359584937177798535174190950148487485826357808948974982058814978520777183131814648390637008493297884969442897313858426249867093814631005644316558218052377232492941895373945655872826681190358640771272596031363585812806851558290167837409076289892069530082179984930452888228704193998216719982683159336727043322159064408889602370105706206161324339401804450400984409849128397267823648091956368200889107711903038309009647965363071261893076911556408619011589709129386864095874549754990386431995779943342897215028968904132065705844507948608093502879400613273653622230086449352028795910894674307029567925)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [394962075606166744635976406299293733977772402369771820253991577180,10385792149421420763507960182351457,4107661106390148717,309522350427347328756426374,424462761404039,20771099040865178006999031496320650,4558164052885710475,162184964378319173952458463128876820110,2505867513192053008590448141973,305894539626554149828208280,19797969280833650696543419292231323,2337458098938941842639884265116,19797761285142696344666353101842081,2535609513881102505116381750953,309522350427380325113800363,3060334074553449714211733907147,80427868042682279378929997840485328591,57997752392816078759634,3621327334833530580,3664450022650534826020229949142,25477212286176588612781986572216026,116242753243,309522350427345136446744285,29045579300823467150449069700458206,1393955435828610857809000506719036569822943,79795893108940175497635555,5355100884597965496199666123024100,28883300214535773545715035251451621,224373678353517141398951515938935924493600142614442673262783684717311246509957,295011993694757048844167047,538822172092296,8113419456593764877274853830436747,28042438110221288941453,264782796933714012695504782,28485141940380487198610,295012731618618168333969299,58588048203174784411541,229723652998956975299307415,37783526016220892440474,2535609512847130060672430942111,2337507669620128715681066264488,862029465200553,40379051259044779927277310146653529476595945188471842762532860,1862087915222719989070050633727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 200567322948183980843320712256514210687866293408100133864104589296401792685339506125224934726573263569166515932702063819550331995587984851619306455043429630248886420772657563699039297531498849070393415676781552357906940356828462854025950206939656103870041856751181077700143386014386103755145661296606022427525593423017115889486292007462530433188167675301509894212148434231260867522597286207417928530795669156089464249662858609378216611889212741770153798672119988920549674313864366568084596992492638187046428666478878316137556375198058575029381948895276984348720739637373489508306643611121065250391037047210158653934327945679398093005176416703337890771699119713985238865855735905580867155397220234426350462256614657652396006530083774465212846043279567068645787209479220164623077922144039038022458910669255633152060782992274747409772856596729245312351309281207248818753312142957325605565376407184655961695643117204799945889353887891395391601727714427656713953339741376549061397405921588821235305983807441242419142883943697726365265379576464433613582444592982282349067934790037779874855422532106101679808535824344622418133926428374051848385726365582275678083679039995930695188674970242957373965546492262692959302151719310868949034023370916813530352269645372784047065995298792765267893484081042873036596006241936427942560916280162272744688744276148921209995977305675733915172013951503902474112175146114864910716816260511531404062232108511465410175301480458648303854889786000861565621313723423022012098623833347848009108219680078631415295186781778682228399865021432317424318360494330121576791836220137572732605017017982394307246329280589596923857645745771513390558184340843063429768036797397148113938988850848126532265658723259437351100739187189160489858812260567086748670402021271122719173982372832569815228083728459499452285493671600114659150583062517470445714641341655702785972376453044821601297779277834745453529530502679458308911330908553787556946072942865627596291634492827230165717534743164992128542993033509558187901655143241636827284286901052089054809086711730542866201329049275948835753550176212140035986968713335760315167500068203391713609128847504721472998167239504854496777709760381693376602387016249356218307554905134827618604351244798922167472008724843586596032548715514487852318901471976106246138512719617777097164299398864906529094592215427759937843207916367254021516110392151018871077048491979626351823968256966936054068521644863230032844576709695119031935506456359120727665913530675587286703052796935989881176843739938845409851267296460372031479852798811495781751032586135777720796732833923438462910036279662543531580446692675492924833376438861794322875071993990763351256161573306827053752564619539420026222056296217813086200851592804536316718524759923410876861810643647416181238900522636489489700827682127663002008856956275013172902269113846891320207249204224072804197300492439358325361964535520474)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [24989840239634091834669517110913030,2535609505025602478228135159840,3723869935315031414004725884962,560818310424611,27389365033388322924676692145543631041470590571523966128800256357453572287,295005647204103766481152192,3733767402735228284338795325633,420060960073931,4558164052885711052,264782796933714012693473485,3369068582705440975,10054110690214818373734791190787273183625717249017768388834,1393964741722655566853817956724445484689635,101210368229,696978715322273226391857163640258417699048,20771406056040140319321290149996779,3723878398533908723922275444972,1393964742534417457558871813326037928650993,83493169407,20771406056040140319319091126741251,670714441967876,658865096222746400382963514737704817699078,2416732202847744537838707058952,4090355797825615492788354885902,70525616890716836489732219644941640524434829355284,295012731618618159744035093,111409932566,389273023883543,2535534551182082501458357332248,4161697735454435609,9087470332275108326302838331418908,74444962808275883649871419393074931998,2505892904766785827310379280675,309522350535418326652201256,27389365033388322924676698723014639220410173658989584138523399013343668616,112486951305,1128496302722282999616344992072211835615926430991821211,1882540576320165589954200203167885366122164775452559937927494563102756045379578304,1393961414839543386097941599314933655022019,2416744297419774144177620953540,33798272643169490905541,3733781919438559667069225150918,696981374102832885620882680437318565538250,577748047204001531152820900919652625445184910175513071,9318494858147334511624454126117834329485202790452313074170,204716771243065565530794877637966473725,13738282694739912407707498454561613640490592767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 44547526098822444693478381321672811509947461888971048558201043932598380484355033197565592556732121040759712673821918611389155708986156417619282521603004979561239318405273960874130236094913103108488868128409057825606717410466022173866492242007035845073731778161616574616473099932225693148598637530450169416295365615011924593952116799838625615524553902838595311409044167803008750076389920350342004633640188904560328525997042014664120413969903240060249904198938245349943055442542803644519843291704812484334090965825959477940199331030978236677780445594006260371819576579616607366335992516833645386177946919261354915571267604102726480567356807173353699347507308759947580621529143652620103531762271334143302717883830600037036890012846174462166178733827558121947166566034053449001722954373010060264218379594280781440197900502095445843148851887513471959867766021010350427870354959765519398105092629291153686380585245198636423595122950244370156775766202564694712211672639227663017198364304590571166563173040291644557701244181537368286591304003435232960319668131980861390317920534042699552875950199176907004945749654824899269584925975535758397705072925249771611878087073952993119032153675736145172118180126964965241571139746086193255481139611297963529142510507493928149840126681325911109493590842247881219689906882658871673598428076384014637370098671814023118369243023095354428158706604164839436439536940955000091531766416694099495783048235001662293340308165943214369592823925953426720764614472292029504275983732359518189469201325972880438039745824515354072659098195102301453297662269565297966093174363135106843896256969481262557438843599336654412032519005582816014889934180124472298409916550802878560654644110671989202388747891941566814396396826360439876797596325819473470055159371343528321223447060192625135054567458258545800620694811560216663856418298537884260332113472473349516391753469496282212594405486393125623442854642466876633553083322508277655123364050639912391376912570203180632930293838760069405607370998206390688089664767991287639020779138296888366757945133856728323402974711798658813606035545376675757642080086576436035421656638217668239225651592991163189258314973401941421002307506888959463708732939801991701907210667380690158349326418189996888142419471925991604915920365497205048495615461593326190095936060723521235866584471336058956482844179353752509792137076628337039442252531426082372683132044003123981110331384867790502564415519341238813943993462545618237882991493257441996955281073266918986498738641346805821682047260133414802064487510106931069112650661080323019761335869822418950691643731291227630165146717517270458126387734461502012045993242111296149350345629871509389496678024827669132735772169067205946929452153427898443618429250129691926292455760936780814806845606391597520819097996181003379916673484071347110124122075300345116139555389506727135576207054435907105539008104812157873784723490400)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37634835091749662829099,115708176940,3369068596664085038,2525699947904505646831986747958,152214456147527811946896760597333584439,9220199642193337467432902521703137416487958346230148147781,295010370093067964573854278,297430878405752606573144647,658865096222726593342039800743729032374858,27389365033388323807406111652189460376941495105826281991112272726085839493,31436801094388406168198,28485069869609223137927,3477185776999672456,3733767402735228284338795850377,309522645611279106643569291,3343428348802285513266197771672806523617015450625484146582062543645396,83086567294393786450803829394547682010,525611391986395,309522645611279106643831518,92083563232,20771693271428176142811176161127149,309522645737445869861219055,295005647204097173703240432,9087519874057114703353444750142193,170161711725191990689535561140085795577,309513052259448690256653100,11285532889008976099288180701719834992800901941,280497946928769688545798966,309522350427276938000345931,15361063998334619794906213473084462439691833970553344016081786558247800576262062123958,92449836182091555291432708168131555773008491260863,28042438072833595485120,27451980106500565478343,35126762484450406378441,231612119979401496596447479816553988443120008576988678682715037953305284094936,1030863555002508671774403331154983303467832828953705405392443829835035646906480214858980568063]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5618428029242038580850509408159305569519103761082216534964479680635185790256894168493177698348457623294567377719815235690981360059206961012993299553876861065365295210055890617971680775179747482303256658261479776369803862842605382077041374028952963180140862758160974838201748846530775696998541153217515788390915291198312592249290484558476714215496510757196510254671327625384991046455028167139283397096785156182657675314877431896926255579311141299771158303231056193601764232171494116270958658262192942296153103078019327889521789512864357561496078455105742883513254748479840085313170865280708066581053977917487105625574719011380476221152320747396283312855041020282276470931750261512962226086688201911066260890105619550713840333059531016062399970018036426090619315495085664660478128557373133337402271624398180692252954715976875850214808696745839096979988282542483262054257759383061072042717782329038771641580636536248119133694678892861517989133001062336779189351911693122997472596851043085266484670672089351231940059375682462964492731881138096383283957837243328058828760126705206723873838251637264623942902509471493827547246638637307029355908646779529469941857693211537718329195150468891523194870725423371330171706839238174531459747080968057912259127333056267442247728431691576303129718386068355434260997885074924228859130703184215297600382670963596962065110302374501783587514023307576887712016977278049677872793532751829282029565722492849889342499213297821357566873827498883439253450505371390516891608890681225764670685071236353741271696956198283849867641331599462608385556711395763404032641174788870335472096106139099587772815605813039375686638554470602332755409281890386942729608066203865490447303963105644838288671345713428053232964938352090529749647527391951215848453807637989801248138294840628380833951380029337568067309778774221749364283271095680616671056593311071162930961596142752580442946536351770321266722547148352621823886488743753954629163335527218489097507134486632928690574085358103665487195670340545826952176077271453820563370241658073150742853459430271527203135387309645296406184829145811343835924046278088550733658406889829354650587267460673631291266706303797837963549308874347641403518395282314970531317978287273132730056243840746786560138640125607771977008614782165540559946719609542337440863923257552073712310702956406560235147551321307983492496611486946519952206372205746625992760014194465088364874660179456443566959227039730411499075462407057985612774121264198753988684820463608407353014768958110807768134060789727665306084113378778477872622540353971946257470250932318181048015000790168109693572996810480266193693768112083319958715293151665486191420686537027978147478143407744387283473538475173777092982505520760781713228046373919818152802633322202096149026786653512660620452077414524560271192436346290519711333472012883752490848342070208061748059425506645762487744527343206011996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [113023495196,280497946928769681029606429,302266581576071948140883032,393668919438442,309522645683396065987636332,261155133526670056931208301,3410828215470162220519614797483753018406403091074912519086776326728900,20527660603183197319815554921049290,4558137662458637515,80425920792703791749186790071731006676,227305210901715207918890199,2535607094700252676099551636729,1065656853148608214963592684147428872439877643762117891,19797899933220088300375869208898828,295005647204097169408273683,51428270755451886003027539987558029142870893165397167076977953,37340191385194177604898,11419370059877689411143608228974113613646114086,421299992220602992512157717303072664634399343217544642624266775853,20771663547568311732479262788136260,112484789588,222465965343991384744144213,83492646266,642511599809138600658772494793726065519996,327633950487478956175994237,123317222723173012349070718,4090360634119189770460926127488,3410828215470162220519613905453945077181477429646181613152316087512536,15543226260447460521028044731133724803364138998900501682679848524842199870915539283449,37783490009406855523835,19001628873889489311090727790512160680264216063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21381851461695960429294731470125512313945384663872627932194102511125938092623218930307779367926739339016257336537268992312784448731618954121466581379342796011245329165867599155253364720627622097290061816372897502614300319428359476159693820928728900133988131253923175716294388643499224520763716809084704496665323627972821221285272931070427453430403540010006740588135890801880058602310857683650491688812009647375474365872522241911910489142747957550061739300363827575187559495215040756449100106488827335340766967982078886285829455236365225788800948838239734212015254963227579969692060731650052779852205398890113825603864786851856300325574567047448972180530356767276825348303681854377603241517294195390742809900728566448823026619417458063652255423151296098827403547735014373222084432845040456339770453144846873554500094971166014294331973872562167411855278813156193431399931967693258794560340391094893822248310785932896053993143105938844516908964180063501450056389368228795437085993787857664663513391537159348482907226179645897225962597010344450867381151664740366793370963453675502530030144180783615775113837542424590603398701311005963153209527052199137388615084120532666463466310777951259409748440548431523825924174109301011700727087220626532625461233847894374836459762767200836550964344103734985243259858482658431267694796767905586644580833899886921690396529228511095162447444461480876588531276061631543984090628019593284275607249351170431559692905836597037213118605381816765905179039559071897537926930753906369659030354747423001941838138135863278591816424606561269652329294261910685695600060870522071756146579344703456072044679541770156992266059025453044931173313027761193598287748849689355420892550731497294430042002780624902527009264471136332123843940330275999834301847774817381321525427070261380776257500758190108277101166669624368213616237102334509478923084566513824488296806397832754192339288837237663548888123391645538151545645631839475965968823475761568260622870603331590302407582285201636099422587075811736829606727546607276608353936872730290460861459756931297892585915034038403687293796666091817710442402539188190856307904840100112456685132543930664128677645017282244133961833083543827768915835845505652670996094360588223041100940632727663193319305310400583503450962461983698111373188167848878277728059049285597632023651048549479017245543806745438319146988009186287614447841421522498891067619157033997493391289144361267466149856915352378847610778370744904553206847659740399289695316511600520515259750934411777786636253299109843695127111502854371672450783322141911108848653864226978462188303710705678033211334720744075172372780788734783389415828742100845174027692149507317081854911946830691804141332143387473422079391998898026892046893133214726948021831698549108056782236848895592069518432980733338323115623885190270994549911505559222534223049879834558319092271122158081389503746912335752076816895119323679931981970817472)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [30019174585553181871258062949002836,93547390294838889475476933378521460007289694826081,3367459260879326734260854468194,20771693258129254581605860367642225,3724005335744968292979558854263,3410828215470162235486853288396981789036570878279549649866796559150759,309522645683396070820261545,297430878405752597983211182,2436553755013400604274502839984,416360866146260036684523121915782419744109808728633088644750421822,664309614093431890943251247624232226336594,3332778084201672553,309513495017344050518044534,29045609021056702000208238735568764,5397422868256738511929983410149545717218881470,1393964742534417457558871813334837511860159,2416735832134789414016915222465,766340952314003715326676479235416849947726372592791496,28162535939584654236479390224918556183181966676961727268201368639360643027,3050387024349290319090062864340,309513052259431098070609877,642510937061211531882984864650832961646555,83493564380,642530209001119204771914347996292895092702,51428221703621959067232910045147113413045136016379864882786294,4485992062123257848,24339961183164980600140794237693945,20771376345479197524226893251719164,3369068596666118142,3369042207581220863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3919030609863362395323404398064286761138319993647672459079334237423539668182981585276415454059742723819931972355306617938669935016982735728376987531219788344400798552764552290928249136064302665765404427238179221795615887489584482156267558283934785894269473859873567857663856789228632080872747144672208345838294405349347656028499558001053855557827151435579009346241012190763916542378732162422753740633917478755886882377034784621878165822561281876864903904886917645531411708293897831117492101611047391711813668463779505097010227344267888954612300261096814458823475985855522002892981754459461193443956335226078691623005243849536595816381718048158933877169895531283685848745538309710711535973245771847614936479295105108752266772884663097055614468149506166644322043332781449759396722565938320682471514776738053775896999812390792408757859632400368641859161228244707191656676670569493652173204696313595174790833376150935474470373444745520153068781632253210965345323004744339351058543697059035958821708771741966946495097888814932426554386452879867777422277643519402445893526213264320479285766673903986423583399119760910940265986913265671098090130909723870462408531291597986174957627110914344304000259502542030692765475068928950163400366622401306251804469855978855383233791807980439446437725364376952319793946401896082668908692300632605781213212868140098997383553411443366578564241810144796148742821682884288932469496955843866172255915720219284481549762662818669501228394136900249794911630804934108350102085897805542192514041331098568344201727294000047847059177807509314762758004228297598534385447997147102742249321005673062488862011204225009159036906622550305130253803712411751358325555519928412019683026045088833317702964832107207657079337813782188213849111962716262869420965358638952622668957907741924551311301121261503836689855572502597417838390568497166161542344857366883075378826135297090679774489825703301243860430089062564597920820586325762863444996252152830714478152357645547093365101011296089106784511707841389212645891706326615456042028312262514934207195056506376626124654793465559506382906602747374780145483309050326607984351620401343777458633724564817991900554998068324169862506664134343096271932299811814379775403113731406502093739200670916822886296583216239072096499516614115677554395840340747028587284076469581336429831239971206121870582695279130350346678410970068665561585471167967368235525288920822378821775023946330581325997841239587055487373278649442567194226070388367146903393768860946316177440949740405679678330943438833464108869638848331596082873521089760425459017853113650387430306666914035594499206272498496643022461670866320803112298707393139414588189557568005832989603137233181821747399612247006567263922190718538077202455013153941096595907594459243500014967980719898829825592107212109751353240626896677296797235420908)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170159115022168004117679893565305270355,4152248147607344788417231901997354823012958951669153250927379208908890,3525793483219680904741930709083,3410844679153983745586306828292337181442070506550123138269806259515569,4485992089235239090,27747505066844438047993996780548276,112487018679,537594519725092287843176282754515303589945703011479820056873874728304220579063276246093711890918012662017,3783298311641361334880150958339,2505833662087791323005716836612,2505833662087791463744010498309,696978715322273208257969869420820796485895,5527208694936770469071560785223541972266471511662215012645899076383109,20771693152939720019620463175709062,204911744929487152728627607679825224145906611224545469055052372756940738245481090163421620,3763492480381408776064148615606,2476106173970254769057214935482,36896965337597374443964,25962752021863695313050303571734974,30019174585550968207919423057211840,696976717179873870962226688604103273820610,30019174585551263409874401182167491,309521907741557939702280644,279289906697023172663095749,19960188889175517412317796097077704,110339469781,102285619670,90989494755246505886936043124493218087342237889009,2436545286334863663240039084532,552013627994613,34683968483316572762614,93181881091957907836548401858182792016517165887999]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 412812207927735124688508495252694917569081722417678879667175020292808393591379250818949064744200408987734949172387774436299003718986354574324901777390709314998783994108593117958385231944521709369657422245588119688527858321120584418566552337879172670761567219159552948877415740642216705356752385323034176822731566642321968964869774019988602227096327747339226669896075727620909802553607365638115648713724391189551561882655489223126194612522335886987671045938067929366877304349914249221671971936810647602973372048376082699423922510509943998183759881673657678668704742606688166696049136077941842247440348200783321163411382621561378554344069721421852882677365145724922695850861880626966992177429725443257532968131053358885699205188268647476182403740913952256021867407558154498828585411392720466498395449848902869297516509147916806287078547227408148466290432244132782822065254777787540870967545717878247031244856350325286336274669201478332724134950224879768480547655612216654483617838181061385364946997027311146471519231575693732408074356483158775592343554667920399881111986497133584440664648394070316854452960462251165260848850602207116600108081393196901737804186466667686678161949295172185467486228621967785109429856780469230937060709296542024486262866435116107506784995049833358402998639190358651857290916548827607414790235020746568565087449162230793725102573753327853790595027643920331099527286941547476130863122843516967214300150800896522519074368501958853204075703224625064621549245600757863197803676780889314527490911131542936044700301096799542309114428764144445038122264133396252536506131058601396036411391976027516824175737322438713845813184146189838699391785208137665101317778977080410289194601094683056137830280011471751078995459195421761533217331121793581037681066928140436576036791103976088199151933085151231092915111470939925489564828878257896230718486284135687770562250625853119959096287417936312776644615658765246318005456361147807875858969802191287429591552968195740997988535303693647608082868637720761946143485977541852585182979041538691950644171424391124634926459092640900274772643372539863812635517775360141462755907761762377519500218640648135679824803590528891151746663246688878775681232147229505958250283725108278340790136115026181179846995261532029883374849204517008270306378832226609251825017162272786371066450634178481604783940051423474692163333211207969162405493426018803181356763776083627380857361902376338644646943900465064745906916809025614444543654930027151731648477400863382584174518368651762884946019910521642079419939764415155448172490699527164422662605633838618561770636625990573514144145774987163364820351543146235703685590473906979374615217713715611337154643815895883729469128267286804273713357479623558691274344020869544010477952214976763448997801187678761412807642871183361583270482849759238744041007604593880915443850439694562473721849)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [551983294263809,25151356629111296455087628258947588,1355818551912822806475878920502706409452042,85745510430267882189115431594414912013,308312390509119294735069717,30830500685095894941917244101145110,3945494161643090505,409771013529982243941364207070008593835394601612665253803672384102,1388518229604536188026694657193358848569963,499230627410605,3945617310974358205,4995916884585644350339048391372116715280413445,225278304010210849306889471517161937079937787855638462051460796440014689841985,4569186845227325226850589528848501622065706738803456784898113819812999995045497878814434206223069244996629503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 797580605642248656786478172779783903926017455022834824209880116775889016098450234141958295539161435229338219803384435233282355680156733581296959349861832230003225602470094290896396897301237980680085774082603289864120723164490191274671646251796646762712532324446523733976522019031077949821643438250548194398804489659754539210446794227140394652748358033941263297031332949337940060005174864160061762491749503546790612344854657524613859778381189242708636417169824287597782885378144013612761391323892522638948187277007513258556479412248271381506438074995127428661790026133034784767753181588996673141338806581518573178704639296290489987978636167024338425036963069688370003313220748949222622897203303669090936940756721488402893712057628436685664426547058924740662478072430243445648772240803053197300415114794905841039698277809467716342609205296982076555308593796285881106442142068486645691059928029964387718828667576380007930092047232622744397741435693914773373823508278125511326654509629200051193743503911786315573214444685319805882939565828807267027226832090759246566146026631505294992212936305846921377173887084991359750744035172456614762620390170394262444227557637330522223406505524228406966378842694936039830498978678838160296736002682767414210844947325827747850172300725351732878074428671624522323600423671036179160413715878204114715601314585056178604977571949670110239226119305842340005329364641197101228444062768449116367026596520720628950861681254648353754122056176848616185585769083473587160660680299249769551495483684640050240417966658383720256290725716538404415253662497691403043844488984180954770825355941035399475655974162153247284009619015663186956764794628731252535685581444217360343215170141365020978294068662283490245810381985236520611783470233027632362400218652447616173764545904093052264253047602920014016968845558178337861742924732951642612087152213256162799909326358049661928643962130599910407784395497517049321173264992975223907837013735140978517950536115442083437625211621772552598974586044287290981281741590313076009102321943381531681261070482375557668567809523489013107344679608962414522245688496415926045937888452557533576089135729169660184374063670709243167170314130999942733871350448422407255298570085239939346109365126301793215634865551347615735800456599112785903249566642847657579676097683571381423613510702193468960565175989020936314738751339349779343800405858815027849551865224293323457020354970848110716809863331906984209036199591262580538323017688457737898794221778564311299425349324839986307546758406511359488621062163756085149235538579034782791183429284489176844328067753083269174670383466558397848409460572229420411224512268800800698833596079363037979866062349155708741250385570265378791647894686649416408192988679950621962705356107147541510122938000325209624043308902389758)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [302259202175828147773617236,20284687640629609219349619707819095,20609404308220521720150790431388817,37635916100801136440523,499230627411148,3356908321532768745823047541449046451788354970239799442159700823422159,628633566075210165462821740235907424727980269933561887413787112665,30830530401702795198825279295763681,3783433712218764044866278077666,3525799529029460675010841687268,27585315147302701476153288563504394,3801394362704344331,14814629054277710061359533460565558674607358649127368091487875191176306202676716025134,25962752021863695295038099790017839,149815069396956313493182174110342238733750488347958,26714002235161497482558,10053553918373387975802897573423152446746060687600329373047,1995245056755464430255517162898290289673012150602307919060806339933603,187008108418734833611047336595913920789373465552087103969640701673842032195077385330013618,2738454679148803507,206045106109583676890070266725567051190,372740574501286240434154214736700659621723809776217210745234381558075326674431]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9097902193919250526655581266258406914872087013551412119470179471981420615317620386442137503137638627138192322828392784359826035884336434675084903458993052805684283766526264871960014479983785541396051428765516459631463933831942154884225126277780084700406510464241536138518458346511406984745504129383651111709766444896934345288234921565788012582120287006263079238652579938775487868258958849089070474284798417436014690247943094402184280789962132176391044485198894429276534166186888009688039741474012888318749781742993320666244480784099745330982239094094203441329529461928751739738936758067764966014320825777405079191441625242242008397363425062227728014596952389729387300429762758344657069670523701298138792060499837096212646278244837222585707053918856887585633017607589018372771738174569690359864776557766884979083671090362574886795853391604761434089218974482259941950880682634554921813943682742894839583679270708765267860935004425739376476460189650067651333145609818931579424928958680966578415205874373251041506372703200742539330770037167419749498649524037982345084480067232741278533472345873014611411131150025865588763400642656605340270580297648776624754839331561736223825937475544837083573967731908794162029315266749402536836800412678225644513691523550358632293697860502284635972331667737629261774661479450157807777636672780037687001389192960950678365273104307219991406514751185180114840268009755197655830127512452359310616955480008344875980737084043863121299983324753134563935120201437485365989350666175793312242203993041357570925909136030645819237406240365514034265573711898606780086870860928536107034626366005307407686145594880974578441441504697672891404819812474412242119577571952136646079563555559056496660844528206866781686759566314068158483224641975337128342968198247946780695294121843885013709154732271267012366550193872376228623379053467466465777736371792658216849269581316532613373567186705997533654880976795789622677942353158036457741868181343131758713757450867681227323681845261338939771143689719993728799679575794179550148749433835740184577100689952904669538392787426038816520425322332100194215121503860466173145441939825995765398991056589701005305342166541425646931685473945750774093450640793792881101210566288825468042410210813114655006961001470142197226559229159158583033568568585661563920030048387621457875470563106334527502472087621671229005023278640310055468862971471818298467396298480536861226577283323433669348517221667055684878433269378395498670088975905122087703358720303314006451305725611847302610815062916562615628377681383966460784857411684574825379962821992515076788409692272893284363433893197216594655503924903841863421723868344198856585303553063689311791009134005090827837773261347300563360651058009755955157536716820402792088652747950382231017766891958413284227218272779008271331469822896)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [518363667048929737237269196553918363567882583678441727040972305971,3723878398533872666537954620980,168167139366728704788685384805870548538,170161711636103830518822083472770479675,19148615211296058764698471191426622,37783490022612003599935,309522645683371896060458560,2535534551182082391479542330967,20771693282295668162101327223240312,1017766367496549187474143863100638575840092488301721430,2535607095585696356448942536540,295010370147111160102139741,51227354421136570481338414816278701360418477093797250844243810,170160656782407118145964350968360613733,20771663547568311732479262788466554,28272963879486391746241999732253902032002447857226684068652374144842643400,608888114430552852539082232822666753055093869206523228937627023339,4486062439456847853,301054553586581523403552750,1677077010678140386843460049427343667542001,2535607095439167483092854421491,309521760131495187533477877,45278907324482369649815565806917519541310211650196913054073852391955806203,10102955990232848192805176396989608261858955571203962484735]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 20967831436727584498829596472361036598973228947787246932221693082510536966408181784841197307858469237367572636887218852600413307307935177992276285849047562507119583114689128403879029436180300013746356812018407518702878839453030830857444840444238992122144139899775835695591538265811561527783625225455489371579259150295710064987871853486186674682547620820567202214987578509467396603782358614684598369300620149647372387158271237708135872366655520429546470612824820409564348175453861700204073824161839477157451198791404532148781725357828524106516756096594688350383723592341638781651642819409714997599346615179707116096340645288150803671151329106336310207878079150704997852936336379623816261701309695369591646217143584659868110805941910702099762381849918608209096025337658675221353718890281413889474052167759269253298239039430953082938721570285249580636821815562025578070373827818070672885749970070290577593159850149350940313041455916886640957628344284270717094469772099568881449560949373408294352110826108448635996167633018104055966380753172151027642552900057045036461988045691508379872582946764411614341728979639537149022541643449738905674152705230272296544028315286662345725921902472344890487447738938906345288739838411533412054015079931049081235150017670021216345606554371744344296345143945287251347129758651382835437570980741602760988617795660910178535740774343626445273407836519149644868460575810346730438171912773825317628864909932183781681728491738546826675914440784315075236352420393132429524223644628717362530511210585488844808786525177828329837973440798077252260130764377360880357151357439390452953628014465704462259366348410674832718566730461469643817152714546551547145801300510113573308528975890294292362020168180703344549189951614653196903240566036323791762544021754686593493619928893611819038090519020998261336069501928752404354082522352360421942168874782217793462960760653981314802985829068596245872923047885639043571841719481650874949677328022462838474398199354068898836777654268754564260712443544804034537555497091089223514938306326486608458685376945445124633930688199121267898448252181464372219905066803567734211911702809589794647354530548160174136774447911346523245384069991294096766796441707298202286880820749398119188937926628301187490275546177880116856860776592133791064307293946647083335829712307869540089204210954529142062530153433614709901768971804185743728371370279323569295206522350675117506659425714567494377821673861501995671566843786469544840961276208200421162734474394494820853569661211933809075801551906504726286076534330689033292813870075992721544597582284728885173718928894739565357259335171405390493634406973052208605347649953712088755701071797963022985214821886360502699245133472484030653982675494644052708483192839773190084984040763819147944249348098442887055091425669195168372604038397987204383296)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36749823435862002284696,309521760131561170315000008,25151445780136495340391726604138699,547623095974093,421299992196059103999167676724040712948670381776942492750128789765,1838069173072012422340210916687401419247939049878120785630395202380605543506950412,10385792154261699374935314304481555,618759132439781916710779273487705216157492600479742341803054709021,370924477154327919152535599135873159076432002055764595608511177684379471132964,231612120114239083768313849426615383030938579795403041789537851930943209519562,538830815649816650001628061178176052193616780357220826,17039762109633961812754882648435571062482614747,1875129882609422197506225597409289855418479060080648967284702550089250033793677823]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6568925305978863331472785757261468499620526139473696793650939045767845181595930774854869879229607583591457102344477496102775849683147102250312172838827895885866489016449186648426394791642747885133601460802814787286536604762382785871104047292281279266165808824925450693300910805025046242779108247735153574140680883848376355823540396453377619320889826906155965057022170184430275819265849155101447736775013537204790312903064269860443877688394584623653093479737281160174751859333827340526469069035706180510655402537983149417522036578509885366731466965404170297749929913529820880597611636786146294620499973550068230145865529778370759188706039204830356769787495187557086081014243738064725330126104465052646721439200911347253461608847858763612990953494461548465350337176499483102693595005585156484444579525484603527343513012835200114440642471617932628254324397329609430393761460126834781191130094319637150209571260911327941803336520589389571659791166155338647211008295553847289583866696972449615076892817230156962116164937111075772230969786380971837069051771753146513343466071720039123266570968185464443315415895240011653118224355159387959385092784308291268769912500420017069575525657234304720724001025860250312980502429557902882749746012006851105623576910847422331222351104805368100130686044564406877183912800040796024074768457643507672087303247253157368349038869826337168216509643180223321072423990172623354622373157686377343357411865183617993646894272881942127527454132036968930203261040746760144831108163833120672382850610864058468621625668671276863606573699179035146555838618618163975925065395704041433823319496922937721776454132477522787848987494855207605743035920995416250498974880302811432634342283207425009901876544944073482612576789101988904931310656687082505047935651680862097835189649471671977953217812426721416022469996553624802780180301597559927086356161131223942093781822905940828818294587491848252066781640939253250975952685865299384515184754525330581730400596209660997151711182376670169907860964356843115265504911910563522018761164388934530085767139066606155207547284286947566247775317585395282186715203548636429116173501520392792132882637938560495853509322657033347173176621217174475242736447824409462164235716889236257553434303075981328824467721765993892340983415295048888995170786038591593444838785825816679999332842526026641986036729895140332053134449003542216468631819317088576239797839568314049582135965007847494349340149176527092497188036945039392901318495507344104624629013873413772106518058771902604247410469668482649605829179331780775710041460219690718729214353327984308076536490562755425553967055327649051303897352934575913768523965880122623951368065215956973890095291044776715024186847844650064895072066056406440902807985109792225393860697306207660675564)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [228897690748220483094021679371251203054013557138751094639245790647154019056129,1377620544631314404354297864162666549131782,112547045433564620571069147237368486332961070692975,279289906678977982727240304,2416744297272200191594118560634,4305958076245031867,28272963881132700655311749197584863821892875136467520506047831865841073117,231612120114232494518789781703959212872510296642674996319435252996965531565025,28272963881131896720410975279216879899909208301472267584454247325608360944,1670495338552029056448938123655222866756894553157301813406494406299468364664844372653353384956,297429845279943103610338303]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 686882524008624876616838829237361769435406883789641274927916749384452443891008806033133989390653731058299826168829290403126755615038126291302895646873068144925144586420444673725756746049878776548032961683980181535851971409240184648574671344763860822781239069001849640769982940899116854261551129445064887280595391042948251287720656696880168025993669179211502731706630282521678874340630405629981381122845341805342788525358725207978156042662782071887505927494119116753752569939277417178926116589101796569067478892564696994064148455069351622484219136261777014302049377102150225618455426523649963318926339360146290610352898344718184554661942819256961436790866275970038476355317617739393808945862833099080222976096246150899961595390932145611153752223360191417009674114417616269889193774195174795672062696618774276537821144652923921657004750034130971252713918645179441385800294007831227799519433725750196852002705148141323811349059429617825976338027800776336674699435608215901338246361553970141770230846367468229072311866059163684973356396705205809544516015298403172861780684986822115598402909517181493494079720858715786364615032366620846596627550350243919241640410472630325713916922615495086048775599546492750932683734224663285305505375241706695248774474906854340571491260356363962902992121719783960494549854549430604642208872254824611307141998718086670043108611224796447053514420484742216115668205257509792231806195873133662094920358410269657638844662347060422339401359573300897549325957023806955147990232491502028299685278945559306559442654247602497098411901127885978516337760944164675231061547248175451712973067120776487340831418553995084766159568478918192724589265177605202774290630858501698917328520489251419344787785140350447832489974640980214909968049039168576949866127271312595529549380607997386986392942374196469597747559041601617588542805770893236722282274040028728812129967985717866332548095286973751312357618435890148002589397295645024523137548258636412731472487528976443708773463796071694977846325808733814333553819286352622337059530556359989674392842625876366167216318892230691022037059851660545723856687845802629794942222665852901546233192993244989786769493453049033085565933488625837296948407108050795858617338954931215166116490176739528815135631345955091932625962012158620079608524226597766842324389495714683934828526994065206702424827264573949946290397764679441253767950577625350335583622770203099248287608420264813893299331138616927718691985213439211135444428858117859784093173019860054970083927867533362894155827855808948771323141136738854093957046773414661406096886309461877204457511624208802834215224996671083978610538754504578689409366007929805778874969785668242162280987170972970188598456061830536970262071279368301179542712245653359802801195517)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3477185772704250986,110875098444,3723869935610143290387059752318,51428221676668944265781160077821346685733752468020099948658089,228896806839349813519223115338013944953503116985210177922100232545772162170297,1377625205692241549629944032343974174604730,1875122644388692664150743679446132146523060253576777689467731490472600245818539499,228896807176354084979338828058485527452047800020922006282958123588765831052789,3410828215470162235485757028364497133244143620754143217755869074603514,302266581756215933235707387,1875129882609314357719556994847130091266794883618757202756596491162694682994982399]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1530957869909651281286839344892409906454353185294501161272999854251812660160420141741763528441759520244399906704651949592118297389533190362032590345971023354781372706099021911689801477275641936022240030526841004493762266515228900089008041551945098202924134668798523171088237687960198472610317052094761920849463921363768855049309856007128410021208869654094997923640793983719054173656032035438561485114928104025803712093784467552006206686037076001001621868003080547693602706144899568621961755450275966040761727297835525382988974397951284819609026385514678746849189429390566958761079025441243302678765521634943708444258962182896410364708487800463507942451116644365914795219371744256394027844633171858359913973208494434032671606774724283036963087063817850778806697880784915365229149023486113000183825225369659912419203934517242352520592175032681708961984932899499284312244894593536521321973872427615093748458395720660019260368369057909555306382962757187075508928743401159970130010726080963600624366566768089744830627312057289206273227709905706121312310118140070437001900272720287636169685138180114831660228521759143203397239668470409568066678580252982038077840963009363738164185841716232945169119346353534518067555856347021503510663065516115194795136806584554074636529519889157112482918327966551511173305719786644607497534390368325271576583120766573402404917269052088800719837475501007507467434199602901824178120382518261051085783403535548649567975569979166047844731386650377420599509535399457587493323627262777703236755814589403997279876382742911355060558267471321826983147603643858039706659021949019541608980510762951979951859368213457044784286833593801298243695775498914496690747917175110445391092039132147596163212931782916715454572197702656222192782110531533163905475145911340016522850236874475437587254948093933239850703285913604991592449963873041669688599036818450918511235951311366353836157192596751682276260309917090930445700350971750768328867881735409519224419498809515056361110779256541227767519165197969902647357947094535754237870970896206865287159968120418916001218652507479509764504233971776665134045322437023310664001243452172689549591159809252954189610353305785224560876906485922822779547151667418221371774730436377039938708059202505691993882202928199502892949336431544467160416511169044620936586746350648873344884896499037972344721858790455315304190067890398796023375627179536058683489669072320841725781138162771591507074203446606570439524141831851604050813107123900648718634046257700072781039022975657987389636357427681833560631933954294392573942637051830121107534352537103184030966482664300800403254032564473990284246989747532481261251396052892017072994485038838041731922817997020859604250823044955757169597455592365422208389938190713562757514707270969067517)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [228896807176354084979338828057389178047810271481191414232082218440596971765249,2297539424146706834352278613439030501465520577610987459674152648274598525259398683,24892772368365378431509254119295378203671347971982242624282928038947974167574627663477,156178317712698134247873248990434584774710122420058000602901488485429687675453125696437911,416360866759267237247220161050371289386724353716245031940124491426,3410828220491917207529229343612937869581863793689918996091204931600108,24989077562165530448401335712136942,27941504741131569033108290446534850941330146110570564797563809988866916093,345607878888910797693863985713505558142417020720801545017990354578184994537227,228896806839349813519272262953300302689466352044568243797186850525152013107005,228896806839349813519272262953300302689466352044568243797186904568347541553097,8444801639061632709673852309686028656761536561597258204179146319792482659986719557410772870938613,1882545099448948018235737932219493644808840029137957671903248659473339927818584063]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 21992863579764526637924066181808421792655497690703458662203257280904928739304485247638816886420021203750208568239733695894991073772558920859205486571729776093068092913599961735321718846462584159356986330238146863695237931153324723505596071231533669759557844639089420197658556972930572009467797413599351280112859320764361636235865995160100815793389891092336700624293177884155222096024875585936378341234009726178236749521800935319928317971567155342939535604398616653276135573585334987941275113175742452532457462378211678455095398086019455901905477206935067802076621578447443132908175374580299015039738648520065219616113379500133376452910631295363618636689486702586632762109397647649880112975123863922165443464308041589338149842469199829170472841376598444424024260946084048128149277883554906692687129166916848270019048097691907244334740832979677283026851588609826199643719167169732338144228303234579891101567576051270333190877337412067320580746470688596483785170947807395863234168757397377846713444512236361859743345513932536734505436007551656039303936970214628525317247206256517927688746693788297287545236264948070188286058578237862889926894271838145555686978777817286640194018394647829024161742866830412126764790025061012859894197764821473264418941118920836233127483363791093272104327227382097997931216254865796903132706163986458229604625475827052849625056166581090319796313504269615385977801033944062039036051473633947180065605802257835201736071171123519812101831956524893153479904635676579164232670163004080226456678816806464155371474868098845340886405599114143001091650201063058319784982586422760926654718847612918131023428528025889248411596550357936333570321602313411657289600131381045957130029223800022541742636141575628705689575122210935934523257381419391858736340897397742193895493128401432850977148033354007145647740002773838453481742743988349010107080112388558743023830005891407769314478402650526362510617948311667601369871056062065975807977738387380041204814341577466110228551161841361209653573610967655330785977075061060433314505018031437461676167117450659255493201322100133771142766328782665809821524182083956196615109094735522389015386759386133790662925337351690761907273109486312267980534461985313553441754469934777633125174985273141097710252432264538306773050059041284968326621983349587628907261896252912472829968155347725174889832769110146834520053416505213112540079253645439581665102046335746153590706529080817266262123030815077479434897228684155353621159107854006913811460582508679348755872309640020628499736306220637220535719182506057284131417410548463244383150086655177803507238127462912799359378105329568826861153574225304073018177007339165021667992080118438873173949142553075859680095309347924494310759769665255451853654505418293730164928547180)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [232516745042856235302509160225630356179084995415873179580292238028412348743829,3138931042638356453982201214102928263985545641731453534373,27941504741131569033108302139484809567277470852863831079089896801633747125,3410828215470162235486852217961196972146604614702521324916499473678618,3410828220491917207529229343612937869581863793689918996091204931600853,10883939814322113406126487158761505081680085466,228896806839349813519223103350045605004572442914805404168405255946566636585453,1875122642511417657823710329272863865477267414357070906243903003023357433397297648,575683578688295404017232655232612260303633449233527080158192189938317545413991852996200124473700386783743]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 62963744683186929123303924009877835194034706602539360262959530091784505793455773111672688928994544101539940870888138031056130318269596916032039049439598694189915141704377845197147090864432336877223690379811736376217657646418354808604107411420507128297420152903500870887119140202156897116436049080963431196176327784011896931151316258337373915577399631711941192584315268839027238126142245146279310430127519981006171224795750482674271828700391888867220107118533175196879856107060438134925492949750751615321855386078779207141533064182005801004079827852957725257206811891124463666075816121914122680515690692477716304921729475025883000302261442856833135213072340645080292667242362564030842933435789318404559685332878570352037859584984534210113104663430186768547579497259015463725181132132486099527426773407098683526179233033547958358988084696343757770251592153495602616658979621547520422849556331944907951919033894833832702973574132897768225967153674777583014956568986385420446505585966878834089454239906296414107910037051423485338327381974239790378648043284918809353884400027078579702044188811206765049606694284332181628373420171150182315896751408866329423853464778647713615925204262126408037615567428384870842464797164690116980669376712529655859760120070723413726189730317420218340253615967847574053458807878887397873540139596153281390783771241542534225195434486142895546428166474285805225479025560643919528797747040808900498917777809386114382611806934916779406270320387172467230314667084339325571028631952679898753349408730947732120066953833186642575076105078402942385479752752229342407218852412099210718246537547702547224690952370181988946199592741756311964093321628578329897130031352948087493971885220967770352140476487851053437934684286910345593405142728770936821885638701897679688685172462949446065588314410838836566750676573474549422798517965059610927510215808763497664796371479955396850546483131303619364535761129952848642710920110526371462146990283072518522882256414161136764703987960466143426269462755027176424276427681531621817942054362431657175908557748261383150099364848599883456137476105637642659225122013778725233680304213796724293703370610136022761768219850779246453574750351018097159770217860010594368164336672238313351276085990721271299427476247288392951213620954067111385958700607729818413350956428111150296493822930190846483376702392770562279221378548013141929336202839662951404714531586718000751988163885436958956284299326419965607205685479660759725870538337627329446103266767160020155337051922348966828064725141447800165557251840599506017098014668725847943281228928619104462989696968677062246221372182266451912727712367156327770751339740522497986951887005600477562070734842993555059515402172202247163716467202398056996079194612620680)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [416360866146260038511578574525711892428378272818930221161915531965,149815069396950325314560877586387542300908100076223,255111390304730586752533282,730410298285214295652198350351061159215346077645849516,15603934663329514554494269879486806351327432829439676275113961908270977971402727932927]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 165739649734827464330135491776249417971478911866918422456069942881120428980677380776629771754316147187379517514247559369334430418381600878691975477019578639543220968662843946464559890973701917675812961259931522025967971572753617879820890037797545171827178970415253025406869639957043629535856805030163966464673818963939797569676071102487832457078603752162593708337758748611471870949824996664541997270212849542179689421630301106006919643641492997779792313230619873637380888984140070122882069924067586208270208824501751507488345897915852379370992668008724069196409841052164581114071487006102846857512927974878299285497636919147990534728020566666270486067701854154572516692532031057732494898027639394578623723483464585784854868971580069498421668650693641568775405638504966393971068980669339264649110088792956135775824619287505866441651913905337489960105556746609936870225928391708912709152808644180462061057590940919243359618431529721967312854091914469028623514490743451022318328033321212582703999246382218309435392301169004260707049127592222384991619827770829144867589819345516326390839361155827402908399578251232870190169837918773155134049629880429522366759077355422138754742635346973245865542195430358429881446222047563322363111780024476576196982524849554130221777929568875146508119139819958039596415172554661050302193968204500273214888938505736541892020324811393485135645823883485415162780889446317934471824682742732204155614729717749178533142431573900104212726389341248101524461245566714151263381687714997962498882769845378024936710934838779139382542503421611822930203921153597245328924648136042272529195316868806625699678417314209984974206692351565265267242370232427527058271164396218560616901555125869110301135319485288004761415785737835372493210393455020010752953471844445606773824448548279362545144120372087332145934511449330709441045661755554496680573283690087198760523313745764154585123940459946102189986735449529552535589393291790135647610735886913125482418742146564119412540620124523928634547280916555552899645452238457858908376214935717108954377992633137876379668495825247732874346408980661161403031031915273080411177403322093840255718309732590053609704491054643390464191751982890337272890462330957503798936605673087442894679888839703149116996452742183431110003042202565369137976587363370346402085538740360674895295920466629365550358544700988891745227885785945066491339757764955516026987552651533782245793970718938740938250766145699150049520467141474128788377031843024515526365187020067922680590939736723891814389335447979315918433958933153250103120319615020886204713581231485686716270090575605000941389360116042107815078725201916950279297983644878914782609796182871803273193490016283302962144552053289060050407241403210208337593560)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [50825301043244633607152622830742773950518616058436127298601994,295012288680559031232381979,156865455810944566955363599172684891318,20284519308590003088732653324485964,50825301043244633607266985621114224700805653750529218879341983,50825301043244633607179873335182464454159029851026686217209327,50825423750642592078679054424773935470212423146743913134343667,12583329498021259935568764820451605913103585682514067190282620373766016240501921665570246876775935]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1232444275454682198586003198292502945506090995432424920949803937863273734370650472067914324404620852406284737426822570246761294092316449205876254981414994296730664779038461126211952844120805673540806303876982677165840459573657042224869499653011805933062434535588384807190231030329674208418942011353190420719660748071175053772279831901929796449608761784279195420647754905395652527273811006714710278492050802159636944603109494931824158187971660414662567471293781061315943944532667368221903832111029901645977571339819983326152635190801071334657107934397916251661893644763983718756737151762390058990562517785853541193710473036022392433998119752779093309930705107949046530041567760406817541636306777664074240747706118654825885819489119922499090234464143041823325013123164488734070965875922934230586618488204356224191304207071394625339697835621729594855329706837271061430757608561083194709916212229836264087203875687600445210319710395674808703627707360236731928866768468212360522827709163529350645448331862072587429784625139373316753635058432028394482207127753797233785690193607020037260390482792698419890606108997299365460013830008028636062655778885019850274891359926319826587327123498023712808093223632535686183484011038867311497604689814837274056172244163123586664936569261545092284526078262208347221952447032184064203244214638780220637571538675982605604790177462101281952535524119472448501422673996756171893257447878141328773514501305480319121441224041472980263242822487039933244572417965319045092447113562979518432502025623083265005871839098014713619372577707559927316851753490571427925303162082632049452036841824127632960424396762930461150878074767444424835219077342129023346597913462223994025464843217511923810814103128725315480565771972257672877821867976185176682359015456605959584398922165858343784721571580145914294877027672995894533946202062551289899385365409927381734748625435182907878772901004283915391257590952773131335561906554043959803194645910600092105977226597921230896523733314264862896366374167285610259999664537583359636359184069280376979822903236710877603204767200140917759335969141318885746315161736214333740532432988850747606292220759032516213205669035811235170195028183838015770482239400956759046014819151335323726355861304236171714969966719360372019732442701897001991231201396831709897268458997144640425750127959472254556683723982890767638663050964877028851583813231392848935262977217858470249013752515736969630920693862254013139027594003384499709412076753179894337292920495105177091483124397021482243045291470269808186206182831932651394252592801934962463996961732186208715994044380472067282464041033790124234967499087334155716512901832850095371948530326897985366038430876211627180942740726413403055773007678355144229381810792346350551262305752766242319800877564)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6204260381255448438373122904143405023256666970729219016225,24989077512599129068293972283934242,3070215826380587320551079724580,416362273099775179055884691901573278486685306337620149789608822311,36750111991717219190313,24989166711986083212767897655887403,149809359850769553449064513888152433492411775141425,24177870319380635522144524471191090,102285100595,696981374102832883203326639481998398866998,139213740610850934896288347365232899535729847387713,85080734143412212908225375046047024707,270832001112411450280691270,3981659311526528583,4414013677215827528,3981454773641168459,4269898481625089612,4630221644776752717,538793986901583,223669134248026608568682068,228505427822291087000520281,228505427822304283287537246,223669134248026611790431843,228496573277049315358852712,1465872139951891921869831161457,551988126631538,3404994012746761845,393640733722230,3404862071351428729,551988125058682,302259497341730101502035580,420030623598205,3404994012746499710,302259202013680962824390271,393664624674432,4630186451814729345,4630221636186818178,4630252422512395907,228505427714204695943628424,3675247370293921418,309521907705524744099874443,309521907705489559727785612,309521168826841096689239694,309521317409670403855238799,37782823437078512813712,309521317409705596817262225,309521317409637418506405522,37783111678449780803219,309521317409705588227327636,309521316328595364502587031,309521907309106805178386073,24647768764693959984796,223660869926533203548227233,230928150518874904297457317,261155133346521670568658598,261155133526670053709989543,393664624477864,295005647204031198442178217,464033369704106,2792555049549383339,538793986377389,538787543926446,309521022117447701052933809,309521907705524752689809074,302267467199971058545215155,2416681425306701300229326784182,499230627219127,499206736463545,499205662721723,499206736529085,499222037481150,295005647095979992025810623,265995560072432523821074112,295010370038993982719674049,295009779743183624014022338,297431763849446150641567427,302264220284761723036845764,302264220104600132871079621,4017696893364422342,2864630235773355720,2900667821904905930,2864621430015542988,4017560546137949902,35420937519715296003793,24647768764706844886740,230928298092827493973870297,35420937519720664712924,35422054412444897625823,25238064575053739509474,24647768764706845345509,4305962458183714534,3080695257157224167,3080809606366512872,3080809619251414763,3080809619251873517,3080829409655310063,3080820614368151281,3080820614367692531,4305887691393025780,3585291941550212856,2436495720376169349639012370170,302259497341747719458080507,302259497161586142177216252,309521907597407567254341373,4629977527157016319,4629977526081439488,543192570939137,551988664092419,551988663502597,551988662978311,37783435950801519593225,309521907741557948292220682,420047266596620,543192570349326,543192568776463,420047266465553,420047266793235,309521317301597208548689684,302267762383909433500452629,199496669594856060234286872,199496669594856058086803227,3675247393647806236,3621327343691908893,3621327360334907166,3621327334833538848,3981646117386995489,295012731618479604097107747,295012731510465797989484324,295012731618552189046376229,3008628865952401192,3008752011254712107,3008763006370989869,3008752024140072752,3008752024139614002,3008763034288736052,3008763019256350518,4305953661016819511,4197722133886158648,4197744124655585081,3188915817355167546,261155133526665655663478587,285334240503047353600984892,290177175409486956194088767,229723652944902799149254464,309513052187373504032687937,309513052259448694551627586,280497946928765282983102275,30506893262559936794384230951700293,4305788717898090311,4305718349153912650,4305788723266930509,4305788723266799440,4630226043360200529,212689866983696452170703740038838634323,27747218096864454395732,297423793991231611942422357,297422908439403290253018966,295005056800169633320159063,15741011936716975845384022949906265,37044485240390422316890,2436488465935591700976024438621,297423793991231607647455070,28042366006442390669151,222468326815498380091082592,551988126107490,551978998253412,229723652836627264711313254,267190906926366589356525415,464018068883305,295010370147080373776566122,4630116075552393067,3332804472480745325,2535604668584400202544489121647,3332804476238841714,3188895999033886581,3404862071351166840,538792911587194,538793985329020,3332927621542070141,227305210361250248761034623,538783247910785,538787542878083,3332804475701970822,3332927621004281737,3332782485469415308,2972595670350055310,3332927621004806031,3332804475702495122,3404994011135887253,3404862069740554136,3404848875601020827,28632319499235529213853,3188895993665177504,4269685154086537121,4269685152475924388,2972595670350186407,229723652836662449083402154,2972734208815286188,2972734206667671470,3188895999034017712,2972668251002521522,4269645570057324469,2972595668202571703,2972490115086305210,3188689285479155645,285332469507516692287604670,551988126631872,4269685154088372163,551983293220805,4630177654647834566,4630243633935435719,3332927621541677002,543190958163915,3332927624226490318,3332782482248189905,393639659980754,3332804476239759317,3332782485469939672,26270001170362353862620,393664624543709,2720497445846665183,393640733788129,543186126325731,3332804476239366117,420030623467495,297423793883118828311496680,3441097576556480491,2900650249314650092,3909456565845641197,23319405004424555055087,3909478559836293104,538793987557362,538792913160180,4630239227298990069,36159041524852363839478,538792912635895,34977260665727725258744,393668919511033,393668919642106,3405114987748411387,24989701502078774816392750805174268,464046254606333,4017674903131867134,464046254802943]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 11922817005452020805486759090914077168201309507825305454284249355176324589514830655600804904720528302122389484248528476442068286112920137513897613220852301716596082571674822150140336047077797166130543492733672216650243816525508186849000665384475726144651947726023689864761363306876963188235914806339762935399052517825559234371177545678144629826312431710040052160278853902796835068631679325989360089850267798753772211452938511175120586268960918896167490665903567982838128164827114430008692921192742704482334211425323938820378122198050345986831623304555923006032211501957185328185732988113549218399024652627456357192071662144741712694209064236053465280502240483301407426596319935199118788780182733591385832066447043806895021419964331110462725491547894677169665463631936588838738576132095804965484552429211527486175359260671491862445825462890865595467290772857262201913297505363697533672881553787343391256691590577923412484907488215127180731022045204260624131449931404057637706832055704818080188493142868197405769400344833541189842758618840584860014718425779944376476640455345656475833266944543147312532532070254819434360881509700071973554377551585924804623763495463626703520170124445745066346708595888632200959283195284408319511633579538690614393759697622830116713326198151727014868688004072438968918868267190908324464574459200315623027406061444451643475847027657368125639424716217052507383353200943059596078118259150770683549793507780363003936562215066771845535979723246435632624470226939917817066036582677096410032265083311383693764954866740494296251085686049349459333555458816342073219083599766785409781596981990525311207523511732905922367334900933809575930935104314515366489814117845598969989829018311440833485395492693407089655749468870141105098211773674414342797589844179821651496163839829596338653178840811798367483207138483682666595200493764625610141811170165761068230341992565076092350573174915340475750596555325218292962183936455487163875708250747846123192021864924940437728695914478057737364850129112699204294682030606073428878748605840607311237590688359398206272089491718204309015562183489882352570439879013685417901383414871284035899859005602265158613774628724712548339222643798267725091056587563067388122350955299932146547014470714582467843119839782068847664039767974156906065874254541306960284924565965741068733622656581802265185799167039730836335356349340420000880267235035579427242028098816494322908776438659563039641108023104601498219426189526841973629206420245548658038953260881678590961393962715051528946416543526588702569871235472024822460258108725250470968201408401083119828117967323271015841335635413087142177255371896005561361100764389175555439748118798353070713064897336444060047827786993862350116182255934674810967743567270240320250878579218164090277873562112124925550430518573759392626898280017087436257578440894066802831184276686315355679496822339762482590392806399909209279200807524675666395297060433648905525826220688707626121714140534426847388275963790589658129378999338694384024015153588390166792061720105194067974920721153362371993569465122349528955363281653046952934944908973938025231915090576911940545200136630937948548359296685122990622954961189173435245443233633076603620595447796547670805141988600723146033249315426067403297403397482119512760782367412966159342052644460748377435166616832142066183645297473979688608208647121865333331061116575615336449978070969349337400003230756078920770550037807447359932920356714601247535871951282788667486052301362565738636459845682055212153832551311558897879283139176195372402060251767480001993563916346690564507546306235693575996222142163850373586165282865239924657658263714887618984092491446483352535123457256872984169699013372531606244194059316305)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [4630243625345501184,543190959736834,2972734221700450308,2972734208815155206,2972734221700057096,4017657310945822729,33059466045701002938379,310729357425085795874424846,2468265076630243344,2972668251002390546,2972668235970005012,2972668238117488662,2972668238117619736,2972668251002783770,3657351735416801308,4197796888597252126,4197618762344843297,4197796883228543011,4197796883765413925,4197618762881714215,4630212847609858088,4197832090420267049,4197796888599218219,4197796888599283757,4197796883767380015,297429992853889096216692784,287752387290181798286280753,297430878297604634275170354,297430878405691025332062259,287758586296972062819043380,3909478556078196789,3621195377330112567,3909388381897639992,3909566502781339706,3332927617783056444,3909566512445016126,3909566512446982208,4197618762883680322,3332927621541152837,3332927624225507400,3332927624226424907,4630212839019923532,551988126107725,3332925425202251855,24499978430414692042834,16308879769778776291333970215585878,309513052259184775252428888,229723062036479717364353115,302259497341694917129947229,30507289400954952147174474691397727,302257725841576379597604961,222468621639041012047956066,4197796883228543076,22138254743830445443176,4269685154086537322,309521907561374354469701740,302259201671372181002209390,26271226347392419580016,229723652836662457673795698,2535482557924872072731292911735,24989800474418070210788005243406457,309521021757150937992022140,2416744297419719823870529915007,2535530919975171037148501788807,3235529323365717975051074073657503445389475822204940461161972308363401,19473411058685072660197194968877196,229723651539590572028872846,297429107121780425292925073,27586226269958409709451942761744531,29074987313809031055508,26505456217019997003922670593283205651433416556179577405214958498309982358,22138362843415642261658,309521316436785116633450652,146232118751194332373677924474948339870,9220199638904512703145681056144708488726045123383648897184,309521316436767524447406242,229718043657255400617298086,37782318842584285464745,295007565881622818643396779,222464489172058329090508974,162184964378315537728825239904514787506,2069001871613449264028400771695840141953204,23319386809697280739512,2535598623363961233236098173116,4269685154088372414,20771406049994920456817099624204482,3801394362704545987,170159114992455022814199949761973110982,5885393554064135940335363799783537569661194397344232032456,29665679396960923830475,394962075606286494236006226118266678714791226449055851848022280396,229723062540843293210855631,26418584129381019338961,170160656782403490482611189653387397333,309521907741384206396115158,229719371822828707705014490,2436488465935465547409900456157,309521906732505310017308896,309521021180690185688598755,35126222004113118546148,287749434874240527056586987,32025709556336937322732,19960188889174779182181084745189615,297422908439403283810568433,3235524382232516053795777041658762281507584125624656447521945736366324,302259202013696357060921590,309521907741423790693763320,1361263734154008329477326439827453052274941,14814629054277710061354594335104240885583208554784004597960550844878362099014714706175,32616077505669112645888,19148615211295320786583016111524099,36896550735918774503686,5526996424848876033492122794198992074051328738735548280843527105825031,297430878297611231344937224,255111390304446878120167691,295010370038993982719674636,730410298151360821137746454432091441035016035978627341,295012288680532628724140302,20284499476161636622177381389355281,27156453775780901243161,37782931336518767954205,3909566512446982431,406487838802332800429987549716981497893267639271060750527991040288,226182929909614833312497005042428464180898216034542028443760693664995540388165,2416744287382799546939723794761,1361287664152759255295745901274572127029584,2436495720376169354037059406165,154208622293269348842152407516241119584,297429992403498334805444964,490433462782309,490433462651238,420058275629415,525617834215784,525617834346857,30587745598771291688005364313901421,3070233959825105641224507443569,2074486931181494086933956168449854626548095,268414002007379775994022272,265995560072326953523890561,2436561008569111050928561932675,2436561006207351190410150889860,2436561001483687657650998888837,3733733552221550857218802993544,2436561001483687662049045399946,2416681425305836516741895047564,2476177507677305794711426582926,6130640734375816887232296913329419763787886619539616483731,17710874126709763066266,102286084507,696981374102783336587683127520878750484893,3763492480381408725489834445216,2476167837747353129880640702881,2416744280889203348413743516068,295009779274642124650596773,420029012855208,3367337155829680722554127010218,85080734143377154059456550792464058797,3525939765605271714498201569712,85080409565402373894641550811883784627,229722176664830570510567860,2416686261895963906239368546741,116243089846,14274186590751499795348280106619195706655295929,149923184250695428865378750,3109852876785534289533557623231,25963356212765635972201867777984962,4129922732009881355036944910788,696981374102832845722641212280020828735941,25237938357724262517190,1862014162187443454571139713483,2270080311458843085,3733781919438559598892255463888,2198847496917679060544667863506,2436534406887480372791229106644,4100204916478988746560422627797,3367348040441701879324831828439,3050435390384140055416129866200,295012141214655422101899737,1778751056525410232374425379521443411112287929630163647070645936910267400531364320,78433863403456934176259075675624458723,115168037348,31141526850896518728165,2436457025451485512928756681193,30830530399284500837703066202327530,31141527145600532695532,210650096543920281515454261334735222062456895526713140878858930687]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 13481411154052065942421819181163151611671029829078348632598674480992161344660200320533973865838619137699887474980118518549579423928915339972356831759320737147515415815618413457721311151270322376128963919954076371751709430153404448440128353719292879722078290373471895168983467502663654487788124570696800038387363975874407998106608946668893928867140467024572661257365675022191656084896929026053487344921544869893841103839684804207354852248692233040122000839281910387417904282437284649173553814902295798234273643953476063817395917565183817405688738978071548734017053682048850025086673964726655912034023660396301908154362737944673634520547892547504119805240017389860278137381231839432267976962347691710772217217079939364213729736915616050012126351392430008676178308634106738782887947503950206263027211468558414115013813900549963966562056276960572223644429343495636646440335274576254066108250726000246305755021209189847840251319668764347036089666347882200269999750360629259810785834703349110491117125798326875192804905129542331122950575240575610569632624599335165244195533822971802510887641025524139935443462389775253137856767841782029040214665026147646136024123324826766091885470402326326760505852038717297251108534587259540071910534858409932466213855169837555980791775386594663872160738700172295977156136434464982293257708114196179572058585510897747435115264327241601567002158076657756717925006172058846789856739526690754158767455483294937751741915023569217363675807481595622243645528384293904297375976567379045093551812479436567266872865687178503172328343095699246718561602134925430425096842287059452781332816146049476931209720359981476462413139910522074305716168479007380067488191211189243367513334466512069621893525864910398183699632007651977693405701660399781520883355049151257153396377723713492123340522781258876167254722655455476777613808611070361724947760832334415214962252450255196385802461449060253508344127578567573699068834980653865850881139858431261104211015173496666833706477658161654578403507752287131551812298102074861411259158802359181807838702946856917863270284953143515360493899932994219373000168490463461611644696175635041835920960170379507474216026621174286157633693188666290464482246612217678139711710288843565582756064325884470132776442670063060446813674607119164025568426970738348659652103547775643948623948201362086072337211202930796425375233639931468619307452175222768106732202519658705143918804924986076300953922882983311270386249761583080343994034302461363318971815052333038424254001845722096458239448385787719428566969056210706991012440352085823393122002393888163509032871580181944446946352857088166112539749531450165900863618583992125767124807432508892406364155484717293574210023605114405378764426344605490534816618134185249689206537335540348166414300025861321025638934777754944402862559922713637076361186655561610682851249977347659757973797789794964457148614754129143560322275494566763349449319258452181597168225372294139302079783096201779102341159327161298657745579781352327238864396514901340994801909938457455285952995567004624635257015415464472396962986175230560802765699214827480286651976834978314601879422155387322048663998868976492468491510004395967257737734763978239386326053829326575188979848758995615525298564190541749795804396550939351589623124707910271570536034538628599553337798418084617802481219286990383983890489492779542359829379815220018359438661094844354081963233077846354470343917583622332413514445780388967912680329214)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [5709682307679990185418325197441509926351194628,1197937503601701899850571788709811372968455,17120235596810344966567393003063821,166168915966497547089565319849223997966,268414001088504703246748177,36159041533649530735123,10385792185695836269889766020139545,252563705030938630862823896467777964570,523473735339212687660435995,455773889440793453876890140,3060342538067312797528396548639,2436561007091750057628170209824,302266286427966640489876002,1257216602299516447993641734934526008560662935718414888,921981742036880834194885165482206610022229408094964268,37782823236945384196653,59861433933177877938503104520613256460077342090579264932891187,35422054482813641804340,1361288994354340428671622123066641222126133,37782823377703542737463,2535603459658580587915314547261,37783453952021460961855,111412496960,10142066510860137600106537113406022,111411972679,25962128096456232308585561372674633,631625224633337783837866845523132459665996,220755175524389705160481634023287512524549663779944709505294834284814412991053,217132365816827167792792672016440569853663089675922571015045294190154327444047,642530211029607760399231307950915949742673,28188912916191250205266,25152634223129637695820853473495636,3070196483567473495281719102039,24015403058947364315243420790770265,24989077512599129068293972283935322,16771499890906812670781910516977536929015548511,2436553755899925141927996181088,217132697329761991055629303078640348631590426626509479306736484371630215809633,696978715322273215515362268381656463919715,2416739460830457217862635637348,2416674169685748170642470750821,243560187616784612011326412693473945426528893542014840612934470248,34235897409404562103651440150967703747602889977786113918831710428132592235,19797553278573622883063954887297644,24989077562165678022353925388421741,2416744297419719823872677399150,19797929541008758921864254892296817,2416681425306701300229326785138,37782931477288739359348,80427705803212490794168719457880066679,10201218300473376920909326763647431034658673347777375390330,1238086332150018865164924668543,229723651539590572028873344,3060342538067312797524101581441,3525804365470518820070296275587,127329320049560440638504901939476131215439575934512928523416592819039444443725638713395864,297429992853818712708565657,17039108837282380971061574783131665621480360603,9367540713824520818099693546549743730491072566711944956572,3050435390384140055417203772064,309521316905196859664517793,91351301642396645926135422827269756965287271123624,19797929663118384279347273222736553,459410555597603895490005674,131780146290430573385042607,2535528505667360333466458344112,30506398122813768730704140727700146,309516889110017669915691699,2436554958774456262798872365748,658573108171346344691575324174526254298072066079115969,10304702164986902995967419068762820,1808426398227259528973949086895260295886035532020876176801241781348719073633946309,1822462948467096125061457398472,163505185884777625321891858855469140704,19960258221071419885235932112898785,25962742190879372964781219954838242,5397422868256738620907394854782036657358719717,3050435385071477768792365124326,1239275203828679883992106739692511242123570400292063980,2476169040031660489190756141805,3060328026086924428792954505966,309521316905056104458373871,29731468211940891001455741567884240888219221857001598924638961,696978715322273208257674667461449457388276,187008108418734837586722831814753760407435987162888802431029966237681777315029927813106426,3773396000105323967916474649340,37782246776193080773373,3070244840157428127491185920766,696981374102832854189106518362146355333901,1203323530166581819019400386885020149402408,37782354875779351005993,26505685381505793637964645117062942491035073840279385527909949133795806009,1990753878692167527460882271038,217132697329761989850057923063007381296173760308257148624473282363278595246933,3060334074257869426083951692632,18644517419144028249815057044126975326549592927,119369962742253541187991182531506593295746157394513561970612969640429730287289256521649009,4659163627484135618354418036256620144371101229330077633424,26505685381505793637964645117062942491035073840279385527801827558098258843,1125538957415058158406082981677914097154901292168301470,8965591106665461183856938516129087990931573671,8965591106665461183889580103572512137131903924,295007565305025726360734645,29665319056207732427702,2476167837745191388865363332023,1778766435494260420462234777653644840489486939223360116971003522726303992892017648,309503606049121927511755761,156864319995978945950816905224011533303,112540800424544300179498048325141904657621231913983]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 15231145122154890612531650398412449176630809771126298106943930074225912059992717695709608227671751131880152808441841402264943638711228343085113845658898215220975288003164281437168223013407968617523758401845980264909974830933939483847136255452721513270768879635320708517008783377118225451336249839054009335322611038677624054393901881448167712599048510419108096959947728648953027705368673207898376838624414019306528835212053807857754869979457697994409887544159449360774866874994781532276048805225378120830308475634790615423981338374022285732354664425330462896078975146904536413730372214295072979718381062820895431363893963533374015094818714830476937847464347792933124172634166263579297493892367014686281842093899968205672389641141049553474622918771505351181960223138566228127121380317013404072445247663597237207491649109661748712548471089182873889102278256343237823234787419701233720788579259198756825448182807924260904235459098279822443620475126947824638417397925573178035223411574800804124540623612406321820205052406126448079037743434756944565474313212632935625187635408270972494273601608063096690323627137467187852641814245395642751992780894760710676937762478463567898828809173303889824355576062134634457142910939763606970587341214576452954769383080068533001435196728821236477596507035937473668400822312744387640463905803535423003159079226435649817594867696199808924561201502069006558541539697197118148416101350589853773046534549425611157898747939046492090942641271951825024347654065021027027909086189092737006457078541514890009118197457260745655124401751047156342596325613918939303531239809798663072986640092479646960291269937109447157361829587921383619242234846479980779493039553027341055745044219305559542589933580228182198580757003891438808863045294173600821693087040501358298182990595227860744598695392255115239823680761878713459587939237843485529859084040119952595504672115940310160038585107786233653125092632576423856126168999962729118641255160347339815649624967431704512046315530208685229078386042774294745253087661786567798516130459774281768080741335455318525818076547071614578439767358248742141916383259358135002026427921180705993804222802542866582086387625023567625983326744613643457800246550575759201740583974892239894738850231102472575986128970731981877924250072233061294341867977901126842998066611637696911447267922430955215230013825321943261019550225931878829243401541207038347761193370822695508557513887266050810820031812482121673020245150147605417439654890463458846173401390641002735439613278235490473339646015992448801861463203837309651408800775128651022429157529899907839677827498079473128895088880045730747767285041012652048110428754394372512040520339547075782097355813853292487848951731185967307745830029226588580759926173137455481867017905908205227763691422282624206974346715918014722220933348718702143503096026825379209721025434954317990308002769139615206529391795839827828976785276646882492683880310948091766651103965246299899801292169126199144339585836615979247447349678132791109284369782767268032197494436468071558985103931837475664445377488081615425935843913743102617677636684352105390050908649245811854926692860)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [73446166947294522046476676377814185596773341645857,237941385572923511346893051401599700019,3235557297547093949946856093391472472050179912143479678686746528107622,83086567334034467470168429595183434856,295005056259517751550954602,253892933046530587659153431943856245867,85080734143412217483360249268320095385,37782354875778276871350,31141076592100663512248,37781201910293204061369,170161143728586561350351380676416425157,187008108418734837586722833459454726070945554529493142780952308558361546223014621515533555,29665265120745282653429,2535523661403207357678619348238,8578300819854688957234434040360265586961948175187788535802909009056831559449390769651841680330016,309512165698576534438825251,10053553918373387975802897573423152446746060698595445656871,1808426398227259528967922554304797751882803374633864182796389869019427407659978024,2476175089826243219730703011134,394962075606166746828987174746679143267669073929311393922864303434,85080734143412213646149181190763695436,14929319335589664616330482062478745,17525992732443424498914959524384160,19959772941321579456357981559213473,1881891328335020603547405012387,1881891320659878027793502326180,16308295393163787091421410987625926,295012731510395413407616479,26505685381505792730646464248574108554366248376089312356261023072809569779,46298875404019871149173742640363584733426209945559808161354126929509061735272163948980509532077771544702309289471]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 63996091802537491608813385402477918344447200413908673130490623929587205655962724397758889933833573622979627553676760973452983054725050858036989584536254036009679713416444013143383959957177872444953425209435721936724709667759925044950170650492402294944634525160529657252954573420358988837049203744798786639135689879218888070768225498941081729447895761966485070328755865115553833630036660436484517203614918735061064241287593815904860340017953425808651122073376381672705804914360280070825531471536304679837536496679822771603507182089540715647364246740867121475817158490119780861823528278118032078122263092911420828291371799155376193632448063473365735721194055959774242686273301017526785564388642239321329533854459092675676275693973526056424712855363038441644634146659832439448125660417719919904605448397107746191340549542477342064803748670279808644251361379473258196062459846213829683953628448770640810264530564829393072280106325026606314676403870551868354267609429778750481817197379549271785644098741843189801534516866667202617271185904507602066044934527584586534336270996306610702670888264686842020503349524135580452889120883208731606931286708498492452070765984363333172268015369732827532985265905570858869741187643439020606494239872492766115101802347938868722664824629345078489702193566239371886628072944747510386550365489492805077412130949808366956520162671790488173442967326364004508109658232229046228222609033609207818598265376809013645577230512469909289474669241119791993895143413876802956741497496316970047516789883565411793490125603814963250778283439371044642166096234777902373015727941140702868978648989939227072919761313452617844294809273293315759540216029822125875585300033731773426231969434021018782875980887813463768997685164900743687716898427454068473090712091321084121190934320679030614358666269587639596367289296317120666009544390083972521656196974882084005363035915731833140545932359099747554869287190566320577972867845671716912153354758173240211877617167073235017069545855609695453479829343853860202636181681004635997609506326615624738478234312833264039823335382612884120210493667628997170744783117630601560227257996943970510065911878649415406683482879565058318637486017153767844179234142432522175317628330895605639706875739640894909554490827384271672881770803275692514680820812765628660720766662978127966709209268977785411775760493495653051869188726911957255015023799395966970822587347885342262771777796972092362426266367482277284255503220033701146573313252639074756132793573508485253969973260077287135256658355745466733029586421684622044290978247280154392647938908497318797204151956623956042228154101116308121687279238540890098664577348946778570364623955731132942609286131273496346988269737983627913999092163053248573234100671877073719854359732452942030088588078016797155067831685641129490612018663935758974584590940604418703371526069807439782239032519164)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2416720115656250319919567752718,2297877869818151944528931212827,1393950781664554778441400292283718925307432,26505685381505792730664428662038410870187529690010886925579084048332934766,2535603468218860605868668309104,5709671415985549354707040990286425612628938399,11463263677204340705106874959490401371073171105,2535530923518062800807100436231,135204869450980281953560946389981287866777151819529,26505685381505792730646464248574108554366248376089312356152925686636400446,3525804365470518820072444055386,280500454478867054335774555,1897354724638833841273836474217467001365318136600075007282650141892425935498432506,696981373615856953291196198559314752229374,217134574645295454049455835124319097277368306696923646822933022870224862236671]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 41177769663799937139191037737981817990880661429924839502041647940619812849490188607899279569108429382643824066424550197281810307258443756690752029580367139303863601164253922718359294189571339972005258334487446471744868736182537401221488410514577628105247104440363161867276778160894743482494185632882246499584986021837448647374528109643099690598264157052413656588775381348213440192826160806318228237593391467478168791589676979309956650636103219870076810849227989242057675947037082868870709656087034410907417368341370018406569001604995878298993184777014098567948442029788296896665533216591135930114823810223981750441665283637441388494111893428441287060701041623127293663716552194055441748598171357750199347470426443982052141920055725443483967187571943837526698459422188042469428381472938587340970491063861379476893795424608889607722238516888979113260954390711525171348285979066153570472407229670811861647259192002256339273897893939744047343164511595678418650324017726095672491036786393531170516043606378741439542911170828045541207569875948604956813732398042723445040998920807334651308515908008628331077752085202514746440565811310062518310234100299925109149386036402360836148088765212021014055334798799082979440753119520351600067619276476452885674052917648722088717077774713924648907460760720003016921311105708094333292703666628283113570339631665025024453894626517379246337498816846441302469335913523186628364046078758656342030580185466183292094795813707347886581650848344624771115671402740842038599286842940240816639297198227619576888982368448461803925324977047164251271072488566332700103983983271963899797033643706332199027303053298118736600017271785211760593024397845862368328607254744051751815219006968089548865159146935492556764693616747395227573010762577591481536467212078322647842231132388170799152483337536464540307043411899126999089984407169762825413558009007261700328015034504784864890688848064361099965174186655310034804491856877619945280807829533955989952901542207790680020628616964971909740728944569536375481829713765118344321816427722415942573589864797701360845587994725337107507603995274327743544787826962060475145559052634187508307719688708862541515385980567433395209861125675153511732283392878291730399329091048890262600905695477848108489494883415232174698326456145487747931549184666861830021017453777623744620278259003420108337088577110459965326891876183726397925740949326476735516268930535601910420550367289848678965780144981841018174895170378314283628684367669158484884805369747726443958273756013113471289439325329672961329210412665794484830926419300782402604787645257568231459136835810187015113151218879693109745231451714725978907326104567088000268311588391423455594502429443188543561752569450209893517323084553245540884340894002273652612540703042233776559548465517381739887608674813134321170994902989)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1881891328040485209912439623766,309513052097268525870043249,1393930177250841719617660561489968872870007,93545070690637257385636060189421354612651146891395,15543129888862358462900019578590510767636228090103123955274892607128219354473295532168,2139403409131369561217959743625,3235557297547093839190242217843519110640411178721839887225695983554804,309521317013296446472278261,67237015188385272128125764976655795277032852345086,3235557297547093839190242217843519110640411178721839707046526248079632,1176149462908793439223527289410633111195930,229723062540966451398529308,1532028115847224075978614772872348895469013025776006115473808388934351355104638150994975019309,222464192907110905883676975,1778751056525895544324525335571520275573097236027715273280405303699339883907567920,2426592200061886076538619449650,26505685381505792730664428662038410870188503324902442866882963141678780899,28883785507585421141353158126359013,2139403409131369561217959743974,46162330743311255932106118606670294665035232060333568187489403795827610111]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 26155510042033726868555553642253693732523960817916008898288119674637642286004797635704137062726773819861402770082438907499080115003437592333539554189321905434280033453518388936852216376855949404265806487987619535118166956222772445200546260544330347373100512764253861705890009505901155299803093620563339004144666809270346448807962393878805946951308129344941339422128941039499665277342545546485447659023340304480594237760792295847384993723834678621882104305419584301799537233856242293143240651480831728376899853734395667678726551785729685792400772267413760070707208600451503955024011822381219849892553152049843246094540742803812052977237820010841049748166243888384157518327687208717737307698198488931493163201896185846581263367693242221881427378544706708505270457244084313461799631180297757180464106292878337444623838089242048418776240749614419945164519790319375885266244099527357382220868698867885557332544199978210188704059007875975797190124028139123724806998229670857246884819605691385858026816513282236474509298198532017743050530899283037019466949860312375803682855755385319745616385160684113274235918744544498665399995391816385436954187641956318037252391621877675636525814929957478073679827514925035614968780414928492371403102468942692279623065956565780523045404195605302986434853522911535965754235214352788446818817720129190899070221208238838683861343504425082956063650073346821804904602259517407319182725002280379537117267435606926525658999325149330127493843995961409315035535710866260016157467740258050267689537335558132590164270525732094855998819373716342235970550588943667209291578876984108036781651310554814723339240691856435838922506949696685399875533779952730953682192821194873859675849332224850424412216490173630251994551578016928276806123008367720387432287511511210943030262672781678503976805875728193698992189294762101761104938950422892946419170170501624660271784502695131028436570246445177166221906618510622047388661845780772692223513284027500320767198431298631638078827253877319656495918438133599731140848273754031400237283330593055029345912334958424430956521180455795004079718234016999287346442067900257228723062498239762191627148756841355305483503864734026204956982689680760780320006130736678418288512600105820476530820998653730553261707839041170553991454944069445745762486581360823613576731159586174132026739539665084306997108515035933765391569012825858902326618643796243128762819146365304990055808995126221406349757978055650519095200189889842345069591313191759034674395916933667844186835317463706877373227584412250416297364507410242787263478323120322007029141860476563046631954718855362904317154090702811079494087907749807365717505685864945339638762524010130297428035352225372739290934494327343909013766667919396684787989992099972461544084826254951319257707481098761178461473593833582)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [45677368190949369993752153367073519962155180806795,187008108418734837586722833459454775110802862238007394297451034406270394617861163944006292,1393922861709602211814303167871899021365911,394965490423229228416777614482851453935597067715068323614077932184,30911660032862813945169569738183323,2367171069615529478855508906652,170156112561909234543367636710230610595,3763624253738522702411986784932,295010370039004977835954854,14814480845825387043759134978564427169326682595456549549597528790499901924179515822768,84416120135575130884025257987127825164,2535530924109403459470811222924,309513050025372972871340942,114094822287,381782168697245878993182965440528141681068449965795550505236452260,3235529323365717975051074073657503445389475827041972301547948041229267,26505456217011961798782873910966839432567109620667917726081988070002840575]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 49248672739812996297948130541943565829222708760685336159936167887492426200248299933144147105957780405305752804238094752918852413108476972758436483255255876427572597946303317905354126207829907451365741571508998889615509275917851398740187414420833633773904125866792005117249715090023484177870971614165615188073850533322772061521577076294196102125251671340957064406518182000538654232023199004107164092228390097677363291350161691585130699927403920330647663674433841932190807659237309779089405466002639019119017838264202986923846810235978411286218789903418719659546224819825139752876964337247951796208481922397720783082678026480108788810787984914174883271624087643939128259033358510498530075683295986592881208118240870321034809296350479936102340441739840103244881356083666841839814676961132490257645637587977107563318503951936813226855158716910538330153590155984057735253711717977496561322338154952353807764739429850799465078543805191051925577349257342701205965266300701843794762004081321487093769790141278026041857167195428689591742940279032512819201945300596541355171348756438552873481499917395719025313825724912951071681043873002014227778345300803874445992930573517766237768458341948803696121245486505925414618183497816276129834890968990314929841169417085456117877040470534142094923989822650945751842200780337460390217760716032764662204689533818915265639251544409381307343855511880692134432885507004257363852728874472267585551968701343762148529554598687329676804370750812255029834152496290367971617578286673791605789747130741002578822280156407455610718462117633799834717105813525032540251870533072635540943933585495675286447495633950872567142654089401529237065087629423202397618315410858814878193534400006129232862150377996016763674249917305445762510501324915914664276602791929658568813310688372924742979758294774613960705259827139331901600212057348171315212440070704258897175911925287616232256464148404504778890264734146535336447737128850159414421712991865590628019338396785508951746357104653028586366721408391716568112442233086383120417041902785960787503002341456752648414378738169288999967729709902076064665109782655468839963447832364800869002112836962452172022667237393571992247852930076801553289645760702367831822400343078344761897505161200924355735860139846932246772684103207874124620569035767842078409607497645119503596670061212960429776937248277890695020503805406869684575251833728863369696551408461173418344892355274860724590145262293873233919679857406051077594135100982135957296018803916972555952890326258653488791549175753776422799532923617390791316270019583615824187666429133190472181736819405036110644214474303611798357362058686725383169833413923119659841458290741046212623512920478662334995046786983926605083051966995259627578048523180815903893296481250930062044753621796001486893433965053998781706138509669638337281838855219287034236)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2416744292843810414092145153052,84416120135572709342965149794418218024,265987146843692323823244406,2535598631481681683525235725482,309513051142384443018302645,50221473052707606506709027520201256724088148553600535186167069,295012731240249820347258166,49017005099412220117898102602114214356354035881981236835833158,696981373615856914605422396938591485220169,394962075606166745001351815632019463548519998418209496267867739468,295012141214585055775708493,3535711513152898823089660253518,696978715322273223973710376501420252353880,146231388059503993455656396414325118332,5395012920553382287027770612129103406055847326581731415422,1465822565728443731951062111681,1881797019133465939676595901891,2297839181239886549533491746245,296214868171344270060180934,303468423089032045108417993,3235529323365717993015487537959819267644424640172630497440606586852812,26505456217011961651618402465290247704140217542276214118954255273771849170,2786637968104106688664068679807676828714163246017529630528085977429816781172430294,1778751056525410232373219808171360428472848655865643464337400788151310978518930927,1778751056525410232373219808171360428472848655865643464337402706702766636859708918,309513052187263525489169916,30505942510100737325512315856803325,6277670499217007926447740589097336464238657526185396426239]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 55320228158436675263944945734305976637448768530726375570340089045231852857009561075398055319517232166007967387231711194784415040270089382642973194650064259564935328629562653140172258168586660343896337319902859542132364255025839947135638479584919081080000345070067625305002529929828095589088498586187447570776939823764774817189354472679470526301576239773154894967907118867276137224569642663266811516499139106955153789433649226774007818063339783988045054452583040955804406413411950641659930666010832009404834792601717810539640434368327236876638801546178049194260990670685768262194467570134071923604694731346437401620727912337705934274739290739647998864632277651883112261621854607419600696758692968999641378245607006815792347718699226203443339702598820790369634372725575468366669005884945876212640964827260856907221722653984762954900407695467940637914836838259834078374003294448700601687820302565260772773133057186591134575178400756953613810405870006872634861543236358085979441001608289588747601182844672285750554302761253704859397417303560530581753074703509681177176554355601847536467590705551616723087066264365830738476594647843746194922125209474467125154517831543676634017297002962225127875909543793605000852062240327791945156754339761161544827122360080630467948479067175836890672632927057282361884776432126626639707588263902920653353677223755521792772784187954243435208538772450382333238305386846581613198853110051865782285525023053895986930588168689939834273178962382245897555970707494416782811551363537298195334828674607709693061922671094315258319086311306078152618231826187753993536773359453912770270356087724555508879177159792853079202288923005910342577025734257031736024915881454949398723064265822263051379414487217993028630539649229658116083238529671114348231338009868481935878596358126432883678613821443306047738172363879610471251845689851731161940568886669095210465985079562411461623520991138150638264469279230013737919627795499458088049491169050211380197654775943934978405494115248466927795008598421252923939402984363174398254365665096261170759127253733230874311222667697829551211936133171647455216320965637147148975811226046171673404324875448032392389988060187514345481450170571048809232142739697433996745128805504341918527083652823485565739663215982251911347771941129174735620641609029004071966713521886208528836998055408650417841103538398960546970567295439105734702759383362869905849754708271841879279584527498569147009530817818363159993886463838711502802612811287429726017756756457923604300826663163747329362884231578533877503684098730709125250070627932223487955510538323584489880376929790058306485611650408308018331285440421199144079784465619295296276236179736695746177960743568237477146899795358917990125107703754825778678612077341291019313065992929003122147781463118035375790566569445856569549013330881386456727452445471796519259054230111032695302130219583496266432850785235510984082155012010766726571411781958705948558)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309503605760807985791784498,265994674466481833176094353,20771069325467645534804701317191571,85080734083956028188793194526219589531,5885393554064135924001810187578491323419213240619357886434,19797771187456002873088247761360869,21842098019137737742310,302266581576001563022153703,1808426398227259535557172519650409655361286263308522261501007248795195720575277055]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 807343195973973728635323129185534431922905435198119238474732138045067154527476741743530136079020345034348066470309682352985288774527600447364699033659149559526506663107595387255737213586295827458263228397155268063286234768210917484621979214310572812383882817048072726419795386330780051625777028176282029629782471291104939693307724045374474336578732282517843643615485301572175436427498702383255161258549496274855608256888952737488475878232374971251468405288935927574951192821894072552701198827628473780870056676352292781172707375102075601710128836094260750329561834543101664187972966445085137152217823004018405885228288397466222839596337973491331943167635147966303071936475505461833147067627592025911651324929394671073112618065603132431259240241768874371324308002124825716234920342934625985960410037396397990144263570731355099669559259008239989665399093081170876295582030363177533813011272276969312974793586252034770782953070956252716773450432290570939182464224027940245170742063848452893913981843173446657621849034114610293294154218643221391118957252482665365896966373651003150600309994277515051413049679751107712429481732202176292337334570170888326559851795986117358891010972328532718932959554350713340172578343668124290470146274009402904876198815500674360370384710462431577951763560505146399352823498209246004252438327882215326535632058491393171914734994408934904789884607234949050949818524416905617189604250566551261804583841304896967272304348116798815509975058728701719604186360523403330456215980585273448543270904550095999800992533031399677944498913211012568765309611375148111824335007043472414605321462355235068081469630232103451871717558579165232466753417563585891728502377602722756765779632586071357964510779033389291956301350522557406156546156316688193938918426876316526330294461685808882181453202989486923683347779035467168881204531466440139766105319817604198900600469242086749178507993443911159613939644912831348723410014121251332094855155642298942098674625905940269078451040165788971753872977176813569847000472693364302009159405344284698487146512060475345337185088425679001443889848038083214074663582008271955671940055436967164415652759921936571034086363802552296160344129279421718926141363781613767667434695770337591308543419864713497665193489057498667354391538760239841081388778359292272698202933284349795140311254571743327729299484435535457791595087362495224391298423258361633503586878704213576550745372774022690812295750771729234171078758729041538508294277599444270438355476745229611059459462021403110422541079379589571459121274100181103032089658123508699004236488824818786830743921256329093208887737597750627427780300616392136205433380342981647455362134673049612040990291384296384861513720384514308321265496842463147751368883593894121160677476943792463291385156452953120970338853557033094886909459241182176)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [267202714842330342729111657,310729357010754630154508397,29665265136148109252720,2238438614045159419119593085044,1808426398227259528973949503796904404978364557222381957360860912804302989455972471,220755175564851016720452769396394079033195009005038197805541332499598349883512,1897354722761518376930069701800305915794760525303039472495539810754817870810503327,48213143994893400820313358819733528944557271563960227625490644,48213143994893401489422829056643000919031605358185762415106261,48213143994893401489422829056643000919031605520326344116721878,48213143994893401489422829056643000919031605484297547097757911,48213143994893401489422829056643000919031605358161572890728664,48213143994893401846338218677252512566160537045103760745879769,48213143994893401846349107712993982596991365032541577328646362,48213143994893401846316435288857589364835389454999886458968283,48213143994893401846316430635829437371898374156413074431465692,51628770065374126737736756616001102174426260357107380648859869,48213143994893401712511959444077761325085511775708457848461534,48213143994906921583808380629290034649081607208097118321137887,48213143994906921583808380629290034649081607316218694018717920,48213143994906921583808380629290034649081607352247491037681889,51628770065374126737731322068638439489209610784040801153243366,51628770065374126737742211104379909520040438771478617736009963,2666397092625668334,28041753415712228661487,27156814204506832853232,22138362966560944576753,37782318842579989977333,37783183533708445112566,3235529323366625293231942562491440114214920201610115987509972380211447,3235529323366625293231942562491440114214920201611149095274282186889464,37782246789375407642873,401551325130369167686632793902813256744732109371709283998442117370,37782823236932497725691,36159041238945516771580,37044484954483575249149,454574999821000794426857726,243023017191882102515325185,41524141551615397463203499910795900657280852263504272827202880112910326018,454574999821002981101984003,34456753292501860144804449162121327756546116396077024045302757086053816580,41524141551615397463182545996000046923252467583380668303807056669232257285,41524141551615397463203499910795900648640708031625490440126883224779413766,411052636774753270959331591,295012730393408147817814280,295005055845179983930513675,222468621837166408423987468,285340734207171717782722829,2436534406887480370592205854990,309508622806799680625989903,2535523669077701467862737901841,3070244840157482172887079803155,309521316022434159706069269,394961472440441788476422080205889003310868180073764267126692960534,3050500671640475441447750490391,34015041526307264062462507429434600000653735611588500850762447327196764440,26505456217011961823302802564910280490619310542516450560617355777803966745,309521317409637418506410266,2089872509966198230130103343387,3050435385071423718998961740060,1267796895158452968055236778269,26505456217011961798794852013724634370036483406042238948779792002555107614,3050406367162404153156858861855,27168509150291025668116504189507688550856875174680848663936622518403520800,143572932483940045710621586268489537825,84416120105892372283584253660419348770,1778751056525410232373220102458400606515944070336169520939605411777933596385270051,24989077512598686292373216516954404,85080409585209414523171599816181045541,158196469005401442247471547499281209638,85080409565404791746280773473163499815,151278711404868149090034268351580638156993426708776,5575850609245694561698136528190170769770600745,748369230270485459867223744302907686009261301921929514,112546599326177628046681643148717228979767884732715,7307303946921127678039929751021711137560342171572425939245,1143498622293032326428185247381558152072130437067790638,5885393554064135842323408059049500626990706146510472403248,5885393554064135842323408059049500626990580043521882773810,48213143994893400820313358819733509136307864752246775358609716,17039108837282381347396556389648739557519087925,243012685898154169305159994,217132697329761991256496594535455977072820048868131778293033997090652867713350,870825558235463,60212190480347674466632,4139818997736120915357194606921,4199240119621819168552352569674,4278468282136083506145896520011,111410469196,116242307405,104432130382,855432395446607,106578041168,890616767535442,899412860557652,31878135707108065433942,28041825482103433353559,27155408843908717107544,26270433493932590258521,18595290918178687572314,280504144097781209816553822,41524141551615397463194520444825342561905387084579424470362725019768772960,26505456217011961749743016603258401419587734492366416238688539912178686306,372364058473490014717532516,459410555597559907776649574,413466503827186209398774120,26505456217011961798782873910966839432567190750305123111796139860955912553,274453317326148218807146859,34788037117147807206664185033414168099620259989677906299433417354777647469,3316468402135134861490506378265847732148721701130859693565354126760303,1267801729533547841065360972145,29731468211940891135379994146228412940340900602830443221178738,7059120419886824217007519836199284,217132697329761991256496588548414385882413361625875545027941169542374284515702,10385831779219156290539107523156344,15334650573902816555840999462164858,22828182731440395674487625410657807112084595689607676080036477660326775094911534291324,2786637968104106747906250235658195024304274869383674463921320315392736251868010878,22828138234708841993534405120672414552905259912469475169806907098604505565572304394623,1778751056525410230727715250820221735989988774924365654481995239097910062257822081,3733781919437893022165328910722,119370934187882681547728162399245807221617594186137174515416876661270309516367319872231812,8010782595352713582552190793429616795328630274406503187187251750915887150340179937636669041990022,430396040382586855653431688,3235529323365717993010006193179638504276355049041363577893434554243471,297431763182829821968079249,2416744297419720045986912557462,4152226748816804695121894798169991514555894339524628534591952360626585,278651220183509107199496701432697409431485533710657764231122058123538275948955,48213143994893400820313358819733528944557714285817996654729638,4152226748816804695118240330436474380809234061493455240123022561827265,3235529323365717930147897634416697910180416908392527925787202929220042,231611126127899584574352085748164706810392961203462530793756699701558264125905,34015041526307264062471486895494361076159358401533395615583457945802562035,467935803514054524808498347263259908698365976150417315156800756838064011146207343404951723413821734520127313568127482,394962075606166739520007035451257069113820422207132076262111894014,19797394744866715709651765864126975]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3232636318937715002991109070911311737682009244930983978676714528175428033322040121700946622413610179079527270235200897023662428756002819330812190582828525131512872405138871622364323597615994121499926522117622226753135989373437063126822545221026199091321034467379858454829059212589179938393278958819001559999207435601574989612234856196703511382482587506736201973980880900748704953605553652436229768293941051351510628178827587610922872503947056159782585569713234939161452434593839344790256523109225907064416201430639564299013420957611952640398896689238158480461075780672593153281113774385387072464777589886182213783188332059727772493663671303912594945719359853820942177029070979248321741734617199592343637304421437151721713566566281823091997120483954227197098941988236148793683901036590231161743686880592322624329297831990281365710746376131985977718790414947675995368235381495130751125991665592140621167362504295755714861970009587821484508256233493430716158142863896422751302767205145849871704205993892045073653141583433724764374384063621201718259189177115269432559648349259073249791332800105430543722453028804447341012013901806485012313485610567630261262538773004345356446288941079719884340071775600059334935846868538309902054585729639466592703771096917646562381774728370733264540149702288522440431006990386690130993653305060225188636508173367253846287663814851006777241917398251963255393871406504935431769006238194677480173712510885584399110208447490526892942952175634267108921402514315688129475257545450145007668405736402836388551692640525462258151316619572975387857301377859896014557537022086795041787172959857921207758317897898798299161962820719216151800200609758543028574734277236715229773057590516262278784947984363564898728984424390590126152789047491493777238854931623851718489924887536224472205604104067968432439195947605653367090830524441847605736529148527842447834694527936640168596649484065231248788917766887921697060155104357682047614561869090795076897217314411811899739927636484270408665592090210256873194350227772960340594310984348423150753104860598134802337779106385398266629989840439885324886136511597343974513049220719771855667379691495822867699061949336020836491146021336200671489923140992967483390146234479385617679633953327074911187961377739660115146489900135076268250534624298361257786321066915801974375463055821220907987939555625163438551968320170710731301678853373532023000525565616900028298091044741615180280747254455321234872320365858366546127645244933671080290211492256688105870649745965713971015631708508829593225604533269235345394309278317986841849392758805335916336043413008789685807599838377806861391161718623703705111980313608292746194525697913832364178558164107069981979497340749130449443104749737092524251491290383514183084567301528214819456015929340426499150637798811438521242393415134228789787058686008091638345052108660413013955084373226410646262028689953291091894192490419224364786740604553903847120057489360169785427498920857269922399397839041704215819905519833450861770811870102034944727497316897775027289322908016176797548013873313100838770080196876909661351156969960149642326888962429224901425081477782431436271123093421752000378991812313811115677474284193479372056323892379342836645280545370102933682237398475326655752386473052792836236165159469910537067632452530182565736745833880311119084279249177748294732296406307479856372694304104032)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [34015041526307264062408624786935598126259530608621380833172578978432178733,1140481351538145740030682645361366135895017697120508610,139213472980127156596399954022987095874661098609375,5885393554064135842323408059049503044989793192384291199762,163510459935291870470231136093296450324,2416740668280789730301299022613,394962075606166739520453066698752126441895003054054170523828411167,6130610800633287808589010862452756550461955786911572220704,295009779274642124652567337,119371662688711838109948461857881745124499110615926083049323405209129720353874526098873144,421297379818223640192492424093501462804524939759204151569522023241,298632719882710292117216095,394967699963040084527737429657665279929836971711934924268241869766,394962075606166747193604326075547607221685575203041693709722639305,3235529323365717993010006193179638504276355049040478098151298500058091,3316468404545615646310590042060037089196443426730624313943446195723248,27168509170037683374696095184631569337826370171987978673879382300849789943,86978660576560852930855234149233279745421346183519190056655871]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 52403057189080683314476515177788536687620445044686315740947531523051459613322651684206338100669007760111052639155795874034710433660005595734140761971905686248974431410529733565778438466976707532432923090944340002268545768518267177189981159976734990619787079949910141208782051580680320049719063225111096251366139186808532486549421537540920971654852412331902866390945348854863797698330162002464960016033280708557641320593414192223474839700825206213884810256409703624587184900937397668261751875748123541291800702118764487600660075581714487266119918027907721075701376996063944647674439897004241264703895075990999258556949491351881366279501344406558436609073068675774468642431107889178005369309380445470043182472077427172027632046394904227406666704322160520945373019495205819458003916448545060320239659841133804496628798823328240733799429754821354614043817150440163783503369203207885508326614339231591913633283162682671926700040371685250924058352830543587954976779930026203968667455081699096776540699842697433417281366379116658421229021338127709990113152804187971929709892098573536898808273018290464000937563458236184215773039574315510834378721328036078137877352493170912394388135143704624895170175045426875177577036516485804790586490965688858531206468777402373450612365965490458457859862934707045839740617402410287830665751210795369776923707085816616195461363000269484803904019967082114488975922866644180767038988935476410794251877779984689219557120147302906213595136271342863299444656678752263013031194483636486890466338003781539912038445338478455982733415526088502482859426649214777097898769843141477724303094200897401604110815023464452690098418215581378393062697908186503623596759618095540667084993224639969669573382845394789830707214863956130382267220225461028457497113334008945928599800382931956568079428815364274504771043572546411627130774910497837579324404027103076392366794313451480457510582610826884121087800597985271818138516912990659898505020535524106268631779145842941545313308517905709458041273966439542468426727975051715488567971407795366580942175924658112518934451412752220115142993717570295907651915314416014677347944178444907089755564411145500810868321857130148962929071636366290784746970941945402981576622565556630513227634220748553026365371931683672348638488675680700981101024920707047769796688792767486555460199076943344215630971403923900047824395584859447623612548998332034926724284170880114358275531893351518216852318477888029200732792942970819549022153839986606385284029299865127455270198619685265829745463521725480597687503163167559810491980228191656361918293972290988826322683206580612307171825119497280706994165915141846969834856640355164725169195911460589983006559568622728844850576595811661336371363374758242862950475121638614329053182718598196255397319606773661619547685346879093919931257117451491042968)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [696981374102783328121069743014836098227265,217134132933529259453250839656674640439070682063777399555988664745258352827466,48213143994893401757031771439010478619878814138958307218349387,3109912123005168592740819754333,394962075606166739520453066698751152807003445046642884386835324266,3235529323365717996010835143669504797529241813267973192435015464443307,27058081208742375764740251988392562614777228658115142374075757601865260466,2416720115656250319919567756723,730414678998536768080819000676699746796266520883158460,26505456217011961823320761497386614548853632627477887337670971589055667675,394962075606166747193604271628373840854047246754692205209346563550,3235529323365717996010835143669504797529241813267973300525804567846393,679664896900136800809673791713644447625212609453747365177015295487]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 34915377969493079705189948962433756305199781313558987186641444196638041729209613508328341963829312248602962666941181656821884547750022085359719993786063172088234448195224739177137126518405777513745344348513180966853851498207897931082903383885031368796366012133068724962416589594986998676349752325790467536926702470886862600472601617715134790263346438746007404615724116129183569550905780248251405050384054140753488061144976990163286466191952809108061330108700324843832481359529504492796987774286877673314084128973751142293241023669719619023274922505235166796986557118959747057488271146574042653073197217048009808749490068429336188297683678277085928604499170296572425136409764794666317125017655422703543691062337600845824383147549425773003554610230357089222379060795966830116350011547801608575147618277139720946174698956279516734838536833692265056518113773364547528507289328871525497399822678792043978136604889073544269382986727525556173662738566235698411359219151017749749106479017564209345682361923145000968661244823812451211260434876703086793843451169738783550461977211168006928222266948320478711438623622723725308991947970630299756639086472908879677085311254258216109994208345870954779327872828524747183256939477923311280593099568432997302388414773453981034194927429811643983846930535987783394340529194551429425000387173126483634749267102239686991403162121739635677665506010212919522421620745956173191286001836712561768258169264744201060203131696046903095483136041496643811398156909028219052192813260988025491826273143244931576623215869664815327176543877878234543099356134728455234917619702153244327504259471630956522776876392049109544493311092961887202383389905670494109018240794340487371030699459817744556536106443601594207672475653063484086235241331885100740570844411413482654516007982896379977979040420827905613859408524117258622278497334837207232685659092743195664069417052828939551973397530878456598752140644657420277525504646125853989854261548797228103913485527480010044724544663650029406422543786323253399638956813818416653152708867672161692763216832716238329367871643673991408293559016274727402520354663428720971772179076081469921581653593511902557475916223853290645036899055722444778681426922361577280319390381780893629485414371378717907009408569641208174391347020088683298790940319125118132908125371396823909299930281869789227051373796767813150206377227987711194810316142943807243967718089440770682595838294395768570662509964034642740641169460843862726804601957086144787487951324302791839338635806574454123029559587376968713387059498258408109271120174908489738874555040005163377202971415993851904521789112749098227577263192053915859710794136414127752485102261416155588503026978096048581269052876662446022716222928868833329274869200342948995833192023296215051268672121276232859673276015917)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2436495720376169118737812446879,309521316328595360207101682,33507749037381269130138197520113401,718431830330094707314869147833191289671605614304747382,2139403403817626276547503218553,15543159564207593561482120956605413048842267290413859816639080446095938482967996718988,26505456217011961798794846532379854189272871888113533050549504412446678930,1778762816991471754331127766552407286997190787026778109186871973804737258872299436,4248750463800889492696113766323,1897354722761518368698729628055800308837074297572998562335559160137243101406093291,573440278729048825142808707976086418905973094880686274844962750111202803809780689330311664406070761021439]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 7345940387710349662569898381685897213163095097304595114482263257529001044601838083746656420894799676301851932845883537621222486426312502671160855048451252067706432703951924945840465351459168529887042925274084922006928922174211987975757127236291207454991278184693788791219467435542794623413341124542818792064177257051999029543119403997668623809833708797191640530426552582287761353076176015490607724926623370214368106596814140071622621630204760352779408026801809210495768350401141415262330448022555308753868759657252736375075964654699815860849357531515831723526549431106901084589381767242941701386665635351308650771779974622138752689983266669002911841715801443795457712570700457856181698187823328307947313848691024280464125770780613673000150772928211420664470731601196999477646246263785698327931384092448633780738735483981344542305975209647942788734912144029066672456530775081611405092309443284364047230351241584264810909605749637164545379172705018899100874074404518600951134723811996355987348224559167377229502540727381714745918972683357542806753429747288381492489046371038475594680909500499079775856969629401141323331939736484956993137435273270653507039007273377538470435688801172381846903159386548282488902832252801952183236465265712144577122757760593416420079290508419518225649821364007012804691581943466108829603140890144916915447534285345700603687608256266477150176358175974010339583451282140737919874068947382973938056004587087758617572063088903727261887278612247763467965289655980133815574673408057709329993677604605210888546783391230833580232503929485255383831697562613243294503040377381835004621872289606426306645754970466753008900859878186021484676411785380463347576258607598843744850727964152260598422648401886947336929086557779005313563242276926351428231463559904039200879925358471711158052397979977735012317933790617818136584183191261266451649998692328171957271401555777224416710195094124328870882899624990054965866012253160966019614305822213352241507380390811644558596601092795299556232240669917319119575641555160406904372085360641829064251252552449078165525329584327350211435150050900009593243618322516212593121572176283629857507212397721527548854300759541562080636960799490996462750397480672251090481632781788775357669506886480152832066012150172285400581809115955594595970937815616544155862692429224238438128284885327398168450208703220950815293018123423948114493062764608379174336912155709729533787396832315696687628143327054436917687193105346199952594782580772171529715371533250547362695502891089112978864129109017508584345346412543654331516922874398950155044213667032805410753028385119058039389023562092852970295258297385942506837734452534188232143402993349549933736946818918120439017267109984964264552567898601408347628054194783268993976745439956348249175564887528848322856)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [994192928356870104564706590018474977863223914063588137329230088821830743811478257044183507015,3235529323366625293234134815001883642358613180273191753769850002923843,204710522983212065327464264934603612484,217132697329821233438052406136054369986715721154130277479783787059525102526841,253892933046530587659153431943856251258,3235529323365717993015487538014266440437157384525514926317686603309507,26505456217011961798794846532825885436767117880182630952425321773629628923,5321207687448950790273173116912497646729716008375728890367]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4929218829049851996969073072790768058106141696176547279430045208825367112411749170491866562653978633308585484735151987838132448912892950182499176395773665525763377738834608882378256347045496121607164384520253159685172550436310067835255716616996524557349425098579962222690472107969117048145758781636008293971157648115505649038224286150794763244949635669496807719542169266923443306749514024408122425445049344452241495406236373679393351584119559958330509627984706215121092666217201119684935345605899547436945221730038836325770829222890706216400270120732048821733528393752089263389208272257774491586557901264360548681995139495105980396045243613514785226925482422208588762653995164538401115915063822921678961070587016813653744789609022215754754353914400667092138957534308491588663934345419415109941587812691227942930431716850050403447341453883299622956835806056749645636110992745385827609575494658890500186649314516711774490196066134362440059172793974403861109561225374517381029426811497581337267367026696401950003767697574773696403116838176199040708391675394409197368888745473227425755582255048619713204668485398898078495573260665579837711659200415513745692617490410534031398275915732898164972566565677266789056938041620387011691459199298176491897994766450129419611101870062807005792465817377056760089200084729724786279795272893288387603301243422864487548074626477954445878992009754560941768711455680867881436802035219152021405414896920431711841620546196812330083539764539545826013927933937507906745855641317536169285333768565918416837953523711688783894634787697730424257246035469385762977591957177374846756935796153106805256263307640381414883786596248606744457813680050581991464939291203769828827116641763363691896590822965628114517477909033140624473782235047168423504842415322793584752455242404152057481753147433423731043964108124211121420727383827827148607918119495987717152386833686166029291287620310861200251633388992209233456009101637661886232802568961890476158947805937615359921825610273590038941250931551653003609338607003772657297922356987114638244228349091593704690638623430524393444129087124096933251835021501670884814157882424094379485555636461301455456566761036431138999781999676013588487510963286419419491620510263744622198845965085891936605445819306458801307204147976077099549661005389007179888317230964437795595216027360441454056996583839419735223538391815367401393536599848615799390370607831507842223074434753620361664841609448738548811204591593343649455118049204253634350746527697605618191082235426076014884028551029500654990403678794134733633694128726456074006644492623426769519374836003112163329515317467383904637906616107019615498773230322547687723086568523031904353425185558222082831750411972278925643792617276489284451283326452440729027097328309833567066198114485862733165958440923294129731850583922761876448570512300)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [394962075606166747193604326075547607221683156318384796323638338244,10618087030104005717689111415827050538953965968881645576907,49419034160911528705139482704686942792175619705298478001611469,287759176592580082392261326,287759174430843465161401039,217132697329761991055727388785413147695599225382549263250766823119917390160657,2831229686569983011715365713297313426177318273317183748203361368950460113623114565,252563705030938630862013098992948077382,3235529323365717993016949039597150169588973617945115401418668942222271,156865455840656334165593243044281246659,2436561009454392650077930546116,2436561009454392509322188579781,1862077026182183209119203615690,217132697329761991256643678187321897202874409781101804576383393136365894820859,369436499788731014620017354149732578994359089172380644515867660847052121666482970178558981775302207859491941534065663]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 24777397466193327057974909485654773117833559292226171069048908402366165874107811903935053870993963925789128719371202507415293572491199490376435315607761537026593949276742540891594433817533261920187102670379720366196407779860138213751763402500412291757027622570119181302300562856799365182223215109371997186641061106656921377733846462836539189292145425807642605019345557906894763096944565703687288196362359769402108438521963621618401313728449239730930305536491318105407439096248718811677349627474691249409503781615077891853785029265708221777427524187086318209890424673447367987794913258871790180943946374483045340862024621057364948740402558289977434581417982664376847801742330242962155767372455199429193421409818152388329531395995846809093236039409212565142322174837175120042678515884906235207875625546853303544825037020533249991853574851175458597497835473186781408768324665711825631841352292836972538810199492404590143696790719273546313107514399835901195965058285006050430571576297557014947702708644653115955620666614840250895097679305843746654445575073925551250418946653765851930616032068810718171806297054141334877765231278788417605034063948764625509479917127989646241923945509942316661642828100150407953260630190975999934194488872619055405410048461842628320703643138195837764313079912619303022314163913786654668899785563401532940506081545596389621946311452916880618685800753100401854775564203544750001651066545988638975038103611232103061390880926546449670188681434070611047025898996665739908462707132739689250036447790602427151022137508871690550110352339993753693959153502914117570319364226227411495925167310823153157530803019315520123542206934211900635739720741911666609464512670283311031861043491589207663878879147803148241284508361003814616765781311509214975066677896154429491556924859253335615916946996989166068003151309804217102330133996239365920096034761715213475418500731397183335480902753827468243461614357866683064670967498632314606344416112502552893484034154407310241883362603758864558726575979398080369226834820909324009668163399102742123754118532170947821615947367115935546398529025877257912400043948013622516008389377808852139830703400295058918316765600037251692315629189702333530866132525140923903307187198895760013162852238374957955705610026176866856282471213710679415758069022816056967402676254948326460305570854969649790447019095128693585960769652869811018508149368100355650768073906909203872513661681434564437086365504186606146242765047209495150608226717337881873726064717090004763351205640397896338079315555025161147826087674881515952748624241549190575012731748164627047781327390203536710723823642265807321103226142601335838540146717903896790155296412895914610808504286826612484361240156376703774520913003312638757628696437612596515733581819519434246946889194048575248803916951381181976378952)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [33588878675793662202545141379064879,25232525919089173987878873849226288,37781165881482762675420,1897360154933344826151324944386899481217483492898530101786779540569047862059394320,119369962742220067828475405480001292929865488316640721161513706619009816727893289628263698,48213143994893401757031771439010478617459929482060921134048661,23041728512206244876067418248209814,3235529323365717930147897634416696580627872856839433806843329723164058,14571528655056160623608001901160130357668444840256602807910883543541161859721599051174,217136341492360232433957114798194672003582510019158004727734697842988842673629,285324204141051810653038046,217132697329761991256594683228806569037794178241345851830430890122943275132383,1339508261412621722247130818574853835384295,65625399026895965387884897199384247099092303866534394725484531513495407607138553619298929009086096895]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 254055529948006141458527505296423788542833802748384398998719013744248665588598453985812071940274666365552999054537789727162342549595757774920994350317073935992654076591292067985712374352088888051208089127619847987368386725531594438974065687902438782760201469167777891568542056169187474720757131072788350742030577904991912327521709822309328658752517994031938071162733356482619849037617766043890134450522439352376323526659983953180784143715105975403958264163741382711367059517760726999353951775467517856728516264826459951792524905334446017400943263194860460925634079142321965876053202135452898819202259064263758065776201705982277881070522249570575094871245971309227657890436552926109360934315662546544889234824707248326746907057377055228449633906189922162870192878965353072662160480707322764513842531288701539451308024806507211907130710578513343265709825326084564718761928125650324299436108542423043235654001601543591446809015401120907610510121180848282322442889443162518789714257413012031953524435633499282078602754795710629143770465613547775825520004123122064993713899005963633200625863285288789244740928006276294943829049209870119230785973865011724016169449966926110417545747961001810799235546503521177988729953419711715034822926756294056972787491989868801537533924247838954078048046993647642081369349784025147611847404042833376474056370588897181035079448207880219762135980147686087791872356144353425888808300479726987319255970454719784461207526347978724339657874996873799114825545732866322390086168901748766146384258527531396312718742148051682491034754259834407343055414237365321644720015781118240866048841876894528003976339537422537348353160878312307995372681387158827361778568426669453462840352511101076583271812506443529652871339246470166733449759384634268954919308701305264412705643742371122442641735446851233447556641115118606170246097368014269283204016650103534419459553198345788193992565246244833762471751217544421788349917328767993648321846240500212783243552788004850690680235226919783051527528328288867349715893185856763797246670751769488183845477959780011579120292061995595630652717034360978113170242562543968672623086852590024666782434731321719094860820644369846431440036342895011414011934318662396673243652107923496524411106377147986212752861521316741912516951371977031770230568461020740843326302778506272231982795941636765984623803838575630309758263230244879748888154275207154145406874086825715129668746466323462272951348452853167497480657981751648594113858000903236496015220977108331685237686317957826761604403597990194896540376693298966292880051580250330616521235234038273764483064130549405057360987568068939534931582391238287981010066767228821739714778998855007438578504151943917087671874005939108327712837379859347399537232235083703125585100995007504704387367168821623555386420)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [19960248361078190906855340584953445,309514674455893717126702699,20771663611648464424212892707153586,394962075606166739520007035451256906785211697238869725704226793172,1611739474701883421101460301639597820176155,2535598632220308216141518104348,2436561009454086264556117321568,158196469005401442246895086746977789793,4110115682525761090597178861410,394962075606166746462853452962922381732389326844435367822078437275,2535603468217941781359764334494,394962075606166739520007035451256906814925885844657440524407334822,226183592854698426966444068107567889436018354603992788355901763563698445543352,14936045860041817642914215083456742022766670777311578296792329154406622072750168008703]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3361038308929760719158083072931698946051665847418930332442977452177248288366587888825684971427960759650611808145176249231354767592167757530219394473266700884932555464266644412156680245586246052226401884309552246518769035777490482198317282959049678938331074344028732712858467346269042803175014791521543308848509199743086942509025615983799498997638124162060493374487805056800681316671563927249662353373783425302110762940204736887260510250380850385974706433224887663283616959096436606291916397676276732251289266362868852616512108195898282024878564638198024893983303545257384864809542131621573442550625304868082105431196606124083960629293817044155874367972085628513651909434900790934471556532493447516994154103516182253060493815794056526528375707472267307108540910233240728829019339824636614756558633797643046857648219876709723620788672092219491772810285822486320175608496648419936372966907694404459519616044444683946787126526231046835136740204647638628101896654568018953238269326001119592641879848143386800154573640977617123381028962226436878601861779661204140908244094619974300606028709528967514577240301521264082306739935970499861200819913441101394377190824380269271162777813773868741678023765799206890846588083467945701846380940500873122682103111661999372985515244780907810482215614589244828905832369428734350928721865753140760907363855724217844216914127506722234949660869341734688709199083480665368982100127264078172749727299872479782451992694242908168680364001024331238883163124366388118125876416963176226717998353370191668505554783290828172657398128973216780498188268487483863881849586332219386700793847052349999527977471580863235884843746403788671006171894983535728501258652117466849614750660509112415888955033199082198724460057649586381701764201375133971252258091677010404954127353574232725773115453357897830611880964472201804681166365651820434808700740147684014684006855363277299777000490806765188816598625357631194427174416388862321645059004422961703484412138802131852732432277440450210641306260289611035351230122602776654122518632220011066231181334594048512276633606096238466878304299662504985382448947965768074657433123156237574685798518017491758196688277686824961177146580557682146945270211165399340453802763012865926258588590440921152386868417280919066198724889442636310520773397958392682865064462412437839930549184694821401635172147008025134531676983670814124578067784110625733754098090265754760397906492072108786652398000439322520017678920119709937224776777235135235496075935042961775464208553470110723111683590646083741694372407241986306413171523859869379974788364692375240289893233335680275438116195619914653323630561488538979222770248695176059960081513460646867489766987824638776726653546526129633370190868280980118052468738407398887108527422003384049514577166116659616094158207050539783872213400852704711950992)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1254935522863493243292499538462348056051033883234078386995206397569113358254091198199512361124,166173459780896679909233674677873633450,14006229272341383121496802403646021176999373024,5885393554064135842323408059049500626105136319187731278234,41524141551615397463194520444825342561905305806376115005615355243327711643,309521315283769035771767197,309503605760785995021445535,5122784828834227727734292693817245672715183537326928867163347144862112,18300791544543574387107,1852895992224018310860614174068534905216913186073241001255530144700636143624841643,1851290281426547458974125163243141908425142,394962075606166746098102551616682883943379742566792567030375442934,28272923431338065083182720888106498689104182509786934804686670867588901375]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 55152944243941475014315818229971135475828636104063762385824894104635254766213537440612832832283765416710595769862764077713878429539981688673386885407564205764327255756012717465132150983705609442446311525864196904738526869171632324081889098213321148488554899741056264158660957287063155696646240425050304614878788282641356820156940535934669878666975317522717068155799034381154705107078049275605778283540757052970756493506761268562134943067915240387380502733029568169803045042013879336662749211062929636954153151521477752102904704579085627882583656665301127830101127110033540172242647427440675691069854534416903920777647035849094539094180687619414858898097545031673513481494477065087095920060589974163895075341992248315066383665493473948700299698301301575351814462669859506754787521303472353675057542720836877557665455431004711201711011979059602717202842009895801631513226764463400834958274538756539072715200770955130836292469090856514214658013554163906898323589829652491842303983922572200888136799393483980682219582800259463222009330088612745313009603220260488490972237383570853959087024368989561616995909021400165156024550873041285064105699888365146757015350524746358250639469431861889611469247758008543321512748502242455548351521978887212110991139791926001679303354814497196086717245742053062690007097592596245613506509818255740649199132422372855977612183027953128867881353692912152516723896370164425554510673359466460690485545741043243271386179728582796261778849819056959492482036584500646844697695395656409157332155608000820766360845266694032563481978358307325803296013121422757454418065634417668436542103033044535201839271072623706456789285395209912926277788977054194711213272224368854040450262131602431631252449626910630137385738611417315983239915670827591957099034558058256971628821712374121508192180681747294135288338175275292838865376712018145692352126462688659928317996630261401420191556108579336690674205085922986845655556028719276115502454203568158978127075111012899388670393021983900634239279928620595784702275692199440982475346543587688818583622509333166535323403077729209097970830411654072865247170637606963589276996104443997856763931723627980519902756290273731836033211550736173976138630618684348824841244674551400934295102939011331264173112024467466755568466773138003301472142814378413268226608894767550568053746013743003815669400196826768893429834968826050758470620832393293797420500378904053664536269136933031735321331344586609353853834656258226561395984507815044151604245392698622625722912252498824596380269569818911431361038822989172908616054200532878453315384960975802163523383736036737779727209289544584876762259548205165137637103954105574199585288562485273697635456107119138476609718399872636884146225259654987438707676151361334282339875900620666877615778878055218540485369197357201717564007722328710365352434072326276046913248056464155844249)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [18421112516689625494037260256168221386678561424,1236219934611221810150358181034235354762361511324445371,1236264515272755527728561633639090366117269122737334981,609854464959148970288589100851535574297352,4995927776945348384426879021370948540248615689,2436561009452933263874862115655,394962075606166746098102551610036500426975024376768996954581429165,122356330785887121531319044618431864949394272520906400217662596775636121378332161365437439]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47882209301011958474297410481462534135447485326167753566505093949460018873730426447311315019279727941468950693200434522895593074565615618422776414840062837621236221099715541052668528004635449974999784378865097395222964296376206274284818279434915503454353803467390914566199557476677453142713867938061169582300170786131897527822388121337486271079396205301039678044411725180586025587425300992467449146018583703605551584609150078914132905275309008548181371022960868196728293119904626117506147148253039178512954938666492605202002886882751579902910581201867385370676883973307031454488407983699984230564692340221500761154154066061350584023772434172604618669906465003455344061968429198468755026477475455344078246056386440696478289029720970677431356936790425615275467951766904213519326895423673579387539584044711102368004904585493525971972391980253633637153325565170602108391517576128698120452710863925539990772953034136017479049333662394816974522209836017535027562383819052789783963325541470204554727350674636539142691798684813902737221940518812090309266838715149193360462034144460410275258934329262206469608502789573761138789518144978861365017121661031673232612667788331091897602647420451664669584587689435010606492962799385550003611784148483611482304122798515188698337492264907049694710286044038757542529744102144627367379629041798985762938797991860618162267028129458761158705169861318726039580806098776256058532893673828511145338718038772762678874061449933445498203135887904761393762777528340785814085176498219758199971474735093454857587234927447085017709611755232850541554534130033794106715576043085398667608180735200056537523655658581873018162773719234091623700918439506140181719199109159773563280486073030148219716116502633924041691393750896962862764186160110610905529115452759794823732681960528959454161181502873478766908938722864996824031804340641518359147817646710288996160247361177778673768869605608266408869965752987351625926572114217336375059544234842275670083295041677209415306276265592030752572041338427730743477611872971388077354562017806626073445583289572986038566763779709509096891720014311704582679930790976419299450772212215532433698472969360630856037045027545434090749440266940249946680144432664664132648114777489767429198859223433517267636798196763565554686183126129682530857633655798369391629976068746897204284045313969855524677055582119672494105517154471127140288846953194766581450072453170351938667993484927748462613458751706592416803315206087782060544835010784773344582064715325291142596463748177363038810304096931463677811875776690898487606098965142955588551995814998293114036365084894709279309323804907137334556835754362914245941254604836884397975760822249409382453194058452859870056478516966982555522255395422699845091560449225967027912774539406762804067203757251280450985591240010817672398088388545402561772018518613213912860)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [48213143994893401623303534132084533743527224493224525789326358,1778751056525962944191394054876673263368063427674016675154789177496985033002085551,394962075606166746098102551610036500426975024819598954308807093436,1778751056525962944190590144447936416406937410629527523709593460321011625903156421,271414214606176844985327355440423581416786291574029212374160040051072140504262,231610684375741190213141453451731265063435751462756730162039274606519848463577,2476109802223597346412715404507,394962075606166746098102551610036500555732878753878545939825618235,217132697329761991256373958967744861965665026402660490160734246877142558109027,2638424097524895480936909090732185134106695603404548733668693971052455590607383931,3235529323365717993016584288695797283707796961497024754524794141994420,3451268135470888060464572338400316412417413348018969769845469731548602,2416744297419557916401938361788,2461502465574702068720033087556360283647692028731348934890957296627113283960205786220321303353583032686223999286790221311]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1822080993490867779915141118478981068922606510835255456843193604135125283236825499008346606443181134837304310462816179760057530366278471353930743059468158526835273655337962848805829289827641957752429378813319738668219088069705588103251488809697381459518680206591120366612033320535013186992467780990079411958224411339823918242394911654183251904563710442480867385464598542643606844497343874296912710460373476454365427274745952218771735214340000410743422499937722742191035609841496716989043836968912821580778048282415592569048967804209146250054272538078749532964522975442362568875895146329455823699116116023448260301759543177437540034002693589753498267423538369186757201775340536732775964207329651122459346712259784966949292170506991520528844355607060953517502645782011866678744222670825784891997050186420947135607134423364177754332550855507765634407680078196239994000238164909094581400022045799971872457184616874556010503092785161906975250953255181716529351168591796574436903880256052279830508070419351265538447515343522424780153601398858845030618934394042648784034767201507166006767371926534067950241728254713438738173019619192119042966313786443071717056483348495545912005021381411121552051254596833651133340487342637760513674659444434393288755715126192608580637322663039633938766150769349375772286712587081588026978494633285162994809501143599309773027984184694806157104700543973899744635364051256860909231352461409015665138174887992666060253379799437338070317135300117248833642825415707595320899595002838364192268441550743450408053129980728828650290113735470655114790511574397621740968851187914245149698786485129843905556322181730458909994499061274637240767066391330277492235053786011942868007220459183547911134793012340695084269723855680163411618491972861555107546520433866749178095259594382441070302940238349139679540764806509681374058435513954370733849585295645147100279031167335523586976407020776165508623102445427032477796796203158748777978597733385984711556953974198213094054848170191938521513127784121151078762600644263302298566053394969287821000091195181390830516502115988229844200794203739491586279025497723134306614762959278915864484527045185023468744528347610236639828254637719838888032555377960181822183646013081911213623066216135699514767931131190537013802061592613327155033647862142453254701978656613853288532416290585287208128263366679379584076116121792778331787574581997641649266291696876863795999566174927155211382370632528399264498777810723442872841212869155925924809097050203005484681436062918164411641434952718586312593051950882488733287714860918993380544637468469072745174171451441447789291465270363135754753947085745318434493144436182185881134058388688366314126727787097941915332362207086956064740808012879475457343693242228686208264788640287290532927954746262209620637800100795223122306998216)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [27168509150291025668206311640117975582509406974662626923397765847856213527,2436561009452933263878620212988,309512165590534122772393780,48213143994893401757129792700645287092144313508887876290408348,48213143994893401623303534132084533743527224619338509495234559]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 52179924904068359974100215003353756223798682705600280560693141900398835720486820836032030908103687402290737504299797498461398945896137940071235364746039530969891247926952046355183856278900634707427356919974542213658980259073605346196305182351043952748835142849074790246778423384321461219055290050499692376660607470489184307027814461365351462751160622316114884107275131455997572674208355694571227624849476010672951719860802798937864631600396351872977988771851162942025303956864996685790530112719261123542062717913943562007994978318059911841062212612723623926668343601510158778898497955929639923308660293481817816677321530405538474199453218547082618364946917122253358748249463892601745432634728255829207999552398777868188272709327845985906533914142145689064796196847910246403479565058285097325796064665159849140170083483815022251049602741774031568755095358082122257897433697964987987357204037175443936840539906738087440073921297890573966273508850779163452310370471276942687710221671760666601957845565376098314965102853880632545919736002603866396948492294424484862927957514627284950223993264086473140553678288494920711245369065892495538052954301721083810782739359433587402969207617653780893823507117780895813070591994787502892640281984140704613245918413653660977076242572748585456618246558443792257421520083551440749852861032604918012891510138789975861471232802896451904631140620220805242056389647082273836046462287262249026309739895665607767028280925926588561930399302947639757771407959427564846324743312446389139425617151203295755995125369719368691917690315374281589674482436828935513407722117765246989667772605617929748969289728256540512994975460039436491078637692225443791355087219624212999312584370605401588280702311538488661048573005405532099620315425507406267218807524863757303570024657948188321994623973981282591237566480256687602320721569826350247209510110245149447268398606905286626967906987545939669094247905839893966765034512068391469315615836505023312145711251675854997603469233709407334929917959248309989167234771326159956687094439821404808640662718909785431700436446228001398948063625185549017915262780381895414075643288374457710879910339145269139534382117593368161236712016925109943522372356826937976057173025836591264291042624406660134925350732410404030645991841262125797393531795958635005192477237669111958591687809982418434274857768202582760598735720472146812067255801790170344695414552395925159470423942083105140430371875376600362418196554622938817694508743585636246503841828289434615697704237612415461520039487975482728945002281703625453428794434793968717276100802835208428101663847603776413804982551777310391700146894765947738308322338700673166607608825000418578197998358629925638915563562664460534225213033714779269426012375799973703707673524532391987684895275814305459130894234910569412436564252076)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5885393554064135940344669693857975310489163146142887637004,4152226748816804695121894798169991514555894339524628534591952360468495,28272788565777514991304817930607100075484667691112727520484618413907308687,221659801262017542264727618373947312211142970490252876875231517763169904685231,344688896076665999902271804911454980573688211603238566702355124999920185962772,135406923749274460909170966,34125469467855913083070449932137210987087871732033172537825319091493073219,279555845880675639976513125844068032406223845228786035241111652352091663298898,27058081208742375764737258102288490260149288389924655809985119716406915426,421297379818223640193429218740004997548173123136451673695775027641,1778777291002626357966262293895660041284274943856705935409062725384891437312569830,28272842544909617257554454023703718947476714843759422992624238335485735423]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2187098267682750113772338949302997345680504456550564961616805592496006654024063897957496193335599027116509833276820812613920277427571836377409644750947023477273921482286771616491227405642052725022071166085851232078132742738606634032864338985780301769137550140991531119453897865342845175841906830017719431382110476141775481022055836970061242525449172561175731382833898995085360935090103210177272736678994377871634245161013559860647819821716012969573639891429482174022485479456477476248558182966495511093016290143550949172951941624712065094653561963613901381492976807369302583191643741261954396732963730897158715304983100084784974503102752283872236213461433002840750029451766231742249532427510303279888549960819281592593603428117745345008127713569075416689892073344101502581820511287679544284838012043331858287892597785960219631405744715231600347168000885760888809232021852145874106950095082461542380486847920102249224119100887701432712925681233276551505289651714810054693301997059837052682214466876719292688911238523374804582292051775305663728316941963975251642844737650420413562640328805378543271790081583052114316266086651061904840686304457755461447974351983691482034915861565817110596022428781918329300396268688024492920725191765800405116485314369263383084433243862252906554752394154347555861726423727515518608968972587590025057973695477197571297940526978297067184417939856339375513986354607319173577018595398763687745476038966931751086681586280675667568677976002281446423971429182926376490646597717000025668047771427380450483992322241543727019953058602897621972704698481754945922908103535404017413804412575189077907391469247166139312250024100959329718119176574253128837754393061264733040196429995679676145726848473739907025543529339183920955537152678097115074083052209133664404879919542339715835908710021670107627796733080430968417856005005795608838928401548941297647117055862153971008897190884579933588558141046242569619149950040051247106483247897549686364624190091660260019458498168797623737683037495429051771312431099449151763307912176001716889694350151751998581098051853553507324276918655712566772526901192402426075748849732933000869808910041062565441239928491500334164400518070098404181871269893063952493150700724993754223191942696381625337571898261083031299829560036161806610775737539742193750179059418850692876622895995282745898382037860976925975475174488642935373709882432295937218745275360422059640983552225997295837972254361226118801855567258105016629551946174890373860045709227866120529246213855400141130735708194879493997078186068811159389693402250162132709708370355525957197845062721262523241363690287113161073192060108612171148789966453328673046963969293271022503203990655516600434135210992380609167128388328784269655120578565170280571424844131317197425207102313004804425447767430864127181607604158680804631343358914)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [20771623922597570891108249540293143,2416739460830547430605557756448,309521316436694951311274531,82967494856094449565397930636747843243666048261524813457748581,163514354573912641961539791053739881066,5885393554064715944852048286991168185460691745267874984641,48213143994893400820313358819733509131471128366015152760091332,48213143994893401846349110371449974166823110840155697889342151,48213143994893401667828790644887986051317941961294797851259592,5885393554064135945779881670518552984780022196674661118665,48213143994893400820313358819733509121799721881179902924747466,5885393554064135842323408059049500624776736534510495920843,34015041526307264062438562186608570487241886439289277860244358872213123788,48213143994893401667828790644887986051317942069381188908151501,5885393554064135842323408059049500626990814232901529301710,48213143994893400820313358819733509136308750195962313417093839,5885393554064135842328060600572227970485804161080918733520,4313986428819708533894281393604102007352328266603092638472855037604561,35340176824891052309661953176404803644230273160012535189769739624617276114,4313986428819708533894281393604102007352328266603092674532438382146259,35340176824891052309658966963897967466719266911135160571407791778989798100,26505833661212462942011487483917942201881450795860373637999676526714352341,2786637968104106688663867812582081854602692860408628071965825896978417551705830102,5122784828834227727733927318320797337983882891464931954639598588457687,217132697329761991055629303078640348631588432622246615538770384154116718621400,1778751056525410232372617206374830656791613386813923464485046743316577416779625177,4313986428819708533894281393604102007352328265394166818853827547820762,394962075606289474236818784303675042888532899300083889202827031264,394962075606289474236818784303675042888532899300209992191416660705,394962075606289474236818784303675042888532898414640173664768553698,289506728549507503935984528899803929462757109051514244020110198607356040770275,5122784828834227727734292693817245672715183537326928867163347144864484,3235529323365717993015487537959819266670769937948249970785929860379365,2371706066554602190578594043856323510533236694360432563654791629113135851515867878,510154625913568766468860759951598390053782008654670647348813427431,4313986428819708656620959366511915774008570489718182765267305544610536,217132697329761991055629303078640348631588432622246615538770384154116718621417,34239318913358515434335,31141076592100663128931,297422906277429148981687194,5885393554064135918557292316843475907709909486945128346532,3842701296540315992504983024549,85080734143371109134760144334779741104,1778751056525410227435701799900148148802377269187316571846707972053437929249993675,5885393554064135918557292316843475907709945515742147310581,394962075606166744635976406299294788762126341754659265885712086009,48213830561894541568403550194132246311998296398227116479247356,10393241732910706394646393127353406052752978943]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 14478937907676918803368567084912988752027919079557683601859942671248865609955124366606177109429349661660979293463952239906594996715773081308556310583591005628308442355397610553732134802749985398741712444462352752058122702100641147990673246999787132965530514605751293991684011413098856488385496095526717635619607102587618942112463906276077834259676772919528600257112471069734375615597539389916483648260151338005850938989364805464406763576715984390226086014160359168723578715498199534386063762436438721979332691272594485047153620020124506859787102695037519463507830753029660885628869090862540248694848600845068425191467639783324715682884357417985251719073678302490618807422344192660350321295934333697868035441504394802702443188254671519946185043156282754386458970420848013784319673905958781203530307752898624700953402198190337960947428515316026712829483873922798771293512791548500054390386725047838794043089145376578794820781297131363815588218231679763583692638923953407549703944813917543143251752779686412307028189861691303064245513794051849318129295433610205771275132856558814514323443690657047410034604069730349809625201254182317564304638136763734194973728852807435248623948809461705257258310709235011039923365302390451779792587356267077174833037679015590515044604320485486308516933536591261124947016925887238271863267097877284670697739834393685641891775399778195837791179483637596816363134989545714103467244123027488966363109937625774697675832326019240945410137083914011008787452333817613438811972000778123302721420079845484733468083719076062849781953997897652088407783012250410093921646648504752648482341833278296148134556651616630218811020408294308665799803738012990574163583795944557396905359082301409672082999695839468004327460128294301710993251803542978060058105490857379237437621297499020506287565332379317126346687057721907552193592290405771740039918581879692525928181879411328279351760946178656476629125950527351189078850375145487960636138878704785430073835442985522548513729185598546401573844632526840707329810956062643247524009385217756669600966763409924373637637022641605822098275072223972492831588357968765032880198321532609285799641774480058735767656941497408485271827254204493159453162131365138575547182779882773124061060616560478081846787536265818329711541153660432987704761345534654865412659008126381588513390859082398347173125321499466003514516744119425763823698875728355519992388601797764666329694920137774008607926377290539435115660758418259131730581938381118750843735776853351981926431054164862197244754066370079797838732441015938023928655893647302327493121537544102785312559380509297329999105825747743735885877176344814162938815646130366222781591908108485135128969563809502381616374737373754745495211697880919639557645787671298212487080425571329797451226130693286032899027948721415226633585095097955397433669064897563533783790577719434062358527709230329056304132929313190393025979272083088742115272687742202226115976221889155460126174502497126330824674571616644635849182213432028268946633253534306582313211599375360428596271857158050918743802837780878219088410590245927797239676377)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [718431830330094716620763222270932117640354412960347352,394964486086951579702574540321560847745996423915104822148790514907,5885393554064135842323408059178258480482155793981404804417,2238438614044438790389770777927,26947653267193727725088109316188326666574188706107404815091280834600826186,394962075606166746828228862295649166067653591419541748509041423721,3235529323365717930151551522396169443632613909789889889035974517486957,3235529323365717930147897679099861392214681467087905842526850069984636,27278937091839673805941158793643232390763156835028372690364056743325922755,122356087804036389239901432885977385392294550140805200675989945420441683332412936295314923,19797969284450834028862978338354669,2535603468218806472501106013678,19797969246974133620809473922463215,14571528655056160637081390002188697239880676925431045328115169963230774977256577660415]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 45235159446444989153949821203088349677812203269576297476742652941181464230404141342023345388302243045523156670719924871148785543801964706848370282453351636040817024019380312284408042249095129317825015798347278359060719230642221651093796521688447211535105342949457756872385254020462214008524677793265199090814771536454003771010252344001896549739631159090243824033687032884411100046140629914308400901995942245737731749188482680136606071172599873121562966094950135589582585867882909803890386311564992453411065147425652061568302551231708435466819491315503074980849871376167497501817867358089058309427305863764766559047355707949672442569422035154630597440141599263476892633179115766889987840278057594450832800932876720948206782528968021031536334569268454282858044844264033601403061742740253876165712000577228711115752969837438633186938638967739118991563648072141945539496956771497776764022777914359822596604753199865643597515815742921602306702981577169050157712421950285362080070515943310926502221771671382116212270328655077426046324962239341117026506453809042946764711271616510289559975840332661431757422034399716244199984584549519132018749591683915971360920542815446894507878063916518489674689189927799290113128939305767570858312673234884078399693428630065937870301507956189458963364107624712141672805922818635276833438268067840883144547818284375338899382235372834594067777807268175405685430431971548468815949903412237073158077763499000065366752324592933189330286571004793952228597410056048989578314191272263867801339135629791998362079614503723360025721043312973064593273615984126710382372569702520800271805130051329889858408026728635296189021838745549872572214625431046494778950480998779655389300865391371776587183624066737710341431343987241165975593595392013333739265281481293083285004750335541007580138676469863287546132013809681856848820569823944314167634299125047443946560639174629986790029688433387427254292939089980926986972889586927465394266897995874109053224385350832884305813342925440473308383371005220364976304596431092223461272761023948867003159950286336226855379438435260748126131567747254450333452945063508567627342092759045420078268082400835851183500752165659134127118816652895545202789417423045862789343579354939878487370912950502379627587278354147181708792278380545733808890378921032054281405972373302667419115851054360778412066367993835673534595717267735064969738043740970357214959078413316204723335228501004484931584721243967252311992807917081976555421681542755691747791349960865108391651769366051838814932811402841159874166661790801917002442022217925101840373891244703485384013174638840919104911939288425941734550205527615682694136196797697523281938690442903810042945320845213709848483663028721459536468151223730026129096337708400516123955235809945081850015886429041313779004986174868505697910)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [718431830330094707314869147848908505918216510987237288,1778751056525410232372617206374830656791613386813923464485047038716701767719909290,1778751056525410232372617451622008777825877716425937913972433845879992618830460845,45609975388915411225361882590839953343119773448361035974194008647552399279,49017495791347044068815918562031949269367998804672418811934640,718431830330094719279219213840763863447968533521037236,34125469467855913083073436144644047164598877980909338968111310068715026365,279555845880675639976537588896924034372394008419609304827358183922068970338249,3235529323365717930153378890075570963587646496589523757199304763930575,2416744296533825889122256582608,718431830330094714626921228593558308284643822539831250,718431830330094722602289203303053545707486184221898708,5885441445648278237019838641800385239510696652445039130582,14571528655060799163366232043251559497856408877800772927037927265269401671639040456692,217132697329761990854860172164058420316584969726344088720109246224422941947903]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1861567743201095855265549768444988821859380612241584383045780173910713649474808906352091467123793938905212020321109070641824086773639189377260424681562306463316697488285379940855328966508451750117902908088834015547014972097581786165219735277688582289599459303746885627042496728633737171867471875452896569417829615022882675108828753892598774707431796834289025889961517661904654088870189972752154341959506790693657736155021040840291981438725199489685738922856512802954529244621947624660613472585944794970552194450038356868523005423653369369766357863472423236541009927621110472294037895909217456831325959103938685929761745896008724826656061718542760480864945664810519173304400709306489967189269616446038755662517902797482486903681318078748003129016509471004429794737285506316186798462109719066820200054002422535935945063459958794795372310196114580015031065149102840526563823138512740532065081595176371044677751972098230621429993729140777987606444531899945240157278502804993675240422126212807737240402067724097387564056347148990600705710695566542646298136699220843302039962322070663426591821332856380795049348941059717262114258050608539286824668382582023151423305500607012979198639415151551448177208524651789898977777254841919254324785111464365045095119067453812773102097703641934985892997030850760393099537889068414645177912178668896357686333890409034752831230089299632451809901186566367345563733393230473428947603295351338554366159066888499792406750435452503052077148106161526306203335048055705037043643991137683155827112967125920014710309653367237230408561117136858871682146460623158327371921412519971330623021713761647567155607991112437221820220557482196434281634987794792560940732417818113247770226259747564674834953611982778819840535823334686586616696234617445553105295742597562280255698644830879890782278373782115366435338804046889754266021604172995609602857949320895193978600241898484922368487905058480967243653813986055012476606675227296700822793700770440084969850063729731517870518745560683165368084889511101735729196179709803565161535501286675926889998987160025271179435518142604356233930939329662466929690638256587711812924096360481618978817842281113167480353856574287460991811054781912930816678122935143942707093724609761580410844292069263114426594560526106451473393561504074007817303946029195251650260125247482407838214578757950462677543920661141618226255705848495384953200186385700572098180381606755638405644262698652916338339913743721257761223076321819099525003848754073295255957157905437873046480022773442526635754734594286882814772852390391831911090182334573492411287230931488891045859890950265156590549939829053728574111172473034811986024178741362738630552229700812264816081429208121287859001121538866340162645237671742410815523654518708063475558818661666287153003880902215068304865311445857)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [75531973473726607086314541748093691819169793418038851142481937,394962075606166739520007035451256906824830615527481930932279900192,343784712576577623071846394122021561955738338908546063380651445228955633645801,48213143994893401712430281041949232334388197788856819746011522,394962075606166747193604271628373840834231743350150806050196748787,394962075606166745001351870079193229916155906948812359461363448319]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2654185796896067781503985407539855371348695603097122320789351219900261765819283821587035281953426470876939585847448217285178391187898855892099976736485437230971651717454626712050831889008655152867452135884327613169579700637827364168607793413833787448232071267539223689621846390071681256105673185442469830541952215684115525891242058624519603591424693492984786857481266620014588465818327423212266880136161143959835758848545697867791720138154635038230066535110090132577942835630728707896783058174101396475764113174004825715990891562564927008909490869089611392745999743879306165086378202334670717910398671123239824576180354444683164490351628571301469850939960155790928652599734325944099261811566035892941736941778079076652312421310434182573387189365040322600772019131957004176028995654241284270885544406664917016230194176008851192934929372755755312528404535713014461157610961170741495225885724205376156835307996941575999663953862108997078476755648187584594417635667310930274586517978415542290333793825516140644282351242112264070505036780339819520900581174950271336234107871669229007168797746130670600164686805089599382189688178348151632048475358753560559079469648539285059746667584745814812646749934857784961404194635975660619175410395210163157812813338823080439526192594295599928965253112848870983900259198414182244065890295153480084820043674542521653117876153763801529141571226999380529450591521796233512226681622352455375542995467311520943671218887807812903388637081771132443677928085292660702099106447303514828673503134258253598827789908776847805924473201098156002307234569980934076211283235526627514552589255660978903765412174694125847187707719275301008676311438563731360504177888216077808619536256287407725783674544262429212142500276739172454050652361049980794188162161574308798359183299129460325774482960845298739190034831732932525615804018568973892604950450450621379727017062601451478336987335397803990969414656827165844985081236073503932333184861645224053450647029110307741261437545463427142732371474154471845152860846218150308555655279490540468665151159566289278472610626447390315479397739099209150000443682102886676341689388620736649786602693994366093421651816568864629967701636455098993739725029384294919704945878875167289678076188836309536267335029569958150699470117036932821104564101013125020449748351195733369653335916432691934112966438859337688424082752144724634245241865105844707517231539459700156427247526841641807118566452947559388620706087173725959883873016622125373964218892951395133900933533303119721124317438670663179243599170438466212648574659408861739193148571696859715321562013739257287103854252881615516487793111432222713177939487789242213793869559987866237434054820099584566169647596970582809126966111853325858307975126163779455649938363290208538744853734562902311877774444423662602798967744013905267311837619866699533409050321)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [220755175564851012702371998025366346478443617632498297612384971121910459857544,718431830330094707314869147833190994235456864660683647,718431830330094707314869147833190994397599645385554816,718431830330094707314869147833190994433628442404518786,718431830330094720608447209625679736351775593801382792,718431830330094715956149224378474181188450882820176778,718431830330094718614605215948305926996065003380865932,718431830330094707314869147833190994361570848366590914,733410760745192189876957423776494774265099217997331396,718431830330263515283947948737632172098939413918055366,3235539196996963305918297614433577711474095042615466145904069195004889,5885393554064135842330054442565905344295376073040755358693,48213143994893400820367805993499896580467130494539508933753855]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 2555935372870098057831717989696525714574682101542135449013902787068679908152138251062706820717965681809771951368804506625074311216363375299558361952856514954980894890640885252128912459961981637121851461920172794615098087738290526474033787117445460841530077964072211147850783802555617715249401760887450614968626313902026510635522622223626191917628088460731501405078789634836960863243770779149949684348907545236537635107103992134720045555977603440041344828426379766573525868433401592905976807470981858229532454096011685447914820812910377125222687275598381179802012193033271020189941984599200565487922023631397354526020242985864950888241555611363457081069848719770545275441910370347405754037490157765422433514232397286950582173886733800600595179460757527727256858544608582962489924753817077177774314059063687952002269609133008055778067300515380144434062629737941940432258560495456561888058686869411503162013459314286980417735978307093424828635680563946474066517068857672831324245929921581607016116462547718952165880522982144975799770590047898896441560189677988250574892726260599365284175454696863056077893634690185168257651238851317048409561673601595377742682633411643441916918793304724196449481455123846809910443225845419323431941134678891307680368464949790606288678198580382321510341810033559868748886878237021426414826196291941177724927864310133899223480200638579105230503618396821072721620093480936237356655371003000556719828731508870328228090465391188512963628703085877780355962058510184329092785409584578870269535489061083247388925023722547458152727405574598745552593704021375654507533510896341282662310971295878542542625810919609137598919959837833951171794400384412267151461613434166613153431917954806959114018337981299720997872121125548912390789857376504020447098923211509760295904156647736696238577032952643419521803777179276208667086448068330032471143994764293168957141668421997556246073863344677028955469500796144643991937535278377984337278601850089382126609507400205630193843137501962621618923070682547307928834389602903948933801940048578018313562885340431291679250905920039956414251789884679186262297414297172188343494525683836229163590398130730419404116878233844444228321695498166811493276279564409909645314261393376803198414310646826085455350082574524790623118179628479796497971986688662968919713807801813044125606175735531156527280155869253755343841815799313438947065878239354829406257082794693284510991673776807026794588010165455725422585582172404234904841151647592474596361092980144816977264350813915504823162380701095855279779174729912965568825573111236813930882929606362796572199973366150778827087320538271559217946881934253649501245360391093208012217637116411970661264961085177049213932415743944070569537100502429331800506230374730690679619695469582735282997189074928609861381090389300195074927150381493227993103168231035745)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [87699198038341639076522112772606322538505233693770]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 75 s54 31744 (Replay.Compact.unpack 75 31744 24472671915871610922275287215928608890058393694435309433683463909287552370624843170486933861714038797159080883363292061442233870799543468700314042173676486050343524455555112582821076227200761073332623213593083181426259815784314397733266329648184479432200431467733541665531699941354381801341544663899037249662256630339190606759299979604321887887335582465044499164534133377337084164925284727505633185591859908592244951077920065953375461749187324714282496)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326059485756666195925016691982228058113117782016 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31818
  rw [show get s55 31818 = 1766847064807309214379959326059485756666195925016691982228058113117782016 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed133445.last (assign z) (Cert133445.linkRoots (h.model cut))
  have bit0 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 53 = false := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 102 = false := by
    have eq : assign z 102 = true ↔ Seen z 37 1 := cell (x:=37) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 45 = false := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 120 = false := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 100 = true := by
    have eq : assign z 100 = true ↔ Seen z 35 1 := cell (x:=35) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 36 = false := by
    have eq : assign z 36 = true ↔ Seen z 35 0 := cell (x:=35) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (1766847064807309214379959326059485756666195925016691982228058113117782016 : Nat).testBit i → i=29 ∨ i=30 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=148 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326059485756666195925016691982228058113117782016 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326059485756666195925016691982228058113117782016 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326059485756666195925016691982228058113117782016 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=148 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
