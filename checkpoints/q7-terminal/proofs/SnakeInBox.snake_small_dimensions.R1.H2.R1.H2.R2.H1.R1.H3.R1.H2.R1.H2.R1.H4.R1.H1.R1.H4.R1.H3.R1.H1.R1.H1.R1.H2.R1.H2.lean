import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [52349276161,43759800322,52349734915,52350259204,28589718409222,46181904453639,81366276542472,151735020720137,310099059052555,327691245096972,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,46981419027,59379802542101,182526178594838,332092513292311,340888606314520,393665164447769,464033908625434,340889143185435,393665701318684,354085430464541,354085430333470,420056665133087,490425409310752,349686310080545,420056128131106,490424872308771,420056128000036,490424872177701,490433462374438,367281180872743,376077273894952,393669459939369,499222576205866,376077810765867,393669996810284,499223113076781,107764757401646,107764757270575,244104736247856,103365637017649,244104199245874,244104199114803,389274098044980,389274097913909,420060960624694,525614076891191,384874977660984,420060423622713,525613539889210,420060423491643,525613539758140,525617834987581,156149175390270,182537454456895,437658516033600,446454609055809,446455145926722,464047331971139,464048405712964,499232777801797,60404568135,213330760208456,283700041322569,283700041257034,494840100851787,494839563849804,494839562014797,565209381769294,565209379934287,248519427788880,283704336617553,33021399122,31410196563,31408623700,33021464661,31947067478,31946543191,31945494616,33020809305,33020285018,33019236443,26576785500,22281818205,3664450022650534889795930886238,66311589983,67385331808,65774129249,65773604962,65772556387,67385397348,66311000165,66310475878,66309427303,67384741992,67384217705,67383169130,60941766763,60940718188,56645750893,302267762492004626020765806,274910391472239,266113224183920,266113223659633,266113222611058,274909317206131,274909316681844,274909315633269,257312835670134,257312834621559,257308539654264,556419732115577,547622564827258,547622564302971,547622563254396,556418657849469,556418657325182,556418656276607,538822176313472,538822175264897,538817880297602,279308438048899,266113761120388,266113760596101,266113759547526,279307900653703,279307900129416,279307899080841,261711419117706,261711418069131,261707123101836,560817778692237,547623101763726,547623101239439,547623100190864,560817241297041,560817240772754,560817239724179,543220759761044,543220758712469,543216463745174,279309511921815,274910926442648,279308972953753,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,552017926656161,552017925607586,552013630640291,3723878398533908730531425292452,3723878398533908728332402036901,19797899945310675616858589046214825,1125520325589091331218215216968954785251485132386996409,295012731618624758158037180,2416744297419810179582448144575,372375571151522777557373124,24989077518643758166367118157287621,2416735833167915194939288621254,33798524809561835737295,2525695103050705262469591109847,2436495720376259463441191571672,37635789718500081963243,33797930334414243959023,295011993694757048844161266,20528215258356764188438848204869878,560802207338748,3723878398533872701722058199294,110876004607,135204780247999487831008955497707008274907452805377,19797553283410212199752756032049415,162181556497696458340464649410822934795,191337842970892,422945496532584198998641704637643305058790664573981195984786919767,3525793483219698919154666082649,3367464101453068113964715118940,305890850151293329282339166,2476144861367694263810946142566,560802207469932,37339525026180752970102,309521760167618547120083321,302259497341767517918794107,309522645683402679970107772,309521760167585557207355774,38075268793209763008896,3495149591802810754,38960820608330601992580,3675280381415920006,46712951178,26861305980577678692747,31583672463447323906444,31584104822205691007373,27451601799733551108494,32173968282603196322191,32174472685761461817744,32174472690159508328849,33059466045735098388882,33060024498686499099027,33060024498685962097044,26861594246142497984917,33945143970446965805462,33945288098829181194647,27451890065298370400664,34535439789602838221209,35420937552734740287898,35421207775309989286299,35421207775309989155228,120960507810205,129756600832414,129757137703327,120959970415008,120959969890721,129756063437218,129756062912931,402469848453540,411265941475749,398071264547238,398071264022951,411266478346664,402469311058345,402469310534058,411265404080555,411265403556268,48110946171231213261230,442057099481519,477242008506800,512426380595633,442057097515442,477242008441267,512426380530100,442056560644533,512430675628470,477242006475191,512426378564024,3927587530309964218,4215848693055984060,204529834561981,49586865893890972717503,191337842971072,481643276636609,468448599708098,468448598135235,472846646219204,472846644646341,481642739241414,481642737668551,423142632912737698654917064,33060583070399651058121,37487819673483569205706,226526510551499,222127925072332,508035851194829,516831944217038,503637266764239,503637265715664,516832481087953,508035313275346,508035312226771,516831406297556,516831405248981,37488107939049464074710,35422054577399292957143,37488107939049462239704,37488107939048388497881,110337102298,551988661916124,4630248007552471518,2476144861367694263810943947235,102284038629,10385831804612796554405292660101611,424462765625837,37783417958417406104047,459429742229202728121930228,252568005337581484426898824344882745850,424462765494780,36750364257047624782335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 61429868930926819725884117223369244087975183884528934980251271419599774181860877496312635269549710371703420853481576621558508560524496395510767682618149102569182614214465049788147135127882458890165775671300199879251686453461459197300894513833105463611030659528213305067438729154009664281351536042389039617115749041377956359740268791189547762309216902941905730261899260595835668815951578853443317074496709611365110712504773345377328011942575846421170808298100976068934794959828116469084368467035503531030722820168719970268259648259450919095825621748806945495079839053522248530983626431042035144501628737533580316985647142857676963391779798766122974382237115488541061634366012964552138992958719923546620241119657102254064532305401862213923702299415169841080649588463583165418763427438230831073124022840394676225610527057096812586777303728485453578881079874218389533362080719770620916457444635287357459561917202673791655570322770520076330456007160574406791324742843470558097431480544135833016818789629675857464339155679203940412544984471572549316903136205365496996383696650643610852068556943093738016904282017079235215411786159351978482321398672618935602356209338031414201848236420195167457902077314322380494073109576019916799752658246124015018637867384272775258377140550764332977182938538311398298437796060818062999149201354748301701066383281780967261798182464159507543226922141445230905594807726499551068705412663083901202610408160470595527840371400753211941344386805392739495937067989094017381587991121054818743851188253935009585498155600535036347819851089564879337813162985865172401070344908479651160354006038892265033555584412237775552563872614891037915200656561603139743026217145319977454169989456162780655032500768340919553890808609169311968262011910273523080593925916414048139605916181305078607343995066177882762689323846929463769958037388086542422936145497437302466460436162461956446459125559121826662230947591278541653387479658152090899184004546905731181650387527240514711379322642315128041628606503192283304863604453949679211295724964422623165858196725643977076988708858302692343616742172261289352450190869843326668182250840591340373618692171057941760171913933285107009005835806080304868529287707642773096684947523311816673248261605938344894140615131690904877858546637371365961903886510333282620667104454164366958393670112346960611044101319975307516885492577585084957277848308670268023041059021049098901300312799417287788443985864095562959270282601500750548991459178026967513722487861799513398879003364902439112508245767688161267284177184924912202435559607940390097693379785243468261237477605591763557377125356547074895814053721543879688658675367436786100123846621038974039882773250713651016494220359925531866878756021244906638997761668791115605698450161672570510840581350401561775413917324280568311372688725170247893509489501996933180426806477666655570496014606551361910092358808374067884971690390500394870170935625788523910881598751948566275472252209765415891421757068409367868383249592794215774106760296849792844625933456231296121671705413948248678399466167751088293978876276961220778791677586465340703939601359081914382410234538105884262702306651848976615588077673704458166621546198004321071805665764764955901790912141460182909247686419478948381107323571742934892027468043757280564842092830335320580819755870909690318332010921970532741154481584262294328659329819023581224439395931459212040521720997927026939570645783224648735207650976166454804472312263950671299900009116456753972839026896307125530695823374161090205321191118873313561894212836766676518901224376994037844809032597143317168352698749602248883080894178385145008101988065925624934497266408724467293046246407721710733000392960196522474385827823959163906389978577670005362659498447797531509550400006156323245306522516019003596719038116464847761496808114687683578729709300040415792698032737568806336784773506749768680173473643584792915577264984124841863394318578876418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535602258997208576270645039617,305894981898014571919806980,6277859095045790350848329217296435861810161489108626215436,114634297869,19959802656719111316161719268184605,11285538359447847526582843707624543459730559576,290177174923205966566691417,110875611738,3464769509604656942859097033947174447153208256234473791474930113876654,3367337155829698741366789116591,3367453216250228667713392874160,4558164018255499991,204721639496670498505683745761158370012,6130550931679190519998742130196315040893330976712008962782,111948763871,101211345632,696978715322273213097510593123601095463650,115708039908,3060342537476944929574579081958,1904777181687034810736532799602395653392612117980425596086164748531310640415806236,2416744297419269468320873190175,16771489008520699773934527769388038770777690917,24989741192331213057467363187364662,20528215263192024294679633137406779,33059466041336783442748,1904777181687034810740550340887439598227775382851274150416495736150175403190686562,376077810602866,305890849557049109738230663,4233794912984699784,166168915966490290139852170406266737550,305890847827435921559163791,2139403411345411222045949891472,27585275527173273435013798521607057,232516745811405616545477336534111279080538986920647390603922975570256246772721,9244770461431400340208501059194296554440826234117416424447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7155970921673009277847283075948372472181649868424537408626630435399967169666358067531607896693296404767650710998540377557702810825795800887423004978609147558453700592466534954050725512765771949832943534984228702866570618128336054101878358198963795522638073306249549482395891567415728909820014174255843718387286931478554851975681094881879991467049753321187833938445287893900350820388202083948201369007980607277403903664808699142114509135551176809787370648753220528092723818325138359891822334244527004103054839264765114075275507265128798060584936251847787653176237264829210736198707734793916296119332812605996651136315688030644928174323834451098662105420732932171576969698608247546019560832343392164489173261185102952881096619869158745839992366832820712050577426194243054754441296485460546420180528490443626255815815686839882343508127548428701619296449091946929453840854338369714127472464439065198353629019157411232146476639894670448885989222678077310849865392383277741751843849714974401087500895203445109326392474731655704007283709765693838239390157564303033673174187403072048805103800710438783262290878989575969886453680115733369174982090764038807274747370527138770233802767765706160107468682096275381359250169908585540092929632390506350608354351878576733857932295004600740530031011986971965569446533175234260775262664326445117532257490707526136804066134937920376093130554029955296284145692801256389237008181362169784456522221680491218910868483155016113660397933845652422521293908609977302186465482044528421440608157226764350698690159975875529340073228791212971597088159412019605112555842347664102965934851902352816145630136124814629520766521942624503798455767246685861198798278887847078414388304749308917685654368604677186353436090311763471135866145248406890135368640745798001819885757870551346778280820658505956270725348021576018184708203454464053405087765502337272779319687975187335748096887007248450767697011236790129986835289864224379505593153276042424153456402928966426444045016528836169686055108019684222661715078379356228482722168269940545987781011448671065062304330254712380719420424200606139146328411094531493372665204373169995161193602688258306899863347271410356187032531135782920950772177717005176811935110470325140809498775691647504931738124480690768860095231691448010058284028813712329326806358929321584776838407881178815595392425166826251965444503157491068034854838674793232467317024008927291146863662601167857412966068241564587095694910085855999011790034848535882711124085643160154297569288605069942168304851532966214527286517618772557770799816417999629791277229342442613122311040740882002327187708698599760822216106438453386206543689365436454804449253806778937949012897372122158641281391286399286964335410161171142084839757044322575283909127684738578131978026486980286983006055620911262891086923956997039550251576)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072948,101211870261,696978715322273232442242402471338898134073,170159358411083247937815052924868105274,302259497341747723753034811,95841588285,658863766345693713197981289656494737462337,389271950136387,382673269658703,170160413096382637824875289554914743378,297430878387738208871060564,91546621014,297430878387738208871060682,3367343204000643734258934486219,257530865491579326502671565,3410844678551382029872826703502085989773876802938824253572243017077982,33060546916242468639967,112483800288,82955900129,631625222361400860412625312357990850499811,37044485240394988852453,275159607235239617199951386381386388715,309521168916921917546140927,3367337155829698736959615800576,275159607076763946997125635692680582403,2535604669322342036312996517187,37340479534194119316805,295012141214655439283819846,766340221116957780461222520467157777075030436827010463,3297006606999295392,3410796953896581938614875757504158143707380644180604598370091357836729,28042366043830084113851,116242683324,3377240671420984715371491235262,30019174585553181907322048366581183,27941639600107086391155737668528107365064568666162071354467516000345429488,1875105453408315828983557146547520209975664538714582793515058643576237727077242367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2821107328156517956955225614817740297341367531221415713264233954611635928243424657308940722218012299101911263780462339466794589553786065063101001907233814331092799112939637544209972373594232447142336886637194354675058700223818539072519197687401771236374712071346756467359175526190598393326694757749883356613364875425148247228703148560047307985301666170980661910497767205361205330736139829282430382128200771566429402376129240809549941521381170349717000750926839454206428593291274211548859735637471703312726360988601070778491937636953819971506646288505308475052450949287655301681524523670717626135610821528865807096183614072858764265348244503098324156368628848399279265960884832188368882394882800754938781424007481519075410337034924246897204601575491770723929552273286038686700608353281778030738785133408197059237295340650990526537324530052565868135219448380828861007954912003208893602633540348773812686878606511321356277643069222388995880091532085214287426283943432471590014222283913984560995035721600375310344584423701621705718006547467740468051771344527099701165256711610597243197996542678596920986055011245580867150794345400363632305984082352735877810275906372598850447206098848182665900407181782029120979503530584216325282983146890342705879174089685385174944755098157366717367418063578788300365497914199723125764694531590934126796896985822830557894924613364997857539956402620072117241679066178754225233387355973825232345492618504762477421014676614882582180013999886144087051774589123497954565530668334397318129652875265651732893255191107052096620791128649942369251283505303185749084772165630020904728091669383174418075722166629885142233736532998606544730085497308751238141816468461282538806573828554230644833102157993747424042922496139641134813160171872797243460067495855689526354607428949056901324326587284525607783914978051183555811073309863043505395313339888150755237226171350513263972417310779087243757273802119581327411729104316123692292718938789670111746860796880663026213092006768323279366107530093798671786078953054834464709200976290048561729177781662764593341404554190540765957158023346000151359662907982881912252429171893107523453908780120600546699372424010229476115853408019263487479385943179697812524694323739197482121888979073842410585088419968747004678125791224009062632353059754440412038772058328638887782553764102104108643321381486174811878044302288235207449290047724486227556810182559638051523311592624108167177292220781924232209341210049943612058987809608126198059789054622938695240210160765428069826431678839237389585664235848954008094562791035154656580901845270070794730733432865064328447779584749129767078920921237883555303507996084545411946985252650381633760728346969020202032623411003369441032099042689745548043393881467442801175390499100431683360214147460010253273218423909885353589183192587200396734177496213)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113023030882,249905248999749882156587609855086532211,19797929666754312025852861617870468,4558164019866113670,11285467506272755901037916843954420189208647311,3723878398533908693135144031971,297430878405763610013013739,37044485240394989377262,295010370147111172987033349,295010370147111142921770758,4120019211105230444888230467351,1911609144309572045046792853296,4060590835221856577763650639752,757356003437373702545464657412486153435539657276168178,305891587696797107715479542,110339332087,101211412472,3050464403865887000379123701753,5068886334291275675135148652189965740155863989716364923838544477853695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3089489556233920349964144132633033881829152838711906345381175356834184077357236006409027578320491453261296732856592629723432185203386975403108564251270707557563712631508573332403339519512269809489019428831043676225829064327024504740019938136186993027622309576332056135066120056608556293887327912506239189514160246967178051166635707100675477009013275682295289589177796927051133383379436904598509554758125382560154440385384232721423278237577098009235429524799215647666983858710163857557264889820316601961539523317977379054520599696859202666183779640104604610868837104062388091883286585123233507081966170164338085021574337028390010225801014678455051735365312969483015949899876337142945743145312561229292726279662981039702545835463734595113206365861810421433045058802253527693152518140414365649499033761722380506194900237221990056626536389390466310426011526188856793521387867901571419058059933453258948715190686057277099026740011312061308036235209014912986375788914474390272453015346195160698332938993489408421610044675679206162006668314052805598543019228050195042948210139126470388437619858200891133089911614308470893313632955979106819080704962788222450466547841037033520078578593878730594549913141318265636718682744952157323000541047815337052005557134041670333499866899065255028130729942080929330607887478938369967229505901984739679228584738461180928339931000747215608116061146579604190094522579006738895415337099749712644244866392565346762313278837959126392419511398052386513917605572900751213720956059827546537798009238626294250071308436123666142259455542638548042093419407579682523869119915090432571500576523378654060156401737784031535993679456545418830256790700837968704259968582303544953591567081539662084666612773912599769184967732757025905346826325214323704157977013560412211680152997147148684766608361944482374610430116663020319508620629253768058206903246138870137841102413819578822023327968602632633351786487112945836096103771556945305265224267121567906497248103315576354553499383157545151683827171586167394797584163421786315611813767375571149609511342038822849575456923689525570443800554406745772438837602665916341995930988102289410278449419704772525304997419519286468472142815737980571035802095478877901657621862825865881204857049339715287471681898162055130370629289867643847924872281360634455538447790437961687108549269683290681021741523241205044348444240214273499288911002920777247888281551000077581720250789596889702920568649563626310568339587981858617018929676044181026513136644940266321811103195218059320859954345699064749729313254454614813954414516113174542922284350037150686766644174256271827553816421376974462387300760431544763421359827446097491805455037740689485690019091811353302356230992588584645446287810070705595026015801613317812210726112933552590947141821813802407129)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36159041524856930900056,4558164037853321350,114096838796,4143687735260190922,285334240503047360043423996,92450684013351282049006892003185265660875735210274,372367600248352166950607141,264782796933714012697696550,3724005351684450394136693709100,3773381483992360453135567821101,3525793483219680904740856797487,284125610047548079492995377,3723878398533872699523302988083,2436545287220325404174139562292,34093060229596624230711,3723878398533872666546276145464,30506893365324092436534244784478523,33798524879930579917119,556420264433984,101210298690,2505856634630960262158622693701,309521759861241826231228742,309522350427382521453517128,4090301396164705704361229621577,110874171722,84567300427,37783526084392492177741,25151356629110853625134670737611086,1029092311432568960873129787233581675452757,302264220284744117965887830,111410911575,3080142315842685162934636976473,6204260380158742260332020852749520131164700673280303733085,18337378265199348238056383733438814,420059349457247,560817235499360,3837530919917459810,305892030635153148662323561,4125668937894861162,2436545287220307378778097260907,22717170371062339221214503979587948,22717497187232710561607077348383085,19797929666753426852461062468540783,2505867516881636036898039404913,11151646761348331598317585911633837668342339958,110876399991,102821304696,3179184782133857213496648735097,170161711527151810058284479078405413252,33798524879938096109960,111411239305,111413270922,309522350157115935939172750,37634726994360536996240,28485069856414278293905,317307355112398261891014468389279067047007398534486477,309522350535468912777796046,302259497341767517918271951,27599103485792448584152,305894539031988820267145694,2416692307115412004495775013344,2486010904538577139145221511656,86177913329,2588462626161753316413492347087118924824734432153670910032758002293247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 286259083144253638552567830933472334537696515056694362366902273511640462475417704013795455805764939565682979348353345607453293069488451460986472953354070813688866388277486991084975279537446070557495228856525776773125904812377987126193531645023430933797586005211947639734562541387259676615209198420643712182126115610796453983721123799920292250999862818999727376284305706399686048264485500488018799863277895197104039502661398662146614012153812140959856979582057668090638221178874705038263967117536851747173858563482790693674623501394467957525834825911832889135720157735354834131952143901128938560734031613393868286919948762464168102118061460999376097904305078022325084917223765960925945827719340813861119897500403697736501764570207877495123224982240959385057325866328269562319683930416936579669779336552753878845903606866495623698208015977548210738846019865342219456547006808863219286895335483024209800399757603334878224835909914304687716905326719786052158191838067542573534868292892414565686453588038496132724688891386899019850495921665378452893859023573067421849503490120305739476816668859274359396304128064778837495640745854642336951178679698815683322989967363606065060686552442640311148843847512467333786329128468749615590272437592332270425222962634845580594226173041046929167919971321196004704857842081605659687221956502650379157265414659990252662343983063520961889168809646127758382146365833792488592970872669777030658112031009072444208776109510130895719588131814221778870026956474555347989014016815339803379814031012012770029769388608315540953000797996593035300633881257442086519157801167637324810142800900750858001246964476428804054149146285379257778789755877340034410489911634524844146839600026704975975293060227452898949552870329908768469555014342027396858829951842169020287085219760430529691132675493661218114651389516624006132235509259245198907663155035792046913442817779865697348779249840021840412406270211375242284416225106928307083780330478675012947871428999875427669479075635172630931263741962349632494743849029328751200030793299125449443617361751318167998952805795889210879578944276905648310025631750681920626792469744829688417131206638755582599703587596663226814621770022344810658778204167903764518125297205863573960600011513315580698589953267637123714286818084468916344921674254262931326687887740938842402435379497396509730972190594379010183561446401433954114227758145259956401761682313786734374804750901770717325937413955374617054521299203738399932264622008027419713598274463603473540175243505652258945344164507373106511185454776701484671205437491967857554071304132049315507702426176480251325254108328475757103474279938100288349979851221096057839614855637033211097929224651384751937172635402182806391016891529029323233410328828344249539837413592408094806289334016061007730261632412744938654228398746085045344011669682283817685922620016043361890523296728593479506718792245891320516030943062710685487148498924647916752665145015517374238557524)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [664309609712055054976368295504261634267665,10304078169458791172989369095232020,111950076437,102284433942,302259054493789160862652953,3333061792832952862,234558618083362594858605092,37634654943363300268592,92450684013351281643338892889523291097532323502672,3763491271455589190032745699922,27009294301716199447123,27009078087144321030748,5441735763314006054549391839901847597791976050,48213070411175353381164875910373229983473898253275516086688387,32322497081878637582980,20284737199339529108391023922518663,691536856232068149970167837660586129234569,3060342538362460707106332809875,113023687322,101210692251,3179184781248341435960600042140,3441161381789244075,5885384555596681446243182304375584299473811875186065185781,115168156662,3367303305168825683815955045368,36896965337597373914105,309522350535433726526888954,3724023470665280180544914332667,30507289554499599320766981722610685,3873559716936424447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 422963262617107561276738013949867434130982189127530871213102681848689802807285210571112436133968933953303627139977909434575488624740548443294721261501979200018206868769697510191160639728121476700056297567732363892018964065664101324457899168398446700961466510558895835551282476011656490263027490651190204550129650733044883729529773025477308091821802252638580454678187962418328147730282487313346489328413004330665333145250264709181792541282754897029803321754881801491731586310990423474351208748216445345367340724315734137198701553874694118578183063599907148498647246299904444421257646438410398421489687109426504857286534902021476073117736887890320019159258264511350829586153442209701361220413955869352833399969884375875801125091917806901458075079148904707646477247687730956991044121429553681439981822237182187161467105262371225222324778078490218620901864810104178664338237233333561428597068521611038632203853634757040527873850688193437151149576777814962119033115710248524551086058331388241939367292852569687065571725320243706703771726888542234558701863963311601290467452538713830348397406019247305292795531766050122685618198729713335886997948437259965335672390496518413178622557877412986103272376793489320191635062894527518299373131585803486931354252598339911951369789770781397271540886153336309117151481509571557049105997742717139686177767811408905956784489303522389188599814560192785305319367195990599468280906154562378691434287279939395667731573538599184355924533307391518277013443554344257021457170017124807676699361110231647323829411932280317413797355966376740872721901192839363410622286183698118129642205275680181911349382308849886467382152837373117542719599240300146966900966370638420262510102058807881820889002563323466123441038790258843528352196688169688382956047252214098618721984111493918948381355517700274492252955702748202447991387944706785117891967084709891321918678218122248131070760752901880930487491424651167043324307221958099520644966704952418558838540224092383467872480583287257681020190241522728869524601250739878698213790834409701010927382802617693068132316271790517565983324715978956454383935549923285881816119674942242581138855361592638063264457176687636697432905045156229363706236154613406924321593222402683227813934376956317289747983527741600908136117700962517564420310356654287814983489977380732440057826366657678349729948765587872998190854867117308260739028769227776554307572852712407651933015528118690257568024980651097455334699827972091429460149383704769549785790441568813305485891396585306301943101017624876686691048224568751364543648495968730381109466300006595954092342578172259327306222765230671351302269637165213996971226020159626388793279759723771598265918412337709776016476882380389123499746698785743753882602845720875396394420995177527732726136988764917011201443850207847003883984920877155292516332450116597706603822874378428)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [560802744474625,4486097646648499202,99600735235,3377247933536326666019334069252,309521317409637418506394629,37339470982985224526855,4120019211105230444883934452744,3525793483219680904748104555534,3525939764424445895595655306255,30507289556917450959996240072023057,2535609513438380739717872163858,102286269459,302266581756145547311455255,302259202175839138057362457,4269924863460908058,4630256836665089051,37339470982993548123173,25962742190879372964783418978081831,30505982130228837687531035611110440,81092481654303595578169957947029298219,103895571500,538817878301741,116241898542,1125518863953649527792207782608148443378821927966350386,115169991749,3369075193469049926,1862074615858022669599455452231,309521907741522755330186324,2535534551182082530048075471979,3260977809441561708,301050571450086498612485241,525612465724588,14929646220678252659882457786391729,525617834433714,4558128831200369844,372358007887384040822152390,36306561434251078343882,114096774347,116242881783,91547016498,36749283289817326230836,718430731884360528105857214889597692770828602346478959,309513495017344054816710004,1399409255779554689429230941960204286827898,3477168186423909755,2535534551182082530048612277630,302264220284761710151933313,4060585991253355815747913457026,112484326787,249904681062567996982391918669844487556,3260942620773981573,3477185772706831754,2297839181240643429174569278859,309522347941096425349848461,309516889416123898327113107,556420262862228,3050362845242548135563302149525,309522350535433719812595094,20771713134087214172995318522617243,36306507316255201631645,297423793991242611088367006,398071260978591,114094939552,159526508356994045400683799321101344164,3367343199720872966578720349605,27586543299884011492598830340906406,4558058453864947112,25151356648453666738968737533435305,309521760131561170316041643,19473411068359431344913098601668014,110874041775,86177979824,295012731618481804732931507,112484982196,3733781910583041524623105072565,696978715322273208258412699375977610354102,295012731618629172310711735,276875449492844469414927800,4060590826956706340654743363001,279289906678977981116521915,4486097662754627004,308312833230977064569085373,308312833230972658197929406,302266581756268709793832383,302266286428096384206183872,36305462417371856412101,3525954288801622707424866737607,2416681425749801515345052081614,2069045076066631457016824010853710035852759,398071261109720,25151356648453666738968737533631961,547623098326490,57260711428554146192859,420058275716572,420058275814877,10385792149421420763507960182349282,3410828214867364177739740223449998140209989218227001198893527902854636,3098698659208011245,4107661106390146542,7601944222913829332594508117962442813245319300925774274047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8018854698107811675215707940452826116172430169702836613012882520000378722229485223354535950994274448044776257890599202328059188986847656275461842186215645808942769281017183320639912164602221151367629644816458770419467669370455790528239590803402776159025694338980159909363362843251841084548060499686697995031187177160259544416741405018507563088228021354704224265430443154700057126220532942664765378732152632355169153804973784090913169351571068281711716697252095517523076000141193489877669227183008495636867467930318483019474485767304765006683877526841346514601717940504908611306655273180229123015331038445909418585354987170383958881204303393102110187514398764008263280760399239681808341804434371822137022427384525727779114021503371347058360967020792522510374411549994262134677004004993645786969340348352031709401748404162532763179907827325852783574625297306388397497293537354173635777398792640024907545853445519950019009585256818804715484273909459904642090533886507916237132541488549142465035362409770909048765145835355151605152264225322830617442600097745358735989220605717733793206677427849918947659602613017200056497489307013499387099629281773524029946291637120535715136682560315398405455582999559113265876332631852173858537351465420275736905328594258049195843355628305301484686628400532488142954502087667747057221551161157059199228660456489885887152566203052046053640003649734086677139248448196837705191331614660167138012792396877503412750564973006403121905489259281679591763222886978015951285747850969826009942302048520143622132902826074554677963985433829972636400102654378468956199261685029329303684895213505894848236764374008321552496525191848304083280073856777746971813320480427058487566118005808546228943451757772414143789896225812548995668332293030787944782275003525055158634111179243572228698714332628252472465933147409002572876664482741587389190496536455265661288755415581319549183364248956606867997098989517994081873658295388669877724253291519079755108788258503942701243684572292093917350355175771436343358042067294795598191578381659875434594999544654317586028130189260559876021565926653400721291997960229700913453204442845909401738056103048299990757139319299821126327489184582626748250442102700044075059369802185766551694769396425092168931881115516002180223136543624022088177663891502969842911470584290524987100737196939438464319613838430809674892385446628820097581363398983453186323855807653151171298228726735550249923872507830961248470761550322443473557851006802139977401345982561080204397962267857137975712358019366966478940299449014679659903403647118178509783552875282418114727708369386511454536995087439290308014257744881972943578903918862399718139814175174740425476158584744133950789522520495301041199797359492652009371733977302852059564017841936080142709462376524022232478207291795977839641326421810353010242716361489585192525403738514870067984855190025799390677900821146334868897089376679581815176575874851850483915644734084204576399290621914753394097209981967454236671983991373582716749257967107828469908346234001646914755327317949264767679980866546329888390729402542341289538390235270862641299753051128068122665810903046307810147903609739429418)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [424462761401862,20771099040865178006999031496318473,4558164052885708302,162184964378319173952458463128876817937,2505867513192053008590448139800,305894539626554149828206107,19797969280833650696543419292229172,297428516916231213524131382,2535609513881102505116381748798,309522350427380325113798208,112547045106935424120458296917049198315962108616307,3060334074553449714211733905012,80427868042682279378929997840485326456,2193794235318894378289658209362915521500140265449455637842088622459700222781988479,3621327334833528449,25477212286176588612781986572213893,116242751110,309522350427345136446742152,29045579300823467150449069700456073,1393955435828610857809000506719036569820810,28883300214535773545715035251449483,3343428348198482261176802491894564847967131911074560379569936022150955,295011993694757048844164909,538822172090158,28042438110221288939312,264782796933714012695502641,28485141940380487196469,295012731618618168333967158,229723652998956975299305272,37783526016220892438331,2535609512847130060672430939968,40379051259044779927277310146653529476595945188471842762530707,227293698547961409457299353,24989840239634091834669517110910877,383170293469302627508640761675233739024321238272712615,2535609505025602478228135157687,3723869935315031414004725882809,560818310422458,343790455058752010383136008514933280676005375642168411461119772067503076548578,76335540641417213970739513053668540485283392392984842696826868,886067531551695749149094156000705410220664405280104440,345608983761645884113689206208971754559592395840137921875260476265745456275455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 198250624959667831315358520689961820153988151727854070565398881755483799461311214905718330772493694666498455859099019629101591787704104708130817772394647772717391601519226408980340141193628470568813534253467108760880335386101087898515042499099771153002766678101501196712596060635102046617638412235134046670723939375303992216173482833749944717272383187330906819671634292202574947047337616805975080552690712205738824242923648350602185632606685766737055551930306293595595413708123303905434137643505327260835471454802463696770284692764752343476506813058868215398383157209478110879623739170230228936081168618212541954491338844350174773258376889085226506934411216716333744691998595529246138988978068963562225184511734148614216569076298796470963425209165105526518140366599642453823646957242054352801881864857353355422921406832637086151736031549053129186599232801993886525996211316627947857201936578075426085745933561694549785486312526154176083266810982689565919568416821844412451344797069534355659529784231869135485026543630492094759942312296398509854040717135167680916756230296952511484608746907544515322617069368412943398776259123208208475628866535482204807658344436126367214090490079879406439103060004719351242196541610674353252368721930086600416656059334036170467634909975011088158175363295400597691366291408180995875391520071632691169355400632546636551166802066472382549020832088741801900080175093791045303623369342625520458988067413919588266627525984065273824905975275249924479898138816364332687588083861437759308583310408388008049666469259187961237074352183521350564064366179371820979540234924348556009352893042821501346516637957871574068790890601720295836340011174961738020350490557870925032872367729955388746912026937034461307221188033202890685150076422112426312621942121208789635598954129574005950894720106092561539137025142218904125668219321124748315373658833865234785171700412961792467850425397016398417910631649666943942295470922479211523533189299267658404417109148275022905760443014200999661074955015415483389564392652315658835854796191654892129314334043170363331362281917137229212254039943122234310827432580008973995942824620175146922339330905249998518903729636912417060709256513592217606817170942725397034543126197548801375400233937854973438981900490212182177561271028272695492026164686715956004179279718155205885221979216460969584947419364611915689958171693804072478435966934894512661405112495425503410561814294229291808505838927583780141464008306472761995812930180562698385910104474870567250052184220174469246471522115501362805950907242310252454517887677623864200514781200949999168032539742124819532073388871870083806785419542161770676864387394794202977328344636370090484467142900702213439985843708568777259292137006968527050353440257652437601891714754828058820105612803654164955529912116524102525695589182868174412883183191481413453765405468185247055712405311860583819904510)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [282916241343917505790713958,3733767402735228284338795323495,420060960071784,4558164052885708905,264782796933714012693471338,3369068582705438828,10054110690214818373734791190787273183625717249017768386679,1393964741722655566853817956724445484687480,101210366074,696978715322273226391857163640258417696893,20771406056040140319321290149994624,3723878398533908723922275442817,1393964742534417457558871813326037928648838,83493167240,20771406056040140319319091126739084,658865096222746400382963514737704817696910,2416732202847744537838707056784,4090355797825615492788354883734,295012731618618159744032924,111409930397,389273023881374,2535534551182082501458357330079,4161697735454433440,9087470332275108326302838331416739,74444962808275883649871419393074929829,25477212286176588612781986572378282,309522350535418326652199084,49820964756585393267524279533245635737748071394297405367886028,112486949069,914759430151673843012253943252513082384590,1393961414839543386097941599314933655019767,2416744297419774144177620951288,3733781919438559667069225148666,696981374102832885620882680437318565535998,9318494858147334511624454126117834329485202790452313071919,204716771243065565530794877637966471474,37634835091749662826848,115708174689,3369068596664082787,2525699947904505646831986745707,9220199642193337467432902521703137416487958346230148145523,297430878405752606573142388,658865096222726593342039800743729032372599,408133343286055296337517296004805289128049698678911671745997676978,31436801094388406165939,28485069869609223135668,3477185776999670197,3733767402735228284338795848118,309522645611279106643567032,49820964756585393267426267577504901712895101986180218969891314,83086567294393786450803829394547679736,525611391984121,309522645611279106643829244,92083560958,309522645665377280707011071]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21247134093160011273723672492556639148486900222674756971318978174443222240220303732035567458957371887032416696449207219300025257256067838966543104593794306685727925779765268340342687474412820143401021446463832435526030070924094706479173177572805145588035726435920960374351508442455168502544775838011996652831496638390763202040474849652112045859522975671385882701082953860387506636956559144854901062676374265788674175819121856501024428185899625363228056137415684357395920241452375430948640358705103038987802533697584562711435125620603024898372346457928666904732395614175378191378669313456124639629601106159466275172712383648539250039957742725745907716256502663256140024819458918680981268864711576684604311213807638316253124752443967292698142986487546740202019514793320948214143746405481578410665382023378894006554480586522118096916011026671807357319821967489283874504465986365530027962190451300451848157593709218495295000196306109372630759169698174137596307354220603572402780042190579114611218845009307592436860139571810146733427801932611199981246338635824072873378301627684942485738010320420298426194621547946385949916753211695548446618409144536952859077698584346348967481560391891247173496991149244250850249112047415915986705129615514841653701882090551894979534516533331459019357738739366494808049076995385293121235139163315377954397811292071470502288256131090563126217646593879203040205334355900526674079279200840207255429468582193428177634018331507133865772003232152285143569639175505275310689283663152848446544768708623733273760321858592274803645067926243021013184359921692502014895102638865971801606702064789203755898961791483593989572012632078141358647616279100400083940883346878244158532222625289048010110358807917961694860359597751467211388538041903878190293545554740336604355530180154150876507656105407192726172599624734145105585990268082184721632225638505419949726465878908326425371374884498839193137927663683559653644488500314988929272329330399577517170070247936165278691436697020355617347469753723921943710155661855739092615060640885411348229459234771694812672296702374946123876356337857309914041476636634822527818387604390719071018839976216086063399901597947244018399968445675506291200686634111784371216738077097465775610738747305800795378028292411390725217075896653465629595898264739264316261440447295554691109510571696466930661708888688643553143120530569260179646083381616187433527775819274251861528609847313089960319058842292168957351740359152788263179033375656793580523271077237761911516472694375361972776121948190634126857258203596384565512880229671519715897031886740102893532075764247467897396043965254838994996789726822558451058460839821724213450446052064125429541071029700918336877513342212229381782603932025502143438353004597617677928267509434052403040799137704737839260975624550123529368366142930789981930095987068500740973055622620637958345392042593172006503375775839892924628288157346827079177142435809)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522645737445869861216768,295005647204097173703238145,9087519874057114703353444750139906,2535607095438122463237994521099,309513052259448690256650916,757359291949905724411261166219727191286534546854453933,280497946928769688545796782,309522350427276938000343747,2327600523414226899289187132101,27941612640160419240393208648916726252836937526692657820971078182534816580,92449836182091555291432708168131555773008491258701,32765291012639431533391,28042438072833595482960,27451980106500565476183,35126762484450406376281,3410828215470162220519614797489197537981018973151086605404347514659779,113023493060,280497946928769681029604293,8361846455764887071318263856501498479228954665692682658775,3410828215470162220519614797505544384035441145385270988023253202543610,17526131397443860675109434174415869,309522350427276933704852479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16635916291684468855477122725464267875509998067281662112059612587709808029932364128325917037038852292268893632292628151748078964505204060164496050359987762872894574707712886167671681638226424150735622671523256689523828366528395321153493979036739847550667056452550881896072257158612070129208485782610981966021441408148606140906757270320228988226748977170294482805868831081500537785386871831828212391088311529008959686001180394138454759205077718033901018224978511354377677845428730153865150878259841926423968347231612123372538225890591546832924151202998443891323596534493466643530901318227945175687339239805843745054705248587714827947150074775636231697653511218004140713524527856145096317944234622166190821577583930644604015252529897350799919426386760190210111753793762851791810016144837575685663336555214161694452587030705684126838449515106029431405246382250193700937039751621718563566523996766053470747287678380288539497620333155197377031207338963943717565671557243093553187137708696208423127631669918565276399676222967494426948037229948470072886701682819439295443073370356376868938787557261121784216890583303206713116656944855689123292422279706921050750856255034209296307594422485848297106544722126637225230066662812895790956989590328641237296717647300568973543287130062783659543155992931162918230854204887401558597586597231435363267086409229468942050750151315081027397565337988563523988999372071653824589219458025530860121826250274256085712476780793738921137213719701871164790762098601867142398303393864604395810045539208905059238505915900292660736073813663610612746621181050294154044036733589712382349965732811701005159750307527463416530279414724544526219719823680232769741404246803764522050028460166895642864558938561095660706597794087962023619999969957999213381727062802903482001404060306167059303445467283674169761027892257198133996023256636202628847824112422265574542746722998956383906972037314359974601620588339313668969765280328335820079315009415860002223786857360908739316835248924354779682698490506372696937377403709641462638911151038591909079707793881594785917014886956840191987487219093414822947695353987065268645158888390437260681223204114073979421771203712796430188236702751357879036205913194226179238434561092905556991782431123642896319572291576449654801638507765662847208352166613550542105311763174205606276427689090068095717449592881742225092865180337696102296359351693936209642280603029737803875661235760281645769038998647956523502036374132882260091810278452337597686668723334473649647513801705219681788096719175639543027574753778877113741105673091306652731489375546915436465166306301134167721042665488218539990415225673429267865061890638994892237494784823608597398330278025633799465535996324939836160293431697150385899934138134333476984044686440642384406237558285812513914903381611739952726500)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [393668919436338,309522645683396065987634228,416360866146260036684523290709130558627580335264932435645493585134,80425920792703791749186790071731004684,2756530658900354319,2535607094700252676099551634787,921985396192463806251533267818976231068437240087487863,6277865082452622803103947752397358249668640118053339374986,37340191385194177602955,11419370059877689411143608228974113613646112143,421299992220602992512157717303072664634399343217544642624266773910,3437809560927852833856728946776821684032663185900908049398189972694434,20284321210376652166771614761690534,20771663547568311732479262788134313,112484787640,228897911658028410240036105523296138535840016739517190238744064117722990945791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 723747902139756270414359043777051882482786772625700354552230340975633478071531488226962324046271823961380824637080186988962422201332984354234510147499769512416950500152266056057272488514768066329016057434463428249743393555970937362338107651379504182146394369885896160803830581222996813744216656372627190477756801467820341433471185027760250575149544982388186428863102738224991548255435393771318414862114913828821623219541732311140257071995890351842612081900828861335414322836613363094794395971352908044204072896916602802975577139973932779896445556894179126103627768838167225807522752775644390851847670540752809892172599692218213403720699084700426496939177050770164525910944901660580649969000876923795573546983130596767039014222103421980433051675072654275674251503972325948704178803956853125208904759129221366629533818476782631534581717424063733655236353554675554648708564596666101458102286179644482107549037994248141258457065238093039006382204732324659079796085658487340225507765294428242189975604342898670364929860831500301731116092451065913199470984154045991745062247526624278853863583573553082061307973698692153327554533819684962898083320939236204679939468350703507361276834241279751625398458321310250432816814594946199689860703556009829185111997146967690513080208722533236501246875639579557389818081818255714863414291567915405944591257453363653492225750216791127263317087701655276718013961286305773240561300039334383955406126525779422649491021070261648388566692337331119315312020146959400684670542191683380825408157404503283346865400874315116420514449806487855907259136016690837174030337840244659521516439442770930107557360316421580902249746766302280448764143171938996387725776340675778531997105444777998974021013148679831347008876752061079686581698810445228750619079708524836310828222061076954237820206296559363349970129143331635746643389062057428622929528663520255969111818487366310389708688932862318085369153420791748458341106227188975850415627133604229954617534368142771762883061380476162076756498038457518655622840150043520217131240263439685061688513710455888095133524083938602296721803739278449984678161353366216621647380137473818944351269298963835606294050319027588128494016202143851949535125355522914963312375678419588042641747913712558521114818300219575113738375092687091675163775415897278334842697824903648710844363729594366830323313816247316547663590358256203809416832667229609234327313983286776683347442609404045131323227938041817453102134749830070880847509087896199195960728866920801565121343379169996700370912694142426708424495842315734638760170214548731729064548251443908709217866004607362671036409298393704643312653794220126388942998616574779474891626938217636197782325285391660013376908651111793304887041779126244721860578674633574035237300757669157537494555410430139820132719270999545470263503127051212833703680)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309513494981306463583970819,642511599809138600658772494793726065518086,4090360634119189770460926125576,93547390294838889475476933378521460007289694824001,3367459260879326734260854466114,50825301043244633384341202070349156552627590837722999237289540,20771693258129254581605860367640136,3724005335744968292979558852169,309522645683396070820259403,297430878405752597983209037,2436553755013400604274502837839,50825301043244633384341202070349156552627590837722999237289552,664309614093431890943251247624232226334308,3332778084201670267,309513495017344050518042248,29045609021056702000208238735566478,5397422868256738511929983410149545717218879182,766340952314003715326676479235416849947726372592789206,3050387024349290319090062862050,309513052259431098070607587,642510937061211531882984864650832961644265,83493562090,642530209001119204771914347996292895090412,4485992062123255558,24339961183164980600140794237691655,170159115022168004117679893565305268062,4152248147607271204684199030585967465582270191989934201681158094104420,3525793483219680904741930706789,416362875873289031443640970251194055091895205318058731932484544424,4485992089235236777,27747505066844438047993996780545963,305893209298920931505579948,112487016365,209002783592734183948848659092261350555939500117984347758684579789,3783298311641361334880150955983,11285538359447847526541731522840334109850773456,11285538359447847526541736097686973556850993105,696978715322273208257969869420820796483539,2232333419726399537949767080306518214485978,3763492480381408776064148613084,2476106173970254769057214932960,36896965337597374441442,25962752021863695313050303571732452,30019174585550968207919423057209318,696976717179873870962226688604103273818088,30019174585551263409874401182164969,309521907741557939702278122,279289906697023172663093227,19960188889175517412317796097075182,114634500079,2535602257226537355397622441969,2466273988249097216115747366900,3410843033649524611859801318648758588850852922817989678137912582809599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 336038773375170834390944661776981529962892642678368751469108926626894220150667606018800458880325105887637166211483304690758834819939259088625942836047370531359458878660607150063668307062103272550490358601106186041355497262341804898418278115515678915941758112396444177766658888888528667152842654080802739894485112734136401412184794987193543420912074641318393441497372800798268611598700675731551216504635051863144539243562819596751155277385033370219526471009513157435650505112117058247094750200117643409969588417107711045878235627370348426244203492951411008270697736769073100692790794904543519092373110568094399520380668179711490925836819824727655567232191514622060673038444027653648449777746365962697183701820171960441923042054516476339495326007935032841417493832792041301320197458901801795537668329504566138627253440045131810901917340176397654094436803065075279628100483699206233676239353295603307771993356536191872595567367929153634392555275957229465261303326179184322115203766335244678702414247145819565911980462192376799178260680308882828193301433917437504902136612428418532043487008149723779499587745594508552335140463985771468004526207942549274967045211619542760220324299667272417534122354445424295872263115559969615750391707541231772980500654468031233540941877079759571748219871298150577306587574718922918373911482719212306068164801789271564757188787617579805863479476209976083341498289266489481299895168069554740972579300975444771512835628718129437855435493423110369537393200024963880444620002773560603812911107046066960171629953606029438933434910653614884513009795981706224073050037742041334231950925943510437368447258941448290176452498133079955830067330135411766238251113720548253962647004951492658421353015896228454311576403288020025187332267658210156781338609856562853628792149623898107720895263568527211296812944511430836117074255997160815534813547218547866483026845641949030290058890287793492714285992269149254649280777091982337619216824989661850697560695971248237945555588260224942889464575827011750898313752055649879985778774603038109619193777383346664557718438651928953401249028128637327339027273503495804066770931563941542763527795404441879284436178195829598596135167332298166366868415480658525736299843580136103812602354260172754178846610410537495953298717585912648828611145516338678185405737856066302853104235092065268199450232944334192502434952001494276768936017913781675658302280936974868046144734733678561421930805933460076852038467457286949552053699763559751112548819434960164455222589565412459070633836435680977169050905710153773466641524222712353732370567732627046547094152852630051898244164462009219484753880501158954592110813180783720769299052535209790478622446234839946597210536867290343509353328508542155686832613176792549403122111993370189634466860202730732164632373530153991387431090439221421299969683049841454581089115882635451866998129898045213855325631667683268008481111764563234979322099841841003910817201382814626532036605)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [110339467305,102285617198,2436545286334863663240039082091,166173459780891847896168860593630816365,93181881091957907836548401858182792016517165885560,551983294261370,25151356629111296455087628258945149,745383382024293598995964759519422483211782113612179587,85745510430267882189115431594414909577,308312390509119294735067288,30830500685095894941917244101142681,552013627992218,3945494161643088117,409778847843355559062101669877409330260431459559810925856046360866,499230627408199,3945617310974355784,205712578364024529685021140797014131445383096455039924239382522241,225278304050683680001584307272053816100012733173697429498976718256451789695396,3356919847898983367580463363701582254592233005161910916587399133702585,20203577804419337457391968167668161,4715997638236805478963937668268407837937725748929497511999459914635014863674976224755373750155612696190298623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 111887390536016104994735358210970938287322084930136303493729811735364507616205122183239100124398357175086926930187536120096236689593215126132547137389092676252420877464168241488753880131767259786304003367286785284668628951030524673373269980446173608499696151462058901554759509921287847288213874303556244820599257649556693631000061591423480806808773267301382564532237350206449630367920321056614557407052524913744459927064026569834069901159744651506437992149959479450001580274345591338863890631373185163942874927297757473953976192118721006093996046890101372553969364903456449929587053029473300344355917715557251185869294263403335633439844932200148500180454989057429115387160089562431298103780105078962128575388547066298975963907386308485739196307898833320454569289460174420792406963153267283344104624498773429991996731685833525520371995731665241053950020853806817281187293086650584901582184284612969569789434068741714463740202344589142857776135906005648356723049252489413642424824403946328257316759090389506977311637474928883306879135175509290507288393941588297575509796558011264714104889500762023317059844929412364410132643315317019840466368128467155779599754660374845231120175723335802684174133523487119681049347181288826509840028752138439724702445919744376739256714239147294018950113812279539733136927747877725571639560172149478416391464065290080281631096425938366587644616898243405498389793319955208682329067965073492857006053004040851918001541900102109932594744379877203947152728930319621627206403367945336590173957542970015690214631501902280568544974873202657947880271513802510094008736378353002030514794633145854882821316314359458849813545072519972036192649993021226928957255753876841952270258126494422770403625619088508037813747289651862035398625105210515251463475388919920863161348055196970913886703700670108176584706802037807237182230933947733423539831138177048152995126702629358464940630963743613683766496668961960703878215266771667319424671176679712917600168405938707019739550626061144723037338057100590131715144081702361468805376796880705780722864420373371672861274031552917287515532603244431687958719445619943260928294463212319991672275157737346309295086011805227187384552765823480967290345760315767840022067672267192805503733518913280411812920835624437913931981571676611862778137342527230434261827779684321555570934541316707000176589260037740933812283210777840102407939796311185608367768014711593008068867548032128721041376720102067237704268351294903923074215529158557006334046532339352201714018597323437757892488715319915346230765108566724689703576897859591046469548405757456267342049244022178463885814755542594118938965784544590999845202788290732154600615768710246597977633553988714779598319697978128358111715248781632300799407055746144808403638163184962849346560004897589942589720218749228926257461046857980122184080725918192)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [19473460629487497931126910947306204,302259202175828147773614814,25962752021863695313052498299497207,27499887393989074839420248688892737942228139750620164106847092837754776410,20609404308220521720150790431386461,37635916100801136438124,499230627408749,3356908322135860919976000596155559293595242637766611652077433748630510,628633566075210165462821740235907424727980269933561887413787110392,394962075606274520518511584855775685818874608487249996948978969597,2476175090564203125058901191679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 193757764447491581963341899331587027753343327596133649107009344923552574680757440426908466938643493037828282648160893430018210226911212969741628483829715297142055452596544215735289073591679464888512926129826290248820591305031548737703430877906936382246317508965660892674547118168800713796608339748973131330127855087774119740919170017850150848427927095734426772486562836007263575218820860796272886343322245599989154051990200625487590419160125732107847536089056378883784759476662918995308576944542103951915219046424589340579349827791310498820349678056380515335236084427594853023273376945473153305451507222859138275580307193351921789085413021172603846038364208274026861458566555226041777307630685399720850158057124879514500217140500610903242166487290753116950676083667466505483227589858297743427490445389634102991919211988470334521818813472345727775862738659193542300803071720040984004752433022628644870522898628650460710384365615888283653229025134949373306217115617910685564345831119169985992295665378702105112099263381136368303805940187064323763892366098997147449525004524373265467965613753454380598659029456554721718741782730666579405764326863875788088310499802402724367859648244091144720654113802216466192851911100295407044291430111330573889457764494647547130851921620979781615777963836467784576161314405854207591381390218182319077772343246867060137300718554680446038088135239340357245345829327895494313578663496193351272097354960298712078112529384416190472293474735680480409123549499062009688983935154748782635025901173835594412754049071633215410889725305077533207410714740465787818373168928337138970711147880502215616055012761550429521902300405851545342588930636529216863237457194989553254813179020674070374553595067831890705797238928760053346455748308503690605617206030933791577858176407681725462809855901272993240810396465217992944799486903312637983366754107135667349193581123124156350556704480717143209283298197575918031138245463246620654484723671650027546579069312877376429043898789961480809659456041158875210336507192452355705669025009226213632210317664275507963489923890023028800513540185992136642291335036253181702644873561128164539482775735491941052183631857417619149225332020312977153780688379539663365325018679972339923498648073759219443704263367353754768145429033684631942663856306284072142686271847857774414133004261537292543863719055690083632017656131855542500021808806913633615909175682672909474128026595417147960106903619673368902406734458062526929490880383934486738097553213706980196098734544584115276531260447935623610310307459553439527691840241963769580942396045903536855680311224731486616091647010239761203855495618319125793034524074090160815476646728256573933045463022687555540897769405248670013817691934702466143417856297111632868016736788154189)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30830530401702795198825279295761410,35340352123782553833303917266071673527973545229579071310195873054920059907,3783433712218764044866278075396,3525799529029460675010841685006,27585315147302701476153288563502128,3801394362704342065,1808426398227259528974552424385444174191007575495616921513524951093185664036809832,6228810254617955777239687126364391347258586794694396750954,125837593440739344763857737583055201483335692001651567420207608740375540606077088402680977,228897248982504774273482031663794653156580093153363587212935421177681587121317,8144428460643285020107692234906945602239901400063111534614045069553576909266128169030400714124510,25962752021863695295038099790015711,26713641949390331096289,1715108210177922573673679629584400001772779,3723878398533872666537954618604,170161711636103830518822083472770477293,19148615211296058764698471191424240,37783490022612003597553,309522645683371896060456178,2535534551182082391479542328580,20771693282295668162101327223237925,51227354442101811602698274423178817330660426021967915857653246,4594197233455672831]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4161517672939478548793827756792359482615384536674694270278303132422579658157871121278660373866042312819412200332924081575652610908179789204163084752486654629884729197084084045646877842674953343683545248073874521669203598460548902921423392929359572641667342989380198373059979451127266874790580699720122111448620581345587941485460931514580748350220557961892873609122962348873300869534452575647002391926039568735388998051458053580157706564272496423274887891474532247483923549175797604067731216402171206457128467148073688206153668037674805828900389516015433485391383377003367849329143190921803352387466288907408355044704378164475234587206123628882880577148821125234531649943209180597655520231400183549233438166229196961906824248148506722220418460204473890897008849960483372778175971261780917923409850880413698413061925478759963919800646033699845722253199435646853427359229428600174970418759358067124430710772686552515416559667882677625314270501456461962439627482311152337068783306327689193915828744730972760459821714986894160507791747887935987226593943092379227140245810292062688981893377606177887304201841362088091161325549648975215799951517445616142527471799625816398684334796329419226301295979786731380439666142216709915220499846061816149171629982614845431648869710511510051650310917587587472734210608665893668204234072463906650282600632178503024397019203531996032796033538177401674636964345250998949441663787899575245727002409960291229347761022332190302502021844995323325198685499968677362681624290883859160960389551090498795382777291775602163632674021799834498606801279612393396757265521921242102378044514710412224787585232923306821799930610386801870232086417318512855019954566444334539128134911311602618201836999576978217006217740020831257300213745174540088755901094110256559030278350992774375211131691321271965067898007421223508026921434089677035085931042171847889130516697567890734420466220588470258690959585517633247994623459329707093973630444924656031807732411485975379920856007976524703121035726751643861502580492126814128484097681149514981496891518495980576542441585835050399280763438000845108857459306938630198123123318902706277459724813976690526685010430773814914192073088102407238610447131114420481653453279288349583368459155113126124459993295107450196227513902834414135748190387685083952089709928784925724777830176146492001311545299122513820641928511616417688865404359819046200463732539948056090704377528199653692549279484690651129597140362961811208278326478205238420845029003237739352300692189847061335482114089799968443958436702348514131237256199107424807531891555331764934670821057609424224275760567176404470787557582182398919115636498857521719217781463415021611490691280944155380581968095755292288634903179598519051144015549390096381442385885620598922789916662198661106402172302633473103329474100074446)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535607095585696356448942534148,6253339162736397763835255796007409576767140325403195780617,170160656782407118145964350968360611340,3119749143249679667988830236191,20771663547568311732479262788464162,4486062439456845460,36749823435862002282199,309521760131561170314997511,25151445780136495340391726604136202,11285538359447847526541731522840334109582339851,547623095971596,51428221703620496093648398037683755730781596644701464658095979,27389365028441966683572343020231842173838929748140750346048126690410803058,10385792154261699374935314304479181,231612120114239083768313849426615383030960515546066404683547854653458844921843,231612120114239083768313849426615383030939244409400934247474303849871075880959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 32053808262778823892321349117544485607578953164551493280378750621268740702963719630548841418274321954954423380981711185985852365070987783515098272970947313562196752047549693722002714422088382423636748522653468911681624058462889714598545846761780291506262988054366845729232933893349246559657515891379198772241889624363474142819642188594586540187625578342434369293903719161727753983555519560918978445412497073032899911718498979844310118416156675038770353875842315052605049981425109710783902145820455256559677785739275427986280512498607075826364465596967695756803570863176959806663127174298141655652920299705763809068341767221258008273419300615901965440752690107560588248269396908864964654269667805336287510541751153989005058791862527293180015907805302200020328729177574167932818749128928606971221171499381486859635426521626879577174707053340526307739189750953959206069883104406385256127354261371809759235197141461902071375593243640865055799730510858539059615008740678901009727316817422941763824765158912454743431901447841288031738797402290426082108145402069425291443155734287610730560697742172315621315789284655679435551506534856368431411370554320303843083538371930893964415859727797863465049885110669135711963226748087220066784007848202128778612870092648109382511683478974455229261459173029694777599915183487438752379049077346332721890131813296495904576294769255742332899776032236858312242187848898621769744593390387328096103593309444070950618420821081898130695713325546090446477787023242903704591093549478135996664436476091208650184501017985168900498386697745873227113545264171518689546832270359188630490025936055008689975030692825750671447134837101496707335547242535333907636214669693261562563040801740176931467463083203111852416381501459769591139202560894764779127687187802737189594115853659250504949639543422005192306565433747683019735241191744539486448886002376357333492469688245095329304427269178263511708481957682484991685991064306330507126482839970034153182956160804615444158849458588570768040672628849540358403341276097858500430350617908525616247515932755003895401932587418504329348251462910115613704069966161820100263472043158510199188585681565423362643322138579781844586433548230854928281919778065773868359666744461552463969668969168169256431067706591547035517889783751031527526302512585756544729661892904159946598633148564607343272215989237709919316526691193199990718378195260574021372339967356105908020777526172851683918184968240926110728727383759469313078888491787264766955121389906909457071957428133485006997180926243410608050959795457514562163167707719715393995525956972003212119912842799018979913098722666119739153006686717806860717010296899002281796071630228049415028568719441635212336092717290300577700493298495137037612040570510982857040607027619078922965814497801654162388737615507969812192679900497245561444647841369548370318488061026320658428978021929)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1328608593064991703392811674775628544552982,112547045433564620571069147237368486332961070690355,279289906678977982727237684,2416744297272200191594118557923,4305958076245029092,51428221676668944265781184007414003726001571826453206004576552,3477185772704248123,2476109802223759500195539104150,110875095504,51428221676668944265781160742435344578191688919939027815018967,421299991975271991425279334164824491618050321880449139698635289087]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 38793241076818333899004639148708207098165060025342826266076205320523410725716402450709805198365239929658029535663070972667182872344494942676818347553614926440087300728608536490611391588659725210338309062100122208967041334273350418683736818109223871259023834514666705313094991941461823069705754650802106127433271665659806516830075476356781168736582473126477453713812360485421599482753708104268999782889559203043756556549019420710138837578581551719073173203806413482178414867409417719866048853007135450361939667564416451222746881358698246657196035333780626098984988496362248287162424605309373306724028623235675076757233621725860828756696452778582701578294014963214657777285469198661004470316647555032404172914585649105910609779018112577345645581209909092143979332247182360161416393890900185879762966875384127620903636313516288810344758892772771870848090522733287313872216660298185183917762474591342359462609333181394489376100870692540680572286154670829621808315241343776264067690560117228406523008329661511310083489720432846468179753284044099844489780949751172623199948637253823856854225276422187539889642101407623702677643082860353388302154046843193434057635733917022909187369619252984756202837216308836449522798930305963814999330957755936653548598359172629123850559427964785832802708802979745020231923137767634229268050255677280975745755800821477187521310074904794045550357832562079167011244069476319204912719911838241849633889116124034176114476649401067006161649520062674927426470999286118767600557584383785329750492092420100285089059633764942272229391700299304110661082211582938748259113822779931818220185877899288425924317756874514394533908818297088701461816802777034601812072115868245051579850458372903646564298164191444112077702201539539475808825351357451216671617347416762478962903042070885062139451971459410755882959947752827440939519360356912806045426582594802505341112153669505314735585218356053174999730491063343294460001571508263900997853669458785045665709284835743496055331818075901951721670733748217000871823035868308264486433663083414285265161206456754295111547659681101566303076766797765576068138973046987840247450078213132674788140130997489684406272927404051072506104089319215640037066297556770299518495032885183608138876246663704726069414521758400291975072727446096547394122216850765101416210885749988952368227572850378758699460205872667488292054398974715257281221037348994083223267159891139675826960220116711704624393484309332442754398735922717466863091641547171929385816769228957310463654842438819713216907053021640751151389768762506092492850505748759437682624503231170513708509965532056936015781828860148902935752553375998083044278323415758651547446428827452279600197696693115884666320253529407813361086079056934248617033819200954026475160657022373914599782719683888441164748216076797)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3723869935610143290387059749378,6277859091390251985568989348441814523705040151358133416493,3733769820882015423174544142895,27941504741131569033108290446579506880228984706391735733676672766465454653,1875131691860708690785110488143770852059951136841458104754545315956009014030938704,50825301043244633607179874000689046829131659578570989202485843,302266581756215933235704404,50825301043244633607158074660665589728721409295838896232247897,34236005308429395750663986019519636021705314434772015910516456857468318313,674707693802737721917144522915862320551887638939819901209958855348,34236072708301688302883918306237664626544953100774222646595945660993680092,50825301118074613921779805480333149428923311661406097784091367,24989077562165530448401335712133884,3410828215470162235486851861154718314419825116803422391859022083830539,27941504741131569033114289911291546314123810847015821540226539451713500159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 293739324065588163506502492360293186526284682834753778630202951826042751491298399986087469724209609939647002232374146788862621181722831973097882162827243628446451815860527719617260968053117057840842360586675545384067612317619831452121906648014930729190886210861484083812932027968207077863779590918085831936579324204312880383546985674859105362518303302244580682566145175010451189522840456191191604744959092737934159728354527183849597523328934541893380825612981455980307246827167713339233215853417028096280041701867492746329235125982160047971490404934900707033152181316532003158347495376245324128777188806543775976800797826944539607501506567082319893413034812477074981552133442863337844082825688153870963478316933777466117832390486680403683907794737805224754616930416129222667452186937773497891432676523970911355304436402086820175117769719134452928741508663412105525958244976118445050706486960076466840037322407545485105124140063303620468908247533323509628312509799205817974358618389065229427844664263824460923961662836434420264262775210168476155698219366262790105620704185625099263576253829887649878584657300323280996500193358255571359357541253914117685013964046273022851072679709700142115616596624005592860349570956837996702621953151769987646897733503386809844042678737793589071924715097699960298772379344145215729093265444823274922187938198067402748361269914315699429589782001091396841503068204760348826358301370468642068664824997513196378323019055055552531533622929372356670838745291251560772555747388613706652760466617515295125007108722164832144544622761620994989359173329733892306344642557586301955997110840127581245445636967157159578311355676116847991910514671029370006172612664049923092995435446686041676613997685483870572675364206161560474592175791787578575783361571377842835284986646265525656608779524570416113058723999247701182472728278888176745085137161435703279119334940071960994149507035391301682600919743022049230108253349319037340556736597167740029524748980885771956724435131050873239244641385742249134968401035866187304554109911941441722808713595654213209471134230600218569302895154377670729563658996321041137640681317632038020794587045113041082250846723091983697456431394688880358579604148871654835319978979803020886704282960116830933519792362019545969582115233772924521352416861163044733302838323473454089415459624688082537432452298831676144910711428644153891223545114268500348132462569970185763492632277256599636600407646524648093936317126668605365441067137323154559104967342365554010025011610721621208132887662332053374494740011255650946056927386544013375620655616065571785653634231110120727519438483394714609282952096215991428824502662707930834333288991963180471435662883481714880529831847049185794612490166031496078169870282941651122037227343628124)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8207545457616699517648825474011902729291707491,3410828215470162235486853288511329957494548533676665831675246326756500,50825301043244633607370432125272187886156456083120598421517701,149815069396950325314560877586387542300908100072839,3410828215470162241474990202955903696361557239290591079394957117535687,255111390304730586752529883,15603934663329514554494274098483903040301633799017843424218954595227135227773487855103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6323726821953532822581552415223243041840949995464401084739253896240983166190632325883570378739343991787761355884612883250417171260430577918988597502938810145400228453433468306718796462699777243931985928051312345633329136961921203646934670169034582436954173844024146682467021445945181155492916074208765923695922377537701079235414300325026172250869885612240731318731713755750888933314599462793976712214611564236207190241319679237497704063687147496246597012257440993524277751933413840024819068294184362709296055642503043250547070997841594552003261426335113409383451480350758999776602270212262048235574847456702287226428168528413592447209970890821981947449838146443512449001336143663514324960558816708866128047188091966377645312783897357264482636750138107600433375939131864668270152726924088324473330598935289149467096452485483389244281962392846199109228627967921568917748256820997375012784026431315347939052499739338189388358669918843307801174411249265020600254289441384945182702697344867198833730744056964670015350413422643976231004328671400109594438116283211535414761636108832898230184289895827111557582190773768331510379532497500706234459840587395358378787439541815023035067784670814581637706144725777976795487736592542698447468851437151963460073541236097242922546559962552306309084510051871203971810600303434409463565215843274468151630060836133984315818752714982659626271917493597777237851966090030644008041399676838942901482012412273961315282902706499378488875180123012660699003579149638958076839736362761362209014936041975571483613579177935328785922535884794740681931775441237640114626442600009531953114253049509858037710076881150047359474439844449236213444951371763930413848959914441389898212024296278895770824728404717071481121101951386348819973797447581279930890660496763902068887836930125472048738654804715394667194208685498819481383031733740260880607497703933071768038958813780635911554397778802466477931899497063064456967295045042466174126570939161382889645299386772876997632100208666864171246540421998769459270091380935736027380821782658919955675380532839107656037623786942822243943115762487992909989906667798124107125718877617098382383857454819647172210161954061036146885286468951483159767315180052004848524324345451850732682562622011656083907590162929501798721038321820084003513624694496903252850082174439623381648024950703969788542846892638718619535988579985662818182577600062178728431611508306658901351866891957258691859671049783318841486204643061200552139847326115629676105421910740992592468035843470144605450669277112833633959472852926877194055756635966368149437423778233521029423759764130629179033543176112159080325166479055021065641380204403554077347114924229408904716301687697629713529293741713225761019166223248814741822699340908610253480138433926545405)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [19797810805165366242174784928134698,1159815909864149206027977333562477043430966,6204260381255448438373787518141297481193118902851224909470,416361670498008581934754485467938852901886756033575749145708115786,27941504795433822222649080868602697588850792717204513316710530389797123928,166171187616185033736987177361410176857,156865455810944566955363599172684887901,10385792154261699374933114744649567,416361670498008581934754529035380256746181864265207860424422111187,3410834804719686303209508744964244118713726336259799166000098421159909,69179814986452175630958474585885872960621535893474248920131182642737493506270583894757104984125257709,1030864549648981490444829034478639379788410068931551525719830568896943602637273803219572537343]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 693853820995341212243079662315672264902220905291212684026624160974762235938482659760011215519786986446378659905997135293439843436968410978711880406172164876271386399503543981238821975833382355423003911095718761578987824224046645002006645469150665465312364615351555603298588087867500084752376153315935937835215927578163569638953256234659667918726347744178803792494363601059572284417441623748663105285478052629042313207795057729554085566936101186510674193015627825876317743451446021535934529960826131988805882448836988930184361789246368200917812774762098505570018066863330478276594406280959898715683456915200118759675049635503611324396726213694622341794443142538817628372919172017603632684946029827271487793882061976150612447291895876602472553598170790260213285132658008781572312053289278489913464853781838560616081906046065562697897301046611293312718746056709056811447624154782771403070480314596398813351984973956980050069614042932624980274461313553946639951092481394129249233762421442172100693419358432108341339323586303684384551436933617155896015243059277016773758500502283093735281831926412408853918550541476541190221977085038133343501163456628377912336463650467813352352684444020446660736932622167059195931633376024951401523829224084563515834582112741658167863899959943346101842180945538011216498268206576949286664883311943288438214357359400327230464600208292182941002087098147603101261093431899682482267423187630441485313865467908944559816681626779334761555231406637401868294095916375075577538787785479818072073197001047675721050785274937719911821756282990688801521557289812185280741342194594066252866999307934963100688679307544895972340543016288535928476138873857143731058119072602153037829682789980989174607577704505157219226133096640400114712083371782983229546309461837539403848946156964942462793227717961421876615792512357040368374142631531218066244545275399469573300007096528592781102529599184022878252705070430206003718180739810104731881166807301138498712305505485615630249653482705647771995133748005836078082777844795833660368725563680768623202033015933475775330088059435938582517205215217471547395758169466561003406038981584245022236679872106907558032505526701310069393110121653819777883188184173994896499647152855096656110855924008519226611190534510477824311581241073077507532123352823827437092591328272534635724925623113790227248559562466742386433620030563973082017997397261383148119394359298373893722446925270602546408205705453679756979698962421127123292597817152654232712262948556627718126682998151845381504001351528432408902503514819127301680195408085802689030830529595066924036540241642571627726793579711013261176217482279153125005377167953794074416889315878994868478129306957305859674147698366635875068592887709690126241207501019247973357816693159664772726781)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [302259497341767508789901701,757356003571221733199925234148107602684706894098905522,24989077512599129068293972283931059,3070215826380587320551079721397,4485992062660524471,50825472790499899787095299969005267238977138885695052599703992,36750111991717219187130,20771653705707346338470061759674812,24989166711986083212767897655884222,102285097407,696981374102832883203326639481998398863810,139213740610850934896288347365232899535729847384525,85080734143412212908225375046047021519,270832001112411450280688082,3981615318176512467,3981454773641165270,4269898481625086423,4630221644776749528,3981659298641623513,3981646104502090202,538793986898396,223669134248026608568678881,228505427822291087000517094,228505427822304283287534059,223669134248026611790428656,228496573277049315358849525,551988126628342,3404994012746758649,393640733719034,3404862071351425533,551988125055486,302259497341767514962147839]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 10259454418692513190475350735232378217117493857418419431159381811739519469723371642907662766705869759630537639993277966270890763423476598383505985015042994537073257843595331027243656522114078868898362804127276258430396433457293959710301332555450169662876384757335876855362082839170508997714158968106206489047720410446517779708847427914687622385604544907119015835525564012434257301716314077556865493764760406472544774059366700957500232339850598582446170771363647389912023296919778010891707602817183729203492829618747324974344656651164077837053592452851759608020000645455787274802511373448663845290012821411942902105333049923038230590358283522687961576148514084961976181585030851725198977643977115128473615806928711504814925918856294910692777618197292649337432278612178503974811244846354834207715730521940413464499620187386836374136316542837569097305443009271242789459149431653903916961016423368198979428618066306091509089976520794627145169676181896259428508019054466883005856612932532621407738053269212004016382602679776793126549532754343932624449426010973414697809537872269301719223210966610198950181200257458325217204572189165324387397370860073567563557569778745065739970550652469759138506846195012768657609551687234938100089283891300018448168280219186897003886357760281230940368438345961196687372571870248378818299007673532873844110261751428413732261507140575870772152602127944082403113951272088609795552266254011776790558292307817261864663703868835568674758949815491602052117492149797781709866144200641889330040673222157285359961818177396138475930979890662669048632303903757715375095225968007342918351930101463053931250641135042208222670725691611954700319402247653061778658505925458841675318372046160351125495696063369101797598508483787826034038776136469807279965406502950464616615599844555874651491962769350113219943542674438770935334976933559076531102830892674894172546935601241219577722480220470407778439002455439387258468525381445619716232402285768642690287367134956656861931525683128804598305590446279122237106976997877687022413439322007653492964360747798470357886012783696061602173679799143447415462148434776846749884351846277921426306940672772827943662771147763046794315394065396872361437101657943977452689428276585329465638585304081914418135258196298569057193372073215089582622202996267106319584554898213845396186326114221363958923103199099621467792052836533408034276982846713979878952085839016856699546446965901133468568052273565315117658167359023131140761755062453256659001001007871663639245583338146224642001729447922543509362007004776440676673989497162496400645494833535639097724801371629348351584718150464691800624345078431918353895510210289876124588969704255081516906804082319403875043450824398866910681686895084939090454943030796104507634324451840153000558485078044421276574764854342388949477328140929790903597)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [302259497341730101502032384,420030623595009,3404994012746496514,302259202013680962824387075,393664624671236,4630186451814726149,4630221636186814982,4630252422512392711,228505427714204695943625228,309521907705524744099871245,309521907705489559727782414,309521168826841096689236496,309521317409670403855235601,309521317409705596817259026,309521317409637418506402323,37783111678449780800020,309521317409705588227324437,309521316328595364502583832,309521907309106805178382874,24647768764693959981597,223660869926533203548224034,230928150518874904297454118,261155133526670053709986343,393664624474664,2684468656881678890,2684468648290826796,2684468656880761390,2684468648290826800,464033369700913,2792555049549380146,538793986374196,538787543923253,309503310901212357092588088,309521022117447701052930619,309521907705524752689805884,302267467199971058545211965,33501971603150743550528,499230627215937,499206736460355,4089714909279238724,499205662718534,499222037281351,499222037346888,499230627281481,499206736525899,4197854075820390988,499222037477965,33501971603159333485136,2416724952245134740109142932050,297431763849446150641564243,302264220284761723036842580,302264220104600132871076437,33060546916242464488022,4017696893364419159,2864630235773352537,2900667821904902747,2864621430015539805,4017560546137946719,35420937519715296000610,24647768764706844883557,230928298092827493973867114,35420937519720664709741,35422054412444897622640,25238064575053739506291,24647768764706845342326,4305962458183711351,3080695257157220984,3080820601482787450,3080809606366509691,3080809619251411582,3080809619251870336,3080829409655306882,3080820614368148100,3080820614367689350,3080820628328364680,4305887691393022601,3585291941550209677,2436495720376169349639012366991,302259497341747719458077328,302259497161586142177213073,309521907597407567254338194,4629977527157013140,4629977526081436309,543192570935958,551988664089240,551988663499418,551988662975132,37783435950801519590046,309521907741557948292217503,420047266593441,543192570346147,543192568773284,420047266462374,420047266790056,302267762383909433500449449,4450046865303354026,199496669594856060234283693,199496669594856058086800048,3675247393647803057,3621327334833535667,3549265342749096629,3621327360334903990,3909557724138584759,295012731618479604097104569,295012731510465797989481146,295012731618552189046373051,3008628865952398014,3008752011254708929,3008763006370986691,3008752024140069574,3008752024139610824,3008763034288732874,3008763019256347340,4197744124655581901,3188915817355164366,285334240503047353600981711,290177175409486956194085586,229723652944902799149251283,309512757039468324679858900,309513052187373504032684757,309513052259448694551624406,280497946928765282983099095,30506893262559936794384230951697113,4305788717898087131,4305718349153909470,4305788723266927329,4305788723266796260,4630226043360197349,297423793991231611942419174,297422908439403290253015783,162181556497696453617683797966828354281,37044485240390422313706,2436488465935591700976024435437,297423793991231607647451886,28042366006442390665967,222468326815498380091079408,551988126104306,551978998250228,229723652836627264711310070,267190906926366589356522231,464018068880121,2179028373230283921283397466876,4630116079847357181,3332804472480742143,2535604668584400202544489118465,3332804476238838532,19959753134280950566036403993197319,3188895999033883402,3404862071351163661,538792911584015,538793985325841,3332927621542066962,538783247907604,2684330109825727255,538787542874905,3332804475701967644,3332927621004278559,3332782485469412130,2972595670350052132,3332927621004802853,3332804475702491944,3404994011135884075,3404862069740550958,3404848875601017649,3405084197127863090,28632319499235529210676,2684437870556101430,23319477062011076918072,3188895993665174331,4269685154086533948,4269685152475921215,2972595670350183234,229723652836662449083398981,2972734208815283015,2972734206667668297,4269801718156770122,3188924613448317771,3188895999034014541,2972668251002518351,4269645570057321298,2972734221700184916,2972595668202568534,2972490115086302041,3188689285479152476,285332469507516692287601501,551988126628703,4269685154088368994,551983293217636,4630177654647831397,4630243633935432550,3332927621541673833,543190958160746,3332927624226487149,3332782482248186736,393639659977585,3332804476239756148,3332782485469936503,26270001170362353859451,393664624540540,2720497445846662014,393640733784960,543186126322562,3332804476239362948,420030623464326,297423793883118828311493511,3441097576556477322,2900650252535872395,2720501866173315980,23319405004424555051918,3909478559836289935,180151495297745367801314194,538793987554196,538792913157014,4630239227298986903,36159041524852363836312,538792912632729,34977260665727725255578,3909588510464162715,2684437861965249437,3224940212033043358,393668919507871,393668919638944,3405114987748408225,24989701502078774816392750805171106,464046254603171,4017674903131863972,464046254799781,4630243625345498022,543190959733672,2972734221700447146,2972734221700053932,4017657310945819565,33060582938434899524527,33059466045701002935217,42414357426,310729357425085795874421685,2684437870555184055,2972668251002387385,2972668238117616571,2972668251002780605,3657351735416798143,4197796888597248961,4197618762344840132,4197796883228539846,4197796883765410760,4197618762881711050,4630212847609854923,4197832090420263884,4197796888599215054,4197796888599280592,4197796883767376850,297429992853889096216689619,287752387290181798286277588,297430878297604634275167189,297430878405691025332059094,3909478556078193623,3188915809838971864,3621195377330109402,3909388381897636827,3909478559299419100,3909566502781336542,3909531335857552351,3332927617783053281,3909566512445012963,3909566512446979045,4197618762883677159,3332927621541149674,3332927624225504237,3332927624226421744,4630212839019920369,19797929655872503819723293088955379,3332925425202248693,24499978430414692039672,309513052259184775252425722,229723062036479717364349949,302259497341694917129944063]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 95918796121998974622623205137886482797206824531004866356705138696703081350801332739879031643042587032472720463000586383447550362479044720352308873308438294891471150467285528210967982154404377929008979932881340320496632362404185212219152357038304398721359350552959427981788173472757424360902405821680482028678193331477398198431192785577697708191510297465172306544638708911508377130839511900024818231274043317040121977009175691817165195085044989731389662792638380020388689330897642827679829271419095928817190843562532284111923677909151721087464330912239897900182342181416607400275807572132734213443423738001254673501570631459184533254897136234516063312558431544937045122771535413910584882548689364113587888042599888915336162286127648989616280883808006786594903224928052314855620201207854484590828330457493958515174411188497947696946117853629499771180415662938002147230944305352251190920869655534308708225538920802651536826611012663768095581672398309268273305777795798908068542838498717293286222398616630114112419264700186046357711004114457547907586060779575481444888407451616923814438477563160730089795052944422220584269106719805252363886588020964096108839010005264328849766944098733197977566682404632634748381459129745401461643915972713123108699606746842231158444959634002619380028346738713850448433398226726686502634393769261044644202396672803495139885259805401952146378944086886280127464729812812026914465416440172223017132766981391698639902494607620050762922559200505456765812821708203706330733001287852876587350427081175362987928080213284022227971889965726220716097916518266074095228724966459080946609356175121343035395017726422106761782306522351250510907220617277876985762564728875712666090658258635417127625115686338234502989978919365608797649470326600842398651413753198874170668106555486245768221236336065401136140427214063212037274817411511805449027867640159680985024701834828345887677762482329993643990751582459358885601830055419283562221545058839924773885449849931175331904258475586764557952230058445906958928090160848052626203622345537912602274160530527203650248362749394398905315855424456141588057968149528502455979922777931166462791252857648715572324385552750687328116068000951873586412994724522157843698793052459395026489282723870373549150288788980744364285625763334333624507914809361024886027656095640386842193565882369060693198969567935160434853305814953914588938138136431958088364746061753729531102017734185068616829660329879373845727697703009452448122534999030543173204563328108164900519214024743067917899811993564919488136191651020047021008563107354919158186713721196326082193180772216616565042890984765287817212306264701831801369721745127913574258253480161817547245633702708309459889117740966953535207331209296736220647563571151484433963973281335302340023399637918498325573864853773508074031431999512251162036157352415693237509986472346805280678089273538415161996360083738905679403009150756500093370415478524487521910869998583924843566437511179623045704488142040137365251867287784050103908084769159998883231070971777909397501319636405298144315049272220911608596260686988068751158372015994028921730772917935655192106715140551939532669075903681331033064975920712340287063624770916944268540903094815718596314058549104078454706768466384553894800717487225388246492186191347500423698846684756529817421565777332729641555748141561781924407999635555468707719203393987496821944182599297965828853136176289947223615277271523764941070446024776142719569821892604658427213035491607244979388809473150021010520269885196394529193390822468723792449387145204992180524725934858079532764191351094834988801724780275467037713412099512539198700751918488208325142821856787571858840601533804913853894578884620475425054202309755017514460217323012277431996833698511927014660258486411485530010693863889961919792783513721432171868385181802379563934920476674033718419785213)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [30507289400954952147174474691394561,302257725841576379597601795,14929616436357486114359244732939269,4197796883228539911,33501971603159334403082,22138362821424872438797,22138254743830445440017,309521907561374354469698579,302259201671372181002206229,36896262505542622788632,26271226347392419576858,229723652836662457673792540,2535482557924872072731292908577,24989800474418070210788005243403299,2416686261008466443715965369386,2416744297419719823870529911853,2535530919975171037148501785653,48213070279453495752404336847358730912142936806644050289212471,19473411058685072660197194968874042,20771406049994920781076272794876989,229723651539590572028869695,297429107121780425292921922,27586226269958409709451942761741380,29074987313809031052357,394961472685644068535246858546875135111817144756573382724694031431,22138362843415642258507,309521316436785116633447501,9220199638904512703145681056144708488726045123383648894031,19797969246970149214267110134692945,309521316436767524447403091,229718043657255400617294935,37782318842584285461594,295007565881622818643393628,222464489172058329090505823,9318494853762294049629396436273416801824271162985375480928,162184964378315537728825239904514784356,2069001871613449264028400771695840141950054,23319386809697280736362,2535598623363961233236098169966,4269685154088369264,20771406049994920456817099624201332,3801394362704542837,20284628258196744309849920029572216,20284608451149031329361088131972218,170159114992455022814199949761973107837,35340176819951927387896349422736479791068374459439495493377395178964040831,718431830330100163797089948856179277477751427766860929,29665679396960923827332,48213143994908019315924173292073210444467077378613421724843141,20771663541523092176202256616799368,229723062540843293210852491,26418584129381019335821,170160656782403490482611189653387394193,309521907741384206396112018,229719371822828707705011350,2436488465935465547409900453017,309521906732505310017305756,309521021180690185688595615,35126222004113118543008,112547044731221815246252158648963296593791482248353,286533720328444231275625634,32025709556336937319587,19960188889174779182181084745186470,297422908439403283810565288,3235529323366453704625237724275771952577895717187220000684719830121643,309521907741423790693760175,1808426398227259528973949503799897560331672702211637957811884251930698234786135217,32616077505669112642738,19148615211295320786583016111520949,36896550735918774500536,297430878297611231344934073,255111390304446878120164540,19797810801536521937337894925253822,1094479033064837486977874296579478338845887,2794048661815294992641082457077249133467140850341810876618877532678151409851219153,27156453775780901240025,37782931336518767951069,3909566512446979295,49620097510050390677494159082931953019964686365674566583237856,27610220936232279457091919926218727714183031312950264385584511465154329861,20771604154251719831275347082099975,2416744287382799546939723791627,1361287664152759255295745901274572127026450,2436495720376169354037059403031,154208622293269348842152407516241116450,297429992403498334805441830,490433462779175,490433462648104,420058275626281,525617834212650,525617834343723,30587745598771291688005364313898287,3070233959825105641224507440432,268414002007379775994019121,22876683146655525813555,2436561002960453925088301563192,2436561008569111050928561929529,2436561006207351190410150886714,2436561001483687657650998885691,3733733552221550857218802990398,2436561001483687662049045396800,2416681425305836516741895044418,2476177507677305794711426579780,2476148492572768019728827235653,6130640734375816887232296913329419763787886619539616480586,17710874126709763063121,102286081362,3773381488715303467134850055507,696981374102783336587683127520878750481748,3763492480381408725489834442071,2476167837747353129880640699736,170824945994332724951062966655589432668,2416744280889203348413743512927,295009779274642124650593632,420029012852067,3367337155829680722554127007077,3773381488715285452721039752550,85080734143377154059456550792464055656,2238449494673260472846085078377,215212115278336835681140077,3525939765605271714498201566576,5885393554064180443815799205826956927688260682708813790577,26505456217012162690561333575303537781502135046162710466112361766226378102,85080409565402373894641550811883781497,229722176664830570510564730,2416686261895963906239368543611,116243086716,14274186590751499795348280106619195706655292799,3109852876785534289533557620096,25963356212765635972201867777981827,4129922732009881355036944907653,696981374102832845722641212280020828732806,25237938357724262514055,1862014162187443454571139710348,2270080311458839950,3733781919438559598892255460753,2198847496917679060544667860371,255107700018984580598349204,2436534406887480372791229103510,4100204916478988746560422624663,3367348040441701879324831825305,3050435390384140055416129863066,295012141214655422101896603,696982703249144367281013786930468591648169,78433863403456934176259075675624455596,115168034221,31141526850896518725038,5709682305686148162003793782183370702419803580,302263924560206647998692798,2436457025451485512928756678082,30830530399284500837703066202324419,31141527145600532692421,5709682307679990185418325197441509926351191517,2436495720376169358435105390047,166168915966497547089565319849223994848,268414001088504703246745059,36159041533649530732005,10385792185695836269889766020136427,252563705030938630862823896467777961452,523473735339212687660432877,455773889440793453876887022,3060342538067312797528396545521,2436561007091750057628170206706,302266581756268692611907059,302266286427966640489872884,1257216602299516447993641734934526008560662935718411770,921981742036880834194885165482206610022229408094961150,37782823236945384193535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 81878256012162825407972069907799694378445004362762163940625536979129839204181528199484098348503911477574368981084406156234195420389948721258157529773494449306030339180526864218163000908729308412514886906908204295578812278742201756128612375530437181332850563871086486140095690613120184547963192514190464709853390972854769598391381135997336801697913212087069583050619913529527018342503620924538502015361551839286718330543095581643351993938947403614955090888374261280323700013534311598742797751715234185253152317201292034561012818630992981068465350079435530313995745365265220264353823627742458662510399239280932128810230385901727328261042091660764254741673469528155326730417583020615487192699712104180402708623777595494889088080044227998717389110393646630603757269168787301938233866651368128736151696160908427440703572349850480517275061263395758076885085031733371998818466852729713722560343891979243355467637539577847144697515584943005300390665476766416982444649742438601198590694712542596117397282612133555971753268411844038576904396473857887788107078648197385549676559330715869203888886367746640662603863891754116068645054075873323467851969337745366156625508201739385380389148356897432619757095815251554333049792411960111448328938601120232815126536435014715968085102649341521891818008416328572653069932688396503036093612715374949898063181103449739977207362680162414193036577052156367305394971055755910031056893033105366697187419996087838074013513412555278858109786329655783877933856917380458388766254316288528408218915167923070501683853802621765236907745091406651976636155602879306796590250188701049763187803645149873436848373034449983098493719097657049379761447107097899392194859525919371343654284186825208801777269046331074683711350317057934246941240519735025553157032465228726872591500638538302798915622556144430694487844497589778548545923596118349798092710959172148949560875210497103670312477101418010910497017658583587423831206472257146014540079823339789692740257068635821951411673441688012113153807683111422155044402783776628779994397031212606625522449785602874154623112421432296191764881008359619161096312406430911165632287510698188715716717463419281243487052514288894977708955778440801318908414956769300708511751093605616135631527471055720306338019674625386893369294325243307587232766900419509856631990994614036527224607153276138400468055688344600208150745995601693098883138742456267760197253850046995309409029780227788911474656824821123062194544811351744487926495256411673471062268584012916321010228370859920689653787702829697126882877564329443999159127933072427503360824625316835406938567091149317483646665060371734297996903280090460091080145637537134336242275943050378656052541849907950249987783828845104272433774524806388273827271522684697452551412844846565687782953411920266985869854543201922044709776908359789641411584265979881448330104241074262739814139529932357547939670801766937594544129658430180392812117744645168222308806098790283832107744904499626620823664935748510049779832049368162762445830212702500914297483519961056784663127598918143875249977859381981764634863174341749265560826641417801224008915471487323316315900469902536716692936520953214230805340580160753209223820570232107486169373001640481201416881596919475352188144355014805586452125878734290888268403196759798915663981002407721503244981709964936241221483351842640342133299785575936522899832830)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3060328028448395935792596401664,35422054482813641801217,1361288994354340428671622123066641222123010,664309614093431903036346816948395831868932,37782823377703542734342,2535603459658580587915314544140,37783453952021460958734,111412493839,19797969284462345914264404980547088,10142066510860137600106537113402902,111411969559,3535696996449567440354935979544,25962128096456232308585561372671514,631625224633337783837866845523132459662877,154925819843454485548718666899851522926246138297891,220755175564851017524069000900510975797577544443364815679847288271607885119012,217132697329821239464609510537287766785454057694368947770234706250301617126950,642530211029607760399231307950915949739560,28188912916191250202153,25152634223129637695820853473492523,3070196483567473495281719098926,24015403058947364315243420790767152,24989077512599129068293972283932209,16771499890906812670781910516977536929015545398,2436553755899925141927996177975,84415795062394108022590910207294586424,696978715322273215515362268381656463916602,2416739460830457217862635634235,10385792183275918631361845849275969,510154625839853326563792850929626015275560261135696531877702450756,24989077562165678022353925388418629,2416744297419719823872677396038,19797929541008758921864254892293705,37782931477288739356235,80427705803212490794168719457880063566,10201218300473376920909326763647431034658673347777375387217,1238086332150018865164924665430,229723651539590572028870231,3060342538067312797524101578328,3525804365470518820070296272474,1897354722430018805236862070865806773729948155394703783095551723269836564245429871,297429992853818712708562544,17039108837282380971061574783131665621480357490,9367540713824520818099693546549743730491072566711944953459,3050435390384140055417203768951,309521316905196859664514680,91351301642396645926135422827269756965287271120511,23319477068608146685568,459410555597603895490002561,2535603459068176440475290058370,2535528505667360333466458340995,309516889110017669915688582,2436554958774456262798872362631,406487838802332786179320707893438320796714698577279998561258225294,163505185884777625321891858855469137559,19960258221071419885235932112895640,25962742190879372964781219954835097,5397422868256738620907394854782036657358716572,3050435385071477768792365121181,2476169040031660489190756138655,3060328026086924428792954502816,309521316905056104458370721,3773396000105323967916474646179,37782246776193080770212,3070244840157428127491185917605,696981374102832854189106518362146355330740,1203323530166581819019400386885020149399247,37782354875779351002832,1990753878692167527460882267877,26505456217012162518873931185186710969892128620454361738322623773845274364,18644517419144028249815057044126975326549589766,14571528655060246740529678232440870836755645897332271632059413231978130001401498713880,4659163627484135618354418036256620144371101229330077630263,8965591106665461183856938516129087990931570510,295007565305025726360731484,2476167837745191388865363328862,309503606049121927511752600,156864319995978945950816905224011530142,73446166947294522046476676377814185596773341642696,237941385572923511346893051401599696841,309521316436694950237519820,394965490423229241936916683203223290744596048993122405937971118062,83086567334034467470168429595183431664,253892933046530587659153431943856242673,22828138234708842478849647635838385764109341817759913627209230538195613718561808105466,12549901723224808537858851849446259883438455414343340650902083121649135166149401426883687792689151]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 13233219322446975134369037466740005490340856592316734015516359980984777926462040635297091903913519400493336652303133381245784211910160573515473691137516704987261120382258489766653868891462077793063033549347510461783590967682548834064768095120956828582287216677565732065955903048859914979384242370253466703421127160159180080258312701660106138992561405392362031468353934467185414193794183369918506973611045665731250307886453037061488232622252127871676005633488062030119646576837723254858156858970210284985703153060341135653676864394756780096621485337702076898922210290241608593309394908615087756319848677129668572816240783353178368002493182854586844458073664610408398688944312711681778875707525153680499632659249936124338539769483600889175120212286597505698225645164560880341156725851922652023386523400007266476314556522838948419173538040806110044390360668810393355530542565152807028848948874501281569546671778352877325328147109744587989908497508952787629139626466625650644368399644991831310818303445912432763663731785148020560785713066801432074464497803064997988563266371803262094601356552107733773772509671443651561826328855679045645045308569428580891415599675919990489080140403551661232125289785789590620197095730387745350112159581636349462908193424533157052749009156574025792798694428170373391303191668572710368860144928533754769449640349127850501823397916039784808622012833304048869399142695791136594438050214996133899167213778092528124243901190917971634159287327250363266045776518763064964930460218189275337784583426921233319457029444275245539473077737629678406656871389536058299426427161100897378042269258756484017664631669818048156260720792638942598925670068857196443374997410972003625064139086325220021780603065472588655514970147874875518193953102822841909679078181430940691602684018222874952359951028688830241702344725613675322367661983442051089725511005319047477111062627143530083200504453001884966598751998697348757865655537595480131783726355492874363502221944119785556545263424108656257234746960131300277966618791558020811770902321266816317586646566139800434448638951700752129907709933316217689854154886082800895467069949395439222096935041665910271640048672119309856159507410337413808887471962303244187399455368823911804974604761087063813354176241618550161060685915575963124886050159088201551767494183884863675347004040891964063206759988375623499149211490113611470974436066858832752528282611732847348958079225169362094885907070675305424290742685000791050786176627308681638332973993564287111671423402314909877071359322149818772743223978282696894667397440535393418800136923747177406054244282036535040063504466671818510980020002076901563391235203828348141713088656354132609867725666869441289753351110551625394787944966243542638980425366971037071271325201856151421523505665291425939403349333668132330149963253568096870735450793052060450544277668957912572838534652400912999972468378892539589531340212148905426078394565792635867621929733823874299909450581274016501528802793156013917395129673427573596140912043450357340222518659560632792529015226420283639865449765997804918038)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080734143412217483360249268320092171,37782354875778276868130,170161143728586561350351380676416421927,22828138234708842478849647635838415697124375981083575756382950089181252017488961388586,29665265120745282650156,2535523661403207357678619344982,1047155861798668085600016927008963881804039895447774525156617758888187484906732061772351324264,309512165698576534438821995,48213143994893767087932181205548782277124814071891559017529493,85080734143412213646149181190763692183,295012730969963458391589016,19959772941321579456357981559210224,1881891328335020603547405009138,1881891320659878027793502322931,16308295393163787091421410987622646,295012731510395413407613175,3235557297547093842183397571097208287121557716124787511494244534501627,280500455469658972357280034,3235557297547093842185590492662674878408335220265604719662953149677914,2535603468218860605868668305756,5397411960608316209544642996008855171534307719,5709671415985549354707040990286425612628935051,11463263677204340705106874959490401371073167757,26505685381505792755166392902428330288099800810494259294070766039814947235,4060585991253355815747913466305,217134574645295454250323090656692881785453099762651385492360881002270558175719,2535530923518062800807100432876,17931472489703840814759430989824502,231610684160013896639897136410278244036836045149123248609370778457339184726525,29664202159097801523711]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 694060581835510282514686538129490275746239843620377522793702726753318090417174014275822484624267300500302136411873435353980349374643071576836872310556621818134179243534200666620979178460361817907823524527206123362619003849453885235218885097075973604765741542320916946183864481065444564109699149723493916758096980054847069670770976943623289317641297555356549212319804784618303617056044456428316183238342748792146764662885927849514489839450674150795080575990059845675970463346910574567616553017638275499530854369820047531461015399527984364556375461717225877027856793336281127560209637416020242617728950445333725378018972957234481479158116057341494648773755752098316271078467516564449949380720467545088181403617961599353250256288373423488053925820553458832195326701188689057468753060489326396297513934038313675303920776446916381310957341010346138122870918570325568014582768738573826216579333209846263674853416631342794830909700881562181441881242199901664672426742249447981287955818898130530444172979414503619781126395497928327467489945350754613359560259275871190212663936594851737818471149915673530925869444820375916591851995755058113890634725730883320566782920853115614418171698460257325941413840306915942221039098081005159939942007356449953578976821337508368321976876257663868007994641050720104109167592526981659502726208385229093911553708279484144099078977702943216425876583146557757438313466106601516443389978605648177859359538402791333422169305446744786381094024170086590889617504611364458230860053357392341865000011209145103342503858472578704188895697134501626955424329554909547425885671620256880129399086286326100696742400238131101356501067426045436061687630696841256029986186854175419520168834807272119521580574152743040958235409614977181015177588711579184533486296809462689130490672982661601056160083163919921005668994449439411787889987910650253682348208655707106900688221165290378140811364840579420941814320220995114572502749370809797141781147318350642309541793277039838486998579329734582701790829716030555898833962321779893680375053631732573632023563815187602956924249779865503009567982811036757658926611480373826120457140191784230896248245495353612447838110675755132818210171206319829805837547106735038004096080614218164827523424288774334904194786951979937363471153009703580249993541695248995934016506532039310019212929490832518000092229789909999649698328668584002258479071518427868099192606868542920475702504558530119879925877601275238879120574233289833174826892797765673922092320554211057885272662110471628570561127804254604513743404244189573977533047678713443050534185783025983586642129177900769702567168210490775772604173491797884795228572412870394328385757891601185608258443102333817950655157314575791088194546058935833502226552152239575157534958644415999716051951976749702294829305526642128008480592727488698534080578343730441488113914376638070953550025084)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3525804365470518820072444052007,295006827435278172752593448,1881891328040485209912439620242,1393930177250841719617660561489968872866483,20770663211000237664692967649854135,309521317013296446472274700,229723062540966451398525770,2426592200061886076538619446093,194659046629931421514089295,162184152774844888305595464306929189737,45677368190949369993752153367073519962155180802968,166168915926854448217300275784241005467,19797969240931866588788846173635484,48213560842679349216571414039987449156069125475358774502802335,559519762633204948099554354232611015779251206014825352303502869410,1393922861709602211814303167871899021362083,30911660032862813945169569738179494,2367171069615529478855508902823,170156112561909234543367636710230606766,137392037870695274064825369497192414034984898446258,3763624253738522702411986781108,26505456217012162518873931185186710969892128620453152369673051790444905439,220755175564851009688848228579096075627473736921143312388145673807287825515495,1778751056525423712346553383461325477697036608464709715693167552417257277964993535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2155502703895247967568189995248116944457385311105117248121218657395614759340424030827560757368920165896199324121874466116759658969553457416957734385202704761297027008422085918688516847833579001997026126554325812029991570503150838613980061721434855259107824299949244836082852496883321480039599794350477597384805533230367067947080760976659150804268387432222676392413657772500971089434943072955241969194347709295977584745199121752775941584330648464293772028142228018533545130965401696891883137124535867543885847842642848451475492761824789333830355433136169701067755006861871946611433538751703640066892808157534162612853460986104768412124782902980168697374449332732591406430582042952474370626809887350851685647094750779856522992196608426761459631420347375141433355745964576028039686522515162155423441248146245642515247640179936367814628726914082662782131401129397703006318266849708110289540816521199237196628172141702749943806087129415662780278620928197801879052260298809550391709325700369248246074626559466851061731101188169985059544095672180938353990507137497315173215266879111832749773801909585244141214032849818781470026159216424773948719620776851128084379377809783892961467845421322300450583356991795178331246164319201069976024891627375320644949087239900600120752417390124158523270482273275738544747102485580621576474732679805015029059914532390898119670305925928484003718804283433401406015354105190974705584450952505875434287527337325107993139568199775260181470440947958371784446230587573230760031405740488751781913755035626734555444809287275052575335500214520892854793866906020322152855843358454587134618570219939491825577670457381478860252090385782900159816955016879712692155241440287652809783203267372838927660310497284847920405814457274996806114736682325525267142036162469063611063391892404848712181752861404267454751564947191161893696432653899556103812816516471055651044819718440917873772346677071025601121256037608188140294704829687715850349135373469080679330199826583378411299878839578949053780725889351639851357000775214190140678331026155358545639331240299161002378881944136598313311096234230786146890955000817838075095209704857679614770688488010890769927773904269135594619331917996266037020034146587155582110274727145377217391636105133312583065674211906373851593341873147042337673494721791607515348054596484507390633730666909591519103991982995465158109828047921791410931463256608229286661349883880546877490910166186706395294752723928537521851256060297048304673648551584799767560992111890810522892463227713958353589322269239974731621345965647692977949556555055881578302591895788584326345289031078640887932015502424361289047011768263084347159731822666144953112758136890027777022084020907950838964220928057771979651936189690229577532321261969820552400058990082423931562919599175364961485662378311693420085527183731160427960663129297019178292031309057222162691093778302157032093070871064187042953673942000844)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2416739460830547430605557744647,84416120135575130884025257987127821438,2416681425305836529936034579616,2535530924109403459470811219118,309513050025372972871337136,114094818481,381782168697245878993182965440528141681068449965795550505236448454,394962075606169738156705069321195944695057401365833764816418686197,2416744292843810414092145149252,394962075606169740349626634787787231472561542183059945724520088947,394962075606169738156705069321195944695057401365833753816470439285,2416724950029543623332075423095,137392305316247615877633214547828922823373548701053,26505456217012162690558334938605503919538221732024451248523725725888333217,3289475547787465546314887093821197421763048276922634665765725467854257,15879459189946867707707193136065737963343070644,265987146843692323823240671,766317197381186082259052880606504976730749528362632677,6277850093651942406001594549551224968597737705475480536558,38482999123059415950595324226969516176536885467888845283429962889009677633484072401779803381509944626849723991551]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 50762735005063951050503146234270798596412460488970591560812004524247849839845331744995044290536546608857397709889169312589238997303154186330310780694036317925323634612728155587173519378456186229402748668499962567466228564208131086496358884952595364943935400049154604375189278836884368611645411307800431240776810871005540233604371763561157956501496533843772049315805356976019323650242814928401476947267380127843593612087337680741336916436527519298638590101042734870983983462899071258805500704953391431922927240230112355815874409899935844638925369927083208688858940208442534303802449002029149738087595709043391499529593629312523560881725742393851530343968481552685730757305659713394484994079732326245599294725825281854695045964898616276985151024174160624024160042934153231867137201947544795593113199258228927910765986048404462831922135136367681369064200531223242370200068893262416387867240505247436883329135449358803897998477392768521038565913351862332233740848003837165452180083087775378396953867260522439504089188564559662126787430428005657036011048263262826946223230302869877378061562686630368173539611870886789624566645045678736015586834955018619216437796170987933422710962260524720776679687836549939493561923607161035053059232558193338095010216254915795339953934722167676899146676845707828284939117761272918586652214540159325539330035768304281063919941433185851322399161932004458078658478120418512149044810574157938663554193990142559478266394312751951583709972944586098393720044296712733309519445907036646089747401725687377314048724449960317647438318650051376918177915466278162006742253749897623821843938468618687385156394094136495626981243954098230133976530745993312824422945028244413393612894746844574174371002041998011286918303216987873218996244244713386341887394994321650590825849203066247893915020419056974265915916045203990888253292315966759812938076130411438748152099473639163930219799262862536144951221742496216383271764264936321558782470059543381750644695665499258987448983914743756019748065876998213876579656105466265523208023214971001385762903317899456709546408688133588202406662569172533144310348140955620856271272554411438046047867966893830203160937051781948996672319124394603998877850046682983806789633614709519522752178813903030991253340602099577780798004390870146144423073651759715345257307652185178051100383390703597277286788111970486543647449734764423254092502598904141171806847532020051469683673112451695077525257499350493120061135816609500153068477848186071796018155787942551250808741234978060470570192499651049506891303661373501905211091921949739274533904284882004345078638408837041368067744417763413871234804900723950900628676367752373066396933268760348395010910957882194603018175057224705792832735651544250368996339988912968415866736679495056115413578892960628423958230323881882271742196416323648117401438116753148207577424991044)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535598631481681683525235721757,309513051142384443018299014,568753963763868382827240657091032364999460759868720791,50221473052707606506709027520201256724088148553600535186163451,6646319050536147369676808988569894228966819596,49017005099412220117898102602114214356354035881981236835829518,696981373615856914605422396938591485216529,48213143994893766864832161782372551842658374190165253151442708,295012141214585055775704853,28272788565777515015845704153278877806240939209055022898342978980909336404,696978715322273223973710376501420252350333,28272788565777515015845704153278877806240939209055022898342967980961089438,28272788565777515015845704153278932253413732060653710140818341013530527702,811318243149102535327345917434779437156311,20771069283138417120559605580842968,14571528655060688924129496304934582426933578925568772274814292454270597976035846703075,15543129888862357991066396303414324298014433389089416280938963558527636259119274149887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1308548994827104266875374441859355512848517496268544326660471903311767625628493006581527773217829418670230411782378604862979839473511618645627039831103996407531526948629306127740258660085069262724983009354105385767605493840272392590460036954717625072497840141345049551245657519500067733531015975251997486744222748939163757676794387771892694365362839257582614420528578918445274562132925745991963374231687620541534881190627733760119508892585291872807854555108178679512229218325986100661780900733287067653750401819321050408062959825301271829033633822173241722884988869491336139937695268742368732059547262712784199453623267767829099882493337280661957327272993954499776068648210133399484397070300753107693081021304852773566547030204011754930863036738761998001572188762856362122406913238023943784496212916217319959385066756440248117012469638728208995840233357825456312448419269621414102089221839588871670671767281280653244661287191228101341132792159914517161893418393816352688089432009215645472311799149745385509212824382029223032577101709494320009475684833396153626556855718539745591967872072034524893801032176087093445347974637863198623911352578792538445954806053622384198136361071522565881358817734796679863973489260557526480304286882298004405027010314214951248028090334056354271417548633992279145846687431196957173823025791590611601790537530660999286410762940043280800787180829665917913268026496414521514038985680642685726200494005428051204962517849500626073235961047511202586104297074268588042131630384094904252738223230363463288642770726912130012535854977139972385217942821990331467180794397445943744191080047382423604117573177378372485240266808481716167097400822784476214052714887720309986792520633234653686310051013247219552881540956293878292541364539922369746974897767527357689696506275665761433931527971323367105100113622564937408542036859904717771656132929379811045039490974337723923226454186163912869218968290498919497563266365273200699465762463892559087369612839072889407915661107275133942535256533160372761495843777908802675739190196426267553595554009967237910165030567668765152969910181950071600726449961039625547845480090284254355401475617528568005247544256187885269685334572516943328216738140973398224967465664108275017890336328246567867418796534511950264055372248715065478244293125193280717319523008053787293426088100433884324586352901719550000979354853103565982206118676639571324734047089817303772208705077173271616945570659195745411209621785507783400862398254523492642168325956073690361173786897516319642817999491959945275062760879711771183466968464423411565588322299709522397077886684441826010459234354526046964311520381170636175190450653786825648474557615302175166075365182237364810909581791220987634560815749770684964036271884234972666026987430845147246660877948642378878718315341874319687491875312197966671514900719869416877710787004)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [285340733216375397418682392,229723651539590572028938265,296214868171344270060177434,303468423089032045108414493,2476177510334213595597859080229,309513052187263525489166416,309503605760807985791780998,5395012939919215651070867133436331013632231070091063347438,20771069325467645534804701317188011,85080734083956028188793194526219585971,718431830330100161803247955178805468122040837346347514,2337511298315580491887725398523,19797969284457771121734125011749372,302266581576001563022150141,25151445760793682226559859368446463]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 453866359672411738017861579786804393771216145081914832317055075759771215600144346599751520276592093796350700143620135874921075185868245846831440652758622814316814800761568879705961717185375578976428359437128886146783578515544720185049641143350791347164547144991061581170009627931043776015624348592557953677364134272137694105313165127499035792176016575739101243698010826077547667830714511822698000160426993127635688068599782760407686317161877863060748543654058006464471242292286336705870925321099161210451716815927236122305527126223310969295806454577136011558929728838700980302063680466099071866769744115982223241295160798499474624110818988473374972286632714107804103464669670347280844233416364641736756977394845982895420650021786319803794326473008634207927977885808646844453745858245955720887029925363376917662231438965086893451892111120715729229499437798253205330551957256005185467059001089011924784117608668573348416399499608726408383711481225699004590875789398738490727484583145676208255161534123016106770684790283808033390467163974600621769428932419069237682538006031560830512207989196097624622949994999357126176095615316367598249903421273325715479397646688779395756732073718184098054670682716751100187691807529694387151860744055479615193883332159085355784503831610852281988045329328558711430541099379731191459842047097323620497794571926145147232338137185864274480525667973120536217094770921050230287069256759967326292432106286912724654001459627829828147968007878072730436884704223768761359765946125457927212589848482572557580387580358403622365315169269055692815129262676958927038427816394485558764900162088013751541626763922107917559202431883959266676879271810664226898968035161203125924708765823529041664716704785319830538178538621750621237194780816663096143724447064323987862305544903643769560769712219401665654780989932729960601618511540730998330584163725657033724572595904928888428623107233448772001425975343232500068746673754543158548144702012794561303277235521245376026383188124982015962082976336589984253407761448070644187643137239077262759281922286428636215696261662949839263661524978986201654602140959251674686647494852964983515373407485677852791288228970211062659090152688832077535564815631301406472082951771943203728537978208750021631941702402025424185813062032944743362064678979136138142248458336271736183486231350023573116350825155614321280501823289443218169727735004308487964911586995358692609159181011067035858466995883011139384874933725458656004968321181462803074857736517441076414993395507900207079669719580940127612022723432961545313249836229173981990093658889011026800590832096332814822427606174738173906905645541795665966588151800154409867322633000257442399333265924408253358710279377746567297452994521328075033503002454229661752394257647073734845615537288449261257561792613432444160252409054214953782577644365533298109223134060753501653811158579224184)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [267202714842330342729107995,310729357010754630154504735,29665265136148109249058,32912612669078014511651,2238438614045159419119593081384,220755175564851016720452820288073432657668242968611218737581037652169523644972,3370388295469436248845491763031309405089422972272195067119914026060338,231610683930849411246346399145910531145997828915957106815544788324343970974262,1361292982524630194153811987910175198169675,5885393554064180525492207248824774394560520562372445653580,5885393554064180525492207248824774394560520579966242310733,5885393554064180525492207248824774394560520575568195799630,5885393554064180525492207248824774394560520562369224297039,5885393554064180569060980395871833921797938978986923051600,5885393554064180569062309623867618837670842786047203396177,5885393554064180569058321290843156773198677798554321209938,5885393554064180569058320722846556188123358548238548257363,6302340095870865085734649293586712458190636828907019356756,5885393554064180552724767110572181670690147808406441740885,5885393554065786331593001834271396598163213351001713822294,5885393554065786331593001834271396598163213362001662102103,5885393554065786331593001834271396598163213366399708613208,6302340095870865085733985896691856173374151285319790414429,6302340095870865085735315124687641089247055092380070759010,2684411491134491237,28041753415712228657766,27156814204506832849511,22138362966560944573032,23319386932842583444073,37782318842579989973613,37783183533708445108846,394962075606277501980602772918106602868172209352198631068812495471,394962075606277501980602772918106602868172209352306730657230277232,37782246789375407639153,37782823236932497721970,36159041238945516767859,37044484954483575245428,454574999821000794426854005,265995560072443506052450934,243023017191882102515321465,5068864935499926451138113838458266893434375573475246553359462947539578,454574999821002981101980283,5068864935499926451135555987531038654417238771702345610562121218574972,5068864935499926451138113838458266892379670467044731125247401291336317,411052636774753270959327870,5068864935499926451135556076734018119311735552929345797348506962152063,430395450176852902573918848,3329948375468710232280249856399024380887732390882672631909173894761092,295012730393408147817810565,295005055845179983930509960,222468621837166408423983753,285340734207171717782719114,2436534406887480370592205851275,309508622806799680625986188,295004169302566346658433677,2535523669077701467862737898127,309521316022434159706065555,2416695930350087028163940371092,3050500671640475441447750486677,4152226748816804698117973154698342496873448247801934562528835897281174,2297882708473485950775833807511,3774787495476695740991538817252069490253875461052017801967104292440728,25151445780136495286348530270587545,3235529323365742515937296745446133207504986961406465556153514504899226,309521317409637418506406555,3050435385071423718998961736348,1267796895158452968055236774557,3316468402135134981236086653949780372775549191846986589784982053210782,2198847497360905413836845959839,3050406367162404153156858858144,3316468402135134969252868328230095488285321816554962372941263483620001,84416120105892372283584253660419345058,217132697329763636761053915744421135256773386248963176209938559822287151745699,24989077512598686292373216516950692,85080409585209414523171599816181041829,158196469005401442247471547499281205926,341070393287999877031382135873687638362688092082740585524765161670466958314151,85080409565404791746280773473163496104,289506728549507508555955926079632519954033540493677196535816406019484691516073,5575850609245694561698136528190170769770597034,748369230270485459867223744302907686009261301921925803,112546599326177628046681643148717228979767884729004,1143498622293032326428185247381558152072130437067786925,718431830330100151832739882848606408499420342460009135,718431830330100151832739882848606408499407147783604913,5885393554064180443813805120295783698427251445436534147763,17039108837282381347396556389648739557519084212,243012685898154169305156281,285336157973496149828750012,26505456217012162690558339323913346196533521266923432742785601646107740872,4139818997736120915357194603209,4199240119621819168552352565962,4278468282136083506145896516299,111410465484,116242303693,104432126670,31878135707108065430224,28041825482103433349841,27155408843908717103826,26270433493932590254803,394962075606256549892460942070808091738074243571434061901746588373,18595290918178687568598,280504144097781209816550106,5068864935499926451137017712241157750932487734251021900422674947951324,3235529323365742506957830685674175313091952775597135194589938618125022,372364058473490014717528800,459410555597559907776645858,413466503827186209398770404,10304662483202405746448835208170213,49620097510050388937905349879765160204646745413085197757237990,285340734099217268121160424,4246586562151831937400404502840379618329322805674176420572905945877226,404842334245011580137165738710880970291731962711646403299914697452,1267801729533547841065360968430,2476102544535023492533533166320,7059120419886824217007519836195570,26505456217012162690558338593073308209423329953171451143042824845780765428,10385831779219156290539107523152630,15334650573902816555840999462161144,34015257265119369232541933520732726732015333389137248602981217476310649594,41965853317809993570119253305211261345386251246232295678169083449936104187,2786643399834032675108352711264932500090142811443043168026230787019613638069504765,217132697329763634350278972594588115852918638656507442344370264904233084668670,3733781919437893022165328907007,3114333281348627835395216654262723517904418596713474607873,302264220284728711918209794,2476177510334213595613159967518,430396040382586855653428002,166171106605404573328627895858199415622,3451268135470888063457726888663830276547555070734895612058418570644327,2304942877539479492129868153817426464570764485450717135678540887975560075228924893,3235529323365742512938660047401372237828789450361524036892099231927277,163514841411177550557688542918784338927,26505456217012162666035413129398028496628188151082100182209841128952220671]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 81151903719500814781960605644723747928000543967474009493693325421299619944371464970658079757445456450597485740415720806942096611997776271541624829420336466458320722792270973057326984251439023817595623136399973331112188609026025793494428819626129029695406362598314398708990476886721804254844504605886605638416732859132123356456258285786892558222924139315817077470335923289914766904181252828307230809638727930011675641934351340586441262525044535290120896585390725910906193169738912058795836675453690440104379750398288075643641407028134589976142766137322253861639090535588267459130293641905620752579124774805149066353614015501392352244432520687471173589787723773661462798071367603560062841298579536636349248887188318153961731294711141864642108007512513891531313911875647779809572542347400628307554543516563701086308616027873571293141825460778899630031626299413878512331174176354724195864004051552875878452263947000652318652434435069928102612925136548833286388141697560696589799742283156354167563167234568828159690001665997698721545229471694148007516304590754691974341997793375042277286199932510110139277334099038257386616233425765040690090592891033078665388966755808263718065043608558563057040256119519140198572155568885095848742120561754465152500598491108098803608248494408084209522672752487666276148536168616582837873723859553644542662702285574878012984488055130575682938953611638961828908180353959709354783307139111091666559721721489749404760152328432143659666433019153648182420901227644892259596641945613569492883190869815564094904664361145044415020018575746060264188610256253843579077016254958354040292086383451019105006086191994838560294270120832927670702725408191876092351736273820183362163720098882275745412628467572989298039096317233702170899444935314011824882529366324190741235128273666583780605657700048701404978572365636734820999883796407010432632187679684625218745458014406517710712954320529549220984912879943136623066833562378079101168184878421387425154384344470681829880552304732883821818121266365478833546961051135752406875462679492012911682434750377056081333605490331263186415467702662008791072925786316187243236299486357438537733081237659463576061343663772953288943068768259441363827187873424711830943672221678872398226701439562264739808485152292694030012646467155290216717528755464255042343875347542358221598970473199703792928835223238807482714973797141390247606225279749643729721648032431800959325193185581904717401111739186208592736595660654075344724919580713054330549692813190071639991039502914863620272462489081106813662905695000480255942096746718152970732547125281410179458570355083512204396527998033288069551559438692882482451503428474864425854581583111369290528768188462364249858682724451790981129249262384160885081321929322406263396882384383593230727025679835735993745152711916108827940333614310428013198435759756723715696089350886775071308176061412606797597777707088907312975848963149777681380195394903115900160722735567337453208390550525535402038325039387674396878475722076795401560666826068797395678307711050003086051298339456360093582383194354121814982930070694237454926136760915735634071760861038742273531813920530496450457065080896919143637481812648353680439610823844434780228842219610030557407354272046200720395893346087257879920981061511964505032903489950861435108152835315302076821994153150345583742180238272497790730018327581438044643008296)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [394962075606169740348957525317550322000584650145056334928440904725,297431763182829821968075925,5885393554064180443813805120295786116426446612881755393211,119369962742258068734349601725373192777118209896773517575616904837341958173439373771164869,36454189438824588594379,2416744297419720045986912554188,506863616798926354750372332937461021855107528921823263776794528975,34015041526307264086958490840462792220975438873694224798162232214230584529,5885393554064180443813805120295786116426500656077283839196,28272842544909617257611338592349863552212608268190118652580052303573077255,4152226748816804698111395683690163557128061894900822350694826338045283,5885393554064180443813805120295786116426554699272812285319,5885393554064180443813805120414638031899728085469916614054,48213143994893767132441104164740029541086993227727619442396658,1140481351538145740030682645361366135895017697120505336,65624331021129926870205739292448109364935280806627369255029961194222018819646346556596738083728805375]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 11136163381850101168841557069322690221018641888727877962648410830962164679032299537868305088386283197079469289892198537279203342285087127521483066226911871848416985496519861041847539775077344186320524369833182520742991354357151425447919056093260624711601019482915720117234871536052744478724636804351833212956871653155821859723189090296037989952558444746565694931761989991554980613805171005262167024618200688785891458437905610668570890981312622863735631753799594822977324610908460048355622948990220483862278131415931376975612959811105631202690282579228130751419278439477736285838131721062738528284841290946518358231135442553388035681693628726108710810700109217751377211005893328194008549239420186842699561479359251254503179452431101333201184163148926604583454570537357983134313839081317501871010046413541826061606647337894449803193551957703699474908470233212105656433637782600254303796152392439703266832252864114256399104270381822631056525974803969296880785901123436173124904641365302899952371628953248597144424636735718881112790854059065051986511451237894643048425166398050722942862309722151611806223473148514981347606955174157633679486626065114488988650527389741975070769180674077718939792588997070572814812220244281143320897312570151181897658682882735662398116410299054465775653516274635241554430312296949605921806300859632052927621703029928290595577138002419763849878930508603104795633893101137188122455984363329095783418567023169666721133965205927766490559121483400931109525131459278313146574922252157263783102030540218769347821410865501320765303427166337222881792619518817539722185992723207622782348401275907624650322902465175662720923336736904472562027710959179397772476797898662236461370169870724787852845761880271113302270318014836298646203285420502328088934418537113717834986544727659380989297974500746646246486209682805049541859391960785998827171640231181349880828326883599869967544882939018747449229376053874261977235904151319796488757368411523034989863225902904880428317300561322490329504967638015478451942321018683562569426097003467378198802606646649478143722613265849919229377487909089173822403577727678704694256343480251751506005551016602780284479160070777908894189702512873033053982221023905490210711916565939081083414813320672664257421190494170388415917126226121565971551053827390884546206023991708601876081900112112727191540977578405120319391985021202553241804852588558703052657680769149749013882650454398289085177666851896323111179898067432214258713186421976393285127397432032800667617820633714147424663431824440373502763610478505153875174257294583396039389672602425970660421667219611354243313251714395480468762673097360520149679410304245219319736849794093703170786396891514503759058600715909435406259560907224093791702740945056759582370265350461757579654310957005920464571463866890720663238672928608752674865613039277944154088)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [139213472980127156596399954022987095874661098606101,718431830330100151832739882848606703665326721350815304,163510459935291870470231136093296447050,5885393554064180443813805120414638031899728096469864861259,6130610800633287808589010862452756550461955786911572217420,51427902809841752997786600760037499066826922355759643490176613,295009779274642124652564078,14571736168055644300532463602443276421435112808040721785236843723308226396498691018367,51427902809841752997786600760037499066826922355748647568592560,298632719882710292117212862,48213143994893766195722691545463079865766336222594251086548745,48213830561894541612928813353319215024506613756226279465471759,48213143994893767132441110811123545943386594012534663508053778,811314255221706436533286180672138687106970,696981374102783336583550480317240320872375,696981374102783328121069743014836098224057,26505631461612458453871837791631887802956047803518399032136725705872297922,119369962742252636672708484159278034895800669300806123182296475986441652165092428598759423]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1640275019596167006789014176126073058932326592386986754651140977198286854510958638708674449985082656712579243525575705202423436021413783571786971640339161075605927314364165543684259746890086168180416745086227899996002541385289988173120937268175858783270614486784362225089282750173819151707120167507557934564554264419266906784364129997954934389363968266602983912322109856528206400358349686887317063202837708936822235751005842880451263416374291634427770828808560287068920493931007601256143322766248672634092784977271509805819746552906687976815412602050077391115195797474904370419342949212077185799955931385534150831858296012709307651747269431451046760497436436567494460410449168180990487323686903602242091816883473417538752931847683752462231117559193391411988370825035285551603869610855975442892494993449764586827934447246571183042088745034292947460042601113248298930405347351030819030920835552533907549157269496139793737550579653635544499565584266051601445657213786529356437260571678872019598207539229661802220883973315744310729442535905270854592298840450411168096397392610417590467122457936920499289176104497659514403898442681846370508889456302742986015755162943779763095509573633710710007563390833657473374172338392400266808638460362880661972932874326823622123525649592323006263837496008932590320436632128158295551192287830823247075449464073176011204018817294530967478696953298081001843703422968859866746927232659985720543930106601292416773999169852420801327474156388212654101126247679969072500461180232399367039561241484097777565949284528298472286321022271047203571043139559112556175119843456004914589546791265752302797259075185870092137575384597349640381173022388202304927499999760975244545357510617303165385484544267454934995118322153950340242759303404129673477556405782826646160103747636870860169445468637443092448844096744633148816238941858273704422234490366519459344133894442560134961843845279165434123930206175262914913093687938825747877559142410776360402278887502268917716161549806885672561197730098060569453916270846651826282068141921327084523706562843999007416966547897574186259720821871855309466319186785610871970528177197228301378213178731928432876579227913835320078494644954268378790336143146780619691236934497786495721318880569595075094718620437290393275193889131472778254614777600890419089880342418368753516942930689549750258209136014009315973709365762264864521904905487536791667595017352627726766798712051359910154427459705595527002986420630445665675393516349077709261054379716864289610852000121017341920397846036490826141031543866749030260024896590523756026373476476917648163273306809898602124779049946067889922712082051031332040065460734666131221984822803317254041986161733429764717799367791938410220271588392500776069874594801973908443438509427885226604443191271030961909171007285811085220378259728309047550127384394697358941693928)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [5885393554064180558159314473234866887339720852994094190770,3109912123005168592740819751119,730414678998536768080819000676699746796266520883155252,421297379818223640557867833426227192355446147052849205346640515476,28272788565777515015782840948504765559759693797959690995957239681624494553,5885393554064180558159314473234866887339720870587890848236,5885393554064180558159315284560979729417308839420734919152,5885393554064180558159314473234881395630183911045580378618,2436495720376169118737812443643,3235529323366747982680103879466746900373677605950801033932980844679679]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 28168481579849683023207148401436909235563090318617433004702730278753455583389995992478827288429928910503506518761556091676324582182799821515861336157262179280739722316749553061876582178845723075247006869216543715434560083814060118191018896810741368238128494106872348127539958062442252433852997574618597787887469273995788935904491418487510260105295383799834709943691154718195846041573248055979156305177494626994374029008342852283591214009636227549253397893650503798189281763413827318537404949667827456693267876625238994104745482345270258756546236009485339913578670596740703013545760733842119386277377471572264543872913075833244737852494387196807323190877331478877514414154815444740403234515825968525697678003974119478559861740540168213018297543472416248707592020190358005884324713960633043429553687698240407880714655015525675143056040539244891512341327492881762517093853872974477174830419374346385462239543666701624815308556379296829308618357769528956269593632705650919654004150498782176367355328424986823824301649255417628495410822364437720361693007587631226107697183543909338955495821126514768229735738674971126870425439770940509951659150649962590377876399828294618627449651169087153855286806858490724233043104341501880318495923662924136237649276881766950699312308517329727058685164576296761432096559655194766205379471311032166161857159624329458320877667621923033724559511556306323492699961924913910202385598534150118588011731415949476209688822010878459106026871143151068133408274610023564123089755458982696657995908687503970576935618016557783541733230949250515154544313508331169231736702662406159200854534386192795462440187849948982186687074432676435707527333144502730496323397627062734943149466688367669903976307443311694623943759443105226386888319537159679289406645996005404832775034606802870033780385089932445064632773959008254124211636210710796108342772509843123254287577214641579428072540979326999364035641770059350718243861388725162469865261033351364700292584507349070025098508754556803107700326357200953396215063353118112773372903057723527593584175232195900413815657529107055447518529157190022733076118339326735665671170848409419062749816419852909661406094615707075373851218773899328687583458957551881462393670162146807092430447261463344279598607090698455109735845116063907800254059533631142818312176312141571402234274405610131960814894968061555078198510072904851128199415989814888306779317710496629741159853176437029193531881290701931252016904441940653772239966383526036041291185296792433467985666989362535080748437892431002445667643159059322726211083141387355656232747394127158594123740176605672218827708648686853004072043700966498128487765414828617728700915691940119735443776562137811716416605168806068859778818662971836426437656281884368024660108314438013658622593548949346616085288397144)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309521316328595360207098446,87699198038342303690520005230542810506021328310993,3235529323365742512945602893818883903141408024101421914787809992692459,217134132933529266886148514869133259372757999546914154603538482567990052049656,4248750463800889492696113763071,217132697329763636560186660208392883080510324966336974232988449362523072516932,231610684092614029972903338171172946695614632345848246968939572431593306772322,121361441449813245186121411559869178642400367602184531352422537309619501370768853782418307,3235529323366625296227290168255572818839759717676139396046198382973924,4152226748816804698118338530107675222602999167801187813688915136533490,15543129899718198341943493806475310872419662065845732735598413582763715158226156573695]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1502591052400090980385353230765539016196442639942079499334106493761865818409339574845344276395592682959065843625928034506169657657593721597607842975971686286502533415397239974189590475742847202752262878808369555131499599128928994688512421182946741393831216382845784484607087032386213453450036154642961215903304745546090361073205509416280405154993554607432063230449116509208867205704412455678147280367524676365171923713261759756657532311712130044870397215615291654224873420600617441632898315555561362844466631605622749713500597262788458758745203962581202961234830147110195492592536874070713256093211924693445074630442264683217240497944149026478895273041756772904075051292672239130271812455010381026454373353955271496364671812342500989165687403016127006143594511987403760112585406682341157055261413983307513313894743179989157768587317382083880511900576274327348355701630341960648423444439658868622567054149188922109286598892869228712419597729832869841657695782232451500054693585958358921709058762261377595609283838637200527392875599064592304318783355550019409896284591638861408670246278877434354910383859523181011271821798506016824746985074355795355111091245250781151388084869076340572518510566953551669880124740134666258166006568448654102138908074896813393216472557748358295166082169071962164630582133343978111373956686711690037317450521272968027155735085095047984778927602424421011885859613669218548573749294509510245892353499192771236177288381402072379426671527699349172554428450408912786231688754466645943277016339610424081091114929787215020682380809647786672378343789422172290977908813312593994352359703141524199956676111091520514651732924147074883020180857081994474283201156773408779271644411613790511006052039220578140523839897526880751759012500463177107622111645906270272216577954496574314093683322064911755871275293589563042627462789366121845428303014417759341492539216470972648813564225813417334084089420535145035249943433968099314737314912395079853876309924381963842269583433624517082757995362488965518195710857375049754784556232782949772005576875234920160134084345730321466976787723789276455782942074438378067798534747870667072731984002123863530257259689432563795875301511971632726535449753749797000323766118467615616847746868531857920685549909814615152871319886508759017629424671601637731116179315850174587259423055790498949797891817890017663464372734858532152697760787282304149016034776830071580824802739521732541148394152207713639602520062051740730280621836063357357360865753718461165857631492348044436870274919625692280132686931929217425049705783506250772012464746962756840735595864904526151236346072806588940531164380836328298313225173460636250515126312463753702478277932922725931197368528236454545339637326749645881413705612716527029145293666205005560890346089846375061413225448276260169264660137786068772840)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [26505456217019193559438435262259296195002561364352490575568747472750564548,253892933046530587659153431943856248005,48213143994893767132441110811123545943386298738528694588855794,10618087030104005717689111415827050538953965968881645573625,49419034160911528705139482704686942792175619705298478001608187,287759176592580082392258044,287759174430843465161397757,33507709355591310887694276410791423]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 17421536372899406808643731792666475502847806624456465566841857646330204060909989384614441902390802452478391820990512671177034685158335374244850423987925787149251173831151385354104289455376940128915641284564363941261109625675895777814836188930187543548097070950250884885798308470778234150217253968463133461514026311449400065524011986997729731007911111358856925186892326118409931503930539041945639712281712081117002576939332301981429831250646915979865489862930300943623132861289588744443978292526294561153311558305143213289424867681404241922283715028041987482419278785798361956699914181077664577179210280096833770713087769773180692858611557774899778616324191876286943646611861355687924698208248111535029866470706768013427509537532057292117889823834733280190412368270349687389579493545001264913705205814383988674651049263675095506719347505422228692429146499837156576521131649966433700177127936011528476793079315649776978364962117326718831017083051101990641270984307728884091253579914003625860980921030151798244422174948835379820151791731544830106380167461224305094327498295891356751875552675940992522564826077328541332784229833540195346650948988294157911544809815583461003417084463168810753897687114587963114596458332855451443816767041634043264197345208416715773155642667360985430169406940054599180068269398646784059335764760020298601403835685284070921725165778017728741142850441708044848128374844363905848963517354301081897950274980836642697283950316199091888789717323246040974874934679394402356226292136198204651019723992887014789827483430010415189961762462912496964308816117395279140016609357698810648730253432784854251062627311210851601092896036222511765803337973375355310346348193965311135010729221616455761328869460376107742554562343589785997412005463196770297681762776300062127842252033917971383648108318659648109601456419067447984582979799744620217698007573571610108318397993869325378146688367648222905578175185210039652490996356399327368242045089904134806924929265908837554168713203901088029478179060532204473085433226757998773439822912069909108661060169970425728888005630686324611502554101109285772382551541693507980042262294190697384392151355101164377971070300633435266374881541097062598613576157551722849559071207256037490618860596940577898852883702165214004077875350336145714234662650782650714176908237285663137121978615794264686922405919933038033577975326938078592640529739562365120349399043181758540220389955639915041124489377692641748121548204428581465758541306112415071369126044047456580665426227131926889223316433479322523509776270313194599687001151701426064000889717381717553301996927880990382934760859759461188026728336172190578175781295442378823564002208620713488821068887675653383015097666483834300761623261827159084008658452186342535250563481333338956281384311520329982145180986275152779954262288106981509957)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [345609092598874879359810373602642309565644655588223436710043535684165669148263,33502782352260217525911,2436561009454392650077930542767,2436561009454392509322188576432,33588878675793662202545141379061531,37781165881482762671999,231611347037761819598550408250719315987638816171266021523948057642983106729907,5885393554064180558159314473234866887044446847025174992889,23041728512206244876067418248206330,394962075606169732675360289140433387961463288792299716872787384318,249905248999749882155722835152472365055]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3031212081494137772263657561909460310985169598943883051549049900146761776119284067236328007451309362003774228957128647457992193349050042767745875140079534742712287322431199269297849850048153652805845145630430277395487064981070387933856712863650538473165234063621271232432337878166049278713900224312540281339411732969151696454566382646556426700163198960223613052007934974141092557272750614715440364819643682975181534805773435079880116379845071922553988555116193730635015438503450212943608997205930344695870343852779632198580617577856834999911442846057174017918378337584625597589454591443866739710716632790591327811780914300937818382994774895572255776138395011533192530576037749481371052799926609072404163209895605089032806722148432088869063782871350157023824432150119682484141680971958765943726994914774966055815424323632228497551313967663393254940703473033412348351508426284966553837639726682914283315778665137008039494491988762532154868830733750511297953592931677658709417433849893916557843493257005060304230302621478283569797356079479113585098875167517898471803656556851956615325976980352996480141163658893991704115737145433638738537047613826051188875015646090625587031386412380416074971947917369018343085231481190229265401411753353162438867329470385300317221493314747777024518259559906106495700496132534335142034368037212469962499468010012650911140116322602669170360859229911977844052231989373285704967238546890667360052546644257696127868542106396307737455107876452664756919064040217878065331607713789139885768400449578079429970257343773835044802243816060571337743325792837809717138440123093613276210032399046165811086818637939994158071389710597805095092405302572944616836925147391059838452258895541672682858951605320867360956054948940120069193150876754701729621606405555188700693718783710109309937319506243979569732807640927045639205311410339657475262980647736026564763282270607498908964563124162935477976197173959791959520566546587612392635998879381280644371074585134434594460003195202928143808448723560727032982822628690424294058401813357650346762667450031671921399280629343578738335027648014762214177239203113264753485656539997761265703848669333147930159669445499848346371903846803330591834693682870115949865687388046433199061818471926827360581888752640671967948728355513520186395256227025921934953714573094928579221122215239101933322328954777508876486415637856056460004487290623798371250212812140543548614385456988717278285587755572218435581784295753767534443811061732276739429096434202162085291840326224561804647958213980078485623060706070679906611101040798359645526986626024313633726650760579496518522516728860228287009060069394630184500517959112753628170418381142766693042298054777058447722783747435409535422823923332034637791471842953858607361084748273629163225852384359436179687358235190995717655457429393219256827223041831917348752172129917)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1778751056525423712347357244895108558808867342854472903522270296597419735657666570,26505456217012162690570313041363369629757902293927103828893620815088506938,19960248361078190906855340584949926,309514674455893717126699180,20771663611648464424212892707150068,48213143994893766195722691545463060050262341349373527056111894,1611739474701883421101460301639597820172634,2535598632220308216141518100827,2436561009454086264556117318016,158196469005401442246895086746977786241,4110115682525761090597178857858,48213143994893767043238123370617536972525235570321977242474939,2535603468217941781359764330942,48213143994893766195722691545463060053889561620153773226645958,1361292979036164635103654422701821044349390,226183592854698426966444068107567889436018354603992788355901763563698445539800,27168509150291025766199210133400836958512684671867909359880768513788271088,8544950484755902493164834337935074415893516352473086070239344281909789408869267242855487188687359]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 39648217901752684811746782143625064015052365813728105539547201627014600974791872225781892451801598500887518356438459848397451452679695783615822130063521138881018623268861007205977247635947599920968435258566528796632455276500418250878166183082957602054598912775178266704317222491809152877172759793139312488817512805145838346657373771177848498280236334967359845692184641304112117133753056805286438864735306921528895277104744052387837262555378228771365314882370641256221530272913725342933550092934855508609558087359546107397009432860991173360811880750335420163756830463901389162329867139324918975000746701985625840795523030020973817319345772982933059740298010962639323474949895435459424812448745979247058414092267564994477276035605100640024550979604200926845164861753241873458632243598707315190229087296251976726379971664637878614444487360405896493943803346740106089367383669766343944197895275464073129654901437923059081881378951070578632475761667201864277971722354440339622049484460761269450671758000330407444354058762566342851886771208607409158318720932329266567083091676864019669112712226114569328696715690323928034925741914835719228803529898094843683454941733580643866848070887641593978740544914006366160426334136094337344077342451846183859671109158527908373305122052494531133382128150225128894066097692868024329883768001872427085683751081372892361981747591587358713274442935725473466154210479292838197684173505472307763653493269697239707443426588813808143797112717710512620064034281945366085332120152430075426787848458542050580175589072482370394811003111769690588496238948157182497699526170590070290349886852439440786375665511463283794983774272060524305929985749118980790962871072080391379309060089953912455803218953122042064571484999755439341900640226834247017736096582512375253462794034684973744094098886051799535342297450228323469114055997922334580454025298256642153330029010361154649163448421894249699196915139448099707295995353064801110333362676055270765101452761488744797734506897424660299220259499981066213123965485161292109244247212745605171224950158200012756810117455955052709445079887411753665116569918378829097513502238169789614354117832090019551907635869128205962873865868401636004468391871095547414893315508194484101564321039496896600871197573777970093666758996403728635862308538416719166029088485524748960706715166104603878217929376854867051198191483443151439362685349232327507180779243063408359662905694431804411530162660455218562014585456171695019801039264411662401585736849879250244069683425519660128572372222385647148475730445271361267173051959240333738973968306800683515188292129219449008998140470361815871938171891886245808244882123778796900453120811372357963315198292575298254441564832849319509952128696870944492607873351050274045442835959418930378267182323873622975326492497300900159137596540362237773819042018323483203161)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2535598625872718559214879070795,217132697329763636761053915740767158155993477816181042472343538870169348528728,506863616798926354750773746351034573071655171998304893475480328897,166173459780896679909233674677873629895,14006229272341383121496802403646021176999369469,718431830330100151832739882848606408391320755652975543,3545749223199817133236352670648,5068864935499926451137017712241157750932477812595344475528954272078777,2089885798704472254186555857853,309521315283769035771763647,309503605760785995021441985,5068892916308695826243999528271778228321625636886584224888110728534985,625339944926053189786065435433463726708536386075424376394152336330,18300791544543574383565,226183592800783485212477319163630805550675649390477714314023099386525230488533,2297859725599960406302542420956,1851290281426547458974125163243141908421600,26505833661212462083694248153575745817326723387706717553108378268057132031]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1418433285407489219178343663791718780536180271379724325475102422824526764936657031885171955267316637481875377405377405728227921471769012453736282807592364409093665115517460091679580381489562836597472422489872113234454228767120391093056491188548348434046110347778056093547738144731954746943185101657188238481509303357204106800395480469010822231601612944478423305270471960537203353402339655511482021287070064799455359611185921852247709754168987026750592679651832548745516077496363328673771522593269126661844974788984892417639776186900165376189329203806385598955380506357092013617401764221237160345753530869004483349620334008677916115793996267382439163540849796412512233663335003287322334007824244101223093273083173027381252231628090469394570252844552400089164790458785087600484738207988347073748087548010024494314880287282756784866325021353932277230380182245369986092637208918161662854994678000646398025965854484614041947744725493801482165556183440968419877812810101824584341116842535737720810773488708023197970537302549188388287010911799135241917309397017149335741751803102178319617421433895917957822578154939466249033636174646215956487417502493173910939622757920062901676826514292809879688634842365589510832327413263745603761728593005992369698199772054026699105568255955853408982687081842568191550584282137504830195973975171098212751814679509733527185841155658946593480943094186583622136944947319342884893346908867564400896056971351286960312513849641570369196774749735543052739419644179564306362585544235698439499485806207620162645182298821971970872108938894066268901936242052088753070203154886863069518093843599166853409217843049305159327222742409209477466768692174805700433623262432785612120330979377485760322612319762200562210967257981304577724428552619276942045057094384915887086113363460421655578371088965296830054340764779420378074627179952066742750467627441199951468507254202003111489550060664177604765295909234044080015120743805075210466107919430384521461486559063316025593356407501468738868249406495907644387104843500276202361923586204650716714658799321806953022207158953079562633740768055480339464299312193154521730565786401237444156138995160523708048308335110804639587752508760687025234981184983780750815370815662840972100545941681100343872849245562245183921128263850976255437672508990563270771000788678603282288907909423472828145943580498246117150888443889142848122572046924760534344500361299732925473075385871324031590571762522066793682162936120307218866646012628943182252349490154777212235019784054438122152369765722008295273531699946419887495500846043996563260517594621643713903107410853730667523618833312305385175863713689606559477032289607881481201612035708268465340507552310003776496259377972407596134058202387109250288114985350174640968060545064692201370102722976650830647199487001421257667292842040443315308492524405367078950000001468162020)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [48213143994893766998712866858625410777577776552055033786457120,159526183719609022944334748776437931041,18421112516689625494037260256168221386678557879,1236219934611221810150358181034235354762361511324441839,1236264515272755527728561633639090366117269122737331449,609854464959148970288589100851535574293839,4995927776945348384426879021370948540248612176,26947653267193727725088109682188298434951486572106084029468758386943122873,48213143994893766998712866857814084664735403726124422204939769,10176608542082841022254280262673208221071217100351355903487]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 17278593548958912653358451837746108111592353669736758694971508658342475392895474791622066617084900908531537053062516097307330723665560307712964667013412428981474418849705454817185510275741361160753586433357932905831512514913281341704277280278585404912933651575756195900901567074071724441947318384836600396465004843531487297962785431070188580905776959721661378902100278280948751204037992154871643153136370931212800958375590058037259700938458915458741755365907191113090955737842642855182112396082424562306660359879145024649303365412848310564412949589934955054496458400596013874219138020535490747281907299662197206730426870773245004229925123753288282610184794062759054913486491917654752258034377458747748956723018839646174010884391103637144488268590265536286751355346832475867150376858857713234094948372612184861596187807561720632125537228589720419413688238079002523326343609888672256190511496309546704932456993319879336859310241814186104603489269309589607726919202190366129231922504478640499046272325722807882658295567175226919437495325249436782517152229238053807782291650550459731105454325238443683137450910480239514684652311574920697934709778396705742110464602694197918076667009281716940099513853681916094500145072452212768554147962191387729785436328440728618731772309778340486094085898107121353288819538522559092871433735067673730199498814988337593983735909842639649462933583961816296418139505410259705485155123983880300099295696258352780920769075730910405998938097507784740281784458880954183678282463633517516629914140199164543469560181507679609098735463115918389885001800553056309753114581930277441644873914028000688563063874136742838430384592341560800217622238005256611306786562596507570096895284779353380182501538424709065842646869199104776205800352791127585056479614578369930381626795663949898308012675722341321973836656769126540232228651202541125546661472822767942638118410261088514252868211995612897061689575357630345922533872226795400406889122930148305313670401521093020686354279379097790593274592741737680663010332322541971135383456958124407643339968012423888815476016710070912534559114330574592488776178505592476818159612278389451466696561001354116133973244706290377525779227855515287662277819100195350056435273860128881742480111393324067838981267579626294373523324484562414052699002800655356967002352464606421687254852883068909187719913502667058426597318703054939124651232086095858923747780929021839850093218432682524570667058802585772180951684174893915241092774072223468126726462805598235037802872478462395376617834698583909445385338848336827498896521651022662582175650625439160958807141934052425263802615767703023457950202698239950326518606568282505536151328434740073939640876787406691251158589648852840428435285001429921226201186452466795522414838332310578154746212479529868319490228887814543933693541423627966642999183453360287504)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5885393554064180541835066755104258381925708445067607203437,217132697329829461161730787621811438662479566678633688981779048941913614475008,48213143994893766998712866857814084664735403780178614728711949,217132697329829461161632654024553522773670238426132573070782426784620421472022,33131617993918071922142896847265303449649847792564018702362023598159224599,28272788620085594508440119194932448525039664055652254341429064802742755114,2476109802223597346412715401004,48213143994893766998712866857814084680452915246765478941482892,48213143994893766998712866857814084680452915246754483825205167,322073254092394467887806288482924046381947917131115865243364368770788079099826,51427902809841752997884622021672307539094340151055076452917176,2416744297419557916401938358202,14571765825304500208208840865067044157209272755522183759616586115802079794865363378167,3316468402135134969263465776387033334095027859002160444331185884913658,45499453082602249558367065201023384979523124649182735632874051227821727743]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2973067167630425088550890782484437037403563154620629387784097926725263690248504808718431161494694961121917256445258105635252103065152408299380798362479483759979358946258294032568569167491697212464239440020510752046314560910267063073955165689841686538319298771609224597510985705746870215572929228911836510694323447159990395093531760574970181789918142495756243541461329027115860835854879165559640820382401459825108377461019994470794426532185269583606183302651820378189491554834793090896272419623024899305020636120647912013106274369427638930638500990703290669347127600597082462607167925107936133124886944955893796719947870557119784621493110088878082943355234141933270683167995431168242467714233850818784235854446414130022029418206731022896206911198894755260195897323818458831584333155031747433356055658662543659363883285512353480701473024345746985238192162644257900334503407897954848312063561994607324924194501855529150152325043582876889854806748834739425352565768834162685851830292224587249276293302110564501857117675315574228043553549711475536037860708568880312088747631469776054218260792421264739273608329985273620518200109071564752395967774632354969661937578124709339006761554819559818640228830460741353705554379240726570536067605056908709331175301591544430011856058009845760240480226484062823392548961077439345541131156553419195036395808164503248131720515814700776458485966465083378160657706877205810540605979183033817967017255424396478432949017451474939483482644572428793667976805548925811734510235837446586811490867069722905993572221015347083505595934805554492289935805248227861054261977353484424375725839300959957908362520176729564346557144870002959442918767875700635626608316143957731578996714811362328205084502937161224007443684000775625398260248433550683337148351989731520340332245217974239115364584117746730449966146322880602578041714212996597520715811059366175274122616351124468083430322028880353862653375565393121374101441919301340847136962371039379734592329312020431319212984317626005101405747193844898258372934557967220484056049288425326722445615449608525367298674192289542772043114829721716751975041116285841051212764475339468491889702916931498978494950388522834305293220866893963298237126870850243912856949703797715610261459372841247929715041267019180071099489157967114526245654058323549349580680827984600654015187107090388924176275308589631432144269611794702258669814820783498708634590481889295511297825221608706023670344069422251639360308212585957997240674216836547929984854150495304526253854164925256450781991412957318661993160053391639326704014021781613485421308059881907636408995124981472116062308800909823787494359646286765330078135411225773388693325081718777870330313219544363028178118774636317284089531673829475156066486163875851549210203849726992381291882126703299710178681914163626612)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [19960307724162634261576700943753304,2436561009452933263878620209457,309512165590534122772390249,1328619227213506236057356130780558743200174,5885393554064180558171279959274272218426817941851194974691,70000234371104437362627340917431563134274836303530350622770251796251069259895215335674074458126705151]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 925571052263544560499668797627808243201922928322091954193947514228919340995014752850285711142958699193022268877919093531543773275986178091663360231424026399984911359544913989814185828817199717875969557392353612562266493954182422129440342170251546156179385270446381150175745466175654781822095662157598526379194395190020247706016400844034190194249237334663950899820798799207459867103032050060712173766834567505989496152180090686511873461368518879392053045218373524465153818590266593629355849818051164914354168857681891659947616977346001093719954242760015445203498528907721880007242627755181538399148605038598611026505813698053304286529098738615574548972163673641847736387988023919943474497480695535879756858423563836949184803333848493553185542269829864853287854680604866852161632301068593610002318600170772093792029567942031087952487293198550652186538031336872911815536596558989913119847804882716301742055499602249258870210356387177841470864492936873962596348000177864080827879612985838053582336789553611095630809121523600365263997800134838888695589655336746158023097576201407042082684089282943070135716446930830998815440698847633464912116750675863191539755267313669527816626738478615526763150871479048863278563904599971913441343147708507241636460582000293700090362049428599043783263164424723672562760134535200210613270644211264816854966871648781166528319065187127537591715563885463083618942586091034667750356895345516985152557078112402038829861540002167515715127465219561784045328415379897089739437857746113616464910391913254475941181159281284693178615318801167063717024159303913297677212169740549855115137429713795522537478945784605651604235503564837376396459075973548647347146269380407272054701101203609242776184576713639668288071419610362125618809432554242665151842464979561398306574870665263267786862499188766794237611828509817917615682342343173410018297740846325174510057106159065768868436483039456341328642129888110129157308390754171620228373070038232071699925755614777988691905457187097366946342876423075761836285661229194054976233338654001648114499813490375736647747745849108631879514792919337839092486114941007502961870051091555265397015727417263114675807353944202298629009510148360554398432676480492778187614643307076371705943079164486345960411000529517803284629156816465374898925869973251997494323012555027751332829062185323160048207719349277939510212428115950593305022888904249232950804700113681380502144984916769866841735234302062842408088803866883245206239090184317835602368729249513198849740969972510133732428238690216981513463787843665102785060085433588808467475854634085805012093258918834015096994412014325184406895632774716338216525867617747335510748255850211215880712577580477231193365163363844760206579392908337464452111019202913047200928514011490638290104479036645379324604151144913669)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [718431830330100163798225922253937790762415581672956499,506863616798926354750372332937461021855107528921823263776794370646,3451268135470888063455169260798501197414333511415731745408257637671633,27058081208742375789257186756142711993882840824328393822083360838405513969,42076281259358642590715217339334566042045101702378404787308410549922882390,4165706722150380018016403635985282314553396504692153256314104888353651,3302988428801559544587058930193202147690776467813672210435174300574595,51427902809841752997900955575284512585338663490664359229580224,217135899780594038038545758205183848076079605275153374071264476442684753372124,421298184169972200059256660626187512824732005451518264927207744502,309521315175594678951896055,279557613293970073548646727669643027662917763791138042721738500103067730371583]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 62994484794507718607247086031869162503490374718790250647162988607079188774074254466165419273481099597786292710747407716820074773488580058380220021488467476002924354933473471636737630891526512224608325724790161019769140644020680369696266607755842038858078541525715025466435776157419009101308535413904000233008488338610304517557233902326178492742381510614583190832872889379403469724113738247810141490610256986773679400103522786511494943685012432625471881287195913471382044613271521794614809138991935479750888673144371219898278493568381200421830259412920182621301518802178139913384535537988155682369405390799084338221599351638172145091811889994671009587087121780431251065646786965536075692987548080968620732983401093820867052237911356965966001375579493404914099676228416806250554680525337223223746479257251688673709940117039291758889179561509607489885709369990078908066646123659208004862521786738156242611145539530324529408394223999085827341256148624771501525989710665646185201352727986444270979072465596109787021885778895839894503858367260482734353453513829201560187598013271588363863673328044461886321450838541716619777104188663656921482173435211020256839102433715490994550889138158822369975569757840815672152114875290763617654211856142882678908857961157272805894372278701187505727221768531527319904276640716340285984177730290882674300656807474369601620594043065364993258065758807628216672894182205097745892211076861413114716176088066345564222091054792318675022880122928952873300951519291341288763985141078521429644288308746969337797710251434666189613891336300003810187564812696555571545153708276132151408149681806262514728237446259659889747173004085801481831191113807706949780111480891476078849564758056151445445167174792448900752221310672225004229109068030623173346715971369922203931232980654545909371141323281971672924788221790427028602002194542150694089072156230730640354369707739624053148053771786251869438965014927908013370453400422798094265590880550728290442019068808426716518276539686278694105853220201938361806258900037496389012608791429523720969460984376150964765661489530042481091316850743092179657564548802426375899809561641914625087480725167199477058316049031352276628369155937415201616692281618994449705601934272921067882770173357615314237406692998693929974418157585290963836294259074384364597133686653669335178131098091012490849762722163655335106607347675093927600289269875112474320195915335871671713873413270678227466966940187179734173422673780159547040679760073715095371780905160565328646298517098559107232234030146433909949499353847980299626762876351245587123840816797931413764560324583811281272317128409582547502186680033691938292132222519849089218750839045259002848098454854504494692920875377015455900629840970451346259598390459601082249719823944744153073299775987447002052239950220541473405416101174588568584418552400)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [20771623922597570891108249540289549,2416739460830547430605557752854,82967494856094449565397930636747843243666048261524813457744986,163514354573912641961539791053739877471,297431763290788651957249158,6302340095870865085735315449206194747673781875536091342001,5885393554064180443813805120295783697836991663870552368307,5885393554064180569062309948386172496097569569203223979190,5885393554064180547270278731764836056216567508795399267511,718431830330100164461703946748637213893623961864823992,5885393554064180443813805120295783696656255923570240054457,718431830330100151832739882848606408247174778030187706,4152226748816804698115050151423680691037040878136502050556908816458939,718431830330100151832739882848606408283234364596085948,5885393554064180443813805120295783698427359545022267450557,5885393554064180547270278731764836056216567521989538800830,718431830330100151832739882848606408499433536599549119,5885393554064180443813805120295783698427359531827591046336,526609671486780827256767181012913962870297217285893588957837321409,4313986428819708536887436746857791183833474804006040298789987790283970,526609671486780827256767181012913962870297217285893591160887108803,718431830330100151832739882848606408499420342460015812,3235575398097224480226011700353192326001853069675486079668503909950661,625339944926053189786020833932432435847781912703598583607098008774,217132697329763636760980320031094725378315050858063999396637959128023481148615,526609671486780827256767181012913962870297217138319636367355471048,48213143994908383130047201929269484614567465801464647143843017,48213143994908383130150658402880953666925550229404388342817994,48213143994908383130150658402880953666925550121304802609521867,625339944926053189786065435433463726708536386075424376394152338636,394962075606169740349626634787787231472559123888572740310556894413,289514900702466087717138050672833970253622978469479395627454456116378283467982,62274734608589937357694844883340346631433498148652272273122511,31141076592100663125335,297422906277429148981683637,718431830330100161138633957286347531634088718977918399,48213143994893767132517338048997823513949713362014588287870422,3235529323365742512943776016772220275548437759907553838967444460070369,48213143994893767132517338048997823528458299063034421732894207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 266300496788302546606314376957128024184396562692217179242380207160613336600554416296754490868709702374237386788109011420694983950242126359380504341288702635703741271849017718470179484088717469232375422963727513429146058609024461912802288300340965957129770511027943791932051642156100620680580527923496344749869196736535728986494891523633998083217608677827835477581929589575637836142304626697656877335481031982885513367674290818799753217861890355006246619061749810030354779230473998169814300352293939706621415045693271122806846671884585620647270926430909362318641289531721568006895478105639547426212901366794742913681521587183562780374390871188916879694817601537041789260272627758100964218785764776203267076412297406903452814778086099263713627020870609811263709983954808131249945160781777379064171450035195856704726088885396156584746747207341313329312197472342506586312942971150532639541612152176917489563604821833750772662784706615262741865630978548611837344955950564370200697646009051871344084473907884620592313149430886773079350131022348765944197645566049237667232445998404194321986360308053876221029400067550187673798449121363778327238059435017409316536696428921019439925927233460445538242062569236329634025223175663303977337628104867476456236820917633816151431556781305549031202730943603893664654242984216895635107811041058644303521437382710491727681620557514082197925105419865215887058628100184620193844872518820813302927454634826245022240440667402727339526441259771956664471586540942343763255975462893130903102948195720893057665467082144488639006984057980609232847646035815592212967709938067106801402608639047552729200385400909952958129889668527132455914856536817043026305825184519146014800897537097736449952947896612076133375580629641280413239346927264848365006138361985306295123709275188011449675011290423500850978767658081404584125319481658396498502418421250022084396028762758294433381942680003509648288580481166267141473653048017962674080854872650425452889066911577445811138547954034246862109198954116916342560019970802975404805307960746825737270917247633178510805703547957422352981892436951335960815407270651046595065700393243476168336232013357420426923037916986623515912706268800125533982920074032338153653327483771513364866107011923585810925909848333540172900891843192728933568879202943400071815888290922521825180998929641750559146782065088628755859149390862541565421717054703662325594429265304088246070345903096781872698159454601714210454293120673181498295069785931482303149104242813220840358603567196792182808945090240004310613394961695133113090584999754376488936012316991478050118753383370101625749455405275542952406264468693293066342921086187415481941420821053138028257327918601905913443444208076212708946941391790539106724745059127979794662712232437477565673455347437485614566443627716523669280113994169063649654254141067638930098383200246931049041582936793313926184529034614389294590932127795071081553399104093722405919558869548333601607547633062047055375570431848899664205995218701612768772157925976)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436561006207351234392226948728,87699198038342304826493402989056095170175234401924,68359796327517178419392465501553956939243148150166721972305748312675196321273032224595730882942887609,5885393554064180443813805120424541551918701092903440017148,48213143994893767221752985950344726172585070468975679536817921,394962075606169732675806320387927633933721718255096876034467587878,394962075606169732675360294594921280000868636723021398716088739637,48213143994893767087839613767678912013451049063024901820966887,8344693551992468980821907716731390279338927185260411822335141190794507904163444113991216227051498,41965853317809993570116259784036496303904020539477065988442000220650137593,1303859198921832423273713082152533960384675700321176565085996814550339063225184483022593779711]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1937528183215773360744171599768455977554219292259613285554096152981593208078254490236485182589492766941862864390236874137543826481146823354478651802630617114423905744736432465150577979292233317040186583470949518988649929656375012897684570395317995323734738840689019685311229011983608724298775703538423095714643272806781487398778068113279359459688894264138512034833626583005395788569110643858714910666348766562609419929731455018257567548865629131096724906126777915841119423803144205249655081965931150543445241332608661706403185017686524039894589953614500753918273271994088461747101574879250503116661081582049914259759215119386512215976928792056365072383136077566133681717177656573113394007447286240285594371982582849998734870971662901646689615426480230739504515346802174299854254539848499478001881629315942690870266107825364598171625572097374788752039179670662425386224415646871297576319972811721106983642171369000271728164199618732155656627645082798682384475800497848589583024245737351094376927655367962874688125148272131463542689485447903129799847505602795292434314559778427376973377275877166067081215005402380405927415706096317156566587729313098867629482378987772132512393391889828748121403419384691051654235425308429121754442460303192909500071824417240089788051416822312301730632662249126885170832240055600688804620225052710380284847915343397790247927491119669289305853318603015359047801396957874213054926488365021906245885430811575959179073312876624681587566342420661460900477106441561514643879395896781460115906550921499660794497828569181175246897873765042510958909626212235592091246936036146338026580454544978650991503929533044853864367982221075848096143359420170279396279911913265494731986191525304397153792128800040670864366896421121215101085627840736139767134345195509623323745982657916763369530003510103632444840390341900943967843688219608436248639865610275381459222622201361502583214808050785554767111932852308011720918116996377492431248364963569233138468278275779482896464025748929772817803463596169858529288507252508271986576198234699514073350038049759178445974756193585160339245916923167926576735837851583885356847873272584594166265633705086403645656420008413776452433479362567346592015504689231467313190147344356154572990716842656352395748559146910835430552349109830857854152820513264782992507119407988144905885777684175251681438845458803363254344129067172776253672898373022536087172243437132795587800718322636432770768913407947176915586002910580579540158640990618652501174127943103625488922276582659974961375429952296300487218913662780137747615051239806841647523465599692493719023325248644634664580411789839073363734096898826125452139919259055109169578228929629786095990277362065760678654211779237903051371175817302510227582955472963464555713722567917669385210914564475049699933057101793928595444597236980631009596210)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2436447354487362119921257048273,718431830330100151832739882864323919911937618301872342,295005645690614989957916895,137757681030514551113789514374402315880849424476387,14571528655060578024351033773284102875495438401976142356748057207832943507934769244403,5567623948842213287339088286705831918561197007173581898448954687678709,26505456217012162690576299717980520559154941298366222121715453169761183992,48213143994893767177042594561801275821739545224226541566486833,508509121356247560793062520004783107315487122763906209260659206491,3235565525069880493121169959123723115995433713082701576341114428778944,48213143994893767087937625723419517292539932755564701691079151,34125469467855913107593364798498268898332430415314285906083200214491785723,375465274299500017761108937760793872034457574851917736019002385859189498898943]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 20085764535041453325734477834857715687382907882779263898644654437192944520698626729068953249105574205151557331033944388424241486579559198267187382885756639928572183790249016378112626549917468380077240594999040125231604004641544126115618713037141734349520629615531376265905024788751126156189809323557619178965741766012610087521387540239155338253735068732727597533530262358758156901845044035561943607337605160473317129581471665971053189741031213888497770399830567946784349715933647888451715298471121584493251252734913249073982781172830569877937343747394000379915165404004430519713637576082542728913424337016617840928965944444845139196298617548106373337574758676906568600658235089646810237245285105746347035690746496689402015911384853761594567377179977013350169207444222614172107023467833223733750555832897761577027174123806723209872658785418704553429345293713446923766969094471274924286402869159791857553179696128696113469782211921962771273026225646947171043762119989428484533654300134025512729211178238940130990726465514155578363377515450421760149804532515102078709156653425191446350195034868052755394691933471996797636315031566868857161797854109481255512744499617344330389425690081432690559934808874988195731155809129535617546522737020748037489869066081880638119583050409464013003711893281063171247413777643197865329838465152915039558983380515598982269548052264207943655522818714130696637405114402006127051955887536041976499928015519479362489861434936427836474686598179609999965192904754512254007963985046740972771441537207200788552112874116734263926069655344331110020209739404810670871165093655510723933131847761858810787228411625805334671479052704540553733151530521833509478137494374633444364290381660829555506808762264673198731634933334290172870577881418399500338927022698197766319636976935247530018762576767925773955911582464882037334210993709780029413561994531109928245020304746374648061809319622263722005825982549958118585396968203986937422413933842791462379124168971012866338812916160870775031446410387330606037356105811360206840099035525954412835534192850160797375011705723436354200961946221719880461659933912556548568125104876092854040488912805845887371682929182058310597985169287704831175002909207068233359126819974694420291714160747110721495289417353817602181532455942572239314181421910641378698575058677415333005705856266322350855724861472106566474566386093551696099321866370313102158861828543523183546329665132103155302226164081909758508622930046304563814201085326731069205119066877403447572827385259103723867160716726939646844076822167951948055145594918780352279966356911374955699063060374784068407657817292890372119992340955949418456053390656718698744665924942029187620074525898598414746246747925129658599364421104461359294015218185695137513332508995887490334883463161335553742094465262529401722315209468944991981829342316000723556)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [394962075606169732676029387731604577287607531925837606816095955489,394962075606169740349671236278184292718842195472746032822532106812,3774787495476695740986057472477343215589201084164444794020646519204439,2416744296533825889122256579234,48213143994893767132495559977514883452288057459196549160299274,718431830330100163797089948856179277441689640835672855,718431830330100159144791963608973722278364929854466841,718431830330100167120159938318468959701207291536534299,3235529323365742509945504694147683061185344020839327671412136348674856,1762978956240113352659885779757,75531973473726607130916032145154938102241229981349972663921475,5082344908833501771028139168651196143441114987421056242460064387885904,394962075606169732675360289140433387971368018475124200680637393746,1778751056525423702470513006214100403872187161204238654268379555140831946084379491,1852890560494388890413495104027691507489099218706566392237987520196136749964913524,26505456217012162151027110526345916603009618236274787273185741718891981692,394962075606169732675360289140433387971366809254156680872109861769,394965289555973711024633905011454019978032643208689733928452287371,2786641590582557462202797913168472352976681535625549694779343579193289358856448927,620403431254089571658619104515666603438546519831317391280383650734,48213143994893766195722691545463060055098192201753843884420063,227296650027000007771974625,3289508458681934028645784432204917243130804225448571295030994266942447,122356087848515025850183860320026448416385739641480349468894456627073036561704961442606079]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2053861826398889386610228548468144714211029452957360771942110704563781628424531375106993944407869905613552771298274569890857092845083375971625321799783497523955836641032407002215785380863696361555576045665870631600615374371655996463088846758304578952888102647328878669825367803882482435851176735022614119127844416214028393417403655475221598338368202455449452583992008300103128777625021219184328677046551225009217674246164995480263000544983555224115466689679305192923052497992938679654267245870493305010473690703343139905851365481464977244756327278957944334939570078460773781656126974311992865213607800911189928884724650469265263784567561246912845612001317838986066398268002884542615732030066398466032291071567218127754809284432165886867173886638408240554981256400394580728523033726943923418378180051755311008300749627866721727443613612613796276890348987978045081104276486429205620972046333707641138198932041352646632511800907815733174675832301364473981719098987796740584290509836890918820864897014512830438595944046498505656115300810990407911423092709850385175186207025060328750350972458103205815637029328173818138258772715703582213941071111872116695717039372620450631535945682711903834739635934852357771828405301748861128023408720708327666057396187865736217065569961405529735796130425850789789989599228373335340156033909955287801113471930013077583932453803176749740508254381193658625363102575257345015529460808390596909572722156818747038330524848046419388273873540648192822937940577571108204643310331572684483415892815846302495879366401608239698697116675594736347339698369153250239769780920944328403829688600562545817218797607868440388659111317496756630988825225459666588915718770005445529888514569164055703222359609154502419346134242319739945673060899100414336315457087540531111282312076093460523345155971050248434118926825265271046042360760984340750628378401145893121442861496217913102585905244077642218232780856066789008790133877692356183318737832299488511714023776460163823757596400885107972999111848969873827812642344793083843031020881250548380486662863236827660156731844601849482200974124220459474531169373016756711619914080062303814019829060040490966714040863154180702760847030660944605845561602296279054639068331042018452513730624688237936339197724015478289269769240917740018983788571293622824668960138745805322902035557108401914567683222709184502804882535790417323339349211301207682638859081500570136634359006534809145551026230770930464727630478377707964579424494929205009482754264514467327522393543565946709506332149347050959635812325818204966772745136337392672887260349443490972816959274560932402163474831657488249782530274921072451248190855015642095151657197608236132805791602291376365250756902903518400796420335523848806881978560842177109448406648965830070109507767797685055190324817143564168304923150776663969994340186500646992822139889739453367507123547403850845)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5885393554064180443813805120295783697246551722930876640766,48213143994893766195722691546436714754902507101552863775321599]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 30081211652238078987955820878809261381445045818138641265354240362787538304148909059919626890102715107386220742994292031750756361895792741874735015064314965364847111112837703946307685122912054114475270806441234818453508898984827447045630873270314015432597744884494710324862794496352790619262284314961838500366449174234504181036274425120000860523506815642482133978727064459255442012042673259876717847961830704175059062443115421705473369093385657320429239957770257777731552919486785198318424332897108995676068488197889285127380897166505739653059385654104863173157507832651101514837892088385717452104531375892209575296351066477525623657350166996990360323339419711263272060654707714006565811568247821567438548907264025526611096571776386285156627754794801569417846565093298919484530036597635012265109658656555487294508401912283323425035802958900329539055652069775068781636085736885518673111315355309678952926614332683440758785855959685957384456711757422466180384583157193107727773464713649056547926029638989866380940606541162276303374921241538026584378407544569499010347001901964617375115015677057185286501341635597573709329455360621505193188878201876098383018923042210600095110046911325716891764775774505065352036493566714392194539125546379887948560606900315013895430877021245861356028436754230993888924222534244750810901056132976886900779187061820270192730615097798361496648925400710844895014975329275902898603155986930296894071159593123822932109384485237210733704354767810661574847223859942861430857439139759268625233245969079678888419754061334459743732918856888613091799631811917285566700929322378793121033021825912844979107051026617933126303719165197352360065479430223692443864955866354644600120961357993670262749198333807216761436231291796058719740843013259058145736655989468058544321488011730133544883150245969085608987297615738099475409906073302641785779757457542146142936003474095372585369247559174704469001568365395687766753985237998392703334849651832673372611692004595080517955706346101850526232062965472353798428742237091521581988066790021460954488689419773581275637688164211720157017987552083195731525928085550162551949675915953429834676072291847059600074361555160294345022081738947784214973141092860876622607203310659750344363691502711483041165594316352759067681469581938957878337698186721692675494448440522117297045011336824199833176329872430086501364750819411645742374632475694603091482112282417427185840617915844022561820152423056923037617084104367008824836425530430663996248899672593508033849005411442506818106392622272204511685272259942053496820227015474753923726519673453616626072213101811411909442827841852708873138929413364159326579344680808685188562757763772129924581316805970675163749794711150559584823387754868022116180089515444292887217544276193378289234726293485911032917230484108657354965)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [87699198038342303690520005230542774444234397118396]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 445 s47 28160 (Replay.Compact.unpack 445 28160 473496181930034674643034471892429275635087084902864317458267350881029307110294400576705268054844043302448452393250155534478278235627934722559764445539732231796330243919014393417293770516633998982707348291456005654020427679202778421047383445850075782769296559575406832676396560992079383492526938497749313199859413486397444285660380001545369709523528408315518562049517608169450207001894523232460706885151987640553876439375370611215954043420667124996934216954929864359108499762350806692413395167437100775390607939589935000387113224853971452222646702676346990397210307424563152069708630901541699445556379588117407448664350081716434530348136321022291210264236023221823424195646124274628946650943706500460778359700248558779824415895900118860530432103711477229738447902878928723606520072686364449723941350990728616017977703091497923595419063943581339044669308490509895524140752849826978894262570144917102848564861393946798104198937032608111305822634139464317070946163233065584875660903183077188667802057375407023703604355335884636828070508833158885596689621224686764173671486254813797882750254083259049638826817159103946116910191088984705657206797438863944571216593300323569253136729577063111205544360093690606038902763643826530826745960519205220305086352259559184195810321453031129198544579392605959749588280725083859997489267508699525957265400211562781071442530538958662974547943933291512828695886759193393998046425951149863942856038573700296991753647899512694637089205044854330677557663341160599566297631790127065211473885097983432671838055824456314597965215158293849693377503278238621480359384806413773056546701648624276190318076794472408194382672375337709527643070891502664713832123099489620294465189968640551600595803952648167340117849130784031085216616342143545484820873108904495442518809780632081844745834560643119600660669542839003920823870155187929777548621550965437099442707015032645788648270972295094286888121538704148939371544364926838912226612008997836377879609478232681327050639145613605248351153780729540457105865260407279830893375380632884761927416010532427686464232462103666296851262094334098854776262734526109066345735104645650990698770319584791085718696260916877021658302809565978483880795406789470371549470475836649691323477736576684265440905736237346807039747516930289257414749895998065997285139534430994447085664801350142367311884129674520989620116569736378362767380881958181350536982879864936126246725646994923803873044630531187337375677200120197565692855522411078915644067116679411137954945709387353849572862503413827413854041653224280)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679842685895281263474590502265957646336 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28604
  rw [show get s48 28604 = 1766847064807309214379959326416297679842685895281263474590502265957646336 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed133445.last (assign z) (Cert133445.linkRoots (h.model cut))
  have bit0 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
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
  have bit11 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679842685895281263474590502265957646336 : Nat).testBit i → i=29 ∨ i=30 ∨ i=47 ∨ i=62 ∨ i=72 ∨ i=87 ∨ i=90 ∨ i=106 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679842685895281263474590502265957646336 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679842685895281263474590502265957646336 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679842685895281263474590502265957646336 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=47 ∨ i.val=62 ∨ i.val=72 ∨ i.val=87 ∨ i.val=90 ∨ i.val=106 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
