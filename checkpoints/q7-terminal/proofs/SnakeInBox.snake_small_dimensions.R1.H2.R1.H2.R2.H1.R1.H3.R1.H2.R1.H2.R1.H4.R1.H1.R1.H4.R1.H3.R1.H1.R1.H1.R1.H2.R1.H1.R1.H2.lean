import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [5100441600,52349276162,43759800323,52349734916,52350259205,28589718409223,46181904453640,81366276542473,151735020720138,151736094461963,81369497767948,310099059052558,327691245096975,327692318838800,362876690927633,433245435105298,362878838411283,433251877556244,46981419030,59379802542104,182526178594841,332092513292314,340888606314523,393665164447772,464033908625437,393665701318686,354085430464543,354085430333472,420056665133089,490425409310754,349686310080547,420056128131108,490424872308773,420056128000038,490424872177703,490433462374440,85771840229417,94567933251626,94568470122539,367281180872748,376077273894957,499222576205870,376077810765871,393669996810288,499223113076785,389274098044978,389274097913907,420060960624692,525614076891189,384874977660982,420060423622711,525613539889208,420060423491641,525613539758138,525617834987579,156149175390268,182537454456893,217721826545726,437658516033599,446454609055808,446455145926721,464047331971138,464048405712963,60404568133,494840100851782,494839563849799,494839562014792,565209381769289,248519427657802,248519425822795,248518888951884,283704336617549,248517815210062,283704334782543,31947657296,33021399121,31410196562,31409672275,31408623700,33021464661,31947067478,31946543191,31945494616,33020809305,33020285018,33019236443,26577834076,26576785501,22281818206,3664450022650534889795930886239,66311589984,67385331809,65774129250,65773604963,65772556388,67385397349,66311000166,66310475879,66309427304,67384741993,67384217706,67383169131,60941766764,60940718189,56645750894,302267762492004626020765807,274910391472240,266113224183921,266113223659634,266113222611059,274909317206132,274909316681845,274909315633270,257312835670135,257312834621560,257308539654265,556419732115578,547622564827259,547622564302972,547622563254397,556418657849470,556418657325183,556418656276608,538822176313473,538822175264898,538817880297603,279308438048900,266113761120389,266113760596102,266113759547527,279307900653704,279307900129417,279307899080842,261711419117707,261711418069132,261707123101837,560817778692238,547623101763727,547623101239440,547623100190865,560817241297042,560817240772755,560817239724180,543220759761045,543220758712470,543216463745175,279309511921816,274910926442649,279308972953754,560818852565147,556420268658844,556420268134557,556420267085982,560818315169951,560818314645664,560818313597089,552017926656162,552017925607587,552013630640292,3723878398533908730531425292453,3723878398533908728332402036902,19797899945310675616858589046214826,1125520325589091331218215216968954785251485132386996410,295012731618624758158037181,2416744297419810179582448144576,372375571151522777557373125,24989077518643758166367118157287622,2416735833167915194939288621255,3367464101452977980398979584201,33798524809561835737296,2525695103050705262469591109848,2436495720376259463441191571673,37635789718500081963244,33797930334414243959024,212695059805520153130821520931770077430,295011993694757048844161273,20528215258356764188438848204869885,560802207338755,3723878398533872701722058199301,110876004614,135204780247999487831008955497707008274907452805384,19797553283410212199752756032049422,162181556497696458340464649410822934802,191337842970899,51629088932200219604326379960649817512059407296628563962990952,3525793483219698919154666082666,3367464101453068113964715118957,305890850151293329282339183,2476144861367694263810946142583,560802207469949,309521760167618547120083328,302259497341767517918794114,309522645683402679970107779,309521760167585557207355781,38075268793209763008903,3495149591802810761,38960820573146229903755,38960820608330601992589,38960820608334628688271,3675280381415920017,593748628017557,46712951193,336089347386791491111817626,26861305980577678692763,31583672463447323906460,31584104822205691007389,27451601799733551108510,32173968282603196322207,32174472685761461817760,32174472690159508328865,348184804301455891679154594,33059466045735098388899,33060024498686499099044,355439244338615427194229157,26861594246142497984934,33945143970446965805479,33945288098829181194664,360275537912893099765469609,360275538129070279925764522,27451890065298370400683,34535439789602838221228,367529978328344006715773357,367529978598566581964640686,35420937552734740287919,35421207775309989286320,35421207775309989155249,120960507810226,129756600832435,129757137703348,120959970415029,120959969890742,129756063437239,129756062912952,402469848453561,411265941475770,398071264547259,398071264022972,411266478346685,402469311058366,402469310534079,411265404080576,411265403556289,48110946171231213261251,442057099481540,477242008506821,512426380595654,442057097515463,477242008441288,512426380530121,442056560644554,512430675628491,477242006475212,512426378564045,3927587530309964239,4215848693055984081,204529834562002,239714204815827,49586865893890972717525,191337842971094,186939259064791,191337305575896,481643276636633,468448599708122,468448598135259,472846646219228,472846644646365,481642739241438,481642737668575,423142632912737698654917088,33060583070399651058145,37487819673483569205730,226526510551523,222127926120932,222127925072357,226525972632038,508035851194855,516831944217064,503637266764265,503637265715690,516832481087979,508035313275372,508035312226797,516831406297582,516831405249007,442483380261475680100225520,442485446314837330269508081,37488107939049464074738,35422054577399292957171,37488107939049462239732,37488107939048388497909,110337102326,551988661916152,4630248007552471546,2476144861367694263810943947263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 38259965555420532933084614135128101936243072769678739204052162794207734679018256619124119865095574124506661768153930799354545793375349796347032539018811781982687006712841094777881309154317954570429039823673445179185513559061250568678560210296726011872127242732419206949901363394679636910325918604734966243589330671215901596121880644181291567125733199678115214020635785996589721145807390806411098308670265072487160681469305358200338783910253429817311829679264826303625413700544047532674094949250891315470639267870484077032270433291858982315232794595483786923602204140865300252936623492898380492911483617795111888320524253400678251770449954708119509096754162830334098867499391136387807563920308588520479053969572641963434192865299370464266890625470965276917098058474476052620018059909769873451440396165280583884006951327661461253219097718673502061288305501428088551828466563367598005726638616209376447429973680622382125749622511781692869977403829273527516478859518909497730415553983742500854992920485330762824453814497582571994626453386947660948597762452023592687391629970513236115991258755551861957040955153406129964055374329360720795260687250201976679910662302840786997773135256782557535790251700731337278047822548727948698893056016235829291931996580612168073429942974748818471151712225350311998220756514217580278469071404004474777421705417923656157023363027321096292823092007892844971742378239617095803796401991658147102604246573675173348446389161233268947882979636972297846330328740471666682909526238827267942781496122853243296806090859936279332261148008774014193278469603414546953313704830961594576655303150938373783820091170955468178762067754536523695232801879422642667366807866978915757524932890319708103722874933933679236026678669892536445682288462591230476603767845301131727996742299882439222157526299637913673427919217305340736573707411677326999863015068611011098536524659002255783140886147905888959483917153305557183699706358426812169940453405835839587507707936018117202026298318953602127624536630500833231641020627282841678576315441965039755967377845331432009090660842184422553173359110483121371400050426894636854472641725373223218683364072234339985231841801690891397308527291204490331764678935574634151118035476777148006050818896972557121266481530588451181413286460594249573655845368787748465166319125750058019808884600089399941309235910730316751911297581132409319357356782854222210534756369458736035547287971586460164357666683631667413693478870731657040781463673197891366247329302085165464931196377232414594981370446437246196084842549635081483336684164085595386425506998771180420634365050657685256256074187596450970058789127557001299269422664043392193722229315209899809322120510914123474549101050143429437608518702317648357956660111676173619102874444482410736212617716226465147993310908682383211661845649165944693886074527653016103903437091410934950584430676006116888988420302336032560762064865651828038241544795379310715984422967374031956662551834206925898373959062359072523070568485612402528432545910453766879298747890506562234680176740819670539918723716761737508432195693208634697090891402712918119666125103786537871590180433109689222869895488020481702725723972367374533815448764545419201563032840673980700551264268984825494203275356652940068027778346198835154515949108944774052355174720786070985195978512920228713894483793829422136718336050796911658376494551645044188565684018499879115970015393580670154929097700767750945060898090796481998805953247914234670270455110085131740706026089209843416726499244946270744813048756769977059043366720340343218038513965028923711048197149135662518320535439653772698809808880131398534072200923603515081746940729997196705800041864874329634740284778503309929580140620458841596895508489991352341865117062716420170145055284578846844751594687640036707816645841500819260646355367252802568659060112384062246506855074080522239008274997165677719643093028574301177564145933331604379733851168270887787922881352778418850776485075112798296473602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102284038657,10385831804612796554405292660101639,424462765625865,37783417958417406104075,252568005337581484426898824344882745873,424462765494803,2535602258997208576270645039640,305894981898014571919807003,6277859095045790350848329217296435861810161489108626215459,114634297892,19959802656719111316161719268184628,11285538359447847526582843707624543459730559599,39994558975562005877362,290177174923205966566691443,110875611764,3464769509604656942859097033947174447153208256234473791474928503001802,3367337155829698741366789116619,4558164018255500018,6130550931679190519998742130196315040893330976712008962804,101211345654,696978715322273213097510593123601095463672,115708039930,4268572015819476077876124324603,3060342537476944929574579081980,1904777181687034810736532799602395653392612117980425596086164748531297444128789298,2416744297419269468320873190197,16771489008520699773934527769388038770777690939,24989741192331213057467363187364684,20528215263192024294679633137406801,33059466041336783442770,1904777181687034810740550340887439598227775382851274150416495736150162206903669624,376077810602888,305890849557049109738230685,4233794912984699806,305890847827435921559163807,2139403411345411222045949891488,27585275527173273435013798521607073,1904777181687034810740550340887439598227775380855160526863512939706969524339119103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1893106817555657487188269879665074138968691446968573451013012334544193852804617829477387744977141938869574890619225731097167699258755117522217836449672369106894046583440990403904369467169637394489632496933080446606393512408758801789319817315033687854045723407732636596495477253490160353407533838623227763596759900988338835529679043590386989911751110959822442633870169343055298397413484504853820657126930949318867714593038020848730197413669428802967278169712046127447284808199658986868806263258326349294878806240762373110174632313266249303006504176607659925659268595057446973656655747464252392978348993798137175543443444477279668004745754766337359767292183849393523525234399705244622669324841276252293490880410478810080985773464565517895453108863376558347888264938043978789672225014671217494621514953569841813241854801458320612898901858756042216756804334373247291066644040456368590741344023202617874115646943222007145356347024168845674309454775688341851252831392334412125104838316590884437877092120603229799324182406405156459251973875119529263133538677486648299728740060843801160202936894028185740052659766088365758750285206107507670670360675440353363493344442572489285980338228593313526939350677034514289985411435920062634927571364257827321429797232767022307615689956661639922667005181493748258141550716331136685215962000833066839360104112678107525384915198341455399833750019833088551584385878125697824001144502240018843141795820708334079991751810274782438555334198806613506445411464827951947600913147600103246578512933832089205927872497753422637679370421795372830399542548775524806870634550306296386579939668645453622992204831271484107069585781422910729267322825339964382717947519029419716640496402523860496606188340054184323325147045921896139114269947819634741485245191414789111173840571135607735152073407815541718091835321142343675055479715437809833508399537221515951494501636518771001389822717514528779895513945086088349870282837650529112425573051215832769669041128760529588077435537181983275246688030791397818558000212622498413250095553107435753952162901823410845851598872349232241477567437708479934862961423630215681739984967864101159061127607975843759636713437638328566283517662127074201190530785541824162769325393096277937854874180326150136717730048703476314453220547531046410860781080935098818715653134164635290702606458995979384279093728066100642264340462219215339598093641586272003066687474923359198049671062165826565060981311915204396696061583785888339239635521568933010708075851307426490324308695650876406583435522973051548346132279468813732055668548522352517102882214089588419273597675645080554845449400952208898398592664636405921010894046212129456922803788776156628137607374693595251964237678476089111477713314203024995031176746719542291661747979349269194840238106951717614255326255070809090432137475688732897152967365875764685779851152478)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072964,101211870277,696978715322273232442242402471338898134089,170159358411083247937815052924868105290,302259497341747723753034827,95841588301,658863766345693713197981289656494737462353,389271950136403,382673269658719,297430878387738208871060577,91546621027,297430878387738208871060670,3367343204000643734258934486207,3367453216988530785022095529152,257530865491579326502671553,3410844678551382029872826703502085989773876802938824253559046730061028,33060546916242468639973,37044485240394988852455,4110107227867452187326191244521,275159607235239617199951386381386388717,309521168916921917546140929,3367337155829698736959615800578,275159607076763946997125635692680582405,2535604669322342036312996517189,37340479534194119316807,295012141214655439283819848,766340221116957780461222520467157777075030433068914010,3297006606999295323,9220600771409246614411905397070417508953457531567163446620,28042366043830084113758,116242683231,3377240671420984715371491235169,30019174585553181907322048366581090,416361670498059465575759901650383233311620703942988377148906968511,113023030720,50825546341301279454443978400865897040966073446145353822672336,249905248999749882156587609855086532049,19797929666754312025852861617870306,4558164019866113508,11285467506272755901037916843954420189208647149,3410834800702071440420305566013288171891874865655936706507186021242360,92450549811386416341302614783608628896943962265087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15919364329307865601605870809215464183655166788387347376567084403518056060293149846361465341344884705811021987042297710650017877015662622941382117534472715169956495904464389613073612731693892985623274983916579832000309569346822309994110555933425625253951195525589607243154930805558867025915327936419260051891875432787027665816224611148627101230863818935945254368574000259076067622601432794200741757382008719721293442191300439899602656072937408874726751675173640647542805256695423097589221245384388810205180209358467452245329114248030664940142509328747103044551008389991980658995102176797705771344741163363413354402564521841584752366853994453581417129670353694269888649446693639542782334858486527265408656756571105892924106450196447051137426440875469021231197575131381340628040394961791846338499410554233631983404685901473884353870990157500766716028570832824083740027938800072498846348995653846429027691692048115617186345721465938331115334936806865966410942883327556752430554573960747548138000945234152613143606141179579327440223081901675153033123318575973696166254263277687147297609600792007532563973640572596614569837804979102751451503336310881970441335393847521126023700851642316180111212466084202351911003974797964748835682347452263068166515251725835755749880528599336331679813093102026430843852620606045343192488302771433411952824338405628670050944863970160182837570484995594098149024241049723636506553878387829861516685019722857146897444752836051617632431645852207871087017532284146940752050608201987705768621024755827248110800017590054334756891289287171878726148931878145956652454911903841794412651020510198244114924607176052786861530521963287670790221572240324097562975134527087150945641240056753901349722394481473479892473240649762268787460270103726135098258360233157727488797864037024938113156369190282924554554146727547048930452384514519031393159862417749258136114631477301870784205026223304764585541076235962276763767414667518315338837222675455451185303633584355872084047516058881739359121171382922645996893276494107466910097603755799548163683915124213652086592152344011949745554430923883042833816818916375332411353122176930820946658307613205647673096606047145181512170960435505056437303756591208838282579448652386415016604038597211911036063717357864007239551927236970100339377377786936973296417005143475709827557848706560063593754299026614825540005159957620112997611321456002597603667208347107264857211566091792925827362944289590845986295258130539170014717532605938234066977186621290962331739309534419470085399225091101821825339924295111690880809168723318999236289145856030210213020595029214266631663497195069837348990855313045169246677844255771192337178463021760763796132575393734392153786613638844267186131053498749752064606440130935121051400091350152263936564023273357102061849045879451627862990954147938554848275369509888914544037499512973322171785249271620262432765)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533908693135144031809,297430878405763610013013577,37044485240394989377100,295010370147111172987033187,295010370147111142921770596,4120019211105230444888230467189,1911609144309572045046792853134,4060590835221856577763650639590,757356003437373702545464657412486153435539653518071632,556418653624145,101211412310,36159041524856930899894,6204260380158965371253112223435004020688247740621329962956,416361670497999599545468518525156039824594052600263532864433199073,4558164037853321188,114096838634,15361034352845787482061023937405772592649392948135341011437827844719767022213117646847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 69866166954051182598161757355232203911195425274041601619155015179496825879335750484353379125665451839779203926497002719257316650617944965216338047914178889550003205358199126886012951147468890062345111081204573221887993945736289678250631749369885215951278548013672645276282581843029970313659923387882810240988554879221848453449029783997517543645844095404694836960317783661595974886988559408959436550646984677968751934472170403738295281904331738914636458109217723756741965637312410591176048729492311164888425671804534411794515907642581859784580041971193341107922263579632391402552410593424138125016831104901357170701544645754538267059028007584257770379293938984189861157187678738592361846752776585661793809243791555732975514200284430108822215784939312102927376954923333618743427444160869648576901682046034937924375108734165698814484736125629623464986367398031240194824214051601879656429488408382486156378728206448805482977662152668714491008320508633738835581553013104604966231982804732661313188617237173654598269773095316939679818824347231946010709007941098523036435444707034764044775162973475651625571104166310646467454508313598782321197873218143349448598896822959819331284843527191823230192261323030176351486095248896086288637256385742754017579667770000484198658171975284360612527540314339719471041043630372175124927375270042782147396221896917307069956768432801279395046875163201133146616970450921335564621937387345392691145968127380045226986959685756212981519433913752846683100112598367915355100341652965031413840849927296594478013529869010794221242909083584088072764089963683387489942794124522374443684597546458627514576750623584039106396875166791322552420240672718924998376259462518235569433324848970591861069986964971274412307647355488773333824751854842359530656288453792749417617961563731496254441621478511132726760987042558977837719621679220730698138669264206218701559914814443914135178862592691373910074950169202785255159835290582348031766496582631337560769514005007821756317307038262703223521350590069093592713892051093178669930130004664050814982749591880775509839298822991806522968832850655525384987431666497162057981858759174610198810776835096709870025998895141321194162905120163357700918909430586122746780034798865827777715080066225148776960060870804205357196495389260355322235178949333161569085502858337117963723633170340221991660425138680652845079047607018116846189146808484247597544824784596827935832460656986671653857308199110556022571179815627376979614410288921279089683885584540412076953173414135620493616400320176775501146812833978027956447807268816272131903362834462595759677939825159661243457929492348137855399187769089763703144917501508244369173065089452931744121942222511988274389233389913102417713495026504745179087955052431610395127903098747427917033449622126271490377506938160637)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4143687735260190760,285334240503047360043423813,92450684013351282049006892003185265660871977113707,372367600248352166950606958,264782796933714012697696367,3724005351684450394136693708917,3773381483992360453135567820918,3525793483219680904740856797304,284125610047548079492995194,105504938107,128152926073697919178840190,3723878398533872699523302987904,2436545287220325404174139562113,34093060229596624230532,3723878398533872666546276145285,30506893365324092436534244784478344,33798524879930579916940,556420264433805,101210298511,2505856634630960262158622693522,309522350427382521453516948,4090301396164705704361229621397,110874171542,37783526084392492177560,25151356629110853625134670737610905,1029092311432568960873129787233581675452576,302264220284744117965887649,111410911394,6204260380158742260332020852749520131164700642493978155176,18337378265199348238056383733438633,420059349457066,560817235499179,3837530919917459629,4125668937894860974,19797929666753426852461062468540592,2505867516881636036898039404722,11151646761348331598317585911633837668342339767,110876399800,111411239097,111413270714,102822942907,309522350157115935939172543,103894128832,37634726994360536996034,233349397187904783784351941,79197345991,28485069856414278293704,309522350535468912777795785,302259497341767517918271690,2416692307115412004495775013068,86177913037,10304078169458791172989369095231697,102284433619,302259054493789160862652630,234558618083362594858604760,367532487355760606463662297,92450684013351281643338892889523291097528565405914,3763491271455589190032745699548,27009078087144321030373,32322497081878637582566,20284737199339529108391023922518249,3060342538362460707106332809451,113023686892,101210691821,81881700591,3367303305168825683815955044594,36896965337597373913331,30507289554499599320766981722609911,3873559716936423673,560802744473852,4486097646648498429,99600734462,3377247933536326666019334068479,309521317409637418506393856,2505892906980521346705449621762,4120019211105230444883934451971,3525793483219680904748104554756,3525939764424445895595655305477,3525928884092087371734522665222,30507289556917450959996240072022280,2535609513438380739717872163081,102286268682,302266581756288516842920204,302266581756145547311454478,302259202175839138057361680,4269924863460907281,30507289556926305397151620656797971,4630256836665088276,556420263909654,30505982130228837687531035611109655,103895570712,538817878300953,1125518863953649527792207782608148443378821927966349597,115169990942,3369075193469049119,1862074615858022669599455451424,309521907741522755330185505,2535534551182082530048075471140,3260977809441560869,301050571450086498612484390,4558164037853321511,525612465723688,525617834432809,4558128831200368939,372358007887384040822151469,36306561434251078342961,114096773426,116242880819,613539837319477,36749283289817326229815,309513495017344054816708924,1399409255779554689429230941960204286826818,3477168186423908675,24341397401552581287024190825044294,2535534551182082530048612276553,225988962712649822295285877308207536459,302264220284761710151932236,4060585991253355815747913455949,112484325710,249904681062567996982391918669844486479,3260942620773980496,848835325663574,1065672929666580662841837122657422136603677396715215199,18580678037877940945609069802297698,3477185772706830694,2297839181240643429174569277799,309522349868650262688504168,309522347941096425349847401,309516889416123898327112047,950815328212623747642508482928,556420262861169,3050362845242548135563302148466,422931634558566016649167647976020626908884311898448809375841261971,27586266001314621794068435498047898,309522350535433719812594075,20771713134087214172995318522616224,309521759861312199807736225,36306507316255201630627,297423793991242611088365988,133602343222582960454150847144895617449,398071260977578,69178513271564485083271453791926908089527561643717701712439521015375968649676696097728716981164874223,261155133400569264143899120,15543226239639302409907637994743913167472721730970489535153098038140152799952049412607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26305086677160668313256058538323504508125572722914694239467687143655299722429939798874747824904706451579665913476222776595439149514035412105400358891256537471528486737546940184357548569915162246043275713956466431416313024589021797315910756711561796747560606996857022290835055077483082041755796257801658575102750447589259837367610973195936832787749498231447833089763940478556913096540303389601213515469726301895293727395346655976194205364666980796277334392999475468176930400879122008730055765196930869979126229527840956534144793338913895805253778456545698198082958973271332989717375086954572922645554847563176254719340137752419389654199888370108892551576720201511315556808796451206406705516283605890352704710165336197630278469820916282264284415853462789401653036395949015315071512257985636681511285494350492204061059102598225688092112302232319653703185444389673422643922718165874171412525544440013295891288971719489224289174832969523311606355209572437218059888470334253536098674851397330674616975949803562905563025097371477780481232769654704209722558516352165477221803533161357794867983354777684057293376993650368937004439574902320127422058888894429400824428019894280118875001359670705518168718617311704297300806336347115112003143730946524761135015877056333341137865090228122348291592965569069183175410083740673057227048460992915067044931012365685653679555705128379020318973899338745582906030845628559116120132067216915965052813081890336495272044667941337246698671807849794678155024347926842368799929278800592795952877550602345544277125956511713316743580327231576034774275036107940360935025856056171165229293795537940225109154658494002628536641103454637359217451806092293292752704765007729431067439185431212125428927905009932089159934416289731505858782026902018080724222108386852483682849793596095570512444706072797103465084677033992066544285595146155758612135905336587760206981132490767741756873283908368531289021203565603385054107159304269249364468440000239770476755030491080415967434871718462616658610531935923529758341129598972528216783069463189089480824439743592303355988873812390454502942167473681273901092114937376425443433154578618691172193358962887637440646803189247031644377934043581496676669421935348679560998941786370589234226607776603918095595887824434569310867175700076993279903646185056804645131782052065202806410742339139623496145782445097417623176804284217625091221084851150296238879269654675152139181703542204886166285752242483891788488004022163854798922881088091682538532857498162905966357312733922372273220113082746040050449653616540205987337422924998940663868200523446089357151964756800967696930060277239584573790541014838340667255202576601552402270344634347315856807184613059754798981639924444064706779339125907011687044325358851093674298095483809473936749021774803494395468223006621304789596781851082787664157215817443708239456641642223661247340705664559337969827270656278049959840669533154091137559634502124142499117893237298416800104676386319255851103930721304634398736861342904918954068856390311997071728484231073199458511986175061951083628916554649672636243290118555433993165677050501353583103664212548146254140387351348706591802175193114306706709714442584718657699584977745972457006576828380950051396284529116244235783221865492243715995820954331843005500843178902176446347965005071541051035655074651302616653712)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [114094938741,3367343199720872966578720348819,181850527592204327114714963027225491418532510452415339032837706137931727674112,27586543299884011492598830340905740,4558058453864946551,25151356648453666738968737533434744,309521760131561170316041090,181849644168671937922550171378475119959274596710466901223358645334831081364416,19473411068359431344913098601667523,110874041284,261155133400569264143899589,2466219579057699994728147491787,295012731618481804732931022,112484981711,3733781910583041524623105072080,696978715322273208258412699375977610353617,295012731618629172310711250,11285532914929246585205200677338259655547853786,276875449492844469414927323,4060590826956706340654743362524,125837836274328255128733974193291971778643444435989695703168821870919787204889996597435391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 114963650905209293383268465028269291115923575898827072879790337014664025618823046949868351196593412848572596268804533602821778388204864822191911896044944761541000270866423635993358914519676906937556677524934595664280080597077504624430983211601891889637905760676093742463162798449343692633550546008678092874928673214022633598696122234268672652679463926668727694111909052044201227058344015545014716742186058288260913045833970802789717912904458766367357677248300445793180594265335363111563956594724351702866943338813748107227629840565752587741440322918032051182211111650198120544696649931585342880400019096336893255672037005674954464820277215571903606838785697401975274087192914745362226654458745428026548215999436096828686131211844467187888639654962120165087288996455574440607336281218384821522347344494093203940007946247195130783634672436537147165383775282220260372885532625065399837161127172481301979735773419035981559150499100720819546165613628465975912882896620780777203739664511734499809550659176734777925239487747947139248561730009013753534683134161692129106939757369798191631686357766032499914937194696627823225612446958381354069057988410404140686938439578270136971332830444734178417584424303603848444559658507831796637869401803636295302024896426214153761445209432597451518165082439790811762249746016233450605215691683715943037502001800872786951779070960070261189925084868611355796604557789537428438000368565134658557601664356737477627969185029590309200504439085930187914324977155742104989534268234861312402730047186587420281901039593851699000107641824669761390518945914654325091810519692724636965975668850871345172487440337951133986414550052798370566377942189144368107404876986743551060387941693072340684385658042365904533975918909340431068470185530409866978878764602907299090619464904399639339628704769477980556082925526338748688787212219462918383230619214253725756060146276486620972860946204475969770385463765817457554079062125648453280080669986084427864589049588087035334360778459927169104405578735190762612725815372424744860695990556653536129704333231689170222863124466809907501997678109331138932098666213146068692328536452823444146696186378837540873579479840528853497704960394969750212511521523313699687277829364448863896079720478981043901373999779256386679243044306435792183125958250639635341230739841443051558208560742441017235837197985884755548182966741794385296303295943436545464396358284786724071974282383962394824551951699325058130409440923861822640867680352369316530109999191415765031392445171628919413887502214473733931856586857508654702806823260779579353022209261379080304877211575963726524598676673813174997585140045935827354210224984893364747737609743993221514756530349286417046041313797047977078252991299122677328185746388425027763487510962584695080119336716014705341338090655304004429272893206134849007408329247182048912276503871019323135518284)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [279289906678977981116521521,4486097662754626610,308312833230977064569084979,302266581756268709793832043,302266286428096384206183532,36305462417371856411947,3235524376406360200560834263506927663186853204788612489159654894640457,3525954288801622707424866737483,2416681425749801515345052081490,2069045076066631457016824010853710035852635,135413860265539705246784860,398071261109597,547623098326366,57260711428554146192735,420058275716448,10385792149421420763507960182349158,3098698659208011111,4107661106390146408,424462761401705,20771099040865178006999031496318316,4558164052885708145,2505867513192053008590448139640,305894539626554149828205947,19797969280833650696543419292229012,297428516916231213524131222,2535609513881102505116381748638,309522350427380325113798048,4110103592824771026743878426017,112547045106935424120458296917049198315962108616100,3060334074553449714211733904805,80427868042682279378929997840485326249,2193794235318894378289658209362915521500140265449455637842088622459687026494971311,87049448134714339186843060,57997752392816078757301,3621327334833528247,3664450022650534826020229946809,8194935362524659477645683945774526,25477212286176588612781986572213698,116242750915,309522350427345136446741957,29045579300823467150449069700455878,1393955435828610857809000506719036569820615,79795893108940175497633227,28883300214535773545715035251449292,2738261147383012813,295011993694757048844164559,538822172089808,8113419456593764877274853830434259,28042438110221288938965,264782796933714012695502294,295012731618618168333966807,58588048203174784409049,37783526016220892437980,2535609512847130060672430939617,862029465198050,227293698547961409457298920,24989840239634091834669517110910444,2535609505025602478228135157244,3723869935315031414004725882366,560818310422015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 37707771821697776275488923848359442122956033876410513420901821719047351036211076855711678776680878068928191162276992491707351138670896059172226513292204427586026186079327776782074516808047763205465923220084501273100399680194559057564593608469531883415081338319964904464899513566477044787381908704584209154994218050595775938556360700549168340267431173398597882723291209736823913210040393069404317130518984722037902170522015381827166659355699143146516680095940212253808759852420411366171449196690975204672884786843222980720218634803916238464252034040390641908443127485428130640357801920803049132262824036737849522095631508983233240364268966677787587396355633919550072551540541663219683083288937643659695778049732011614853217557417180185875608953212794776170838234200011589971635144840026760167385435730831334696171016032487531626971498695325592951423898419074264107729097958577898894953185856900783300798462908106494140493349972133187810737249559044241149382838328866873256241951655063151908542732132721778320130589103183154229473374929030988789202136555371848657230952529199390487280669322250803413337088132675406615117316351603689203989483650616477787504382541236887539388572485706259279395786480473168030349244564149230035908273808658645671275687404754800415388035679370863368934968991646693172109189731520571317652003510939856121703529957111586887887654577999431390001145394648791901897176764916709571423546078485771039666357635046877906857515001676973396774329434364125782554272544536792439881969002357646669475907342863131964039356116848873761344904118672206389472461535586236937556506004700081215128428318674873469655744019719444614617706427280788267956734287028281978782460825065700211770191552563187958921568027341878252853187390681104166032115682786296979753726041325679468986661524223156669319632919494472960390873966831983790658688878977595728795297034010101324063080085723452798248960333829002154282655164169864575168761577931393352570223813457539467931307485193159928668323212055641860182315855105154165510721979132790424868664318319979898076882216834677761496359088661352281288312218335210548207226136921495888864616504741606631113211201501201452429119252928121926871413559238332927400823527089321952592291986417020860338190769677191687022715091155510561521176346688484001280820138297068732922028368605031498733697100057234618526027905855887360897138239930801031409297160767234501038874922985059003156906256211985644400174514657987067221025407409725261700834586025778274570785344242705343635963895204546724865697997011003654495450922769461314192687963965229018279271269329469584713815018865466839604820132577278256105643255765263119227864389021975961497835204364626445829541007194579566499395019058140620084732649976839898207336482833990228690479203015102508206471953090112610493836918953571106128055721035864250426888030812041879855141702118450184375845239504141126683283413754600374663503223145730613742870297318997681454180872577118421135936042618720965007668592888943460635240959256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [282916241343917505790713362,3733767402735228284338795322899,420060960071197,4558164052885708318,264782796933714012693470751,3369068582705438241,10054110690214818373734791190787273183625717249017768386100,1393964741722655566853817956724445484686901,101210365494,696978715322273226391857163640258417696313,20771406056040140319321290149994044,3723878398533908723922275442237,83493166658,20771406056040140319319091126738502,670714441965127,658865096222746400382963514737704817696329,2416732202847744537838707056203,4090355797825615492788354883153,295012731618618159744032344,389273023880793,4161697735454432858,9087470332275108326302838331416157,74444962808275883649871419393074929247,2505892904766785827310379277924,309522350535418326652198505,27389365028441966683560366013867900520452583323568699871986177021764673220,112486948549,914759430151673843012253943252513082384070,1393961414839543386097941599314933655019247,2416744297419774144177620950768,3733781919438559667069225148146,696981374102832885620882680437318565535478,9318494858147334511624454126117834329485202790452313071399,204716771243065565530794877637966470954,37634835091749662826328,115708174169,3369068596664082267,2525699947904505646831986745187,9220199642193337467432902521703137416487958346230148145003,297430878405752606573141868,658865096222726593342039800743729032372079,27389365028449197978394146315501846780480804521929964289764061200536805287,31436801094388406165416,28485069869609223135145,3477185776999669674,3733767402735228284338795847595,309522645611279106643566509,3343428348198482261170225288511671814222752491357940743601203895312359,525611391983592,309522645611279106643828715,92083560429,309522645737445869861216239,295005647204097173703237616,9087519874057114703353444750139377,556420263911410,2535607095438122463237994520570,609853135325396038859747046043009981489147,43119472575101832227844922237269895106239604072447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 377689690000972042449438813082789851716586189351490493628874464430612871438501136647248973090445436902395823664394105531990077930748805804105452753935436956274055744753854226898178356556721186448772537137249065164863255190853837055738906172458916620580532565120621263037960797253789969550479171773534026122543853417302741781925350464713645679263867656851390763076077590745789206797481559500032144196632680400033162789254577654159048954597121171231167022705742700013667126039257780627756900269382927426338856355068661871245890678677717224856505828647778150019309393706156778582896193846850464178748488390268550067938275950790841790122076799247266303931736030200062433082944249620107194208184528210864174984219382740410407738058786594409165606901546465632018112129281079156229347399714449457983565669104649864045766283935438624523853785824994478304528808371977521065110909929594504987119679484268809598526441712356634451305135333709653712223450283369299010293443344190036898016872067940765456117873628771097065038819653767849159035794138201446318198601086776684551306707853208650015150518440206809741866145754802218584896875059168477368362296784782685138699867883193276593741001730776715301897239026430777242703200208898640108676465663111429578807904589088248033376781704310616295652762216682549311951893657061660686400420441678157032799161562473311500479006269167659761979253568454951009661380867639776489831617394774223621617348045191071148287769883747810630907811609949697765575090398104794151057962772551247634554349802720146653044998135561708779786187373109490956274919303735363932662694534851804212861236994868801792604494909216040720735546997950474395407661878461002098367831021512971671035249011709991493953770183807693069377401266571516676125796847063182071421077198496315728153891187647342694111615272258336564275262088064315996721900455846960432939387262410530160219934731685108560829229500443855180939392739610417980962750816161300244821377198346689014681296416125431228353027638024077135916807537282330863680127155323437319327126875968641362306456517893768369424285699399431333208193378131812488599585539946196958628496645881666479027677428452986077949884096281917039284867523528409629693813469763373834247105453365176894006372705564353778684138789051944405689751018038613814576176833275425922499429554384890683612829442673719682755556612735004386945380875445117897845766931594422137929650819431298633033158895375298527201541840019545134181196573318339340095760245680774000915551172578976038831729519798056717259513599456152657763408012393779709308360649336249023847294001127986150926722597849431912256405946915225448920801740845320356288467682841579447897289658511983429007454836933509017147955831698479945976995012971641785713052785873777264206175941329013621564660802895542061682825911974847937934091040165782682440321654369167118488125911219871522253905477301968708283335951830887709898198035647796513249768545165927169081591163772513870290911426380438)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309513052259448690256650386,6204287319653627694377051473672005151904788799553236050075,280497946928769688545796252,309522350427276938000343217,2327600523414226899289187131571,125837836274357205027927352491483264555886620218445293176725000124891631748839235564511538,28042438072833595482421,27451980106500565475639,35126762484450406375737,1875122641627953664121150167261922091380760881868173161580529792364237824214344082,280497946928769681029603731,1875122641627953664121150167270908865037911584706330112183045089742695599445025178,2535607086435949166302419591585,93547479546840949659187917216485177014179809010101,280497946748621297888272822,649588160320975332624210609762252582852930546651865552,26861684331329453531601,393668919435730,309522645683396065987633620,127330231038771996693790317577366993435417612468506438197940602452145252475664229857141247]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 35639212774453616113305790575454039201108291018029341541613020399251145168523572046549356682924018794774218882915246953096233011498160790193716766467022695762883355549054945496684938075830107367056207315568168413188203269619486387533349245326633959069764688180546963370197452559978962554064430874597799653842826946473680261825228488884177777242679307160326620979336330010338956735605590392569858136317271017266152769940031890700365486345577059689988323447835301059274153056864634494272665914413300718782229768880268470165872572897671757074961267010934940984257399586139018169778264316152820613169616327555194808819125030175022511416923383102703013546398324187738622109925413988246588800328787518217956577482978954696624839220656251943020740258656022797459833681847762182764205964209293103729459048751172631692905336431863515289870647295284519181633260416046502104775149920396911501969219282902057097660315284815515697770607495405481932742395441000247247545944188722775912393828886063974154361130996460274006897178515284388564586778958811435228799071939385731123873048239605307146721355893374144469546915940003020417861674790517888853948007025934329899140626324581648600343766298661422644415615860688975474095820487161690155603263749180449665259280113904255212464252418305939480373037632398088428262007566696310461420627702597764193590230758653905234431974179213235264409265183775025643171659544741562840565573691698947243823201888445718960910940433440601314478830415956843012395857877496173789969156204602572273658982454890008892590872267041816911741962031856667298863317369774155899754679401395163168578865774867000920467906603813835297960548411327549481325682201190903936650244925878512299185489776113097237495047898338378975767762639598050384076656401829553436313325340548557341518382395671567514020537888428784870775594447977963683521742780667418195631772657959655111802612750466807977178997865373417372865337584005653116596215999896808178052096796425835391071471575463777193872921142453308257379930589830968338598693169970443513770712824588193247917092928724816824480034504545147915057896750195028992626550515783939541108299591782568173318189278314154191227766221495184774429435282318248443362010920471937175255597806541922431029152169504643250468450655405408740070410931121914823865791792966358552145409361158917076617123858156697218732163907636061738240471651942418043471053464723408369078775843183310221480977032491264375875509578633627618251969853535856627604491593365654910106076855587462088807810320624838740375832818479931006612694562919718793276801621413840667424140002596254367599256571894809530247876173503867803095995212841180468600417427823078796939631808457421231631520868991732987595529069067415171953894045393435636523524716259206760709842003523801433482582411786170701557335493449248)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [228896806839349812514788838777090098931161515425201674151243617231456850322062,80425920792703791749186790071731004055,2756530658900353690,2535607094700252676099551634137,1065656853148608214963592684147428872439877643762115299,921985396192463806251533267818976231068437240087487213,6277865082452622803103947752397358249668640118053339374336,37340191385194177602305,11419370059877689411143608228974113613646111493,421299992220602992512157717303072664634399343217544642624266773260,20771663547568311732479262788133663,112484786981,309513494981306463583970160,327633950487478956175991665,123317222723173012349068146,4090360634119189770460926124916,228896806839349812514788778913983033857377985802270926092291132124459890025376,30019174585553181871258062949000098,93547390294838889475476933378521460007289694823343,3367459260879326734260854465456,20771693258129254581605860367639476,3724005335744968292979558851509,228896806839349813519223211119351204300268639753898607530110208926271362999229,309522645683396070820258751,2535609513881102498511256363971,297430878405752597983208388,2436553755013400604274502837190,20771713134087214100917932466578380,70000468035448100925603650672253134835222031829264418875877609824861568696337556889099465790152319982,1590827754390318091031787917026237025696844226201963523448467663266815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 76259979189316793858102045150826109464621205385538294898256038000114291150804528881509814094388152915764596191413077998455023687793786935409329629389677208650995086165358730828406873406127158427658719820599993777402696871954855040265508416563254925408848654041766022657804999072598329389004717841245729463295145452362969133152750132895498373177609599210824699140356653243219413551463718647462849987540189013110940484045457204051267221552703250453026906976338822960414148827820516890842732577410172313101134132214905568691185778868434343335549496558557020516384068191586127161192446791678585563476473691390598357295831706529198927330106003152277163525562135657353415031764280740524940015152423424531465131109842171125727921369987271711980793209357334549416413815617924282366354059287416897584378462251543849437094842561257833131189125032278078027765093213075207139247835572592022956263972720738446989472806007671783489870643657226878899840563725186461699746222461653124062433008149938073710188798074190983736482886515681941844635107816473502002941715975551681035268098674572280104661919235552905028487341189560198898892849307479140310103658724349463363377165814868935112297690312378737152239952517642960615533454288835012509554418164667927893062554595746224661046406637773744688125679625990950957685888200532974471289736271524007471877258770812955875680494156525078001934675905019633846846200253404383355245561937596203754783280486801228577795665015036533785688230802805483340944619392938869139581535733414055014213708031788485035024714666442178286874655461908320346303543233015840326253245203729416401715664158448905959091145256223150949098352130014296977165355786505894549954088112823756911787611171938468361711630116754087649902636412346142468017144051424552795740677766254536720323009050780883179542653304421579298381635245962014984115114601026818095809716325563286205146096252964659275522404560010198218336059068327217533886523148362811620035573574123194274272654086197584624316334514804538790545531544103308579017992652980591928556785689980840232849241625012338690184140752070415732618322170923605518802486954480539686840419604287705601161179331253368105558107572194097882420380493039301619167261158561733527829207314168278651132144405294241734560206135163382352495081474942007317102116397505722645791379557434591178296616325742611654730407496730421340100741051695227277084945212855602571199000674153778190666932917921504375772444334116869398319560504855179885811680013026316359444167521361627789972194744951817276165681819182757729044099158469797730179603329590455437005087188825036168315652774387516585828318065655127731114479445776237443391335367227208091090062094914673466371837755101370966534256463839366088748799054810939398910220526428188985401775746832142387785947870439157792679701420200916441828386487955471902577322866400320178539139327607212)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [27941504741131568910496673458877071196912037030791946803501022916983563347,3332778084201669755,309513495017344050518041735,29045609021056702000208238735565965,5397422868256738511929983410149545717218878668,766340952314003715326676479235416849947726372592788691,3050387024349290319090062861535,309513052259431098070607072,83493561569,642530209001119204771914347996292895089891,4485992062123255029,170159115022168004117679893565305267489,4152248147607271204684199030585967465582270191989934201681154336007464,3525793483219680904741930706217,228897911698468330240762065202507183560875947159559078965353364098699116848511,4485992089235236224,27747505066844438047993996780545410,112487015811,11285538359447847526541731522840334109850772868,11285538359447847526541736097686973556850992517,696978715322273208257969869420820796482951,24892772370160493445004845940475637645530968617339660071689388941889110928945228523007]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 630046561078456685686281667915226488222368554379871687008258619310997817607548813393254613297303235799294884856988091526171549996157225967840402489325309446424171048899386366615543001160598154977417919790952385614391324272100094627922601445937927191034518680728348984273823614099857750317310150665662549919173731083664011006017273089553471197000013710062475630334231438667471474232337941850632918621283625383445785136777575984040190225232004283494063334785902346417581833133467708627814493375141739800827796467930708963902923129620588163503113379284407564580492897944933829309861090902556451155016042710055697508195840175402162942807609336859023004556684380008350027393332106651237113221642381668463164120194617087824697280810190825492318294926322887597241072506640894567179206540953988791912374990271330995359623977108721861283895811042390478199128994812641345298400488255471668526943753119168273746991280201545216465413469800866033157009921995961700874202768448519334416619090008513395411501303518438325877125112122684567104259659049232327069225020293316189742074109391329129824819732018472974177738527635039415023365150575611119931708969281019821570409142389236372231734697886830456928018255689756048326850329979804628489327455700329283378154463183064000040004073314398547272580540397845806916832623564253550023459452107181409972653783449667832634909317395095696200413199958290670258146219213322537796082251644622005699182297469310949702514393314615720779082318346848436479768428330400664047211075358828106278838206227653443730259734370534187038074817883351813636307006912660104648012701197147025763156461646544048961589845864799791141688791404306984920972508699900662629612906021363827886238212253428434165041440648462397249668312102323966151138935972793766106753972142508274599920220456403631776105891857764599112876913550023954833970157550322460373073968983815540129116086817558572679704352431991887930711374655593276942264222000029700906995862019423668265605175497726880931644337595568198511740248382903214439459584185129666591270132668012426369395057953628204856447455933111481286404152657948728921102789958740931486127299400152269361259024247180835958231204367089753027178690316732523558908362432331965272335087686942550630774659878310254739093652800711331373663412057643989367054954133194529852081991816256679287471736024977063401898094138864930203372408797279784522911625405474727505593752776638040191376221903374964116699637343301219441399736280709614102375230256140653986118399186874508340389106345182799729551999247212717537119467714863651705183526157623996700226883614027885084107609475122926915660680958416132008038619284190430927380176858741500998630710551855169899287389623213213697462091839575833729683994511736022124625700026143888262133757766835935612774912949406102302739020939578837306446333)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5527208694936770469071560785223541972266471511662215012645899076380165,13751394422475642929623392741618983019290983107806109903282140298821989995213055875632636350965300,3763492480381408776064148612662,2476106173970254769057214932538,36896965337597374441020,25962752021863695313050303571732030,30019174585550968207919423057208896,30019174585551263409874401182164545,309521907741557939702277698,279289906697023172663092803,19960188889175517412317796097074758,114634499655,110339466881,102285616774,2436545286334863663240039081667,93181881091957907836548401858182792016517165885134,551983294260944,25151356629111296455087628258944723,745383382024293598995964759519422483211782113612179161,27585552836625947547624596363454172,702427221444754504193336146886199207339742,308312390509119294735066861,30830500685095894941917244101142254,205712578364024529685021189802328483218141945166752612354500765438,82361680969871880088239667528459246319726872396860438843664161,4634649685141032559941925104860042656216572738009132312372,3945494161643087669,3356908321532768739836736879635737233493454523967969014396252513544033,1388518229604536188026694657193358848567142,90989182283455599148878410861971529284979394422656,170826406882496293483929235733528127399,499230627407784,3945617310974355384,2511944421983475760863695619877388893551841960013176655968240830090533156182408124679050800109593675224897010485427087359]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 169802329760292476593477917868846494768696154181955074656959403092420124433473529530681471267845636183889960019243781619221117435498470629502080485277353761697290608189159312216965530744452042554800628278197108314748651309904575470937420176049700322871766104413255645568503925452933310681087735109232333425838826210006396651021413874411628675707226843605924087594064217492249607863406747334925245671058394792467857877908005187052110746809407987341671305638782634647541165009055542552130673888927910220849377172131266174575615204152794009998403558432646615811099321970506124744082850741736008214109106480279893729229916973328910675645235480552865966198035104168772796986078700139524837021440398523568947317839620053922549611392053001708213259993988278604375952116612543754234305869263754621509873616282917641701364135955929048544073614492312809726231045835388413954494594339108820896882535063927110668191873683576018797923025816006710674820336896535711198586182507411552180088240088673177079614928875036891653037809376589383356700754019500897943134769771828239831311527542956440304093162327094093238358447121952960296727968343047965978964543712638930236708895916798208818351240176780642469873151025973491630019247933380132682068565083838516203603150044587611913450385285584776223160264619931776855637005876202515650650451543729351981506323996759116739084132397392937410942105208252261358129533627691768350727426880783485938965086370436706379887199819598031684853115987891269471790783077099433636233887090419371685932310909301036078092509234913997466462076747056527760166359171241830083051613775766622102092981937083526926889854793576734795317099031630467437023113642454152100272221271726597051988165389580479383978423647582854970109258614545840649321586318253093622537916490210325378812687112257174076575224081087076878828147753699735336221428464610704754308131892860903384022559533876590009935435049800667585325809333969110237300457738767338745719578274152736026492426437800413192840759007971558223809686556981968845130086821852684539643993503156073335323641623000726666149608852295342323367426045786248341547292474716373896153490348838335801447090169949544105366576571499336695394722565046587560914136972278816956508121150719814032619304544385503585103450176372561733521632125758936877127228261034376828122532580079356445058434470658423426810510935803091339759966762129974487328461121448063636181281295475043655516334897955528865854315982778378932055643842009941280729094342694853837294510364336151570362672418696307579922671429993577171210195695430495562689026822153099489359314751053248745597558136578025106577443343634392027113170133833557662373731923041567258018758340605682763359595588806459490246315196047649951826173072844810659379905944994940831351372993609787984314614860583722634333825151811962956458948620388823286319872527695065521460951609247565427619842428862984795928533340)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19473460629487497931126910947305816,302259202175828147773614426,15118222976110815157325621724029592052962329292782381598828683004211680432672117533114,20609404308220521720150790431386045,37635916100801136437694,499230627408319,1845479866783200706572978645166672703306294965958151080214741501584476299682818513,628633566075210165462821740235907424727980269933561887413787109851,217132697329821240067211292102743737254920778068650309431236557944617249450464,2476175090564203125058901191138,30830530401702795198825279295760869,3783433712218764044866278074854,12549954695609334726286663398467549279378839982155112024660491513316532081059947814996708802079214,3525799529029460675010841684464,8010782595354899485272306919348703884383783975270621546591550903142315077247692022339839477066232,89893234717317996269725525110525740078412891761151]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 220852461947786454730961100151778950139914730241405007526683582472768825481705961222926560139466005113452791903580647420785795092520828594122638016126401167172508243544113773717287190204786600051522685037327308297616144838800320320577422464790288136770292433919390467889925416571150557103863536952290456996776418342579849457784546196908782890003756265915991788396260183967576605023190633046661044971170725753597199509778066824584170306429197842641722692214287536028239816014731066681237063318345455435599881845813448016892820299387400435559172062900131686800722922449738207052089662078550270889098399777376041333304605847888676300185500063532760947085781512950867134273819388358297657890058653840507252345620685698774177699642566706271646326179317374182431774497484015724552039725572608552262103970652196548738168592716347097383234874646286235388245835860130329422235640000601555283550581469127692191718994297656074984316363210916244485624670520135717966569932594787424599578179786498472122577162206621744533205574873771975019466292714428677302224240980730843420687286500652424550242716852200561481957332131596651881756102546553545334198936568395865200579121340036793336330861317454925466537804474769098425795314378181875954354237572755623115754134381474653647851833324440023439830208434070493021397873153153503960138460344427303441321829670969609830897252035397284680855824073298966012846119691614235209312017363316624537262123323255242174757991981060904713538118173521320649436391245095385403570183664498244349549501291297946476034188817005207175635132297410918523816611716365329170523275606023947391716440407234527507662202308339076772910559007099919464748619319942148371425721086442768134502304570977804252562027607040408480743406382980717758886702039761724947335139295336538438693366538953761211152815799766229400669163211585232735284018956596439574344940131149262692130144512108469110931930083229241158166717408243122116155823476779532798322352979049418488597928993502101366700526787936374893913673656264083227267177128098650680347571733031257369874151045233026456680186916310046481995432732639422290281568673907043468099286047698490761065570000550906535332028453244558508482710588610693051981787606853274262270973250223366794348975165609603180798579605574287813877490509292079227135476549381263688299253019680975384061487563949669818633874212155492563723273819845907155368732728969127956071955502812147717764312945943475723893219371079823801845794927173363282244737484683952737651966201532606665049486752762152430750677281720665127234272394295052299396166526614530415077973057208220023818730672301916640577907013655113957251219917903897915811756239236601313857764759797257410857361908827248439741625516476007900146258327773817579870497710600415796186199095955593631896061)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [27585315147302701476153288563501586,3801394362704341523,994192926413971462739208586108543440202765413637366485667320853812864567688357765181275548234,6228810254617955777239687126364391347258586794694396750412,125837593440739344763857737583055201483335692001651567420207608740375540606077084644584051,228897248982504774273482031663794653156580093153363587212935421177681587120775,4477446897033540132271262790010685563503539310020566576277465031168362021976158293682548715683137452873001664,149815069396956313493182174110342238733750488345287,26713641949390331095753,10053553918373387975802897573423152446746060687600329370335,245205692149540985126080404106665051881081642537340812184781761257,29932335467473264785898486829426886215952348870460303716821738,3723878398533872666537954618091,19148615211296058764698471191423726,37783490022612003597039,309522645683371896060455664,2535534551182082391479542328066,20771693282295668162101327223237410,28162535934646733611000631552407844457766429649094673374854683006589643771,1017766367496549187474143863100638575840092488301718526,4594197233455672319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3609541201513476472430949412323884221718994705914229910543783962818331302505876891699965792790052340846959924978140700471543151113487008282266684625495122263394489975391786512342832389551790775216734752069069345362100271018207444555975592571355436123723735916284070794006914343978545141755368131509481467498677910042703590541186329215906066455557471173404282905427776084620356274834812354521972317611734362762319162533384581466332930912845169642246085157286989658617747808027952162818609755745941918858403155207337497640851172229298070972202834383355322209882454752400614901830075595567551226325132975742979622623330221522696864332783083516772584428127345732887778340160965529311947612421832107133815723188998069117390563141214996588666032924714870489123265313063292352428763550359871624200203760682276314748873476323867744630207249723068406057803110013996094820701457527547363774012514076574937232240605714613736240144063575697508241553464229585599710845214597726842240412991070978873380461179446725442636251122703647444948648158303271907632065989726594327800817523966968937857901621273205502942220614466930076596879266091006628778473945050584454380369313181258195923861798274157630689676352439600869552110676184361659732923457287777787732339432582599214267453256683799814794384866388683112582834898386200294596493390662531701166132582946218792535229137610458582821258154946265917400946999397871973077693121257302529904742787770120202299117272086672036523974953702104556248762652958455655560242600750745453833766769850523393739671792368642580142158106008524743695446030311579976532217592139934966646922290145861007283138127934261875417092113897468453014288684893745451750667711805996807924723479226647451266683489280531426168832490230186262962583532708823250706061312226747317232370149284912794469831642028792387481507245204607296803433332027871999099061332625020158553346112563202367323904266136739548108386036866237492208433480806990564529544640725356002831903140117244833608253416367418252042327300171786274229373019062990686284133055489284168633561352883951643917598940985540258280174822590432542865610813978365913621280976277314780175621680250676766688906987749370105667068145073192799120975189324128723909713085164743504190737276394603171514246645056391660838651756517943683672739036061824896653673217054186712371762002108525946196805969544204112406837410487564554219223586701665821167217347390222181192022318607021235231616377873638278844803253095131456983218271561226006203585078113406398145265488148117877719622451900952767397196729112074624857507158820161448664650260330289296881647963590755353244675320830350804942563849510685779161994482674085893718356466448232430016674605226917024153540794555817108115332040846343321097316519416683261261225149564557320005012104232273942115529927189518)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535607095585696356448942533636,3437809560927852833858554262482726740681709680333964165544457190419465,170160656782407118145964350968360610828,20771663547568311732479262788463649,4486062439456844948,36749823435862002281784,309521760131561170314997096,25151445780136495340391726604135787,547623095971181,28272963879486391746241999730514215230120348402614871291004443120867651020,309522350427331935593115085,15057462663086637662702693596414690404760719029006052653162207298559573062458071231955,125837957735644322052728997943269725298733143344206022866334742136158021227779834696576488,8544979008233410757514548140493047649052356501997073751514897970094797236933579069235031586778623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 50863139937684249934557608521610396081386179228746162574863569459410463833669567206325049585544764830757848482285262151834162471681368186507654693589528057725960459579547310459600427066001466210841507911643368376223895110771009537096692075007468776220334697533646390174031799630830386443353891386303962965854248427432260296577588839442116039574706253382880286505945707402128037795256944843765774397522087661689131101051801932183057858814430409767219062124020804726454782429605096852458562617637459563489226541351067820981578451091956960049339183321104681586066186057723467616798185006036078833177128058880805322273189530664874175543018493350711719381882488629488275904300050687016826871358450962363372726013364640042511044684800450584359516866062372164229825155386543488091015835404798021540185398203276497849653095159094303699174127793605688562460912358484212003402316579963791303757067280640988347051665131311628529286749932442384965551014415360865258976224798556665194238317862903706710240847503434971385323431745002152913663279138189175313085511452692419684246555586917710298270834968102980837767237378725665372519138035500623863481710008428681730752006138151989916942776520806138692520127780204907487688284564847110739130719781935730279341944537253388637509013767607400112244512251486590629079737351236873837985644164815439219225948784271244013984261976201452750115684460536711822557195292531651668504887085357312763464210523879868401291741629175241694345725715352603829132717506204137098894524913540100742443360186479365898510683142218065431501583757793319827865225866476824079373878175843021602771369715089294234608320704522596155813794804678138983425619741999477370479445640804566499016506920364565692366418029439755344667719439732073090195603979725969350380520828973977009380271336657799204890485391614222354747211813747262781766678047801215522579169207845305808344151777775002719756317510968818847879172451527658393163052019124230020649017026358298524815135328416225185357391303397337520647465045312304974321647317493963981546246372948582864713479771903031201468539766660793221939232487818736319057506659243901297935407906654814204068689997527766893611676278507726803038681024076038595972819705371972695280625762314297573940117186710140713672875985355708325003345692949191671485846357408989237359765335304503312782847264954820424721623575123297005943983118826258460773166981956614555331672823152355905462684715265802872787993524400290351798235903219744277850923585522927131292826739549596952075898052381077009408520577812914976058709391544366637952530050551189289249551997600665978691255240950477565770835435194331494003365760585517596463937850070298395552034640581617102041662694618912172528348502183960016445094770753848171153467156780722438535680924631101457462279970480679312608456168546212358093022116298222588231498231167887308506725)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10385792154261699374935314304478777,15543226269498135136092381630487209720131209545337235545411530287295020303544614825581,538830815649816650001628061178176052193616780357217917,15361063998336386641971000093976905488743801339155758822159663443305229511342674587300,1377620544631314404354297864162666549128873,1328608593064991703392811674775628544552620,112547045433564620571069147237368486332961070690067,279289906678977982727237396,82361705409007627393778619396148222224322682300008558826041128,15543226269498135136118710306202290008934642422809688606635156597212600134294246961069,2416744297272200191594118557647,15543226269498135136092381630487197734719739301736430357807858409567643068708259016689,4305958076245028850,153191100040483783918993852785031578362155471242975089217620045022426203313574437259751423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 542611263157171718160062351742546276209775423064799592788876359138397575236138230099791108386302896897857135195988759675254935808266789197833201779478145178656411261768404158040375706513984481341415223068412454456665112163347234200091232391717305386750362498286869536700720644620791286743110493711168770165657464734754691604759973546586022979428934511105675835140712686954847745724208214234411496411583196069934125081978473875861180520350207256731085375556933993761464662450368467702415139103801277031359310877931812036088570910750946315791671198084169518142935207368787631963413907758564991041183901697221653294810779742474220999903420444734240551455791809080925433705346215031463009093239203138873629431723676126588585899233975533400128000553560378966389524141893549649621004500080928318044542239395522802975872416584378057524322693037634709642753227157038769062972769428591752294034212312648260818927818504943484817693741718237419995535286919296716182692063534272854936964625747221206890270954748735602026902060096641400167292020598666685069784639047822712139538314102707198512674359134121207537442065391197144938462369556163667455941786066560017621094181277763782493453880413165387442807269909612498062686522563003688631532979563968393312549174908810585771643072644979843987607619310491626296942403276430664607078539400109787423744171975039926676281291811775697490295672779283696241246050505198740137122740189422509572123447509927737705948805593058799120099509045679355060515286141573177398245145874034872530641354410132191675232210775439306193405080572942648065120026822266846648927768362263671614764834335290582469740937671270932448619872496401944125684375011331135139611498544997810546216626446201248504679230991972788482901857337834312357106098372753352314508358271331635658455469047843728887175441913534967957571484975535937132805065380913461491381724878724944910690182022080374518376262420782377988182217533363391018992722744881695473570349024112156378695544368193290773292237425156574235478955029567737864719210434202070181213636046313479990496244062841592003043043699985558550422515972953988162985993865042284679575029312585502708435836988743255957100341322976317357435399332060262870071492124785507570200416526785539243326293679575363590705931490344775766618480898873280163966752585759167502006020919356715775633630989142427428002157703035060113101223805921643886205724513106904204533969763477626678422501562729551419779943733736882488281378039164792026129423876372214235178596612355498518650595513950991634258904607202468990908314053531811193233754557362651472229514182491170214980581814154924813239223226440544578726105396943347958992480397737155448955205891050978013399855135106497523171855495409765428726005209569572607709254213676571225588001335951816)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3477185772704247969,2476109802223759500195539104067,110875095433,3723869935610143290387059749259,3451289534261428153755887770026236556018528252545234451785008995545526,3733769820882015423174544142776,15361004680216196483886905432899611790642248842902377334013668815543473078212374737350,3260942620773986759,6238891919071883055776532308872595593682256450117779260504603008665076927644386071555124220069117952219066879]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 177357995112533145764719160797361183591624762833365163990884986351155620101590464996977453397088383486674340049905333042837326505150456117485741706457451929524325235324113945307077835582623762468791241250488310711433112602456633566912274776625300063413936408155949303380134615202886634135008537550334489819570672865956324245937511313611557534894494201669804582503429894233622147055900732068629852705726302671930066029202062531528514730990937160426449105160201340444234129675069522247883159639826754878648334910486303245853324482808175807761510331500309880240945251982838062174456649698388236911785149435703668542173860953059006313041888512670996997164192899537149794269677034221533350159259744066965960106111497904068936776966062725166520365370940578265337058712134607747816893101282898901180780469502309345311363606701540879983909248464605642645981486469575140782869647165370468971609015105871327241407614355613586889531813882781972028149926364503768683496783982033699164227307982154413492499085934244103787224292418719770839802852481292349602312081783903081430958727375289889168779452227377441098605971313852383237828655272998887123096854264518070267600486592994403377155063513346375963558768273077853891361360631429467741967151016582503867651040581870815053288386347983785894993959935150798113393051282606241945919664137225611325105661293264385324205870823331782024859970907442162347112726880126064103433462373928846893129642329047539926185314354060772087617318589717934906989100319751195424815033992782231663286283860109679719265624455807725103264576232019637476656111814034051678528736762566687664986222972363324641648289794914178924444457248996347759761560252800694535299202364287555805095034676902746071158781145630661006225183440909148294336412977615233630568938412997825871891580725569250123103658532734782543666854524215229837300066752696255782449169335100808328349044204062258047348757591498100055010502948034967098411542985099988946027226444196756327969541004662405713433427652185009359680309623383105926926895291312572944859109619340602604445581166105741726783429170661637876729650215706557602185356101811279654246295414077346864952311120287526499253255776756492278416199590410471606397929920973117207859825968831787734559324869119586707682605791999129963943209858081098086211274772893425764423063981959597929302217286143333558649785465690273183010180914422741334432565732568159027372078996033934217582330387978858201853985306843460013717098181265178984332190232616609617916832123230221875480491648377329677769471348670947203064496831788343978682887588093128578902960427710982664644845788257367865163417854078514520048837104496869728563071729910898931751844308846711038202719620173313218408446003570265295364479246080692174620866514208735508144373429)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11348461992879240879054983857367867092545999364698321894625490614518172303826141177607787289424389,27941504741131569033003528911662097616344148704760332878104676170239750664,302266581756215933235704329,27941504741131569032991544597745313368880732312870957190014927517495767566,18821442962609490927890328350571270958102513912923674990954199703221497397017800782366,1670525675451590083468687849433233311723264722594672694563699673199015266345786353909727408779,10480949483130250164294268155737211850542516764841869475135909689724198173825904071755812595053229,27941504782269785764079432531362906009456058425779266585907092928798307000,228896807176354084979338828045695291572220862210259138205112856454314735874818,24989077562165530448401335712133892,345607878888910797693863985713505558142417020720801545017990354578184994534177,15361004680216196483890203673505271357501852530910134693828026842934300450773399417683,15361004680216196483890203673505271357501852530910134693828026843377022308542428656595,4143577767183823828,1425323503704054679236304761557876166488050236881360619267600311468041010245992895399885532691198037361399077529279102019595743966207]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 190385461768538854614705367172186015141206385557868036368456357287587420370274431962481006128104580966763847152492878173768198306226696116402366156707727468249979273836425043223149760255501520996115090210318223951524652455767241392374239747014106550470016998116127904267710092061033001172759667908640484616762994808250374179051740012838132666908561196340610119858430043226050084185592851057708004241716981262256954907788353856713366523857581520053956755060171657544624393006104827888640842587353099232706628273106480333304555729570810940460347117823656744676376824798093095222519596532699943737497213073966360327778831018457449488019384180970709884194803400038965010422736668712771409401865219684471071559453185604567438909412074431684899263975196367355928094623728512121141198993321596610564176143831392933422425654876967097313364897256686844002992122560643128554999644551012808791547008548591977678320565375751482926099390656613746031265401564764407922061295052517037451113933065539841831209923197654983068768636906474806707402965119759066000030945004669420557201652583052156249208975768139891727447677965800433348940187460372401999656250124287100785582709896967063539777325685929068767501649028737855020468964573528011258745064670916822209713692991106088286320247583958702937258518298934199220860279602281216857650759224484839927751457316995989959298613175001155076501326445943999679412161278585315046906876571370862633353054473949538294221683725682122427558768547525772838095671858212949709774424006297142550199269896290127774111114794444273725022255645960411906067821230574648978448018615572372678123914075406726016543707534083197867253931954337561036649347382997453793459285281115681678063837585988661228025200295321583436222774058926065000438947525670140417083488569489654404079079457818042986635843972144403189021714468558102714789177159092839334544084619261172620150042473611491806156965044583335961822934199063863877959216611163470092359751744147440210235810873291611896608236929745255176969290355583579937768213189157362505409029164366177742978680827211717981982218050671039415718191903673625745193284200207677503115316487454024355714015338066695136084035624675813135186821782000460761983961835585302683109725013177894394586376634555095054309744694226659908627219007650168907024238180468289179033793045715841137456320547428302816095742794948277481184727718553824640504745338503290523943627948065557894797502967970449728793052249969813245174527092763133463077762015658031865389047533199833848831090815434555583519439279422056738675281923937349156739543976913387124285944275792630956851864997913408047732953030018193474557763062419126269262748093261546788208923365128299513571478713008378835154364361803584307949225697749496497226431471414766516140884374508828128)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8207545457616699517648825474011902729291707639,1875122641627953672349476545549595480691731978442459926161713079975396358566622508,27941504741131569033108289348535305893986680249466610249098014782347195842,149815069396950325314560877586387542300908100072900,8578353800693892541839753287398017771039968748045790511652125949501109593607064403727729799640575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23878298285693476273298578084682970719459883662733318100368599273893317543729533181917243714986778040757953509295472146900102047256508375712609436129380717189214080515960839357712983641060858369866768787419365133566037223691503110293581511497967787455723387599035082479717598661269184417504106681449309724935277384668962850159649322232565207787907859290893356416588764549200739807113766525628235658857285473392920101103048423024382349009464827577778817778125125007984376265022884763482186475746585411047089707391525173940673293339759970223616001916382864893123624082895670473204264355732895065242913890137277959256366349776489016636162230773154883072260426829914636220124749261487396873742357225936441069457833052880769313485767667054320635792331868261940187025961291313939048452305510849612108875538879701483401796504886888290130530373497955176473950196110360860978359765986815779111697949186229291513252321720712306213976783732245997692519002201299138383576599158091941677356684680917151656544302993580428194598049824753010438991757962721509130551461909214009955139679971560084836658527792316183503323348532920578325907419306182697235379156580722812970346132950985260764404529581420408515014110354501025454455178255280438497674003645402991038378153372272902313880577870435085006651077489932497607656787339324942607641685647802312648630738391583003013665805565568347967039076418544680715111488711419337167631599637511551435581606898060805444418193501190469439142509200368103283755726750652982457989573190282392110348992414220673573479896782755538908604972406681554650609217414069952689807565083258363673852197397356019681421827849881376775052146388429835986519400911945857025342567457621172196974905919437335360197876332012285776759418213687191068820240002222399944661321600701169344648762262279378798730066399468171629666717530014838336884953208606689594918968102549201434560128995846224439254309291055605715274978241456909534863164632339777964244186781356257105677816552413135453532854846634612172501941047390598202342654381302589122928310564311985344758954138025594359065831257653645326121465970914345593994817587358307115138389236686299343474534479604624563724307987158253897647365354302627541650269407534211128024903952226097432162533742833521659241228826723265984729052272006701985994819055950065840680523159736483503861972391926602113155914507201046145315479596702726707348799393290593613505579512292814878615410344034132074913184887595803858606119268545867355729530138493925191050383405001899934856975453481423797615320831744939903242272550358649818225811025705616491055478726827087861186582156552841385231332618127333048028858153625584905144503172846101309964987312344165386009650384677360106310581719418742563526198504431927120183596023976)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [255111390304730586752529944,19797810805165366242174784928134807,1159815909864149206027977333562477043431075,3410828215470162235472600168233613664041094840659217772671914478581507,228897249036399986244749685871885392606897852101571365514123192008798708348847,20284727257128865654763462301923251,15361004710069175882055146600333805998271270370126656239611786574210372929955358717894,166171187616185033736987177361410176967,228897249036418087397678217006641144417208208954419949339761667625416423028687,156865455810944566955363599172684888019,10385792154261699374933114744649685,1875126264106417851801781405661740808363165410813337792309096049314666939323168750,1875122641627953672341641055040096287655366272906340615410768203192305176701483006,3369042207581222911]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 89976530255348164722636768359599706059294028497338779066055504367667403748269910083623095565196830579988671684975457441001268621000722088017994675465194397043381765321685275496431248661186010189874357518581708845509222281609546059868595354717746368849221923338587756155024271970744759986100676962420701625775167786358375043691002956484009378606834855034441244997212468149925957336477299168501492299378293930690776521165819560950143517184522907054761874836194374539540866723029783972246829863724776962516981497501172259205448009750383560014169429681920953449900006015539260399583623101197543225611551753739902344160770420458020127352172129644056247721133620289383412557030692079531734505039436345061687858306475042639929821810339831548279922378842406764468137428226946431657955665134706143238256005414190284079716351161391401837610872053574029490150672864327476036753609570520594497832825712044535171928583298537209113085201317152365341140018939209981987542755455576399482396944564760055827591140373313413730220626268334639714784841278381808838198096744652835381986490441396987702320566449309589523385062513333368872461503604975647014324438243018821369978772568671444177952812498950758482860042998718731931960622759433230383832791404883080595683231551118146626592598644428661406180885949232091519354024650174370902136092747927092168536275497827084326926578367824835186746726973152355117115415194525751622777009960265503890515926839956119835400227195230740489348630385102574663491418729212621384154648920591502971542142177270141942378709455159855032933856178768945021114225804284510082938960518077454055220871179485854640933901358994489975193208174683015207291610938829929670013259083480898715592088908459546277160611072538527105171128437430988688309228287235796818362556647315237320096343735807026849476554799216097073155189221993474893971817473815975969313925360892665464034565029551462230377420468866439430480646587592136074553577738603315178230642283991415837762794380287385026711099962629972472400200241747334021838240276673287083442173846649425506456476664157683334353250551616226157699189408568490616991528571720872451867933897855178318348564172412423142699710550172719600204194113405617044994671100343417188048199461112496567141096748181310326108928609518811881766416117786862386063845002741528572574059231142445331295622239729294950080909057673331257598323255886127133903845512868624196737218077780887965915439755067680529428303708082402236121450108700846330759369954555939421738062964480512477499187222996796479544269186545236952977932082144709776899187487062618780997674599963693915215245133787520347795508911776615031260303363125185296248095548072510946819974850602616055312277074819167395280625804953117108009725075121968826014349652017712544468606131237479163760582513261898658006745)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3410828215470162235479909594338804418900578425934564492863963097119041,3410828215470162235474063587789480807227763686603699360785339366947317,3410836450224243624415550007642246651204032674024498524424446791301623,103082635247790161392179321409139555641790078468494404493865022222807022240560744727798984662848551423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22856949429031670342403552916128348439265178508132170554118645887593588712909632049668967489651523076827029457424514876915363093629926644630500799505793142563370405084125894319642270547570765406738575694544750828420494104045770598904828897464186717363346398349116234151926063962930991616928011013566272599803864358967330110009640133176709426974616771526153182869024247929742860207709461691370663934619980471374204831436544614480562929765187809614106652407873659981684400752910629009912438452279683221263865197041779907093398935231080697330770575421213430508865597755978381968143847343549125053546551801124253567823129536666850288861464629471302842475488123621862093010689647976913063447676316736778214374636706508708297364044152730190159772362989017576857976138675292005730440687918817934155569064253996368113903702290235130303483874517808858956693218719567481587115056679746836005498976006281835897927304699164285294428452856907793310202749922915449586300201565149773575384566803938014934469825005345097000740255044470068650266656863478329183933492419887251956091721128380801253714174320194614390019039722514273698304760519392374054248739095232739954131735853317209816382673185315123250386916405820532668688724898769006960652593530195658453951641693042137396745400024305626548541307530372128005807673525393590556472555862542561759029502099205807786301836553754529133910903544184819589499756713064199479814178461711495084174572913812249767870874658235175121112087956990148456740253112557972909410162473460117114055188338140405019705780854687535524207244882622612255771764048860052382601591287882793414803880803560807682089221871997334106299106607740011087632485959059324876395270214892928923521763963802074186159759427696680507071488774980521232091898381359896348104163846715619237917632247974417735445693782945815535034223390828685173020072456154890307570049925243439152437402958960494964567489986952747159853093630642245867680578776144952460164570427668911445881889350537560657301305606689305876052728254894577153679892598180240693710461400136329938630274784848222289806410173603804625524913549497456988230245886704708993733853748167881067634183834122257703126793890176348001823386632045667882542282028550306563270773245597466686672514477577705884494840860622391316003267170433902794732644392226944337036501177852668780207899749229342620137579045024755786268083192336407291643541563855869397471295981868314515945687940464314241009331831764010640528693882641676160062265714594655436597322027239373342626403799196188485293968821881407589442700506612256630309715620682853110657839845678262514475862146385316311109939932759870089184537787663154665109904726697424984360357221946137294657607581166911339636488845026253)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [416360866146260038509838887723829792973766460041174203746883648034,24989077512599129068293972283931171,3070215826380587320551079721509,27941599160183670921837014553879991868710747109565784667631009221063916072,36750111991717219187242,20771653705707346338470061759674924,24989166711986083212767897655884334,149809359850769553449064513888152433492411775138356,24177870319380635522144524471188021,102285097526,696981374102832883203326639481998398863929,139213740610850934896288347365232899535729847384644,85080734143412212908225375046047021638,270832001112411450280688201,3981615318176512586,3981454773641165389,4269898481625086542,4630221644776749647,3981659298641623632,3981646104502090321,538793986898515,223669134248026608568679000,228505427822291087000517213,228505427822304283287534178,223669134248026611790428775,228496573277049315358849644,551988126628461,3404994012746758768,393640733719153,3404862071351425652,551988125055605,302259497341730101502032503,420030623595128,3404994012746496633,302259202013680962824387194,393664624671355,4630186451814726268,4630221636186815101,228505427714204695943625346,309521907705524744099871363,309521907705489559727782532,309521168826841096689236614,309521317409670403855235719,309521317409705596817259144,309521317409637418506402441,37783111678449780800138,309521317409705588227324555,309521316328595364502583950,309521907309106805178382992,24647768764693959981715,223660869926533203548224152,230928150518874904297454236,261155133526670053709986461,393664624474782,2684468656881679008,2684468648290826914,2684468656880761508,2684468648290826918,2792555049549380263,538793986374313,538787543923370,309503310901212357092588205,309521022117447701052930736,309521907705524752689806001,302267467199971058545212082,33501971603150743550645,499230627216054,499206736460472,4089714909279238841,499205662718651,499222037281468,499222037347005,499230627281598,499206736526016,4197854075820391105,499222037478082,33501971603159333485253,2416724952245134740109142932167,297431763849446150641564360,302264220284761723036842697,302264220104600132871076554,33060546916242464488139,4017696893364419276,2864630235773352654,2900667821904902864,2864621430015539922,4017560546137946836,35420937519715296000727,24647768764706844883674,230928298092827493973867231,35420937519720664709858,35422054412444897622757,25238064575053739506408,24647768764706845342443,4305962458183711468,3080695257157221101,3080820601482787567,3080809606366509808,3080809619251411699,3080809619251870453,3080829409655306999,3080820614368148217,3080820614367689467,3080820628328364797,4305887691393022718,3585291941550209794,2436495720376169349639012367108,302259497341747719458077445,302259497161586142177213190,309521907597407567254338311,4629977527157013257,4629977526081436426,543192570936075,551988664089357,551988663499535,551988662975249,37783435950801519590163,309521907741557948292217620,420047266593558,543192570346264,543192568773401,420047266462491,420047266790173,302267762383909433500449566,4450046865303354143,199496669594856060234283810,199496669594856058086800165,3675247393647803174,3621327360334904103,3909557724138584872,295012731618479604097104682,295012731510465797989481259,295012731618552189046373164,3008628865952398127,3008752011254709042,3008763006370986804,3008752024140069687,3008752024139610937,3008763034288732987,3008763019256347453,4197744124655582014,3188915817355164479,285334240503047353600981824,290177175409486956194085699,229723652944902799149251396,309512757039468324679859013,309513052187373504032684870,309513052259448694551624519,280497946928765282983099208,30506893262559936794384230951697226,4305788717898087244,4305718349153909583,4305788723266927442,4305788723266796373,4630226043360197462,212689866983696452170703740038838631256,297423793991231611942419289,297422908439403290253015898,162181556497696453617683797966828354396,37044485240390422313821,2436488465935591700976024435552,297423793991231607647452001,28042366006442390666082,222468326815498380091079523,551988126104421,551978998250343,229723652836627264711310185,267190906926366589356522346,464018068880236,2179028373230283921283397466991,4630116079847357296,3332804472480742258,2535604668584400202544489118580,3332804476238838647,19959753134280950566036403993197434,3188895999033883517,3404862071351163776,538792911584130,538793985325956,3332927621542067077,538783247907719,2684330109825727370,538787542875020,3332804475701967759,3332927621004278674,3332782485469412245,2972595670350052247,3332927621004802968,3332804475702492059,3404994011135884190,3404862069740551073,3404848875601017764,3405084197127863205,2684437870556101543,23319477062011076918185,3188895993665174444,4269685154086534061,4269685152475921328,2972595670350183347,229723652836662449083399094,2972734208815283128,2972734206667668410,3188895999034014652,2972668251002518462,4269645570057321409,2972734221700185027,2972595668202568645,2972490115086302152,3188689285479152587,285332469507516692287601612,551988126628814,4269685154088369105,551983293217747,4630243633935432660,3332927621541673943,543190958160856,3332927624226487259,3332782482248186846,393639659977695,3332804476239756258,26270001170362353859558,393664624540647,2720497445846662121,393640733785067,543186126322669,3332804476239363055,420030623464433,297423793883118828311493618,3441097576556477429,2900650252535872502,2720501866173316087,23319405004424555052025,3909478559836290042,180151495297745367801314301,538793987554303]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 61710981176200680899530578612847791792190216824571867544676885938590698279543936908178768349383228359309607680004533345654885934896824298439366409623182894380492767746853123725316845187115723788418974267066511828383642625080675729110629815301205601789695794668582981621179174949887167666442113106390552047998421021757872461363300924308109763531575361460502425566340944769296224122068328300034548893196624187115963101945767805817993120161555156681084356423665941395766784793839454598646405110336617088259879432038258857453573401403838479734034966888329625446559857641140880531270136839137435886531558113009149928355459762750484577513711478605525403941641264989141363184358633318779455045833324474425624806306436813889752107115436460603566156619338294757104310393038536129775274253573910302633247775881673818475731804248784642286567645463582778625418611674479880306142097362870893100355004604424226201258974034311234614727662343064617723885983623524267361288613736029255441789183921059676556446639006528937984407630667932523122807101640801654498015227092516451318007681626058558227699746478540573174136789551580819788339629275888269570722671606049317158070427772428418227002682604697918345004106769822923041562284451344529501753594393875514830857914311897684085723034968815195483201684961849894605823762565743970191175809162480005582314668538276611665324114289362651582987049130881314915119199971931863202913246047126005683947103126827871245630896846200221236141269251304204402145993315691680389891765973511290704162658005859902952173820002441448306258696304172902452954028098506837545294870439815854342052048992367848411370953294740986783090631434690702954447960423258483167316479724846417721981362849727903506216512991786808301714151085158269883665705713827083739647829870994204894794362416393839987132859991163724497117957066996948674343758656693678101761884164167889248270950122948792721922802422641817922733131208106436058110006287855452565115894082800543341585775090758420877577736780518009033047992124938214272678817516602442773173550072464382307373216520178040833017376204260562676174958344063868802470312434322725588611572832580409683756349994496215144614286840367872944183237637375086683436304180899578437763484167184486569322009176419577423245838323125417402943669106904474389483102317511517554481969180288260779720490235937361165610230062382699642198779971923609992193212626797941496327023127928662475407683510110403667293367709247249796494215732390438159406310047257748381121295389724121703746297176685161612254337559450357695728306393643576634716786019122910629983239633824211375811552476339398142556173196113065584012922730450357094399181968149263775435446818752636879809617746338348185403951510784298840988656009844532529220966452340914892019735340200349903660571734414786591742306107128859678810034619339745660012649323863177998715418083253596299168586027122765867404656398971412889657360019564525860631203028283339042557183251986286941405376661941143862420140282455990354914305716508268002787028544743496127479973077067516425051065731476013479369583488903644492622232345274012778892060067597821374811148391447768464958818605692600130112160979333426202338165055766272007830821107434147319814968163848982472425462327809174573280476230233118491602533534022727088844004030653067060121371881342050670631417739655467010445094977684251307232166235981592565958752188937799504411233937635240133181539928378832713223310503798078154986655257651792496477962402489567085022161839982608630610054106894905641548261912794498287972784652295860294924292948783692007717195971380574518211527591854544706177313349249921580185049685250523866210434305333460476731655878260036685003776989)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [538792913157121,4630239227298987010,36159041524852363836419,538792912632836,34977260665727725255685,3909588510464162822,2684437861965249544,3224940212033043465,393668919507978,393668919639051,3405114987748408332,24989701502078774816392750805171213,4017674903131864078,464046254799887,4630243625345498128,543190959733778,2972734221700447252,2972734221700054038,4017657310945819671,33060582938434899524633,33059466045701002935323,310729357425085795874421790,2684437870555184160,2972668251002387490,2972668238117616676,2972668251002780710,3657351735416798248,4197796888597249066,4197618762344840237,4197796883228539951,4197796883765410865,4197618762881711155,4630212847609855028,4197832090420263989,4197796888599215159,4197796888599280697,4197796883767376955,297429992853889096216689724,287752387290181798286277693,297430878297604634275167294,297430878405691025332059199,3909478556078193728,3188915809838971969,3621195377330109507,3909388381897636932,3909478559299419205,3909566502781336647,3909531335857552456,3332927617783053386,3909566512445013068,3909566512446979150,4197618762883677264,3332927621541149779,3332927624225504342,3332927624226421849,4630212839019920474,19797929655872503819723293088955484,3332925425202248798,24499978430414692039777,200701757266616504622005349,16308879769778776291333970215582825,309513052259184775252425835,229723062036479717364350062,302259497341694917129944176,30507289400954952147174474691394674,302257725841576379597601908,4197796883228540022,22138254743830445440122,309521907561374354469698684,36896262505542622788735,26271226347392419576961,229723652836662457673792643,2535482557924872072731292908680,24989800474418070210788005243403402,309521021757150937992019085,2416686261008466443715965369489,2416744297419719823870529911956,204716446090554823892958607479141088406,2535530919975171037148501785756,3235524376406286640774872700841726462691908317696633378370905266961566,19473411058685072660197194968874145,20771406049994920781076272794877092,297429107121780425292922023,27586226269958409709451942761741481,29074987313809031052458,26505415755700602547738562829035823207831257872360175210802544180724481196,22138362843415642258608,309521316436785116633447602,9220199638904512703145681056144708488726045123383648894132,19797969246970149214267110134693046,309521316436767524447403192,229718043657255400617295036,37782318842584285461695,295007565881622818643393729,9318494853762294049629396436273416801824271162985375481026,2069001871613449264028400771695840141950148,23319386809697280736456,2535598623363961233236098170060,4269685154088369358,20771406049994920456817099624201426,3801394362704542931,20284628258196744309849920029572310,20284608451149031329361088131972312,170159114992455022814199949761973107931,394962075606169739252831329988475416775397691957478791092269661405,29665679396960923827424,26505456217019997886723918887077260150767027875535182810367098425892060385,20771663541523092176202256616799460,229723062540843293210852583,26418584129381019335913,170160656782403490482611189653387394285,309521907741384206396112110,229719371822828707705011442,2436488465935465547409900453109,309521906732505310017305848,309521021180690185688595707,35126222004113118543100,287749434874240527056583939,112547044731221815246252158648963296593791482248452,32025709556336937319685,19960188889174779182181084745186568,297422908439403283810565386,1778751056525814692462520315134707945416569285626650648105478699904128228350934285,302259202013696357060918543,309521907741423790693760273,1361263734154008329477326439827453052271894,994192926413971462738877127011326431971164309629058908408372635565567982069387027824161766680,32616077505669112642841,19148615211295320786583016111521052,36896550735918774500639,5526996424848876033492122794198992074051328738735548280843527105821984,297430878297611231344934177,255111390304446878120164644,19797810801536521937337894925253926,1094479033064837486977874296579478338845991,27156453775780901240111,37782931336518767951155,3909566512446979381,27278937091839674786798169151003403525799993190814965763214901452095798582,15178879482425874141151031212666901564818554253119064115209185524887277823943997570395,20771604154251719831275347082100061,2416744287382799546939723791713,1361287664152759255295745901274572127026536,2436495720376169354037059403117,154208622293269348842152407516241116536,490433462779257,490433462648186,420058275626363,525617834212732,525617834343805,30587745598771291688005364313898369,3070233959825105641224507440514,268414002007379775994019203,2436561002960453925088301563273,2436561008569111050928561929610,2436561006207351190410150886795,2436561001483687657650998885772,2436561001483687662049045396878,2416681425305836516741895044496,2476148492572768019728827235729,6130640734375816887232296913329419763787886619539616480662,17710874126709763063197,102286081438,3773381488715303467134850055583,696981374102783336587683127520878750481824,3763492480381408725489834442147,2476167837747353129880640699812,2416744280889203348413743512999,295009779274642124650593704,420029012852139,3367337155829680722554127007149,3773381488715285452721039752622,85080734143377154059456550792464055728,2238449494673260472846085078449,215212115278336835681140149,3525939765605271714498201566648,3235529323365742450078744008801386990138936687939122859639588552359353,14571528655056271051544613835273675309743799187410948935475104991736605477156808179134,85080409565402373894641550811883781569,229722176664830570510564802,208698693797922156598042439970953280964,149923184250695428865375689,3109852876785534289533557620170,4129922732009881355036944907724,696981374102832845722641212280020828732877,25237938357724262514126,1862014162187443454571139710419,2270080311458840021,3733781919438559598892255460824,2198847496917679060544667860442,255107700018984580598349275,2436534406887480372791229103581,4100204916478988746560422624734,3367348040441701879324831825376,3050435390384140055416129863137,295012141214655422101896674,3653849544369295017809873880545274195840397724579408035299,78433863403456934176259075675624455654,31141526850896518725095,5709682305686148162003793782183370702419803637,2436457025451485512928756678137,30830530399284500837703066202324474,31141527145600532692476,13738293625647877465616017638972110544313138687]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 112519602420965327854049915248889380278308864653517737290747813512249424229450248079854536634441996606375300985854829064144497927708675806842901489564143349111284514156971655241362117326336655618834329448426372873439241045085116792254183807661261639185464142754513869355262694910987512653026324781347003365765865933058709259471922313286507453321386978240804636033751588649037094741844325109039190939167613558588756601829396485702293447968033489782045666863153494492604865504278831496664527619139323861274849615186176135680390816916736361007658847567095481343231746740117030834403509165658760112620311023014433680940001297679444546067730216021696083485921834392532821354058605250249155714514052225657642632475212056104262000597924886339950528341736072262355518266203766228096068742311801074955746999402513190436545178238416753085166474753706435855238969603701142783952164640326338807778438130000466146203094622387376155391565141295066006530266853837107908231065737236422071633546630044713333774784652858687243272294453273786821418290570568092669125062727986400311612509804667741774286709586743037466527126282741602216564379466553591951255924432143254517876423181184970114884183646850764701837269414300878746573845126963372312166363921823795847267796660945024510334080877935303056253678240605475381376850019815156289666392039865473639430800080247155362557138707950597152000131683821614539505732949980208691609556730661476363322855016169735068880186187493419036643006994222897203480277923546165209456288491470982111891876600114939801205211176988016059467672518113509791426874963285583239877638824342523218694395034034408890768630957051309929033818459374963851430143729451984110088684761819335612654546193981763809771094395967751141723141933331166183196415574337834706342715600521964181930880415218032835111647234914905096033352540119615371444585101380915296944834650884604511692104867548320907812966068896487410207245844132210718960357550015140105835580825451163858779742499530058841862773120233820465612724373157741479816472665810390486498402884678015310951998315009296223456325914791178791960022749450685801670915109586403500070802567066523134122187607373659747905148460381655901851893446948663336901616243701734312390897594962407030249757647936358692709874505011435180394498502259601423145651168185636297435744184309574512301744819855364838153245294328642896964036956797160098596552868204048091832522547521192419307694148456184802274337082007368535636673632407971510016577834173282567428430776831502725373705167742466372790534816476513756007875674099705004178627649304790616476171470292841060986352351142460591544096858263250094369100780092544890548162612456189337121638486757948211709662730212760338226484649236074265966398148543542136489519575201687660676448694890807560503160498726834913926110227361813141689246481836208540172930188084972008127486675809079862366239003244070745648988478768135887714187323565056794881062701434985611153899349005628536984502045689040632596010438139525104647262472495077542500500078672236880678621728132013445219087053404316437455154103661757493250820629764887249783501123560835903504623434811087095996528876557899591047937467944863933623207520121836585974570411110014661389790151876411170331881281802032745046071824673205476858586128584730544359980701696843142281734418854998444278222838657845080233641752816248710773996107655091932191728589234326722926714282279714780160450460259668186224914163756400583009542104479288056076695962646259783508438707665129456820367675364842127480385136225554430)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [5709682307679990185418325197441509926351191572,2436495720376169358435105390102,166168915966497547089565319849223994903,268414001088504703246745114,36159041533649530732060,10385792185695836269889766020136482,252563705030938630862823896467777961507,455773889440793453876887077,3060342538067312797528396545576,2436561007091750057628170206761,302266581756268692611907114,302266286427966640489872939,1257216602299516447993641734934526008560662935718411825,921981742036880834194885165482206610022229408094961205,37782823236945384193590,59861433933177877938503104520613256460077342090579264932888124,3060328028448395935792596401725,35422054482813641801278,1361288994354340428671622123066641222123071,664309614093431903036346816948395831868993,37782823377703542734403,2535603459658580587915314544201,37783453952021460958795,111412493900,19797969284462345914264404980547149,10142066510860137600106537113402963,111411969620,3535696996449567440354935979605,154925819843454485548718666899851522926246138297947,121361441212643001264409504219531416414674313151879802071378596560246182096144870702759516,119369962742252639875415346837531948401205421353742051596066170268518951810656915713605214,642530211029607760399231307950915949739616,28188912916191250202209,25152634223129637695820853473492579,3070196483567473495281719098982,24015403058947364315243420790767208,16771499890906812670781910516977536929015545453,2436553755899925141927996178030,696978715322273215515362268381656463916656,2416739460830457217862635634289,10385792183275918631361845849276023,280460471537316681091622207075081322255320616711903794578265777038359758945914,24989077562165678022353925388418683,2416744297419719823872677396092,19797929541008758921864254892293759,37782931477288739356289,80427705803212490794168719457880063620,10201218300473376920909326763647431034658673347777375387271,1238086332150018865164924665484,229723651539590572028870285,3060342538067312797524101578382,3525804365470518820070296272528,127329320027313881518083064500491789028524055873776183130741191626068396218990245308186277,297429992853818712708562598,3050435390384140055417203769002,309521316905196859664514731,91351301642396645926135422827269756965287271120562,23319477068608146685619,459410555597603895490002612,2535603459068176440475290058421,131780146290430573385039546,2535528505667360333466458341051,30506398122813768730704140727697085,309516889110017669915688638,2436554958774456262798872362687,223469052656350608019039133682929757649603191975348035130511705981931672747718,163505185884777625321891858855469137615,19960258221071419885235932112895696,5397422868256738620907394854782036657358716627,3050435385071477768792365121236,2476169040031660489190756138710,3060328026086924428792954502871,309521316905056104458370776,3653849544369295017809873880545274195840397724579408035546,3773396000105323967916474646236,152735128668303742343692215488030915351983187246819,37782246776193080770276,3070244840157428127491185917669,119370994807349091361693944116713712143732851175232136581710520355597871752841341505945326,696981374102832854189106518362146355330804,1203323530166581819019400386885020149399311,37782354875779351002896,1778766435494260420462435473224775653241478875469505982562292475840821352595373856,1990753878692167527460882267941,14571528655056270957158467405255562618952525648847377649695337471572745164156427878204,3060334074257869426083951689535,18644517419144028249815057044126975326549589830,8010782595354959956513992412894294774116121096242162221772012683764847841037983763290739310215000,4659163627484135618354418036256620144371101229330077630327,1778766435494260420462435473224775653241478875469505982562291590162912036575297410,1125538957415058158406082981677914097154901292168298373,8965591106665461183856938516129087990931570574,8965591106665461183889580103572512137131900827,295007565305025726360731548,309503606049121927511752664,156864319995978945950816905224011530206,119370994807349095337396399281417110749880972514557303089385111801668363245655984595451903]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 313167610473495340087429123094603240337313962781025858612231141077196940003964629804596218838313192318077463277775849312171971023913221938948465222333518128459823281368973237445632994088827104661035329929756855943561313978684413316275147102559776565479172005358016988797669164772575399114839449428468776869210842284544382038735036577160874423848560253811768228916321088907940755343452421951854692103204055644362438035379819637610692704363230624074503025200143204889322944028578769825195321281954483970231377278796548822869593796485965242018811973041541620039709648636793330980437997393224950516832163907248308518186109068653114845434300171755884903973873452346776736925924099181976665373499891714936712258044989182197666753518696933818514767463779796783940430902216889672643785069182149345195865453141228318518130189743129466913048543610638409606553321401093593901058049925996660449197105493859759501756943289901333830938468945610758131885694764376659859187684878886295913307259135058752430439266392802486286265765680776674152917424745536717974235917927503055891748372581524447349988876927390300973770982278036931574216022589609712291212558213295763829760400982577423028663555665397705659439259604228483652296421093388955825651078913616518955589540219289312122557207175868385471512497761678697469151725078641185842645812015480201296628997185696656723014250571748118963490209552420244130134086212188579959331688929281113988779691878086166410396814095178215715222927097132797271647377749760114134185111570501892153725503480952165044560429578190571373424633587965067009450896532239476812828704198504282884998941808892579737610375754574689836647106710563162905840098048598043306925080783912088478638018635225266319833409186700956606192901391967117725052594510949238509083951451037594309605690182952662319525413353010232799737430160654005645099738578190734122622279257523058792917492100573473308976835080244686154251262454328214914816301678930604211656566891627305186754057417323779579318673466661277068821457425710624360970122974829396208033093036315398105633036836726390318637314065189784921217315074486931831563841148188190168452062715533264374491398474107578884917347917279618085819321224520103469988716208603818296641714869001135898960604280569828651018686015690015254490086885408319397439735387072273190483628859855632216754305431261401764963104217465433651903267959736062288252096981622312171485784317940477635275700394634431637899485298299784725461014844368051623178275941221901571130986735949539145948070436084378407546561731838025190609804627004836442437643023788194196967755956333342219064821446953432528441773227453571495856002954077470489382426747736613511476445648597883990614862239324744027991384353730522480415688060061267597102466605470169617068094987640328961235677026817555400089395185683933695445581936342225776255932433128724894737427780504606612450960922173833024760179068725285546056591414307453813183002681462790186390546081478166109850983990463935272708142132376679389516125475917602463823320953698129961482888439909886146496647103616720350903238499312461188229588758186149024860)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [73446166947294522046476676377814185596773341642760,237941385572923511346893051401599696905,217134574645295461482230892727633746733578964290711179511998485127308598231086,83086567334034467470168429595183431728,253892933046530587659153431943856242737,85080734143412217483360249268320092235,37782354875778276868194,170161143728586561350351380676416421991,12549901714770131267670375462022363258829233347201589855153890954063337986503790477043313088053354,29665265120745282650220,2535523661403207357678619345046,575680023070716820993408158534389628366698971193488708170862281220390630975884197716378089814699207868584,309512165698576534438822059,309512757039358347746263229,26505456217012162641524463941871193108353900832711410757773390286475411651,85080734143412213646149181190763692229,295012730969963458391589062,19959772941321579456357981559210270,1881891328335020603547405009184,1881891320659878027793502322977,16308295393163787091421410987622692,1778766435494260361218646758677588115965986397682899420790676427024397663055298856,280500455469658972357280079,1778766435494260361219852330039645912404847907650949606026865845094853950454022535,2535603468218860605868668305801,5397411960608316209544642996008855171534307764,5709671415985549354707040990286425612628935096,11463263677204340705106874959490401371073167802,14571654639568980879103154247086801845993360569818312055117214035891078205025442120144,4060585991253355815747913466350,65624898404934421485240857558100515164826621632357313075989683092703024012374021027916027480427643391]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 58937820249850705514810032811671159731977345318094961018905889177349398543063796922770732783321392893398713837565994078634897906726808858101698067047160714157148645028036255485517765257385296804807369858518332996382105831399542775717155152534085469600513713830678823604498966422812757828919350365282804207620018659291849831328284784081632790672132703976032179611068054730787231128827117300111083096800705527221070769259310400777912997647438907213359563747774389191139309836364769355371887089061959572658651350782420939067183884053021052236697853580255005039742017288329796299553028270843126475658613391586282216135262460899402014050836099581287546013739202350111466421371344403950078728881949051699645684490917409713133642157013406015571345251469341186542475424270572008866487844389641863038682385428020772488193112888161522836232333373754460558993370893291376099736905058513373235378099918315319454378082475218781241290931903909694287822470648287230612900487008557841543242670684815309614120642049773236372647686226015597097852071251768052588851987631051060634063412613133345784593955420461489005089658642498030828391044709917008446350954644432988076649838383475177324979066661888937108407227227247953230906471835272208262946381688001114924405483570500602652946219272265533961500304593691694246984162700455994169913376252087776217890133643525709919276154962847109948020009753942060300212425556400903870538441110717682421574283207858560125292048928632672363424941528647179293557118562909637713148307606233885934209592501282119155883807382841694197656818739355701722186382611301115743490801759443422359714004233194839083754499838019560971223294572781705245001399506401816175871107143137563520452361512472336143469417188053823281908335034958623322389817957506930598794670582683179698635211518814926581979291989400072138831188327563126906163110259540471025092618418943993496526283882672972840843259429269529634518421670991901097253222023100778279518947564829647785561167559811692474928184678629590888270969392703955217545447881838154287391510783010229400553358902760122596583678654965110832261886959104459732840156972882440378592655632089294116039898001860002268312963083323590425579113763391055850982980712393016032170641569188297022513385599886376037974282511957658267884613760485019761743872692244239461319465683736338550216280347242263352457462380235459290047350423782577240610221097067595629495319152262954741274795020508075775544844757032875442127227853256120332054477107953860906575564817673609073552851474124520969669474203975968888851370344951800125760275015203545936278000294120241571876460722013732542030726543995597350493585121645971178585154429513126157227908844889640177895635901715691138743475779532036861450235466709356577877090536943498681860660687272545075071696430684630791834146688128179125411795808718861867522070341239818005642992148747487814029929395467634351400)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535530923518062800807100432921,3525804365470518820072444052058,295006827435278172752593499,1881891328040485209912439620370,1393930177250841719617660561489968872866611,20770663211000237664692967649854263,127329320049560440528090440361147186656925799332987769364895437615320650776117705649701692,217134574645295454250323090658885268062254198935900808201986760418272503317385,309521317013296446472274828,217134574645295454250323090658885268062254198935900808200510786698597777589192,229723062540966451398525898,2426592200061886076538619446221,194659046629931421514089423,1778766435494260361219852330039645912404847915626966637653137006472386639618294755,1778766435494260361218646758677588115966051737214422503204030874494045065797616614,162184152774844888305595464306929189865,66718690710572334453411254392157255640426994034594487082955942685186858975540789437072323779924607999]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 12948406700598798183814024950912529380550301221581837610257897616449131380681337130834605604491018328426080738684457987818301285489947972303418810606238608683196828134001430553997718948692570610557357822895201674847557247233390307486067917574162736107321327611947476962363258194155847067899610069495359560640282159049466158082582633873444349505923485258630147478800157738133892392359293554630987256843571124695105036004079698693376045035074034696622204722544446881650135349868071985848114948694520752889789560950963278108915557912788949470219850390616884638650027678747261427929031810104640817587506746841575926970478261105617709786003107949962501239228499278975934288906648571667625781821579025459656716189804597362873921809822327531555757968242059532955356311231226704776868598969662349500507625005142272254999776927235769457644662785814026588861818980755394874689607137755115801104922253602284726482270369204743541813275634373120519287605065451364803929817907916148044183133074732200056685864847781276829153464370746893359692076466856330484619322197401346089001970902410054968321646838709935044752422798631293293526873417799324027273357715064000243089504853306133841234742245546342063057235879670602883176181938031272564269789479547045211012515025980331510527380006199221867822335140382057744898377322021600877481337666000567508789434083412902579670430907986122912232500050437159164957400796810545741635066243929446127828447926385334240779949201342175481168872642472836633908151670189669790760001967536902229152532380830843969818882457424909649846292840987145307801072445540479877293635805055078353869688350977320596522987171947141788208648607840486290959706821684964621690701631261594921109687875488702820872605839432918089459788127944108852904213749472827573387285191447186769447959704669622134810938832582471949459922744294757894702405689105788524806399713884963602761020278046214699932776609931381148611362063526461289922590660382593599809861277617918723081132451873429298435402584125850107437342584329311309149293195001373650534218293121998051250748087105358222879632802209132043169152071891521212367829551747639970743669567074008293862228107563494733677313298854773154486042461623665461738303105784371397594527275472707743677371232998215763710058680639296372035484275195971434964179577453451266710035689207824849963051574755150543038401879663579390643057476694464326216283392493566394505137601475105703598459548825980055341251195852465193324669512177984358544880712774004698015969832977168151684939367298983186593018451948309551690206310316737795833884099492826553797441234593561139147265330226546761976694574306967770253174850613050531020135826372187506475058511464597717418474670724859098858409101877022402688269795897073240662831763034458055290015435779469967839772028439984547931620011538135812254421498347515446772229608142308532156039543441768728264)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [45677368190949369993752153367073519962155180803096,166168915926854448217300275784241005595,19797969240931866588788846173635612,26505685381505792755166392902695955574005639518542579126038914391918691359,307599242492838156256379302862704917507683238241547484659959485842557466756130,1393922861709602211814303167871899021362211,30911660032862813945169569738179622,2367171069615529478855508902951,170156112561909234543367636710230606894,137392037870695274064825369497192414034984898446386,3763624253738522702411986781236,2416739460830547430605557744772,84416120135575130884025257987127821605,2416681425305836529936034579809,2535530924109403459470811219311,309513050025372972871337329,114094818674,381782168697245878993182965440528141681068449965795550505236448647,217132697329763635354615262229078451081402982009163164623617828363537216357814,217132697329763635354615262229078451081402982009163164622732150454221196281305,537599988352754391752590795028151279612284422815436753670096588718548891024684325652759772994041650365951]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 87378158253028665331077794105158221839926915197338238231070905692653005837474430109185946451988950308074685513161302094269705661823788552684272208774290446992414371446605394990804868432559498666590025779598657345218983218969367510182097443894836639993783343307463255938094739412723351644364309849000038203291595452565782453007794219188821382427620251700891843580627940528886269031693371676864697976315874554165639853225562207183809823171493336737908919497492490695997303332177289888479469444261158843344542932615471752815656729134658966412682354387422738707943692703457005713402620047655750684660610280071563891586166007120375457929752490156137584442058469131252354454274255787550027610634577671946700962725703035047161444662191498709037827866308874080897203588227354085374626457561154377382748022667006208173928204520152808948664333292560653393478599020970772657526768776460145473943597880446595321778057930913327575205304484800470246312031863753512993158131224071755548666147981297970878809808245524640924781203165260323586632144056073032427505550417900624131285292263537113407484315852725086370596011674194380079599952537702406615859397022133482092493199231856930191354996095311653875416015808037082753505746072252854984552731255280677351757014750878010541153835296684131538342406696060629915258509181911867843937120518480431979198955283309182915287681325306400000561726158541654521360064993702870465249797098674322713297489963792728451561281416097281807284343583745589409379616712428289727840464772837321270668077064846086147665259849234165561685064333040770663328291365391520606844408949222534918646626181065482896113762795937552578615651930347839371285083846804321620242971185536282175326198885522140368686274324959339141022862959468667431891815557058903577947200271146600594833604335374895690298909108830476960479216231131892752049713480794260565095606556988265765984780693206084550959899645340956064206107815341363955706670172477455882859665809505117078276630751141511177033159516102985046511301856203428983692572183186917637412307654483254299020062479753258147489331478177163319330350183458540601971540571287528991278580044244351938879333982234747924636797375073842152261574930594661101951241099680589836298858467736047319121233818550163212161717009445060690968513113382521325826882299337265210606332812607060237102108153469145084274526855951604022785126598460939554083617013802120045256305322794610386757319661884437192096558228099095188997078175658504249728114292471566557472670394524757842647598227591373588203036205104375246631469204617045334032944544773787803152345095170822558372801589568716852204497833952811377114608152480123707623344371646054456303194589314710892912166128702784927691316731893470266475873982031334540844050829142539171293313272245240988686079135798825481938027840781979852246719869242839583600544514671226075494006215935440595719596)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2416744292843810414092145149445,265987146843692323823240864,2535598631481681683525235721950,127329320145902174528456737632203242814898517702674731936952452532874203178711629901350694,309513051142384443018299207,568753963763868382827240657091032364999460759868720984,50221473052707606506709027520201256724088148553600535186163642,6646319050536147369676808988569894228966819787,49017005099412220117898102602114214356354035881981236835829709,163513380423963068159845985589371520974,696981373615856914605422396938591485216721,26505456217012162518873933377573053110522824952290425368985858209743816660,295012141214585055775705045,5709671416650406979227041929918243225537234903,1043081789845999097141788004495933620631068418476538507310610984523558187578691902169013864428,1419772072023732306058657390705657342690081879400471998755025998949856493500785656960241758809826247898282966557818498248298506143743]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 47661692820260318637229080289136854025148606632449912862985096839967896341335700244268289735626894176384844664731243278950216919356526159554363924318982642747160798600342154232754103765160301509793515279612179295986889709106365635824420073589970132707273638914789128847418769577763831972726109856485210549848523869038743828494356619854951628341317140611126013870267887379721162786959256354531424563416127869170347567598288789041627479063096972643450283617947863478873637903234251744101730566106197191726063244231548521486657361002673309257771860411936171743201512849752235042178754795823780082154361662969876419232110695470674471490309024613219081768977738421046167911535933140671446188789394645215018557385686536398819784357001264230505965324875120451240633693460911885345393576911363865386980925806590424324294281781258142296839313981307170339480456730524539315732518821210991564817611723694329459002364457818371372655933834360065446676844796807940928629239518375050888075418823113111780541467646748657865904280142574976911515955878415499492096663737102340823683249786373875603295502090327058130773740565033766093029111734696291112722621274683724681528539429446223345749668329443828160814468338245125710677378287410839665016807628016241797023353221485034520737163082997403402160494950455101467043995008883171514838193330162228338411238253645625735128029018643105159392766896162093567191975179333280433295513386268592329255737312241991558917443996491082044679203426581869684807019084459118381230347782267917095213469641538206514750695964863618931654120407390910784958964488201753711136030465129836738226971022335042618443979907514018818977835452878699866740740681739480191163864943080123294430612029925850210543074953590182818534984504695787583056646246107998235480238977412504336520342007762655841356688063565067544795185363472844648217141512746980264318835028724076340982459053594957700418414062158756100094550738131504067913772972131368057005578601522110975392711075042334541051314167306728046431499991458749631275256333096272729786870380228720843450585329844107026321438325954352378739634203278928193793888213367421851562196056293996616589656429076927161650310875949339441269076951061591016985183694492939076413945119075977850663215473414924920293521442706672503925382376660546158105225550107812605468081636360237467286475002243478916209162689600317339573431646977755630651353539925512014040323661815752903372341881152741161853935446926178264587126627698468628359206055844612291871748768344378138558014435824796111563702984321423938199447729483674593062572738949442955491944424067992172194894144100492068403345134974639401545080131111269183280716782395371854547509185741272540890000373075230140291208857465099790971473211657159356732330439803133332211457181588248314368857789990736214267019517509007956159288873056689572095362863587048917444693031170538533749)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696978715322273223973710376501420252350519,229723651539590572028938441,296214868171344270060177610,303468423089032045108414669,217132697329763636560186624286874889942920926076380028293123095967142954059984,2476177510334213595597859080405,309513052187263525489166592,309503605760807985791781174,15543129888862357991064747785602937894021288411558521500386364851780338615389145319793,217132697329763635354615262229078451146742513532245579185662717858484084066707,5395012939919215651070867133436331013632231070091063347614,119370934098946209307646997910195548588869685627736348624104792859046765198906625400523263]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1757322413527173344119653252392509529074136659922467238538954061378296286183828566462976413461866898128913247183914944273739053104070766852930835471662213795921615368926631951559266293962275549583781135104440916554257783251377307153056319926491837275628014545532602052165870858084850126423264542986712225483219153877179532301607792471279759869627835984461685062496796255666615746437921009013247410775034150279868641922395383205152769063519203451630886844545441656254440209962458702978446177044035429589966406004472676036822348756793999326682165636016253842563603015473032200718128928935466466333449834841737681432262409062178231186609174710879858725108182290627844796315751011833487077395773807547430460143990528744755421657231565960275075629485504358231007181149748571792095359712123116269421645340312530917187682627396987551616523165465702901088753470373514051238946668588475113368162708804793925166245460339042823479139846366621850587285851523117794727259365816795345834877293259425567814013655307794298124523971997467663415950815360071386731790524562560892046204439556496014252461564835867280600194754268298449475569501790781476088173036806122868826769608173787124493693283319259048760195582355940527754958097462488121255332132776491662122265792756511260668229483849858025565027983704199038412214283611450067187840336759875802791970778277693053186557451818262376377307929101525262226473884016487054575299095907887526517888895840086272712299127404954336252918540042976946177043669599268684934786056309533531098896273613702671843879678675595193705485804913431427666416766366757232219898175011162650804897345058116906559977014085677343608182091175927643556582012613756359661798579301910360969216347704716567499873369749907392780049494605492810562457145079476640170482984394731591619472182828330975955984373245626304805642012194074920179163155595852902907641593683023718106785908681065897332848097146462231087703420746655453111220660012955247125490892494994585029724733751731570018571124236330507474003887119814578892917842590156327517642264308818911368250435213844712265727822809332564966955008023366664863160980061215334668950325374304225853824808321837641811704147583563334258920611311746957542897665144121190302768293471602985966438619848434718967255280388557410354067574706106345916333438656282714359982019768721161568454248340781789871065472776122123411810106102508824423053785766394751822696774697406719664028078666152697031326605268394093679218208219938527009536770472817111028702778932892012934508348530842538529672687340340186287755263293919752273787761510441700410061763000623857113549918054185863660691740278086152981287312136456017159374771315326569998520794574922368989018072483785023098223262946664037442701726285164304163999685843537028989529397253376065280372728528408452483888536840177951553523686467371249468753897312943645048130971299279773)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [394962075606169738156705101990298228122634067420266526350320257706,2337511298315580491887725398699,302266581576001563022150317,25151445760793682226557656587094704,12683690181528010679483489120939211711713892921075765319148272793912727015137795946003121306520262,267202714842330342729108171,310729357010754630154504911,29665265136148109249234,32912612669078014511827,2238438614045159419119593081559,121361441212643000822616836793374808590226364065125079700127505803762661528841619212520155,1852890560494388948012583024544877532288910101447623363860844909725681251611626209,127329320049560441190900785128838152134958438704389026672877025040676510030822237818243813,1361292982524630194153811987910175198169837,3235529323365742494979728195504523084780598467221565863826064550054638,3235529323365742494979728195504523084780598467222894119471364185180911,3235529323365742494979728195504523084780598467222598971566184832355056,3235529323365742518931914269435736480940717722561540715376655144504049,3235529323365742518932645020254401932399819564977898856886483110775538,3235529323365742518930452410986482401532543773157332069983215116274419,3464748108804463383354695020830676468438250298404779184122734152960756,3235529323365742509950986038960532926025505190408144374900245694171893,3235529323366625296219616838590234434140359905679121256745996894620406,3235529323366625296219616838590234434140359905680006934655312914729719,3235529323366625296219616838590234434140359905680302082560492267555576,3464748108804463383354330314498148865262268609889847789066317412092669,3464748108804463383355061065316814316721370452306205930576145378364162,2684411491134491397,28041753415712228657926,27156814204506832849671,23319386932842583444232,37782318842579989973772,37783183533708445109005,217132697329822879143329809416615726573880768453396319050594097437810721868558,217132697329822879143329809416615726573880768453396327513812848624948741065487,37782246789375407639312,37782823236932497722129,36159041238945516768018,37044484954483575245587,454574999821000794426854164,265995560072443506052451093,243023017191882102515321624,2786637968104106690309573237158820271121973176015234360963021535094829117248293657,454574999821002981101980442,2312353570588059553850206789865477048241501893862262092401843538524991555875130139,2786637968104106690308167043740517735388757299358792423664517491838123587287304988,2786637968104106690309573237158820270809730074799353231104114450667276845771049757,411052636774753270959328030,430395450176852902573919007,1830658479360824207224862289912640773671715918410444890028829566216509390257572643,295012730393408147817810724,295005055845179983930510119,222468621837166408423983912,285340734207171717782719273,2436534406887480370592205851434,309508622806799680625986347,295004169302566346658433836,2535523669077701467862737898286,3070244840157482172887079799600,309521316022434159706065713,3050500671640475441447750486834,2282710795743306607825388473520082239408067575166029054535428933145771631973124915,2297882708473485950775833807668,3367377055251668440787756960565,1778751056525423712346553383479285871452016887811941752201102575785210722722138934,3050435385071423718998961736503,1267796895158452968055236774712,1823247785649636008570184426718258311100412224140717157888279198437718030241516345,2198847497360905413836845959994,3050406367162404153156858858299,1823247785649636001982340483064636264084596005454872432199741624368191151593671484,119369962742220972454239991630723618626476047737100503655206862515874129529002853590289213,85080409585209414523171599816181041982,158196469005401442247471547499281206079,85080409565404791746280773473163496256,5575850609245694561698136528190170769770597185,748369230270485459867223744302907686009261301921925954,112546599326177628046681643148717228979767884729155,7307303946921127678039929751021711137560342171572425935685,394962075606169732675627914426339388948600313726753935348665862983,394962075606169732675627914426339388948600312693718252822421490505,3235529323365742450078743874980572274266933770049568454555650044644171,17039108837282381347396556389648739557519084364,243012685898154169305156433,285336157973496149828750164,14571528655056271051542967728163657299461062813657954662325581220340102629677264194400,870825558231905,4139818997736120915357194603362,4199240119621819168552352566115,4278468282136083506145896516452,111410465637,116242303846,104432126823,855432395443048,106578037609,890616767531883,899412860554093,31878135707108065430383,28041825482103433350000,27155408843908717103985,26270433493932590254962,217132697329811360611060744085580708941461804988794750003486749760020863175540,280504144097781209816550264,2786637968104106690308970635398209460162909217367687588202974667367071587830254458,372364058473490014717528956,459410555597559907776646014,446026555709142458228744370182539480094964005456497535,27278937091839673830449107517327323867878542626974839861835376301225986944,285340734099217268121160578,222564426959184075242292485362549383369499520220147718222772617792374478359428,1267801729533547841065360968582,2476102544535023492533533166472,14571528655056271051542967326380097396112581051682900379955058487223039404262745361290,10385831779219156290539107523152780,15334650573902816555840999462161294,18700085442395403825909276597779609508868970415982770016113922390153070701764861152144,23070971846237058140880956898025251054177483284252910515989119924055128506437274094481,1531973410291382037425378323368424432580439094671022749262214978534971200566099901307614579603,3733781919437893022165328907156,302264220284728711918209941,2476177510334213595613159967665,430396040382586855653428149,166171106605404573328627895858199415769,1897354722761518309456346837177766003425713303313119986817759091907385148354382842,15643992023567615544317,2436561006207657593516097096703]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 43081103713145973851439690531157388851101171253222394039519797019648089651587152678443168463739500928470264303854417782032949200792467607544483585769971265811653897297239093318668249336032384233749052319157079462354953278528271116294828495758813184773484116167944393846182667324917794186410231262545276229042298267192146387241442268605306489595455425392994155902772291467699202113252152162493299567787986393725135993124659030256225006079686072386658131113015808716480368521299515901410740965982631981856369916851779774863214376117716003322321343750031772775827669951932219957165397463042929638258510423298162708143867112077314897266482043224707070332872823022062581939329207683856869304206230627156252114289899920002030335941721459147235113163186391094778078220746845776265572325047976210517961524599959352996703795969181791795896616212095336940677307898607424069641958543159597749032551650297031481351010197645831652209741208084046891634605329648975932937192703830724417831075371842142565493286980212785926743375956429687128233618031030461564324401214256273160637748480252633224262674624909527616668186519765333837848585137627204200531682293757871338425384667471772643061121794013572409495050511518101289884145449955313607537320324623358429430993411536209057392851119543806979581377913053594023889288006017962393375210885288010870616912094970925341519633737411657242599198597079602198715804592247691287537975078465017149125091543365558655018380528977108135095489125725565043219557951046408428439252412585115748716539745003398340407560290528540287298402412624787389295629839252276123644079241609619223353564660489187601317207649581757359675370378404341828183910532896978660111444883441857874683073602390033163002422805598763787696514408510400796959881900688071665249126717988488940407378497635988564639549900511408661263399515448817741715718936826290239640585003928527017795890451520718648767277250091838091952062982492686934319728098583035621963216850871942143063672466533075163319189894569736132165431698133297144804871593655456155777104267148695631145777321379031666233378089583184920842155356466951465807900288719562547942263980811054113780231478089371170385220922595671090940604099526469687836845695608881250767584284562253147199220975162388450338365277071273723690118894323748808267475526034945805137774510780968855691545241905361973839361217326219404301804028483326886486904675085001599706086463148725564505111627196214596588239738411221680266909816332162361693009779248377248754764721605863982852923708236039973161158528990245377327366662693340259264433123935444807279233798447513699228758574883081371950617135227452668938769151194243146259384566986082831081265888816361467805757276660237587994082311232847546870861190354016743210995481933196007926338776432989403972201697172226476371640411235499500220400087726040408920292304186732208053087884008888071722299526337731421393402071264538125794345920764116667758811747594874769896722329975237035071439818075645551800547943507761863541207549265748470998880021556327384437874775935776656392296618581870004477026144388129162692833951066686723161970114316035395413958512713093027655853072620320009552096172139486136334443115182079913365116012919064642198161533475933203906825695579528916898697340642271999939694751806624617501372637406523670138415889571552553027911560396385871541131689857197644)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [217132697329763636559818795423321157737874551265015305846978496970416817360040,297431763182829821968076072,3235529323365742450078743874980572274429202949190170065195418621103438,8010782595355263787596119550642234944128926330857777923722007711651123413625525874893462730067287,2416744297419720045986912554332,278651220183509107400363956967263580216372755502149262975401816491014390336863,18699966838729167731292418338617944056893649822299651210753998105691506483563911368033,3235529323365742450078743874980572274429202952816947524039306145221996,278651220183509107400118727746979119120003024632316794216185236307693080989063,217132697329763632341361211996904227406840058832459107410326724680116226411920,15543159564204059826856692010614443489784775583834807556959697378404003905764020112791,217132697329763636559818795423321157803214082788117528659463323966320361131505,2282710795743306607821772617703252943831053884764108072646174859649408406586543603,65624331021129926687961937833018923004104572743716519760810661975024477106316443195752917373823897087]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1548113052397056840466298955104657966752212493425228977724592550224320875242380284822091914046261359558497447539005934187799200794790012925342253456679566691202272961412429739248068646555464023075703218161398731797481822499823313203730347543522846063697390831737050156559254570322231201530398654046411852131137995002000030273033377960097922410320220105910864486734828776454068954316935923321941393707992878105582549637313492789175399401959716424246230646574240992328343814015279312881740166135193609109772319948891440825490593411766771037874422163855855574983628213697077834792040699004079782982035523334918580413820897175808277550940415640315112925157302137288522045308206028288382945434732225327804721800717485405210948784990701189567787726335472235099496513741565525747362890526133403834957561167815802688585059058859566837490194655140483545333051142100230716891996925697411483222572017522859243332353890840606160481982305860414291080353207828974455050598709591311222711205544808287778073854180912399289490235459082398274929152484709549850807647221017747396108688342517939435941447708304694725376280305397084301726305330317670653714047285485849617882807681950945384830238054804891296912892817362414492401783854093953856492459787455848144640979934030161989945150177773562863488877118457032493624007312190445062034236614204463405834772388746047176441473080289979962449913559910559936940591485501664642924989442880271513687224197272527171655256812421153237704912243777845228310682262716118384331847294985643134075319962318793297304136014250998537451651621602562554812002600799817369602818245313610383039301366381075846954480251372585857013950085762006821998800436084013936201607310330294010560374881688970892480690438832371883628955282196944872803191958432231355835768939250067053371465813671780193289387938355975163600043698014489807634747410070161705773292047841214213704196879573265588559405043457975237079937464022598638677164842101191226914649392290609520361788484540904035340142011878523104490450457980391708909798277647925154894786532925963438938760545971020971757571570609329169695699336009011119679868948148132667483467981494396525333474176557515575819627916137055257884727658894148317126989742131115538478585102442053211973271020707357296861048505446902367016585946644192591618167892671782890413299631432093689998726164257662634467873718334721813510544427233035175237587537721471748811824320044018772774881514302253222438531013005396192304819874465191278147833084214518734797618184134710660034010716084236494668803373396244791818106197536213380109732154138472377007746125007620851043469709783429585360528729068341010103771792799452843958322274560018577619060910527458112116137828796962301802192042784844755790938166029746517491843009178502983346116268774014206025882454701373114421138565763507621058444177588385341332303038469654053)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1140481351538145740030682645361366135895017697120505478,139213472980127156596399954022987095874661098606243,394962075606169732675627914426339388968408562247887772470530068182,3235529323365742450078743874980580250446234585133033381744098497449687,6130610800633287808589010862452756550461955786911572217560,28272788565777515015782838755761676825514171552966347940606491730371333857,295009779274642124652564202,8010896676830637078911452999526939894419420548725549030505900028383138663150173947874794617622267,28272788565777515015782838755761676825514171552966347055126747395293892386,298632719882710292117212984,26505456217012162151045069823840848072124030619196669270529377949912584095,26505833661212462083640364048727672847972750019248608924955485192097550245,26505456217012162665993506762467646129732896470453257626102558279492095912,3235529323365742572801767380100441673290428252784642440315414816673711,3235529323366085857789232045712092295986802996847668286389483639590837,217132697329763636559818795423321157737874551265015298593128449391860925779934,1002341071047832489125166818800211206927538486958377157452825045567767099879777463154011721727]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 43821128245463949020906536038580970364647611038526733145206643568036405133027504675403810721069073697533413925688373150183989518482563350416052458229898573655356505001320680982578401541114778707420382668337185514690924627974783472966236486692579916519958582585710026371013670575552389032989594747490821461712288656166670966743861103336418387486670718151379134345816984343729714490365230319193900929910444378545015874526577142874701999904214342674043977268097824547562565169742109331176389726769299420152366724781091362673551334372591268729478432841841719297699703372601017611743148287448409571918634288752475994080801241756743223409849562381945119952258231916893274235365634378992403217337992519791417848717246114008712685689935815983701661410973501380920976584729025455161006645933414042953118078120623689187254442717923079244981436676987968668764111731693164149459665477365430475131425738290838977689069546655189501631734118411761714806723314467738337992057092878299720920348997737018619138518885652508153487011688552208191105833371697681707232114077684687335363673001906634130889513462260753094212960318054647343592825273519700770364589167904547043267051280888959891583376065510422180875861839438198530543215367598396733391813711666233502889107779725009710833282161822807973908712465674619384310515094504624346140314882103153676370303630471832269754933845367421255298492756844316796393736018067356735901205929125566544488918207687018318609175346567849915124373239777692184056135391180412849432298461713048081654549213585969171311736265335094709547111788574972237134217702120883988592759990679115758253451050025155989773606910398541162030631284606286058806331661855461321063753320219848515751041424713852145927806619502228783401615715325497670126016136456413556308683663009791459061163097463118097797009201089868709324375028352053331124732148925698304944088958102009002087812817463089225130743914379564683572138469460192233418607919125121300770914306789847963660784260622141496421739745830686834526269818376174980632608147558605089403544600077521544800918202572974081722200671391511741556500506187535338315389770608681952291064998080631258640739091014167075716793399359169470684560895006390078557917751091103090412751262948733016035987505303549328911311425923137783591713115534995789336575371780729584260952281200903143218541598835020054394143651873486259602863735704147415330321760754326874795836843215543061079611475398554089406257163916894477805950508488615036233285094354147698497640324642474058434822488524619760298244061569558840593895957520501232144384704911216757639653206812072043439794295876219425891464902056943900236146853487059182854349744725239941452088754623486908047800131961568275148707923814652294903782673903172287412405412000105379224697818955595991759727229622667441334990543684932482981319097991200585136)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [9087519874057114703353447971770414,811314255221706436533286180672138687107119,696981374102783328121069743014836098224210,14571624996794136126148898290128033591678175286789450898578200530919757424607879942235,33507749037381269220240975587790940,3235529323365742512938660315026658143667497504724509273515707897663845,3109912123005168592740819751298,26505456217012162151057044637640204969460651556974877029846767100647887247,217132697329763636761200999391171799716060612916600150972759617985192863388112,1815837091938447707878354123335974297667880751502398472264932987380947689438892503,730414678998536768080819000676699746796266520883155431,546563342356911933596407629610902568198310542352687381880840015154950276165595581142609421912153728668159]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 256948629158641688720014112323375810356113655380364292862888719725917110409393173478638202324211430991370498646797594179777797228290530643168403842228643379543525055688998292281491268572226122140155849381364900848638504541652777693594601165958705873920244905685123117065061486007751293831861724789961094108932699419818578880357668697737598380733180584818887774627667978545618637596377123056859620694218305458510155922646867040181030152582573678937564368358661465668405755238454838195391285943882786417945296136047084144368950524492275631670927032708589414696845065166930855161924946122721750311853672355006415099190468120374668074917443086366522287719190305468385314880139387600038409028690390191455966839277009373988263016584466260839099393551058862628041454013334535748009133987026238478400721081755226147660227011320143414133479349635140431260702169038756542582939799120333771535382373027698376441399827743934639858230381787752639746964390519734377913644229852566438995671612452263699479457665025310596463444009895655531644763058912807454950658352024243266574335373598854191258964298350719863702188858169558610004126595115693338734721738073990027346848106582109940437473035525049214536675768327570118422425304575773336310908384063031333008662960270175927007805646899821674499759487080466049873144704473716326267301054117040979062924361800159298951126322350301408812073944578571489989355309313787379940422919179082289281105808000250221730706796406104344655474466422004596181595046107025104807924275577149728396823656838508966517814530804216649589994906836377004339694558771862216197744134641133000830653122364543532347738113100965815169293332826067811656262200781337407891538264880215631055774280833189283174185706195972990013506571549281730253769611499023927517732721837627229420561327231744356454313056942717861666279020079092537244603238507299158590933030033826443363331109438782973980702682851569385151180421578781022071174598303382417883120924482024943465694518073070927747718476591078141527332087233177258800240702085911383388839594052679471445943630209153596958380140873476310622762153458163509223957363394699252699132553809034046229439989017526226088583784775546312266421465515813065797108215330776463043229219054499920255143623900230419673097539104338427114787422763726267464834999409986178039428651975342879057666923020418792966206496849468851217259693822649941874808063813766237799537326034257186632876479085569226177569554842561840456039964138016036230309055466682465250351187517708413832475886202274011597557251926840938882802843200195409213152608339114513111154271059517103269471238685661355919085897100580100856776724830477529559742613479050087279512868551758522059470759698841229214720867115471473498826991178323490369720288039913220717707928163133273142310036807407414888694333642321478)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2436495720376169118737812443835,309521316328595360207098638,33507749037381269130138197520110357,48213143994893766195755360647746507442432685821275362850427794,1043083781324706664084779293710028070515902281278573533474414667292229679799862929498487837606,48213143994893766195755360647746507440012472764610891716809639,119370751973737567121262544225522824815602970802518668263265765971299163566341594933023667,4248750463800889492696113763258,127329320049560440638518383555300862674762579616092339430714630057861790251102064423654384,1897333003351265197451777450296696189712677421907782106399787555849948700815053823]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 594119689855539827773875415899190463814411178940920303312556411049684836088008246647432163868543877284514646079632397317636536659927999632122388673118968839148354895582911662761240371362735281852640838395294618918357401170420709689433628583326953073268273289281646451459163305448021112939853225944132939755443491979717086070291194868032671037542992819460731770417715432731552649373293116294721619993672494337886648705331793920912809415044058012620491390530467871913073647922062466347513321359988893818075004479502386804379071591875072158829709362999228251328298710495063254905441401152083601703553144064339953170427266710456899277189733651758224376604521166981412810592938689390299342892182392621021926717625327457065121178734969649525178399357418663757980427468077415967720205114687186126660937753839782421169150133641679101296256920584485719054781371522035619326827834358382212078493998340609636134397824296686768799169151576656482569437987619979229543627690626510265290962897798719037451692915406193428714754812080693916400140893433867644374079451832919697124209658443379504140332601583191500365536038352467049789134996683083239068818165900651769164118526815713983715283722359696914222216969652416574982943137796181018045020999279672778044930009027522792540329010830154353253473420252628917146629718067651879365973118832116611666222950922291345242108572582080894580406095572121241267821872472204305110176929991939556369710300068800834168290903154647428727168510448245521030694277800218498742528591519317536074609037779090675642536283102075787462486671853673615559738587600879859774756534451493096337271859422995971167590480430415879080046063270623215324232651463056912298367511726358839677819520408283407924466606670743031803197744433030074469869376537353954039685506559891360906892852621435015417499394499833269690256040513512315447961351055404748052711421911623491790705300794855695026878148273619760346613564890654561307508936293310170208771642696086739856658494805312309948827894122119480577273529752923401010106797800936911708081651369307038155836360477454712535211368239823204178332502195765747300287139260963994792100727855978291589730244501486985326974080494458305937650165957487343452947691188348373550407179772989357625238674652859422516169399902440212647676546053544467800220878501654065780005800554543933057687682927002472502037208442343769728248045188928545806700966744927789188347079465582756365096433566763687698843139400083486691472375503508316314268244858398268763653505279358987188137687385887451173029244649078038515345506988080849023478529647280789470043422338898119053590188690639843556593998751391632794705967688236211848436329659601096034339452230778946622134405602287866943816035410031001777290272564314210420160651885280776568903483913770406740388519469257684234998875820731684)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [14571528655060136312586484681832558109377962306390173167538203273420912922171777406208,253892933046530587659153431943856248065,26505456217012162665993506762467646129732896450637754516799171476883166714,10618087030104005717689111415827050538953965968881645573629,287759176592580082392258046,287759174430843465161397759]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1398717754307329430577844610205308650250858001844095129168814925149800053437670795564133376713598694528432200417395767600564007938005859878692476216657003324311437759284581650922249395656187236343979664234234081824442518324460913265125926961813111898380319516096339842432169916098860186870020170120106773133749227845284638790825718073737290000956309297195561417509871474767863421369309620480468479115566837470616827062717090711187830865428855683325520253934537968878309268212567911750458652504687817150873883055116139890596537341067940912204534298715024379778406129496879646362335397015724389337465412242717284782443309396708730456078882127281179288260805231836235890991949968819160872669646052110782801279329410448487074479266765509554871579408155796517295603692654895120690759886955557850701981795585477825180084593200669916391182846750219064192471728370170719204119654295070711871458248553208834526680829594581152393694752113825353052606591511074215955122490377953604626383433118631579220646160945394160583625803858133475609849075156753245836459909436882064680544228945901578164721785690780843517665065739784190132694658687221130873628503108849771979435225197016394843882286281585676029049835453532567701468008846226370234449385968664088358483814552387388528806850219716615925467146935465214738072154712721660144788688446455976287400870676730752605993816880255812977105177957086293520189581421884603030331359586329920564225391355106912904010010943659069531308453301140292605892087462780108662803980481091775895936560935438572397890236107640804566906103627557741951072496603982565909979623541041928304951475906841488977249901631335376352941393695746631113052589367681274618097928642378699203981009664616614606142370183596864751053885366993351916070644839745441580906171843973343651983680205676566351903402825617432120995477743661116493510534394741329355846739303692512438840626386997110537781748006626185929025157403797400405452035224685573575303350851685812741166903330113531794342940902336638894918953609878320166267772184671675336828724309608875820023659027798802726657743035124200723165192118372658969761067392530837932636833372652164336966642928611913882268968352993156861599764998213155145527256274917443369931252308623279150444989988520632365708427830752117739226179612411760613069750974883067056639698442355534115568917351746551145032307889924245519540888559671530200240915651693162820309247864209227298675442151370921854448324546392292726640357596344229767016008314702129097351087060617959818313445969910553273918053341306184897203562506692282454711006980801317175139418136910346733229918217074938688452855245299795130494361609280735963471554340097452918110846831078724815165949280714620080780892825483783454994374772481480694035865146129300672900943786510704861388919794789097157719166035686776277570576458041744500208407111864723974937739011298220)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [493258264685290105437902386,190000607988787616415530364337265973620565054311128159201313409914412595229196599604205172,2436561009454392650077930542826,2436561009454392509322188576491,33588878675793662202545141379061548,37781165881482762671991,26505456217012162665993505300698383512923977230108962848227564633975609241,127329684596440767003292909112868867922229220317957309622587766328026043587081806692669355,26505456217012162665993505300698383512923977259823150568535535119078709235,119369962742220972343771590412001446756904534239383136949049528066863811460715209802307583]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 316952147336659583298636882317551550580823814664070899729788250510357733946533384740465940166610299850595336611988529310020817527801886199127273081943131533105078729083496738459313955729227394958746585717904907699989271539850309355422054063335509639270972137714150298450014699169546237904945996096288562830638893170509789307254149899156845597042722204576846082850394529836288146226111161427439619762141806903317732516905660420427016061914815807508468003248759665334983322248896705848536679731655102576450720788532561459000166940042445614696379790217484570671328090341583892285521085648251698613253621130712206616392287453733867417347029819346387273088476502432290002867187825495815625168528540278915116841332288894340946529829039670607221566889011114637604128361192606261860828096889551327268543914557129466119322861915229849614404686732155262433986908125545735587691186575926887661376433149810478316464402138846765836142328511510921740930350369232402162469518294635175385304994047856209584367266972491953596209489201494697816007267576353457669678870703413284779010134421506901735148570176519784538088652013693470109046630952340468575632106107463610351017594248358319816151777273110126920026125070418854114847949308635888585569306152982260076263660232318227510088903100138133869397199538633874310126120036992349359362543530323731232917707115678495019498035468033059191137255694282281357945194349730036887251063698652296910614801119607293749678470378452973435052035663098238303893197718019496874528881126434061895941069630992169857832206354454227315642307123337170548167557744770317366481908500687915418791521553100457785764489131769748089818631007093791423780139329509504634452302612966286229156136040201335265368837127121553159036705182371574219194641902990744376599241195236451270571589363692705448219231237547995593106357572284158177776858557585717260261420607388256028047294804117424077482362466463629845087338191073437864006292706387242523955008169244250253882031735996922823451747942075648803447060470156284051928846504665886659224227907041792986254873605399277703898380538691209448615678154026524866634422710659833334665700271383123571266888168748707482507215138825721606437281864003207614613689344458090659210095839962719330222339874412640420323085681669144348380323856349470059176957123053864910468619850899361392225155312189778769264382321639904882217545195657217804775153291062154957366150878222060627426900958315480091087025061759060743727276911812696526718646565930237528536090732650744789673904001420893157911123701302601258108893724236572714870924144900953332624477223415616207068953099775488215821129592940881973577432668806508495610070915586646383867055954598151149202076185591866670403331582463984569065779602444541451546644066296026348528419674219269350811822372650190902627561877710587378563232290850754)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3235529323365742512938660315026658143667477689221399970128905288734765,977878734784274206345575777133203738938101537931299519152828544109328129761568695704989128765,14571528655056271051549550348945659882150123142139437495201616007062444837961661864051,19960248361078190906855340584949980,309514674455893717126699234,20771663611648464424212892707150120,26505456217012162151045069823840848070794234656512056677916837428081908042,2476169044754063022817587911027,19148833116551218069452987064539511,1611739474701883421101460301639597820172685,231610683930849403009758923665368805646585426203642427147887595928550359620046,2436561009454086264556117318095,158196469005401442246895086746977786320,217132697329763636158084284358573588852382698627180606081185286822303238117870,5890242040382228738179000997131940974078772382455007787923463004865940456092027754891008043949005418343094783]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 112333380716104091643090413362520818998818145703941769505619583428090916452867378243139496760685590551581096641991414453189270877657444550215891306909432624624081715579830016944942046985605263208649484115007707706133211579443662452122782781929766899560452808611657282041125181858277024131911555386741847524312472485947312984475636864989298309701675522160730556781583967679617787853486014384793330718524679714873936656792499624498191169010625163421566346573364699056186128307401256013683530422714992141812259365039058001412048979628550313412376318882373357595986076903156834883029522904491706662414441230570085257061298620428168518398365452040559416410926440842599061448533931294660856560416463654629798274735280668245916594617349387622872780732211953201555170643840089179808534408816314565581123052270627099972965695038768347970840041577265003172631856156022529731684511666295106105879285865169427665846814392598956552745867448369271868908342898313220164081746077103572211303313518120599279570490469407677183382424573170104466642579795827212557409048542288441316600542481534640328432413779706795566167352697795296345348039570503955030966458820683057981932676332278692570204377744570034426938244375565743352287370686804328433180598172612360515133380125123749266977501598034920812889319130095048367631781492268707625959296889227662121050353726694668562532378891560028567484867315787669950959832636663003572342092736456240730521582414056738062073375447491712016830125681816356786777061497858183672499871401052088611641336743745633290433012691406216328513724761628589305418464706843173348823768645145910846994868095000707304888478474596083791932883407710924075200583101261329194777356277360690957981460210175321654016075092617661568171544624611183930079745511051652242290542765697090286301187038078055850806181298886215488649769765763709563464547117498207504108723902784837283441639876707631276685326581948743722099804366709815204603445341020659732338791203034192260122464808025959431077836033993437991931441393849186971355837871679529799740296388010015409299021796005668062245448540187501315441389026792138952337000849360805061285904819131809980135523748570128538233862624597304427694493257593669043200451937488949936356693682250137750472315860415334727343700995935603682976972735329058177403619401537909386843325270344320098882602008521794098799022925341601317227770801964911139847428464948934679852050097308460528014989912041299293216310788719082161459106387522145105203445955001028287317550536708323453543441523011526775241784628130463922767999815426311257530813086539136856131770458001232128688246591501847976528933237939697507531177404361208427664506488476758969752090255920174297599659639943959265559464921526223675259070509586372370265541344388563189099177104536854287316933972786233395200517740573671306752457581931322961649253)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [278651220183509107400584636325148268211976357474068811018747727970944689298177,295009779743183609250077442,166173459780896679909233674677873629960,14006229272341383121496802403646021176999369534,394962075606169732675627914426339388948593059138728507453335329784,2786637968104106690308970635398209460162909216701856546691839456967901780909022201,309521315283769035771763707,309503605760785995021442045,343784270379499467326416932057948965180246125512948922750626532141488810155006,2436495719490509461345953078271]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 11725554010206985835140103151458116599130281362490156988644985254174734941840140266888175347435574717636925598466343966978074233419240170797488777090874295848611775116314439007779879126116864062149009228285962742463113384960188198893290830553579229849374679052835346305952271214380598152732958934004255376869193189533814966570466239549064270521095302628886144345673442840143322363377450989836008467994679373321208717947106112874279383814585887097700780166163274819783827209525196044082006646720409224486327855887937811633106380383802734996113877227837180147744491276399294832845625162063267734759201393990059666471090243360908858679451853330602843931650861218745471787008132866999628458840968310646928685807733354794657040398220792298787701097521826617469902928290375931308352714741335687582089339583233315125294851845396523697602869985162853688039813981576085185805620273546077415092206545920167792746254209523900583131651105551801250912110260551783720561348661333318580600361929159245175425016135856936271097584801708075407292410751426956586400650001536845577834563830237850436925262283502971446703271351829546952661617982391945823346550914673032555123348036451249943283448326247944175960952112171359799713319062311178618809332319579997764041741176778383504066360199469092065944201588990290931205947038619082152454965118476969129627863891699518984241508479496112201382990316286541245164091761191616278480275142087951564936606496462265769664774841719827450812663510142328596890883701307873331953254193388286090629183626752817114738028832521788939277800131768750017098104806095331126188954823774426724378756953951793629827350792071313464980494939655230587334987226613882427958611084123924068621982399654522493608401813284681093374978653252412352558037705188539992420063430974234506186894250333414562834530267097355308634921862919146934097297211821299380993340032323239670353437625086121401853260104853551050644331209846269015127720243658506942278684358862731158805007035851252972879930746369933832638669268431781697133266691695935099006876901500226472839139315793011286336723999611909931453261860652395163631493253029691973484336003057174791325861085613362772408033187322951198881919034131532510691548784736321099223756106337333908566877947123929116760837833657726579024810864670275978659496042518645060890095559229480761759410260250350939850010996903065965389536336016038187268100223272298597638993401275902151209905425664804998267897691943228527223620762039311604216399012401088192474093274984336942695876591171074272897849550021044365656125579572182669376526140845437507278353578408895997503225606813069412894544894818707159977548740862812794157165889359444582414493990045895019853347488887353501810815390206744375793028448407756650940433689203705891824518719400728195475525284578212745470206133194776915709512085682107542185132085579291183036622215417)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [124345745148306702357054681209542192954662952045307148909918392641945628477364353002036230,26505456217012162592475627168281427204047880936995840807538155758778506321,159526183719609022944334748776437931090,1236219934611221810150358181034235354762361511324441832,609854464959148970288589100851535574293826,4995927776945348384426879021370948540248612163,14814629054277710115274484454842841022976858751529589424943672781915148246659648904608,26505456217012162592475627168102988573357352504473804044245783595331804621,19960188929072724493549920784244206,65625265527706220391705738794023863258716991089910440065379593374589025277542575940858736328324341247]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 12069309565493020673725062246194435573406338583153837894853900156122611135194417165376514421715361083646705126931483673589534295858532764590983012001224381129531804531515889041314837306564486589673780639218878700780952905595300633590640705197392590212879660716829561739185195484143587928715269819607805997697167873899996338803478913226145494696040463762715612490207891445532213249974589769187067292407274587986453357655634968290379438322577550448284761697832442098495204642932803948781125842007870103646533738458994470038974088819227577798863440648772033230680610013834781371348738772335328079120741586470055122581047735379808086680269145873307466263923925275240221924603978848191633328247993185767006145417002077256414449601649490280021580657895696870499451427199267474426290958758164502768588337106700010860019548289418349118764480000224196345472474073116609870299346505312577789176480727580680696179260568114224198588675662361865290294113858166885172514560725697696260600938045979444769072419353014258098857023138607994776440514967625240413102706731414684224085501677619518831417083688224517621302133450082474633906129181871850024175930089323890090520688521155525988379870828164860075988738157038353501073448155278443043195030185534326289992540763829997394322528891864923789877749781420216557428628067069590700318450555930140753370862274027495333472641302391424952377840806984558989789805288925516140078828103328648014776216707532766747465604036179932757066103273802967271860265561997922133553356738047795554678505687239466887285742251182116823757035298943885816211755464307320228269947233797222396289844775543488864113038950349084765055184954925586499699127860298667938873709570582934158416757847240938856387503356355321580247296711998695648315038139211270346402622783337399040384944268535238810856144756809025210265849571884282905951639810287252621217449561359662646595121232740793831292914065529682599307750099291144640162831264201108728470118726064425494014134220506056356036193046863582652222160552529692222522669159732525110667079238059186381115892076922717611424716506984150415060644494960858755908543554720355321385232680573089723681042111178787630039709009558688709150510100150525789136197880341877130490745961313361524060115238277016935619255493002235723657474244982563805147354663369343110056306032627633071693015614834273467511527040020603763254413418070786613894525298391907701439366472553239368188364696867145447992768960617844032934751703820368437510756867755132937364942059627027768433588512849518690510471119598052525171667259878240772507649721508905584177389220386701449302996726028913506225953228819227336445060872759572467686287584062622581724828891841355034293773930487447266556025531309164211583196920082237153781669155477094994418833215129012520987393693808620816157645241880073622361949391926743253802476587640986069953)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [19960307724162634261576700943752884,2436561009452933263878620208960,394962075606169739253455805303200909098347313768609192866499977100,278651220183509107400363956967263580216372755502149262975401816491014390177679,205409068165896939481210929833527234137111879368707493218657338182289265772229125135589296,2535598632219749591649122279345,1897354722761518309454940766389039386934679426013682292674660137284855907673366469,14875337457159763622937831072076469175705555261633238296494272284810376629833341788130,1043081789845999097141898513348592080976988249043366462778905136004084791534230639638049906687]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 878464893562118267314977438140083560200765775841843930940436768597125942979351292672715635093366814522534282970184923829360296568304116320106455910384716267244972258390358988071183630555738274005157249615280690407282378709691461480343621453779827990347457758342704465928932004134954569257271074618309951311641613493755176984709629259278456206643990999213925788963374478834957803144422772535642540363045752439450416604371616015901194955538478471925625643365884674641333252400862374807877423455254907711159237149652572161142340943207721654346600310091657164981361903493616480602657729247614648089455316911059226586414115548816623883715617029285729483494778006727066325168072506355988487163506388705116966866577700296086315583517094779620460382405044603184795960876914902000837314750267026102100767085586284920041720685620030164591211820151199694586034648797435004190142675787195981525084452549265140551128093999036288855120570081842245903672842122239993028068424971284994431023094553233034436234423065040972693542216030395038282358109423903128552482992885578306874490842659888123536556674951868746551916833830044695279125942010035815643689637919964840429802000348516163245344462118767943711081902391154854576637072922846608429787586819850018453238653345560221118637936838886727102070043105581707159845111596755220373436103783174286287864808933850538636269532212622391804982523054297247862348726114507958439894152171120602042587952447683309974676945281872297959184672638431689001131081594311221816459408220373494160128519736077731770437570337628164133893456973176204328058502611301377817161023319718195771962296122979473277587524919518201025696036745245981141579669601602187915567201486059978279168903281560804703952331795406022899421436847281989769597086685587662877116046394167332537950652539625239895058765147430024717424362277482540064990015619027825381283824835127614171030271786497360432508430631309657274469281560995570766511693879795400138007640509401824715005270353290190730574631123163502014030291574709583707805305656454484679378977225689049972683939268261129373119221106473358030276042139235184823968426694927577314105772987537851672810244821638917005465801223371232314201087188679831606790000955226526723298580870832690010619695547689684759890453013642273566823642003402953341850333438343292970858730929660627293835623430773535912838123930467788337206823385004429485310469615385316842321121780952433852618283133591736645888687954786603424032831086773901072119499294199272089324399671755924922952456719471892035138515132309298874536376829476005002065722400372296191565595726254180311761794133739754954059238779015679759208205413288497976700019432440438606738483679582662265365934319239924934472459049111192163452587898229063302173130853609932901860054730096661127948808308458250270920138427413461065722365581698783745025068504301314430145783786138751214270319074313719369)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [135406923749274460909166599,279555845880675640177380381376442084474255012772438304622835544645347664912426,2416739460830547430605557752039,3451268135470888063455169260831170298724126196525254668550133011898650,82967494856094449565397930636747843243666048261524813457744169,163514354573912641961539791053739876654,11463944325025804908398554343401751285510005044,297431763290788651957248341,851200342829246903194142226500054024148965594940425892540163774920977157900831220263002487386757263188331,26505456217012162494354004723718831376789110199181482407778409156411580786,33507749034961499083568468100473219,3464748108804463383355061243722775904966355584591952111763037426213257,3235529323365742450078743874980572274266894158387195997298637866459530,3235529323365742450078743874980572274266894155968311250329259234746763,3235529323365742450078743874980572274266894155968311106207473820557708,3235529323365742518932645198660363520644804697263645038073375158624653,3235529323365742506952349608519279790705184621670092747046100923244942,394962075606169739618206739321201146326316482137336364158226981263,3235529323365742450078743874980572274266814919343168674736671791440272,48213143994893766195755360647746507440012472764610891716813201,2282710795743306607823781535475823249132525613073687891937743909169973252600783250,3235529323365742471034485369475009672931426158326578384923826406220179,3235529323365742450078743874980572274266933777304156407925951337259412,3235529323365742506952349608519279790705184621670978190761638981722517,394962075606169732675627914426339388948600314612197650886724346262,289506728549507500721617975955674322238421619193815446446000019057056301375895,394962075606169732675627914426339388948600313726753935348665868696,394962075606169739618206739321201146326316482137336364158226981273,1778776386376929250680488824515880024507769845221639117839877129221743279225102746,1778751056525423710701048826158079098412342885556791844398646030116666514007318939,26505456217020197895653230636868971465523836639645696680016490626764693916,26505456217020197895710104242602510173040274910301939981235836217679864221,26505456217020197895710104242602510173040274910294685393282465916387254686,19428467673313816348621095960598332737216301207695755751980534234530069383298807685535,343784270379499467326416932057948965180246125512948922750626532141488810156448,26505456217012162666038406285018907463734490954230884541973729845483332001,284078974366508304060990966461468951227397187347997204550858463022024191828386,217132697329763636560186624286874889942912949897069316942751247486079189574051,1815837091938447707878153207040584616174994538773588639430564844361496054360629708,220755175564851009688676544177535043176681338172404915112676007495847021306359,1708133782236324435009820744693275026035387241582159015351261284044173788876064064989184838219196628183333875503128581723268066501117,279555845880675640177404901310942391292885430893726422384989903512099496059391]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8083013630116665421712100037312612486623353053065152843671290570686917076865015005456273311199681128820601873081405206113829537333336894049106440676050756644038867885065204787459754588090646806851561528970077998648077499057047674399968379426758197875358870925588259391325692423188567513128161394878529440639237934428288304802153593308707883497475893213084321742883898924341984494579413877730744213757233108046948379208705433903421019682438683347660622110705133011656445433008156855271942664712138942134520215980267561216261275788195567595398486709618083947476165442640195854406290134287399570239943435120801619903825791656397709460532853381563513745945177439005878429902303491441544162370774499410048565404654099149416879159759326237174258802174250549150377529569128375129983408768957945862246468963493718744479473872231622405346300821927954384482082305997386980812490863034747970501239850059224858463604470299418359508354093661284541261978755779406615049325649525422258578095797910501124075633211784739349574480769944043839637946887531804022899896208760006174469059280423043375753699617421256785446649041042266795716239299247944592128109777493545500684361280119789973059519487868408092350284906693536156890135838410999396347735122335147168925843497270573148944153204984663441556209977084953732206811700492221127462294940905456086370458868987718031991311817634451635228298523382997738567394838478378285509705254762199024728325691376888694156692583253318151799853850671709898148620916722454234314550254120821260972166860423372567499457924570837876293893368563914666849546981092739222040942275842246469463509791498685447927065958085295015324879580282350312488954350137030912137195083346362633232916340678890564783223850286433871176117931329891668077270063397338072520983356959206296872100811685008524878053825037882955737527044793086544821787872559141194645370623253214171417896943252412054258002931815026078893615279556126275975364448877456346178214078470489227989186955210192304371001717130868574983366777745731553679176042205320325393565063890575350741931195628197617534112519518207441469833764564818565030951937585034945703528349484003500526816010528290849248809186676597825312798348789261509163323479594603668102803699797657631941615093569620038724677529897691279005513205611423203229878119935691891772510559726940908557728018731897875448054333450503662844698654718359570311215262996803298538489446891877053255472080576818605228147622042005588166583428253135048244737446123540373699870580900731785561770060307936152957851147159067890159911578481124671137931017788845799631962176666638673302341778429601562121450336274692827947508409011903630580915895402253181830745120067991844523889476568160113792141824202166435915986533630642395015512180201048296972564750697467678283022010787156138943039793884471542135843130461958635832462406310805865606343329529562973784278117374808382604104369365545296795769387506512332125882245767783468985821449546253273798250743509372560394500646134393062275131278236465767188722095020)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [31141076592100663124521,297422906277429148981682797,3842701296540315992504983020152,2436561006207351234392226947837,48213143994893766820230675373238830392054496951677137080738558,37581195467252119832254414274301757725880522278022269086030535309802480779605074131685660256869870846870427427616,394962075606169732675627914426340443732936115682266017226837386080,2238438614044438790389770773350,26505456217012162641473576646844161787831218134022012234174070929945977738,217132697329763632341459309671548559109820327515446024775490814938186165019534,1830658479360824180892772174806213789454714008076202466874339033150046361889989573,8211178056013136696552513258647350396143975390212977952721778701230285730831263339954428070093804,19797969284450981602815568014762989,2535603468218806472501106009070,19797969246974281194762063598871535,119369962742220972564465708893787395564636739829356872906723416448951175488183003253400575]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 66984875087074635843318599928895946798079373747611815472587184646060256268547873491806247364505490060604935157834726880332121504254694630119949489443853709689034210839596461532047436388675497608354429919943524081386308629327374608848622778134808500736560967335066241633714798194123005932261568845100314883019912385171583025068901769931740945904920069819151878103860348737399686999094240864563617331938183738190800491946437560907824694825933976429268143584575812275278750668656116451001506890850036486486499063143710936405988369399484031231264679490470199001813369048221232523997429926012761072986386923133080820149711463724288469204574271048383417307833726793534013179026052872002360048181293451545215962362672315786737612272635954300648945788130758028381427368046108831376197348238178437105654831923174843657020288494647371774536740626680938661774018069171527655079467711173235761597879855063376608520039529771902059681110830095827647570436983354790576724080037718752104846040504093867026434177397035052914232546131673602029766330291758219769241430681909103472616311166215766393692437247727440374470242772143578227990172164275948031363108218374094236080603646595460905641397595964772312449859168141732048254574185640545238635043797386123496292232668102334701279240398952357568931890383180541075331193139512397050177832426245368554906990900579781700076729364646210826599661952374022018283080537145259939700146259313015025368170452443532764770519685246603333843532153842223860654022734939999075442555607871550492865782948515653174985102611475499467122196096906387267101318406042662057067650368322226408365756055350642404480516682965397028107722476022640459056859092435894627467091090221060507703507277482365724083567163536395821985776564154326983068310394656528849999469725060174093069308155971128050630669841409499041885345569686806626444742487652765357030969997833674820211555304920712317376506409695743095927946394914643981500587892811955888251440058990442813994753645709178738731859254631804841068959762233065611032063360626223620616273659787705143841334882207211069098327229805564263490193504255907544292071071257067479496459924043039244700854431378243913830965129291942477656158857260918304625344513460683907857007068813274058180128022603411613380116023759779285262470450195964578231422271334768835886999714699206752926589845726985398536779941365658541730812758691185567331755436153356986866501342542050535388088903936988139236286969140290522318643487395307733328933095919388773416705292865514519060370422354227632456193378617960054191249818117678136012778928114463593162836673011021088610024510433705426991155480240866790236863182588208787352608495733187445283287003604221778631359937656232843032639406119985714004820371218744806909752440517230895454484349957352373320428768148137653572167673142417627740108228389746023714295772390068684789)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [48213143994893766195755360647746636197868178057740985757001038,3060833635418071441072388486893854309121807780371423647016882973793188648164713815,309503606373389903754650992,26505456217012162715093235946697034939220029382525170058453940941114762612,26505456217012162690513433954552605246657529664515118711802883432673764753,232515309628015935786481052058557094967572173325628857017958565715514105816497,2290121489454494844333300485582767760648447835231125170304378331987030305024173519,26505456217012162641527457097224446797530381959433310743668211423390918107,217132697329763636359392928541924437427985697930898212822683450678425141831161,977878734784489135460450331390593112680020433420106595689153876110964290709236444693059626495]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 9698175603213799741041217778919208895001196178759960433310692423830143262307544474999703723071772483156885760062555767827914779700694636978536952263903430016085432104274786136512303601577708775762000666404835373566678042111868906274575063427456700141656689808755876835940265087664388030928730782896261584512821267736570715046716717001532190209843309051569401939856174726593747879082108617987515853177669938868434247796838238299988613559335670744753416713558759672200007879520348450716613762533278214876610848697226858657160535070273934163154922354886283008803676317497101513864605033769750651577299535487869072163939513439236841202940835494348368432819728512113888997878633899998927798598726621674539076332664059787757668273328571993125587150092002756440966803344064769396837742897520129139636785422801780288617963653753440350711291808097333109849895718886132689404332865848075558076153865031999748573419500248447260386506194360623962288404794246057972131330805360951844768871217065484510034573491549704691399492636363310463747482050810207347550377880613534943588130576890760703786287777830586872577134254831367801266310327370264450445988122225487797717414350622195068200948808911371845800119089745582347858362041075208362298354424905206631982523316152690033416800447417812393836345538895012368043520741572333784608620366594676148095537522667078489523552392562044297407512078425105361098484452698928714637457309930652953789362626898875841430791169706014454078394909171956133716748751854986133319426631298504471762959623122542212414319228535908266459909130058407740065940755513795837843879162262317002680143004703705564320824525941693627680715648355230960122118486118139328373989423358495921738180109071899126476289427830919006637234280798952934254445136771027885459786504824931816928586593145380731686005494544325103965344170848130864414884453601354394682329700621792491227434708900296585355681486752414506338977292418198260105419150736135983022766986053118442954459981967178556210518006118966060835818130169922860143707695904541353950620105481886015392618474372732984336745057077143739014612103957653976259991801334147457570716030560510250579124472749099792028090919538546799605556543570920173590256309952622063498256432337900852630110404449906957062840826729927808095316700102345846142115102989493546835324896276313404295288675629572034026788826212775796364518713725388724603846255036869626389129165939778301718167352935369048305728969816591881086018133641966180397303738551372955987796308772085080500964300250103827230576711482825049791459656206150078418928461140394262187128275884264154489876301453012503130751587611342429768495748950246841651755573696252808916824978217123261436177110756107618628208907447921724490729227617455963210933210571987702972130429756779277732655774442224175292565931184787023549422486185850180358)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [217132697329763632341581924282786982829076838256814506069932954294769798637199,48213143994893766998636636961483815524340243132864029128582833,2416744296533825889122256578226,48213143994893766686426204182055091542840187315786968044857012,48213143994893767221644088946790046939697425859347644188386998,977878734784578082785658261862984357704891892271147059904308682395667774735380902448437585637,26505456217012162641473576646844161779190424825416994704798080136456890087,14571528655059473744935543667050615075760136197024267876995138145499980136464895633133,5068864935499926451130074464274116906032731745705692030447775822702343,341070393287999868995686531644278571769656238191476074449161898473041142146836,119369962742220971791470121344253366008369491482280890889180876514277030324360621325215527,1018637358129985264106456241773446771736577954077911801177519016130061947841862644745144035128,187008351519148529503152705574306820223674308731948311352518454080828435292336283611588464,26505671901532459179861461345954680510072708412839459566787911881868634103,5983557086165211946215262735185609973311214578673704003583]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 43624884686690834721650991921424653041171232405905030073321041039478764758259310168746664172619353934213050695650969705565378868989321123841275138021393351857440278875589216962131143893372775354733787389772189611647316802468654530905786912292699400628172162726207849256298521798298288475764971084913086319928858713356206276587293213440669541231739061132051884351006842456664161702417972934119652160744575127748025578948879136001018959750072721371502650339530746746184290723568899733511608109012077670500684206727049578130527586163689703741015018774161123078950780049225003488027465495356994258321968922277944583369888158708257055313252089781587518717345914527402189116279289641317319718519280164781493014874944941075497901373125409197913124820097576457559805688846100984198610079765291729590235472291787164363353186963372324611334137487917462771475412557136666624563349646784468343400076267676124023268507496287025513818454724040782148771288909055734543346737777531180935452956859407692434206626381549732585492458768339776960013481275525601796682040169128186378668730374287324802923635678749108125799112853045362288686921832005189102335030868938662238696546008196992597981107075102352374295366857723259381521124171290189149165819375431260624508252291543216493519161710658869800925252991389478689937826030063060906827350418412424250018021429094047050669470228836900704784292721962924584891876006633812568386360957817618949744571543113446112126561738384759118898015487519648493508778699361477755232331165453875453078579503930634774839552583463324645713234262102223647087931216581632577441675020143002707236294856405125924856651428457159025956554398323050608707755500137204969079234655815746655852455321249896961334541942828944772133295918634437982939477716710144837842535897718420376642943784441530213551926052670613957164206139309267931526143774016376592071950834849764607536401272619962287721548470015828288592898434914826234092635372285355674571442673378197775005054230856546325991239310931695772950563782116315501187098462312200017765493329604072858243752509943805370523275195489977037330321905924198951059877842202170659789695829514639101972122939032182844589989021820857395051003873990816839501607107752156572010864142778644212701009066402086713886972584943702794645460412324498224979952482003646629687181496523263612053530171728742157118446062225784326779984258910193444810184275519936216992331200667139597879295516491662324485253326703397934698988091166575143915312198199699188739992698342341520151807319505430000376208817411010881969510294427041270924574335728229611539680806922680096508059878271658788376494261027018052838072797497841650031800045366008222987204031849476139634649133945887168807403613613209414388629607192280226061280948313985358174392051041973518800292834217847392188655451795678426037692326094228410262428473661040695851164993120)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [48213143994893766195755360647746507440012472890718278621522299,48213143994893766195755360647746507440013801164377976766130556,48213143994893766195755360647746507440014096312283156118956414,48213143994893767087839617755606308090483116223457475152505300,48213143994893766775629184976177584108983060406380414068779478,48213143994893766954035146564422569241268806587567306116622808,41524141561489028708516402720426305057936110265540771350676702000212535792,689908099748782545865771991012090225073823684442777560231851883240403787342895181210044328073373346851327]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 978181637417019741297889943534301055838615658455797638858495938061100514744511966464232903806424348776470010769001569073150829671662208022691878582469935743029202004812413162316533507768070957800412098355073271550015421710562126102149171818139675231202506519925510786799978287154868067487023906223833717301671968171919307072461789013041706981566621749986387726206037211662046821540538326848146223415065521766921438885970056615706680268026351792219318328684233378194760653134470258350283363386712674917635343451029946758618784250955248923849643351854671131299214071122690574869645593400160658679767060742120443795955654252702545176230758831154113826627253039812916506140314573641435556294923203670857748909893320881396778702340460682716227286217040372265998107805242721898133596705171143521244825314186224956450043888541456804869602586907080857997020872038795677228560535488303935338502766708506982640204609748571869613673010240332304507960973359942550064245921529872887344457548538193517922685660610962312678080603776194661854736028357550959002913413333170761326586790496355584705620968930515589533629878465119928771294434957895337821488593074334106229142728349942555541795305803026696463672905951650147753059611008445234570495833782442745927244894374028318902483453061862681355056873781572715737531735016057466530803877369005234020092491321874767283839089748821870187200839288417824761954397918999435996448399212489129550608302367051469170460649435469491768605657584889196915802509455452657603873676549901781156667715746206568486335496258796883904829903766839705128187309593804622446764896062589696085412758810872797092159366339930536745939864389202651002176102647805826304696193259283111667885928206021342784982160389227005975055656253420352058978408504263122723635313022706822237138582277728265138300841584836620872443992970292270442959238422628366497587304423177291987404604863052363222335627523444604077634567839086321195917356787314718092988814328284054843213426182380090615185177022362286628254485891936804053301126445285171510714046143162892949651648215594572492864536886863903139809744923150006427505895115176118734465050301360471136665492583096034022207577398119496402989058761537908512065485865576954445184764869130681443872424167227987958561615367206076000125132480629979453678360961744168527058772346873559754312225170967192402017106613733193323536503813973163717683538500996880380987244806194582718506448252566874858273418702822747979389466778504695221909874116261980310919814390934504885046904258035763772510970451276222089871014472540527258081752692435110203421419212738212953113922799976663814330125127198010851425029298682446515077233869654554080015665260080025015065775611010925285800475633887544846632959540263188896987800071336283214990899153971751868934713990892382866004635321871011734897076)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5885393554064180443817793047820618583985897554273790519847]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 40 s45 27136 (Replay.Compact.unpack 40 27136 4408498880356045286542994116508850320867080223881598128383473135296512765050789148718460346111664860088071368825374458109563377779858097563709774708505240641541135032207855637745142356511788654172459447977433002203209793728)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679842685974509425988854769499347353600 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27175
  rw [show get s46 27175 = 1766847064807309214379959326416297679842685974509425988854769499347353600 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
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
  have bit11 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 16 = true := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679842685974509425988854769499347353600 : Nat).testBit i → i=29 ∨ i=30 ∨ i=33 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=87 ∨ i=90 ∨ i=96 ∨ i=106 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679842685974509425988854769499347353600 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679842685974509425988854769499347353600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679842685974509425988854769499347353600 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=33 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=87 ∨ i.val=90 ∨ i.val=96 ∨ i.val=106 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
