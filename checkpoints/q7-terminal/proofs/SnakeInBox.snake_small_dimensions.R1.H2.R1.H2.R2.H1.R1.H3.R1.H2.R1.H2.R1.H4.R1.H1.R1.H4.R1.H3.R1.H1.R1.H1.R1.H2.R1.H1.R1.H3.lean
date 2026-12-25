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
def a0 : List Nat := [5100441600,9395408897,52349276163,43759800324,52349734917,52350259206,28589718409224,46181904453641,81366276542474,151735020720139,151736094461964,81369497767949,310099059052558,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,46981419029,249064399554955874580762646,59379802542103,182526178594840,332092513292313,340888606314522,393665164447771,464033908625436,340889143185437,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,499222576205870,376077810765871,499223113076784,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,437658516033595,446454609055804,446455145926717,464047331971134,464048405712959,499232777801792,213330760208449,213330760077378,283700041322563,283700041257028,283700041125957,494840100851782,494839563849799,494839562014792,565209381769289,565209379934282,248519427657803,248519425822796,248518888951885,248517815210062,283704334782543,31947657296,33021399121,31410196562,31409672275,31408623700,33021464661,31947067478,31946543191,31945494616,33020809305,33020285018,33019236443,26577834076,26576785501,22281818206,3664450022650534889795930886239,66311589984,67385331809,65774129250,65773604963,65772556388,67385397349,66311000166,66310475879,66309427304,67384741993,67384217706,67383169131,60941766764,60940718189,56645750894,302267762492004626020765807,274910391472240,266113224183921,266113223659634,266113222611059,274909317206132,274909316681845,274909315633270,257312835670135,257312834621560,257308539654265,556419732115578,547622564827259,547622564302972,547622563254397,556418657849470,556418657325183,556418656276608,538822176313473,538822175264898,538817880297603,279308438048900,266113761120389,266113760596102,266113759547527,279307900653704,279307900129417,279307899080842,261711419117707,261711418069132,261707123101837,560817778692238,547623101763727,547623101239440,547623100190865,560817241297042,560817240772755,560817239724180,543220759761045,543220758712470,543216463745175,279309511921816,274910926442649,279308972953754,560818852565147,556420268658844,556420268134557,556420267085982,560818315169951,560818314645664,560818313597089,552017926656162,552017925607587,552013630640292,3723878398533908730531425292453,3723878398533908728332402036902,19797899945310675616858589046214826,1125520325589091331218215216968954785251485132386996410,295012731618624758158037181,2416744297419810179582448144576,372375571151522777557373125,24989077518643758166367118157287622,2416735833167915194939288621255,3367464101452977980398979584201,2525695103050705262469591109841,2436495720376259463441191571666,37635789718500081963237,33797930334414243959017,295011993694757048844161260,20528215258356764188438848204869872,560802207338742,3723878398533872701722058199288,110876004601,3535704258564855341206421967099,135204780247999487831008955497707008274907452805373,19797553283410212199752756032049411,162181556497696458340464649410822934791,191337842970888,422945496532584198998641704637643305128118937240806185403198181725,3367464101453068113964715118944,305890850151293329282339170,2476144861367694263810946142570,560802207469936,37339525026180752970106,309521760167618547120083325,302259497341767517918794111,309522645683402679970107776,309521760167585557207355778,38075268793209763008900,3495149591802810758,38960820573146229903752,38960820608330601992586,38960820608334628688268,3675280381415920014,593748628017554,46712951190,336089347386791491111817623,26861305980577678692760,31583672463447323906457,31584104822205691007386,340930363831959589640278427,27451601799733551108508,32173968282603196322205,32174472685761461817758,32174472690159508328863,33059466045735098388896,33060024498686499099041,355432160788891122726408610,355439244338615427194229155,26861594246142497984932,33945143970446965805477,33945288098829181194662,360275537912893099765469607,27451890065298370400680,34535439789602838221225,34535655966782998516138,367522894778619702247952811,367529978328344006715773356,367529978598566581964640685,35420937552734740287918,35421207775309989286319,35421207775309989155248,120960507810225,129756600832434,129757137703347,120959970415028,120959969890741,129756063437238,129756062912951,402469848453560,411265941475769,398071264547258,398071264022971,411266478346684,402469311058365,402469310534078,411265404080575,411265403556288,442057099481537,477242008506818,512426380595651,477242008441284,512426380530117,442056560644550,512430675628487,477242006475208,512426378564041,3927587530309964235,4215817906461675981,239714204815822,191337842971087,186939259064784,191337305575889,481643276636626,468448599708115,468448598135252,472846646219221,472846644646358,481642739241431,481642737668568,33060583070399651058137,37487819673483569205722,226526510551515,222127926120924,222127925072349,226525972632030,508035851194847,516831944217056,503637266764257,503637265715682,516832481087971,508035313275364,508035312226789,516831406297574,516831405248999,442483380261475680100225512,442485446314837330269508073,37488107939049464074730,35422054577399292957163,37488107939048388497900,110337102317,551988661916143,4630248007552471537,2476144861367694263810943947254,102284038648,10385831804612796554405292660101630,309521760131528180134318591]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 75312026329980255682231988500011301896322206588689055725701770793164635939620392677165879573540487226574395043265756746058011697285455640223738297681391239817280723446940697709485946448495053457303040536818164343769727385343563967439132831909866359333436346618027310609252002573569262097297463687642313473822924239631979386506532897809919227616208133804608938558198956701386555338623813960943729548345682930931486544329687905889633756810164809057156301224023775347486197015782627003871072379433276886927420528024809240027971958285002529568797110466884554412181080275285002080983092334520442513460777727089398996463725489800231455272748140923123114299606464127705825742451835987335144914807063642578670695719279866600095705421170479645732651666482762688708911896390604475119884391740162453661057561491006850284964950426005594386754792702153827708506788828021452329483547110127956070134707234089983376409528614494491762184296661053961249056587261893957285625984661486567976740518350712344260787206349993645356339569959283748315061285802141284519737939543308625415178781116951602023290054054711042940964921096165832367453978606946249665091115026465772679596128368897298767390050098803770258459152054165062883784902227018153169887527947089390480963291884998815436778733555224265750181100276447614637117223975232720354064550069876417983584992137883060438683771195505273403107686971503718571145275236578105492494707930123381134243901301042940012598294787463765738644694067755342377624141489569913225372894788181649537705071145996124158356851190288876820602786304651365440516921281013966092393578211713206627714655753473967182040111473006338445143599310090272545779459345385429967788478280409750789537128996108294934607126710611680955054873278325297079925915336190763372052344125268925281108663666540775867504481869051801062928810802105248972796376417974938632996594318253589460527710376762708109386667883436127658085564857973391267890945487533717346363067425250662913393946588180313100743992230835617401057907126123623129375037614497069174674112895859342345193780495817806863477344607894738450909779488278454671484407840495963239299883587303735957905146046882024520446533155434601423498511565835401794544975858434682203099441099182139692719450387224948165746152508364704569564243883739730968197831474017669560080137517539645740114069892889540715926774706291359891838063313527222310074599875119389397237453045643830684911649217400293388977819124053375837711895862989516761732541659342028886235108596068599466185696348043582254781660423370038754010171177498783184054479750648480772560770046251852903376324310578202671416118057425235353925367252229023137457865702085595745317889917284338930099396278735971730185876339433780563468387821341801584103736976005703816194817621220552696506444309580851219642250528999168728324694710082471812260010841493230196024934576505714085036997819886357794278598366426832997334132382192350892461487238067223633696557686684610535357411884181214938613106817119627762620064424656093209616383429932235342534258383233005579789869355538038344084715970979984970548086068631555237801216918122615896079547271228439076653291525106296765274010467219612417167533106273284388134802331485485461934692839546897051352823745294919173831184934644112579230220891210713133957011050454277571444146533640208530547392453590418185937275842340566131593758651353692151223738697820658027613308141545493902505976479374034245724624692683461770798061005857668209962349634519629891066299570211361811182708906912007504273223455104464780164465306980880353342400255903717563507682338255248066056762859158767563508931296883091748555097946238274130597408115762024557280361183188812160187219170576825300450481145929860701872047437719663955266512824565033690536442985889986545632226749819923890004366183973036877280912199936121208511243037590102295534642037649688501729069530819415629820250841654849965086231112502998191575852355273767666604827671457022833443116777677611560075266)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37783417923231691837952,424462765625858,37783417958417406104068,459429742229202728121930249,252568005337581484426898824344882745871,424462765494801,2535602258997208576270645039638,305894981898014571919807001,6277859095045790350848329217296435861810161489108626215457,114634297890,19959802656719111316161719268184626,11285538359447847526582843707624543459730559597,290177174923205966566691438,110875611759,422945496777912224470104618401754693256006867216122288998404362957,3367337155829698741366789116622,3367453216250228667713392874191,4558164018255500022,204721639496670498505683745761158370043,6130550931679190519998742130196315040893330976712008962813,111948763902,101211345663,696978715322273213097510593123601095463681,115708039939,4268572015819476077876124324612,3060342537476944929574579081989,232516745811405616544986914013964313158277846433157421397236907779699394908987,2416744297419269468320873190206,16771489008520699773934527769388038770777690948,24989741192331213057467363187364693,20528215263192024294679633137406810,33059466041336783442779,232516745811405616545477336534111279080538987164462176564513639666767847396225,376077810602897,305890849557049109738230694,4233794912984699815,166168915966490290139852170406266737581,305890847827435921559163822,27585275527173273435013798521607087,232516745811405616545477336534111279080538989273832775344287363757281981142004,757349060501693290477440050349816420354031565501535226,19797969284462346616861143570977791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4734648170670128680707905772011949135706132071217133788828403040240107528880572944008143876910288969949406034001881003204584248819877130724948227640545308093366039455975032405684614329535660515139721276441255517256233597352871336609790915346717573582530560288028714513515026182929559323859953131121133622181625032985043681156453576323650853645801354212862725174983171493773119466882197706807100914977318742642214904778698580672602213833943484711830845557672423190628094848840324400725091338658806446293328603857779683629471712221038613410482722149333466401343284168904281475890615310506743641042391561428295068460143543056843823672380370396123621992308282156381192516685462538371293471810810145008826034230791552124712298262576784547766510599705538835863153500506774641017184087623954760630677960051982926240304952752476834180135375345542110279261052751162708971156351358433164140295636316461255204170174436190522859820559652201303947734636274162252051547270431263579342690124841758520691110067624238332950448854722280293763584282399932468407790074403145869928886648258074302237367608997739126809210123751210429154498525929477001167298504782828151433605125832492370682634342566192146667640446840586349417634949942032204742731348275766039904478723965091680192299855347473120961480343982126818619588901218764646039548131145125188802437474910272148996899932539348557735564584381223238166749665997168073183590528017419164224883424799477595330447992192068935833436592921264530127267379050382430174137361009313919434256535260625620897660100778226346957484805938642975976753083625138011783785222182187626275408990972694699232879915735292416790370864661351610073541990915181491641874978780044153145227138966301805988884868938694656828313555334803317096721277233087679303451254069838804418319129462257072733067524674823092221129367524262282517635145326069959616715879017802833494855508815780893646850473211365271522189852116201341689450854354068784569484635798872348570203497553570591911199960042184315723248211877708442789720473848154693523892483693300595469119022149253376788642399404187333528738131492671422171249240171974561556707374620147545596870625422915217532615385808113399633256645120712792312822807871234008399303883278271678320431321828750950025880483929107924930560432395474015529166156066930993256201000093326360012140881646391558429253479604660188302290556475632210067684786223619102986400200906996952786188867703225476424855198177084773560416966300406635370686887572465662566616911891993237761308332095802800051550382152226261596849546169020836731475097384821461595242420576305997679001925947057376813202708443594672604917254776928442618624566886476947624482231925286751412717105962374759128626757432162318249028772611017630204653619880187104902017607036297059904065038079119639170631225007457775702376378124646068710952371077681486512524)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072978,101211870291,696978715322273232442242402471338898134103,170159358411083247937815052924868105304,302259497341747723753034841,95841588315,658863766345693713197981289656494737462367,389271950136417,382673269658733,170160413096382637824875289554914743408,297430878387738208871060594,91546621044,297430878387738208871060712,305890849106689129548911852,3367343204000643734258934486253,3367453216988530785022095529198,257530865491579326502671599,416362875799729251693460290954844481173568945671243195014531945728,33060546916242468640001,112483800322,82955900163,631625222361400860412625312357990850499845,37044485240394988852487,4110107227867452187326191244553,275159607235239617199951386381386388749,309521168916921917546140961,3367337155829698736959615800610,275159607076763946997125635692680582437,2535604669322342036312996517221,37340479534194119316839,295012141214655439283819880,93547390273066135310207827205463595834354300786113,3297006606999295426,2297839182273679111706720343491,9220600771409246614411905397070417508953457531567163446724,3410796953896581938614875757504158143707380644180604598370091357836763,28042366043830084113885,116242683358,3377240671420984715371491235296,30019174585553181907322048366581217,127827432621189487957285159143611594857548183095947880116153955484299028151796094454273535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 48640952661603697107975235751644256028439741102075116521959866508788411166943318418958403587977636962193456423203259564069164586364201785695213015048597308429639327552518752871145892252634431881595772496499410816908114651036269094505327936758346989676587370038645229875057354227187822860253536466654487311964221394064928977313145544431185420316627810973664445299732808021647760037634040934997077568503380164104739736929742932729695422542396925816271797178092616315231591743406280277119976902426395555102849437378395037342537985302187760139032844538872678286432023772436520366894368573784885708442626871105258634430933750942113151409124242175662762664529481789931644702983198015212089883999071921789589838586495831920721530687199733342194309515601716283825555407164853288674848876148197213209403998036634749627801529730235022125487942397373306283736072060581712093195040580290038181589018223949091988420074683406282736125495161166284167526551615462482095909534198956060743734828746542391543832744884122929231852930035049696004583678353456881067721932197920440475707153180989804134645195182099284357645219138243087335614331726315693854575103278614493143929841283446711020847826040679083065206143099862272069773119208570704234847939785780598671056604346183133398070004555356848057336322710804389152330132343776836770823850255192571208901558053091806263155223437702639260742227984023877753371757906232634622761291100642364172326986749912733956822330364208911187855663739811480224008828817713621434090387429939670962991048056487182115109166926122740661067847349384225582980213924367969746208130223022038516191099841793770883385632659677686608278087692361427009312201955445650716996494055567446444942804694713591210760426960607351379329769871311109576518179121387364006478403877311916684926639444850726615880639732209152329718405836782943886987474518769131438788243589750176638402382295117110935179256883622537569991886761192541175654836507139210456086379748524990651159100164779163023734682103040742449291817366190031489174737656988531710115962738785730334475648145944091883976057965415884924003765806369511735603826686650820222123345582989288859764256556229624515350639264654821716413126565325601627378779643010602222845663225551769763366576312534635862983204536946549057981410249117000945588536118439973415514721505458505929383247137517144666673952288237998254769045342085870518970454304168269379184109955655924501372193754833588495893802842521878106409183752544262416799985503298925289047382657580950554872683843851197396571121110521830051394640496890804276417815325354396426914750026139290426079855082496080380890311603640244762773452821490070997723697931502236524582238021420205125667185871916037954646607510673313980583164570360672323649521624676143827989095464308801609145273394285617284811656689568945957943088618616139383277720997201236)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113023030915,249905248999749882156587609855086532244,19797929666754312025852861617870501,4558164019866113703,11285467506272755901037916843954420189208647344,3723878398533908693135144032004,37044485240394989377294,295010370147111172987033381,295010370147111142921770790,4120019211105230444888230467383,1911609144309572045046792853328,4060590835221856577763650639784,6204272367030376189134545900243027434913473208103839111148,3370368551021416731398540963681443704417445359963990598971685899835391]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 87808533394294203051157000057330574604816265579679223701264494475979012164061586840528201296641469698562170094520845649183682237336958750080784792988919037821598272487716306391985765216229533467423585128786446836688118664764212360565436093647470187402082639603783254861570442560121898205048176926104952102682925141993249892743798837939680184089939898846360312034152199842207061108549285246558116917490384578875594107385331693835870709003784587040585974576700479791817748108951742659582980030949344820442552567425882034663309216222967589536896757936756206170745197412792483481293095991303375002138737867115468242001749971500657338232444811803201939880128070318856378544563252483104392819028892907132106450807309994030512409373998807460508833452362454381111937806063487304005104590147820436468735849671383094132578301981016794282419485540572680980862446881205609039425853508208189705466502785591100626901918202470884247551797816968546414309612587454257305594605576258412039938617178871428983082291234191801244807104291311670357210619044483473254076424891660123328308318623212447012388830556051478692083785281481581069491697140947780253238409645626028560458115783384630085601914404711197611253764862821414339499662027217512320571743802419689959579356863811068791036700158917325805914824462942728424523167192441843782031105551321560405504645313075238443162875720482708175826296906598239456158206913821102277179594225669016199006928228681838476441412445006837215940537369347920184871967119053356463283808878319752257215421705538408111886315638064984456742487883980513479870591295168121684372255768639938447785935231266709227420358134691591080936988703351248551615778933709705262863101599259814152838556175193046288342646453532045538079255980006471551247430989716919376346478607149456389892781491470504053111350793818877025783686658444444227967704052761553932751213685675204003027650545511564911871428925732400517966094777459898926679408507933481501620205891505615533282511966867483609870119318364136478855461475284173574642926856829097733104424436746790965742225964716561713989153002052740586561879179578394226212245831977958464684249298964886683251817974135381568628445820351562791255557496419977517374537095935257812706352259488406850774204661130901826575919942607646543510874615517322548963889716931156398996561075315711358634746769929237967307695924532167239029960640032482945013671723565707473241317686043950270509304196653017826255693603596847366543086156383970084909489558880295506849747124034317348597343872392193208684535096574151367187678078960469922412580536781124752008965417247368291402757507058211718660306726177382659663220072306010134575491327425351359686490226726510541150926309463643640793479777242868473521530057701778759120605930737535341108855229302787355575076)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [101211412504,302264220284781508074215542,36159041524856930900088,4558164037853321382,114096838828,4143687735260190954,34535655966782998681881,285334240503047360043424026,92450684013351282049006892003185265660871708678464,372367600248352166950607171,264782796933714012697696580,3724005351684450394136693709130,3773381483992360453135567821131,3525793483219680904740856797517,284125610047548079492995407,105504938320,128152926073697919178840403,3723878398533872699523302988117,2436545287220325404174139562326,34093060229596624230745,3723878398533872666546276145498,30506893365324092436534244784478557,33798524879930579917153,556420264434018,101210298724,2505856634630960262158622693735,309521759861241826231228776,309522350427382521453517162,4090301396164705704361229621611,110874171756,37783526084392492177774,25151356629110853625134670737611119,1029092311432568960873129787233581675452790,302264220284744117965887863,111410911608,6204260380158742260332020852749520131164700640294954899838,420059349457279,560817235499392,3837530919917459842,305892030635153148662323593,4125668937894861194,2436545287220307378778097260939,22717170371062339221214503979587980,22717497187232710561607077348383117,19797929666753426852461062468540815,2505867516881636036898039404945,11151646761348331598317585911633837668342339990,110876400023,3179184782133857213496648735129,170161711527151810058284479078405413284,33798524879938096109992,111411239337,111413270954,102822943147,309522350157115935939172783,103894129072,37634726994360536996274,678008943640637407979101644911964553470039640483634785163302803903,14274132101703157327924381157029590517823740355,1713513347334207395030744603077,106040891846,79197346247,28485069856414278293962,309522350535468912777796043,302259497341767517918271948,27599103485792448584149,305894539031988820267145691,2416692307115412004495775013341,2486010904538577139145221511653,86177913318,7058734151157772961433577119193577,10304078169458791172989369095231981,111950076398,102284433903,2080007879580807646696615268203131519113714,302259940045597693493189108,302259054493789160862652917,115708238326,696982703330798930958641621352487905663480,3333061792832952825,234558618083362594858605050,91353755061989078482786050745522991453888122591743]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3877880119014859368305209882249140102992211780610166411416264065931372344244934619329207097487570929617730279104811103151703595448890306135230269569336967622165088204945750898267213853402051161263611655171020813705869911801890383915868271325202869577263988074204119545319459394877599726071380339225507982717654486116117133924526988155452751621042079583787443094440053937793455394708067261904582046739597181806919206212205754157981231522235846552218243188682017096592659127122742131390498165396622139300715004815594527083880652484359797119615424471409031814016838279166211147583165758880287510414427728736673799720903919400897677855325380013768390625353979596219678761565622812249335242994077020924946845616861421658301289328204075979208655819938899467140679728791672385934154150050417274296270746168113821258987204226401952955156464908008072705339007260169466064735169701344008347350964458926417502035861905146841188632742513753607210250300175798173894875109691074477098944745262828610840068118365470675552887960567829147566177473669627803052676704034998364301242219534036725647655896640658498609375822576468389704370266733646846990517070175989360699636603724160491921541272857300843333914856536631768548453756014699992612720808633759683770663141298719937682518899411119431538314886137469459458492026529554230462879155136172406367247458011182215339260192870565597860618153218154587536087520386372444989125405628314999697115756641498382279159415251780898914990723987468864740298727024245184852742963322704827259105816278036424120165785740173119454255321135160045931364552302892235485063778252987345901415538943411424367574569765298691191394128867068993767289345556969659741015304700836464597696103750969134901188466915334775382288249576156563518545895788761235761774362387786462600590683120567231719966590949513981544285607482209062189188277282472107345476096606304080780415409593530209969502938451540931823318730111840624142067712374664947384508711437568838339802108796255591950514787844430324673380604488047858915158765686951542431393642882615884587850093755798351306399883056446701660398826734372029613761711105246505359804633977131864662331746569897281683597600461185052190662975055226823649614154994919213280698241484443614478280308199259584948614954257601207875435113801572630578698189995249464237699270026284281884677858182204626662394795973262814601339498583342000351778843532672204603717160631547541301287893355071811802842547048132968999062266175380885269201660274453693093929670663044694483157996474865984474000106068271625708322408683273596522219943154426427263918826026875843646647238128990768088126590929760895038456025113153362923685939815832462092976531943526118813365189642365509747706095904971569653146581435682654964600763805292724721717487523306826093509367233941781377242985278460431179178962127140057553476048349265857651216693934110163669433512899230844515768427037307542010925341169456423646169315924910736357240364946507319963805743980908813602546888914134874744758894908533316578701437821915684620081363556649)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37634654943363300268550,367532487355760606463662630,92450684013351281643338892889523291097528296970795,3763491271455589190032745699885,27009294301716199447093,27009078087144321030718,48213070411175353381164875910373229983473898253275512060156493,32322497081878637582926,20284737199339529108391023922518609,691536856232068149970167837660586129234515,3060342538362460707106332809813,113023687256,101210692185,3179184781248341435960600042074,81881700970,3441161381789244011,3235524376405918814904474321835920096185302499762744969187436513106905,115168156634,3367303305168825683815955045340,36896965337597373914077,309522350535433726526888926,3724023470665280180544914332639,30507289554499599320766981722610657,3050435380791761079496077876195,3873559716936424421,560802744474599,4486097646648433640,4486097646648499177,99600735210,3377247933536326666019334069227,664309614093431898200200762558128249773036,2505892906980521346705449622510,37339470982985224526832,4120019211105230444883934452721,4110115690790947402684741458930,305885979562621037255629814,3525793483219680904748104555511,3367337156862716405091914095608,3525928884092087371734522665977,3525934945249684307706268228602,30507289556917450959996240072023036,2535609513438380739717872163837,102286269438,301050571450086497807178751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 524265962519272731069404474269939124911551115630354503646826863961323740783045012215364823355274378688682152755435822688071884872434999465986252403184211887443027803415495697928280875932212732463414957311433091851706376630265159831734055955354749792716679093371747744889956587767355144430527447182628792342230234756936232523729580561129900636757375624984357794305381903284699772753391372558298026086730322249018944710364478624444338583717313699414877596364861686235508124461007950522065677093207083136270165173219506598923056811950188706400015963176437565612605124813492414607164291305957017695832856742191009708536469055453707601895006411815946533489678736681886339168669130496381040806182149651516687212416760314408475141229791993437837841231311859082494566554081022661938878129950386906739824569676217065652210546656294591480837577120565132105539170262733386692262105192327517460873785660739863721463040714375181926252296047352884322753258273801214498072578967941150167698584822177611376392472362247633632029914681824973012280807339221443023803092322667124212875951045232931362629341776463550890089149500199486743730935890478937607243883629212698555856579195198060195936426572284698879149226753275591981121105749333543594081088371845258451431969662964564811742181541370528093563419670664341132201245885858123003141334493571102984751692942763824283199055372158538484602051331722021035010172967350728708015780065639936000565075227455724706155974791476773893706761564289463699058944213859464449481683736504046027521992314018528067255752928489519691053747254677201967577086873299854112376283686942081224080675625249559351801629071600235999374231803406473205175458908567451998076942316945678146062903033209395215753411543532414491162763615028881965270899358283646858236717452078545545075727221323869079124252390598514795830340316515155099409185236273809594944890224307418398054947525512453105778913354477352904028221288026220698526452665868071874392480251426037330736456649245314920059722181581829643540679537466373621648809879014386195044368066539451105978247932847377853182678890124196454537493981297116568323082183584574187551388182468723658158493017076037444850323490424904162241886325530056248911572435295715322075617237927859057547465587531113813485578289600350898117140961238711514066823732180355460180806049813326967890948400424458259805656483003181048980711639140410683784882603154944818092460819157950035484074915654566684370314857896160403384732810129744865417170856829537991953659943782617747511633301741907191148568516743948483757825143740440257695762801822995176052827537563557124623941439667798803084414376108219631008228244504710468963559412937749803771617532257434799971297715110636524505724038858196048422256068192293515864900877670114063009077172782614690311543367404821763684800456640276030319520872202163219568111132945268915067587601619726004301791602801251091054866454287653)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [302266581756288516842920960,302266581756145547311455234,302259202175839138057362436,4269924863460908037,30507289556926305397151620656798727,4630256836665089032,556420263910410,25962742190879372964783418978081803,30505982130228837687531035611110412,538817878301709,116241898510,1125518863953649527792207782608148443378821927966350354,115169991717,3369075193469049894,1862074615858022669599455452199,309521907741522755330186292,2535534551182082530048075471946,3260977809441561675,301050571450086498612485208,4558164037853322378,525612465724555,14929646220678252659882457786391696,4120175154270810457555168402578,525617834433683,4558128831200369813,372358007887384040822152359,36306561434251078343851,114096774316,116242881752,613539837320410,91547016468,36749283292020107582741,36749283289817326230806,394961471729238136585018838114736339866369934053033421047689551187,309513495017344054816709976,1399409255779554689429230941960204286827870,3477168186423909755,170156843362579415745483772752447839616,3098610698277526913,24341397401552581287024190825045402,2535534551182082530048612277662,228896806798896728275976846310120810009294081396134538988579731724282523688414,225988962712649822295285877308207537632,4583658308138109691210860256113065213288438414362816505769462877003239,302264220284761710151933416,20642961848524468951934603436072309469499499765606785209925891245456580447818289126902,2535602256783815497629397982712,745366208934056399110955853380780485492875876415479295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6198925284427099027730381642046978544572719164559343907576729878461441875413518970718485212451414847019170093661037438936489292523946835740739057174435330522554649898559132163894048540793459545802880974700347305108453218561763388384735482325644982080896924653177612635756381276874923033296151741565927235733048357674085203639786774650137177343072975011456172982177790181087218958928207633855869901604046108037395350558337223057663104547442608490281242401352990839150756573229537542865272253518236212635221995254085635265423786488871040828442487877147760193178201679196103237381213036414327969912088429948827576412412237392151535245505085265179503394922369677292834137744898453709841310719358104880747441091621555338038768947856434441206198491943669709561182957033787170286734970563171807364377754534797322813526765984545304127536141205977321445127001323408443012976280680683789547876451272133296998174998905842605547116141198595829700616442058607411025262801959316995957521807291030945019891863434568883925549008008071450561451129567907386673628766337504999303622738768165117595307424903698193444149361419948920745848950704913442811769198914146928837369671958024057260520079622414548439974761918414630914511773107231543552370556712837327391561417878698713424150556495312338514720887747478861880749769550675848647806624008663039593299146288704158125418167224159120392825942068550283375060536322703809405559626018777886122587350113913335360112429906261790837088820382363480502935249572973135538407765929816768158284708435238239847920167099261619466238852982468649799092566287115425403723790025192614941030851612744373698443064732472113942501053120907595956350458308018159041458286842890785234387459640030510355125632179533420648458550465493171413598552616856544721275829490929446901355509942277805865929104264690014248010802744194839101516271407909621636495437795544154010017581634652341418270926858701680367748577308029732994169888218354155990963031171820602344310445705046426285462594847377961010067002498756176989665873968550178155072321633920513618523194193053261859488454951236736251112028568963387850132027338618918860143533053343811934100892919421039685036222645590469473910542261913052321441953944373164897696149761357915786848507937171795779717331012329042895075809187753661735509350240636707611922227839651900229254001026740498701642283644273249740871205256275211767807329061661591471901349812807134184345593324009233180778666400177665869371009001543501466694711391727039023063298697141299692474013472922517576278636181026841243303028353711849510567460257865450355734656354145817032995031978612993112095628253820804182271573189743260047258626549911333392007431461543862208302401344619299619673240777802019298693156618923782149435866751466501874752058817276365389266531208046577823513163484245698057755231222272015646940380683520303044263132746946261541798018212220232659377936945854937353708347773953816052102045087025340618294)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [23124452805992144227799110521593349,4060585991253355815747913457158,556420263910919,112484326920,231612119494076378844029899738313065382221001641874000817550266650501189082654,249904681062567996982391918669844487711,3260942620773981737,170161711735095510561006684581408710190,15361071409026122275999131041632383291257108503459440137761284350573418383917032283743,848835325664864,103778035609664949464435867131539497991435289239191,1241427178514370065958946716100742913597195,6277859094677916953152386086543173542620649591947741765401,3477185772706832157,2297839181240643429174569279262,20771693258129254581605861172223777,309522349868650262688505634,309522347941096425349848867,5841868804310112801934568667258663,870825558220584,309516889416123898327113518,125837350340331076736228427328751069406873368280406529309503028378893584929432581882159057,15361004691071704849827705490696969018696200823769023086859633323814332662746366255086,311558790735184031618279984861236685464300767982489746963895562761191051920445263857199429993069681986220644421115903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 631280446002614215407543562059965776918595529701907142612370927213630232700383098024417512598459012142494654193546754699423184198828270535620110374554901002483465866884258936449865989702658113218689391021123643529922097712917361495215955582132909771599115783495089133597257273957773354467885674752156302578942931556726442850392669057703793380489412927939444429634782299962801274851442268632496787975136495921576259806406201860761829117773774812566582131956568981685197943722225829742066802391300290102063311549766641246505356967712214605488043727382971044959577375609430583006375860574421780356447904345463154694986178976042138242196513465068740236787305464336174773595845637659757585261135651697962146698056320039823576253427983063154212515162329660504558852501416379680381661259544303988385241243347747427631462021471805576251168880881716933524651867212499245822037335686042585868484985720423549286888756344759980595036039098926368080594060389236397198348541640034008323016264550045253703469619516031291428119979372941550529432882794906483758215474916284335899394103046182718945365656270782497519738547283767753217972157895793619603069813981014092637584495327087556441566626546040621710161255170467445416170326639072784734359042962539706603205069039042944276462718516949112978286490434468846587838820799124268566879612023489547885943050910025356353763080598565504622915568264947112496228267218111506481150786186523746212792068831331546306826285366753321175649438881539019033264823535717681867849052982958202342514052860701215822492672184897044389093766303713138925737950171463507063582836631088932861219706940835513194721982215540290804573271823260874214173981953380237342855937651784018989779603608774817098415787406368105137611670583211292003670304879475435664050111152994647514342228083978359152752048390105629154482744478260031895690673373977685764089767151365296506521257089500244353303943572737553692686319224223656342570798256839573127818572075285840984531363958793569018339623029599516407739537997708251840974006029709749326012675930705584419126945160026847340128604121855258401420365024973205193959279939021506955525610267241901335795198652024334277089968046058592270720064289324265201690841398444721536327757451652928263948317427001727479673341447313660285968169929119171801593770724984812783095775040076933984108697970883401182676651082934434892911108498603108309261480121149980321507434746573514740504815510126110559122835984380216532848076347361029968485762862294524609901013377279550208484787207191267000210152176105196504688797215787921132631138429215133422954450160452637370536158041075822140504722605090240136218102303918820916383746367859522110388512593488311151565577407436218979065722167144273723500613664339808083776966821965396984917843155611378672676980521674249936112432404418871869631683564664996479970948110096872)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [217132697329763635957217031819355157663327943118107000879450828336431244681474,556420262863107,3050362845242548135563302150404,36749229174024230871302,170811071498944606255964545090828509452,309522350535433719812595991,20771713134087214172995318522618140,36306507316255201632543,302264220284781501361004832,297423793991242611088367914,133602343222582960454150847144895619375,398071260979505,769333376871172919099932834256643205613259185871102272,977878734784563274062001457234993797946831904746798302191236394353357935217639017447656956369,1897366484220541590910779420907655235958551008799515986589975853496569154551292411,170820401437080100964848232968076534268,769333371028219784737268000665492778466292929995186687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 88727207769625270171045222947112439726915172338972481503212614233045675443161793010074354241251378268748231309561047398958236232344225277302705233298973866513336174479905655132109029164822129299895945399782973678930716153615983388232626938078029683943695807082641246633174820701233358834118840595203607284476986343530481814640802662032061377625585057124922062351388029145137477934502807550174889715295967828086772077389610802532648992271572989824594249012759703224943308045620759593124527054265171033019738553386705528357870339956296821114704993225696000307304764734039762963297254596442356980802138760192625727025675418280778391638696513768017242783411051133663442269891820895665734286437933643618825887571634084057468768871357678667915021535713364868026754556121050395778267497621596987141061247556575288699034899975155876047184512893195977711777481567200326787393214124703582314820863634182791798198469664901270907663679171800282349983225305266080288347906474272603183564010956332368742211848452524400070387439815384146000977089997327666184065686332391656089302166058908683748573085644005761969764830392455356682680696623991202155580287761630389743011102949563738441638871194126750524190049506015357908628949283273506709161285048694303305672921458068299441201239401461287243833614182897664300192173658449706348315493716199229004753889201344033987595939551354648427283004223483042669130197170375853936108939508576444705683412895475367513876657885548619707382359623058436809773692622525057113792275628410161109036621836462117732763102053524742267022985612525288450605279220581681265742041484895590767887323685527201652088065859249609988368525785623336383698307614397288014993259665011046493746457862530783350228991915320628931241199467587551456878440834838318851231849811545032686413428823864774580560628431104675144937251378448827902160651523511075635214672255159150590180806022276214359345619830320872874758764357317534682072567535123458315223990740934118521267680159187931912744021498785855322805395549923168445002253948224227836121167170187649961185139894558986440386628008895546443582950147428875463266724194596378077214812500989726917884944048218402828066314419621126988309914245712817738829708504591688206513706958273346257939370073347616870622701031186217011145570110129100788291079651882278714633384583569999662750164497956988962474706272317026889707882343764383515482314569160530690029521063284288422853689060962795542484667642711608106707597192063122623827040993508016563528402113407826071145276595373989222408291002662620687553117356856635970035595028625253340810627536748646086315683977777723324554532438500449067409004058695700074729027598163220638058823026624982964402665083777949323872574332077705947586163678898629724546872952150191005011219017317167254660029910252277607049240877378263237196937147247323571208534136477475709550729958790653)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [383167002414207952024024022901933364040995227887247914,114094940743,159526508356994045400683799321101345375,3367343199720872966578720350825,15879981803174877145328848730622668100157973100,14571528655060578024347741558671631249523828258032527946154567458118100231512043725492,27586543299884011492598830340907701,4558058453864948474,25151356648453666738968737533436667,309521760131561170316043016,14571528655059694600815352366506839600773456798774614204206129648639039428411397415734,19473411068359431344913098601669433,110874043194,86177981243,295012731618481804732933041,112484983730,3733781910583041524623105074099,696978715322273208258412699375977610355636,295012731618629172310713269,11285532914929246585205200677338259655547855805,556420263912405,276875449492844469414929366,4060590826956706340654743364567,14571528655056270997618137478406836227527580105818947845371080809405972877722964370421,36601601184860525470712,228897911725364099216751485238181404744132090226752146700200886793078385419263]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 388458543245610135359646038563619235604373691944422971460282296610019977803885093441992460728078683320918087815020308713194568125545828713569826689824296559436059123856506279201507568631443439666469366182447797926293253574230873873117245581959291593093218704776801299334926332861103179524253391393616405440588804552073652897136453525842853881017515679032911039102624736318389711523658044635012341601430341151390115794471787520051224755677328803072044509000770705581416523532728892338589274762270467275871826637416790875006883190135592366350348107233381983739821636750891984600645192929528638845041631260731456544744214619087924995797648680870587128905180714646308820454430354006319372811041217490335764767504626648507401861321558653816791108710293100125092599476113026296540532712058702718769964518263328781503352695140009107156689374071713501785598889876218430769979582445812412695269227379500064268141331120977639202952932454391072220046684305005553947976836030039747728102595871151037199944373613335156224869954416539863520834377539870508615402582534687116895794806159884972063422583154704593836567002724530233630204972043675579841557175731250109424058820868793201598662253902898351877664945851937292990383481220478785676632238719675895254537573801594114947074415180286389069325850899683477795392975494747202071601225076962996601301179048385574896509164420292950858242873881184412900524389564195075676534662977280644381391686800012846514040083160436069804039309000208908980808309777681647659511815131017131089275552002779980085238456204179636994143905185170556061078361610265882246184085084899030904907977739986935859819649830998128377057360550940740334224308077650493587215318165310598389992215471493360325205575843822554282381443030754199778946790996197012365172669011064023866681753409396809044954760141110759347792826921965634527178638350257573814534863229055580846093750951277176247616592704563186213707033908918612219447823649155577708857605194097925589808900762426648975856275568322476735191055152448219093506080613099205033581123087658187236095992337002153069392813432618348946167771434922314503447015649947502115208690813416756484870435998984310202592399975649303049583298008594804111200597555283099020011285404194526388029970245262696838740067908575182753337360200877525575160630942182558070315699097439512697240681127135897470536845723038655734482127550246429901677913135806118126304291466085711201661523664390582507477621180871846280442476853441720155573834926440887386687748634150141878274472026647330816271604524005105509232301526133805067710308655464624541278817484691215307924871631537640088187966779962621086000332765662348961764953950888898121383396229625807069691954392314761084300460598533114186904797489734538365288729445593387289946858968333175012849494002950388814431359361904893849516624755119385129915434217545360648289145111709181)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [279289906678977981116523550,4486097662754628639,308312833230977064569087008,308312833230972658197931041,2525698729828128015974826484770,302266581756268709793834072,302266286428096384206185561,93547211899800231961187169478857418157346771313778,36305462417371856413985,26505456217012162592433719704511127644449049388659466507259733094107882815,508510929087963616202719597086617501341818918928500273802388055391,2416681425749801515345052083564,2069045076066631457016824010853710035854709,3773381488715285452732582471033,2069087616879955783038728306013241714058621,103778035282952666284568485669813515413290190513537,398071261111682,15118215565417103969036444005444215200290551727586828717335892971992758209022299121045,1845479866783200653902368602830376057631339049423870583523234568038759090161362346,547623098328492,225983445263407498683773650202392143292,46773628223384839725490372703166203743443511190974,420058275718591,420058275816896,90985301768647535284892867667563469383886619420121,85080733776917884225861687108801275365,6824839346996918887224108538233870501215086055,46937469855620196183318832122651077276382087072226585660038812189575489023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 429278994723467938278293689023647673355309319337859666492565304804770668169400318913152868452432984507896740334170877766181775623907061569029842700755088511304445045617875823642857489906216042863983971063038342874314893951446692929634387528787192375305028846727395623638926219901591949890826896510696871849972484720022064891980316976880836013972571332213428881048388415618051063657462591130895130371953133588579953615527264220871830872979765686517644371545620310817300226307142865275274085686367190256066219281688712773584089040973132390658873580502316667484548332309791690099262985312353800209560982104609065977894822460403129423186468011636227652828591675297310088060677052978770519717488504685911768656116406866714937670109637822280711885787821606168647157112047492890854326091973016838568691655678743073335467919528359464482624672531187221272213426414487459450580925967731686247764602943539291858605231513909206628210331212354725671506049354912299314886344371805669363568628907075668605757045171333997723811717122508298045942897177477327570091675895934478911989626154425495655867131199899465536477486304653764734923025148335844989130649784695085496442411565457241284260916078519725785765792419288979533444645576259118512471072548137652286401912763883997796987798238912309682452295303343063749997973832278590956233733850416911682293179675683527590824141558085297836153145850540769989007933390226366639705894422678074453648377561352308157811845388643474432867947179811530802115247767343820743940320776941724869817217960655662025946811433501584594650073891480252011710251696685162988166755527507801305269214110153453100449952004801499090975959525629088331121315094613164996380903814444132482540062008286742930718657212791158280780561955193124516992734142225692050211985615168706397211211216028637637001971759317038663112510726414906558491249352301524802471546140475903514084935073678100809802337509938949931767262104108765415777590295976244518254022257120524274404340481402736807601322861737415219883670389762032334012415174327148088403890844258290580865525309548654666108795591351143242761906988007310511616108591236225935446023179005962028435017429913733120391345524017464359448327736141721793226844965313378511510371395447554144587671672137897954202614669618627277057305911250321436214102280305028400911595607657158585674955945986888902278041875518651577701566596250546578080914488937416420085856211134108186518349874797558679032182056496692118290479274442818509219641677349854150510573804885181336219624598195395034695233428902932096140090925775543598950817947170177968172682560668169488445717637125863346253762613973515262078000358566327060869486537759703358501764874038747609082131850351241150478695871835922467032467214550600947290840011338210711875478782862838704838453514757035344599685425649726719657577686188923320821289161738702761566945616)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [26505456217012162494354005089094240709514839651039678755660429274357343889,10385792149421420763507960182351510,3098698659208013473,4107661106390148770,424462761404090,4558164052885710530,162184964378319173952458463128876820165,2505867513192053008590448142028,305894539626554149828208335,19797969280833650696543419292231400,2337458098938941842639884265193,2535609513881102505116381751025,309522350427380325113800435,112547045106935424120458296917049198315962108618517,3060334074553449714211733907222,80427868042682279378929997840485328666,2193794235318894378289658209362915521500140265449455637842088622459687026226538273,57997752392816078759715,3621327334833530661,27585225986602554223032425165498150,25477212286176588612781986572216106,116242753323,309522350427345136446744365,29045579300823467150449069700458286,1393955435828610857809000506719036569823023,79795893108940175497635635,1838069172740068074059583638617876205345835321887007897784747824999304999832168395,295011993694757048844167117,538822172092366,8113419456593764877274853830436817,28042438110221288941523,264782796933714012695504852,28485141940380487198680,295012731618618168333969369,58588048203174784411611,229723652998956975299307485,2535609512847130060672430942178,862029465200611,681300758774766678222880344337760934195752504110207368367325194239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 177730406144922958557251366823039273685352791004411350382910155235200583304475008794858689361500989181115692775808967020276670376961193879702131129783981357264505180786341816447164199608373342589894762008239205361378876130871210326289155296001984462640604004858048003647788064418822118759817358896179692724928151009361351720932063496714492811840717621621298279521717443782530349385043134346421112818634939509293295637595153981732773175211781622746951815682718760010734891755021976959132473027246746263672844055049053949052702174121297692888586711651800008539394254605704425542739444293730778749192095345098301011120036949519117058136461778344464137900284836141599836425845030303780775267792493485697729804124300518640537555754626075427938499583087695004717440749198848418961676023205041964171839132926787563283394324049883012611116764405556058395327521065840963312831933270879484629024338081712687674334721748694863306981390900192962276980515141755275060615010303198000940699962146144595811537186415151186467057303662093481002810385121454741286793084049608900097888634744381054284473281652996885925794513579748328213563979115736765637868885712984442650376672096312510606305051626646203104741293941296927122190662744836863164884908087097156315293777482222468732469919989678053014310968059759897841275350748591273144694527977612909124307449687735417178083755372272808227971751441649119369766020188603661903262017944119183693820030833785613753782964663225061389481787595573765608103599890651698313824080640921038989403089033975837161648890780149387260784704518070723955889070546481001644821988418102029969348839427309039306381743640838160702001352570588929282082184489004847902606923778859365585574982355970606611469666586680958458228118019990241228293808598421902022746348604247047097404606930940896908217719990168867008032407642091948608781624946061398746896202654691457113870195411054030343067756402601174515802405422579663389835534674485532934188515367720062641802887713195735378467954300701066104903583636911614779445484753782456507434056366634157771523832685412262974777210833925242949078306451858153248271195905628277626315911776420114508816141705449580282910649871280201357438266387502235889730741496673846718216931644853554189671492474382404922285539218820012364484496279421437146261825389892617708820421219313135734767763447046470044431819354824798933342980737480956146785587488445103165472800571233848742063496397051505550826306076668713663525038188958507860808484174596399278266378932411649785555378759097502417269344890236707700823224283433535381406681393323737616220654012755542460269730293723462595715841511729520316311658691247235718440859801308495886549098302731537272254310371555474059878317120977568354325519352171509052586821506465123423602453216378340968508470653007087690413406386477294710942936366621800962412759531132050653889658665326903272407483615813611875766533050445678872522609936440413)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [227293698547961409457301564,24989840239634091834669517110913088,2535609505025602478228135159898,3723869935315031414004725885020,224373678312996591071285132729245899446997139616224639492453428221272515717364,282916241343917505790716149,3733767402735228284338795325686,420060960073975,4558164052885711096,264782796933714012693473529,3369068582705441019,10054110690214818373734791190787273183625717249017768388870,1393964741722655566853817956724445484689671,101210368265,696978715322273226391857163640258417699084,20771406056040140319321290149996815,3723878398533908723922275445008,1393964742534417457558871813326037928651029,83493169431,20771406056040140319319091126741275,670714441967900,658865096222746400382963514737704817699102,2416732202847744537838707058976,4090355797825615492788354885922,295012731618618159744035107,111409932580,389273023883557,2535534551182082501458357332262,4161697735454435623,309522350535418326652201257,224373678312996591071726518385971216472880288316285143772552224731360473622847,112486951232,2416744297419774144177620953447,33798272643169490905448,3733781919438559667069225150825,696981374102832885620882680437318565538157,9318494858147334511624454126117834329485202790452313074078,204716771243065565530794877637966473633,229802316445327767260332179862543930171167464338900052937611686897077283695052,37634835091749662829007,115708176848,3369068596664084946,224373678312996591071285132729245899446997139616224646748074417276300687026649,2525699947904505646831986747866,9220199642193337467432902521703137416487958346230148147682,297430878405752606573144547,658865096222726593342039800743729032374758,2535609512847130051867207084521,1889949455589657499590017599720266738048329776377168891902185293239986761045912063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1425059683401255668193418327804625562262477814595957660070468908433512856120318663303044408640003292859386109383218899213718067056427901365368134245644964170079383759458308947731445788605564863055285452934267386965091493100343198240526782638660935081398442385713236403165129106424075023645925356391612609990496197470434661533377887470661311769257359475705274035382498705620070114620583433246560293481483994551340145551005099600171088467380603772643657184018565495835274565921602264438317681251751687981371924017177050555611028231100568684168356129706965230249600121099308066274074214436270560932239079567938832259685804167133614955725902356340259515934264870726694624439560115428684274777894154954062688788850736136791139162525513093339915758114885196366154950538639428300762305862409506509868403877606263642401739498469435564083616255930789653225836883646198589196166551336026357356661343775233187621817681596853641494246873488302776728594095769335119208418247132475908279722863210676673114079054811146691434522699300986675223001060239421870745227749982887682174918032916923019612208506957563183412140675403362013093682222568224461640435619062356765354415768465748134662458156287431952147380768264729128757360052912629256159726569617063467045556641511209604139666973504260112380630323158096599689145169152508731427680215875646590072117552783288128524404056447814271081590329317161123589647825975321097237037017314907048432367356564471350867929402769014903403490843238995693770859350086365588007692596340476181779042163237198729543899292034921224704297233797790630262571712771969094171489328597375273104760051003231467698548712490317444913693544368398530972721335485170284729185391046344764148443436447431555743436807311922421964561160475557043102934789184596674162515720748537613747272399134848015531495236822704391431446034676182621328573012858723107786019372375702778066008447633103403953748039201370243332227880875974634810359019898963252619050417028776827324785631404119237924356909341031852138762956538383133899732438107341683744278545457239900668721580716085895300839941852186335963218786473195431456314490191459288735012793604404528247983889224244897327090552428321829525327605329792038325116632517510775702127006858848092818158267628976294566031828566379584539961203654216415460790508148493410875327541940682428537999451490757347263177609045242945927742649162349107452273356475460152642668312317678599730254327535699292695008587783789378700606342990913334480049067425296538575458460181693755830840274061170848586564329309442186084451142627991327808380797207048895523155996934703734913128740056831416399235177055442559896096027969506148147305993559587388736109034277371924876274926174355934260194024674335102147191214270445077284026552265319371401363534369829092630663627586180675444957379236129076805442712587513190376147595205347572931401663602940585928530287937310441471579270415037742188074076)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [224373678313055829839004846616956504235031476373260621882988651923861777656335,31436801094388406168080,28485069869609223137809,3477185776999672338,3733767402735228284338795850259,309522645611279106643569173,27389365028441966683506485928863024834838518019558671813043631374667065917,83086567294393786450803829394547681859,525611391986244,309522645611279106643831367,309522645737445869861218891,295005647204097173703240268,2535607095438122463237994523221,309513052259448690256653016,757359291949905724411261166219727191412641937517128417,280497946928769688545798882,125837836274357205027927352491483264558879775571698982353206146662294579373092386389273333,28042438072833595484927,27451980106500565478145,35126762484450406378243,280497946928769681029606150,393668919438087,309522645683396065987635977,757342849922610499171066440953839662458341765865745169,4558137662458637074,80425920792703791749186790071731006231,2756530658900355866,2535607094700252676099551636256,921985396192463806251533267818976231068437240087489332,6277865082452622803103947752397358249668640118053339376455,37340191385194177604424,11419370059877689411143608228974113613646113612,421299992220602992512157717303072664634399343217544642624266775379,20771663547568311732479262788135782,4558164037853326195,112484789109,309513494981306463583972288,83492645825,642511599809138600658772494793726065519555,327633950487478956175993796,123317222723173012349070277,4090360634119189770460926127047,228896806839349812514788778913983033857378650416268818550227584025791006944243,37783489919224890141686,9879970900708197123261220500567924209779120871966226710272283304944000877219335894441953596255231]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 45298653515809508106608444192557254358014466253311489135854900172913406668790983416033452628581467044151132163373007300431510604858742204408065637108601157664315948944287359443482141050879619632848422041209561488685346930495775853610047171431998265200968103690900704697393329661528005246427406782957314129735352417331597632324521979479593984543716133704355362483899627745542912779688801344989154222390230709672379399345892246761861028749707230454946350698503553983169084079367665788582147484203347787547991809919452958055099540929688322033409583007619841829384737304197248020110307915688240235556578711895299472872934582115774873145169526506961134464224519996461730741528241836416470577456206224589948089280431400818730284443946995062891867135502960304452614382731057721270612487931552237964509331700852382566409700149883765632093198342319256281022744698327978984585409889412277772053305941932317309812206448654887201377902827893078602812336394374334171201609739729221346947082036525126447820821325525560692791467943287263785366532289560835219694421870078956222563296844241235967180400687342919636682745449155793455977515816170984383746195770171386442116592991961153921695034931031006020278582014582590942036612711144030095229654059234461921475534275327574088347649678402995337659475366397884166339591703398498592562431710333348957694330202828421887616669924308579895570739499677286015814183622005825868066429629481426484146591755350994570498762029429407588586297810910684947867881308404497962615661931919574053694545766868834715975043730963719026716656355865786496408743547455802550283415979730209979712194205252062546690220331177135295920767949110922187018144766004955358525291638761646225471232213223178952848330325447528864592116975645603799188784531619736472294543795000774552763894057091516225338056326172544031999472933622939203678245663007368572611515991005840011527543553944563082307150886441970259164152177637769441816617876324558524227316433531155801630374366045765742134158670226317914270855742600454501398575023883225015396820143702039365221454159111304425192518009457817905659101873250157843412160159026793250195497584854788591898128017667892661507113654236525773870812983805880834008571434830644606626277911660704597083139688606601430950647160191054250951079532575308896899845399260843895073797312506988922954776789976109953755975312360661367730871864687022386528014475472721819961846050389368852174932705814980774885523408853802881700037964696786432664673513167764603058501070799197398707105133211513996834183487861610678471826034960912055299830708985740404141697482591580623580337220376958268100198143129951256132009216982082884236173578346570763184576296289639274446192685080603524469906085116035655709073804775932083090578473143408328150357557645928659452552593997399320480671929805811803849969515496066071656959862658116750814685970306533583996395449312163021720493339605126787638462533255942052512448)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30019174585553181871258062949002278,93547390294838889475476933378521460007289694825523,3367459260879326734260854467636,20771693258129254581605860367641780,3724005335744968292979558853818,228896806839349813519223211119351204300269304367896499988046660827602479918312,309522645683396070820261098,297430878405752597983210731,2436553755013400604274502839533,27941504741131568910496673458877071197576651028684404739952924248100482289,3332778084201671924,309513495017344050518043897,29045609021056702000208238735568127,5397422868256738511929983410149545717218880826,766340952314003715326676479235416849947726372592790850,1889955794264698777642919237406989163348927026355027562095371060825142305957522765,3050387024349290319090062863694,309513052259431098070609231,642510937061181814068339217625901857287508,83493563733,642530209001119204771914347996292895092055,4485992062123257200,24339961183164980600140794237693297,1875131692633852561332322838252686059688411331315640099121793239379982822620966339,170159115022168004117679893565305269703,4152248147607271204684199030585967465582270191989934201681154067574222,3525793483219680904741930708431,1043088257840999931182447303313324994639518688080262936266589694143760362126552329365247405542,1677079670756774241360132660506202139962857,421299992147031231369859315381658287224957460190160099751207284209,104449767087394068313335317389657230257930609486789567101721590848512300647932597130459005178794978815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 129024242020968355280113461585110315570807582637136485197789895319251390672065927795180985144945123490788472748380504547006699327632541361237761684184316751561614714501602527982525557473278478050386808627434165214824292656639052591572117099989267413595699233739169888022263069497038191108802087218015368348692878824200822274180857689989413982282777384122972530120564639233954826910718086200885393853964714540060308381188520672197945838023277016800750804180474661400713942068268339058042515046949328542032019890579152916094493180424463389871419755062543417069015960770374044387941332085461622191684414022601706303270670470597310618620783540371158179185472094756576529324374320921622941597990423687873252798304316127050178073276640195596835334343575941419004994407931741641836297546072426783485599185001594889018851821047841796216929988923679069842909970717305268414380825190471777139242789338335689905011540326793715955952685739211427467317430519132996653350291970883418669898944154015636787885378486613560633404776912449640403745862777525809017222813890219816159855133176475024571734607150628792835032153708777831998787876251140795092878613468297245534786236483403383600685563275500236651216807572658637622644611571310914597381722026107033950251259196602607473594745434280762743567290267160563144809135045078759468002945948200409278097065805067602053686969274238355915393836115218447895939474315031195183692679613954691456983882346115787229651299942801615153093876569712669287755671099602423703257585963270532984805153236551416440498972536478220558508683594030068741194686469360977724426000429387714956448086168131521814176747149182507299025289260799368743296965815592728116384011875540424675882036789972880779842969231507183355389398643080554361934495969329369953582679271709356178486353090024832915694728708293065641406737201970852050677589840785624606330715735466895432158823332353456391975801264292046588327137653353465353360497790992720007095904546885487192527042804579480931619565847274524785935629118579527501054411510157572826244284746167062321559210977726003682885870029719342841327326685349916553702848933253176585672979669529758851165530002326962882317839636747028613010887609444827492586871545049007275040827852591114399776675154539819161950393552373794589829675087238833540784035946404939861123414495406390933830065603194726575324247205820677450143996168362562219799639717619577575439284312630759302611667033384724354663023128167929357715134855568168771195144237089399694887002272646258589186613631296453826413601487705348922658778953036109322569051497139995242725686715134450789995411280014594712929474440025672081434870695668198310524901155626247853778179391031439741071338997561637493892776406653970836885661055505108279256242438099882545597326504669548826291209212312636441981303634160972393886795003121552348354341967960476905559815935575120634446236)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [228897911698468330240762065202507183560876611773556971423289816000030233767461,4485992089235238438,27747505066844438047993996780547624,112487018025,11285538359447847526541731522840334109850775082,11285538359447847526541736097686973556850994731,696978715322273208257969869420820796485165,5527208694936770469071560785223541972266471511662215012645899076382379,13751394422475642929623392741618983019491850363338483687724885560364635320528331231841086945898202,3763492480381408776064148614876,2476106173970254769057214934752,36896965337597374443234,25962752021863695313050303571734244,30019174585550968207919423057211110,696976717179873870962226688604103273819880,30019174585551263409874401182166761,309521907741557939702279914,279289906697023172663095019,19960188889175517412317796097076974,114634501871,110339469097,102285618990,2436545286334863663240039083883,166173459780891847896168860593630818157,552013627993966,93181881091957907836548401858182792016517165887352,551983294263162,25151356629111296455087628258946941,745383382024293598995964759519422483211782113612181379,308312390509119294735069063,30830500685095894941917244101144456,552013627993993,3367337156567640561909209116555,3377253979198442429287202729870,149815024942447958169055302885316123733326477340575,4634649685141032559941925104770908551108699154913858367412,3945494161643089845,409778847843355559062101669877409330260431460592882670164658532295,1388518229604536188026694657193358848569292,90989182283455599148878410861971529284979394424806,51227280888302161415502913849980709127313001057273427014070250,1018641836589154937334845904259764000063505582003030884997034724544299594343066933960027058175]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 560265739071676768787290551727383547983167943175917366560055695233922649959307862373980145788088153730728671289564006091558911085800248094333742065377246089054456342661540086542334394290505986240060972190404530424946524992272712473584130676916174843095482181154622805447403920924795173831944491013602789569527700236134163824319496668789942689560624121126018768414149151366940346665608161571607627580818298211122020073833935414101971290712244309765261152581522216414519336001220373009102325490490438182662454355226891194087612573667612569813684482878285865997056542206854656831295907917483338279233501146081177792666212979891606946621433978527332400086227180017918679777049874957980728596857193953380460781298953742632909856391755022898561593258084983673897456768593301876556059269144291088495762600301580195808757478595633205456482218146743449377158256896202274619985080737785428040340688371868951030276202910406832628906028090765973409840341423857964614279289659175673696169797233139378226238653956467432755505786224267660101877043395037943871135419236732701737128303390111809419787421956503507542923365148111351307534652761147305753846203573797601069308796939630703528666573109752411827899535182482603527182420347670817362695815601516144521830215693903369969680789548249992805525555225225848607008592979007870841443891457783399704068451966032778174214587588513787343303002946573779922227686513519832602357197187648969276961419046886102750318838469855500079558221259373217679117857873609673536682955577860507951210561780340737650236047410338199766399874833278738679030113800240428103571029663750248889514415767312685986719448095996778910801119326826975741661529040790504650277758934181941543755885825999113706506034556034779397797343730764499931182408416304347867781570184933969310995135764653438908052527711560129383210636702219146134596655695413527989318159790503161146886419872814705254981201870764366662411452886589566842748342448770658935717891699375498751534060457111163834406564995986314277920759810562158590743762675214262047606335706604676086136213706566112668312786350656883460595008840950173306895280858858103103192172524557273372449760385491705859610347968402536165308413712686231574053589054048213224902065901713101478934181264333420301073736904807178353441955104360595843966804509727452022644678895150783867675972833677507043403255824719377420112958956602189286834932815019912508999831837790315502448189337893568303286913306935454316766586267806914277688995052361827401618556127591387860354980378102059273087247011835468351361509609866548605246897196592449852879400326303494601169159381748407188137097702367755963652306196257429985111406364919834259572807893794576105416876027512543300203214489660719329871137806312746304095439376952893070854044096528295892165097693807750415044684250487724900301312015723554781503414529128724134742221446110243557101657830242074348771311813792209059320873)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [499230627409934,3945617310974357534,1845479866783200706572978645166672703707762831357117563038715011863585550318350681,19473460629487497931126910947307887,302259202175828147773616497,15118222976110815157325621724029592052962329292783046212826575462148132334003234451895,20609404308220521720150790431388090,37635916100801136439752,499230627410377,4642598962470811179402106319250195620810556778679565415094879375141533743851008324255432001409572606021611999,38032189055269594675498480641292982065349532372103431178954003003730839307855992781258862127427740883186457948671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 802640110600780166906430821777990384211152405616170331189607009360084598226630183647420773792398240342588880871955715045358035104293972354477690257552718325118493908452628385200095295973591149092910668600188022402566889208284593963047087546782128647104999182422725671628795326260198741022532297237865230654350527494872501927551814557632734281343029297888362301473670224379474741675066932114211710400693241344098637858823173039069534339334486385488156753098358365516908845461271277908900590097231608048954297178909111813127864387318853073215690581897620449187777045988716672294551658582039294258467914624289467314420060931017642134532797156743090246526954259764211155929980318101891676787650960833258595121179772981417610209953894916513043455386876047816625806913701622506519649176874860655898996983553137664451075411631470046356522150672053712933203797849976505735573055770423312422578456627840924016120382043803575563866465893027276294364770044605811958120869006905962892860605788810951639724679945912490938964437044997088548236791538169231525552235381640387007370075996067334741438467604124224021896705968662750498535152010381002790865235371647541565470136575722616419563880594009283988809665059514450648236348773985716977313650171680876530143206556326651588112640597740747167704022199947011629146214582534693001935910590518159806078453919308437930165084127696545497719192623163639756408513279937843915037727317898298473524994036656280411522403934728342907672402197801858500950979261655524008031169509939992985758556475329647273236119438746458394508934814734835134583002250471115961433187780608066220763718721526317155978255871352955833779429948226102537487357267050366814859045347663253953520226752718123521017379288500305375698190667445652109310891309572702628433721769074219646687849703990387094002587662016159723808987612160954981764525045425636020753965008288556539002773591942858406786821777072130416010582046830995998881487864774630850343383000030346197062454714541143786816221058611432736763733728320317698387280771739957587910049166357996307235443543059702620837113984530891430469561905033799579176373814550139625799746291942230458949523504952802328209450896151122803978532751868607719754118960200623372137432333263067638617982168127271967276400221358675207403273494122244040230290523352724510102030581060923726097514905278546247191629194063620421028701937769114729066713876986678591726134323357608530402771019022631250797706373408834708297666745041978339906981593408544986543461341214527243080323578372642725135999461504475790399306895473417663765506882452390926206724346981196936574265908061081715531133870217241939107094350222599925503576254664177586392726960696534502815150405505877522530038752847485123075890165753923134164051539168677651187816297435575733804966307633440055750097384971513635029648)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1845479866783200706572978645166672703306294966622765078107199438036377630799737375,628633566075210165462821740235907424727980269933561887413787111977,2476175090564203125058901193264,30830530401702795198825279295762995,35340352123782553833303917266071673527973545229579071310195840069571228212,3783433712218764044866278076981,3525799529029460675010841686591,27585315147302701476153288563503713,3801394362704343650,994192926413971462739208586108543440202765413637366485667985467810757025624809666512392467097,6228810254617955777239687126364391347258586794694396752539,125837593440739344763857737583055201483335692001651567420207608740375540606077084376150722,228897248982504774273482031663794653156580093153363587212935421177681587122902,4477446897033540132271262790010685563503539310020566576277465031168367466494029028697964129676854162141131535,25962752021863695295038100595454736,149815069396956313493182174110342238733750488347415,33264419554139962289730860951122717,691534195747310675167420721098042016543525,137386863591409895439761328741285757266673741607722,3723878398533872666537954620203,170161711636103830518822083472770478892,19148615211296058764698471191425839,37783490022612003599152,309522645683371896060457777,308313424661819876920111932,2535534551182082391479542330179,80426164181622662051524797350361871184,25071564147286255860358419297252185,20771693282295668162101327223239515,766340221563206827279083532447373255692309399188976483,38483200980066882952328030251772364721642472008199339109043235153320942211277212561647965445221800723577322779647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1445862762295171594324520445303275320110096296912868546135356937057877759302500865901899459351383043371989172286502679635510012600799771782318202712137308616155955473489879865027836351303898994489043495929485290209347651429582631275150774029116988843828307529581040805395828845487861057069431796756725393940509846540196510689217448935409069550777318650809794936120083270194409776147878965147025582987943731807690494092682317319437012378309938769641943883600806255805554557070456927517833234665211041468140214097922565419663557345246679973376530407476684071430679095393733690399259767163530149301648439663870934513577605794603146639962569081143780715117624022230697151334796566535438255374907413753756508235186783100274578179000312007967482086716917722016139509905060286038003622966502967042273471363945600665827347367517291316375265349554343729710158616210290596217078112995177225950752229657957507214721033321984673329208569894083059181046392112565063578705500001251994507291230701921205510334885081729311268794768057436648079982619102965709424030269533880775201099717823694761086331150493984791317684450265731446710955988637664056168500099129793221317726367566642442765884898040869060846303179763495351110117519991253210551493811901406336447475956487098630310261665788386817717892032984256279197420682166944788485800069027766803305704724816327444578987606381073194581361065925345292969346204449251506143912065218036050053145890222364020862660678290942145617426871745017100351552033290881801136801108187976188241783964535877823398146034175063050991067911497272802252560525780241321659659808124961086311273039811114518504186051562066393824302947357361911341481733930546075221881599643095138739280809293306547405138297591600996362487212583733573130953315050505369576199964795597187602373343088203733969407932851925508762676922738570318381679146966469558892612792701173359773720964845952596756315286178546785700716664233315948107612753500908094422801757066696536808415833906628225863674096317407379371829068200341382204222870629984092130860515179646496530383656174475338397557825343793387499623362821547975563850678976878398477461450977680398595093872584264483248811489462058435942675242469627937176039479558141443164099341916562923941582399861164221165053138518454095596980760311231861086060915966465761711501645701945421655310186027997866556294986214381173957329769290806276261715462191553613635492930690792072515816047728125179155805922581826698219166949019154072093923442378541022988183386456025009242955730523738745648340613451261884469860171633884317276814249928644993581604060297466428418651979477928006770955852822758220123168409676970972645969893116798796251649472207933910024543497661807568489116979828357608789968945534668914412714066186211987710082288697799319476506845959012967124437913708366400528342454685564909200720531152)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1017766367496549187474143863100638575840092488301720623,2535607095585696356448942535733,3437809560927852833858554262482727405295707572791900617445788307338298,170160656782407118145964350968360612925,20771663547568311732479262788465746,4486062439456847045,36749823435862002283881,309521760131561170314999193,25151445780136495340391726604137884,547623095973278,28272963879486391746241999730514215230784962400507329227456344451984569853,309522350427331935593117182,8277927641433366422516473671312461161484006602216581027228123006908212184992287968820204072252927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 872247693977415128138620898866446108405661723184953861409275417217597517744610739421677311461750506392130196835018329976914489570410473726700829687828240948078402876485973527151982827773395808591038821239716764612110575293440781850735107283711201997948832960563677562640954104200355226049970070935207463782828240727356732426009977232553627070033907757724115536785508569808093678505519842721616525735975956871720383965669521211778138922143413588585432211706706362037741582186407007578829626692076004295415969802665096036144928009339973181512382447500922110128862165276588611871414105601204560627878931185899128188533117208418686598703280877962747632678447163691762867496964967952017202816537830438175751919977990453056180123666838810481649359158416002437267560176230845019505901509189195557780966429340806277062357503657257022532460033454970169046853470647447564268183774341071661843260243601718865623249969843601311311987853642452321002741830910033347513892575128703136721593624787426222525085637803778851188789754478480671793680838197145365396284026523990584477440557535357460796746634401333840321333171487637143538710266388256609444716410239580930629680073506841115718749446010738080361759650594910862548945045818046927063247066554683967579163430335059619885970246984583212798702272705085425195197823907289658834651248427200652862146129170174641245476675170815632299162742198346564543516150687143386701533971488837110078191303448148540873777484622900255527376061038592957825034906392534447874254736318769365002486727308069859614006525183367190401864101482114893012046712104380574218685501346983632510705410620979770950091683496649750058070212936067225774757320028844618654277833815454042035377665834034666610762514121761496224368132234585500955064999651813095755352635749952981651690591410871630558282088837768619398977931216283666562562545146229388856566337601396801280466990817359894469692434325974036117294840562057763815681051798808611361444168970225432719291860132690280457029940661366897358791315020399216588377196215891633455192347524207186646753381106116352359881877874911079362322082163228154903174608044228348687965798429307281232900687122835661505698203451118217008414695256776210812413330722991194435137019934932468406887904701638525188251488695729873172082728299244712439975755209268008854262849538508863888043320417684119683741536530291995265149898847618412875416916044743855025094488554297057622012812922217507597815357830746060469250534204171983247474711497942785178873509440646399022597542032491660538738737793219565385096775340987225124544093061334961694690202611791302685982576750117441656795702647573930028435959073391433341463942989077659565590586559873419186346556058427806510692793356866438976636584346877360233982007697861432592392043020049567049887520202689074576322501161864088867945208608462865839981118986142316)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15057462663086637662702693596414693397916072282695229134308744701507197315608895993348,10385792154261699374935314304480874,370924477154327919152535599135873159076432002055764595608511177684379471132274,15543226269498135136092381630487209720131209545337900159409422745231472204875731744421,980127543970987335345176637958993129354932,15361063998336386641971000093976905488743845940646155883405946514741774805866663294683,1328608593064991703392811674775628544554718,112547045433564620571069147237368486332961070692121,279289906678977982727239450,82361705409007627393778619396148222224322682300008558826043182,15543226269498135136118710306202290008934642422810353220633049055149052035625363879859,2416744297272200191594118559701,15543226269498135136092381630487197734719739301737094971805750867504094970039375935473,4305958076245030898,153191100040483783918993852785031578362155471242975089882234042914884139765475768376670207]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 24128178848622344706017235274343957443794116751165213347620908263455152617474588461971662328102247674846720630668025555165809744779580750214783346701356931734599651150145399950722404860273629681223357395566389849580780007697391046261065505578593657048317598165522046610595361627568208006887946309171753358592372951982812852657957513129639119850030392265566579862761600665707792187177091302391392097293053492994824368595872903464744236257928580080754505568952309058948400330029139649613230921025251864813584774041796304204660183764572965354469062335142653612788314188945047589062867792263922036898003698992359492375606906799121892649336082761238361170436837714607323060092548562496507160243863179830645704051836014751734749724906180835119586210453684809833740086659224296628170241099699224443793944696520736915258110402600971753293384860861020790744754445200911084234343445594692968946965691954981320138955044476773247342255020249796994848371338381093598947729428559748943425996285614879913738227374120693921379545093526086527228418218689861333432135946169703657906706296454326854273884837474738540514385302620612669496391112090842349993715209192923224520170991486274493345549975724405690643967416723039177909740881754397908410815239020643191744776549576846621330022968595106878866010301352468294135763731735679651887293920760386653905626270678733418624369309803598613511194619817936186330746119373705580651742130206839197698215601338849428899895097050018940432802850610775069732730062195224699295005843979491697390553110660713878152630930051295963064120310193421953521177530681903885543826582259228564887336419291441359268317281426859686260491242217433704015360538225884877634870528032545458427591284885260694888086747039807069370410736983628172124996520351329239771481635172807128682047746975594902901445713722102368927356420209195040416896392771782127579795469622828688006466583008357646648143339398637032442082913184502066056044850165510842276903898405856560266490156705216314825842036347229477574093593528539626018683130578885401073515154888715545444637947611131366385241644070527283716299431422700591667803379423739447699425692251436900839389729365451135655115302545326609606161841014784384074065820463309308402543544196957451838612998456336199159794826974820529284419553801856059397427927379443869237352438928093914328568734926357280806674033955423387066477611125221364953114265624659758518192851662350481163046380580837435470425199111234425127622928694028390806038384402794074416605594889601997985318890611467527922219007404980670487072152221585893694263933063047659271904184926347315283627109427156918014718257166062848735650523501089224542813412079468177061239017562728986811165854200319257850087168255940634610448336209008617221465590890255962794169547531419879722672634871828975428)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3477185772704249995,2476109802223759500195539106032,3723869935610143290387059751258,3451289534261428153755887770026237220632526145003170903686340112464261,15361004680216196483886905432899611790642293444392774395259951886980018372736363444629,11348461992879240879054983857367867092545999364698321939226981011579418586897577722902311278131668,27941504741131569033003528911662097617008762702652790814556577501356669399,302266581756215933235706328,27941504741131569032991544597745318813398603047886372604008644226763897309,27941504741131569033087337261062535514269345366561928658248972669360716263,18821442962609490927890328350571270958467889322256400720505120911400568149732760664557,205907180952471392777923162357902701572408921103751055613615879496234229913041350693927418,842214296933230426162164151210888260819300247596509823425424753972694374941885468797083331084644575525375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 602727918119965630365129065136590089993030256484352192285104581216612052994099500221844424844225288249517907602529173990340634235921851281278957165040302707642602637907181067771443810784712456920827064280276615434869499295479070855844074287218991447604694554696644849877305214319132211615654103425368276491805516394205351055160738576502771928672917802649305463024849257451161682269386001463243485351861828305409503312057706677910982569733049650567120600241831419584845626609537134880078040969077147902029163015980794768673224376346015867617317151064143086729924382362559865209186201468708797662198856217040843951907129442059250015092257880291363724772304406453383695328767978736808517216978559722374532287291480890329828913766718720948368576635485149832663057600264833276350244854695587172914106483290621361917638733637201504502942017527119381412924508863047199013609759216744925874586579187155819878409194139470863555317670168498475162746463458932830730981154140995301230103878725298933955356824684735529102399043194628172601569362415833159032658047638963720391540906299715678043703818659766854757571026505010046841516532785904894345543242817545188792847713209103354385623176545647636215897694838879445383805324073043598143870330773779085467860656102886350387058348843371480835264701935524235357478509502712343158802428035693604816893280266521313598878855605622360438622969953686744388823340599672035886975769360831411520045558854392457053911751727563318810353524205960254571627075601143198196285318230736934682500704734866404479724995897200032328427905730036090137648505765465526011633265103221505035578879336890910456367845648699354551878683525160384008634793916116111328220933930635867069728642426437076467225131051605701688678790768799067785236754291682115757473436557287110823854559884105908767563859501028747972551969668911825672718297539150031613065590194994548502951063631241413656467784783450840550469948951065572742507636033276403869796614330786873076375751550414696256533173248755347456967497485077266053708407614841546634210369459379462375804812837667630847775339787831387624342750563893231225658365959317546930462190272001751043383014960965724077319081102677534835570668026065765651358117984575240937625661546352316270963298682159715557832730210290282862266416771283755898190004988502985564019694270703671197982502906054443984093874561980719865571094833877341220212909596704187810841896853674111144219978292500295983426481156181969708640752054027950564581612574310211370255585911101588380659089060655734601654020457399854890217169035892291470698721418072354094568144518126952189367201760903521856091386860072492186946850327616514344888789957084381564817805667629998436296514057929527883717300651352681889177266392974364618330062638705982860767746994839370196664923490055038246827880129289933)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1670525675451590083468687849433233311723264722960048103896425402749936474524857106624687290970,10480949483130250164294268155737211850542516764842234850545242415453749095034083124496328068708988,27941504782269785764079432531362911453973929160794681999900809638066436743,228896807176354084979338828045695291577665380080994153620526850171024004004561,24989077562165530448401335712135891,1875122641627953672349475760851999738435288557231044324340632850065031963962424034,345607878888910797693863985713505558142417020720801545017990354578184994536176,15361004680216196483890203673505271357501897132400531755074309914370845745297388124962,15361004680216196483890203673505271357501897132400531755074309914813567603066417363874,4143577767183825827,28908995126543311340054451055901977152545953441539201631354385796455824178712799034403395530211804600232301265109746513246316147412516971309533358598782508990381055]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1836864519918552023800137539717040960064010823457103723449299526610025487789162178416487830915158597006381054978968559695942386531778604120768019543668228036816266621408312403071505051659624418660371122845274560079335872475247522223079252256657578896792287195767174037162178537496964823563570943335657065377993480976793963951186689241830263546884268615842326309522048479662070551640961781871213227054458833728243354124778049386933721110455448714631986551578939076173961004135239118930316004857080261723555581391592968289162593254134996602448988345486242397204011560985815916740196396175478709886210931479420887967157542685035266651216817509300351618325699037503097525806279896043460643476675966850253027210046202706076211583501380430870044717980395419942030652506699016245308138363633676403534499158701870119289094659971889257238711322170675973179002269628307664425293827448815542838316767186610508135066773885443704938251372557623058130645976391238012744965019907539253779956612048155729743125563254332668776647143303095067158173570825861334127427322151492715710987719566063948812752447666848565472084303716539577842140535358525752347019380423903007854172533103736880719411449324912371382732988424788372295780274090984648602136657134750144227361113580495343677532157662542712574376771986084548888474757123030401683970100667662411770069747745872218255633699416736087388076288420882623435768691699333522916378016987721886564850886081319741997079024695201879621149432957025359985713295608611656667948346823975690314608195150713918634337656242605354756762848505890042560535005800348249381158095257481816067672760424416013504394302874713480122754226097914628767461888619384901357869742255282650030875761443346031489321691805101906603221426392843460642753617707345949422422209671172798514627524378933775698175933767238807161529547084876032061377541041692750981315647681297881364114187410290850318402374296572965340624945973069592252164033395060303127631862862841469052215104792381346329572354678338075993694118391357572503706841229186772380148629095940184379269988582710767100110763301771634203765616910872157867420185033895079476649954624531567861896898125376041474756427366526937437559758402028784199651376749524872617515513984487268032352168211865434798676144799870397812686518471847293349676247623491564938949041863674400411654636224189491973748562192504590075645872031775867082412840222052427410880931882977578481442699660423516916275373735898483153784487693654842362488906928315395436233199047555774354976761182349255310816864559327344922045420873885166862674656567384282833510795918421768593119427942072285572364259058971642775928311577235533184661492362117529163749275586847369997526142665929856496452889041636243014488668325507372917897956264)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [203917887932715355454011444632417782392294947718341927896230345578656416210432814570290351,8207545457616699517648825474011902729291709638,1875122641627953672349476545549595480691731979107073924054171016427297689683541243,228896806839349813519223139283621700328444623033577225591746821355275562171787,15361004702832170304722892221237951110483831521469128809195017495661082869403434794451,1875122644388692664150743679455111977512166749200420323828386103792227820625640924,21238975291926291586020010262769880759060472991647514128373817975219306133532247341319788914978637922991037907354731884232191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2345615979135626924349772457792072967053340687454982439094966903416183113783632890581082784867950060151350116027119292344269154040949823204144296721322270206368217172312650878222074042458611310885434061296985972390955031971470529014230657137731637620762828980590863879856879393162086741721112113262053493522816626116331735271973606243798587232041493727898169648146862184821729489356134086736069350241644821263347144579481883352934249012455990524139552689750054964453757772575753779781086131299378509213891728693196288175783394544630665494282704778301183721943554042535707991597288427918908239528785031077259881460502979685970594588363424139458029947932167775458218057079449163380422365782224551555527229658763665942405982851129383273106770745779150152282063441275322220365917893092377693759825200213216773950065212114206864746264919986680476041101772668742516486288093707437676189914933992165523949788508160404931509501675355776965911473419866794976173783850419910079649057880899737967613818359997342829520006236650224239632143301586918622593399496906879039815192503860066023783557983818458665822227777543432306143997601244195428910778107701031677473747280562930390808205800923953943009794699817449604172430879667119374336312194312231585722686922216561298795275310674421195884082830298150494410393385775461322988277072695736801421372685591412130272510290929421606562520844288231418162802512752783752645658379279706196220246809097129100086214532621084934860561527582389824809873198999331957323819821696775706996047744690265350437083144902633607863865452206499070780521465204240726203137735571993247808644721228519416274253798389621229165738791628048778270709719601503053064401140396954351329143920332570390211460936859064663405712548356743874073111799406516288799222451620837339073850348865633236316280557367345645157921889692073017680265577716758980341651393083498336545871691331730301959398097762912125811479317365306181426253544368001321615565137281067104575876623974478627046046693839538090052193369122984538095513516996735696160252489847713503897237750046415531011262721735850830319092258989002052796756905828917321623385670920654276277902417435698098824472085922522465663954482426512257378387674031517655476941065009151196282379077193702809767349714437992914598193228800375086091009222464131166178720033020568745697922050979990343717526666093071342318164866920615111786609808101499537102837556354023228443976454665641715574371249941259020447299835425955238262167258799874150604028631240946690360552439205780443159135770554639165112303538958009063251857012033969489064028528929826734189142881796435054832066611816686753457390701118415236401045475179482500939199225581010523575565427744745100782968851448240931671285169937959878329313189315072)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [149815069396950325314560877586387542300908100075189,255111390304730586752532233,19797810805165366242174784928137096,1159815909864149206027977333562477043433364,3410828215470162235472600168239058181911829856074631766388623746711540,153688483985287401940567608955282993677041954254798348891180093039447401924184062561271807]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 728707833196974413062756848117861491524855246571435617961256511607191988980861856841918157733068127166092478425795973346586919834395805632071703745799156567131094077313417170227857426721149864240418959273814817685723873674545956531718565841173557912116734353279547488360216013852009579966208076809956529681415976748744752315711857631190382356301619940252735785778018298054774714020515489381611993370507058251873732997723010752802473032455714932628365904925604573619815089322655618913443961631507617300996161841245057039504881115454000661932696271519759117210557339026091361247032053957015899854847634128103918156436133961709571475757206794071282108494374080595980485535548573362427262040562967396148211747769348546261406020297878171335606106425154110892558720261389161803413127568520421756996806915650655372039160189388299288425650152314880981426275937321406928826415912711753768082136681406865693577476735379146793814524959631466983187586254234383107523040125032234758248111707056275007908696600863344281569787827588934239919640002115022513276855101041693137314913957970342433610365042533587888211748397833471750635423730968075092460000647107889185363039553917638104780082619767153178481667592453448695857657184620609291035971006292743266962454524980966573056318207404426609256640879733510712773699305159225089083296418415391893377400053424790668577906724993713001621221458580929267984768263059072691387864337771021650936062574875173714467617191823404036027998971141514870089615667343720003628306768062629107689943251419320253582414378596964199215156558700737060928766997728239108621886589736065403144585945669390310720700473298706094547252062636462422872737144858509828249424122744117006864999178650762780658975842205967493653453203034013172979230686811032386459216090352721294205013422079460226331011396081389573438144080327578513045523132200458179297148786021838244680008368502932085631365126029493355866966084778103566815558191202474730039408189112854060667579168135799314416226955831661840806548798380526629469749415996811660685514103480061860155377617955031112452257585930030365510615602324042315062987456041252994298059047474407840591071800835064975098446046449033116934236162207477671374394765510047061268285065924553740082351284906632384355711198226100758831998724643282659620386558457913911188512382410252873335166262543192597189265785665249274278312273923691123056137927551322100784293182720110922123146834052043338814971742237992212245958821116806849460693623758109069029076945543793805522173917181928833912199862578209774247154062289021916429495324516117362451769460280417297109013193138086029138055057362235757232049774096802977583058853661648379856747419568323844873765740049388566055685733406380370146135107675401995358585225725)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [27941558720263670195892295638523846248267572328514215843666498385907466710,1852886942874875541151843014193087354692114294004244180454857630698211270231474655,8444822018373214309910874552939798151288647608994156876414049863446300379876552765777397750350335]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5885110938803450572233565429152632315575145204237765297403827941979935795963732886198589917128111380315185056794394215369989899265452840560163197235723807371904416373765023669819248301054425224110334027602434613343137048921851184798704092580598132721847166107371648758445243080832883378611707125219474865867719282371806805945513563540989239128153464203778253757570245061314067393208693487632042909975423065500299394401400320834083443062905411622013642497025540615121933450417604044295394433619895518694706099661805010068284558452050997759208972691953641901192965210956939644989629697670800673084547036550447781240666351110772474047886277122271136317585279320494409668864569839766632883233426213268058961466122715360097713044031756533982163383948394978423107145548793770252747873099344467477229849230322649316278028888521028410917575485971774252113007036772777525090775049814225764750215747111015639837129808017130190230845371859573839525611044665283854955044972315461333766054717073223185205696167182669223716908789864906070873753055377044450526790877621810697192093046003493540248354274330318368323268459732852143018037234820688469474951718546780242327035004369355753339466422206667379737527069148302714515170776270749176188641209131639950835068637326978286049965909207050044050650257689049511852302354742771896826241829766651744185387694548709445308009952291859166459122148631603011381883034536448221888896058487383373273795428874333451913759869413557251249684683480735585565463404626561426438525089175984277165198260419846065829517749244773859670244975620453744337228622648963354546724181543660815468754684831106044371944262823596074164312151742590914688933425288602995053941662831417496978343605722280312382832901352023311530223541581197868070838497597969325340245479029109209097117866470826539462360366277525152258770842217777237482265016834219656335563384731832284988477408149843171190125003313260043123434718315479254414113328272355544429932190598461445746301380707285148999327429127167039045788041886176005992470082333236034596805177589730170789600775100955658671110262497117857884915818681826743489673382377377586007761507771315039851496069119747218160636918599840077247525287372103412112503104003708075540509780985277372446579938882691126801267201804401156147545617256132991520964224901154123062579185994603158752417853199847004330495834653347446493984417129606223094544305233571790661311309323284516859196784428298878070957305744858749129960045052079696026799164293332110468800506465551218536952898854507041351736289610451099357260891197450161264957960270542551818632001859417454680770350521242897625501990744414262234155320687146237099600142351581826910713857865174310055790527049393975309190484961145783638737841614025542604908216745373505019601544725)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [302259497341767508789904091,416360866146260038509838887724494406971658917977626105078000567048,24989077512599129068293972283933449,3070215826380587320551079723787,4485992062660526861,27941599160183670921837014553879991869375361107458242604082910552180835086,20771653705707346338470061759677200,24989166711986083212767897655886610,149809359850769553449064513888152433492411775140632,24177870319380635522144524471190297,102285099802,696981374102832883203326639481998398866205,139213740610850934896288347365232899535729847386920,85080734143412212908225375046047023914,270832001112411450280690477,3981615318176514862,3981454773641167665,4630221644776751922,3981659298641625907,3981646104502092596,538793986900790,223669134248026608568681275,228505427822291087000519488,228505427822304283287536453,223669134248026611790431050,228496573277049315358851919,551988126630736,3404994012746761043,393640733721428,3404862071351427927,551988125057880,302259497341730101502034778,420030623597403,3404994012746498908,302259202013680962824389469,393664624673630,4630186451814728543,4630221636186817376,4630252422512395105,228505427714204695943627622,309521907705524744099873639,309521907705489559727784808,309521168826841096689238890,309521317409670403855237995,309521317409705596817261420,309521317409637418506404717,37783111678449780802414,309521317409705588227326831,309521316328595364502586226,309521907309106805178385268,24647768764693959983991,223660869926533203548226428,261155133526670053709988733,393664624477054,2684468656881681280,2684468656880763778,2684468648290829188,464033369703301,2792555049549382534,538793986376584,538787543925641,309503310901212357092590476,309521022117447701052933007,309521907705524752689808272,302267467199971058545214353,499230627218322,499206736462740,4089714909279241109,499205662720919,499222037283736,499222037349273,499230627283866,499206736528284,4197854075820393373,499222037480350,33501971603159333487521,2416724952245134740109142934435,297431763849446150641566628,302264220284761723036844965,302264220104600132871078822,33060546916242464490407,4017696893364421544,2864630235773354922,2900667821904905132,2864621430015542190,4017560546137949104,35420937519715296002995,24647768764706844885942,35420937519720664712121,35422054412444897625020,25238064575053739508671,24647768764706845344706,4305962458183713731,3080695257157223364,3080820601482789830,3080809606366512071,3080809619251413962,3080809619251872716,3080829409655309262,3080820614368150480,3080820614367691730,3080820628328367060,4305887691393024981,3585291941550212057,2436495720376169349639012369371,302259497341747719458079708,302259497161586142177215453,309521907597407567254340574,4629977527157015520,4629977526081438689,543192570938338,551988664091620,551988663501798,551988662977512,37783435950801519592426,309521907741557948292219883,420047266595821,543192570348527,543192568775664,420047266464754,420047266792436,302267762383909433500451829,199496669594856060234286072,199496669594856058086802427,3675247393647805436,3621327334833538046,4125730518600401919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30958603360713096175450580985124259699249753502368404439239240919181341265359419749872847857620334796163697885536364224777879806226897650014197116887047330661487319750441896281224260003397992133944316394913418996684161229106033126004500690829557053699446886243172432069359561125699836939137135323207621679209233098378779987229887314762247861405327533520734597394268733376464134647063942803696986194379910153305001249512964859757600630679730660875001965202451416970073793547029781342917676690239402029718145494919965815121193197687167489228240276009201790095887057068297957883784085082388544800310342127272221393349841293789205661416882878312769281456772899643634564857550035672475139261304579331291630064235309269118395360845160924116767150452043973955036901480666843975280276649394242090580584817955511670027347461731206953477992326339513961048801426006815031429297046908543066939357872644235991146945491171190600555246742600749843993928683225739914664936626341805721919341399880594224413119559898193486551022555183223577497713964586723118660514331487790344417443928122852682064562662793978756026255786500339940372932872836380401496672315047472408742579736194549825491048989885517102222230226211769715056557268723016481054922722224792565584318761801955396223520762885613311618412979329860520818791979723839485174817757140917573264678089274386456362552513405244276421769403055566478010293419531072096260996062144542019871812000168376883991699435898363274272107520688472177605584701751697609158588964239987822252377600865608471880256087077861087451251617654496886394837340323892780447842080695339903552276149598625623256082104872472966790995317025497205412197940364235147859237892527331901992852163542924699243715041791727047165872414630623892471699609202423528828540260541870796478474929539163311573535547677304663585951046178342136645877269995713188869163699902117201924416099994586066149650168253834818657581945499175981289936733640101185639020215663103602244815270610848669650056695345914444327780781591810896765185009601881003222067712969765898366600100907456761736063090052487476888721115310867521445452509875065355507509635497621612196668370116266616728619459812358326455989977711239496093289516693734347020896608867819934726972927253561593384025571948459957464418887181893226338305432388755272927772111885222832762034177216852853978318804646003109258008110492686933122283803862673505754052938734114630115557267985763041598177496172482655465396951902726173211722137169270899128921366243584410334655686368429904030361666022233333744494609728502995981638081130975601818995686907355222395076284035240951031219214821345009369231652440636725768379930134057251811382842871187448823301068620963027705349903070639652369234959250303793720505235400240151535665736691657852349902578668398678849675141184148667191727469630001709090478605532430347258051959350225119622946546154850868230646842309956365734188828318094520926843797784683587108376756317481718157298163851486928635394013770339775089812978328924564042953009073302580066194270647948226027615126377956876785891866263947486979655109047014597698818532520694107056883970459833873425338494620841528297936368348248329974369358427419756300451590915407970998643814410364071854184)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3549265342749099008,3621327360334906369,3909557724138587138,295012731618479604097106948,295012731510465797989483525,295012731618552189046375430,3008628865952400393,3008752011254711308,3008763006370989070,3008752024140071953,3008752024139613203,3008763034288735253,3008763019256349719,4197744124655584280,3188915817355166745,285334240503047353600984090,290177175409486956194087965,229723652944902799149253662,309512757039468324679861279,309513052187373504032687136,309513052259448694551626785,280497946928765282983101474,30506893262559936794384230951699492,4305788717898089510,4305718349153911849,4305788723266929708,4305788723266798639,4630226043360199728,297423793991231611942421553,297422908439403290253018162,162181556497696453617683797966828356660,37044485240390422316085,2436488465935591700976024437816,297423793991231607647454265,28042366006442390668346,222468326815498380091081787,551988126106685,551978998252607,229723652836627264711312449,267190906926366589356524610,464018068882500,2179028373230283921283397469255,4630116079847359560,3332804472480744522,2535604668584400202544489120844,3332804476238840911,19959753134280950566036403993199698,3188895999033885781,3404862071351166040,538792911586394,538793985328220,3332927621542069341,538783247909983,2684330109825729634,538787542877284,3332804475701970023,3332927621004280938,3332782485469414509,2972595670350054511,3332927621004805232,3332804475702494323,3404994011135886454,3404862069740553337,3404848875601020028,3405084197127865469,28632319499235529213055,2684437870556103809,23319477062011076920451,3188895993665176710,4269685154086536327,4269685152475923594,2972595670350185613,229723652836662449083401360,2972734208815285394,2972734206667670676,4269801718156772501,3188924613448320150,3188895999034016920,2972668251002520730,4269645570057323677,2972734221700187295,2972595668202570913,2972490115086304420,3188689285479154855,285332469507516692287603880,551988126631082,4269685154088371373,551983293220015,4630177654647833776,4630243633935434929,3332927621541676212,543190958163125,3332927624226489528,3332782482248189115,393639659979964,3332804476239758527,3332782485469938882,26270001170362353861830,393664624542919,2720497445846664393,393640733787339,543186126324941,3332804476239365327,420030623466705,297423793883118828311495890,3441097576556479701,2900650252535874774,2720501866173318359,23319405004424555054297,3909478559836292314,180151495297745367801316573,538793987556575,538792913159393,4630239227298989282,36159041524852363838691,538792912635108,34977260665727725257957,3909588510464165094,2684437861965251816,3224940212033045737,393668919510250,393668919641323,3405114987748410604,464046254605549,4017674903131866350,464046254802159,4630243625345500400,543190959736050,2972734221700449524,2972734221700056310,4017657310945821943,33060582938434899526905,33059466045701002937595,310729357425085795874424062,2684437870555186432,2972668251002389762,2972668238117618948,2972668251002782982,3657351735416800520,4197796888597251338,4197618762344842509,4197796883228542223,4197618762881713425,4630212847609857298,4197832090420266259,4197796888599217429,4197796888599282967,4197796883767379225,297429992853889096216691994,287752387290181798286279963,3909478556078195996,3188915809838974237,3621195377330111775,3909388381897639200,3909478559299421473,3909566502781338915,3909531335857554724,3332927617783055654,3909566512445015336,3909566512446981418,4197618762883679532,3332927621541152047,3332927624225506610,3332927624226424117,4630212839019922742,19797929655872503819723293088957752,3332925425202251066,24499978430414692042045,309513052259184775252428095,229723062036479717364352322,302259497341694917129946436,30507289400954952147174474691396934,302257725841576379597604168,14929616436357486114359244732941642,4197796883228542284,33501971603159334405455,22138362821424872441170,22138254743830445442390,309521907561374354469700952,302259201671372181002208602,36896262505542622791005,26271226347392419579231,229723652836662457673794913,2535482557924872072731292910950,24989800474418070210788005243405672,309521021757150937992021355,2416686261008466443715965371759,2416744297419719823870529914226,204716446090554823892958607479141090676,2535530919975171037148501788026,26505415691520300161230750320648676871549080961989630696980226576394995068,19473411058685072660197194968876415,20771406049994920781076272794879362,229723651539590572028872068,297429107121780425292924295,27586226269958409709451942761743753,29074987313809031054730,217132365870699336071074309688616816972242841458397974136955807699124395689356,22138362843415642260880,309521316436785116633449874,9220199638904512703145681056144708488726045123383648896404,19797969246970149214267110134695318,309521316436767524447405464,229718043657255400617297308,37782318842584285463967,295007565881622818643396001,222464489172058329090508196,9318494853762294049629396436273416801824271162985375483301,162184964378315537728825239904514786729,2069001871613449264028400771695840141952427,23319386809697280738735,2535598623363961233236098172339,4269685154088371637,20771406049994920456817099624203705,3801394362704545210,20284628258196744309849920029574589,20284608451149031329361088131974591,170159114992455022814199949761973110210,35340176819951927387896349422736479791068374459439495493251276797211624900,394962075606169739252831335432993287510413107371472507801537791430,29665679396960923829705,26505456217019997886723918887077260151431641873427640746818999757008979402,20771663541523092176202256616801741,229723062540843293210854864,26418584129381019338194,170160656782403490482611189653387396566,309521907741384206396114391,229719371822828707705013723,2436488465935465547409900455390,309521906732505310017308129,309521021180690185688597988,35126222004113118545381,287749434874240527056586220,112547044731221815246252158648963296593791482250733,32025709556336937321966,19960188889174779182181084745188849,297422908439403283810567667,1778751056525814692462520315134707945461170776023711894388550136449422752339641846,302259202013696357060920824,309521907741423790693762554,1361263734154008329477326439827453052274175]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 873248405085812904152193965689171905217313703797549559028758469893748595342276959430580811169982386684047950018841278949076379481579973220376743216485924986532830245479568248199572589967770095789251010421736215190380402895484407940254591756262453190371567993847326611240344000280871512983415108669677824515226867114493481799847692741865946603023113115844948829430710983887871865270595577653311650421589676198662654941345539716408508477836594847262218793326085881777575693862952082818671767871288928138683591312061250775198097260721333904078691612697714810333782238307325423735483781276726845548340779992273980359834020231984168724907902417242232131454671849707371558776591636263274491731745239254845486975808183604711559154096612906958374875954961223877821077165054091496725459123349765213369835207380315056645874346167275606593165493671292918939916051941065952685374742181804959978758871949396328405132447125384013429843971823223322313418281641635393878109221054220219352407999671392652300580035255306231353693983831872770903843710771281767277412156720060249220551946402701155731661004731767571436491879408087437570986197098799070177126402129966402051649170385969486888082366374351498605534252132531839051907092616365583544071059075271198606821629969913818817120182526933271145975631893281006180172121839250554466566227773321904942819904266847946561447648069590916592840702376924045926313489598828451954806967700049293063278360641956334587136908549925540663903543352898620775153516380170360649723149235686868384043998647889816709733718553060053570210120684312471995300530928414013882736967208104609807428659734740084214196123010233493954285362252733896149118223803198930208192153044398620291370131769957779042632203167041332101601564101404546960423156463849849840778144938144850971150071395070282842541671787854578736997054923733615598297022279555256312110275502816976318301141836131053365741213985984900964051379526688345315464524332594924015609452859546500010801572295340752194049687374593890726301081371023617429025271111568562542522036432918547717621399696754591959876860464591193346237787106233150324523501790206668948627185673901722652270357870737367596515348289179538378467102498286204945610249460268850447864333465587952983805954220218884224024184666380937958387714417118927439560462728083804305226614575043212958409046441526813091749866338262245019023274355211434012382128075917779204185935781903189272005653670313417831089236759975336041421050516399606219816407787648110032206088572071860966660574316072476634824960505372138798575976167526414927015824999983578938152346826429041100527636625654275327255977807247962379165012435515417053087856045168193359484496252223562585470249900905264333078249713843314494556699210738733033632380849833467651674445812958034870880103237186240134785100741521519961640416572225830312244268702187945574739569946881018918962220307320545682010701527177806738986137839895623964215030140976061362313081375940552722103763194692274472807686008742586211497003104274416261248593050638514226772017843343605754435077865698225368252872957612407073934867455152867977010184875840332044257176290343725014133202569603285454617646016205776506194423425678518403048494356455326724144561002249007794753231356816744577198512693723117213853047179441415534147953483725618852087893805193862786125613026342856999675545212914421144290978227831593301551935585750278724203502439960942469260480791399863310403062100942174844586030390327510629275008547381443605797867285356345721724498425945747311412309936123356703785178502669477640723611223190766722488690315038693971108403997408329408443067277245096946237740368174718400218427243378118085954131864821275609370363257175386474459898321917)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [994192926413971462738877127011326431971164309629103509898769696811851053505932322348150474241,32616077505669112645122,19148615211295320786583016111523333,36896550735918774502920,5526996424848876033492122794198992074051328738735548280843527105824265,297430878297611231344936458,255111390304446878120166925,19797810801536521937337894925256207,1094479033064837486977874296579478338848272,1536044496118944766206209256855821923057391710668262722096923035757130462394801628157494216225,27156453775780901242409,37782931336518767953453,3909566512446981679,27278937091839674786798169151003403526464607188707423699666802783212717616,20771604154251719831275347082102322,2416744287382799546939723793974,1361287664152759255295745901274572127028797,2436495720376169354037059405378,154208622293269348842152407516241118797,297429992403498334805444177,490433462781522,490433462650451,420058275628628,525617834346070,30587745598771291688005364313900634,3070233959825105641224507442779,268414002007379775994021468,22876683146655525815902,2436561002960453925088301565539,2436561008569111050928561931876,2436561006207351190410150889061,2436561001483687657650998888038,3733733552221550857218802992745,2436561001483687662049045399147,2416681425305836516741895046765,2476177507677305794711426582127,2476148492572768019728827238000,6130640734375816887232296913329419763787886619539616482933,17710874126709763065468,102286083709,3773381488715303467134850057854,696981374102783336587683127520878750484095,3763492480381408725489834444418,2476167837747353129880640702083,170824945994332724951062966655589435015,295009779274642124650595976,420029012854411,3367337155829680722554127009421,3773381488715285452721039754894,85080734143377154059456550792464058000,2238449494673260472846085080721,215212115278336835681142421,3525939765605271714498201568920,3235529323365742450079109384210719715868487609147301930392303512241817,85080409565402373894641550811883783841,229722176664830570510567074,2416686261895963906239368545955,116243089060,25962752021863695295038100595459749,3109852876785534289533557622438,25963356212765635972201868583290536,696981374102832845722641212280020828735147,25237938357724262516396,1862014162187443454571139712689,2270080311458842291,3733781919438559598892255463094,2198847496917679060544667862712,255107700018984580598351545,2436534406887480372791229105851,4100204916478988746560422627004,3367348040441701879324831827646,295012141214655422101898944,78433863403456934176259075675624457930,115168036555,31141526850896518727372,5709682305686148162003793782183370702419805914,302263924560206647998695132,2436457025451485512928756680416,30830530399284500837703066202326753,31141527145600532694755,5709682307679990185418325197441509926351193851,2436495720376169358435105392381,166168915966497547089565319849223997182,268414001088504703246747393,36159041533649530734339,10385792185695836269889766020138761,252563705030938630862823896467777963786,523473735339212687660435211,455773889440793453876889356,3060342538067312797528396547855,2436561007091750057628170209040,302266581756268692611909393,302266286427966640489875218,1257216602299516447993641734934526008560662935718414104,921981742036880834194885165482206610022229408094963484,37782823236945384195869,59861433933177877938503104520613256460077342090579264932890403,3060328028448395935792596404004,35422054482813641803557,1361288994354340428671622123066641222125350,664309614093431903036346816948395831871272,37782823377703542736682,2535603459658580587915314546480,37783453952021460961074,111412496179,19797969284462345914264404980549428,10142066510860137600106537113405242,111411971899,3535696996449567440354935981884,25962128096456232308585561372673854,631625224633337783837866845523132459665217,154925819843454485548718666899851522926246138300231,121361441212643001264409504219531416414674313196481292468439842843317618641439394691467080,119369962742252639875415346837531948401205786729151384321795721189727130881409630673487690,642530211029607760399231307950915949741900,25152634223129637695820853473494862,3070196483567473495281719101265,24015403058947364315243420790769491,24989077512599129068293972283934548,2436553755899925141927996180309,691534195747310675167420721091439309244246,696978715322273215515362268381656463918936,2416739460830457217862635636569,280460471537316681091622210068236675509009793193050331981213383279311097481052,24989077562165678022353925388420957,19797929541008758921864254892296033,37782931477288739358563,80427705803212490794168719457880065894,10201218300473376920909326763647431034658673347777375389545,1238086332150018865164924667758,3060342538067312797524101580655,3525804365470518820070296274801,1043081789663755317396136464388028735721672058873327745896208647495557551806305005672499955590,297429992853818712708564871,17039108837282380971061574783131665621480359817,9367540713824520818099693546549743730491072566711944955786,680645826567474810608463695609443868526477,3050435390384140055417203771281,309521316905196859664517010,91351301642396645926135422827269756965287271122841,23319477068608146687898,459410555597603895490004891,2535603459068176440475290060700,131780146290430573385041825,2535528505667360333466458343330,30506398122813768730704140727699364,309516889110017669915690917,2436554958774456262798872364966,223469052656350608019039133682929802251093589036594318201948251276455661455277,163505185884777625321891858855469139894,19960258221071419885235932112897975,25962742190879372964781219954837432,5397422868256738620907394854782036657358718907,3050435385071477768792365123516,1239275203828679883992106739692511242123570400292063170,2476169040031660489190756140995,3060328026086924428792954505156,309521316905056104458373061,84415795379310385152273037242607355846,3773396000105323967916474648520,105504425929,37782246776193080772554,3070244840157428127491185919947,119370994807349091361693944116713736663661505029453870315262954760544809634652897934100436,696981374102832854189106518362146355333082,14571654639568981364428271396657365144509548201535369490296844619476228370703064156142,1203323530166581819019400386885020149401589,37782354875779351005174,537599167733222798712429503038308801147629966867904248786636492573413365989724671934914997625415306889215]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 100992579863951854613641471831309170224096509613752470343586439826982165964827984951512291461096920624228436748351699237181969905571033486010457275374506316080794345203254524792249762279117141368261423583238667369213083557771923390385770816206819576768833295168555835576113964045844974518345299929724163471505071688371767448768248065219413555680656889306898387193572374589625070791982789890612557559951519239219207819090779552964195942361949608770760365040184055093124748702265063211648054258526214391826734618830948777538034987260888734650996024411309441031388609455545911058918967966446542700623982975925667621769444899313880985577202589246135599109326674795754011911843620487739168980742776579171919129341926202041457523294695789019672661861651167991006219081816585638592146623624076923026951075899642967513044464870976017851003317374194152402452898726812447293138985112059915144248843812745500579317290652786006925397562381271861538162668131402205786124746302665915121371445128472891727978434483894441970397671318803415475519069912594405277318866970352476087637707190223482060674791774367829886402770524440933088721256869080367847289709817268756314338782401008195313503553190270605485939912385150289361295997612498596231889128601263837206017523148884634639723908841758398983883827662571882820601880817670165274793216322222041526003750122054694999452476395352858192681188282587806592151412381102744519910143169738611242010964799217731400187476516083510006477750411688581093369836916276784843930848554350973074462787150592852633514668984230251378378489202624948407313104805924426215042109447930859381427402210139655799603380936199664698738631553456369368617982280214461626771747621482224771190704243562238871521241056406566794512766132447356360074070162425320787499228958682008050690807630329436729828854268829125602618801152813293999705804872683277571400935531241850609742666813273634232894131439753114190515335584388761593065133121402957430269048926516594762200295461026183304637985425273589745861022559387892784090640969415170127841504220617633264863031002211315994125009529528786377072615771846998283630446858760628085791769793077534185765977261241622863211177836459318911948475959650602651452680890666412913940666022466944057083669443598632971313825856007742930544542111784707791834213516843407936580422227412168258704869475162080286598470273843368945461953203620700249185202488609430118852515592045795739895182530839079281309707180158821187055549518689519696801691862283900258961479881428728978406273494507029037151730483603276173245640878731970172633760760081846917851813687572667675022245444527886324008810745314825925004948460693476266720401493317208397645101439537730727389359292488959960971740809210715094444280582468032632743102001343740754285502440406145177083213544057283983501939896994609949754358591341411646172096047122439698882572228454922180331599534578843511729908655749842515229533368036793631546067388089852326716178785231342754316964746791833924230500635943991512881182804596767461145273337762404569538875252814330511754349234480577189580907146376749784509651250475696967717821255427289853120941125562775091486388785515417235717902385128053245225278567645777731378165319315305178368889199992895237949366427771580405262433765915040237275843739657162490692382624739414511860682091244145519042229715536661587577497658667519519661507770163522513324542112472105470)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1990753878692167527460882270219,14571528655056270957158467606122818151326310091592639192340662786848101372607022811170,18644517419144028249815057044126975326549592108,8010782595354959956513992412894296419620678417448204376741195241115352823773701822918012982413374,83086567383558109981332892391599556695,8965591106665461183856938516129087990931572841,295007565305025726360733815,2476167837745191388865363331193,309503606049121927511754931,156864319995978945950816905224011532473,73446166947294522046476676377814185596773341645027,237941385572923511346893051401599699172,217134574645295461482230892727633791335069361351957462583435030421832586938614,83086567334034467470168429595183433976,253892933046530587659153431943856244985,85080734143412217483360249268320094483,37782354875778276870442,170161143728586561350351380676416424239,12549901714770131267670375462022363258829257867130243709375624687615772391450728376867069002434866,23762126754425875515700,2535523661403207357678619347294,575680023070716820993408158534389628380178944527064028068195788763900446312702769927648358040852503513456,309512165698576534438824307,26505456217012162641524463941915794598750962078994482194318684810464119177,85080734143412213646149181190763694475,295012730969963458391591308,19959772941321579456357981559212478,1881891328335020603547405011392,1881891320659878027793502325185,16308295393163787091421410987624912,295012731510395413407615441,1778766435494260361218646758680581271319240086859380567328079374648650813880060371,119370994807349091361693944116713736663661505564715312552354084957760629509080889546426861,14571654639568980879113030287684782307575867313165755653718622405964649803070554556919,280500455469658972357282298,1393950780285271601725432689562007492119038,1881891328188149423609589549567]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2484640189649076990306036199812834217633136888198407248335572568526598810339974576326749967660046088164551167877275382441923985108499149761008638574654658148833668171264395771636799902382137076694401489438952908340778994072892786031671780720562141384159988725050168721157984441604037355270015478723453549591314823805442434257630902419800143784965376532959818565161797895822894553134162515124610595677739097166425002955485912018932484289330009736091714624584760632750910014073503839779172980769861918558917627079753400973611723767680876982742909846870075170991896147847511525031642475458442270789596407516294820425347860277701738399141642315218676758602648514976623605115130783818880009543266263401870519055123472318715237888894660400618094214828284795691632823224134994164164009178384932976494030652053723581863569773074204852427989578694967599066178825750881976883548195812545719175957433256961663769302798621552885234509653342983872558168090742333285914284160994081649749869235021531817668658782914038854389614737920788038119292495774092360272942623152487076480802122766355266443513961482319392151831509581257112955762541880708429847451825691933668402278428717686003877989829469675788782384649018978663811582657503608544731153714652618408708978945692303610822484051447234535306523675927296625923847041241533775977739368130779929866421379207257544558812736052124952252494245353235752804124801234639519067655321493258112817764351925358828534582073801179239256176492331201807866589829160166750558258822950441255005863240122252771386676456152130321474967091946436001861609144328361017970956492719815489549325852159859037209774677645039939420592627641596891215172096239174292936065935657999554228478309004946577004657120863079672052794284399181255015800670656739720467934699367652640740088619085129937515646277783042449741989069708237631215539349093031023750910054206005675326584541901162223416393596198936399536061065150878882225624508104457347263675780390811801238532241466997426939309906740936130969971907655014814833038451325262274987926524586289523457656157469078299934195903455031719562070888624054331386642810843454356496516820606373612269166793347002962105210426928268199500012754393216652724537256882441634398259049490153460163189768935391434848547497135758633915396311464602128300524773035393718604021604601979855440987225182375273595862237044961590311468898978417194191644720154037746401851599979068778243109876482472768686254303186470615924513327230009537009482725911813484565954532637105906965680622562802392844770267620584052235990527543303314735678507773460583343668116945953873616211096416528396353822845541633918094603091594891841529163908451861921098380763778448735904321501534943950144051521935997337038875124740753677595046944425264631985493324675838250756712251464557846589376824445502276736184628106874150950083683346782836414710469666492443746037812046928519577587202295006961426027252018123165)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1778766435494260361219852330039646277780257240376679156948074024165606665413904946,2535603468218860605868668308020,5397411960608316209544642996008855171534309981,5709671415985549354707040990286425612628937313,11463263677204340705106874959490401371073170019,4060585991253355815747913468565,2535530923518062800807100435124,135204869450980281953560946389981287866777151818422,1778766435494260361218646758680581271319240086859380567328078489114863283274173163,3525804365470518820072444054263,295006827435278172752595704,1778766435494260361218646758680581271319240086859380567328079817370508582909299597,1881891328040485209912439622542,1393918874107071317696439132550417594764207,20770663211000237664692967649856435,127329320049560440528090440361147211176854453187209503098447872020267588657929262077856696,65624898404934423610242465092567088371931942845777140072535007431839756135728924860359803570131749887]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 47860699305233485103973007988075683618626256704885970674522502747680547771522691316866302378479917045897327674926735720311418916900532291853546390621753445434338540610003995589271605922086578512142226400272841725974605866002689993686507432121353024405854703257208681686394412304653505087555968976389500133804556762810622761244272305447832245322703107746072238149286551157732960907255999478801239468660026592131239312491080862328707461656142515138223392329793786528803032612943917844916959474043343175336908217732300597354616121499630720551381310301316923799642885753460767456914767121865481841664905767756733425440819955326395545427841516204383967886555738596838318365474085180262794703318217466791001121805425366711506800681327730587334754845669365095082163522648286155456908221455259280179871896258598467336499893901593840957647987446046698171003040564785054876145638573037235287232334645521096799175188319626072982101077575500199286529475515131321928076051765573725923766779868100374134086607183913689321275081616199488081140355244307681277943209933160939326994069407975466243495988485059759426343373892099754705756202798090825819871360021273023608046401843200942855191747533164068692800371608182688396609388956840914134411558211227754250238059532847845236050518272523638808907009707313248704012176569048212258588844153826650140014659173010405632967995293172286751895491455745626154603936035528779072956632877332677339126218170319573965901081329036747248373668838190614906921623761916127535923896274180133301803041833426117892256317182272009194309415080907998432941239995305581688186088256128243701011305775326252260013032004278437681960236986352681743716060511895984836722674969908160575889173149884361664127786575631535087929558618365745114370656245748345349733940272973502832375358175029039824769587302011323060298580433995561960397508061751021673836202693905974575985537473413729688251300072192324392740464593513458508339897780135634117586004939767285829519607652262333403017873352408373993749525859440532493503443795647730078566970371704586287065299263581931036099132235849773684359165950237192511382726232152444751790801764074157961494128616232089415255943692613195827838813459888969459305724918779037359079380837787720702120114522433530174829182373256528807894580598125371705862756257040790660406667055178425721432048907609757705353628722303846562611790522481845030606545705721917073535748692555402649455915526164695641614769092060954333758093847547588113438225134976188845369843503171952130902777094054493588413568978366494405843973862406971771198917883332181061481975283753714658723004963789940865083621230499563196570923530978649384805261560293693329262191246723670164699631458080489579507941615960083068190590090085110140107480035396701072427493346102102643930009701485606731850695596396116603476534179019616704717258952376)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521317013296446472277000,229723062540966451398528070,2426592200061886076538619448393,194659046629931421514091595,162184152774844888305595464306929192037,45677368190949369993752153367073519962155180805268,166168915926854448217300275784241007767,26505685381505792755166392902740557064402700764825650562584208915907398810,307599242492838156256379302863070292917015963971098405868138556595272426638493,1393922861709602211814303167871899021364382,30911660032862813945169569738181793,2367171069615529478855508905122,170156112561909234543367636710230609065,137392037870695274064825369497192414034984898448557,3763624253738522702411986783406,2416739460830547430605557746873,84416120135575130884025257987127823640,2416681425305836529936034581844,2535530924109403459470811221346,309513050025372972871339364,114094820709,381782168697245878993182965440528141681068449965795550505236450683,217132697329763635354615265222233804335092158490309702026565452616688041119146,2416744292843810414092145151459,18554916987880809282425836801972392473893981674,84416120135572709342965149794418216431,14571528655056271038062991983911503902848302412547574483473769439812595366777995578875,681301966601734668614803983389135034337915858785003410944229821951]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5823710873490384511768334735156591251311055065759046499916935439540672698465280230189034477019048104034153163669531783443038162441993330409212699025807882383034267873406004898901638864492855591565010303460038602085365798280358149948564151259571016094799167043502435653264442933919645802797697420388621621143268308109717749003764333435288560403192140761342790280786540378675006358037257769600634864460747908877094142795233561155444286010125612848157450856663294539862017681486354464132754923680089326544784312107421737798592261629777923274523865664678032654042511955577925781066167532107575407293244684063544395595042560666404941571159713685492002615901008956571156625152874783647645594283987143904595352852340658054397225359189412840959029714327058719973566476283154197974560609068680253247077872459493655868977002459368152620286920846512546910184851771928531260724818996383573124468968497005330035732501703319766479453530722498743565493377951689574787807227018893289637507731668760783213832212173876784548861833159887064695789068411871947802370346055713221845584169685550094989071598303872004795930535910524832325313107898516278516362374010708814337269298164067558041140395097075283985452048702277502989814450982942534128497637228284405192656582817129925716248346846885950916370149347464681510729865109920744154817046635033995525799526640865718051738214504521915469086902062896199467296899818256515986618494236908643482443213164169442219938618732307856693008087403019053088846386316878497934283064548692150910870524747513394388185270357579037359224444906847909304043709254336011939898017219771662482536338321392054489839821994560239058122054631572192443451017490269286071778484191754720199846864714099680853657894794388777817042640518783311781780453680039026878086737811986440887256121161958086307628814243737391125604009261001593722938015860288611587320823827163642140523655423360120359451778453328119009055618404544146318104114855685946983292691146026806711985318476070892453454207348862471930237831573854785316186327668389474680072511629261825724831636772772419253081492008056407692265576170208581525203371459415688512624976896268737382761331994422401549947911595511016804541262038910449164956798655613048432886728928546262847821206226568344171596870487302034601290629743547997100870455066045355940549596767523185939928389802988657008899659785860948224654356021225675186773448821020178348432285524527513013888721794412472255721524760739219509263113245090161679815623068261323974423692604674721815821703953450830526839643611312805656202224925974895002468897306488815817682503417207707496487673855485542729716587111725514669365804219404756883766841834759592708313385578911041276483726276560552814435756106253810050992652941040628644125285355022266197943046866052542557507105754140550001441686811100727186340066504691491513216907027521503538298857514925329085642217632324625427612023247729516746908843745702368063028)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [265987146843692323823242878,2535598631481681683525235723964,127329320145902174528456737632203267334827171556896465670504886937821141060523186329505540,309513051142384443018301214,568753963763868382827240657091032364999460759868722991,50221473052707606506709027520201256724088148553600535186165621,6646319050536147369676808988569894228966821766,49017005099412220117898102602114214356354035881981236835831688,163513380423963068159845985589371522953,696981373615856914605422396938591485218700,26505456217012162518873933742948462443248554503211633548056610924703698831,295012141214585055775707024,5709671416650406979227041929918243225537236882,15543129888862357991066396303414312325393020374332710356352813946146699279188020350911,65624331021129926991615121696097403445344334189751595897843472298625246485342695149314255016988135376,696978715322273223973710376501420252352488,127329320049560436662815918517570120150358768202072397575163054854523762438776637694463983,4403974305587989400887285387949577387573438821621001860494403094050841438679253344821053462024437738148515839]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 58113910287424827620353401027974552324184422115915967274481516382104058129311454839067274264833618683280838916689535960131112238872390192620723566323032670729489290531104596113147425471658094010041833505630300460910252184034589245911916029510294094015305259497776601901715760484577898395454374979155064523868741225070777692790747060048652376833631222881155572435794605170626337126193783628301344207707172109577905278022584187201373583971938545057206536134580012309125996459802237753077828330395951045229188060358617933492360156945068223451740535717556199304524169015034064573800532172583458456344357248767758758005264470652801580046750478668904367488634709770881855513327642898132571438932083694882332405213104091550993194473239173774766664981996631515898945423084220662683058947500013381622709109403671892431999328090279029362285100730706407721669270783062156583516283248709575422868450643649727637312086799650320576688502236233171708989136693245816536238644636721922432088943623984957584368966683704517864509503679307942223119323747810881818829660269692354578816913516142522453561673309071720301865205865586931068994740507798682964240686341691819862080348714485987565085051413074393739527344748440303475901839256774153467418580553121659481870085640437080639171933529850028467905366153721253035268347522781786345185691468544573074978118738849901584740401416313568208629417105663027921440097951767503708506911724413397690287777789166627655666117526733433945056638442840110844731079143250089152964302069079016255304579555080459948378922220627295975637617075734731492571437333235277791834113178646451774649863984612535749400213931424099442694163325560134752722790777542762535435784307692075801369396437647417622588353589495763838364918336606269957438801706186890803436687012867195274254166285039058784082218391252159207655020853539136879830918864998821145353751651674175554985949932996157147380285143353135652583687763201326014418094130815833708488948666859540640240332466498562615062679822607017108830149790347952065227414707891974992073006397406536262495338111978947537675923587591698984219215780187051268639503210981478492097360995063101264164798050921360518318413529615140652184581888479831526290902084829410258750600269955909783532313063420650497450060589096651855238931121051155008767834619477287701450437363158933501594098516799774183322753286331967221228699361388660321334384196915026945196521495670276007583265973292827620622256927672145253146855853286055274024182000669051355156298828403537962260048005346809506703486037179234163262084767489150790339427672206777541944994027242972624084065857991618603996935842458785926658160262041009456479886813479466750073025672872058220098538865849269201574351704216985457709202236196027376123470163497283280313876264688708666789035315953347743209131594256762793505758220919506392467423120079443697097944597852)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [285340733216375397418684547,229723651539590572028940420,296214868171344270060179589,303468423089032045108416648,2476177510334213595597859082384,309513052187263525489168571,309503605760807985791783153,15543129888862357991064747785627457822675142633292255052820769798718220426945573474604,5395012939919215651070867133436331013632231070091063349593,26505456217012162518873933742948462451224571534837904857008096203544383934,26505456217012162666038406285063508954131552220324624417561620783117029829,217132697329763635354615265222233804335092158490309691144609510400561580397043,8211178048055782662805487400509560971890922947843795540603340924027084272407727851124497459073535]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 63770968245473681186525569982924327437036552074344196364472550704071359064371539577713016209223214259207955848358377905958115319332317275120936864921348045587199024732832221191878383100013863207026048272764422251970835536915747064701615196629500663040499132611107899880081501980320658291552734336756783813679980547029178149412044336678001129241879108739726510347145463929272208312332422606003368329137213197090587022392674006292200161564118783160504334003264447837015939408882425425913755847893560193769147539364145773457064397179131856563142602361661979994834474158046510590596634330679891803107873138835977418641083023097847636578289918451795276639218023801443387059033075035392265957887936972751469309454302458467626751045521635823780792310096373509729320768479589177121530543171050953960804982054232867168024213182002681279451926917448657012622348517008744938175109182564589526404931365344408163185165589413144927752383996026478937795087745332505681360634852666547440193692081303840872424010121305603246999277566696559642380812033356706355896096827680527181859700779986987277033877458148151303597501703008231167097010124684080511181403914700922675254594698417727839693486747360389339338158651040875621671949679200583196773025005894996852927814403446050938935471746127651314560224843920904084763844663894257455663284088805172811545854783699998598514487894816185598915823265165505264084816824790601373230941078136625888432884588683512557421420611948664679239269139744192063899375560486956658181288505257045364036570112326864865768063292993551132409074794097502632969796119711145621066397843709924423860635558905166729493079540823576610911427530777430097395749225954171984167430471209039537568299197262651323370242289498368380979196509364548043447684999606756853561700178179302522422093718350153123281553615175635162478261985467422016564108284592130387134500647052794828733952152851412245196495610140748433297229974782993456721626620975891722666254463855343114046772390979287764908977005357691320673966200532451918176314622982464434173101379241249276493044544750279764987392178794737197082087370339802247106025857577819107126134683312065622039703759880290282295838108512047473929747709766756389801515834614965369698758079640725089992401457939280134187569566729171733618164002220164623973414340423503207787160277748890292927009694743559930759923615706669845221407920732311190390621053625064220167040447938582959066243532320482774102374087046234354882325406651221228307226118988641747919597390349133170732336367852733656051726091896570151711637340687851315601711764368494087329915363821538450261704106608749554527231835183489759148138937396549082564370084835748879137570723558436210124908826654515150747430831939959663245699842296741175124878425966571938292771071052566582767957685182819470944333780643879055801887558471716001174174068304340432423635812305904680864)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [394962075606169738156705107434816098857649482834260243059588387428,2337511298315580491887725400677,302266581576001563022152295,12683690181528010679483489120939211711713917441004419173370006527465161420084733845826877220901504,267202713473174483357323909,310729355677684734890136201,23762252855225105699468,32911837981764332802701,2238438614045159419119593083538,121361441212643000822616836793374808590226364109726570097188752086834098074136143201227414,1852890560494388948012583024544877532333511591844684610143916346252963576114107036,127329320049560441190900785128838152137951594057642715849358171578079457655075388643005088,1361292982524630194153811987910175198171829,3235529323365742494979728240106013481841844750293002409120588538761910,3235529323365742494979728240106013481841844750294330664765888173888183,3235529323365742494979728240106013481841844750294035516860708821062328,3235529323365742494979728240106013481841844750293002246986603638346425,3235529323365742518931914269435737145554715615019477167277986261422778,3235529323365742518932645020254402597013817457435835308787814227694267,394962075606169741080377453457891232097128884036960165490544530108,3464748108804463383354695020836120986308985313820193177839443421090493,3235529323365742509950986038965977443896240205823558368616954962301630,3235529323366625296219616883191724831201606188750557784028321397101247,3235529323366625296219616883191724831201606188751443479949836903436992,3235529323366625296219616883191724831201606188751738627855016256262849,3464748108804463383354330314498149529876266502347784240967648529011398,3464748108804463383355061065316814981335368344764142382477476495282891,28041753415712228659916,27156814204506832851661,22138362966560944575182,23319386932842583446223,37782318842579989975763,37783183533708445110996,217132697329822879143329809416981101983213494182947240258773150178326195524309,217132697329822879143329809416981101983213494182947248721991919377663700947670,37782246789375407641303,37782823236932497724120,36159041238945516770009,37044484954483575247578,454574999821000794426856155,265995560072443506052453084,243023017191882102515323615,2786637968104106690309573237158820271121978620533105095978436949088545826516423392,454574999821002981101982433,2312353570588059553850206814385405702095723627595814526806790476406803112303284962,2786637968104106690308167043740517735433358789755853669947588928383418111276012259,2786637968104106690309573237158820270854331565196414477387185887212571369759757028,2786637968104106690308167092780374312390983591771499436915066446041560193185010405,430395450176852902573920998,1830658479360824207224862289912640773716317408807506136311901002761803914246279914,295012730393408147817812715,295005055845179983930512110,222468621837166408423985903,285340734207171717782721264,2436534406887480370592205853425,309508622806799680625988338,295004169302566346658435827,2535523669077701467862737900277,3070244840157482172887079801591,309521316022434159706067705,2416695930350087028163940373242,2282710795743306607825388473523075394761321264342510201072831880752012583311659771,2297882708473485950775833809660,253321700662846189651580403640247746891471339848263327070092213189916746207997,309521317409637418506408702,3050435385071423718998961738495,1267796895158452968055236776704,1823247785649636008570184426718258676475821556866446708809487377490458545715172097,2198847497360905413836845961986,3050406367162404153156858860291,1823247785649636001982340483064636629460005338180601983120949803438943866553553668,84416120105892372283584253660419347205,119369962742220972454239991630723618629469203090354192831688009053277077153256004415050502,24989077512598686292373216516952839,85080409585209414523171599816181043976,158196469005401442247471547499281208073,187505431655144624781031403424782949591966761556184414318472050251231593419759708095173386,85080409565404791746280773473163498251,159158007179786786067746673731765141107284667164303187185147869917115483916534527625581324,151278711404868149090034268351580638156993426707213,5575850609245694561698136528190170769770599182,748369230270485459867223744302907686009261301921927951,112546599326177628046681643148717228979767884731152,7307303946921127678039929751021711137560342171572425937682,1143498622293032326428185247381558152072130437067789075,394962075606169732675672515916736450194883385163299229872654570261,394962075606169732675672515916736450194883384130263547346410197783,3235529323365742450079109250389904999996484691257747525308365004526361,17039108837282381347396556389648739557519086362,243012685898154169305158431,285336157973496149828752162,14571528655056271051542967728163657299461107415148351723571864291776647924201252901678,870825558233903,4139818997736120915357194605360,4199240119621819168552352568113,4278468282136083506145896518450,111410467635,116242305844,855432395445045,890616767533879,899412860556089,31878135707108065432379,28041825482103433351996,27155408843908717105981,26270433493932590256958,217132697329811360611060744085946084350794530718345671211665820512735823057728,18595290918178687570753,280504144097781209816552261,2786637968104106690308970635398209460207510707764748834486046103912366111818961735,217132697329763636158452113222492696472209640433349180991830873012424124846921,372364058473490014717530955,459410555597559907776648013,413466503827186209398772559,84415795379310385152255009644320805712,27278937091839673830449107517371925358275603873257911298380670825214694225,285340734099217268121162579,222564426959184075242292485362549427970989917281394001294209145074698980840277,1267801729533547841065360970583,2476102544535023492533533168473,57828314479712863985725609096101286747,14571528655056271051542967326380097396477956461015626109505979695402110156977705243485,119369962742220972122969651895025538627181860082420619857982016567013735706645464452223839,10385831779219156290539107523154785,15334650573902816555840999462163299,18700085442395403825909276597779609509234345825315495745664843598332141454479821034341,23070971846237058140880956898025251054542858693585636245540041132234199259152233976678,14571528655056270889758600938295267506913528530489962790360295385709689703161177723751,187008108418734833721461788297197440637309167267446639817850707247269468376154521591534440,1778751056525423710701048826161072253765596576727277253797399092201907919979991913,3733781919437893022165328909162,302264220284728711918211947,2476177510334213595613159969671,430396040382586855653430155,166171106605341705938840546212949152687,1897354722761518309456346837180759158778966992489601133355162039513626099692917712,15643992023567615546323,122356087685462570241262071351725501402247540451500186698172793253259698303923917821891583]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 118689203789083030559503937771231448695171739542373432480625499340095228374987976650021802560028088076028126318432500409591208110154171868075008061136476722070244499378912854255022731125930139099594589947511784791333760943507700253140440225814567285197430144210153424842385713572026380493867096972999818751400271759250187624664018222179527006517283246721032395197117316527647582636004736721446370645548122454186785376102501988926375049898997332907259231440583214534077472468110067713276454249185617962048490961899240552588916775563307656920702307976806857386078813280768763842229986937242309045894010766345472026387620852076339152295720586707342008167995716357651174530341955055514233868056695297470212077134315925913532928144721766435546957150130785867133062583594711827835042779793289600084029973985025239297434808040169684940247364719044833839594045736882623920186623681749482187810050200157786217375422028826723588562824802566648092865746765276269367202871993869069735736675643589126035108619427621065254489338207962520399989586082445554272620017333727731460182542460766228925964144129086572952605806917425492540103957345459461126042752049602954097733174112946354491752754647676128716241960048675087019341176850371943174579351354652252355322946321701769922857291893311809748097099692565693762575011620700072582319151623560625115007887846285410297007158275644736889437701976922229093110684175391030800698542372550009985528304402297505266943669937673895888822351225095242493928115080325619162572160308168071932134627331126123548302163014786430325971314164754354904216885579840262433051748336102167975820044661056590309904422315869826555899523138174199735070118540875533476540111981428388407194618062630529236016134004382409232882060078814384974573625385977414080565035709623521036972441899720659699025981012144266863008995556254149909231619785550524865722014028524455220381546984397249669842258628614600368747612569603656598140356036458106830180573981271873502304034262638984807076470079432875352481503685107763162040967435838271497729699783861697008080586270536898915160397003681591030039175723454933649521351755269000279754093429292627957125147924080270573250114409101709607460178284058108412628938705805965632241643873518096082904420181737322790771947142191586003893453807417796956652275857029974229772755307628310162827946386750229121044298793433666800819620376061565384763063225358227791731161155563199353411341080580473863688480797845045905360227241996081780339086824375397140535242255313467289977285872012067100295399413520338378280265047964097150633593244169887367417588135287111165056183755060020800307167417767847276505194942665881137487232807708995162056047675041121915961102325148416855195601710135352645749019751023387343350909997509320621954824091294418888071940263570169994118590495938670755687275285659076417926981605500597042594279607067408979637174307463955868991303233984340815263994623671810696204169828863192637917165194626689046647572726470860955808291042842225713862507241262352855989533642891843681729183196423698307076117772638146827049653525465064524113699664599903074951013981571873893328683209886993688727909475456943256747829153093381551805558019754350496427986817153680013993828461704015305543720362886199442558447806474791022467300796023512993673304096070875128106448478397919596255319379782200593524386344812862489399592275389731852899465194623145048962972492296163264)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [217132697329763636559818798416476510991563727746161843249926121223567642121342,297431763182829821968078078,3235529323365742450079109250389905000158753870398349117935934094759204,14571528655056270754944057057140851175075380002573426572860597276942157849174204896550,36454189438824588596524,2416744297419720045986912556333,278651220183509107400363956967628955625705481231700184183580869231529863992624,18699966838729167731292418338642463985547504044033384763188403052629406307319825749298,3235529323365742450079109250389905000158753874025126576779821618877757,15543159564204059826856692010614443490150150993167533286510618586583074658478979994984,2282710795743306607821772642223181597685275618497660507051121797531219963014698436,3235529323365742450079109250389905000158753877651904035623709142996456,26505456217012162151048062979194167100832034867939958118066445118851569150,2436561009454392650077932508671]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 54754164154747481088192801535062062217395525501819664080644715380212418181567891579074625986068542157654727639957755244064516136921500764803852717217766837926534514755164783456048735858386816087907751655527042930291154734355417386844241398345497619968817316996605944037326870436071916147312427939530152034345761432025528984458536040674923614199717755703063704759909862263433057623508061566510067063150763912767895532798991361819601866399683877710254281956546206059023665506119111968410153810870517544638828234085608980065811155048893032795764238311097297008615913345553123998283682727156807096301355416407020664792577896934266255761615957865587133723370010326913750457508871211001946387630134215132368599692168020443141736157325885728463826001925567922679490256661905183077925971626404431134089215843731411976010921156338603542998152057454234222350585085582908234966249725588111287769834210837521216163312181638573859467394651566949704084491808681735195538670087458136473929913445623067116788988756442644665762987430941908032447993047233464600849179073824849178185279442800787233507125947879588514252039132390805281382821116514644988619100351546228514451387271044133596455899948069554175869370576094885009553607174336585894520487885074761511446613722922665675586639153759785617566491058375625558936692997637145010672445529244419260173312507567832805516273040054579402792749405594066594527654267734059921501269035456975195029633334577415861478376434582648559162620499110853940106449239463045107021419921745970224500778207860677974495988311228779317999574127875766172701199238047843990121269703813546487346390979367871387700706039173598778431189039948017312119201167897914234940251430216899898886395011918820596848353713116492519924932481077711388587362359573144635187482917694226532460899031711744220954700449763443710066790627521078068985546780784763969931947158458149261406844867648044256069594089996428028128986474405441105007149489867700566116854391071008820164167248937053395436172575430920447204471837278095054133226507070910413153011676831975421403245905000280046606397463807327358867387535106564800987603783806714704512874980978801054078923598678816946242308292627903553218062339810744555038882745770503118432994665089305580036389968965697268437861935543154040523965967123807246995532832635528942486119252183323358160461739660295645201362934749845575516818645774498981427271253408067776014121486048468033078661659784972298140940536294429683763733377914063461496987774308525095098679313392388415700966730265909459917855981868915317575205638558847962726154755322915995193171014946101336279028894142554103890017753009798306576502873374516563834879803974860451349213027878878988239543448275801068917425997670476399800708423263719774252521206730161619307427071021283940942428424208518035828113847623498133000250415403518548252853931806988619199200037071323531438)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1140481351538145740030682645361366135895017697120507431,139213472980127156596399954022987095874661098608196,394962075606169732675672515916736450214691633684415054795032548983,163510459935291870470231136093296449145,3235529323365742450079109250389912976175785506341212452496813457331834,6130610800630031894344177724627849175460535843457038472827,28272788565777515015782839121137086158239901103887556119677244445331216020,295009779274642124652566173,8010896676830637078911452999526939894419420551718704383759589204864285200553121572127945442383534,28272788565777515015782839121137086158239901103887555234197500110253774554,298632719882710292117214960,26505456217012162151048062979194101761300511765734072218153631100737345369,26505833661212462083640364048772274338369811265531680361500779716086257503,26505456217012162665993506762512247620129957716736329062647852803480803170,3235529323365742572801767424701932070351674535856078985609938805380969,3235529323366085857789232090313582693048049279919104831684007628298095,217132697329763636559818798416476510991563727746161835996076073645011750541208,811314255221706436533286180672138687109096,977878734784274205440949999062146986088229698387461529386136698759914500540172125207310292991]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 11188726705479832352712142791577521566564861303899887464300843418441871388867066764865325460719008757975859492132406035524772548573010894690307447552791837015441679587386832973640046889825594686425649263911756472577126064470894592774992714150926155558274300780722790059970587596659492137172059502469837132645776148510397414613094804015357244894477868831554316852190277715304281630342684112274645820843976945665956125589666423319570482873067578934825027083093876712524192339506137639393808193732097308322782105472407339844019589802689985160174052738550726440229064817536209147691622526695367089570127576074170477230654243506949022407194557892720528705575994858968908564427580992835245877718104351159513076058834671549148323258077884535695810679342425230993459529237178069199873009007823704261614505987806850192425491007055167643710553023585169849366439086202021348632816288125892935181102193531819563290394873888283941861320577855137011365980613244672927993075731857086871705414290654060024287159140709744756765999647622292156060351777169331803024950751317643030905122157586003800666427159610771318740394436873678066754960549691844359297676835796279309058413279759569757582550918300932987396398730193386465156375276728119480762763099923596262667713286272002928855080281456758594566077519485360559007287929435455297399494109344415714309204237962449654049905439704759830162370190656728406135943191537963189972958519688383017752788439363125205002869731537030989560138479222905578794727469183786116556807403764351328196352281249052207122141050410454090994151389019949817115818809473245948256908289309054254735838300874897773993915282830670616952964024706717088466454676348378806880564575343799946108099074143808072849374933306624668661419522338613210297445621573607370840343601768553437670054497173352854536521868604476988023666096818234030239219023758979440418017519860516313201617927623482405714973731366838883109958364542996342265480820850049282431132187795041363915095849746704997652532893725492946693532623987690087470036395921029469556613973631016506644108736623338099508832301290270270790338460298387593345652897393077640939189733809813686818741513189880018678614636244307365348426531175013959014981288068674589657161920124279467665403326304329115740194117172296919499040923339765669037397265090457581364280913893444797303229081828407752419181919492817982189106220307758370332090950668887925420121441706464343381499317994206486770224589967349749655221009335065137320269511109676177695504571891282365939025762127472252157191084429395227593496610747070401018108737458200761488987642673979574166268689036603125672382967524344407432780793807865153330885961979185548534953529485990341948713116463194497379923577030461959477018886908809804126924141391092469111663873526673421693033792249103791235294079666082785245444285289172243198302613849990828756)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [696981374102783328121069743014836098226187,14571624996794136126148898290152553520332029508523184451012605477857657248363794323476,3235529323365742512938660359628148540728743787795945818810231886371102,3109912123005168592740819753275,730414678998536768080819000676699746796266520883157408,26505456217012162665993505666073792845649869109635269956061683149750327747,26505456217012162690576293871037252822923991533953988303337215888760691173,15543129888862357991066395700812554710295488493298280074656782036824813759761180711423]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 30808234001988007260721719853230133538763181295998198449895184883470186021481629583150646927052072347671933701940078400128734726860898843479141342361607686638016301728609363474345920419565423328458108600396390986615330597434556934772393224899298647204354439101670670095134643697799737586195353119904417803318434996049593478354748053270396883797764527361742051889686903132656055842322994203119402000699102988674776104706140461095344382074013741174980336425909111611883755323672831144411713058706716245420756081843020285609334557551255863009277210936755873677666205959255908282336104598285071041529486117156779907549145021556452400637616334557862746609533936415165381314677356840144594140810472747089382164936625762396099131265900068325732578503072525425676343108448725352469900844615196349830227819857205809054866652072946488929203945634070298200788081134096661925295335784210637635079897053378601989862100100299080457232507797362114992684894214726451668353892080033974215187776771114262651457370121733725947736678204587088068420714664502887244671790451027676089340997812786010133017019031487911991110340892988468848019012441922023293321275195500192916955208636686317537935369992468951207164088070040596123125642989825359471243776026228405545776879774204025698548430237581219249643934623222902369108965691899675270763392746516917692656742214983062881955377042510773071136823200303767740883785632579657900540049308663681902922670375978142119552100969388486510211375051014198336242859818027617515969186566140960140123856003371495060282899358200017289230486785442288051899058275755570961142056672144886558328736589589053280636451328223709187831581664117498336567784004308374595236458354856449970773322228037347959063353913332508316517225454837368013631592204143948494206738674119893186446190098874538336864881792749578543220731808739010399578919163902736227515228924940714476151728552018145161409573796833828757213103864545634399028189053099343973829137002483670876758037753677887871768410496889391750693085760839184418703297759386057638833298907187373852846147989547035402072910875556567348878358858175635011620354179005191609101504173509852471637474009963064015907399458192879062801044370037630695742230655450096265190181320967760192630385653491095139087057868777245390418523454959410732886236691304167441453448667882957197407359750649194068918837752863597452197789135246354804686947005678792794472671144531002136599684147670997352197484811775926972412438267773261281158598630025367857153968388366455261994318133488094644525149526119728796265467595759260308450770105903253971277520164581182004553233249430171466971102099878012287101923928267698717709030165095175950289350576603788218719025516644392982473908493763616801279950533655415503813741473388727326421744735672466414558009870814205329872)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2436495720376169118737812445812,309521316328595360207100615,48213143994893766195760805165617242457848099814992072118557514,1778751056525423710701852295183201748903367555779119014062315807191297228226222947,119370751973737567121262544225522824815603336177928000988995316892507342637094309892905840,4248750463800889492696113765239,127329320049560440638518383555300862677755734969346028607195776595264737875355215248415653,119369962742220972343812050080065704774878302448734939686912076383085098545838185534741417,127329320138491480817201101262645280770257420167445168396206960142034776845421062327819192,119369962742253541298405649046349062680345012963637734985957742164539798984807360108616640,127329320049560440638518383558916620405892410036158387931780994932816120626163289988979655,66719158018862939312898674654079291943360287141482757602610798646772830937508922555804123869182090191,551042831841316432376081243642809417190442754483414995413688829612881024492553411342798422007273164299242,127826643523115141683026853839829243856315256621896262291241311173576387855059815270112255]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1294773700949323861924669211908571692335019948133673784439185264705867212390605120695791485983454565429205338400577926228120373982067174781272382124380628393651028386555111407589516997977426615330267476575713296172637743406349675830746788903880843561202960293964578731737692125315697421461859346013457558407054270251949930315417887732039654654575916400785053765979488619673017328692953258050129957980124483225509125758186721270869243307471617783690855789090528403115957218383208023257758262512890611446314712790009860284273061520908425732866554722852917287200054343555954644206817181815005765457162985156504996351845779287061992760094806766593525060106436844722100853369449403723473099106836609730897898142990914268965991121784836163205715826582038217355163507476911327089196843776859490233281038718922739019574280536352237048161077059783520605412591717761469257960417119186100559284159762832411173144730012932174226323156803900134522071841085837343649145491173421984731582291532650720843424156254691744558230219984999654356168574031582426253717970022381428799034032423679595620832828440279492449279553309906288580674524430644797049420138754393836445625133703947737896776762857518836999905723203760987436911329112870482976273307737249914080546473233994070363026490408277889872560466197614856561363986585852587746817292075777726635520611789832067977415768363344576740230945150342485186233086249622875376128463494210181857720685323854130914870190709137200214088782277143571591949163530917099828655396994930850408699984667841619980444827548279849297870305203877543443066588441838211744267150306848457676924580740218264656048806337159084609910493892521020884292791196431896470552584092360550405850922167480612342339189768397549934422248446433813191358459763792292402410122601497297545236937577659642818296067234094259312138881221914495984481680347814083964575235542621435882715220758212017542535360356768078219264122657245829409198598025129622753913150358859493781461455115505414461843006620743874364416532506072953797973445824815869812655152245066706360042854267850128208416260215958616091345215724394872604534410326493528920000694016560633799470625366429187679621088157970618994525402084946079759440097971991169424528784591740198178310162511258698105289578556468056187521925542617154681449235091025148452544820184247752367124168998159391798116594241231167335571838682631910730294118943596940395892856430914383471927105131937223197264617738726397151191417660590260104758591618093728321936612425091607363372994766287753022891348773020949114362251866582157017813298948490412295531867905764409931475744534324132972250817049450219911271290543368447385593402149845793446521045752507669428556202034508916643193686029936238536663512497224580556143640662688535887918057263505242239217343250382467410233887975384151269538528008472288039552509048)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [217132697329822879143476928990000665768390375748469567849619544867416088435928,204710522983212065327464264934603611354,14571528655060136312586484681832558109378006907880570228784486344857458216695766113542,253892933046530587659153431943856250119,217132697329763636560186624288336703807020155877486602740771104133925615623493,217132697329763636560284704002952120693955090087224222528522703437745366162826,31879288672606024261010,217132697329763636559818807398500332504104613453175413464090815063850526629352,1778761912365774528555968228981155635976008580955567431446521332814015083683175926,119370751973737563145573564096634993294059960460826360275318627238291128822461020226117119]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1210399924181303630278443327633653540456551045464661802933452703987368733302502083491160530370653881491075695380071403277201495554897710077015595284022439642160246557818323268095704958195045256861654846108064091579668766659153868427111995221425615934354813367356185206813064690075692144960632824074130186089206163372491641719798204998627544799967829665735985724588005147108226359926764002391812374752933527530851784480728901785219396826346934688413752263126284116408064332653540193145318045688058612353330233271527317652650637097329105348422311727153173012279946928042293564209284465751099681844476360097101488648843680135544902306529083611084991632826959874063286565870140397206677257630635202250897729824199740605434173952631278487213987436650829321759393303955147858626678080774039413723141475683516389538843358217887093171646773458698667064489550696258855148376426659937466343622947912305101785973115775174771272447802182195009362051334898555042899196312445752797720156450117476521854678913283427783037734344487127695059309695831793078626847252430854162330863962862458950083107160424331448260794488793066495036155319213061762269829552660589019479687446892987692400063807802126715978127105317403458519774311647695477759560872882252800530341807902482379321292021420443615450624903049543561636884325590233396908438274246168571780204521706147825931943193935764435670590656828797966151461265523172027117622721930204608309897686956996501483177121106123497902580021199917165860937123432995153908337658871470683954420465449613552498890188158683298127754123409021818823017003037913484226557403408269531500029756503537179918191365015878951529552705309405750259396757759588642218656348704025126040559070188324511448370466544229180135393867210862295916912110647883927198342347216853474631101614129301953086483231421129565090841611985938041950173352862259487041862743138847295607098612546973375688361861425489554847738785519586264778502106296896621285804078995927038793982304016991765008243409673288826935053495981124705049009754184986278788941233980840580045450363337672223593739105268113772226411950771468022160583981576743309061899801163300185623629078917201312359425002277624274296309913860106642824522011475931471088525955856983311527828414757023461897070683007360141482283002246340059704786588322325699329775166811530123325846669134368705326179775218922832283466592731993581030794862144217125523181208709088371817653684702412842806890782407788659989854130475656593794590546028193000736571756513662732124584632877950189724624693946571975312382145993669252432968296327631829664378724842343205333358146775681040426995992602116921763379863921212278272404298028696188390910723032399812162868065092716303064001845085405753212115979756491530587301477013530495183520382365695697482232761264507480618054459393203091855128406305608844996)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [26505456217012162665993506762512247620129957696920825953344466000871874097,10618087030104005717689111415827050538953965968881645575736,287759176592580082392260155,493258264685290105437904495,344688896076666000103139060443829077243209776208107404966909702802091818278550,33502782352260217527990,2436561009454392650077930544870,2436561009454392509322188578535,33588878675793662202545141379063627,37781165881482762674079,26505456217012162665993505666073792845649706781030171027298317348935491521,127329684596440767003292909112868867922229585693366642348317317249234222657834521652551635,26505456217012162665993505666073792845649706810744358747606287834038591482,63075432621335473783594918130456013062417464215303862753386495]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 11233781261872775523202453186149242862709021272672424785952229543390565292993345561115064540959154953691842369962232592658003830258736448302861063326384178156212913673369548211912409073433076408238481515675220292811127366078606862595418797403198799470016407550025577817368794526596793676301731370412593768904082892097620104166021817155333994369540985909963209240985668121349822253323890585741064033613552353225247519140246404960718224460646343580741480242812536320354821868996799285401328377739365376995067012454407557098477934477647922038340429208914849141379810995092256130220221267581095440143794828278689664485824164153741331603149194000961043248087313601124084134298343019737071817986957031452176152130622211350122567327150040012693425756585189661420670951909867849491975950695259305313278249607283632319093245703403088305801118476934258557226257798905097014937944522049244833539844485264590321307284891150274034769813141346926931644702221505024595089263658865719478085066524512104670552319398646295125831527350064635295628999672181332829182129109112496504716167904168600617943533633020956011610904807023544450117161032254166609393602374230551000839413631571044713091072694774303027769427615190814004023073313458782421123566187527095383008573583796264371212736652051458361635894845278344360688562951389449092237972829295056965123063072329298403279098233782507407653352681596547453560786476822037487443662318707440816408396608854561297826768935858451435609946606478839609995043626795297858620310926199958866831727328032036784081855546558138715237778736650481143017824396045097909927399439289662444739053258098732708318831293270307529880297776423695259849293385180610243449443783675134245021609816458413845499002651435430474688011062037125393192238875663144558728545642252691087317402208711938848630153274515976488150778029608192978202581273485274659798242308803385983609384699733225900833360781419281775651221218631497134839422292994717603254638239833416568132057956619308807816559002790691364249831368497553179951874663842035921989015314409991189335829253885007332152003760573326251352698369905327975994758408177176726464604949572093041177557396661225836569101157280561692760628116085748260178762729321023530497456480772194541729153970760414278355066997980321079090329799624948481060529263156577830503288302271309227986997952986556409661083454543514583187272668515246906163088625754361143440762698485553745005370332312637116004088477468336854086173808925178563763821280715177113677375188987633480589968549349592593410152144999703865160573558036386135443916903104836176518432343982792436562417066395332621012276963640522760423658169159985295285794619822031952667818409993964775377605796069258713587752235037723770860043084232626230938434599813033677091037694985367743602119132536551635755539761022683005941753835338979853159198204225483441960)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3235529323365742512938660359628148540728723972292836515423429277442070,977878734784274206345575777133203738938104531086652772842005025255865532709192948855813890086,14571528655056271051549550348945659882515498551472163224752537215241515590676621746253,309514674455893717126701227,2535598632220308216141518102777,2436561009454086264556117319966,158196469005401442246895086746977788191,4110115682525761090597178859808,26505456217012162616953648358365349378182601912220277151498665439060222297,2535603468217941781359764332892,26505456217012162151057045003015614302186218779301867645656440196157071829,2535598625872718559214879072731,2436509010442680892453385626089,243012686294616089767928304,14571528655056271024587957976370437363121837545146360695672012353516326025419211858418,217132697329763635354615265222233804335092823104258073255267496677804086321663]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 81581830397484937241961204523801806800903101562947027408530647564957221277510485446868650397731985614016994530359718864236489022373230027788568533634700924792162022979334604496268661809878082606285316716929795782202984998044999588113644160638200495977259201697766062037064097047708103068856141725249839453236321754730456223100418042414022722515719090469928938986997303091285897711914234622015579461112684399902967636455767759532485633819871404721489395805718904686571839314139256188936623451065797244065450671155312505944286252081755204623226567833065840213973915050299948676996370382131613055537089217420178293630811167419685231459331575608418079103933359088510891480078136610438893382784787642263832698183850432074938220090681236294365653352138503117133652849423680635078473779388113907120806197071328269109936477346273516279023006940298405978769295670190200115894028989408421040098878875545548419618891668429119720122326130578326594628366257548928852099580298700141453607896382315537952294652148210835335845754970500112254848135153878858036895271804152889287495454167862195345049408325704172087855938108090318354732657219466307143057436013488564421027226538374448203675481337026651963421313162645598337999847507701580851189392456522212460213535556660892176085060356283317935300244295989218680353258533136810336137431165631311020085937564933076235416866674887794865494654698733988643991729897092343478398676311279133008427748665666633032380779448970469156337998525855210184864873259282322576350615202205846178528568515488690235052147410188754290309421418407221632317690840110158189357984827973368090863949523141761723260060666133716606947281334225345576429091467558564104139400791460416627051173465296269157741991244718518302138812432499852422033166535689921195821339390549073000047309449506140834260746951195562371841338342773705321602262732725930634994597052804185231179715227536938194791637769315448767461151050924921154659235971860277694913755183723903558669457663285656210833774104749807188083031855258376623213304517365067540581191511553587345079058576816111022309934558437736537455818007670452422259194043481228095773867157938289224718790103462387575097467842890177300756419625920767576291507426401115558971594561829244581151236536186007790194011522156467936150075153237716653186627043977383576815578919191942924271482245227803549163723019423312967769110893442056011497965279199232376631442921689507590243604746936447370680492225084264729302177085127962513869428416163203725817407540663828776606611169867657814148456297442143668068980960180228307434881183704618571519491907123280681956542930873044813890026667012512284820802971300023076932560501797732536295664235325960176984073917181995580918130080232571312661815138818367736960012505996427749229486098858312497613596476863750584209567109520102787193389245127992920704968765009779490289897006379846169135526077872)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [278651220183509107400584636325513643621309083203619732226926798723659649180241,295009779743183609250079314,166173459780896679909233674677873631832,14006229272341383121496802403646021176999371406,394962075606169732675672515916736450194876130575273801977324036936,3545749223199817133236352672585,2786637968104106690308970635398209460207510707098917792974910893495184105411502922,2089885798704472254186555859790,309521315283769035771765584,309503605760785995021443922,2786653350716404942608598590741339506284220770540892757741634860695743565407380314,343784270379499467326416932057948965185690643383683938166040525858198078284635,18300791544543574385502,124345745148306702357054681209542192954663317420716481635647943563153807548117067961918310,26505456217012162592475627168281432648565751672011256221531872468046635953,159526183719609022944334748776437932978,10313790300465661395859216564509214740065254529289917615500823055224233692992623951576437464261592,4697645168452368925680614633917429460900568163466726861256922019972244235920235394537131378890792019474441184,553282576717058611482938484556942072465546401703973675223183325012025120535836813771042216184057489712127]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 13736979794831902233734731214397193606458255183245961083704108954004973598704728019063405027318979423800975688544391250211904609418652686404330424885021108017151090244658614081898922228660998427017242439806037997272773443598306519566559590558390350855388666267282205924899550590330434337575744948316163375145391133368865249385058038294203870996725630833544542252005761766231308625908333518166186290742485332027171849467749823273481230717233752798943275096707265207831258576640678873831467334463620911728953864909334748323921022583870180095851145992506102152812710964528157782240793023976474017179789713245205895395318337753424531747961278096364323099536623145022378866093933998882266343275562394348167590401534291457943084105178713406993943736963326411651013877652897016845559816836993650890843686479991180726577177977704092841696166986101441009237136545901489298524785353772737142183559911609793408203060973665253595305448813280613091309600263275743741730490986796504030657192192185173004910949170294224696812169304518274703702102428045624325392610748541059160310046516311806021079387765434390628474432010870198522981370594548753634443973930074939253160836395136286197758447381259444869158851011878638656731825030266272823869427429057817069969702876225038160157366896492808311161074192813574946909383476950700387783396595909216688192057808341527970863921640002287255191785768826899139538038065004496115799602281736867336282150263453645718586971213409004924594720826117062682474776658610915728863560530410707154186159387371096553470340420341868199813172466528927615868006977307189013692633392050405677585961615408673222390935893801374145308173397485528702357602679046822371662605491843279511070468965247756572868328231827124552820410965714084824067968733714959427636480458236253282222207392922772449921599584901671601631530778843414913623182441972808348920502780601913481117173285915616003743617882748960097176500603817969751097571944054486947372162400182260325808506157646264252841794763005653457259514798037888607642302829803855889935258000974057167333447157058565588233283442223511266476666856832485458148873893907105165656734358885238995499652594932077604087568398700380586021233517915948768074700947608681104509520769751407636108049278009622743054024235747005332088076662625723815559418677710761226878051866657290006562969846726789090465720854611746069418453293980921310847818738040107538779103120501532362016607719231774293420326126738184580999764264202163620496772201232748673444683942357110896205701295558494540878898793856619395646265983651133835851680146627882203790304878906260148898138115598485973261327784866329620832065300361484215163844257174261721043851419370742591957933993433461029436898747441631137204473130857538351452797420848852622584503866967998577532380097084383246074076136189313559142072790878721392574791984983263411668242012766084994617247493417)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1236219934611221810150358181034235354762361511324443774,1236264515272755527728561633639090366117269122737333384,14814629054277710115274484454842841022976903353019986486189955853351693541183637611815,3235529323365742503964309957049266365204396209807860627786463785706964,1043081791788897770635149300049895884226045337065596604622448083301383090240007614741984765414,127329320286730684891985998541247056179937174934765210525201182043625865507784841694733802,8010896670862575990803574041321496967267011798740680600014599326308617941975633987373438147159551]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 53579219966212902980182859976073417769909496221473668009387444809746394545615639828746239931667778208021095780187226173618869013345369326776177450138840008407684929986864050878129639810613853064681044535810437641812673026131056890688836276341335757766778403356022096662705795093376726826511162065338401548405103785792957203991810847964388615567767187451221120019908556817557145751224439246945189074572186176067593223673651184093675542338994900241094015067821404787976941585753571599894035412654941466831096608761567314620597339899975591969731586057452578635245988136517344317083507957280649985132537403463788292525542938196277704738849747236558495265445309102012284828019355952425165881682574041402860839020299359582087447904967944018539701539290180999866301537006135269533178226925199229595327131447197533620768502460914195615184137261708251040941615570593019311576106479556835479301422974237415832602935370612771810853575202838013443625327150840140662236218231084303861363691037253850352605546727298788153612308638718400512207383403672814764374346633847879708085240280350491357898455442813476670891908746360611683119657722424306080781405896877201053495366071605035405473035182796854603494252351508151896026744374968592887943876081700148183647401437288889032741183600880067304685020234339078040691811609111330762303262490789818167235023349229793678956634196644716298826267023653269041965042845985806341653945521468533323066022211336788719552583004304531273589752195121667435574241940271313372802539328512421035413669367897142362545867919928049120879287544642371875258578433706873846655858035068151999220516517271646166919296374315946508168280807504239737745842279185115940366282638333817329830186722162682022020400715147561129776857985312741894187774643993264623950255464048437514522281790848626611664392493258920315936355994833776633483280399575204540135321400258694357625086796945042929268214051099439206063160297895715918543422992128172358397626639159076743385397270696313283761944595611791240780043474248936480551643308949430940103574856850522707093791311421955491975969857138708277390264785646192122131916064852333006188875928140413522885929640722123913282832408770143575797199205473646892498874691348165741746324205782772853648229512361291216240990815127397732895412834668536609100887121181564227090298496210256475514040269552252688069949355375270595131649072887388633954362618090938270015058611660334036882337393722583380425288935752946125951621967625423384049382272624764121072176603944716150669846489040499134779426888457204741753126653614095918742857576863212210592191664039545697427514885113289456649004755097622573584718552831144990846902065502380120634586379367692526261016110608940640235909294906894793223613703902586542310715344489036939174071832676503104324284588034430022972890049617926276251036038689369244064)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [14571528655060688452295873431125048224028951223641565984118623417415949317308953552503,26505456217012162592475627168147590063754413750760503143801723935960000132,119369962742257159801194315174442819731347834916528198726562944463260776852995752646567563,18214299615672735463549388825478014610549662580812548966870166554903567788845342582412,15543129918718540433211841013321819564064157887164867335883469050177816879491240093343,2476109802223597346412715402913,217132697329763636560260225980665464479866182702931211529207374988894083671809,217132697329763636560260225980665464479866182702931211528469505225945701607201,177061643935120947444409626395814429908794038893281094126649292159763284058743323317167908,2416744297419557916401938360108,19960307724162634261576700943755196,977894649310349903234629161400802014459977044329128089215198276257788116348947275790005463039]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 53928750631280286924657774788798577375131936847835781902903949569075585508363555859631182549363760272486723788923895942801220595059642784166339874661331477187759811893090803791679858711864250401412761860796792285125807398152375644863765988481816789327027339319815819560282880388301503405463365396251878928619187692728702247382268477539845837158293384076687710036492058258386322378688803647898391743595454311759944671788037365016924852475884857612903677224048536417393167321708305881147934944024258134039433930335262299387035437291744713196043903622196528205711754643727875375602173706028214440215052116465228890092883441895236643147067069573192605554444045715291519463088912398845574123445080255906271034131842666230108721177033586596881389630547503714596148588344023541631114035097674890953983622970875933196551855965684600306942364462585514308752512835963234379322598940891792497780001261433085187703688797772879116524133064373065261966767176604042119439191758089785387288183477074687607918649850182207970613287923411073525769849630788695685486355114915190914316636640599909325477110541611964829393810789538355386771182004192434138444175757659530599747000269509584716001092533660999290848238017256973092626806552764058497057288564784369990652319385199453918593890036656776045578979512095742128017563714059490558409157825432947516753475177077485647064293828287217332897171032932535207226999363589323956987090777701079674148958709225835882196640605444175190120711137825953086124700726248720557346615226181152869685708146207814240422071474644024290070089175881391028522391053507318419894975745832640577671168953293622725505518480232829076561593221834863711009935241995087665685520245842181266445920588683512507749862634890439914240884577572413973049122929388650464137997845283982656704998002856793141751297507359506115332167061680888936053107825258228864290094745381078765164694378172111704328315700294321752667760648971994919150920279639948515902239783164088563501685557155273788764059320559995616525723573180123221680859271283098463041197216688193607823719194799310841412847291783175118968097161374045566304794782526841052734617249323322844029984254906868445550643642394260419874771929549609943024050222026519155381338479204222813700306255806786113672101158217990180926863741923032500321084363857743068842093232022302278515693114832291101736004157300483255074032145726399875711674820554896624234609021215714585211433046823192263345829500372844569370061929960004920030623199000249420570902696011838993279981228013361595955370969675473564518080652717477345487977644985668309928755405846340152020578328141613792213147992489148521410651922337439750889427651876978617595222574586662529706173038404128926670504432099240560557702642662989071096730498467083739424143435647279597722029562514040693199194)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2436561009452933263878620211345,309512165590534122772392137,1328619227213506236057356130780558743202054,394962075606169739253455805303865523096239771705061094197616896426,278651220183509107400363956967628955625705481231700184183580869231529863834029,15543159564207593561482113724869283403552643127014875316002692889624587546517065099721,205409068165896939481210929833527234137112244744116825944386889103497444842981840095472078,2535598632219749591649122281935,26505456217012162666035413129710255264955071053971717327616310502925199832,127329320049560436662815916872065489248413580751564379352339192912651264062503601692404217,79292173469370284490139539387811489861311805483519]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 186010577475067664139174341568478351210160137885583352314629524407369240524800964827800883669807492325087222560700620977109057779398166248769702284965272356014776635917123093494741050623404374385836082868942564379828204097284980748946610702724390206513987852072672797201197288196720314195393372582210023146218067652829089003409594478746654335658488316627483906930991605147894929846276836098177598806977657497476627718532593788743009596165316419292422838312926629562940925680316868442412353519250568315085659774479234812903384971045136334794960686305077667763979804075370076722489452729631111598223178735097382586955063467446131187657183045916054094860914848266873183552628470631526440127133556676802961150298099619812345793840595872711123789829394208348403810064190028624970939244209754726229773406174273737379332725315773756387229779948002053147593507067920036052902728775453709676251785143618584740644726944899017944130470579078232494406544214772148703255178288262109662973808262942348333975631370990971543207076426890011404853492580922224523049747027630122685091790662478613749987267070238301897586011489471087444206899751675382218216835835483175705838440830769994760754475601677958531589200757389660072069722423303544812162330658278396867320915549674126469055992001136601041763964803094313568193315999798892730304856299448951377580051649607005227922398063468905340679356994940669214943017221553095142607208513776342438138078113997061995498910200054811323649961773057776576825079713807494976468535776483834597639162996294232710471661113776841987604189129159017144398235287241896681708968876552460579862101006432164365901026493470468437467253572106058880206325592012235112637019624390924445573190535551155978713365701043440812718247106698045339255624301153130715510323020807784168471410063206368802410832134889424330502792184218901743963183603883241263398804019738046235293824613672697135397653562087944805074777655257393556690956169836533754395710094212006741642709916886250637836032010913159516478217155458970854610998196835928251852246021806194341057851597674465422710257169106373849989290818482845169159356367898304787821680651851704967740613389118287520124402410927417879601832187502005657459968221625843503031393237098165446289874028466941241252739135344783167302944809860045590615147041685900842476250132098154209694573263545774525330066022306266234325415538047219322834379029096132131049131164996868747508096723511756385034709396269993698958714939012982938534448649707797430920490987306829160375164373612729950826651622788273738432560360887284284116777207239072420094804912780012988526158359464387253717324798860108603584409773661637030870638059367252366376722967071413640834077394144847155799850564310753550580065476006845225372906418674202899230894272080584665588873678250542912568001715640949581990169340856736773)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [14875337457159763622937831072076472168860908515322414777640809687758000882984166550082,135406923749274460909169319,279555845880675640177380381376442129075745409833684587694714811797640682859196,279555845880675640177380381376442129075745409833684587694714811797640682859200,1815837091938447707878153207040584981550403871499318220064751817920604625248905924,20771623922597570891108249540291423,2416739460830547430605557754728,3451268135470888063455169260836614816594861211940668662266842280029083,82967494856094449565397930636747843243666048261524813457746856,163514354573912641961539791053739879338,11463944325025804908398554343401751285510007728,297431763290788651957250998,851200342829246903194142226500054024148965594940425892540529150330309883630382141471181558139472223071180,26505456217012162494354005089094240709514839750102690586849161871371463635,3235529323365742512943776016810333894647835822017736626307032121535446,14814629054277709589463370364701640154841379968240104717962805859010676953688396721123,279555845880675640177257766767396091698630860720564214164651620844484246301672,3464748108804463383355061243722776569580353477049888563664368543132649,3235529323365742450079109250389904999996445079595375068051352826342378,3235529323365742450079109250389904999996445079594341798177247643626475,3235529323365742450079109250389904999996445077176490321081974194629612,3235529323365742450079109250389904999996445077176490158947989294214125,3235529323365742518932645198660364185258802589721581489974706275544046,3235529323365742506952349653120770187766430904741529292340624911952879,394962075606169739618206744765719017061331897551330080867495111664,3235529323365742450079109250389904999996365840551347745489386751323121,3235529323365742471034485414076500069992672441398014930218350394928114,3235529323365742450079109250389904999996484698512335478678666297142259,3235529323365742506952349653120770187766430904742414736056162970430452,394962075606169732675672515916736450194883386048742945410713054197,3235529323365742450079109250389904999996484698511302442996140052769782,35340176824891052334181881830571252154266887808028121051499473840162925559,289506728549507500721617975956039697647754344923366367654179089809771261258744,289506728549507500721617975956039697647754344923366367654179089809771261258745,289506728549507500721593512900626246156885799140888073666855697923320717437946,394962075606169732675672515916736450194883385163299229872654576635,1778776386376929250680488824515880024552371335618700364122948565767037803213810684,22828138234708842007014378454247734452796529207451982156231255418202865957450487360509,343784270379499467326392412123448881407181312852074620675349690519289762606078,217132697329763636560186624287240265352245675626620238150930318238794149456895]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 5773648384168930652250010395038455637581076653787913908715932276238964110182915886383400180580401910226546200640221561476444796024389993421501030880980834542776007925399189508834578272648564526537847821764457451038259829419816942970789690716491370062627675322059291425854801185068178519793295347497671978665275433630671768208979630735429764257093188929311439764490610689659981668881671611352811851225471773553979925181559126400070414668990068076066359470885741498361778387572160666397234091607509837594083391954682425885713252307414092227629711657297102487672631467635677324229916654081885962343103087354483355552345036805096330182635692280782370202729440917438526697712036344923230162144855171569107121085299780953882379014834980717739361752156051131124101139808513011875796021054645335115769086142410491082365782286355970985819237848475635044073158818992513227011184027786109614361952304249877755782449278272260608587978524611389840607088721218459043511322514630887950826606018613541938073601492149999852305059908199014948239654878973608133399426875094155259980034129859821785720754776902273415315275722952569130634917114132839488610780882009833457662913280441556030565947751041393393864381388922861652114338355363290696632482220196756064207667400445416278388461668662713770830520729033393562850424863092722470545909309609886426930466293083237751685866124144247832209950983962891757310835323925034460294621241798832425312060579385200140836463713613186922846037091894421818809295771477772698222490980026142253911038335394634247735657070648525521012995607257032728703247063119517264529504961389412721041607565935287396512216465353798944456499745451476957198722088940572456781871542700944420422169068698444470283528467108733223887624864736297181436408362734262002430599063710172917924080987282070169717755281871520715331186411109118418250852835672830206027335451135987359114801472285068072332361722961476631134598290092283997790681697646190605115740664529579281448408743517394683970669767859193197533832107535626165466508742997966239029038018568700567302821898697730237189422461947478901544967893288649940418263869582606707419819962859208666277248728402860895833623857888935950438448759203283108406693114389261837981223037636575955566124972774328160187459906819535739362822722924956730928348557385916958035664473844597311796445482592351785386943561241227219639300825819964543137004529559834732274137367355680100822117146122233186148315698181481574174917397066214470237288620247745392963933446765522606097005202663675029308604022913158751382540515908532452396532383204023405980859400425718729810523036406157311941771493287449837763860689412254183953589276769156180009117084055621556732362737722932206204447840436284640755511253406690405937605740807710043380242444326918722649764853036146368902129478551119882855159457495280783266716761193391293308260727770845137210580260554461410368077215252233768974025774451336319230855867115497578660636811638372258662695945780783646509345700066524178107990560)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [14571528655056271051538028803814860182054809776177115383652914838415212421812207709184,35340176824891052334181881830571252154266887808026912125679859210988219393,26505456217020197895653231002244380798249566190566904859087243341724576770,26505456217020197895710104242647111663437336156585011417781130741668572163,26505456217020197895710104242647111663437336156577756829827760440375962628,217132697329763636560186624287240265352245675626610327376027847634714725346310,35340176824891052334181881830571252154266887808026912125679859210988219399,34235897409404562128126468186144436149157496966851752283970381796074122248,217132697329763636560186624287240265352245675626620238150930318238794149456905,31141076592100663127185,297422906277429148981685479,2436561006207351234392226950547,48213143994893766820230676037852828284512433403578468197658015,37581195467252119832254414274301757725880522278022269286897790842176265222350335674330985572145227055321022361016,394962075606169732675672515916737504979219187118811311750826094057,26505456217012162715093229369538220867481062802009655519046385809736265198,26505456217012162641473577012219571120556947684943220413244823644905860599,217132697329763632341459312664703912363509503996592562178438421179137503555067,1778751056525423700825008252700539691157550207177150074646556999365114641540345343]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 19707217877952607860287088348579887306735411823048691908998221722922762354415214283493290720219333912694531299879778545355017552052810056164493345862726782942843058772682648719786224838414054328282542266731726807279772825353511026824895150815198298041941088017455596720073657424426776477140111471174835798151884806845502409972568250933840230875413161669609517229820518221042183787916150837397276597014147361535490137925546275003487049402720511606220680184032620674421631961079806353354411544564018082229930822094081657039832133832823546518751117583487400738414217963657001921486460642794794151749723358961228719078541867501335252968317943102918785987535974192597229139673683156970374027260945485108191497076106911368896943288039601679637096320425025093344330383639098997091154561890938817713870774003349880439956715302057823781817832373436807991914680689421782444037735801416297468932562760834014180830620383179874939778810371285065358452608606811140687278595563453436050584925345909403372217837002463778847782338870998879513899102943955005857433224173271557442902319191485249522353287175435088271357218104914934422344329451712126253025104400585026401037522903817163292787120804025511449964385357100903768190211933871781590230258546141118203150830462417652715981396546976226599775251428360816704709702242836158393801495553098332386217142065881649032473138794720099162294190653003401018485440291387227146673151117392808134139023461597931083625875863751622226379343511665193313703814006665503161963937925760501152515234366576904929689815202785469446978104498168874436678570762977864398048796299223371321045808758944435848356965985203423086358194157211309267969098654498772859788325664583348131348722071620886377846876498828852941037033162072000527516987052325814043992651878227703079202221824826441079744550799476886622326390969177796621217628549872436268947782735324707688029777116017189027073018468077807010562893787486685092260253243314086141999194117731360186679966160684365594064756856137154251979023683258077073011670904401074342871582728148663720726354485912946039262435035907335166384721918676824030606517309266282213777683113809334517107603827294414196055437804054412824450407947909564584337487510446360554952473388485429849136893295436368204934706778654511020870761449622557425637466472027072493026583037942775622859080195082295157469143134304211909567760028961538827660398649703428468140760546152687011393276340507565313291237460733988624829610777215984480628485550716172884329464014146262713964099796973548086081563219073729169425587455571335897244508278838468584158143937215167059989879343485951760253765439840569086144553232886648681308631789209027154715643552264215274792135633858639121213133922824917827124515890128734888327536651268684162786326815229969416430228053833054015722377165779737305941342606623980898414407212587570390976122750736638251629342782086301526803881472195416895480717733162)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [217132697329763632341385731925924126103818617080158344893453721617226208538112,2436447354487362119921257049806,48213143994893766195760805165617371213283592051457695025131219,295005645690614989957918428,137757681030514551113789514374402315880849424477920,8010782595355142081720829655045977646969915890862582517170233137993419590465404078281033050418928,3060833635418071441072388486893854674497217113097153197938091152863941363124596466,26505456217012162690513434319928014579383259215436326890855623948147420968,2290121489454494844333300485585760916001701524407606316841781279611283455848935270,217135126785003200509121530307719493803107405826464455677984751494888432791502,3235529323365742509952082165193975621084892969447505285071338206064637,34125469467855913107593364798810495674635492628926133017790869576774250495]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 4264549096026419142679910804758038561599927422283610303778941732332946857334552945908307688920387420261643334507332447020864582907939864164222780823090455232721257537207248654570418972889688008538734845609479875982523381427270546334167370200942009654217091115533562114734555239009919864047266377331455298853805845509020409500506358527777622502130124779941255764546598249569353173775143370846856974450953551363422406691847615932109120002846857916030516386497837206052341053476743937516279755944159190668668300125020543159410282318827189077981289152027624207357252449392191375314250077268727517762088566783377336896202626658262558421989086328596125131801484702590490356176150182616551976636615925861598884226058127276425489802050637778603963207883376782558651022518750852780223972238036707511534907215861609275857560044518971829700602402200080219033037406728376379848983527866617897119243449824184626872444310816382561898556843987715957111927891514493019588853340346703443905989093944661524202664145153162234715320769907128079036303968636742558378025268405890140866280047612890145768118578734595230662937707256495110617534995085861057319031274820600737522134194003909125932050641705566615303650841763712509453140456468195676195473354183441254175838070136282947365495817570973805484622378850577135069753490141008428058980373166679196435818970113403317032305094040727859749272107675401864522645389234896247527797224405870151963903933841096641494214619379757509820160917924933454320598980537783693154865964872971611847630384169282611193029798146340999106640034723416056388000127762985939267794123212530702621733284084621372755831916209719059136595171284745112787784066995336701733065074997612007289133728070147624135518389861057912098161335137804268752460700464309650416629134166219699831637081708921986195910332597288759160848730908760853501459476390893157313128638781847526729947890806389496779981110244084725712969472282957324393705564825289213131421101193587729365119254660543481700604414435462966030442365293335212994206556000115025100498609377201678464664642591286564466870164843757189618341668640527932732537599203469858590039095474994296322344632920695544455475199070223884763952919542237825509312275252012828647348571075299983473806026406453942981248565382417647473014426588695871006514625081220569476324432781337316519276937867154858568967242386394195386405952210792078337793502729338160095415149212122159638220477894027886674961195789011393356836502665051442862622792321686736604257067092710796075791570532827236516819323597080253585306318869269863020607266909943655405925008592554964024317867690176901657638518091240083038177453331834573351611018496209309571761888752325027214109238155668501704104112710195426156126963475727255702241252564185527565434335777961133828444542375149725379747073675799015911425778704703900078578353967492300208121278208007582760528885373)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [34125469467855913107593364798810495674635492628926132575069011807745011713,217132697329763632341581924283152358238409563986365427278112007035285272293429,2416744296533825889122256580785,48213143994893766998636637626097813416798179584765360245502243,48213143994893766686426204846669089435298123767688299161776421,48213143994893767221644089611404044832155362311248975305306407,977878734784578082785658261862984357704894885426500313593485163542205177683005155599262347606,217132697329763636358951542884102726548817136650962566488019803856334639526242,14571528655059473744935543667050618068915489450713444358141675548447604389615720395112,22888891137942498487801674805890651315399793295672239696870014064403441773921392587135,5068864935499926451130074508875607303093978028777128557730100325183874,5068864935499926451130074508875607303093978025150351098886212801065348,341070393287999868995686531644643947178988963921026995657340969225756102029711,26505456217012162151048062979194101759971040361228079936762345388723990931,119369962742220971791470121344253390528298145336502624622733310919223968224184377239597474,1018637358129985264106456241773446771761097882731766022911252568564466894779762468501058417075,1778751056525423676140631915940163596395735797638520096688921389714268731906650554,26505456217012162151048062979194101759971040351322141770840073931181584835,217134464217353913636679330866811898942089050710508078210062679950883178869189,121361441331216815955604143422485639871760132681570137174629151292771091395857532521837028,187008351519148529503152705574306820223674674107357644078248005002036614345076799085244912,620403431254089571658619142629286757620946850263869797989107036663,537598894326882182931027576676095747562958117281518677993889482605745940356103528808033812784473722089983]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 12949061505099807599019276420094009214094818847776384587662907083339625006583488558080611930406453093878978004596442932108411037504143279686413993182570011739536507702944370616380743790898537015162334718031805279723744072617028378341566819840524005593191039689223562251120274221092620832205411979105469203755381318328464180213885244220618155691675129587637980603224837543477274504886026256499815118015731868671819974239971369220876133652837541973560986694978954019972353027753365372791219054199123755039654423512488710030550784718796447898883170352201323601418491873106578064290503369285938047294225107087382028022691577226438635240512914385334703744816023730410380103669139382537635475351382634075208801809466016829941793605924944854220681339734007980195229526970878133360454334850482609917532351710942406204568566944432016171979330055417832259562933475383453864699569740747739697201820170664319198167259827883799258865043378212781061481152074182720879858013378514555827963406852576071596583888540584490303576560722704670462472172319920661581136962949410322301928906398054453929561504842076931670556204504348438715081765928908982026998066752144901658123218000228112138708873152217209221043859119757297452892718205967306916331100171129526049337333089205414527684252291543576890723529801502480687731319848287830540957437716109302116610357044161623480974786004638984928529704181573949551571781434189873120551189688553988959245622515834953807035865113800710308530601689577430342646921638487224179872161230971008184097967654235223529422608713253235209260890895701927426084215171135808768372433273623413304654913995277098540594648876916594891708007642361779317940076941007357858533139968642143214591403425848261879694987506404026244259176005438275128126473620492785102239754756710389655313187755267789183844327984242832432375787353187074753942767549340656337753092071444322924298012670986014165552292390314576446177448818130001589751450453173295837267434635115855251886232659052479042665121442022695225745625859817826922554235126271520052049933349386191558324948492185890711956142206588569547443012055846075493259880956126465160987382804675384347395447801180531777029088738207053397781875221602084617975092564236293492189522394700369580598672065973558896817096582658400248290814723036042661319165213787445031068407820679298574387962201001619418289279046115328484785629888067071274190035254157261706829148509688632225683113555245093223019915260068581143340272058064908894433822570842749017959666307963611021728455648502080594194227096249388239431188556588479299613382742364462485469631655816006721812488700371415161333885524086367507651743270149654714241433580023624852721354776616081000657803107514080005922540420007500253360322039220184949513888253997195489747730765144668794122328904772923502919500873188476155425746510646343685756687367023766054964504422553476614880)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3235529323365742509945505006374459364247577432472037233924422570537839,3235529323365742450079109250389904999996425270135861592863590908228571,3235529323365742450080205688844679480247341157164010324287941711426534,26505456217012162151048062979194101759970959201868223169411275801509000191]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 59919867923362506507395256254868880951478352450145318293242571131800955642788099493439927574193702404271044592215339588398468669132589803851809478752877270555020133121551479564675558098614114217058505745154348407327037528282046748757831941005887114761007731568138499665698078065048755209349796453441202919915708510941568463094048683095358179157609397530772059337188871116086097593765772812374174398394211438620847384256911558248697523557927050102780377956311954924206097227743930270873741296381428461486025823337687895137846940252664612108406671319468792606159603582579368616035190489696845308659582286818554729346068096476617269436415289406167892950428845425865925494511089958584672881222296100442187871366358032530224173680689502816193074635265969801785403347116235298144918905617475058663087344130334532655950443412944937473302327767444715238775419190037349737510426342951804668980810055838229778838992514881546252376425296319123964142303223592424070563332269291424572998584374069800138828664384256629666199292369667861339479642223607353847228282180096931209405111006539273386827483976673014222285036962650799439953511515289108413290088435923916575318747919162001822812085469135785316041517009154279222894316853771187045077468041455126556847686202121024276244694211977415316920375419447265401264472673562344093621728439744759050801529598532631682535678649522313901541555333206238935445969344549407469799546561337862185572233606604288686503889275881448932922136258282238626335123267326269937007127515376040341100666808775941322107928014956742145808021620829301020883031526612251333891174896409075976098674782229104529837649715057459452115369864329035464767103124589760863241973115526551328757402889488504809132950713270031918660046671416315701614795667517151736940663297184513680819998889355828826372875019345999984256008266809921366575424020880799378277074271044536700483578032133237913284937244907496039859225125095561056542570957380787040697697827880588072143224955113209990897704929023879919164569118099642358612155865254273089292475910582997766426703342531903387453036122202827648660483249353873732287900335474363068210200859257444995945517248077208739907813633505567552233369506186771795414127722777983690352562937077112796591436066659477552631206479813008740538201389122426460704142521453634477652239958561352063449141240184642178175651071528876598726959569206899003733152543829282250517568786314486323967097527086939165324991022548738404188420253191045724512697806004913856754226367869995600828486621282037562580925284933847064834568392313935511026486208470003000295132669888647647751627275573132530460054900892606869409131260936127666516865799033154337670826374650766151046649116808278402613499233846450258243688497188694802563004558884372027146132551491806313656001378865872537563407779926669475378107107217)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [5885393554064180443818457661818511041922349455604907439563]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 460 s50 29696 (Replay.Compact.unpack 460 29696 764878250890821918206789626480111873646401773518488541580897877993070428169275476761475228988666617817344369121054364909358845656652893479260822028579636277534814957678772472354829686794025836882352026521732508123023841437538245262187584517140606307350818262755291653111132348530852492933823904456596217448626647598831732574021010185224442651936498596145443869464935450037211456148466320088742367183619286870898296065327574352189122577446201844729431967343967975163754877066834356325978482712314666867244224476608227887373454881228549099302829271524532509867554199296841104167562312675866693030740197718001726469990347437528205740519844177597384140623774522401213720472955091382284466566226643824206958216064043181632088250326668995357146804685602900805770268976881463558866946556004145363417044254399145201951952784532540526211261972268089006025471391866066212660711746569333354609643579518301499546271702445014659146368637748249634412445224762545714042107768861194132141542125345437057011051327990980707802634602382305815145508437262994116396000904618317522298224442692475418465143160901148316390688948606034995514306164885867420299296548276980385963649474532599613089280406953803650411910382876762464354554643328522164352179598962083749348730935294481528723336047964927201567547520741075707430654103525997199935162192409602842003783625676007161102075534914624253370499007674630793643495145860082537116123967017627574369043051861380134868256441826427369636978910120972711948377807539319509313471014931689831837593670363917269972208091541237214723967630117863719763384968930192721129934025966805399071756233679282404727648809611140427959363960962323017523904402505650055524265078750526728567177884596299826017309511997345534300113464292316378316703334456999677112475065599105119238843553749802136997983623053774986961456955297345597736629576591698413701914468628881218155426923813848273114494346212228463898863533210397003947599004460467955850016763124766724955868798367188571828789060420503946628073633449989488063221718922037735568376538367038066798216524985981067781464393753924721305505798695438959586416388566270290055492085412657916163951871696947412551764544576561806968893131820283868774131787183869319335114620071533057025248791830720961155740215180517450496736703078648588810057760971374373911583807492974200682086726502000295087421344067080995378470701133758929175409602273968977477379586034714405155117483717212258219002902595438515154893077760656409409948022509625410508565858119497240894740059733970768205704664728488153579431555539458116638947366576476113935152667821191342934944298712018940)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 1766847064807309214379959326416297679842686053737588503119107088596336640 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30155
  rw [show get s51 30155 = 1766847064807309214379959326416297679842686053737588503119107088596336640 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have bit12 : assign z 48 = true := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (1766847064807309214379959326416297679842686053737588503119107088596336640 : Nat).testBit i → i=29 ∨ i=30 ∨ i=32 ∨ i=46 ∨ i=62 ∨ i=72 ∨ i=87 ∨ i=90 ∨ i=97 ∨ i=106 ∨ i=149 ∨ i=201 ∨ i=204 ∨ i=240 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1766847064807309214379959326416297679842686053737588503119107088596336640 : Nat) < 2^k := lt_of_lt_of_le (show (1766847064807309214379959326416297679842686053737588503119107088596336640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1766847064807309214379959326416297679842686053737588503119107088596336640 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=32 ∨ i.val=46 ∨ i.val=62 ∨ i.val=72 ∨ i.val=87 ∨ i.val=90 ∨ i.val=97 ∨ i.val=106 ∨ i.val=149 ∨ i.val=201 ∨ i.val=204 ∨ i.val=240 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
