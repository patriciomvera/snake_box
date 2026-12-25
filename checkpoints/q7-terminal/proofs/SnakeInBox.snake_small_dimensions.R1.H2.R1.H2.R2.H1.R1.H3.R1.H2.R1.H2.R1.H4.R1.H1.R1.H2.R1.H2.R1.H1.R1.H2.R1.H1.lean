import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def a0 : List Nat := [39464374273,52349276162,43759800323,52349734916,52350259205,234555518615963271040208902,310099059052552,362875617185801,433244361363466,362876690927627,433245435105292,433251877556237,46981419022,59379265671184,59379802542097,340889143185426,393665701318675,464034445496340,464035519238165,68176969437206,354085430464535,354085430333464,420056665133081,490425409310746,349686310080539,420056128131100,490424872308765,420056128000030,490424872177695,490433462374432,94567933251617,94568470122530,367281180872739,376077273894948,393669459939365,499222576205862,376077810765863,499224186818600,103365637017641,389274098044970,389274097913899,420060960624684,525614076891181,384874977660974,420060423622703,525613539889200,420060423491633,525613539758130,525617834987571,164945268412468,182539065069621,437658516033590,446454609055799,464046795100216,446455145926713,464047331971130,499232777801787,55035859005,60404699198,64699666495,60404568128,64699535425,64700321858,494840100851780,494840100720709,565209381965894,494840098885703,494839563849800,565209381900361,494839562014794,565209381769291,494838488272972,565209379934285,283704336617550,530028768432207,565213677457488,530028766466129,530028231430226,565213677391955,530028229595220,565213677260885,530027155853398,565213675425879,31408623704,26577834073,26576785498,22281818203,3664450022650534889795930886236,66311589981,67385331806,65774129247,65773604960,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67384217703,67383169128,60941766761,60940718186,56645750891,302267762492004626020765804,274910391472237,266113224183918,266113223659631,266113222611056,274909317206129,274909316681842,274909315633267,257312835670132,257312834621557,257308539654262,556419732115575,547622564827256,547622564302969,547622563254394,556418657849467,556418657325180,556418656276605,538822176313470,538822175264895,538817880297600,560817778692225,547623101763714,547623101239427,547623100190852,543220759761029,543220758712454,543216463745159,556420268658824,556420268134537,556420267085962,560818314645643,560818313597068,552017926656141,552017925607566,552013630640271,3723878398533908730531425292432,3723878398533908728332402036881,35421874411419402932373,295012731618624758158037144,19798008903380193011783305884504219,24989077518643758166367118157287580,19798008894916531484673210390745245,2545510611620262916089027629215,2416735827854622320786284351648,2436495720376259463441191571617,33797930334414243958949,212695059805520153130821520931770077355,20528215268028465947680331072147635,295009779833293012843761845,20528215258356764188438848204869817,560802207338687,2416724952097614850520433430720,27747218134252147839170,268413411801764570440962244,30506011840789780536692814877724869,1377622546830631512793217500753061902684374,1377629194268783700511600540070574193873121,110876004579,664309614093530952748518178316784275427558,1339507599233503450331789311464524487626994,227305210955804590183977203,295005647204103766481146101,15741011936721846200185857597640953,3098711854958350607,3525793483072124966550763606288,2476175090564401213044498731283,422945494276529259482776491047184059863463389851910956849807921497,3525793483219698919154666082651,25477212356284397488626874939511138,3819169040028045667,305890850151293329282339172,2476144861367694263810946142572,560802207469938,3525793483072124966552911384947,309521760167618547120083318,309522350535486500937535865,302259497341767517918794107,309521760167585557207355773,3060335283479269315645158265215,5442024358654124405543910168334980481301483907,38075268793209763008901,3495149591802810759,38960820608330601992585,3603213990211228043,3603249174583316877,3098819629112496527,3675280381415920017,3675315565788008851,46712951191,26861305980577678692760,31583672463447323906457,31584104822205691007386,27451601799733551108507,32173968282603196322204,32174472690159777059229,33059466045735098388894,33060024498686499099039,26861594246142497984928,33945143970446965805473,33945288098829181194658,360275538129070279925764515,27451890065298370400676,34535439789602838221221,34535655966782998516134,35420937552734740287911,35421207775309989286312,35421207775309989155241,120960507810218,129756600832427,129757137703340,120959970415021,120959969890734,129756063437231,129756062912944,402469848453553,411265941475762,398071264547251,398071264022964,411266478346677,402469311058358,402469310534071,411265404080568,411265403556281,3855521139105272251,4143751515256983997,195732665831870,442057099481535,477242008506816,512426380595649,442057097515458,477242008441283,512426380530116,442056560644549,512430675628486,477242006475207,512426378564040,3927587530309964234,4215817906461675980,169344925602253,450854266245582,486039175401935,521223547490768,486039175205329,521223547294162,450852653797843,521227842523604,486039173370325,49586865893890972717527,4323948278252311001,200133935993306,472847183614427,481643276636636,468448599708125,468448598135262,481643813507551,472846646219232,472846644646369,481642739241442,481642737668579,37487819673484642947556,37487819673483569205733,226526510551526,235322603573735,222127925072360,235323140444649,235322065654250,508035851194859,516831944217068,503637266764269,503637265715694,516832481087983,508035313275376,516831406297585,516831405249010,37488107939049464074739,35422054577399292957172,37488107939049462239733,37488107939048388497910,110337102327,9318321257328607631848903578711873645540924852399116292607]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 64617384319864332278483317867621950490222373833836018391693241714732597293401810905806501774881707859357801122339402212635057656352562928594664815074690995220524320182758294361658563675129593816908463020486294916830748112676746325283974375100948159283482704985883229983870154461905198834763838802939529712065426440083711325821379739239926666449221458535231273180199987077070894067337275467869032666748636444751306039725444323480416758028675800167069624168442690336202821209687873301411612965614874842023895083988488215108016357751417198239327001810222812220074836067228191317250698123887104641861002348957525710321544580333085784226925596519829889936502592215192217069000861841100738821971622683136909588290502774698253193725338016777632793741758043873427647141814645816900890141278866711840288011645880148429621218993240369955668014126856893727502926049110828430819991380273186224949338433684942496608330792662701924058247179477102443671672667091557455622747041351926616014211653446077013445732426300025595325789861913191423844232849936976408248086471979808124472336641652722194419068645655598377523108909495818544054553380506447696567539946364398652286929221037671874176563522981226297956338025700251610489895112262191556167328575672042647560911364353101852518234317032395245315471037579460745392406650282939465113212241720052056258671228050858611077323708905168685460857377489519461113616043309873443504417134124396411358906505633406465776170207594841045705641650638257782472173528169339924443420608798658383958549347951208757902110513931482413316116813864222620419008528398993130179175295069880925261386914829761795839439357445797304432957722807897358307407057817223485591864807711036199286026803366319683104296690960047968401602252197004917128856064802633274918881568911648868432816389732238284339792874993089975010018181623698359576817292346201262781042238651666153896185473110153066123346633652114388776161530871086708450500632026623328091090256307458932574748254190225719430547961844785858768363987461828302541519061148899750879992850205146678387776031846138620923648178085419834909115221111997246711851608067723087847792195154214768229311621508859828675136460554739499144732410808069827520429490950038667409454456409842083630392641074273411315054373399555024756461958215025650716205716364030422067800617708729931805330690929622109273417732636219910647050997558367805424474158433168323660446164374806760257986087924065819029504283270365641447498101512856608382244652507682531261813980821784093042307582371842571941925524248360351665493412521163068587948600845841107096784351641866906973031179015487827825106014334583598799592683023684148680173438527480156642590419179368366411056555364568745873608029812802845047456425790415373525771509621999679854732878931072639827820804714541476751761232093761233078569341246161905118418025599157453422341891882855663683071352228253400498617814635404335620830739029342164796637754624637428955062781588304753042115382958230367908545253968670546702061384864662001400633306712398705954244891478329646923326672990708642174953487390405818771348019225328336230667071259905670631974774388561565914028180272441552725779683359039842581582922749703764763615791099053000788168758139521184541034521780385677815111331349058552155809514410659315243251215645572391310803162583732144536169011294957123171685604779855871687958922984326730653830124461972481954532129678595468523536697195206607674562272782423361234254918749588378761145031948719247883149229786588174554611518572013218907004042744939078515776566324637320164199203858341163184260101350171040014766136396157549083091628310856306352423715472467771753663013272556656213891590311781405859283465903949835212040376484495078007478506079591927426123232029292741981043423844300302605652982757793003911128680826811462119612620814487270958523705872259732185746873652275820366814516343431227257983308624090711011540169045125146058255700063653360137922982969346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [138853807111510748145712965403288394262888424837633,102284038659,10385831804612796554405292660101641,37783417923231691837963,295009779797257621170950669,424462765625871,37783417958417406104081,459429742229202728121930262,252568005337581484426898824344882745884,424462765494814,20771653708129330985201923576828449,20771653708129330931158728048382499,20528274632323753114851868757234237,110875611710,101211935295,295005647204108173386060352,3296984612469412417,227304030166014491901694532,4558164018255499846,204721639496670498505683745761158369867,3733767407458171298338078069326,696978715322273213097510593123601095463503,115708039767,4268572015819476077876124324440,19798008903380192885403207074452130,137392037979602913309452565247773716846504810681000,24989741192331213057467363187364537,1377627865365445133047878256378329244537536,33059466041336783442625,376077810602728,297428516934245598341305065,4233794912984699626,305890847827435921559163627,302266581756268718383764204,2436547708761781862111352918766,2476177510334501907366596383472,422945496777912217527615001930873996882526138113817353684905792403,111413072788,101211870101,696978715322273232442242402471338898133913,302259497341747723753034651,95841588125,658863766345693713197981289656494737462177,305895130336658291125097378,389271950136227,3188915816285049764,2535598624693243963167122985897,50825546341314798433797677342249380396866788048540855127643071,382673269658560,170160413096382637824875289554914743235,228897911658007022698626454032540235562147140860911897238883560479821099078625,297430878387738208871060451,91546620901,27586236284704917776204965656269801,19135417002885861779177225979656464938738258926,3410824931090280047803962251319907212955262693467319153019311731905535]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 58651274763065929493816310396363442406038722984957810164436119184251641240742328032089470261256372878139207236780326866797042915196341663973553033188877203282573826530325114900088937453700271705149948720059736267899896712906987807562111292645153244874458082726020623932002491269865700233797865526089913635642417992582183839259176956694302519268789406429521647534453871141391809454582630259404571000303902083452838573905564401187563555853457858376509764568180359365140392640290404240590807553399215445957803478717515585739531743911114367096899478548762377716518696502881780787744879345969136398390917340967524965286148503578293515182069248164992202932879450552309034521826851714835471025693480494080115784052453421459264682556671848534770328264472085144774324297539627576541792455252399822277763526040776422347139170707167503614296357124424134392550313164609835642730444620895756941456572715661322875017721536335594617129968636165455577500164217625016156324260156215023589681412344529206137154127522557779251692042504569549695161772312074226194285019787703074470825912945626120924170527866631427028686603424973418556974644063839874548106812201699508205094301190328770205166061151409799680316976584409475605602662975389375472123041256350865070086060120023948221485542134127444806861068412603827816148476519883590169215394680210550105958750979766262710368841577669211164235523183790742302942265937522527295243590189443784958517733621109384467863315443376955342865673711840453038469406486255303014401345411103996043786812760667689093026898698046006233759559136638605909617382493892079987629596997849997413254252498761139980510072425998464448750353691463114341603787356277141067368061900040540223542274007833834893034891986968906658222173630754162328883726014350698944506655841036294630730215799164331708244153362036476506597125773415947775500212094762285238691119809123455930800661279163998935644302249661947497164439710246679580318133341759511716435699802520621179089681403181624532718065400221535124728236176932885411061908987184027608887561900237661940963188508971945765847274348030545650240169556720501928286848378549578123988301044670805856734898435095318201883994996216841441505929224490554966048030409509997148245680036448171611234740518395543313415720337787230847292937510184540597577467821284818737257204254738433567667647706142908016841652548291802684007758583531245524227587233236875305846968847922269352024904003113443039668055086006841087246213739628419284739630072878045521945257077426200648379157166253156636773477793711209375634140760271693935319743166475268666682491978068048883742040847939295661676671740064759948925214337139835098338811796980730384000504027869302300747976855873763152627657863016861930784619249846047601917333091319650914038515298771814413395635868269391148800255831993390300291874695688272536362228772719598792731612452950974719607794257211514947812722038545554323859509608860490702916841)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [658863766345753137946644446753577419543688,225989287270827243716491022666669102225,3410844678550916067415303255631800770305231270867722944806989696242998,33060546916242468640055,112483800394,3060299007143878265346250642764,631625222361400860412625312357990850499917,77102688583550947931347103852014474576,15360886124494570832993370740918965949272279527253529406336845880743553855484890584410,305894982618590513372829025,37044485240394988852579,3367337155682124784374502790507,6204263370391092315601253070428142317878360742285605246389,92450728810796464406788692400584949464359819154871,4110107227867452187326191244729,231612119992886404233836169455600568810320664821116979415932084797264284784127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14335305964894220792008411123889781245005552611023028655170905116561889990062910382300312035886843768276531147557955664013943562987305065051849451333671570350945677294668382479932541920608670117847091966093688131298182127666759360052733090331559961728818217067613079104612988615649818263330128515456133859651793550499662945455590027308417500144358170633555155648924314822687649616742571148627045800702299075831428678039570467726927470630992045578736323803328621475672593799332970191563867669412538278459563762971956258317900383760101040413705364069581332707010877084411431805469172808856041086646527695962392596834379793964969862381839020048172392834562158895737744168536654390846168044268205018111813461350837793865345619427622836773188120049864542284403593284642048947391823218462929736186530810323914880762465555177978227531672526392456716137628841384682531035734784647537056601006745697086522002801030459634414792191165094414843545353205494043060054709508626821696065745181772496812208795019285674729844114665196524500068600781808971012970908207193479094769757237810456343234618434563368776143029931611850676367567124757727579454109073620490120723615013480543089082750279877721790046055722248990605600025294721479652590668518262084121822413351919665726471588552852932187829303848596796352023218614821881586130239013520044520663787971352528151597664541194458764482693437323698016923836847471014307139985868496770797030971487416238733150244034310512922906428776422498884228824093404648363850520984727451742455699177616805390046932236280579808635486204129054323079586154007979972872269822022241589991014089898775659360980390984279240373880246631023909098414713407072092892970352964517470029627001145478239798267692503914366188108831934421060199948671204128582621327170050008275551579208947851856282153068551399952651730346679885105036104265898631492422985069335997681983334825625456195385591273102863179697296923238298441868970488675433272476179701181680261761229777972164492018672537047883961509403290569284203170348877894563068699077761946919145459207249760971006628963520734754495676421081838194894146886989631358232909661568253026846934943818987685327542312122542364406304627717607415172163248455885013207479742904942739381250972501381219984983189242145832968268347429510423023531822523773371388290324350851311148533840215948697247714971899939725656169420307172040186355239992443191641011360776775979795358431232454777181963308145868154956890878838173715261774607601326876034345823375821935688888432432289228315781051048240327703957647728538625384161885385134219709986873979715826092067600857409922716294653078883684407577555135220549204466480504028171012530598982957572397363036078105491115484074727495891385836523106053617518680411891855655616)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [757356368455943886179440620204752427998575093108086280,275159607235239617199951386381386389004,19959802650673595657284596691277330,275159607076763946997125635692680582698,2535604669322342036312996517467,37340479534194119317205,2773248033166826051060082415318,295012141214655439283820247,766340219020616946417638670871459419720400110449760095,3297006606999295841,28042366043830084114276,116242683749,30019174585553181907322048366581606,416361670032097008052312145713994726726350133988182279278602131425,113023031266,95841327075,11285505692343544169766191274552645283064911848,297427483808464691270555625,29370187000672422627866527957063658,240600571909508486167482597028780218347,4558164019866114029,92450549811386416341421457029446006696392339888123,110875744252,44580974310447350884247232734690953861342786361343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 130466394141864798325529773017301763833108898129766858729140030572632295278167777490474255475515403849859347755674920152123190242070753964252772622653005904989749571446680981381500631507755571398034307296998172269136535064691961409564468315692128448720716932950891818420160197657670450429499223977543589121964474604967701844810445466277512944713230063940000022518484474433648604389298294444395100875830445217540061500245704846780964499114616295513820229198582301918880296197578745790699162539513266792677503370146094358818597122694105704617004998957940868852457404388415492227379891800823059954843217830171882893931232768259302874845947729974384833512832827813978065476692055632902075799098023871509153145366675336662957737923902917644423822354994801637447699357958023422385288407157198023863797971896150854837221743613005343298924453311673788133565389057989328745875458123652702601393449604250964922262137258141851935411884462010843124428927274983174705802526450647690175880941829498743378620042183025136838357038734058896399492821917820484389461537597508384530381119251990214514307227939814404461403433259808000546147653747796523271878200982995424971891124081897306584546206812091942751245538747133669299820802639081358586743154564677446253015528117800128936862256802752737898773518735779926171213647183783666891325286459619451652732565177848784237426400595154201433789052459181713999974379743269561123435093407734278340030538422206658477238797172476604109897848461279872921062038367821638708968185862601388006235857998849982499361744789163846728536152219979417124251042735725496692648228573491657378966146644238986358330142902999458767565771502504795467819298874371958987197195009485939168516354009143326722020459851982561852987068694776773194674889505133218510530437907502367658406411869039815844381601950536021189794000831565934195503466498036239330556647049033685852365668980642311850920514644295620378920596603681711020830438180913408621513100425557406878935218749772840570197656327151074537458681445724342681915557051868663081703746804839250037166973213494240581237254647469659918653325694999118593768479681698006036871747607179997639378868821013330436029372072698292249279737752358058199181034427254328713573972369734480823173963982961110239404115572094627352244755127737322049339058217712829325234096947164152682591675068990311062878821245561163464542607135990546705380745872822360674725134993689365578489465728018637941262513648650437940321984686501654714031937100347782114590954816747090816105474973210752171241148799306999926535015200112703140875743505949459362844634031434534973463324925678478013386616872371531232471164126867559239195663126186765429358517497040487186693352074857750483722915352671336239675608843506279959211784410426053232096679706535550281813805111158918674720322866959584251223336)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [137392037979598261012378450374056088659063774943325,2476109802223687286435412809832,2297893583935381533662893152365,37044485240394989377688,3060342537476944929570284116122,295010370147111172987033768,4060590835221856577763650640144,757338830213261231465166298999914469580611643438438686,20528254882109575451477268050909474,110339332387,36159041524856930900330,3545613823508074340164679440752,416361669345524038140393799247731973635423161773162289620514150793,3585227905355520340315736447372,20528145862373033989299871465904532,6204290324865878839651143038549741780157383190760004032930,4161768112786184611,114096839076,757338830213266685287633004509740993900979973692234219,4143687735260191213,46053533987158956819877684645524855769417658052946420954260541872859126271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 22887715919261538418035488262494634228846199599357075727726218663180693932848408858684543330473443817053211647865478931691709064065810031855573683910264241705559542207066520693214169676594855567063316312376125241444281165256068274611976300243070661678199131986586806988465390886531878570850435810256927986021457025675311936894733818095611930948223400143876815381970096191660374187060335263716663872295001975521539780059425036537496402963009812262290045358884191741024274562174189607841416013714956060834118749739264453391183743160232387950138226751427733415231581887673400018049154808723767904434716732581259895057780450833239465211993146761993754468600994246402958665963694470054453660128042614269362912150815760328434877094044755972763140594842957358358593268314194939933177480747281025863810276387625080463134569558583192226047517103291259374373376964308824677884874108675092030182424240951561089437206514164929773418557795879919124437264359486176565691051939060201920481923929939406831296862962673461191178806610779124698100098768619291978284868065780047549983863479574217430746737790101379749018701681421496927569465922472514290059108337046942905436131712155414918835033575261194600593937264546278187968897590127006899139994748589593897213501428220951701157313156890532742515726106280332124637934549635472852489091899392213607089455589722113445061736316995140181829397798495799309013080933847764727172382270528652603801755886883112976303702962695722058703900360783964008985036459915385850668290176454396254077677292013706907392943320235199389829371362322931517003692167996866998718434526440512094829415741121094185323871880918332860037663562369122355733202509079256249751896032094930095420790456484243558993564708540155411519748333768614058234731955489998012647501888713301484212120022249863779551836150635550242536945273065815989969669537992536302008252481599283490749780895820154602928061185280417352071825579814506058777974156048241720421800597752396495157322180906752465829929790458083137582259036680406400927260102045387443533004861075330398818529431062293010210731341292165847807497795830000806875941943756277039905576766894457560245796570009606405782912044546155700377702783852268680141080627195801999103007224102188065507977825692718140032702258792063637140893062995193995636178651698758745351592298535298347082575977708477209025259724713919686365547630103838737228667507842468474371832503974832363695162691249402116038689605086072567628302509393397234710848572661283820269710717433103113588061080042951645231480810607020166432506137952166444913013963701116973730113008387422877984795729959389878356744921682606378926306001611540705889861930860980266310493267305338654134325724749103137246714681788039467968414854035237772788642490231597935518327462730507104915782806328948765657719632673206257064560)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [285334240503047360043424286,2337458098200963729383291525664,1125515575128841728958130602754941147455775091284810278,92448587672517238465157296304827911030549357959830,372367600248352166950607513,264782796933714012697696922,30507051840999017628772208966638237,3773381483992360453135567821470,3525793483219680904740856797856,284125610047548079492995746,30506011840789780536690616122514083,2436545287220325404174139562660,34093060229596624231079,3909592909584472744,2416744296976998177241022372524,295011403236843491831716525,245917078204851666774735741612851567278,37340479921271341324976,111947717297,101210299058,28485087901599113353907,305890702469599640033041076,25475914821028758782506226741484222,25475914821033333575043103780149953,664309614093431890942956027648264696371910,295012731564508976067549896,309522350427382521453517514,37044539283590517299917,4090301396164705704361229622059,110874172204,84567300909,302264220284744117965888302,2505885644127687988262537403183,110337497904,97452399410,111410912051,84567366452,3080142315842685162934636976949,6204104724386575681544042888953876926351326758790234938170,420059349457723,3837530919917460288,93547390213187074178493496052667238472065181719363,1328619227943752234133832572466012485131088,2505894115906268958720464132946,20528145930087048698744510937176924,4125668937894861661,6277859087371746969100141270685982101618461762366561098687,11419359156883430907199793568366261349191916495,11285543770063994364965852219971980152055405528,1361291652729232089999307235295945624722396,295012141268731628753132509,19797929666753426852461062468541406,2505867516882050368063757491170,34388856743289251208164,25962742186043669686324902279257061,34535403758604379986918,110876400615,3179184782133857213496648735721,305892030166734806952057837,295011402660312362194181102,2505867516881996362251624389621,111411239926,416363075220135375862912957053806358946424010261063154402463751167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8385181720158447291673708055059898153746610996351546345604085381489863944910312862716966969184989861212302583581483545376004297822603934472652559842417996742765771956170220964390309425696388414109918349620610543316621384155179927014825713795447971919899041963851056658386147606702358133093785273264746785306349137795237669291922249938490911434764676730275329197983950980820153670251554142260234551176178933054451550945550979083238275196027442000566432885955846293612400150289501834653728230323255684450558764072817303543374377976596747208617042773602635523509817495800774978746230633373469210155893839558112272669665532298378795235388487371344707144712313291621571776838867959381125571465513551628200950371202347288552645325475924695038549990508741617609605208442003257400758825654350685931709717187836060474659697269304315146720757784250804599543574062914507901912051472368257133882416065663447329983510073144340729210832798235054526596488776014299664931611629299673174178447627804002053873604466645240843178750557083808335815369768328507192341163055225232474916624656964971142470524805109113482453822997264169843922113347734641045173037931336792454374323393592082740103604489967769123189794961768711064158091037285598771951225389924851867773052231374019692656204702898762186583247270564005091195916596957522286709920383116554266939898439228318203577244447837451124447302314334523514138764788591977289969209695404718687141003090091813393633569263160165119009707876797011494820739444192415725458572495022973108383085101429191147304660164845563807784398797801381010221737094233474750391090110889978595982258851120493460413286993946979372266366262382177840159312443976557101766033669139831181786187979599612525205355876056309379260078928945644874087369934138278456841180533223340099536041173985169809728645673523180071576430834054622460735200621789866668170109555243367543560024038215389682996674839224665711568608859840141759476495094466757229026652853926466950360388731709092255360874393421786882541481615326208229162880080670373167236504920237416591720497852910748888450982057009091632657226587871038513206208590036886787592950512744736525021493759633473275418148122448401976375483941711168514506994161596595791030002246846804995368291859274991685103840758933272528553119503338202414743666925957303988114435183655639041312206453487590494878672687298467200099374308280984699247929647754494616730291669878870939390618661564592503611998612535351654935619879819276345547929439016393920592389371607032506429714155267221639590688481385466679150682050013470781310440996648490639100100246524689561912192583652145676309180532130166636323969149250780069838615664962667507753684516542397914880869143565256465259507407557359846271181734220030189186611518337890872423237336323687193465069821421273454358421677349602827122778846064531419548496388678459395570311872303455427290758416208376547902812039516983555558188697350162693723487307871531892030676191464007647353921732989)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [86178110480,696979375635865440794415236072799187311634,5665053592030575735405916436074539641817865235,4215499005671873556,111413271640,93547390213189068020487173426476594182655602236508,3070273862641348312204681223261,278086737036176476679150797,51428221643747522331181863702356161832822072730017360528710865,37634726994360536997075,28485069856414278294740,309522350535468912777796821,302259497341767517918272726,27599103485792448584927,305894539031988820267146469,259946650843279549832830184,86177914089,111947914474,81092481654303595578169957945149955308,102284434670,86177651952,2535602259293131206185735331059,4486062474623851764,3909597298772548853,92448587645293319883486434311885038628947620699383,3763491271455589190032745700601,37044539281387735948538,32322497081878637583611,20284737199339529108391023922519294,691536856232068149970167837660586129235200,102823140609,3060342538362460707106332810499,3783455472735853074806663486724,113023687941,101210692870,3179184781248341435960600042759,115168156937,36896965337597373914378,3927268625224670476,30507289554499599320766981722610959,3873533337514745104,3873559716936424722,2535534551182082530048075537686,4486097646648499486,20771623995149945858724748496477471,514598557031712,543216461684001,3525793483219680904748104555810,168167626342667077481096016652961881379,101210037540,102286269733,302266581756145547311455529,4269924863460908330,3297006606997462315,1377629854744139937125340879602703173033262,25962742190879372964783418978082095,30505982130228837687531035611110704,103895571761,538817878302002,1393964742047372194545307803202066469100855,2476175090564401294441648299320,116241898809,1911605514727631531222955367755,115169992012,3369075193469050189,3109852876785534289533557611854,2535534551182082530048075472209,3260977809441561938,301050571450086498612485459,525612465724756,525617834433877,372358007887384040822152535,36306561434251078344027,114096774492,116242881885,3377247925271176428908278783327,3367456857047645353179303517538,36749283289817326230884,3477161585599618405,309513495017344054816709993,1399409255779554689429230941960204286827887,3477168186423909744,170156843362579415745483772752447839605,3098610698277526902,2535534551182082530048612277625,302264220284761710151933306,4060585991253355815747913457019,112485834108,3377247929994119442909709016446,112484326783,34978215694965711052160,25475914801686240834611530360069505,479409889451394,25475914766627096899847910121708931,95842639236,279293744178296237845060998,261159709220032413099564423,168166814798662282264961517011549691277,20771693258129254581605861172223376,51428221464134449860949727811846391508964431255981844127980946,556420262862227,3050362845242548135563302149524,309522350535433719812595093,36306507316255201631639,297423793991242611088367000,2416744297419774144188359220633,398071260978586,501409786797467,114094939548,19798008894916531484673210388716957,3981525156077116830,2416735828444918131146063748511,19797899906620768789679081016696228,2981114366697530317484437544357,290176290326257328072138150,4558058453864947112,25151356648453666738968737533435305,309521760131561170316041643,19473411068359431344913098601668014,110874041775,86177979824,112484982193,3733781910583041524623105072562,696978715322273208258412699375977610354099,295012731618629172310711732,20528215248681076870153557364743610,84567039419,276875449492844469414927804,279289906678977981116521918,4486097662754627007,308312833230977064569085376,302266581756268709793832385,1377625206584855772932120388746023237393858,3525954288801622707424866737608,282915355792095772847545803,16949894941529164170733114105412970889039748566,16949965757480597804431524400061878429562084824,398071261109721,57260711428554146192858,23041411559657356126802582278905307,420058275716572,85080409585204574096986162697509412321,4107661106390146531,37340479868448875388389,92450550355838868515728450211547211916700201655782,424462761401831,309517922289964944664272361,20771099040865178006999031496318444,199404727513667443779312955407941639663,162184964378319173952458463128876817906,92451130262400761287717448157292766865372964527607,20528175640647991043404181798166014,2476177510334501896364500884991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 15866558828859438071245119745449239624434477345530382447021800728717910590056128407519449956370320680382173582686687969196866226329757226942816790246211864243197969952334983159113877607592961965551530857971616296700144945809323004284627176602778807673712676496206233490989411133270351243692732669068723023088694530432199283116170571979934814736098690536153373472073808996954643988952659344516306198980700688809933494822260280942835503314562723829634488907527123908771476481956365670315019965834164394243255513896225366232393537822991184215099404441080876773349446550171707071491338773249262186931824086621361487862512432303386523926125980357473530593351242403597630360002864479628115868442753244315993331144511546370080261194757518781248625176505248439687715103925676122279882279294219150937441839503250626314941915320659084827568446416473914286388694487536300339339194320004220034227419211501997004021058807088845261948704432508964183525821256208423375049517744666113707378481898782666556971751142546466309768454747848782314154792206359845223216419503373512161695811451214690458052695310921563437597194004696639497484363819790893824725672706406093376522108179996578705191333230546716117737410188267313222840103785990297281246762753455611883432383317352083662099767030053119984798638753084402882036983064066047639622287172159992966276050799006402155985863018634712582882176003197084011884152813730650430676447636155169598525112143050997976580487510447722792177344339983626757259919573088264036474810077042915120437333618930074717317331524104183151417047641485553594451175913266907195955644396016201731306547656628174527165006540752364977973560620147011238679450638169340159896179362117298133846458100657145375295794197864070215835625129943796893212988959871871767823151137283316160215883878185206139807251256865511405268672215904068605268155822553786372087447318930504611568182948471651583400386382697410092276271443877204031592693601677743435626046343657316938511529804907634719974183562905177669665093082715014629095099828104522233094622227576283885292081828770291374219040057379018411437902855520157160405608255125144440038890044821336826012401587867702862115960184956054573763056555466691244953768871237243381799576549304930158752707686485298397381743712719749038001949066251068374209385071701909801218201322606629741587695928208625703188995908792216439382878084639967380407729009126814503787772108804240190645097857488790753459557625812999524373432655069993034578867829178457470288113020178113113073262880708490896366796406570710641798797679064791330119578933129452224425603570002298345006352792453695918120839176679247664707211680129484137245972669441649261506532857066587087245653606180096965091935680825611785188555624702477043765809238332118312443787533466247952786622436718001324661500519707552480221160719106527542389640716091126866835837554597216047713929967050782872475055251171798148508563421034817294556418421959086504275175350334463603478727283008019228177130532969245884228823986052262565993795669146636318922682918832372501259303508755079569804646214985725914626492237063473943168730137335909729336078641598084691761954604714628049638950846442515610172683419261169679079493691051600231135002148725701871077136515829260065738167465311212400631222837960137122248590029424630988640855640756669590357541288)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305894539626554149828206081,170826325673629719019530603120256785925,170161711675737259902396982686874738185,1938418523693341162266463522336540906888719,297428516916231213524131345,766337662775544839578062151176573165548823774724038166,19797761285142696344666353101839899,309522350427380325113798173,96378527262,691532202716999668798188919050690333285921,3060334074553449714211733904930,80427868042682279378929997840485326374,37488107939049462013479,1383075706306169596243650524668088471035444,33798308702757936340534,35421784280022890716734,16771559798554946729451851602696545087358541383,93547434945363846906447504788401336618920149458516,116242751061,309522350427345136446742103,29045579300823467150449069700456024,11419364617354472035496219675674420680334810719,421299991362249826912737783595505559187101679011760093824534486646,472846642585207,28883300214535773545715035251449464,19798008897335121065679019956117216,538822172090081,28042438110221288939235,16949758826588878379705581992395969566388166372,3367348039703904180576147087078,16949894941529164170733114105412970888771313383,295012731618618168333967080,9318210499984561166271027779690500296971633451443944333052,15416493386690197004341560896560894,162185288837445663945639202531988315906,2812750898414128418766790991620,2109677131709927363330956435218,28883349741809341921746410372472596,78563920677215563952787638020433305495111027269404,30830530399284500837716260341849887,30830530399284500837716258462801696,3773352469772257303688146198306,29045668445806545820994624224960291,24989840239634091834669517110910759,383169562584679498841203398722109850790496241550237495,30505942512520507714425988922515256,49818806844217484784059950680321087800638837784391638663339858,282916241343917505790713683,295005647204103766481149780,420060960071519,1377625206584826056320939964848114458828647,29371434983276348355459085185130346,264782796933714012693471083,92816639454424613038332756377514075104291562102640,3369068582705438578,124238924657035037933445530778989215924212600545145,170826325673616417588599586671452364682,691534197451449079293614622541557389369227,2505892902848324621792047931281,4060598090105047969220530216854,2535570819399428864287337062295,37931063907024174620569,170161711170597271531782439770377953178,101210365852,696978715322273226391857163640258417696671,4060598090105047969220530216864,20771406056040140319321290149994403,3723878398533908723922275442596,6228813249234230794434108704442303990462557040818164211632,1399409260080673523728956750871271148494775,170161711735139033661652505464700411834,29045668445806545820994627983155131,29046688515652914812053868636315580,543216461094845,408115665667832630333517177736148310340962254094843839899023155167,170160656485297881644686187541478514657,21156353388898562170086000859892147628305276019399371288791776952402374994456216999934043594029010079537326066082883992199167]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 91565147554417075017032540635941277209537899861743440467625445942341463025018028932710204212515746536576917126351873153467363069575225504460530097563478049107568094743098516481469017690268266573527756721974271439090256965337029556654454291439903435217887436596342217384534394518625490166768090729031370819948896505044617514296861520138797864528212617512611800428062253174416556989413570345977262236303099970836606267714994100320016542291940587749170814167264753347799773632565496137925903237479301436958631368757148360138699371730399637257671956402188735404189437773646550832560332723682774961553029398255317268850858551305374069942032628743146456455165211774769505663372434679374275045429963372938643112036207794431983078500717252798597687878646480415650597444409388554006705366697502582469401524672964985698885769572351405687094875188604478615972994459403163959723284389688443706616684727426188160804757566068723475773820616156417723390652104770610484740102412825100802988243356123250090681920766599034777894115711009828822985411319620630657749544977179121774160259260592069097309757122916786451280288173776433184220305200149031159533729279063456666864211563326661646616380002359033132182389267238817157182139015241880660299563274815750946894244103965309925938046187856907468817118666400985799732677414942248560832632672848854063297091010529605352030227218248112121904270402119090786334033230446638348202938099810621344566271313680736446032736542430360486065571071358102443384813362740611426550791119364745845836691990256045089035249774168068790088629130561647116290574338175133003649487099207378952856513389337533962927769847941731066763829729291241047231310331821347232336856757540899468565179030601449525773650045834881086292171287064133402294823700487229523078390167370504056227715599402799844472846160655247897290995834889334866220872443775451820390478946146002352688959249853455694925846639455430243459807401022552886683297685354299626922724453181795286678777795892813674154892979182580774697977300556318861194784682190418492623578387243726537085171591856881505908041446048816770405505013669279789854363473368756247182868535777313927038721920515108789932356849513322114900129478208887113365189968897112789306612022640723856656257412760840121225090180663735190987846432230981745118701088395726306184308318072213655411415443216469298867385929110867573829850279899227065705761046970748610831367609466828787663675174703099401280146671664330078349699030596706714648510855498893900027875427137091945059525748780051324826421805897562057577149859522149521526907068904275185951824687654851846959712129219561102615086760234006626432752904738237388143002687384492076361721282545687424779465645737325895775311089351790415188432547201033678133318044558797968447480935352686700836041302313837962746561265764439909387199749158940947803556148826299024739661828977100796696850858302315345605922216398331689858764346080122044608858477199495550416457044101597690079083362335596113915757795181973118339011138457882240855113454054086868133709627944)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1043088755346191081950423758447197034320266287336969787112732796983541625342149749535669133324,20771703199131434919508350338867213,20771406056040140319319091126738961,51428246235525426899163070154634223716832820258217870130192415,1393964742534258987936692394651049270190119,3119739471842978618173023199272,99599294505,11285467570081947463268044387361863202266980399,81092319711976897402439021695725084723,37045061771524626391093,44581063546094586318978779299292859477747399696449,2416732202847744537838707056707,664308280484059270060495355668404334895177,305895277316179710721007690,4090355797825615492788354883670,81092319840687598359182690191932006490,664308282836838591124717726966074468606047,3060318349957280364977865236577,3451284597145644881976825841198097236306989464227561648505783528857710,15543233682906164790610156259924816623520985910843216981433994347745483167758984061109,295012731618618159744033012,11330156181407113200252971848566998670645567733,309517922289964942516789494,111409930487,389273023881464,2535534551182082501458357330169,4161697735454433530,1897366487754734540372594634515104106162288223757382963676146260064069692179783956,9087470332275108326302838331416855,9087519874057114649233279112323354,309522350535418326652199220,408115665667829636081948471273977649904627249986776442052035715384,112486949191,3733781919438559667073521164617,3763604910925408868345191473482,31731876988162606309709,3733781919733707576647161422161,30830530399284500837716256315318610,4197788104585781587,183769417094382208865247578,696981374102783335374034364892250561454435,2416744297419774144177620951396,33798272643169490903468,4017683700298621357,3733781919438559667069225148846,696981374102832885620882680437318565536178,204716771243065565530794877637966471617,224363959939660580843625697810712182117941987250202471469114790835408834142719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 40425771053051362560539339817587513989460016944605458051588463863899916943741209879814312561020806894748770438710206277799786868336945580120647022170307129749810842845525213375645766759649465308126898800824774609262987993495092088363099907819398406991290468435415921432468556087911005805521466396007723008205510628622039958055282299576024220277963212274316298270571025227393612265852060855624816151273681436281841782129205436961385622983333942011509392622959154184498177033561601414691044371224641343531832008979297515045099525085281016249938712537434428616213350889932574735918256608777889910942239169772101245045000325260767697739324099650117692901703819802915474249047246809161832720378156872921137436880183518083547837544468719974478806593218813774401735244531533546266961589366943037747129137678386725198797684383497840876598209771435598933375980645041336204557973925464416132976736027567514969676455467312642536093921214101927267973197475157127376807743575826261804364745021026432249140514255917911155707416453570040882960679295211570187930414219787912554306187834286826575724231441092519771401862420316913630829149233441387442829669578492437507469097101143749946177731775415215613908970335380192627938677191180193317544413904398456429631718970169658609990532571678552710295162016572402769136693472773385177401705249782780819741358560994605309433088042910703605970130203289836782529839041309953731406911537210638368520016723388853165153429950067702207483698588406171785716636459108176841472582176201193331806230458209057847588247111894450347513577851008922209475546097952335277149962518630294460850611400194947795056937094881528426340047466724214135552389924485951962764264546842402609419658252051593587417020441320475954913458797103639304352462902060978564629112459870705996663516981984436869734979308785101760034583680095774569001463482365244751414549673461123038103873242803980603746660540085658098874361286111390996761594653250433826065376103732708928715132385423033932168751615302723792886876782589395687977166627899749674891673645628597463439978041179033877621865072751443698088544194666176639653656473259616597275995879709186647666814484224896889465450590496058180701734771208927761738653414719218693752903249886306035391195852127326013627059509291127878603796933275293006646849337156133997301209591042624188166314126167076515157938152133102567488470665396889754262248321563207799654453213017989463271674954062419365828735526613613346865730091485782147602536552469615109750542812207562133317954740861004764815425140877890213266936679785310253045674040698806572439182384157521087990017832295396804104616384401137561110795463489460668409057836496672787314334408311613928154107912502847959889405007701368189141462854936066181979043015665331094352963923288450550667021812048695654161645085778860087943264296640238409418330719291832025276023621725317846226395795014833233310765865824843200330820276790556102957)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [49818806844217484784059950680321087807895934494960364112552451,115708174852,3369068596664082950,2525699947904505646831986745863,295010370093067964573852168,25475914766627096899847910121513481,297430878405752606573142538,4341991255739343371,525614076338700,658865096222726593342039800743729032372751,112486359568,31436801094388406166033,28485069869609223135762,3477185776999670291,102284239380,3733767402735228284338795848213,5397422868256738511934819261056019812211532311,276871759855834542973264410,525611391984155,309522645611279106643829278,2535607087173638932617983828525,295005647204097173703238190,1109316390876112628080234275379,2535607095734369457853596115583,20771693327047029283534010799825618,92451085355980138508966853849059291881642042237658,309513052259448690256650971,280497946928769688545796828,297428516934245611226211108,309522350427276938000343846,163514516882745764719829533313758602128,32765291012639431533458,28042438072833595483027,35126762484450406376341,231612119453636459646944646583214897994089732965463163400303601895285222974374,50824025947083485856372865442533497054145174745703532517565416,113023493098,302266581576071948140880875,393668919436268,261155133526670056931206125,20527660603183197319815554921047027,1709746777008619101071976952247862382470133,305890849899091750149596150,2436546502197433750092363539447,297428516934113639766008824,664292329748109851069134687919590429303804,227305210901715207918887935]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7597394301557870974279699051064541519890132357287954564112331488862563485986436170060976207197171911702205345884485109471979109060597182437775594857105393627282927273448784441113641606135696738072535552261100921127408556925657299008094795237320972697720692549494094926888058237030392246581843917457860202953352608705129946378963312494586684568477042410744619879168130587607171281581591450265055146665699952564765077639195713932575212864385614567560869987064835096806462421636605613594123818219217569241985553611306931152013993919690147472581888288476109872933672810423484170383893791390191332231456693415388341917850638741786472012642477623886963201819907522911966083435750928519586724818401039459186161197804096546358723645974785244756764775040400125364683147630236094546053481476219138957620803066869397044695578817496212681926484468025934314319676479833694113153569397432504850846832572819771308050766684802329886335452518538459524742395373771046513772702485293089558853559830371557400220288534856713041573169997914522227120708739013364126547238179087866770154597911857956207460841671430364972403324552684001504258611589204448261246647006864804148674793335679363848558428741873338450292899969190133899146244879730754086583105619864743366468938111368573288839283011700611891527796562103554412575209247601986917886836825704685181279071128634423100916164491080693698260619848822268458972732954578870852914411650736164488597120295011185638674852807689361357799938981900511147301900553597103768982194908065647588508824389324154231821345891328525896245003871993515927952182896219049385503814852909485135836304512537874996574277427183343831329576108234687124406105000276890213474161834504833733445861399684246381436340657224380335854569295359998471492894845833237304280547816507536988845780292838941313692951991227071926708472251886940378880419527280216184081197492513114337310461916613883673940822108487668898249659828885392992335609972944815645950305231341883983879515131777661832749351483907831070880850217014834552138258343065425987675255262864716019432027279650495228749337309811611211179005058547477747318888168927286516856991687521539723042709882375540456708864103034947041038390631155139174258688421237966674551626631928967044360721674954438296151724207116938344160801768482011404748778115631753017503965070833819728358763724026215572957770029052468059701674326829486619301963292457545391650464514537314159067292431263002543015394219119599562864622255161094902786314200037163981810989527092564079024865006042600290096901367513088078666559334104043737235359836234673933474507386825410914609003139657913468291677935023625154683159955854912897339301587550377460529908703618989996173504718447100900336761000492095602608187262499932697851523794801005432844942388879949915116127484589241412153513202418484014664884407814644887624745937657994776582917479339303773288360351099021458029010455565257992425618200310718370442763785002363653885)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309522350427276937195004929,295005647204097169408271362,20771663547568311732479262788133893,1709746777008619101071976934220269733454854,32765309057829366866952,2198841458487731985228906570763,11285467538842655356257430606776038338855576594,112484787219,222465965343991384744141844,642511599809138600658772494793726065517591,261158971188027715060704442,23041728506161468258095874416714939,20771693258129254581605860367639754,2416724951358646072914939258069,50824148558701203417542954444868009834532550095629276513477958,4558172851124184391,297430878405752597983208776,2436553755013400604274502837578,114096973131,6204104729867206832427287724806826584154406805749355160911,5442024358653394139762975860643322149796226387,25475914801686683592498096408274261,3332778084201669976,309513495017344050518041945,170161711735139033661652514264283620699,11419359166854263874518985607865131012538901855,37487819673485448160609,3050387024349290319090062861677,24990394831933332597849496939832695,309513052259431098070607224,83493561721,3080135061992547499192058258810,642530209001119204771914347996292895090043,4485992062123255165,24339961183164980600140794237691262,20771376345479197524226893251716481,416362875873133381151525619525458937945121519913071532464980010425,170159115022168004117679893565305267645,11285467536179980158020959978836072547340133826,24989127028991774663890339074188743,231612120114244010840832436259244483370079963821607721449410373909556046505447,1677079670756774241360132660506202139960810,36454225337871988631022,15543226269498466379459004415222014307771724617688095124859102349335034521846641763839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 237052555366856346030777986176510236903776720507361053447909766041612897560759171657532344309701787385914374217982602251694299087561216687491352541762329347828372316290047647389878137027807562602428704083804530554252375119455037745546691887067690041275157960687297194238749553395689503688565924830139879458243366833665191684154558949812735161750805074982121156183269864688539585503734963552923502571144600130857267972659761360856385987758527236689250985409152267189202030887039492345115764732956786388833796577631850363884952729843632715925378019345888295671847437871549510602132614024143344689342195323177669474365450970555437629527046747929526090950853014966642330562005146972574202500076287610690697430990288046663700139433971251892466096181260674434825583508432873167042265476569897759228026498949930891846263016084795745332609710687442768898038163317176852429079993593003629280357573247286723981873063062933298413061412372991014154039591903941805192746622787909496827894669961946163108907284921585436071495060662429251624707812923165439729335029564592736470770337884614475928240406187653346010663384149557306083638513488454775013158960285699623709245070602722932383201759417276840655410804362228916112369768778245219190633392841161989352278407734007920230928771238675135981838197530357549708314956297811659274707406616932446192948427969380302525663700287584921478462079367790785856144661399145062824525740502068747127288186060171651938831305745985360281137247097706801065410283086284123376115862721031029585299318744093899874648517852325377032336735186520979518420839825879228360226484489087855741587210748367209682404199846317797872827150316801950936658646482306765344558621931274576680336855316047147374033508717069190365928164727534355067320198794339434169088862160426850892894482173143189229391314018199057038791606441178604900327717350476845026967026515662376622716815656869619513924430347879322070353779569885181128181726013942891272553819661635711563154267594126045407385138555295678789961416411116652253576431561826013592559360298845164174246610277953822249270008189445446729737916854439829434281807738026119443554416440140192667275470012899628970582617990345557523780000773746781339359394326607727713047618832136915191233471417203533854489890332428106278507629100879155287868331548313316316790435649182399281293206067317169193454810770072539713212257211047186513820083149173730737575624336114114731218761407456365711203853541425546707273055632103837819492041221589592264134828644810899278117499640423335789136136884857473180713867022355055447935836339029376378420787903182402732916208177999847680585129795366587841404803957462838078510614673007756852717333382917953549473981046706839219156650887192989993613644072796039475455592520732820780574574272308991438372287014726290601252513667960742590900710864194749010738635548158073567482051668853928269447243627756651712123277690648878466110624843861146)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [50825546371232100451786769572662620308114636499794004924081672,20771693319788160748506170788783625,4485992089235236362,204721639615659040896094081534001751569,20771693319791703262242343965009428,112487015959,102820980248,353229238704094218724562339149592294649010920373397021,20528274632318586909554750015186462,20528274632318587540122470326773279,696978715322273208257969869420820796483105,2232333419483010623915315594710346764363300,421299990234189413260900170234645639241436617602214180536892171813,372722132280118093302558146924827665074794785911798786375276093305797875607121,30992789678531565876401089636410962,3763492480381408776064148612692,36896965337597374441050,25962752021863695313050303571732060,30019174585550968207919423057208926,25475914821029053948445597155894879,208709323008734860515161859546731325026,696976717179873870962226688604103273817700,30019174585551263409874401182164581,279289906697023172663092838,29370187000672274981851935727330923,110339466868,102285616757,2436545286334863663240039081593,102284109448,1377629849714102355425925567254838620857999,551983294260881,302263924956694953518245537,11106756678936006862313337094586886902179079915,10466981253694809837531898367780590,3945494161643087629,6106004060973313773209519748823863540823971154554669410067,499230627407683,27451854034301254444868,3945617310974355274,2738375498203310014,409766996111284868817376215778290071201831115160001595643846895578,547623097018331,188998433762979702889397520826865527791411996407253807753493964167884032859157785656338411,94608607333257977404838627982201373196476077735972498749857679951716265718148392920572497888113764351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 59092479119648801392354721741595933241264612054578097839292354210419618224046626657023585930826601252886173216876092307184645372808881821963890143095749574340268353719721886684326482695803287314454831610182638293588392820893583806426927270310923481215325494496264230590931777723885680543556540144538829315478079081158965931947420188129827889102442278209952997981517497267196700677702195440941831128084507230035387837894690520227526369885634559665764284528252327526898279348576283629847580699879462111056268070948916352493855380823888575049705981005074119027948062921445146119347668796853045971178974034263002116998381572962950420904880721279275854049158648153344404259744236098508243267627429140650232399642448422843334926035919821853267931446189505313682707721386007743490182061152818970370603120215199993461255145792286683456965271696322962569658426625481536309879788176125964544048358413360652606117370922844842509606155613151232323767971676464616091675295394150401083859849580169314161696130767496289513350606016188932101104299129467727606143760037573375867870904789982848455647934908168315411244897822302543020155442241966023086303269082727342687924124747070108578096730846075842429621761758825098985531040890922225168714491418032596398526532942218006180288110809259019477544953863191005716978421740841862634807175823203605531467496866854399282377867594018570799876181714703233118830335396398745433554628551288646680605908025942057351433649201825751687150012479947098900315833658850141041413024782526918894496947170162563499906247857841753405886536760073306683650426302502379627959497112673478107477548174496826776776412390932358561878518184612970528052562136836349306544077220533155461851056179963550394641012866676829951033102970068929211174212980725686654218050910447713800506746956524765898743559737683518850928408630568421332423558071114447177344677690824056182402551156877273736909171191452240597659868883982776762093884876234463908780554541129780870883577000521140128165359148063551223945077210150342838508862595196714671052194498119274614158432237210240682251168115479442026105624185433952058687773214648701949685249434466774980184043565413349871534725432422077988052318819408052997441448566858504040465229009200736100078499648868657574248699719667093488916320209721293693259692358588369528328475442206408585299102005126847408732486188645249366914349651344725381514224042138878487879209527138156749701709052074169853850960631388810331744391668892713179285761273379406882605342614945197536374807563941674286036260044188908431377129518338562699849530518751828602091157922691166183799974092715104033766133241721305832869578821295959028597773484303097646846812970019764670425660338819092793849129465366524675887428673792677677852180732748450878225252948392362942396842793725663933026609516307831733957226229801757929262883433912959550339162164612837207953774418977895627607059032183857528296366221566819749439144229707154663306236553816)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [302259202175828147773614150,170161711725262117242627418276472039496,1393964742534506615845005250788481444784202,20609404308220521720150790431385682,631625224633317973171051116414002422130779,113560758590,102822684992,1236035166772289140252519437781795515836742,409766996111284868085867057437889647521471428224670562756252838217,2476175090564203125058901191003,29370187000672274981851931969136989,30830530399284500837753645079898465,30830530399284500837738251917109602,35340352038209888119504293550732223326671404821229943907725243335637248355,2476175091154787176792901364107,268413411801764535808567693,3525799529029460675010841684431,2416743088346128340199023389136,4090308651047897095822404168146,26947316234946279605329688936245422548328410117972209181384084846407494114,3801394362704341475,3289416302592263461424721634676966604048429213146908330566279043656164,305894244460654364786043367,25962752021863695295038100595452392,4060598090105047969220530219497,4060598090105047969220530219498,102821112299,696982703330798930958198863463721223399917,696982703330798930958641621352487905667568,696982703330798930958641621352487905667571,3119763651097492908273138936310,25232525905785233903358230140463607,1233272455510996571217918786228326708657985561219049983]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 258968585894507143685731354048636692367788966500974883831705233344084214578730277630429713482580867355210183605990308398040660943069578293347318158503768741466009225012183593125082907283151365111175569271554871368806615732571122497708562323479386357268778887782375026750492529837425210563086822971408571526108236085980727332991239248596238361719983207882136268357811429193390896031516922028756793012712639101955624964914708293766654833599903649652362386052639164809003630928983370009240064049467131531280848853533331179749691554980815519983168495517599218253487023284312385551931278952346738932495733966294789198471883830973108793776302299147151309109987830473519888572644031498966301762169058701895028697800601207968003831334549396422789541291073114435894529017047515137011913812522239845351173757210581582278293747834235658466918625230733939689184779727293842218576710460372614067748841748482928529524565744546146330167185033609740970456577983684091927533748590484287048171486649499059354382587537717474040209072168287187851159240774176466045421419234499853529469979541297898980208436803168574900853426869890768320490907702381754074529191964561056710884512871330373524994825978646207557265990396647732378370648774412966721433091401964875924823274916558818027278594392225916298875396304140477558191139467230808448014096286425117881930825159414820076391174423441573329921735217458671021930442109369956131788535442278800795777348745206323898360563972311052887718315967265400230017556437332381933907417452576058560542881578775954757593795604914971654668692130822410157153708854710536071029426858962693173094888277170309025575706915046387008090769052452553668786551825928145610545414030178207667088557876467077204341517955115730090063251463756205707658195208877743199788257491941106162448143835667939123755791008191605380668062534552219454409515206059836809886107479123452228368310017935731393270592183695750405137307649270989819611814083314871556702595400087156936580081974056980645755981140435079102013392922911633323725170687911201528322775136869134456138383881407433624030593721478488126445411331361053041020605148182054291657333285707921845611379228783193483547095662521225460031221018490433852169963410297481395799935781219558392747613250320246788357722625814240349557464556280031542933672448476136170742925758900182119919475759934460343137560071572391163660632708267433067509553707805652985982236381921219209048132859934425366242265608713661762037948443433790837168296953044920253267207420744775179809274506900975039195533691735412416141971893850256096938494448799687075957617035337876865439803284353250803920499278568940587219821789030042081278879315248648017733951307440103499648426334710256948155009511403179359074629858304329761891531336834636794634013284717589524456730880485494149801879676470925279711827948229535115710362273740358825402767087322753922387425843384591942621258978737166094965660)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15361034345608008639497309662279035289739715945045802910521134994064506861819807050277,20771693295606692859415713410722342,19148783571141401576415857472317993,1875132594388059270215650059070260716401368893910059451020695916368602242738760269,37783490022612003596878,2535534551182082391479542327890,766340220224993276821461339600313198351558816499149398,51428221643747521394436227165633405724317578925583305530059357,93547167260164314977869343948278128226771839920734,295010370147111160102136415,1377620548850095234133417353613191765338726,62074259806624462267864543576413251637934017759519338472286844,36750238127716932397694,29045668442178144994629058490051317,3119749143249679667988830235383,20771663547568311732479262788463410,421299992195918419849193965662631721332722848700825963999284603844,31073859871636914985455038510836677,691534861903187696137314873381043104263111,4486062439456844745,301054553586581523403549642,231612120114247312496034173638460549527731293385414499548237053922812544068590,3451289536070263407294004556818245728989565008415530949330139805035515,11419359170842678177195242238337289978905308159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5265624395454840901968894204548204342407459682148285253291536709176225987766367912133168363276100697809643281421937293023561301314672809944696071282644313285572975566400151992187147277698004799477199771801151957395568502096668083694510254208103151742736009812042225237923610376115717806467104845891608459212614261611422948513240567683707930590598392426212866649024559588473785435219332696701907520013729163782956328412385664358250276348714580426485373527805226761391420653078563475574171529045052420849476338435030275327282953932920116056962511868711151960841307599831357011425059446662071832269416458027212719338820748065161236770868570393932171492633661061347796406504202289094165129085961258524883745397925704190445367143814619550107151573042693902912660303428755030503281986292943560433401189986729702107643377440535250329951368072165661478892181483627383591823798129380499433328507707008665716057040177424817628760624260073745909562920166042466694009776808903055281760362065297735424435958811792583154379107047641571492428840560645162879916964549882391446731845693873272873175623968368103146052223616696995295102526856761168703118041888532321776333004323724551314709713635893303622512799484137410078338246295768774313983410286144347377883307454748764493866045066817821407250152730044869447660088275627737168890579113873496635248219324781851509511833231570308750295738591218029591296806132204034071068109374922733817125283287953014333020153932712213193143262660872371951258107100184668392352689460492285925171636427006230849852269081695661034620028318984465490916493932465155168955986284483710612456494706978070070940951028411421792069197363663007519897617144639011435588792688648221854962649498421988334977177703924320917103498629410294351921744871602874679407102181152719164363059935938134858889502431473469605799999317212814754346580265482493219675743857492666504542102488021071424753949567751394870787198994446286196660065042425488552004331927731592026923788073271190716155373428569491107686299902424354392685720993662032606600235144859668498813104097901266993230544354765225801940130694946231148288941771179249355983105690350628500891996324691785770412048709784497389103053909240201660478993483036869177010635766131920120475813352134663669587908057361032036707798704621639865652841778326575688968443804911969182495715244247849594133529085738261997157684077662426505118170824193639362078033429129695282031311536516105976936216138067739295177547643897808109399835314510013659906934212261931144955182363417945363622787169510797358775530738343709592009771932542739194610556146995087335704645880266896372742464507243411491244840451914665761350599360687290683022531401863587281012042591331399823748760512491165861184093354699751979553264917101038258582239766097333060267838145891124767164499912660567124299848437338604)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36749823435862002281502,309521760131561170314996846,25151356648453666793011933867191408,3367460469805146355487904246897,240610795382999845727920825841086803059,547623095970933,20528284603544798739956264507976825,6106159686415128330886613129661315715243070654413194079476,6277859094678139764565839377492882255713700962556267375877,231612120114239078344628191923022523249342244875548770344283621704921808547192,3343283533150884907691441790659226172718322670051771728455756990557566,4060598090105047969220530220415,2436527157022848391426761076097,75532120659153066004733798033167140644225170956999797583392139,231612120114239074327160469658559444223638301351029646139083839974624535162311,8544979005248924726262357879296678294972248113445986774111336144499758073086326926121862683340271,24959343699122055674196566099346853616341978881995488101034437274500214271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7238892715939170729501399878361267801082685420490238742769106645442953086528912245254709572912804013408875789437343138947373394824061532736962281893989715936452891100178041560774080948965806229529273316831747237944189069743856682735889648793268450807589045515521219770364810433764267379506512549474569516845470202429394946813921230297540685732422268966284965608330957569541802882578463916849014402445377042959354010048400962670238934894722319868386098170571979850198680628795890465645879983303662750706912209124602768266599707205875944911257598735221209469704957847938658795475323621576639035610766637476784579326611769336055827268759721608199947351405511472233575385273072249434375944421869450333843588831910971971873788792446999608216597675752981165508121195947653196302990435290774059722894519738358358280014889263815432633770472719942154922869630304526489415889716121575811745177655939568655872181099235100046309081869292117053800262368127921237751354283830094528125075316614750090443864270231775108636958330926753135700973558894070495592103082432880832904980523797798913830054514298053636615962392139303819242184541747680803659452803159557848878819771074046148549509022218087361890364750552621151046606388009386131305834664521288063426866566213480692560741489173462162339826969457428954578095632801957942008078250826029176670168804022571281247415080735839535996354550910542425356503714450613469359743161875115802079750506554327965798053894959597623644576994139556859239943018880709564585670126355602235392857731638640821135844201143984138779422449066757835466902037157120642632253938731859233229146959110868953485566650903845102409252656421783382268449540281769045708979065718279979790542565094407032810627435648442494670395057631972574579400998070051458020311751248522242182001545962838257649225577673050042977920737203758863895958436875065549430525077712655029074139857749916005795801116416568325330430791265985519331291649184778371218691593120160815170348238891679436074928131423241016564598605089284970716885912225866910050120354718600292591138286588738183455115814889268036715282598693608928609740275310763671032003414564881127131051941113768465315546208019377236167312404427256711306106382853817523383319340764206332695941149587066245416833870849110893261573984233770684914591423054864291417783064490365525853314717526069477299827002035403133233346590714915750932488736968821165471443088870610070082112841632470470186969759281581777299384375144808452864084207231597628072788735319433207235245231131334960943980016462373562594218468202702786180559261341637421704120645868806500376753705827928554283702434857197856258788037549731658856579038983746791284580648041532643918836577135965784571947969315507865414434548840146290496602660451131592751433261569772419834355860072816292048876)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4120019211990746222415688183332,3451289536271081482278711641527715726390311484451791353008811469090421,49017397630807733282843077740206831795566921967352343123963537,1377627861227328356532834381626203956031139,3451289536271081482277249426266538470492167270476090345241587345174385,279293596153924303213866866,18742768934307858792161014648582006,61873392563055205854050828025354854437512188563810723077992322,3451289536271081563095733056423987120029022600372272561677827281170428,766336932560020292774459805485778849616572795910402047]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1031021830221409279531815760737477988165517998108366375148683569992357466289712969398565252958180913845145570526942332543669772267762249679488020297214010792986549855509406997368056172792636204110043655779382861749821749234720284312058849698983227435636463666179410726412096786779522535060737364938059354666367776908845704823705614987599465248507509463177647037203489239809491215438482237925446679292626037229830155613335801079806040254416241907998182668621229154789702777912485194169816316480152264411835606484765863914479136747585210876617822760987100642766885190601162355976131445377785160787457337606958721017957370898055437431802236567365125161477595118852536488661341687208010408811473830628489450453049992268629176556176125946677729906114993411879824503351696524650899962751169396690238085013827480992173569272062493888806237802916165663976800700123087563618306415809201673560577208685351079524289638667299584433377687714507287561696314265667173432609060812745548758170550437051551649096945097741262458985253982266599700471261618095338691546168617320899326611118982169567831714342601429057638092771755580358364796759065173217981527040386357235676258619560171722062688687160110829585068161119148848239147343600291679084679390480787445207221847540071690116514746154994563863040383308429499399726788943502541180766866737763267378466999844818074102151516494176173267780111857815666556721837284437744888749884870117873262631745601160291027559754645201137747631729691126804422086068782373202417167281998066959445027714439889918522889521569051237484292210566237336121425222616767861420325962153053494912156380318508707506869197436675857080517172465223250779560100250875913871829775227295057136192382676297847183165899659131761987050024956445102685980142216694924744167252198701232254036359988796904733488571508807441596976061962382066273339133791688895742723669226565957556389587464888176695599723651916921952322069518421805912433863293586457650640667295506170491363668651854591069376121236765199589727867700895999537211851486998979803706893663359180280821909787870538897333241471678567746075733713974383653178831326346508784966698735871272328631611483081807348299673624853887357835194466013743713629275121285245372154102773510453920603486931321408553892883952335095051044585242081732214276398538802100042234024303306383327262577817504156495044297902619608268977020158100373758941625485029364799921151816223278955323771895170696161455817429625423295875045660168366037190101880590008274711174712355070610452518985439011553252290040141918531695020433269628916603234345917932806524485552117587342078024822594531130167060214363170274920106916404672657972103547998887881019462574075409254593926645101940066657790600219282603168891023374324784963637418059942975736791484)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2416744297272200191594118557767,170159926625591503810865530467783684175,33265657573978829965505733417939030,45278866785818835768846362827543844516316350431119302105671664207364272265,220752414650604752977656450036874925999732910223104980841558483643409755975829,3343382264228283603751525719852823470232530458181192542052694008705174,6277859074216715428519624971424746954756831016866104127695,3477185772704248032,51428221535970178339038266051604664719336793276209545620664627,37783490024808610935093,28072063234584859884795290085994806,421299990822679681247921115484699832932021241179338953615572119901,2476109802223759500195539104099,421299990822691653869334130241405757518170852969835975014964179448,231612120033349362905302652326036295465443159878964541054649717325225138467327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 13627023379647867635061394475611054808452580539176803175599260190423824299060815833805498586260679109679859428015079884894240299297077585454285201538837218465612850188473111162467240929119035703500943888095515549521705126115604189129247104177202713750434573346595104439324603878862853696301975749522823040767960446093882402890918178935370043327260313164532431698421089963786890956100683892466739526372561982717598665863026943994777848355521691309362378701268277102732118937339222707019596580393983889123373598299730224477389478859346846884613993204117353604100986737176588081881216758828197526196177575172551548990650070652082060925464621376022067332543952049473559375304054013060922680624477383604722215938823645937834267689955004456993943352981102193460066005927903557522096185859882551288384985311403852868852443630986898938004619481279368784686007870166872689311055130663998979601294443645207052509955176439951691452329910533174006532559593219025483334271911037553451634142851893014557107979620668273865531721852592491037636223966786426116146026549960948320408509825839691547868222315287449815580576751269002713964782937569048211900346887214377782819698404942683874029917263345359081221455346370594795399327480977081781028316547668522520921989050588224498101363094196201292071175673672124309866399141677248035012613685744215166248435645214123088102268242504104837357233739443180619090761446459184397430247797095837527892034852332424913789464815479080167217714561966862639823207165310329247802545252853761933930532250851622264692822460516941714062130243783346434845105353012199942533203556909810749098682881749664511163018888063639244762932105315264363816082396861163742938165638123454630913942814557238031456099410197549800831719075532674670037107598913039244691088231601536483551949955266227490178800858520782939964373157664426772557794560602462416840856824893013229647330438447673745670116870667841376558911341247667131628290307679774612596389609733749524864389203177257235180759902409016803242219165163358759261128946333186259472104926247659460260024042214036572553283310060579830016214532016056839878482384022339126090028781140637252661101195314814516959306572360094326927638509337179053168143286344113143617132572132066133275417967860717958389194965493237257740102962017693426525628075730906001296194442289562197610960660871374752760167355627790879300863614002659850426787791555392755093105833039884404349180129909776656044927884275633236364598988241361905410853297615484777499710702585200312899642683764421936440705488761418828710641886590925904485464535396714255776631455713210751025742800990814143672252772306594934817762984323106288604639199550529112425797165798155925953663289011375723772832941105833052026783838432869927948834127141266277466824835503287321000)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2416730997464618722010925249221,766340219020399128482315928512881170501303797709452283,15603934670565304763876751685775428904903668763902162062125274733510807821676618626047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7262128430704390307547912355319191545048193954933308989392205176487417113545925503870722213876872134946376879167780741054249327244989644152291242879512691563502630097619570907584052527890061327733233022168558489051526451623054441934742764652767109421724414941528312591913458507884114668898417929169846220895698194841085974349403270491682185300851102785284843935893401002261094990403187357599464295277673456609035239200661664966282118682555934739418310212773756178924730891496902323916818647882973679474454588100745606162919997704832099107082624954318514470206066933884062471594028797762018072777016078178323291446239885854166908486867138549902349694111216847738147774797689684172585187367130338746405526008013948988152275001678626008820740364136136508340928970817938690014783129240651708781597094803007151073009423023911013530746816850958125967031346416146902067705367922747059408003269894910101549849424033784420450514505556881338805088015625171692078742718012126961995231965213534553816107261517705468109851869703694620498131694235079588966393011153124423812484230112945994885996568126653519254592590410846487181222648847499190320901396160990452404300543109540239988884404146932843820407259732507523293387840523903200913202087693649956200514321614710467861817240355960773769275271189462205314038497056659812290910822428107670179065284817101543300016194039906191583816401878881796799496894495359288662016724042781301708789148620737562824130211590514602811551374134336509909806981598284197534928937854814547595719555629777924195477384891648563101555951297137242104014786578600939586176748393379441651081216295076758971801628464315229305836629027989209749073758095782262164615501974897900748049577590007082300161393701626866304135999078136200722782641444339901366130430006692475937539203786653893160488580909369735284243547145183861436486952995974203535184489704547373191748676493882223367474947710280435522276677090100259657518390933533719545069875948197628970583422514053996473258583624012138390006650403913232183879671406167261377923204571335094228054534827519180108742686903678568967535425610638837287711819652902509223694801342435280477520540450447223494792542825132671809045949423493465131844845360062368898584172989056682937597076170347531489799551059448108895233660088258723869076747204649394457652217438849384635684705256311570032228203778396895719235589436100633201172057788346738436968200648319857594598426561180680547122704931633382124726632540011190680947806581688118170643098783445727079251779229893562350718788732462605782091790796686066815914793774405947849966718774883441226745609245241690499392463388625630619206182990417407608312664803904325756027247743117180130640974223150640709556049109494636626092)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3410750873540890439066571035055466458782157181346965530677004150420488,125837593359220807548013725392938693609632505254456960257184355240592004269594735729882121,228897911455751468307845603541212427409547922220678050643138786843990011327512,27941356443321738079033922848264207890553372095825071511980637932972061735,302266581756215933235704875,50825031291085364484388420663584363969007907289503316032009270,510156231576418090552824506543458977632456014724040909136489002082,27941639586944657483649517851518252446408019309138937376477488319086638205,280504883805369090887070846,280461907761207161703119553095142289742804937034715369066342843745866848416934,287758586387105641174185128,20528066658397891581307948357006507,24989077562165530448401335712134407,50824148558689511404433414862386164614929391678898243957077274,26947316241528900509967836047462213249034345899615398528641868516492752179,416351425041932092710985681346784684309883011493387794171942581712,4512205704586373061370618957488946580629897322016637924829,162181069680249471591404924836478858718,1904777181023779602172291457336853030910471781739540233194546210191308210152846847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3478061992513690668508054349989106826015095014797623769763255562794898131153530310436639225387545041068064999778514426145435582360956578685168552497267224967142835506523236195742538519492217539603066421436612757523729537728647912120532754513274998806894198723748975181955402320074940500320701878517134180001060121284761489214209098938237184998460349960787555837748370675066659062652323973250295979958645978418836846317634452574482073130399806208803944544419492744546744673952825228057789459272708671780345845986751932001555846146041126522366963911093957183115209087304604395656430333979534202022373059631384626345890138381075532041038526165069410613898276849487166736211595839139917498700077628208424684449561053732767645825646397425325608849262355488912764424036071160938405933426293265459412825217381335313759454381283419141441377096802802612069217634287030590391650715195553160822119502019512532577712710724570123746512278737293563300189241635073240421056940580429306735583981814556166782712660375422290688865725193537230317429567391182866550906804674808703950102593120341425887605446198464522764392089969174716493974747930625576229401400936452137917956001771763193796621969164945813822780422814703727483165096509407937863444949891298648920172152500344794659155577046466008540107335685404540306963439306251673886496801010026266820072355832031932317809471891983344153168294904379891313329232200918823512375238695651467332901368564620905232869779343675236589698420288340874710875703070088696410513982591051836118234625820687249252736962811331291982584953156059172094938996571793431310569475227061138457010641306086719057351402371390423406366693352295266633008445244051344342333124812846880288713998728231514234590837750017185161736062366492390883104274550657701715461648055111332841551905911585879029840810133754117033390145175310182134860742021781836553921095056156561973864532460127981660762722653389392034272023765318798375845658083230811869834581892493598771932192685124905787246157692397559595979162519631928505949257451648142729359432447056929663095818012451459849922004904119128076608904110706965030375132095093902324908658446517477765950143780687133519633888277817178148398323425125183174440581101404014589972884613779941784383950842206056134955465933026375024787153718902234510418749685422688896105493858496711352245095561726918766163127614052265632223710469431511842861662803777155234258701060924941462532047202663988337398238085771818480330423163249530534114457713084798504193102881624825426778513924287397557089116986248510772746669405664839452735572891970016141878932354803805410952072306646871709493706699001149513553452599382299480095272521317508846715350292265354166078503218043254531713600371149845865295401468821747020721783421694190476509202825143526203975005775343421295894859944)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [44581063546064676173767590690349288446892356646427,305893359197098208205813293,370924477194721760204204746495174141348232683940413418430201790907315250804412,416351424992880266070242907117143221041005021615623708051122337570,5709682305686148469056449576866317194356897677,2198824531017067825437763909518,50824148558692434407708076668222571984594824244937555822163954,1154322869492225957114463392053802687019000,103082635239642016819115634367314327926609625228349494594977453323179448368530024297584407906586900479]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2718598712158178491833962286299032790998971356618693868648491939218166359694040548890303870164259257600008974423988840927839504248701754406563311957166793195688908192513174693003089158786204257433159623760229225295298678083636402492398473167023131842771918256807606702806597529126812206179447672044523479341897651443971029743701536411158901854756616078753877336024053284046709236745563579910892479308606606761885973704879013709629630826524843785555714490769555283025795904356078859049068665956469067033216696310602672855844680545219382136566689087192623300138352633453588481322490381127984831602881812016201481041199938178879035938214539708903924443701950817953918891373913486931364683963181082922692503781356108710182264574753928255033051190558661207055758586627619476987654546634012508403132871773546400687722009103879252149114450422435826315193896417843689550250166902059627575653429097513359432962901183550495414304725136430327132541467415103722885377578644841018427274058705013271027600371600295464856461482256494119655930127833826549635564092332879166737221564826446623487599677777447736213356049091404700691983263072366629517168196529281733026979926816931721939529969209934905865319620984864503401610109061529272373994446518886341611734738534076680969019962837060779473538034774467425397988767221639009051724716538268936483899709401902471129431199070985969241764315638083303912866220055195459749229627021332441968860420122485107178498164654478981965449931593144532418894850277411888376513850732146833554415671778030988829628746550543966812618514074975178350152298722837296720873422812107711010008076766491935176505064982785824634462215821090518509950267474200134808984291159779466852313994880380338087216151407159575933887498463657185198746893100966309533180882669342825660546423511860980294785084652536690508989221342864898531928134820268140125586078761361312123911324259477936516642646092284727635618153282067618879666314785301427771612612636914823455516913366549421100083514920968847238297996198647335266271815732637359383455367463987048706480058482089817328837505803472303407766791805597704989613218822522021172785805062708015225997826796204302100474515695101774301591394366530103186686784953534679637325878081952763631312134045850455178904495673922448396913274978360476998218787287175280480052062459110746063348017636370719909936337274694269259916081036640676696389430973116572448240034132785656308812981372441775772616642027213315846237942346354463236923084016621351415161365753787638378907420525454105270909124975489899774401087896970426885227551291601261108247454503014538088153334312286725379141496046868531801666592165414001160429938824884569459363519740542388471913668485752006355723570254338330954562469576431682018927433990417028747453100773357)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20528175640647991043404181793945634,15361034333847874778578064928352800392422083123241875988285091502758413364670254463145,6204119697105474727311713912527457490180658528369431722411,50824197613518807261103984549299131772377049802660440785730027,10884048717309465636845983480311356788608645617,9220190662726117958706744897315927881393259525290995661311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2526126947425195472189011656182256470418820442284027422948418778826735588200058551091422330744533777586701385300052616395988533907844958392234774125716837353768018872469269860316387288070859885494490104387604330198006291186730270230955886971276517560978795834861302491035949649275343558191887421220975110315718021998683705534425747828576817484158416355003992284042182830315131460486806390661817961583685321983283429343094451922716364519924324234725727212599282335152642359866399231392970653253220658248249219117676735183507868760174426726677376256441166468120310023902755494992523918386623283945965428618680930261061317440115936179692520181076613492773713416262204372140067461467428299467359266585827756894036261300768669566218524698056913952904032804846000680446718440336918104560645511774390313030685828976987461875591503430548858420281735530654877903449093483442228385816504650564444659283825557974129349890156989000888649152727567876831792200480211357979780917428328583639580095377790040201222127836606294745403132966525291387947863131385423461396353088616761832793602759092603710787413894497619730777327477160162536349343433150510917401787154133780445241459055224269520080723393713035741383954589361549223746102060771530920439617095771290489164064284898133024851739528614855445384987486990946731230928039737248539315326578010377793907730286616156545341714352039356377307764901944691135212714931052105397891335898909461829953242583901702035510492316870613159070785612797496101922539110909980658153323163046518303731629795292358303417440483518591877289062256686807035943465157442932941656644515698736821597814427739711602333040022478118627151675334808803273303230849928220714127172302189834079467523594330586114216711796257204703997377115028188205472059857945771239932694661539224544992464542884007481655996880688359383122910174164787209102035530321424736370202338235354186532424332475668862616665146248012224631508101217979699089150075273275586451613775832602031286763989026144021807898920987467922371111836981644041937426583841824025546320460021866489941932182373601324599721044973131801297927686556880615852827507093399965710252126238472018750801044727203440406835156284576853029480805221723471274039181112699757175986457666326697528578884778106309494162646280072400052079165922643375300928193888942710398863497349148915689142011637799168420399149452130584302659143968706468164294674940195292646077657001309424097970962381623455372557958124315089441277427784571995325190195904218723667349395204041299321867168095374644786116643904206819654401309700338355571835038508474345996825528004687191770146763745479429971626895135668444626753642085839299037626823405751158177414894092253727098100333629775474583315688992313323158663428975719007314876646627579184288845)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [255111390304730586752530958,757338828428896691342663169856132644811657331006683809,11330139849847424168029233195932877995197545129,34125644773327825432026436982999720788914092515445103057910440340612889299,295012288680559031232379605,416361669345512060402699116093936583062996313212526830102216883072,3410834795278312199175641887932859820689893773102330293067585893841880,3098610698277534687,125837957720780413026135166503724655329542665598915586389155084932943899815014080321305599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 289383031996854550033347870020373731534497750411099504409708769366839198652879798265141865718989059767158765602852964769317955142297555510103216716230609599493497993879244917084301300534339267248845472229562080571273099744439809789539157261680793351236548647595999224271064414854453477233362451407717558283585855000751468991274806429556615427950824562269113096120988062428702573654491028040206809907767097071551290283613302619743315332457201252787967580372584692825044765462055834117838215582603299169899464476977439769031732593526434167780375178626837577997176094357007611048947616431806853339302053233256730463477941978936983117553056483186156302576156125460873130182198829618030100446880955085762759774148362360572914642682158330321629559576361934001352195230359625889998501946441357929862184448567103014186898054299402051873997559241618474243351701341362741838649346674279304661451008142242047542770875477854072931196131875692997517951779126081947785761128428455337767152894023563227030148283667770668845687460914544590094123993176545485820324589287239407156410535954284371423569820633363552658634618789450515053834707333782493863947449543241957935863637557992528904888792038578550249698184648105255434614101913164267254825119365930248301543215199207494621181391187400536297089426032744293663867529055191604361942845720370930942177373297019432118917063232595640723190597170991630680293013212593310316586045970885853368830732834939338095982650696514022539022357226822373953050330516554166535515813019866261007372359491273873547971335992153692001423423375631854078620699164015258218554464540738837480890962374148639761986941168108602842845548491326619112888171393826613863383277238395733640022958693414315563836098359710232266985365611580619482926536016983925798327788429170415165320732822556403928088997062472655279986202491513296129174868401606487155701145575261691562346761213123735028873960130023577992193524908838848189187609925339787243055653134076431639178950869918115007507678642079799259095387607912033717906760043339527778509266817015260163735000663737137670953274012153313515114294925601270642562252902040977108918262943291588445244228015474616826984058545582655183040484930556069784120739759233215977522661732690876504998273131405302470686996010232814875052705785629706905827457084882204760480779608857029465962056369697220540768117811590701256230487322073091125930635036944632139282873401098454668623830923339800445138584958056670872110713044215908150007596425719510851872556242651475925702815238759530927980493853081835464672422723513333925212070979794404486561471605851573950281061309818712057823277729101164546243007278334593361882017328719761267786528686978573392409632679149595693361729627312054055268097154590060862859988214053242347907013)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2476146073245245059220046986347,26947316241529503185303198596437967753549074578418394011336780978162941036,20284539115630631654817051710471364,285334240503034159461448901,20284519308590003088732653324483943,757338829365642327879629522834467106296121556890205612,50825031312053894787242741142959149411389869356561902139784670,1047162329793320558231714410807948260795159936311018396894872592611478165111743475329608367615]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1561084525104107958271602026327647228345588329709103164002840002422393700233856225894098835925674240866649844702599475002647593433453404519842227458809508375496230135304765882450824868300003871864599508815413840179109050685168799258929598329991195922181180518994766073983938985207013223210105426850310729171324570875418191957545759585656041847257946989159033181943063679245844248934552717190358845741103572890496680088454987448655363836265606075471871689905454781507418529655308839810697612847215834478941014783321243030985654525708849112171663593597483529051952830111306285160485044215011641061612029665071767475672871826525588708849418073602419311739207088848771576422820032259602890946413123824351543506802814426271472806910300219047494895982720242629783229724324802299099875693532934806566622055449532211078636715434137602099460744827311095474348534854941478439107093924481020576441003422241100522299234741453968632822134878263585158126824207307102989568286577559779409119881793254812778275391878188541296783372937327383340315344853822407674583675405016979344365510478023495733598827219408889754776645075612939822059715341112125872620442917657455381609529860101368042675951262291083440062632163538155031946469818521345631269073731481993043159785233214754775460260582998184793048825371266791708155035209064328328842574147377357479098839376076078578620466196084916588235019917222618850848371718363188734226645469340916461185935195763274226444696008600667149127768584821123356176076884816890422085942781154532265009497968433038494851196821892522699863718274296558840893831723690515575044342609307280105109317539248130845646942649356917257309481116954536800526566699287060465971658971021097894784916303551196197527668594685642190505415654127661582391880080136383400789817560914455268403089558304586913103911981600606917607125636617584560199469755945515251697713176720417460868118389231704955213510363957819567079976538012013064546390586627181555892660563217989820176783163282437449510103153361021191445916504871640592642777302805813022593948526592884774832551609702269123616615783016297514048488182600597362099436332055165936665653807419056841586946306776242225736366687319058067392466846863618181985099683366137646851686319142480203546556691129993302457974022792896109837290016918942296626041699822519369899712869980869454379503056878090791581219587077911940771919477510449568494958508956804514749538810462073172160628286918340573744634740825464958283839868962409372790699385260139940116813714423630448556202824136662916241752225075923743682047323272464040913527125338228864858828939099020390997405483186598970801285893346184393409954771718586485995494111742282357748562574289021567209450938896237421490234150941007752929783454050163945)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6204275343010720965812519579902008484352365494740387282471,6228810256079591262602577222299411855252805479567363161773,295009779833255616561430211,757338828652018481526649582305324121571373988698832684,50825399194800092757858770120204152571505349569381098805182365,3410834799697735126825954845764875943516189882851134940040498336677866,70273874351598560546216339410591368563651574878114088615538633254013873067475101999203430877146955775]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 49709741134466409403660725670539178387787499965798160378918081010422054548867770928051721837021663397061448317176877425535724942444800833603433445259745982251924947260466504870315056484587973469464355285595921633471450506094403360400089901092543766014702155631348142409076818091612944584437801581726413960584665041266217243935934864995912626658136760384464295427674622066774681324812210357801359518596315345969316863709767442042500840645436264739045068669960299839254980760904949443548148623451805275220362658715800911382283420113626603201711864656083555548009842481387996731926127743992057713101907344027176401145911097381744164634916637057962614995328186527755511936277276825245603944247918735610984625906372589737535538399744587688293610637997862456635269420243349499267860556584859599787189591872769685767316916452368644814945773984309529156603523322017624931333933109164217443296809120450531350954679540469487293752072112591099001908635556856240271373472138977466888142260428625014354821315358986119575512303562254634637208832720441655903348811010419481339169732703400624557638150696386930333891510621601487817797898849293586951456948142548185544545252479423455062639950704998002938103194494256667591240819684903920752036916474751931703007526463020644799909157659734085150310310960485259464705992418065255096493801881971776862401100608938325235212830647649729759165849763919899909333065115476282499945314367996472789020752450232909954886724153423473376721059081820365478517397346914256947372451211275394967337086165404087963813109068931216164530154265212362452035706950043717021709364439681457364438427185220055872072608222697937708207655312841722901003736932561974960894095430617097507406733833012576671580161875066417496448395397204560046378321553441142082725699749728819658298917577427950442443098399493435497529573599912401400347156728583659764306979991468202481552361909562313621339095806904735543614432054011121061540735029177331416924479492043124896783642077672500933244079601036676560524065286763258563749837626167042174931332462303718830815619897752242123451644466976779660588390256397433792011411344736201539471197947042982386634859318437477415782303011220394780952210696674839735737051749583295736549980230216494816830389391179319286011851583355298739518754083660957351242978638630030260753683392640784664211805093639441478221787086337783603590542308806010704541019545186605054048357414099792825917755743174443463199579209829942963811398226510898009044588223637633679772101021976412199982980394742220671828332095569691199485255112806929901187437762586062735032329316185782076984290604586339068612954867920012247258841932135647891272714855522844103286786230056071095684531066180369650637235305340822374488188)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [92448587454699303142414937726578691934236617654357,24989077512599129068293972283932758,25151356648454109568912897619574871,23041718632864447039367595415978072,4485992062660526170,6204281327494550437419603030656218190780520891046320586843,20771693327047029139418804737720421,15361071409029656347620607541347571103585108205440476782847435958982436320243207815292,20771653705707346338470061759676542,24989166711986083212767897655885952,272501638120484695302162548182414770305,267202713473161289217785989,3981659311526527110,3981454773641166985,4269898481625088138,4630221644776751243,4053725682061688973,3981632903651672207,4522100060757835920,538793986900114,270832001112411451891302549,223669134248026608568680602,310729355677684741332582558,223669134248026611790430371,23762252784846697709735,3404994012746760362,393640733720747,3404862071351427246,551988125057199,302259497341730101502034097,420030623596722,3404994012746498227,302259202013680962824388788,393664624672949,4630186451814727862,4630221636186816695,4630252422512394424,228505427714204695943626941,309521907705524744099872958,309521907705456574378950847,309521907705489559727784128,309521317409670403855237313,37782823437078512812226,309521317409705596817260739,309521317193497621741453508,309521317409637418506404037,37783111678449780801734,309521317409705588227326151,309521316328595364502585546,223660869926533203548225743,23319405004415965118673,230928150518874904297455829,261155133346521670568657110,261151591571659518334746839,261155133526670053709988056,2436547708023749857408210190554,297428516826132819005358299,297427631382417280946880732,32765309020433084530909,297428516934219210062250206,393664624476383,464033369702624,464033369899233,2792555049549381858,538793986375908,538787543924965,51425646745904501098175856460644049279212939711536076971491560,309521022117447701052932331,309521907705524752689807596,37783183744840985624813,302267467199971058545213678,2416681425306701300229326782705,499230627217650,499206736462068,4089714909279240437,499205662720247,499222037283064,499206736527610,4089706112112345339,499222037479676,4197854075283456253,4197854083873390846,295005647095979992025809151,19798008888871312018718887296778497,265995560072432523821072642,295010370038993982719672579,295009779743183624014020868,295009779743203415223320837,297431763849446150641565958,268413411711419864377475335,302264220284761723036844296,302264220104600132871078153,268414002007485336626479370,23319477062019666854156,2864630235773354254,3405097392878207247,23319476941064797864210,2900667821904904468,2864621438606459158,2864621430015541528,4053593750060941593,4053593750059630874,4053730089503506715,2864621454982070556,35420937519715296002335,35422054412444897755426,230928298092827493973868839,35420937519720664711466,35422054412444897624365,25238064575053739508016,25238064575066624409907,4269788524017238324,4269801719767384373,4269858894374060342,3080695257157222711,3080820601482789177,3080809606366511418,3080809619251413309,3080809619251872063,3080829409655308609,2436495720376169349639012368707,2476109802222318075600459645252,302259497341747719458079045,302259497161586142177214790,199496669594856058086801737,3675247393647804746,246650385541165439238979915,246650385541165439238455628,3675383749735203149,3675383749734678862,3621327334833537360,4269845698623717713,3621327360335429970,3621327343691907411,3549265342749098325,3621327360334905686,4269924872050852183,295012731618479604097106265,4630230413755826523,4630230414831403357,4341991236141728094,4341982445419250016,4341982445417283938,4341991242584179043,4341991242586014053,4341991242586210663,4341982445419315561,4341982440587411819,295012731510465797989482860,295012731618552189046374765,285340734657738405886181742,3008628865952399729,3008752011254710644,3333031001673384309,3008752024140071288,3008752024139612538,3008763034288734588,3008763019256349054,4197792503169237375,4197744124655583616,3188915817355166081,3008767426697642370,261155133526665655663477123,285334240503047353600983428,290177175409486957806535047,290177175409486956194087306,290177175409447373775487373,229723652944902799149253006,309512757039468324679860623,309513052187373504032686480,309513052259448694551626129,3909313615106949523,3603317359604122004,4341995635800752534,4341995649759527320,212689866983696452170703740038838632858,27747218096864454394267,297423793991231611942420892,297422908439403290253017501,295005056800169633320157598,15741011936716975845384022949904800,37044485240390422315425,297423793991231607647453602,28042366006442390667683,222468326815498380091081124,252566706857274159915996392706610053542,2545471920533690843164086780328,551988126106026,551978998251948,229723652836627264711311790,267190906926366589356523951,3981632903651869105,3981632894524866995,464018068881845,4053725682061885879,4053725672934883769,4053730070981460411,3693398124621808061,4017560536474141118,295010370147080373776564671,3603181003517247936,4053593724558262722,3332927624226030021,4630116081994842566,4630120481115095495,3332804472480743881,2535604668584400202544489120203,3332804476238840270,3188895999033885137,3404862071351165396,538792911585750,538793985327576,3332927621542068697,538783247909339,538787542876637,3332804475701969376,3332927621004280291,3332782485469413862,2972595670350053864,3332927621004804585,3332804475702493676,3404994011135885807,3404862069740552690,3404848875601019381,28632319499235529212407,23319477062011076919801,4269685154086535674,4269863279802073596,4269685152475922943]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 108025273073081315622358520390306908439345282243416370988324767090402764949387790614186760767355822128515287078879746324368069180257632017600610168397738992865404251112273977383814261476734044224321809025071929419018642490973034495483814176864051287391177793771077164438035588937723115136406486167929381151516313325169512777965752429881476915271939618769972328758328396078747805582464160445666893601424799165059637634112319778280098702090838879214502948121629740856679678685971694541272854265927833256044303474609581622486875684120375285228262797607361227731257136706858516248797369005606871483928985283485667228977512207073184891512748718465454477827257520210348688777469365364776434015061412925000275243662840932141255603093684453464348376755814918645469079789467564957233083606045063858961162801362944180030012631612557976096598283683160436837623053732470949420938908849073319120514177841496132561330440010075581819323901680605791030888360008150665363043312648160853455289936918715561267427949355593085482967861140067848283601022319027084236006321776434359639151246706934665517046321102749362750580196708810883379156461580687722917143417577777163063781887228345022614714432369327717656525370403266667049527559908523793389309908578158484808646426556439733952550404776289249411714330535527731960113983933418790275094436007990234495400584665663215890626170834601927402015205756773356439372856761314035878898727936887464199794503172971651022722414094039906626210276530034752390916137748714989058374792018230543728372016869588837826577701703543156973818588529099162079155453847947194475553868084926699542655618625713717464246012541900475030998409679095021165454347440374881754733589127037177568358747375059616070929130623186497174340491812742691760791000279456221274721529802951020572160429524196196555738799876330545120802741501106658096666553555734696473823317736988767327422523262456207951637666272158509553729755664285622718485651936059004127083422126917405638876788615726107652591821942577318696989928594515319480026974798598974606843471778404619034191080813750120768361547200259759501820940348684831164120240034961789769831104219782282461181428855101764854377334301936099053913207270096848934504989752606371455997755473663765888287541536609370277336831589595896370847453007544765603102473248449508747265491535705626164127564634969977161439574580443817883736147284407459918945865343099236312049261551119573223638124897093128017890740292587866945479491334955136009347567093005622602553356296316540440809382770183200266520957653436844031517608392142027615888679982128643155735636551808366209714395335273405280539937974022318650158825900723609658638200166036203754304242777678939748848152559960330527041183471016204012578226039727247570628425285849794003789424003522236115109798025596050279191401964722901404463017094165814282618175694198862723528614711307956840037561680234560228818181325178725586803371991438741330170778015949646183660168045846664333775112342709905336128556387706352720270135399611213131234588073209584610765705558024708456029729577754395452147421074998115222756524279964035015409877950010740029681021802603414446214087185238330638389163812536441845058149902100941567214070936977377945966360269066736842310701467622179210042921466050231841783680055647843296634400403836420036140719067246722457538540702201084938312477348192307514142052787268020775095856558652290015544498213232526824900216327519276148410847108857576539507795605066130106137866333487202665313763789351890836999097967823597882228758069529677701144244722367256108992558728473613052001760705814110059143969544778483921002976830091774473483210494073498723615477181755647597509128937954552398252408745)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2972595670350184962,229723652836662449083400709,2972734208815284743,4269801718156771848,3188924613448319497,3188895999034016267,227305210361250248761164302,2972668251002520080,4269645570057323027,4269863273359622677,4269828106435838486,4341859285082718744,2972595668202570266,2972490115086303773,3188689285479154208,285332469507516692287603233,551988126630435,4269685154088370726,4269863274972070440,4269863279804105258,551983293219372,302266286428166768788062765,4522135245129925166,4630252435397296687,4630195229383737905,4630195230459314739,4630177654647833140,2720363305428075063,3332927621541675578,543190958162491,3332927624226488894,543181831356992,3332782482248188483,393639659979332,3332804476239757895,3332782485469938250,26270001170362353861198,393664624542287,2720497445846663761,2720497454437581395,393640733786709,543186126324311,3332804476239364697,420030623466075,297423793883118828311495260,3441097576556479071,2720497454436598369,3909562122722034274,3909478559836291683,538793987555941,538792913158759,36159041524852363838056,538792912634473,34977260665727725257322,4053716875229282924,4053716884894990958,4053716884894925424,4053716884892959346,4053716875766153844,4053716875768119926,2416744296533735757756079850104,393668919640697,3405128185646039674,24989701502078774816392750805172859,464016995140220,464033369768573,464046254670462,464046254604927,464018068947585,4017674902057992834,3801475731665142403,464046254801540,4630243625345499781,543186127372934,543190959735432,543190959211145,2972734221700448907,2972734208815153805,2972734221700055695,4017648513778926224,33060582938434899657362,33059466045701002936980,4341859310316307094,3909388382434509465,3909566512447046299,3909388382436475548,3909313615106949791,295009779490876475122008736,3621331733416985249,4630120480041353890,310729357425085795874423461,2468265076630241959,2972668251002389161,2972668238117487275,2972668238117618349,2972668251002782383,3657351735416799921,3693398148513088178,3693384954373358259,3693384954372833972,3585294140304999093,3621331758382006966,4197796888597250744,4197618762344841915,4197717728323453628,290176585041570624938754751,4197722126369964736,4197618762881712834,4630212847609856707,4197832090420265668,4197796888599216838,4197796888599282376,3405128181887943369,2297817413343613631101566403275,297429992853889096216691404,287752387290181798286279373,297430878297604634275168974,3188911411792462543,3909388381897638608,3332927617783055058,3909566512445014740,3909566512446980822,3405128180814594775,4630107283754336984,3333052994590622425,2476175089825666591841894122202,4197618762883678940,3332927621541151455,3332927624225506018,3332927624226423525,4630212839019922150,1366699607661374076953018563919732565230311,1238017419540891642218832249579,24499978430414692041454,200705153016839109544198897,1361291652729142953475165527324097362215669,309513052259184775252427511,229723062036479717364351738,302259497341694917129945852,34388766627288317182718,295011402660274974500733695,22138254743830445441795,309521907561374354469700357,36896262505542622790408,16949894935543094375345382219678689982805885706,16949600934240587187717700550112375668002964236,24989800474418070210788005243405070,15416493360085563678317877480801041,31141076592101200380692,309521021757150937992020759,2416744297419719823870529913626,16949965714275170511917559987081606966159524637,204716446090554823892958607479141090079,2535530919975171037148501787429,29731468214939528368653530908519099151630991002228586709762855,19473411058685072660197194968875818,20771406049994920781076272794878765,1137468463950213633117471543061606659674658930984665905,309517922199866557123806002,297429107121780425292923701,2476177507677305785915333559097,29074987313809031054138,29731468214939528368653530908519099151630991002228586709762876,22137642267475262980928,2476141237542020718676136313666,162185288837445656713812928911064580931,1862040758555222777031263142725,227304324917462142935253832,37782318842584285463371,19798008888867769306870518056895310,162184964378315537728825239904514786130,23319386809697280738134,199403428320199063127691767111513949016,34978719988140865667929,20771406049994920456817099624203101,303472260102078099979125599,37045061771507175998304,29371276393953984314038998061630306,62074259797644260015892093118297193617762730231605436919989091,35339475774114787358455421682107639662016010847296133361949507394669953893,20365411186344999235549302654419815,54081225645725143204927448072723460643156973765481,4610297381590907229791200881008105365022170134231393420138,229723062540843293210854253,208704130068076176421358379604528153455,261155133526670056931214192,2436488465935465547409900454771,2476175087464789762311795196789,2476175087464483359207459603320,1995246703465617705300912026781018068355573661004842310497698684126074,2436527156284636284518354666364,309521021180690185688597375,229710959819300719997764484,2416712857377254680257644807048,5713523551659049642449746518930699668020058004034362753929,1709728167491198917120844117072540716680074,61873392464254771096771359419479441582511546781909019020673931,14929596688559682801506912696451981,204720340907482488865148876735859213199,20771604179639160962177895318799249,309521021252756576087950226,2198824531017067818823512245139,3801394362704413588,163514516793612871341950770053024269206,32025709556336937321367,267202861029015902468359064,292932957929667133259458362551739744559275116520529324768301597595,302259202013696357060920221,2416730997463645801534766859167,3289416301989342872884952332896321025351419361923856889167223888724897,240609496219271039500607472125299049379,19148783571140663598300402392417190,36896550735918774502313,10884048717306301521517017722195604377315328941,255111390304446878120166320,295012288680532628724138929,3289422885212358789258158663869047772722410875326956273105640159626165,20284499476161636622177381389353912,27156453775780901241792,35421658194631855850434,25476538760951300399604783624569798,6056985144789719326838186399224146846148756886972105933767,92451085622794076366220865886025581881216996393940,3451289536070214358461616944227345126440256899294854349027282557092846,10013645297432416149749421502463949222610212788675634166031489764205393397371280015002015885837311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 207931713062351545469292171861901964157982572974187816461070187437466947513867993042396694441992059017372432950064804254287338945529760913341725425744350074993113769368497081738297980283262698109269917302489218553330065800117361693709600568722287833890666915372406387050622555081795547931885606236265982965642683234947663120389314035730511010269675131491487515872253165973513369478775125248197078464088662536290147166381511086259344471286825252103327121184190521738296438714555082429997828218399011867629744194870682557888310014828828982584021667448345250846134314572524556949655051000907776899984634621592615741424192672762800207355572708847758376594424000346293485587197299309473517460511960658968580661998623092251788787403129166804733002355846838453053799623451368759368139860271284967742686130189625456155164017324388397738009141368959382570389503912422518596956775661055453906540376731972732004861357185276482928976098073953479784119722801802119454249814071320959127022131809451240337831836142606346611646105496020853384587285747292980430660753228197322698029448183602396283961581489443656299672389407308741066719897552348377277734143329891834737185481052140996903245201978978250523799144916216325647621496744654400081770628780926755001758667704125935814208365160540184041883082294442581522813443549605696224375402343980171314761789444396522787185248986825303790257795318546213170542231986211576095835043983506386546421596810349668574953509198880772122228622931873238444180793364007290477996965202437268172703966336051682567258139507389821131886887666571962350869356465322236674372326243318792989715709113159522017611027485395906582340734687924591936688245662513701579548685816276215788862496330489725378591213947009739628753268500461040824892076298378408769722006096758792281149136586101727498408598781622928621831832832748061161673126141602270288788441873664936048957897187743525605302385167568438232930508375014793289907915607695764220934759009774549418226676614990223836774128013084867133764599296132361041767074027938231890583325438885980315667146974071320291213345071375430732341510566393610310809552124942235431892516533878734790102151425077424510131773012159961897970614609866097566675211379571995445120652691200482092975886592068891819007905856927386393291350733601336562594796345686983493312118050285564380973643977950598922429886961270437798239409770059100205154895654995879873634079014551310158778940475909643118598309868855315207596099480303174020894286983909491050852588201061790010222723493730804581296207908585683602482930022529384177859943463202131956407188976662021977576662792143695669179709717359392140178487837763324298247382747300355977302070242278961321349805017786834165834864890245901547970503909846487163500058739670885723358014003930998190139696713117611203666863146549952057165438516109939271175157772253069815128647101959269259972880974353815766903744896952166122819652784829013656154053145361049751151001466047805624610979013913337165193235587487938873813153056448372147840972571439604560649103728262469526653955410976587000413243225743874870741470669076243263741577060847647045459099154894694554705812014572002167700144318560393998806263286581470940557867514968246582676183167807330658533723407208973011859209777638945710880755311866854501501156870791242300632118975423283021829012588335101361389652058652030721236177627719535110687471670898440032489803703216494854599065598611087468708522131916553071859657869024706679260942866208361852389261107088166273682861187968997308054573264116485597394479349729650497490429489038704843604720240146557252078899549514932948866480779939863257923504669880720900550560254)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3370348800144884730528973037233868070490389177903028608085678864909403,231611788601162724413585852781661855556368680712830678537919227347262474470541,2416744287382799546939723793553,2436495720376169354037059404950,490433462781079,490433462650008,525617834214553,525617834345626,3733705746928078047307618731163,3070233959825105641224507442333,3603242577510581406,126291589216062616503136240227219981472,265995560072326953523889313,2198842667266157769249843266722,3603317360409429155,2476109800747425380368759014564,2436561006207351190410150888614,163514840876295564154697851095248979112,138853628841654126432736118168084929226944191317167,2416681425305836516741895046321,696982703574227489302218528320417340245173,17710874126709763065020,281709234346018479101199549,102286083262,3763492480381408725489834443969,2476167837747353129880640701634,20284766926823070213097807129494726,295012140674153098612196551,295009779274642124650595528,420029012853963,1339506269275241865133924959069085042951377,102822560978,85080896402685418295951342662157812948,297422908439403292668937430,18905345133458240514041733735793879,268413409549692043239638232,215212115278336835681141980,2436495720376169189110314714333,5709649635920062092342355890420814806212461792,24498825486919315244260,23465807840782350697701,44597827511739170470575663618161562138696626879814399265752304,229722176664830570510566641,628622718139900872969466668088934191473161538338871318151739884789,302259201653357782492660984,3289422877980622656623733128045267661124323300011276490699972285318393,289496568154285279300928327574680990519195328295906120114428699032284189082879,116243088640,25962752021863695295038100595459354,302264220284638547669632286,17525982795067873091103265687094602,15254135027501468551163363710092619,163510459935306366953174599948062442870,272037384977107919432205765,6302295178076242700469674083072511809919405976780578670029,3109852876785534289533557622235,2436534410724475250495827166685,25963356212765635972201868583290335,2014626477132469098090548464515938180679136,422939869993377347999087006913427214031959128098409915728159229439]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4582259247250102810920854259880046547730601183185356053385048893766299157795523447582373520319928906017603132115999020426436481784050016673167217108783919067331792208222215409891674413791416950303763425744584781029098534920491606233303908172787032460540241864485552312627995990225155081361833209602801797694800469884804222559745624342973308872085031930118022528010614338545468266150106255582934960230730619524931079961065320057788261460608332119628819862159012600122928978183929271624019889053017990288002471077910167565572414421950211741712355179298338819295283347955206299604941532121261844477447940730483276511484921050750402875027906407507280880967534335422391015052518092166602294823857271555899154960356515269512489618614491117372743702146198955047204062140601524801973054773635537420603646699017237796715129432119500258733592958361510801012703788001348836069412392131532005709754912476257467175765082136865557142304104923328737771287364151419746849849368281177227572840166480708371987916423464979521289333838558747092354824225489473461890478676518512916998571378562614781459914341632790077476854634981304538751972488748298497220522747223975720899512878301490850650044217849943703375373828370849889304336689233535333246984674138237201238521604593481617361990065576197410463836191587984980722738857563191718276221806217067999957961029566085758933660773542973249000116995551986120150498367521232343146108253516366178668970384885614545362110172629873200187423673503230155017471163388968481468530945656360041730297901452096332968551892276948128256435759366117994625109986938441421198166469678707036456555895677402905890024975014347146309530093614621114379631991466836797790141922275753912547035673291452462677817052612487273508844852325750793300877928769485589666330980089830386617902787440835685888580343112621163977993647080040879991533975654464870772878221957335526545787579073440465996337165814668380374104919965875711856330862704853766824012249082864012165023301464934780534162360184737081910892455591419868265147045212886049873435005585203125229667628182530382201039564736671236958247855268283583375856543367953873044835099542694813251890213227043891654310609522544873856886907682405304174792939618249589964407875288177142599892916278374284923209585027712437030085851141755264933974462452115420388715212374160478306482404093287544108059193766756187709973142418692936405556113894871388716826012838885667141840894141946399133054362093948152103088052984193588454601182648072074809860357953719225681837965580129071858263925699752561024064258164392213497744921914279197406557369837580487181717842521766418319647444892302755930599243436505275341251467347902657945391681329403119601440383443096729305732847937214767484202505488712296702196341521586981814010927281564054261245314284224306631364004937618787414790343129040826326499574189347737514204362978191159264953330132046790630041589649976903567493659337838587994027334212652425364773423030409391651225762045523096473947603824676009595795517)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769323141855010095271933385484406165446735188292716034,696981374102476294813105832418841096799748,4129922732009881355036944909830,272039451066487353787434504,2139353837858769795998779459082,4169536812676645655879899432460,30830530399284500837716267053762061,1125516303649335386193019708294745315771083357272360466,2436534410724421066549924414996,4100204916478988746560422626837,18012919142322848644386268525577750,3050435390384140055416129865239,5709682305686148469047982816484400684633966104,78433863403456934176259075675624457755,115168036380,5983569022977292408959065474598891323562458306596987094574,31141526850896518727215,241814534634651770685179440,1208826540154210778560333081161240189552185,46773717448180928258441075232640210412924987655744,302263924560206647998694978,927968051762046518825057803771052390244920232664188490,30830530399284500837703066202326603,31141527145600532694690,19797810808792143773177408672908983,2198847505330727555587858122428,680643167705280382651999654324582872663828,1197937503601701899850571788709811372967703,32470161110855148259097,3675383750540511008,2198847504445356001016184391459,17120235596810344966567393003063079,268414001088504703246747445,36159041533649530734409,10385792185695836269889766020138831,523473735339212687660435371,455773889440793453876889516,769323141855010095272177012093812476796758506666379186,295010370146974805091043251,3060342538067312797528396548022,2436561007091750057628170209207,5149958714397104917197925570218683393090502432296070413229760576145348,143569605752783341647817755079589152710,297413462048875367807862728,5444082702106981281688532550976675085758838453533749987295,769323141855010095271933385484406165554821579349608425,769323144620416838088410836068669525414465847233005567]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 106111249342394037826647182434811331791655609532012605660846595902526967440950704439176428187486307624675403662111252639954581639842862830243457926389819830261793664047636086258971046893461536908292464127074995270269306969668988546413831494176098125161808654723081539936499001254098829708607190473132601392301319483382217953189148218965360620260249190781495453901674027879612501539757077666071040837061613210285939155011333450274338279747326759555887092865984105256101175411256050778550816142495648992042798273085920307911574907890203594856533356501344006902079351002539997338569459128135855562763909170753020441825300615635220865209778458702190916603783411486320845952033933945349174707139307875209729032754207921247784514587757023273200666958304388159657084785412157334434269634280201349837429631815907401129575808556190967978617767042696054503253001452681001927216777709331547161164134910056901233524409359665317381856493776983479963263107234249607826883793327126033235007462625781975999021628136760758704080277068775572916799715307068505688366234432924024997168609898571032084806626344482094161000906808846907650364468588055739968163981561486246615469391036722935147284670443280443858365109945141527318970573395825676317444342280384820253507476032112711534110897903264267704501751675413194646971285698696831304442070333505258004156707627999363833716647219714868068164276627015495362885374286197290539400926840643040324154336379389471488000932723763812478852463837302791620937432058814249509196538425649710806760874614276295599747912629326295627524675552964394736222889069528376988352953684316549258709270670479490262534386748781980492521621594044069938251506560821684091099354945566541595704832891949427492069766287333943084770175454059927895601649766073391090206502642267024990422633179132495526359871259037939899014384071507966270219199353303435348219576987522990155667523703482222019033913406719215046487475707352028356562634928155261910360093745019599218492487463474300809728759178139604357691456575159057970511814420818397363096117073385533930249452874777959446531657471673401555263402764453368433239025261835958796092108100490083448054616400702669189562859381691349809458277220784605758533019277969901998431848342374927340492556782123547946690424397497932265290665570137754591480706621309742541516112120010101912911464086600172181745535035231309234135409066818661848626740830604068095993509599677649066483878723363400155459138995690006233526202799784271936065279278551968481072403209044925056001075650852509589601522672456678200541001662522375634061875936392157600526975044312391193252630799678162710456378201453471200615068225493669521767917699001161135887996947361528046911054285793178277957907841109218223247636261748219990240748585349730711399332402755521527428565778417194567593751447467961486082947804957160359470891522953776808134529658941371254833673928382814920188190915671659858670364454577339058283795240252009600595140348101)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [302266286427966640489875458,3050483746679072898637832472602,921981742036880834194885165482206610022229408094963741,113277350068609194192482189686784759671444711688230,93911516339722912020499680845264424449028932946008,37782823236945384196187,642526224968401390395085898611340488689759,3060328028448395935792596404322,421298183581263411634730241552952992198593556943796245467195820137,3675370541366036602,37783021606457233393824,2476148492572659843178085304628,30992779768966032001308203751000412,253892851897085132424229946114814462301,691157114504148944439632950709244635209669986453846884964503570791,2179035618962503090717745662314,37782823377703542737260,2535603459658580587915314547058,37783453952021460961697,2476149697218546655119665875362,691157114504256705705322898822515402244730161021323714723658516971,34075706032348453858541016786618861,111412496878,2535530924108971320620139039221,20771069296450474366930236361853431,5662000225257970039177339967465677062208540806648486372632076325046783]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2047347153884241962567110401972994881602821305061348525689705447991118304213792458820034187209328347732121395467437316044358624757248768117191660396002154961324820155260584439717282533752496152230091416094729256595610874199061005894190225056889340846644663974610814034894427901789030706311704454739189272922218301611031324518106992690734531007883215076445895959827327972257382691953641653681632160289292072173213389876264204632627942948839313571065170963864735260600530963535850684453576312929644571908349951189360597589648991646180295491315807321303188091735196581984310864706902566734144647646948462489991414201160506135902988668443205434873197410993006464836955076140254865999683665454312588669859374764378364972710844935405633423369683721893751216369115265769955958650123408859360056251266040896353679168677005581279396738494919935478196761814597680027261872116967500947514044036128936432590754650029456504052660759008950305786457506743190776648018746326440233608977076618430826553195402462963456285746503266092482218137206565499154171889641976534924510739684854077727017216643941125274451708078351411175367117101192193221247197830574678641114469321151477805908928911275152756698128665832724154179037026347222829634687085667003499427031308297245813693922942328296163561967128386420709283436955804589001223560490748514279493770734175742912948928067876018802556183373911927395310222016591168852472238185045302176409464603265321611794339064048294485899091323125129245019099642666328154653523423975741312444815993879727237726385371794397934066666427936327657175786355424360648993322807037845758422541380580284857147806712627676433087312301518048510640566033876027953596563928940923273189069670093840928896165809043666989042173615712532097208035831250484740440424173000004492555342268018619840507297837076058356099299754007406078381139478782846678288089777803159675584980307844843681449650131032600936219295188244980289815791752043154658417834878247792319353655472180410333451153919630199496004711516831656595046503129271948322096097630260590210046242094713783017464288383650298065383547542926050682581119916742778306480209833141549148122631727204219315529304872484706037700149417736287550946572762731146661143819364246767411994465320235711254487783307449350672888313007902198389573340948620283732006449321349873046350894104310696989463090807150403039918072536709750444284243958415909573615368722743442670025999643251922877573350444944938748533045661402761169288563128733683110035045100602112182276013223857420650918431968746724585054882751916278601255954091989900981857489312775735912192856045302948658901801227096782093878135087766351948038848273464712469471303804955735274804730038115347048214832204443722488937399109869065285635283219137448309979818773778820663196491833876971350027302945763972926669333582457039518935515017271618696351678071863102522353166275067804007546969509858603113974276)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [298640689741153552856926785,19797969284462345914264404980550244,84369764954119744194291131678374589258992918268232482178386665,2198847501493588624271323515626,10299043548654480859402461518580427856680178995219795987179,35420937537307482049260,3535696996449567440354935982829,25962128096456232308585561372674831,3451274719897709859132244079040714744612825121533534395734028215700243,5871903016175310647745337405740975657492664745415697982437061207404038869075426068450888982248481457934256927,2228558052694719202378707225499,516738853216627157420076253498828403747121755344977312200187104159,26946952275665669734202275957333620547136353297329538219363419295826496439,10299043548654480853957943647845412441266185276311504604092,28188912916191250205629,24015403058947364315243420790770623,5517534741783424214623665196128414267523124745754897206211,3050507925786499611711741053907,45198761824400913780445308835032438817435349117586874584452067,24989077512599129068293972283935716,49017127776879721004486437171091749590011629812077265838590952,45198761824400913780445308834464452091355925598697896234896383]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2082992303143337825932512574750877153981357712071063349509005671353623218036269665218061386147040697175160148857275207371801319055463983184980730848509178284039440018105660673281484551033665145112901185657952666598196394818578579125691764601885239341692242035183010785891919813332579513526122962314265069874680283307815721251556074993177481378562811900539194525642971572766925355382310384453464487397344021846476268950253518686332571533873416791895800417625417085107942604830865234422011087494218918663099471253440787633840815302384465139932882145414076494990867423153267774860036329525301715145820727841058896729481517433398444927693160515841164189950323591668214953519414162042296746843787116229462283439051232398998276709952891193199849653502384967304198670436172891196954373789557002716944094518766486515382984515068410074333511891841774085019677419172400905329265244663137934056734836758422739667360953869336351368895932488176259084807839249919777021472972929449814951264490012801299737969151754781967750607030819555200682454003031043654266795830726519135701804967368104716407167534232552960329493188925053346413020970410510362818275714991828064389220927873668278461927665626570694462844737088094350763794196060564231752811353090876296367246871222799791680192018126170445450991708715726053339810238418573044638500965174757577782652156447107185284017736913921082974293407530628524648533246772346900984363403737981252080819034686008915485271567664473955458897895028598059975511528925924740931087093986644944197736767723710455778586194681845242928816012240203321242220401246158279505625367434763007659795662567939873479195098280322115720084732255703763801736553150332531901578276072311991334797906268948845840152178938999128755730733860621183896808327632500671597498177845762816929130061087684717346208179314094207716307032675548377373438029009251967133545002144754567063369667973700964311917389969757714206671256466287752401074285394056559408851789053766179815288227195487334355138458894733708160572612923014338381703877543586115102982047726693896657149965145010002353241229987560516747255201295572502364567143018411301038079570526163157023579189955672021419263158157235219486981461147112435943369657666484259676734796230246675946327990983101904086619745343066061035526958556660855900274150304126225455449177697908676216643654620703857775143665386844665873692251328245728965007154555720707980864532040253719739543340334520390444259592894592055515553727508320511831987758333202316077898990275305043549666880490090561913453851048770264772354688787409104562933313763384908040043454086614023618336495237361203010731767568242209072626361554045989840802063716738933140808395442698518279524777012446144045992590589868767675107527903320569990163543821760399465902890314410799773270832950207030257823227049261900398407802457499924962722370431294660956955432759229693982057566285873612)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [673514035707725789851625395334727348258375237697981611,5517645488531494601123194836053327184880571880568414719295,2198835402051006174304541560129,3060342529211794655077980982594,33208156732683627121995,4090308651047897095818109209941,2436553755899925141927996181846,691534862308944814838938686420139102981601,370283123322859816095336108359351218211399369893958355137386696168,5517426980517689670463184063395722392437569040597207928308,4248716608564269051576838671861,272041074794264021135150583,20284608451155229525386867211324920,8544966783033066815701144758550507415429491673298428686204634244300016046200350041976751640202751]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 805766557351897721788184902350619222554408231195107499044054921083494588390959441479717584597911721083405611117092358005540273654543235684816831295417126040237557360101788049509567353699396446418123509892961620464281086325174609167882580655407767572386206449631180953604482782105267282612891848128286429809464024781790293134472139313639755443394165030258455955095567367420775306694001601792250488406378247239444784376248176204909212936130374827439505172147932118103667837919016328429301020364281754389020199371660952711711487055495144648209577820853991668558937620679234844802460077157005727772847058594164020432888176625966175595072275052273899012596203147246239411479980909889279028329042995308455237465034369224601580755988713609915900943027922462508386243705805210699313103924407294454800696728803092263187691069502521281381596561747357161912775715665286531549172036571465239288979632823748996174743331965480636354834580383408693511402351724442650861111853384223549560182781916716205724563180273779304008534778238476239051574581613698406918023612503564173672328581816531854144335341108751143886356189472077957744779807746787449067558348192320463050874068314702623351521998731291819653855642020291751759795964751062129193907605952992902273863868458914219452702985697223768887449676093265731513353607937975653954962139300814679121802423224859221264799924825802722681763571879324938006625588345477704883921338832799595821693110673862288716397473829149142682511960943511104916752650795910333065982665447448588037982591587395957100115967964047008792700516265761063667641286106922778371346792354188063742271589805567261488162269688425590508051057525793828933888044847724394271117507639827546497128369147174297833967624257789176131566272468294681639871469836857336073850421530759362884387467397420363471440605104956160900042104534086340661563951899686482754226584678791010458527273730472254381100883924338523031313797315494345309793017562019214310620856354368477123123645604776159645777430542972861207384157415369282516206199215441590339141162647834936287680629230883337011605110632728333170530579512277658046769814379418843650911591356179254814037432128678682819025613037202013955690670475643189014349386886593684736813291687196451136238888708479864425215969218594426360925427319081435373931301036351012824479405319199056717508254487368570958074034673632669607184125339531719003115970003303880866964095181420800282753466984268584054482832323180882363143526039320521396481450384904845366886339499809568020790406555763621412834639297043261701473157149811027131929134675191312125531861442008302151521457579804040138651890178512389004519965482322565181572754906232223826557272926736753353190896033096909461823574501645944839158776938593552762566735147800659105669234929635319863261718734479042791502672263550620253820887406)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [29046064631350700886231760695414357,673514035707725789851462898363735643608062106838945540,91354825508645648797527482381847883878072331456316,6130655677499263159223239571499600470118654622833795059594,5444070741179097957833943312763862565758865585914843680652,1328595298188538749766103072198950656954255,691534197451231155907519304249878860582801,123323125933506767451082645,33205760817673542586270,41523939259852474798833164274353029188301129600814006124746282486096220069,3033237560443053625673006894444066355258024236960608888536755719655340,2228558065387196072780221927341,50222331310073963800356778569724766694311332936375832358604729,15178909144194986693575015604641520741105827958057147361054117721190360416947222138827,15543204031987148421643729510238014746901039543541333597496444796847228228501486096342,27610018695483411513287203744355075628698081214403802659382952778720530431]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 39029153305519250338913656215514361845066109477879692684849955924441761089021712633919295271577847651312939034388815560814333995051726848434860273328828803179767728455428370559263758469499118998902122600375973966881704950559640168067313438295166001454434556346502056585274557812517717141478671249636799346502686478084902397048367053617862137976493987530321518141021423510848683741033552138388247707931649838655715344892460706205110392436141317805512240135576653019429802877732838535133283669788434705459028995795284496032759903179436804095414253151094432081238918923343976798328270720582074168281636548080733671281124588082705974913705680431720425195979184700507981373508508818449082661952528972067092493167231055758182692459833586569193178135731966303173411313409832987047363237860305782984145611629932469323834621953117879128873451452462670972174801957094367089268429148856705431135108663531403838324558441134504173197427085519961427359231679640375531092261490164643622899389947636931302225358686294646276223739937807379727622649796437885836066575339772766006199426212431999934022939407011922995281389981516735266008334539307321861910030446176964666829544890163268277367011925623871278179473956193257303060405827751704197818101580313989520682945738043817316465621893459704336476010985871727029782695753246232607538529436222451919836357547198011850509084542843001882600937960224875816523276797285394316005412397796485115293443410596570309951031004779198108829833882195622935122314509215629169932015493970165552209231061467732400067058916998854111024411323479886609115393248258318553564023042857283586355858332921086932146845594245122240893679079637930881172115874061646150411692176758193501592503156072871973725723650260428200041259300947903066782147035610080909857784515884732325552985967287283590604337514294813277986003331199665256388523022360869569667612819332491252868194949789874247851899644752837228533619391339921087859487848586913339767426997725720021349723389634054008538247546696843938100220714356467480594947335156948893201120037632395602170382157581034080141672482380654153271274187427287801008996391505352919158905561943411615365236565821282404691991504211631239529652929756964744810536652501340046017563540404352835213506586031145376121228717422372248233684907293760608414694331823716053672112889411060505195194672312904333851755557462606008528538137940896636702942922846071460547332079344094011502468489314911611517417337276451031821751173615578274454769074537190360042599059521668345174520442798752957721664107446756931724274388337778879405430174008452192200769507643980787241961075745809184217248077221558493869807683158864833617350675201999455721368116251382332637253223543685577772389818227753168552993105017777816841525973796088673390190299037771617441713485022174943768611636700520661248)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2416674169685748170642470752268,691534862308419889575917533698303619584037,25475914821029496706332161861308577,82216068811978245831477404585416948636445012054189,4288371794185216311237523886263,5665069926253102126099289897568831985037529285,24989077562165678022353925388423366,673514035707714898155318246183945332831393567824859409,24989800548163430650976128528601362,2416681425306701300229326786835,1808412830166789039982773851312236970159169391536748391983277479356327474173333786,4659349211519984075634611798621320384241784924975213236519,3060342538067312797524101583144,696981374102783336584288512231770889933184,691536856232048321168874518512862598549889,673514035707714898155318246211751069404387807872340381,673514035707714899486493432547988942752846026994799036,11151597763348385081661284663284030592135254470,3525804365470518820070296277463,5517426980517600445688367072768594354275444368275932107233,297429992853818712708567522,17039108837282380971061574783131665621480362468,1137468463950224522153213013092437487662096747567436266,626982435101203902244028272802349359827953647276460362891118170623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1948263309720061155786693623925113760088424783572037793655477991191681268130681353415345745470358477932867653800134250515700479815966584615083908262868724320772038730474815977644748318707954418142283608306700064489670901130895001798663458544628550784118201255232824351503684871549691032066096601259504457590559264804580788334224702961010962305570497967036795267773562645042921139507584056049995625435022780105755439646225380255505378439740849173447575711540138379376472713833774482624749305758837039633651891659210764812397638788041249057944940959037733231295504166500723885477279565185047704455648337551379626583665815053637017697338459387142583959456860130386917705799858232520240929124625797566749248032540179606203097534362737135045876560816811670345320606902007684184771574252726972323810867784517187565556976100222471179579371393586682463948295423974311924712655534099275936649149023905188119798175314105132154524599651717483489320184431424605993481306881012950919099371641811701300847896052493321304089462747400307745303400961432664879691343332393796762792609118830243729275043817715679074734133883089698181432126006603695490503563700949451623312698403413473971861721884395857058501656716940191804029172557340036890073847894672049427191441610128122130928401981229712786147960550548572760926749212351601521228113072040519965438826392339662835970563262223406218043258173578770695886651153675167263116581880053210265365545768692073996643626351177415117911672952022706608378297904227030457322287397204245662154001246432030086876329893347712943193244298519760724695046258084942577846403716834748893797737127359408626628145788464733986122378054219362681261566144488399750255927722542457492863776588839797867003243887189513854986747655735281283382493983251097806647026971848210696132869146590671125888572035800808640053999890770277639528890611062874873057863355378474565946079758826135122557665945516999145957675358190985138316603248011851902903202841088722014969181616450115855744111390871691684360405116279948135977316425170937595429281628173329074702614735572343791901952611264697292348594906681751763505121783607423496306755329786459317067545897799086340452407875903544553623896638413996527278309390838448292230789156488009009817390608347292456458809965993347117917621385100036037672772523016475897172509806302008297932504793953931677165025580738138316364663857847875813113721721326430008098324263043747765690819501137879578416332935038098249228566944484452685814939604396706512005402050098822595362511395799004169302660708093483662855658847083863869538563526911217419273806046135519115119156009366241338946033684781290144395803206980721264705251332096661042325635270010980852331350098505710095419217962106458181694205101726445876386638284239952712756460652231962373191495355822266706090949038146421552166487695872544078586120063889827336274553418006867700)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [82216068811976916278725371848626067153472881349170,23319477073014783136307,3585227905355520340315737510477,3050435390384140055417203774069,309521316905196859664519798,2535528505667360333466458346343,37780084912019614618474,249908413422090393441964481580115907436,17525982824084603248628556429546350,309516889110017669915694002,2436554958774456262798872368106,658573108171346344691575324174526254298072066079118327,82216068811976916278725371851872820211235328807930,673514035707714898155318285827041251941837868540646395,27303433163058736714749,691536856232097870205468686718410274165758,45200527355053731821370519731982526259745952525554431262905343]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 47304476127502461243075277437617552450847181002335851532050317722112725946075002606310395182126989490120879324924940934723028685151541530783483880671304928035244177712155167765404968170149889788252556436329290891284704976693890414444285153080244493174509146402467384691963903206943138818217051877195054328159126268709858075906643746521690491852859192494959123934555994304257997101608053951029156979248725879534344329749734685461477381963753349461073959794398782719629151230942676271646091535435762876872688374362367767805907373689077022367141131523374392594759253435063067064901713734109469399613853400306718974024645563692991167049456317570219486557752103589257919647056897101055267923360154327969243746952969442789863509956176848851332570521861035473978004459922543275334751584411092230780585930625689192647846601376812230310903294551385930405023870452416461088556054255712178310943805262796449828273895239521318131279383679283739979495772760554956619098971377661595667593487308251436765683788939771289672039884442431053471348759441313972555916952217085969647656043234301977574627701731540788979433075828787777614067756565643325889219675210395607703196935383327220100276337515659036580385729989373290013138547876408963568503509595105109734186732248280490119630097548066808397766092237558791709713810521833763456306642417311006184566409013642802844574600879030297562098346267495519829366187037880488124955962288330068092200314817031375244782392668263044796810091713086945877172071272463234237622830952790974672702482358529338765104050199646239908685440102829921646813648145966852121645621149907433050082818630140377443414021375354227782180219942403298386129810930286648461836946371564395002046229430656184569059609012288889376758982414382766936920964282696572503170232021924324677338829820169241116904046961857916705541152353232992418143484500293781231983670398951941027896163362116048735239496147830408356765941198232781032178584666561459668246715478410090849818681223979427132054313720334278810168177960483827485001011964764746795041248396819746904913399910830777830201042365379846662663329194838220051598113455699250708093841128772126610542970782532482122445465212684570907498917021072021295451536250532426835407712053615950991487430969857736455400578423769607596369828246211452806757877977912476994363910242504731448820023469519489499206160392943540719552309130431421846631563022541508296884793124013232380499930692465140839557780296083727246754251435169463985722640440115866777716767277719866438160034986473575895528422782573438437510962949993317949925268474224126340528221133079633317652641707405084733394178876329211650558338782269815805482544974416916641222414378377550454154819108262338134236449194095757715864487951511596396963728919492906540041927363257895137000563462562996964776368870528876067909098394352700727371843289330311013731637217009)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1822394030544766104357250585711,401540075926382564848601969889629635505922727690004338893170594977,10036141212399525912930343243240436135267063021,25962742190879372964781219954840814,2476169040031660489190756144368,309521316905056104458376433,5709682305686148469047982816484400684633969906,41523386580945597294415997242968942360735752487366798659312918615036974328,37782246776193080775931,1995245056956699577520131512149462491504247105056185796613690891359492,3097803870016352182438632022002552463409575651114978010672019757044550424978937097,16345047511525997551862761905840232526609669569975652195656318261836829973,2476167837745191388865363334422,295005056259517751550956824,85080734143412217483360249268320097562,481953190162365312625756549724317941922067798381352220,12692512962977993610526,85080734143412217483144067690113291552,19959772941321579456357981559215393,295012731510395413407618338,24647570445781389563171,229723060883421873315271975,19798008888870721614685798092395816,2297877869818151944528931214635,19797454213142905830286745475503412,229723062540966451398530358,222464192907110905883678008,302802570015316850188667552142491323463411140090913939755428140345,12549918026974167469186010703190926869891996461998296834644730542668549116311498353065068912727364,2426592200061886076538619450694,5419347265902183575102937860430523465578870370973674034508,45677368190949369993752153367073519962155180807503,123323126113655150592415056,187006894295093407426985285563869117137156636673764329102531944275668409860379257858872677,2436534409839626010100528534886,295010368921859365391848808,2416724951358573878971525256553,3773388737842498116879488210285,2535530924109403459470811223415,309513050025372972871341433,114094822778,138851130798820480591119992793402846063261771552176,691536856232097830307227218556720128120270,3629329616081485396564151722231335346248790100050715792866,437658513036771,5709671416650001182424129248858051821721540069,102285825511,2535530923518801615474279863784,51425646745903770168804206167861200395374444364514339708524017,29370187004301266122046660482094578,51428000949426419173968860048378974927889885463207860440421887]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4277569481954295648349477927220403479099349019762564679758728910149061619664722813443310447291376656862680798091079425263208703154599861245277933250262836637179233919750604468243261668660092058566873790949111455434057780452306825927332067442161121826500168724489094967058131572044468069696569533550245492156560238416672500949815091390401586141856499469964026764258850228380984654529173846429872414739262161672862915194951817457352736479285938770627104164767750700810808705681021140672801848490514186339690187476525339660488711702100050781382020759769683720446199642721024724531593165090027180492946247317925295238966052184890992845885762646297811373818400488352090373498297446868745819824788640540829723294642602680985002449965728560404304964525749884664976206854719800383537141139587226861502582032685108711329967425245130786471842074439557721075471690490357788570780031789421098575919594410741124059236981005972290898363791018828329050071273779265746251712426903493245185370664183481167177312207289760340003716311033808911855376425715526553852716277163277049038923239995010321083673279448269229601042388148272347661500333559820113627836095829695036544577724472068916815577961446399011073302593300731257922979387912011077435328266824482231685135832304956979527167424313468972582993030117594256102629521075113951023201068423128512977138960316853609116786400282374971001106803586997182730307017955228184542824860448680220383494637624169968379350825448806462092269911204331337308043021802996651387598329261199657897830380930839636641404251713014699401572736669413064521715916743522941303084670230953755291354307829533594555272795320657386716081258463934236186135509080089455232402693612998225833898508654249415434979297194509199377551538055900530189693162162964377243148925967802454205479304613604838102885087905696632017992318314358065791617552515879387546246337801229366005710225558543464658314980185087109609926090004597814371949831463928250185469553656487116804065843347699043407028584881790859467714907330862055983152544681042899825402481688876099982611095888165567808340355344196352910683047653393451236920006304771367748918673279558306393925733874907736261300813324101018179320138777762862668192520189383364439653268125469756148524410100130785017487307790318002461307438260021282854221803583552572032767728763000448873760062159186793017047247938818613633431237388590722860366340658807624624818858411121915766402060444883660755785672332998813636021864940893466025007186943490587073379495396812877258714768595334846652440695399500473527071027315063364135067600381972517576759711578081622219698040611184023859065627283154682172685825265771593399008066008955742011478026344574881317659593295511007300397748261495377964598786751102860931639417555136087134241117803259715227920832561117003696441206043467038805531718681952837648454308097501135556294966627935681269772505482752822561503920360761394619327572422031489820939785981782993224261378680562897420938090096800754253812376084499889)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696978715322273223973710376501420252354118,309512757039222006694499940,372373503224470152516621987,285340733216375397418686135,285340734387447644272875214,296214868171344270060181304,19960188939955419134294693774055234,3773381491076774974134491961155,443033400400571947822772427030192303008834932456740732,696981374102783336583550588416830080702333,243560187690347396610122351431436893415953816848477694096778778623]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2236440694604605529213712083447772469778136442289904436208278962690560274043620647188878886417305408460141503473082283361743187514515220296637886359324202799024173068191369136601117601711485577970250205117520833092675361366537472722078234661134442693109082891079988074500021804683704219616056328998819497486262917890754753698448792486886609846793568052623368658739429366398980844316822736409440923827517971901586232181362904092633736831295045720772223950547145665429815451674107201328296160097547291263222785763747230094575767309089979075096732221408464360228741316570879363565672492176951710927184791074185493415480141799308405239916005485762269888923224112352677603138213796324476710560017872113390495670298024587403424334059671582261528198711704150949575193876454657616830251940293269011101164395673742815704224737677756976923979454608996329077371269962457688369580614787787405131940553970765605546076255252615358973323314793910214397568585678978994901136871498144678572299484472907691983252534101241345749991211673798589479198927166642550099763653273834545659145457526891979387270764681784051470904808321293179098725067685086660631828671529684903881765044731925667059235299341709233852359553606448944130323532342096838275115993465759145394562483440458922533788453837069847490315126982456438606333683518592299909757824004999875177564693606302461846390298681097769579161122021309724864600190363912189730458363958416108769907791953498979928728379766307501441102758531108084849306962972787244690164211620112616927541339101010666230477063043208268396201802449876294025814000368869706922659706582942656577013631521802498566796173601900695008394700570388987613939113433758369962850154356389616258721052230403606215191482722384603452552870184285124741000115339545084954411233307188132180455006090835209749559459294652840846716443603310444727905533600274265122577928959547468060649238060778400401994988466103314408109729306085670956862786450892309689105638442780218268573464252229193313518922635258841987400905684808641949078443550330367923078737334576241761283802583578428789634875093719429544510421359497952378624050632800021733099127539229030767813350462789769965202499581496058017763349099304631635791974508236097663980065138856144358014390914355251937911047509427744859419581443967320910007321517473613111401366034161505231342401289796741837216568159492457933126666866739524409270982499737201612660638292652134370460618668052261992912082744201825646482935169927733949641902332400121504685650941602201229520023066325856124401766116170283097879665860771258253240727589321341550941428107588546723106754519012769494424224190427261593892975890310101158061716741216373323401529882053262895380411095609833327511933173994767002449192869098342471460928380991532746228771481358050079717073101758643178531414795651590916489132028987381422465487840249794850381836669040484789998800)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2337511298315580491887725402146,54081225634835442849459524783959021301810250831912,19797969284457771121734125011753004,3289508457878612009354789159605292076454093715070868108303875554859058,21842098019137737742387,309521021180690181393111158,24351954234409974257783,3464754692026939921169759124422102409346341751558560165518864154548380,166173459780838647189238670690522650821,70000367886604894121823473761849845330585269456262085677803637951300836191313395662000107222274595038,1043086765628301438581745264650080059646252583853623157692177532365375779011552035963419941130,85080734143406171230192020328155633940,20284747107692889311801239791917335,5136281264445210597752152038677470094347512983411148902673912128002356,38168407880767100395583018906046608925775195485420927991994724,6302340075406541522141539526473511558755104869037437278568,481955747790230641705863406172775638679644120137259371,5811821776115326934455291361248331883069452591648232888686,5885372582610829827697266917257411595958810651916357261679,718431830285493230877298312756733289863304476051298672,5713754034121323051385367418242338784779858383940640233841,667554398655072103346765104543207579915444530810116467,5419514890275072406916778317559593010604389019594232093044,667531379691959370647694491497806119534553339792382325,5419514890275072390580564302221938376336718397479544871289,3235502991878057509669555562930528575153955743402525674736759748876669,421286934230408677999363863574156475955430256082071355147506473343,481955747790230641705863406172775195417352196263303552,3289508453860138940077387276918215907085766439115090716022396960037249,3525804363552057436403429169538,295008893182348861791984004,29731468214938431171946205729666659684846817526740127845243282,243560187616775628160583208445742065504982771758282620032642767319,421278898142443685222844056927118953648810969876568105195959802356,70273573750245750103214244485798251827888629583856980532808388177402863679706141610338815188241668607]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2560379739605348050833690480014230001085927857805334968241706097993865262307361951919923408346930437701932982872592487353548516279388446550838342858991645407255981252438423389682000856945366253892753515816877795143479859291522474379327309912191299238255372189646870188051260523146416009463959986419657365649894102289762071205802377676574557099050277960825659759805553196084068627956659684479120052193591198015817593714958806601562559346409800881146323720137728613304820202077474176300241121251111311687081866144452101601913369199504031236087962431841672577889619684757208738013000913668348854939474719651065930590864909982588504254725130533620374652851433324286469063950789985411023482004774163506095320742226822493357227788140815837224902925754321436005170100976598176364937188062336371309958239400674832046463969937980157648952136704934724938639206692160175693814553199823002135043082650562534802256399425818711807511323524454023716285033750789283262709784370267608370005593681085260683888198828295039791368590367138300754490398519075037805674964497454053196203402442048647393276232956917276292441851964840097265963950809829099204981679001794488209603166967945285770403531251762080559268790181914926046324108243771185620056883249030415178216827864782344445167059091733186127894988512736497267103131170654572247014513913394717112635237371282333087290556388584795422233502252729177563713733185135054089366918731520600173129830502202953772577829721790908607728501751909704534377253361564913184825274927228935786008676533960366818861975366873300117863914923395973923433429188067030236622586088265516229048726430343793383636570116838476684003356020152182089807176971922333764553814219174993190774172430961381114780473172369569417162769617039544452395318029607092236293408719057321085513818651130038920954589298920000620613635231723631417189667906654987107044165091273292787089435353366173970712398588016207509507964273182238418764633386575242436021552696871245861899791783142474632542022120425294769329292567014420959499773941466557494846775216186797051129314987422887817625975619067053602185266798235908016132337793288953521143736093694879220983148558011389621110269045226487676661649686546472139130823081935867537017194174981516813817747085087911110499208100242708207121254293540885250090065555380929760632946803337972640317566914566226550499931811036117140209416789918941678465108469380057067499914617747523045412686494421520521095679085167956433481025035748590608374207005692705580684772520918841121352962306050606557536612553152878100603535619212139688715643377629481517367626747638114230984793965070376492475077624234875974156115069038723840201221602174856113730894570320087836581126707981785026470812587439936148345325070373302633633742922622320332963109468271707106897061196749511972542600590586847162245623710219508528728562788796014704003950116449716390456521821029008466760785811708859564597740985674976080018345381)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [401540075926382564848735796140221530180618519528518911755652356623,443033400400555598317775017577772490618338276992146131,443033400400571947822772427027773713157569154045106900,443033400400571947822772427027773713409770733177854677,443033400400571947822772427027773713373741936158890710,443033400400571947822772427027773712995437367899511511,443034131374419845991667509105574999521784631017790168,54081314865039491183251669867854554367481797860057,553787821577567331096072384690245721807933236004543194,553787821577567331096072384690245722168223405754473179,553787821577567331096072384690245721952050623640689372,769328987861559418883606200223737325906862976470538973,553787821577567331096072384690245722204252202773437150,446454606191327,769328622486150086158120275911935162858082216413420260,28041753415712228661989,24500140608380863208166,17710423676590830148327,23319386932842583448296,37783183533708445113065,37164071603105231607304437537111596703166279398507763293018858,37164071603105231607304437537111596703168050448070625555569387,51426627605908013811584327180549888988508197426701680824474348,37782246776188785285869,5983305624940830658629304569012384826223979876989583416046,37782823236932497726191,36159041238945516772080,27155156642330121100017,430393384069454642135096050,394965289850239778287690811818259416904105076102718342552515173108,394960467760885128011525526590464493752434322700886936449912331001,618739445045523306174766900844375662379513500582993017990867245818,3723878398533908730519077182203,618739445045523306174766900844374932153346647237411704273795734269,63078473293045307302255402038431201629287323650450551909309182,506852567726534566215293211179456953145150216546870480740474084095,3763492480381408738689343707904,295012730393408147817814785,394968504118461571424901089525308173387368571179981622802497067780,309508622806799680625990405,33502674305455872432903,302267466461288337593031432,295012730969827117337172748,35758000814378615071603744931409061577231017617006130606562061,506845135123152387188181078469651004159128714394257432607403432718,2535598632220398332131711671056,2089872509966198230130103343889,3050435385071423718998961740562,2357323171399789150555843484435,3629329616081485396564151722439309272700745700278813907732,29371276393953984314038998062193429,29731468223919359937759076102470531877242012559778782557035286,3050406367162404153156858862359,24341238808618049698204561414707992,20284846084862131555655709886143257,1995246703465617705300913008057364942295717740440429439816079456000794,170161143728649434052584973925286042399,24989077512598686292373216516954912,85080409585209414523171599816181046049,154873074428072942082504217645362666274,696982703574227489302218528320417071815459,112546599326177628046681643148717228979767884733220,54081225634833447060275268282412485816234355383078,54081225634833447060275268282412341701046279527208,443033400400555598317774997769523084040781219291388714,17039108837282381347396556389648739557519088427,4139818997736120915357194607404,111410469677,31878135707108065434415,28041825482103433354032,27155408843908717108017,280504144097781209816554293,75529717409789720606714620571004201986641391165543997902871351,3763492480381408738680752757560,3763491271455589146045032356666,51628696337944426542116800203639314275450412576190766143953729,691534862308944814838938686417940079729474,25477192395710189867524365648485187,274453317326148218807147333,25476578377450705129560347193727816,7724220559364480418073891789264586059594594818706071542602,10385831804611468496931572916312908,5122812798393057458512424382659979116201596027064657675405225299467086,85080734143375940558267923141858319183,1995246703465617705300913008106369590816320227881259426817961421101904,83086323647979760018966177335441251153,5122791406833812285828858776777823921430650013160871665572873512082259,5068772775994335607228515288448357221769501032427559327929526322649941,199041508643049679512135826226270570397476845072100568030045907833841215527767,353229238704094218724562339148382630797503756231301976,81122975665019422141223301183638908880708199963482,430396040382586855653432156,29451267103344781351539258407967581,691536856231959202783787229005224101731167,16345060994790340168259299051343940332918416850621279393740322767536839524,3629329616081351461419212943997119499651986040873313819499,295006827435302360934669164,222557579671807779561968046889766373502212462905717278822409773213511987288967,3629329616081351461419212943997120709020383395883881651089,5149628050709787119682364192108712747536676583213972249495,1137529118766031441431368359725229262071860927445228443,124239058483287623425694902891930217694114993560494,243560187616775628160583322781947146873270874514675521287657151450,1808399253271382191143598776313004040744330920570854321459489829975678728826313701,1995245056956625945893690877287197778705605595322500445821938686385127,1682745398318121029067165983256262976393348185413619538787814436772761863001146071513236823039]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 22032803976048466985229315067324194170243692960285958558188558415940683185523531610268697435959224575995845664254627270708687033852858917712242678575368713902734511673696313039550602782627754013939650325066825614372843582051825504549336183108076675544071125609221352838923950005030047581739436024682476198621634073649064567010439583533161329195276422890400354340609318517646473719285972956295149608375000302095106115872153240492121469098741094830470553954454536743517172169740586163820552452187191964622505431665786068096569584936698454987598596748995995012046235964053013627841061829455071764442522109919951233603559912200763714053026212618940559793338472140221325826531532012436247257729665163011897483263615001943134266714074100414857491938202427612093343416510736937241632533327997929878586693004531716720539699558771083686063937954299440914420564424765955579591060510581857745151982511248255629033502634977478289466804904031417924138672074191563246485502740405242027289798425869480664158231336837671831538529334817321672667648135052256118078418077144265057111170582605472278148397421045377360680572041938369961652688439644527873678861434125838939952003366797921448554955792934674542692126025669929737905694021983738742174243529792711923947171578002782202800205642905864592111817953856304302454455194215061194087952290870034214415776302167077070878080725588643580578970568928350110722875847632439501872549040159860446647128548917828101860810308163033361624028256234979308203656361472463083971862640330783470708525104688781450945318935037720662279070725541089000213615502364687521741916551347993320218365228791789051288273640314916741647728229655523032486600143408954067458321632141928126036851520859095069230116975385001817505086541650262380132278534255633927868807014302321543195676634887277907879854871688550403305316338434380424435247025036998480963467905656281224092500068172999050576076266296232837837830578495365721946227025339475435961354423348858943640501499896576773119240075915527916436224838579511489998639337459123293881248326718480145728247736615980795743121882110749433451073050223165974095187722204096911129485638524385153416659416458920018783876473851788886028874733502182893454322965667265287526039476013601359610051237800948031658761580131294177253280248119253630475958967753006236778204375519249642077749729223084401881335482463652987883887490284916730781617975976548052772904027108373065033785329738907926028563195987598885477696104811659198669649871989777556354986123141246766738018065066412611454284231434530282719814723705618638584980124127984392132758777708152238596878578440401816614012716711069400777568854821418930542781630552699768109105636009811753699096715669072149900018836073753225370429559205335220564390958353108196258736676043265195015586327969620553632083861283490331053448761455758333044186890298894161778728027803983123182995601426244857153711146321039152031400035291810160437573484073722017503207586545919849441898790480570644641673750400513872386737548933267332401767884473322965267023217283990526824160776792872996096190909592305712060762205441266689377546515642175284431526533590041152330322847010926942249029475378768917323517410788844884995933980)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [19960268175372817058301346541952270,27168509196370175445043828443047570601801953976849562068540267840511335696,394954039616326375499282009115729824109472679653947250943418359064,3289508461896496749994591402118903946820256007268626933903655206575414,170085976114814750708290290834065724085399296245367338454845475008655783517602,295012140457883555179683258,443033400400555598317775017577772933340196046021385680,61870744033587206959946744479931762836901783692021293634084307,4152075346928815304014919522546491401583025643322612565875770853875157,506853371195556695710341648501308459498286731689399161391342738905,61870744033587206959826959768078757316602843789082523396267506,2561504323994087981607906549743261465047943080272113270802978790366719]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1062665307075496496971631545313807986933698590272992038590462387938187771605613813587124535234893316381101600010010089609034157670190692102502367700772334707457552026662751193266706334822876682238346810239041224243362005074000284235689248062353167741465817364984975267911462976341910642539344686171073298479204530299467244264469107885870906518063484415297325374982130268535845547080164139065636262496026980073514614363423845121417678880332796380340811316872340381728313960733514831961575161775443697113876297921786275420898133645070375574347107507471733700007665499948290412095903846615261372055035039825853641391426837973743330249256574446403953332077783666869245100523621355842450745863376170299479597681076922758759028640646454449000030229146922447168551585882345844268941550031954464967409738741622928881081822289303568729987337883594421537231876958244586015409348240111477575452040295209114048416161542970154972942827143903113154395602248537592408480919052067914169159646052385147329441817255520954311377421440358840072940721646057211462645292346488077811344044783154577060778843525388456139917999847736227331466528416039315968425919117644606091374285551568442403118891593289797700127731913577790514120381677303324315559230809549879348613203188759234497737935707290353154287216438068445545065272184318408926276691241695227327412159075840393457679366544353923377628819992666859346478544272957032219308987358759353788305315964110633760239672002240832100476966948080057457475070234145194246928246341253357607802117244646182920408843626975512710666211948547401892264539278665293005734145879141579201642676035120693802993062255887216167595975718069338436761674311657159604989023197012960013672402272807038259608460783506065659400820776818948697018834337839611809291490832786806509858593707888537508087247599437685002038806071477147017670268977170666513795871065855163670767691428033016183141192663294540212967286733376148834795419529688426317913384666683042662352357000011017024717073055307590386062286473891436685904683337666690344462358523356952187779056556059736811633669980537093397622975979950039634131864388119844865013521364012815238671386999924328468024800348510753519161277477004164468470067239465705780534562552478748034854447909279976846803762822593465269242908907566862193053152994726454224210351678624791174169605204056454271665487830927166539861295491563228003836268071155848936505706308696591773016118700062836406704301233340837821410229247378711199446298876366138787983655144925109945674160741472729734443511952464019570329479124971597057888398344079123601888749592265064428816482531390653654395602030182079458002627098610065058120679483014522563294284630377478202376065976815605146751090458755325673624388587511964925027317828738012622175203472807429213)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [506845135123146399414902454418771465114482328267216889493167169094,2337504043875939576551383457411,54081225634833447060275270700411320693514121830184,42185753018354801319304425690122935449231032298795170666569520,443033400400555602306108259919703204551141093379334074,401551325841492018633852872214831738423848619708664461035341537212,290176584987527429410316221,54081225634833447060275294879223401325431813496775,3629329616081351461419212943997115872874545211384299184094,222561776418900224833600504062438459036789900830483153865255081992327581687786,8985784897737003804552198558303985541404649338805830167674738318251412809585846575094,243560187616775628160583208445742390053257872788562766542047993855]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2811163005176796526881186529708716791787007741914801489137383394387686415093668650086468246268642096881804284109522966471377333302509266005337656742547193520547403364687317524056591916440902221871560295441119028694123736363146538396053277122844305745546696564448660153640732703044265172419292817236492366722986401344521581881026066101576411922965292140834736463088889452068413293152381536033814714056460844454105225169242239030816188738082439377133214374139210535511280345317517365939304244748625064216039857526121230008656656638754518344081999779873490823162507517201771133297429128276170324020563269715985992659630717318495909347753404853606917130422317575588534495614610374763585491653765731882012329201024364286612532937569722739055777023881538626615452656512706203230216988036095942570920034243193844540149557642485129661517109740317638556657019264589824421353877659091125216355765055529108905192698172202129698379158941418361259490384308185545460505658367889599350629168872061839673507476699872204683401159015143907217183386888568927387226194990845448627247963603928738838706607773957836556506993389668655272139346561720879309910346370933787406957969677978361043776232505886871901125757805869465714822538538912393667076208361474740146780742106371578241537527149379511683938981379562000024424642518630974957870538194014139944363811720666907101047488300945162506270635205556081692730997995471232367896861408438107975278729198259747842161456467357325952904096025328909423516592681972119618712495329238714532361628889179005704327320453938113297544869700525127495095959142508838069264799717793952972747810154364870069801058360870296833776082474223504835655984626404922240668029217881493030327943070713012688040157393108683563374662443987958532486450556379970337408467918994502956144114423772890688661182770050517934038401206833178999635712471292200874116018862877231646936831136713712120628366652762791710719214879741108821456821489689500589483897031733675189161396428961411437246527765466611614139127017649432569249206318602849030578051315882573530049144127896699510335234694919200047107869622085937251287748072654093381094402762289249097301781778707106562372080283040605773375063013025193309210446560869393069333120990277662723342745846517434937926142376413640308795633938367533341984557837988324981073546099625338001082407410328477710545070064592747667319457132062883987608622694554249582564564068030385561446634061161745887310352248561049802985161371113296883884833591751643965788300595060731230558513351633855433391611620278065190180734069539077376147908562783925109878235777911541657342556250328231241334181129929540604583425181694124750954615485253936300796748770282734078493606958823060280620458573441853674353511924493759361662709586060261894264862567511339562897229067663221537798268907604620582926241323992138451308)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [295009779274642124652568594,46773717464515146484861942164816174854882871959579,696982703330798946680285789107014528720931,5713754034121323051386698106571615163573032715203013173369,5442024358653394139766602638102166037320360105,6601712113627129768100008630421303795595010286,2436495720376169118737812447471,5321267551286900498085043880353129932866388984069004124440,357111653010304817475406446545044754339158561657535670294254903590,309519249212351205114011948,3629329617177656226052725972110566536899382784288789291354,3451228639543734877327714877883910138189258333508016334214083656999273,4089547767405502837,309521022117447692461957520,994192928356870053897606025906479182465038336266424108476472009967176358274206620397616423328,37164071603105231473401965024254627576474960759666800187073000,3289468952108227659373841251718903432363111978307016561293861644591604,506845135123155380343534332158827485295762598355926350851291931128,5122811159316987915196941499054126908076355829930013091978775385530879]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 52571077557104006750942087948949975085349114378325837384888401381845745765507133247896840065450935244237993691112289300254883555438361216351459382155665642765675773429848870407653874406273330353904001467692802956072975205260840610657573439425248855908088431831422359052007092911634372475829430238830863522362404363638698961153408164592528715075878062819289311257615624545308465352303320375214811285285666336676776221402988802530389627323664621418841032293803497567574548056062906482845442268730411489224430702001878848988415369108352730011760270293723002853217447545083547765112827178928902618793389985627557692242575192695244269243083330403030491981374635156612102543652308606224930325875969664618213733803087123684976562450475429283016553447340471598942500197330323319186489680214795269118450962099954218978710953418154882149229555659239856703638797091531524050645762598259464703417519818260447191660648012114506959119137757046832872382285720553753058832075449424466579284377204733279905092609562065039356972751133476872997106898025576882901620667521529294598820563950300978855314006936177467676081879790112095307176509675019764452069632601366618025215958032523838822434958340497227047287039500958801164285606118146157303131639948210721364590729924641698358842148178212942543955491381456993710440653435029821422901589057914052336155010686306602476478767276862481600642507904483563006592182827505957725451377473670327583933101305809079412628085180532618957114152020487755338674734317811741800092307431362122090780915703664925890839674409193572976805426780734412119718204343895149089911401321093336168160797544409351363120077505507427821852119743466187602895353503612582222236384859000764680725626580609615995884778939229207986853010219089568206506968595446937100826920103059777403562002902663686164467127628329316060500724468903263240602992115994068918466557365555403851688489195077403333473179085187111550486410845739209922735038406446608084086197539451514948848519497324386601944518177755872380249962413604920394324803353941003226254458876557685135551635029420723767205352839434738291066289077309894108934788238689572669901567318988612105180983615604764355701838178583681235820234637063600091369560148410557656908940111786665504951413459998470896896210410586756555731011657320915114253391323666503987555906555417997120273611929828134885598802195835655069847009827792780634762169708227139270795849412358165751191069635433677380101811438515124755569076289353786502201569856589183189520589219575319874129642502992579957193169902806269778727170688145617182836669001998943040974898718439068172895657426471546284362467418225596103962456352786982878801793936895258743471376446402910035370849212748961937096975614894554613852309671407228387496135096264961655386649081201551505287868713527670749090810719806012082022656752997112227454016593408021306848614434472)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [4536629834363431576343013308624832467831362045370757472959,3629329616081485396568140055473674856897060051398329033509,302802570015322837961054233491069754090245750511041505522179040102,3629329616081351494091638865242393150197120060433282032516,3629329616081351494091638865242393149016528439715870729208,23854915933161753925017248866341529796251827630309100737286070939839030271]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 45954863441839914907034040334412084945321425459767215787433113464536572467487509998868758455877713063977563373723843241335717674919296014717290542398395079049797007236526082082751859841686992001502335393675288758013110377197777641615724464143009055273069822916268448981482021005934880776016030717101552362399495678009511058144138266161918188718660062219610053853117460983112402604170759859088666028849445799946454337164461336450636151306865559564860192332626259505054399757428686174632407604993505704091903047822008527643605523949453786787508123693635405370022232551945829136103851938319478837791852394338804229963041793510099512498064528595100309660524168638936542793261198535415848975865113333074126766399200080587652023193315055002125510105499231018911218870606341068890130221315613296037580053075305899574479686518794267645579546601203066774406114889213781965503691280281955974268881191999380244855598538194764411929881891394538936689608354433307913449579809087902943211418955842863545002060332658606195302947259304453409213819356994231753657416888955910052590665710806270460462862902806462039388941859445295104825622530406183719121017172819822710966226831261149257963459421969004905861037597269848375096991346548291881394468673405985742570494006738145522406687044059299370717316037710426343500498978915632321330242461738199608243133729079854668912309514930511917588215562920585591417563463879339100733016207831720742907335601778463766984270015642100176691741594859896960922144600106635274860968460944509298602590001284558417092372305916845627339479100827815139850589289888827762455357293724969091941806896565510805110527370688722407522334478141423460898078629399997096096154670337470682526619405033184582698961444889037509517072247372953289817304753480697950887475612083909408244722142841540557780940135785073903268473275079356564059099261833904464791943891487175541406792961045619173272966678289397393749794914065669611696121474920326023887435480072334067453976004180269597534009895698284679076960496446898715766470382382497882428948643269647786804974228145857651567284155170417901491039129674460946803977819803641095548041321562022428186021912484633220059673000834692119173545817029398162276908415019205760083799977402166871628871825932701933357407104105302317549813595001234964974684706481672485048459802534316293481776065316083567974391849354418001728447237713603043123786350252754132603773667071869042054078059871440123579892220643873509083199551045409088957807399721594421351573017271954877616963742958865374835621200368640219448720723873005201450918606142350033460210123889599942932826733379696997647720772194778593738705564323125195751971053082449508132587058041134877614314848551795572085374527656920801699193258352057217827738115257534911214914694792477813775154408340665145258074146213)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [443033400400555602306108259917284319894243707295032337,32945859236925382089405301965702913616071901888083739752195094,27168468756448365540458810818667926810783985090507689823880433218513462301,47410214192686277518092425283978244104098595239429210243785764,139580008077216849984969926727467509061470504543303,3629329617177656226052725972110566537932400452416524182650,5811821776115326934455291361188901086235098300094272693378,182566099571367946927137929,156866835044509382479182071457368695961,268411197021341888339993755,366991911575431218819200791133090735673575127589901924732899353849,14936023643333467966059172287385713806830084987172381738689016854225338541632442524943,29731468214938431528801686378188206966747024409243649915675940,25962752021863695295035905062266149,47609168890788668264435607660213654523701288798313487610602860,443033400400571947822772427027773418009663974692283763,295012731132145826366580085,29731492749834324364596604711869532471703022495960818565178823,29731468214938431528801686378188177252558123509652447401272821,1995245056956625984807999205200854174415968678411975530319246904976889,26123598155872401155583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 578775470346908009415202080651133505422450082226267698185798775938122386403097159985533726100436079500755437101996178202023531956040199284006342061595889137591691797934027638471467506601326131366219196276781680760220471839221191819917701432699239692677951082646727894864120100610715198240291324501379264545378948997971222768948162106580931186827277207979239761642175325482244462383297698396760394079466215612373602809333933978505018992720710680356718772778403964227059858045164092150187274728486248412459071309634450828787651456586080391462681831001954839675429400919014665496582514541189435771815878002613433739511137367983103001340473071020526183476776538925031531799495057705608130347681777607872489219807370857635279309234731684450796414874334830758563242615684565635718945312709935736178075579184366977910189237065184845115625126492475617011723785744082239838526737201008700656063345081545432759302565789426257635777081552439702521419355425015235374064787456014241734873879846439769406130436902736637636157427024948089231839620543456082851076360824968760479527033300624168285731523534855228045872096765810115666721195788828218878648746519145216153068801862617635161200115199451532104319811562634053553936179768655433416747694485991796446776021998526434314342174369977682872221214895881852564950222077264819670950944927411726770482846391379417839018657041671770566554234340670081672871286326292826522549469527983049567275667429751007632355541178601782439915805833525760189084416261761364468515577733585828819148102434118069464759751211704889600490590481701286720392039232018722227909389585989831713493615366016821966853494803635833426860416990544331965749022709175272863621105166984714318584456331633070034201319925192949309522691592693909151344170047520757925891019290145028930918668130779913637481942461598703973615933172327389321133993668779908774879308062147177467892448592914401088712049063175495116049273387390771481588733782188792616394485286054654904951477577579892599549388963084345217390582447744147051802998944226191618359402538611248668372894290213856905511622887255551701942877488358548655512380890047139621645324903104602885343744197578590655496379617721648469594165412095669556512274946952581173837860567770686957318367146054725456835086493436621827760635821127187671954821138899654414993235869706146740475476433042325700606862066747425990389562424145095699618895510710314162165758440463370455596827725523466499966388682440880547784080552033290354461503518816247297462615002953014722280473979508083683905074780077250736906283211740166649106310111195937409434540662491744983270262241831201167811002539433037354598531328502267539103031817068826996769307914374364768555531826682883886511700815801560587150173510326367846839762400550196423583078240467758807346768454348666946839183890150463049435312933491789572959549357867350411444883384391559806844103845145863949603822)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [149922445516137997934716485,33507749037381269130146993613137591,54081225634833447060275268281526825927914183124709,7699700630710626179990653645286800631972141024955146888934,2535598632220308216141518104295,2436561009454086264556117321448,4110115682525761090597178861289,1995246703465617705300912339035007655201896575624935433594815810299627,2476177510334501896353759454956,34014785408448784209243952440687669549824419389446780243175083645879641838,10571250206807008466938819991867674384555435785,625321463274808131439557607063179638817044798446083739659281557331,381786788766734741308321574672253185907685345560058528716475525020,9318015922230603269332015619405454800305415922822614542237,381786788766743721139890609438048905564572417850496961875756902306,2655798306902003847241560325146306002106876825915198391665195385546664,46604832613126799476113473470734031482871746086008657036634059,27610301773277912037683841705858569158240633597638921434029757567981250515,33131577461834951196329963039556608870379036684642851899590431771628333014,243560187665827467590892785708499090348152448542640889816461273077,3181597900853035994287216849101180734799877706276751324475911501178871,127827250607163865755802385560062476988455587818257019756780196803263713629966734952687615]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 12905240124306702440715577479299977240551068787910537721514986491796932281468466323275534438259318950918148517611161048162729614559580629337584834979566565510866067734974935339504723785470099217129907427629679544143506635855336149515487424270907148638741625616139575122063070667344810686682005011480880546947945878028653117010533079826456930867863074807529769169631311245998541196014708535420555986649527048057156238090803194930149843698009123703949061760747400864135666541516173618287585448758800264168910891981672315672325765963049712944259008109389741532677672126631273187195310134547193000389854160505568396361830571711246479726763224539239005502486434322820926674284134808905560259513620305136461566171224708423430499876628253975906105664855384722933906110133757527345905597154600714570436524252926481439667604292543831355481397304499138626592634215007687854579058962925443624964408073281049318841887289831537158406033012735514981400397790829062042573646498762561681859780168219303518905686061792711329101303898076993010271913676451125026376300274766961488313360278775249578687713805870167586333488160084558774515329453305512218010926266832185282245544679125875591373014011216054501067050071139101433398223865779137727448894225753814518756818840486101529499601865887335671357406514362086237135435135332283614941292477233350410330192875419794447480487695518742506467391905910028557756234924520535894509569902719014983978677135854903185847853830693244505662404911738335682686773343562641120359884376454870856299515916306991941898807063674340547591041759718455151167346516353320539001839161954157853909434753552622334564150437701698525612501368379091242670231415374699261485010655169744453717612149167291303481337627395087284520153713743165061693098208588250315750197074078156268848524845390278256494758176383066165005810286596185698689831039573722496117980595279528624290289960847610358949373193154750974763543734762449091662978992253064253570523072827634478954580574211823758811257492715515093371873010010277251988483593330571091331625443793054185677922115199470174192068967486086284524036932843033995320113216620576194862403191412632603539056022149354682785541677521435299571059258726691446308586523856872800765429896020849316987449498259863091155255717129714676071087997126486832381969047101238372433209638946046560045479481435945828833588201407822652738094650517133449255018253636205096943632978686001899138023324546015731169602809634272875828913401710224987296638290764068909554249180349668940588713646220180195950429619021084228349620104077656056630196499716950880423040100972608281903769242041729160928864848261140917496250461734122016199300704595451122649776514699584844950646369041744900308990637499205252544899092638036970313447524333408122058684257909279003074292363408255526450676697108783238995326584540947265873365265746763978384561837345)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [226183592746909665201282108361103041565210022928572796057939895410802157348942,2436561009452933268272908626000,3629329616812280827624987856110983083782893476465406306704,243560388606642785195399806665194067495771870204023623568312658365,19960307789447874679248118713346496,163513866785838443879087453466461399491,309521022117658816412477892,3181655493512542236498692273022566253734250303917500812701506823186917,3181655493512542236498692273022566253734250307544573419450573700131306,232516524874543930490452334104635989370757330501901825885323005687221692852716,8578341576488802208716122041458126366757965126655540260759066503442920068836188058583280837913087]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 953973224279488403790581122191039712861141226350111210177862499657399410297310398644382661313880868828134363743416371683541575860272706114108870113261609091536278635793259523887126263964805745457915520840963153084038890314044615219586741302109839886279959937680233811253056092813224835156512650185051407240202452836488070103019482635343173219619901345946504695037161462355459203520011185632300983956447197652974694455330320088967475030633761722361357679850353298137309462896705890616756149407041748403228830198708766030083187539881255886955801988191831902586021445568753700553168906524027632137224395475583598846584187212491528826275660899639944907911536439617492400924979860353039045298422493515825270178206092638603748106882937913059637577419969845391120729462561518956561151084336280831146042128124703381149767119602903101822699392319724265868747551545824172778326611057787009325230651878583111924291375729645432212929677830155736678540617535257552660978118452709633529293401517994804458495415610711471151676193062394486615635376865091110875081300394442227853141406650079690568852308062958185103737830501780846486916379361283956083467123951787106191561728028675204871121334350302955421417198246369651381094570038571727324582642218050648913461129546198019987073404524474113010862563342008349121638279251086190743115335344912477265144316293739964219345783478964987203258370080597391753435285786231264520191653870003511386869353281608300301340247805639932491820630921952476674511776266234308309644438537981369890287436283509890812728099505506890610474496319545975113729574497736260218074585041362322847041173858974122593193461025716492697804281745196953800758874922260715049066346836925381853278291837379073385498215467682496023129099649064468468578095171793568890286238526599636030005426376320600921150191122259746860865010464449160594208274398701110065948147310127633640841784157229660381998024866200163290346176601416381671367304143078500295359546106708685299416703767764670054716386004055964970214354726604477855701295085341560423067917445047414207542022505760250231574416211110965842283077017638556760061755654455205091190481917269041455149235148787254404901052630211015892402934147029212602064915537453837778844268140885858442909914744638706486797732599310328729917779196127875874530976864202180270112187742933714495708898148005010390716549214792941268761484582848003198924196721313552428240831357779485415734260626790990531990189223087561990106886762288082920539523009459159466816015095929844870437893512448772468772580277686257737615404183003543589552994830427278094993151943928846156656424880273262424901688779627028587215907314338389332385407205310041184606613557115355409531944864827454180278190202041686332578515900605149438162846562329569280928128034063305881172831872729879951377181)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [295012139304887271432153631,4090308651047897095818109217440,2416686261895963800684104805041,443033400489780374465940840973375905293224748373699500,231610242596435245593143367304476416569290562175821834470274272704454904966078,28272734691947661815569258704159718819493476828103251278109623842172234690,14085839184539957939340849305005816844198184798751986445381265216549173315476428614615,4313902496836928824923744997006988284532764541363772094527298968939484,243560187665827467590892769370957145108740617514445890580135209962,122356330756244346685851566204737496773481339689105995868576877799099348068555980303952888,748373615311012829021070664905154990458662937513651199]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 68076465287442354580425839513522374786346631741016277234813721209437188511996229405433430807659356365973531750096485351367874007080802636454257634536562959123617177021096824571870124277427674381709367093026970378679259909466840390080118417251776862048034328058499895200295053050109563639770335277387699580719251683978279074302736779997970812246691936069509497372808873091557208779113402816204412337745861584177309660159646671592412509023060658932100811623808113610696651290839662322172488334860630404376080601665947297690386628938778012924279887095813508956116992902160484241931770064888615679908911283962547550404918721100098597013590480343346440635960691800737878175008680242646221951417691113637584191999606236772505820335124292846825506440857439987661172006730026588716535532777250160559429782096076247008538408416578252995164766806529219959700653080664881176010769574860121197329673912002462756177292865459429096594748973024893530977197028607355797068187136234158931700134312114006229396220349960138481954296291422447334120692865788167352346409377786840546705977475785441488170631035642666296468114737069724530323609486038824315058403507872418788459991999299810767672601892660657261127601236958904071267531628567143568805993740295112749515160079523975354575667725360840981627433617846822473027031900013718522405943584093835769231565201853097675678697161892749706638006857134386832949966351283978259184155731180226299731188668051573607111875282963853237289284747574663715366706327283415815181737804616478520197344291931769697179031221789117022749623842755386850903921556048307565456408911782975052361905832867542769138873478102136006680939504898418245464591796932337537790269624293474757882929444947590064706338126353971563624537404081779563736444497642171032695599723739128085351933619530893435080174078848936015098369115300603329143316991775056018010338855213646043391868497374118408863468343691859248909788001267605355231873898220522023490891048626889462040604566069358571933919748617227833456700318521781493020442345510400380985348044202150826752764784619986258797895692046228232438394387039730279658805270113428938790066645283802782984988528967317775785362802735564175245046948329645325616649066182047916162321341570478779759190040385981241248099973111174896220329430461989543457559324547432903980649570254990796865322341842902787110061687408366686722281094767003955319011688149370143797135086866825875548872072178311454921270495834799200515322431937355250781572505272447530081108914990265648823008211429828702509795964654184575139986325445165919741293155607785229866205154216117619911747037431462523432932983184623524998580021218192045551708452522302518584289267224328146123993813407443546734196795503777878930861690306259777385313505718046856529074996563100536495549042185034846528201814725290411948433885850649159573191872094957344172)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2547958520434342109369000622877710342729185339641835935509127474342969,3629329616812280827624987369253895418818788575461046676646,2547958520233401288062891997145713001152431618051025600588065482108078,4044235560260212744833328458923751073376509011790933229558222373711023,2476109802223597346412715404500,3629329616812280827624987369253923224703043608681827462470,3629329616812280827624987369253923224702953536689280052595,39315542328431402008105971459465472250410663494501808242664493990540143996,421296574975864003817081426241393162826278011293088269526905810415,117382369542933294128212017503399240610970486026741503311030771123066245948744302632529407]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 29074581506179521071381800115659303228580564110200477401639741899242843415049653985543413174556890159259000973887315018885191987158070416527076956237688747004863040900376940101768180037207006897186088642893975747142409011738368465138655086076107438047031586773097591229067564817015366910158435974175116831482939507250971952324214442180641765681516055146511407491035824763591080932009250244758183216116094904253427368277688679285730281243189535299865853213541428792319622050937331352711615159877377863031515886898095299995487647217665884547028564107711241279413782264222968416723847928317034538081725300222311193320908220168724413135653753385052868739891515607928726903039670407398823373153741334677155494767542825840924135615264191954647340132046945387334428703089836764419196596589452816329293362713615492248005907945872604574468969441961726754441006073635698775253274132147854854001247085162815143049458777708977541299543775499775115762302560206700023006925712638094966636469749816359816315349134429256290853180960516358197816086316441299988770058851020786124100897734019200740560859118059417063882051170961512105370470881320791345266140473218662590200861682720040348997715977595736678437275134988081674309366339951020620089436504327302636966910607141219257531704940810499542023032071178837305803160197092449554282305707589045570880706432969533416862353416578822121289355152265354319141992205108431088075582805675976555471779371224355822234122883900017236428040270384031672658136788486180502186950100648668592682454456419907900370029506323358095837875230354143164825882484932505215809199571495030682280675706687701527350210999280059095918448123407657477341346891211656411076907376208711721934750254055392946800901411975427659040186070812063204576384262606573344217206701424870646695929236644492231107758772984349712305383905391505608606559801847348054466916993243258123175457836168292207273677884847462650506776505859605323496612586157654596114513434495533843753427277420375387168687695377616982692388202203999209171895727071736598219621347458853980173291050024326032013668823831053612930854063922645109389350067506254268173445259947758756620223590342434276401038623740642188905822934420072792530617580414593256200869108880891151130016830088709851995082509133053237226542319507918074459211736669229394182093696625233348081643516075833914346849499839574036065560998697336038934198975192899091062267752950168973825754978371271242930890673074818197636096162477478504270372285719629101927960935376746911051993360150013990792932897600738023899576382942375761585852184824703576249298203242259855329414762145870316503694400942408211349665270662826975764087022805840601462582330322749517595948041350542256921823925264409949261124564626659057607395706767620072710223411747982230150084241766170191308)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [404831085041063895625610831432664929157481744507481625461760224782,77103905656923706592079835640368360978,1995245056956625984807999205200854174415968674784607775665000675208736,443033400489780374465940840973379299890451078139801258,2436561009452933263878620213026,16345060994790340168232363210926326929271986862113430774306430180446367574,694466123180501614086993421096547981628162686634094469,309512165590534122772393873,47611253147582335436374961369265058856529534069836634586541985,443033400489780374465940840973375905617483921544376286,421296574975864003817081426241393162826276802367430786683876863999]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 60390022764732058648182053746632658452743216719079250664744232661919921029583859941206010768421072001641914005320360577590676780842103449483527004491983676272466318619858663797511523367543876214436240256726678234303297490172828236451492015391187871419320020151263116895886631692771107052471796489850564060862211025818860446840328699031508699544010904370887975939243711822023393635498755905437039206834552101466032880185491028190054689467328824904598747584033152679020245845800022421912935302721739160884440410653973927845250694163284325111538353043479951245413655813809612067480186631765907987307524311593529060729999629363727192774966225020915934772957874444805279421708785429015029447540105657077055296313087523537560090459624523590304650341938122785914126145775090930922709360278014380409313990114129464780806432322064773526020750726311854837080307835405036150696993309784213934681837381775028334417127886130854345743197730788593451392458090963973294683837711985097685594866071168757031731582152938846472325245874019534598808704234250264907942685685254713411528747483565657732401159021215501475142855970413711129887953569702601154947466301578248996615246858865880752432514893772322356908560116992288944517566961810285674463696409964284682413647969578926147943213212188584453429079493517897908376812388307185219289329722918157074096553896892872202613385415627585878794101901993210504473360580215536055552026491810979889237979318686997345964944390749441005103315687653137506644600451513280281169921225072477318235874631770200776251021379856525911317716850197532233113268325838272490696162453195745575670562678254486293019889196776223094209461889890654389433933645015011980007507574400356060825360718177776648408320889916487138046023587123024527150855920763658657123217252953893301391543555197809215237825735562712801628969288672798378975174699628501076696239523567809524312467112086551445027316686895926676819585845241981320026399886788119737076739923241224214919691016897874159034552138793562982659513989998790722942683232980060960802053288780462992710811921209561838677238470446051854535467398530229864784252995257747615868006101713905966265010141208781913426382356165676200959610938065520357663005806665297743977452720620111996327217552258667029576965915657746420914088889111547574044642662091379578881291042218183086650919801276638550042870005349693310251770664392626299949348535991833706313552888740193187373509444752362195030977820377609800788578560647345195060844390624343000067685478522444700177699599837025711027250051005225085045552508932696723609626770858637137192656209560438618521620062880727763909899897251015828874320673211860512251600882038426153254187260256590471608878703642363833645066339340421725985313025758655977492994675935581160026391247436496976583935137456154412504118656510954942761238692762015210388)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [54081225645725143367424419064132800921521894649995,61870744033587206959946744479931762836901783692021293633925262,139214632667884124255419005519288438306556521410948,7577100987441488897587199529132021007543251519464096592272,14935823527468471062091381545168078822810080802815048913673553039120039934234366603682,766301851658579263957408975207480319068733075264303542,3289495295849698036400263570447111964846233490702547976520317098979769,443033400400566503304901692012358004232117848514687432,769328622486150088152043399227723578895488595839087049,443033400400555598317774997764687676054343070021251530,443033400400555598317774997764687380690265108554641867,443033400400555598317774997764687380528133322409046476,54081314865041485106374985656270591773861223526861,443033400534381863531826900892404027299161372191814094,54081225651169661075662463487842288442487402852815,443033400400555598317774997755014793541727357745689040,443033400534381863531826900892404027407247763248706001,54081225634833447060275268282412593902625412280786,7846820202999349948971788457953962775059884905918094045651,64281151102970674781976891047558863053290577437513601896083924,3629329617177656226063360445351646132973476627090716422613,9318015921865138640682282319961498319557369820866866508246,7846820202999349948971788457953962774912310953328417632727,443033765998994177051678944379754931940600338050904536,9318015922230603269332015619405454800305415922822614544857,443033400400571947822772427027774008521647115511722458,7846820202999349948971788457953962775059884905918094045659,63075947566781449666554215388351019654889232680726012925669852,29731468223919359803943715876032110731204829742015493950075357,29731468214939528368653530908356820071391320750524858024948190,3629332611063760314756858909788211862012784734038997791199,3629329616081440795073754661193026200821856850355032093183]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 5139154669614345183956742216195143492486437993922521707880277467340072584789377985283965078853255074620169561736686710066204070417909522998204014273467195061673450068677894344049265714513235009138310594946695514459804030586144936222754315547099922030607430686015360659929951089637731309164675464018054027426905247276552570845371183385664818311266063715051892470685155061497411042282256907611278272991794882898937371377594647810637831441126000719534380490223815603655639833030754582978767416503868950341553908757590635056587290891381093289052024307241244638110217661335966972755481545020007308555808795522731189766521069805233164265275929119641942756406288011280175267913076427773615180284496837984847709967082251394407049384950598742563102583539246733081688034328363937934595316813430835667938094193255307802360360437762466284982616114363523643355502075458145731276520988657135208821927396325116105304289996165934223673619221666924244117505302354670934090246775731536429689162952240523040450395305005227568424853392902103575038533646630571206706463424617105738571511594154764981477704515750082960580669525932457788198868912706348231763344461377833411858368390346890258430429778106071763535774749326666692244851794070951698660250923718646578231287550806846496336120974452296502381220628709207151483475645860943457776772383894779921168646375899505768231885031395016783692224486566339753472720900721464461531693584611671313109770002648818078468344647474506423541699162779968853477549972620937550649067970074472709560767172584441190506223456230570158928833639328556516660935464267565882486443110371901256537389056418058586345046448053020935381513718767214857602556346000287626026190846942608006986693653066852279197105312385954923746834859671632232590120365948093652397021557479833697736658435480418269735177780400239172962811918403093469369684274181166923839776855929028843176787339587390605305999444197588585779534894823796237494295541449171885730565319111508425450121641154332018589798995721709123806585243045635406681526303266256683929583285667818409697178233320196779224781776393896625656604557766022117409217850668709961957873542444908964550970551868003679039488533542461683884729001196422376463381216090660114377285981446241628614395541609731933063305386066402471898063959265425768348011834575707032093755979459958440635371619574642661431325070531143022134755092479848848924380783822860608372732463844127562692909430197236636119020836551151290673769744018522761052277927282984048364710562262318802163340016891188600696189177172742175751489605284039030758113377704551215051751138252994942610539396504467996110442063641534534781227454782463443850481038939994437256930871296755478484435990647789328856335329554250248676112993002829471335522875315489951193101030471958792913039936225467692035259181274798678044556124247656007077345497118558884110044293850052007433090223935237657638478583639519092346359702764851827618830534076134246501691057)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [6601712113627292265071000039761582160515887807,411425156335598480877712446194857471377238452830509674187235193668,7846930957054928522125832851394270846522607673041117705067,6601712113627129768100011729474308178799686566,6601712113627129768100008335111269029656851372,3629329616812280816720000242559648954759738978527802586034,618753907978323205146606115011110031464071876173788495376896947128,12692404876586937250745,658548258941457343969057165676720905108480789339468731,4610189620325083466315043110179827021437286173014276109253,658563240269887618945419882469739447737636508182442958,124345623509166551674366458912085895271147518577982549329327887441757258209545011336147967]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 77049452967109213498501843139900524077088108829170012471693655529951321481778204176223703510891095669418891330857201148426493741632107799177967223361253714913586013004454506497441572511428838840614692025068595555521834534378507016523423311082516930805886652396370753891108193110159497219235179539853381169950710038422715099668952973472435296725266444287396988855429512186437800187954382286795639414093900106039446436900789833263907297212440231973773715881022830859284870249907422255812282989625814860616701177411431268040812345447601030783559195805491029787622516660254248051225645927696123497807126947338502743436516955196837431658698842866931556884092249046969610488402992739480524770765419234052965865006219031852398096103632782493707141771677124704106812068562515140090519191590729270970420840841845878915283619213682475359295131453231573771742319479391696345816924796088162176173177784730102580714185933643604438166817518372869633178418231721128259987998566825209652332871726187214819028324196371120533699715601963721810710431112259230964675924780160992210400533643846556568564318857136675872362138493326454735889760929852430631661068880999902046680508358753080855925466601638082570628409144089126914287708825210110972664890032697588406609817816914664177760132244733560918878620550842585621772074831883725608692194157254226127466166268841773387393495970998607777640739580560674138623491660051297833671904488926270632344594385704803385506597871418707165453058111727979350768659277659747630266707509906010852765052453012502175866390473644520708356249954805578874394307184291970853076529610280819999420028335938731981346724655311342727199707171898220262590765039982972257668779416069728283212887189938584471628840213990321520092123478840060621136004350777050866905125812082362768234238197156475280211714006519794343058462193792190627657871969840026305299111162414868682952723798481640314211000845333299968271501594750056273626642194351873216720871224725000854991485738342107976944666587897186597772071854011760928925362573570570858235290301622232534318668856868144484183868638465044029766254557075006827091823285631588770648767088093871934775510275319819627587340717854335773344457941315169721065639464968424997634790796831660306634915071729210562958441621289150953082454743936505523416550460333379565604927606359038740053138115842470213658397286205431052601626371657392813779379254888850702445537212925366235574489478812287390341870526149390463033121837154028698438633043767543697703458679850623241954609272846926607001783987506599218349195196736575699250560843244020545647579615163579765490246365239046136057886135973180119256409210274322096173361088562838172747554797843423039711085128424950594088686386688131710702957273087622294615496214893837006687145919748185396772573135377686838156798923931638457493799978032900100142545344836044045450)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [805873060745499239270020548673457575884149]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 374 s50 29696 (Replay.Compact.unpack 374 29696 96161997836963525240960094568417907974504921040500908181179650248327348437139068210983174700329723884727053480007309220520603618317977701690674225704292463520228553654926084698511544305444191673253097106502478765166851851298364832098265523040321065044645471399048753496049533236434962001284475145354548274492170740006846523782093254844566190242154298571746542332813128825354202489533708165627737637505454888882073127799353525128059957693694340758363303000249460596841894248688999107114934728015881668331134340627563145958570635574412763315598884695597434669763848862497307247745014470044768676242599465030899130991259728812220069436510602117137974763420605592479581010099639069904958569627628000675613653604275722966555214024636856489497411957435672029852113745010202410837770767449500677439102502758436404267352011220810148340516405601119715838109139216617483411017758944783823843170652711058241468846114010861771114666752342784738787329541560341272502733493220376990416102360676794759546824849569061770063930747291047277441331626765205711578407688597459138626739006750855767743347068063717328025122761159882184266399833115421375847867194437724572337361516951700126562538744552504794905302906219513836660215317801875828909604642202864037856204363379976243721508756651083976145242965730735101487260467517055281025275322106850288722154927770246225314105292246627007257996629581989469477948057684644621282482636100529612395177994120208748374431830116063342520096967584622386345843376238651977162202418093914671283914877327031416750991815435475788444199916125204439259709432280010721782804846566712174299369518678773130949099598511453517358082245631728217668575162323652641635915331359379171441995382556399989082986103027987451217752896941080598617099332384207918793345193453636272293974831620518317619253414078012910098077356546458187012838439090337990612831804505686887909441973913165615547818171172081675066343905484842314263113816946077399871473026854334648657356422524561386055777532555211200380622749902069095331531050554554211436719920234976511176743544572566630960825110627680)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356812098966892432704107569523964197145149440 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30069
  rw [show get s51 30069 = 356812098966892432704107569523964197145149440 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit2 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 61 = false := by
    have eq : assign z 61 = true ↔ Seen z 60 0 := cell (x:=60) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 59 = false := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (356812098966892432704107569523964197145149440 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=62 ∨ i=86 ∨ i=94 ∨ i=118 ∨ i=122 ∨ i=127 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356812098966892432704107569523964197145149440 : Nat) < 2^k := lt_of_lt_of_le (show (356812098966892432704107569523964197145149440 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356812098966892432704107569523964197145149440 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=62 ∨ i.val=86 ∨ i.val=94 ∨ i.val=118 ∨ i.val=122 ∨ i.val=127 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
