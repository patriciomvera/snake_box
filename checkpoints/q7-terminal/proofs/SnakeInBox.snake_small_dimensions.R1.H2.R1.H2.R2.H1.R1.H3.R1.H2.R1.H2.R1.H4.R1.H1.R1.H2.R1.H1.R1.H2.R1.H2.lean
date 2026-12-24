import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,17985802243,39464374277,43759341574,52349276167,43759800328,52349734921,52350259210,234555518615963271040208907,28589718409228,46181904453645,81366276542478,151735020720143,81367350284304,81369497767953,151738241945618,310099059052564,362875617185813,433244361363478,362876690927639,433245435105304,433251877556249,46981419035,59379265671197,112155823804446,59379802542111,182525104853024,182526178594849,340889143185442,393665701318691,354085430464548,354085430333477,420056665133094,490425409310759,349686310080552,420056128131113,490424872308778,420056128000043,490424872177708,490433462374445,85771840229422,94567933251631,94568470122544,367281180872753,376077273894962,393669459939379,499222576205876,107764757401653,107764757270582,244104736247863,103365637017656,244104199245881,244104199114810,389274097913915,420060960624700,525614076891197,384874977660990,420060423622719,525613539889216,420060423491649,525613539758146,525617834987587,156149175390276,182537454456901,217721826545734,437658516033607,446454609055816,464046795100233,446455145926730,464047331971147,464048405712972,499232777801805,3327718239459403756234183544910,55035859023,60404699216,64699666513,60404568146,64699535443,64700321876,290175256984305836835213397,283700041257046,213330221371479,213329147629656,494840100851801,494840100720730,565209381965915,494840098885724,494839563849821,565209381900382,494839562014815,565209381769312,494838488272993,565209379934306,283704336814179,248519425822820,248518890786917,283704336748646,248518888951911,283704336617576,248517815210089,283704334782570,530028768432235,565213677457516,530028766466157,530028231430254,565213677391983,530028229595248,565213677260913,530027155853426,565213675425907,31947657332,33021399157,31410196598,31409672311,31408623736,31947067513,31946543226,31945494651,33020809340,33020285053,26577834110,26576785535,22281818240,3664450022650534889795930886273,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,60940718223,56645750928,302267762492004626020765841,274910391472274,266113224183955,266113223659668,266113222611093,274909317206166,274909316681879,274909315633304,257312835670169,257312834621594,257308539654299,556419732115612,547622564827293,547622564303006,547622563254431,556418657849504,556418657325217,556418656276642,538822176313507,538822175264932,538817880297637,279308438048934,266113761120423,266113759547560,279307900653737,279307899080874,261711418069163,547623101763756,547623101239469,547623100190894,560817240772783,543220759761072,543220758712497,543216463745202,279309511921843,274910928015540,274910927491253,274910926442678,279308974526647,279308974002360,279308972953785,270508586012858,270508584964283,270504289996988,560818852565181,556420268658878,556420268134591,556420267086016,552017926656193,3723878398533908730531425292482,3723878398533908728332402036931,35421874411419402932423,295012731618624758158037194,19798008903380193011783305884504269,24989077518643758166367118157287630,19798008894916531484673210390745295,2416735827854622320786284351696,2436495720376259463441191571673,37635789718500081963244,33797930334414243959024,212695059805520153130821520931770077430,20528215268028465947680331072147710,295009779833293012843761920,20528215258356764188438848204869892,560802207338762,27747218134252147839244,268413411801764570440962318,3723878398533872701722058199312,1377622546830631512793217500753061902684449,1377629194268783700511600540070574193873196,110876004654,135204780247999487831008955497707008274907452805424,1339507599233503450331789311464524487627066,227305210955804590183977275,295005647204103766481146173,15741011936721846200185857597641025,3098711854958350679,3525793483072124966550763606360,2476175090564401213044498731355,51629088656802888075827392336987288230815599194439210893218212,3525793483219698919154666082726,25477212356275247885551916492427692,3819169040028045741,305890850151293329282339246,3525793483072124966552911385007,309521760167618547120083378,309522350535486500937535925,309521760167585557207355831,3060335283479269315645158265273,38075268793209763008955,3495149591802810813,38960820608330601992639,3603213990211228097,3603249174583316931,3603249178610012613,39551188485080512336327,3098819629112496585,3675280381415920075,3675315565788008909,593748628017617,46712951253,336094069753274360757031382,336094070185633119124132311,26861305980577678692824,31583672463447323906521,31584104822205691007450,27451601799733551108571,32174472690159777059292,348184804301455891679154653,33059466045735098388958,33060024498686499099103,355432160788891122726408672,355439244338615427194229217,26861594246142497984994,33945143970446965805539,33945288098829181194724,360275537912893099765469669,27451890065298370400742,34535655966782998516199,367522894778619702247952872,367529978328344006715773417,367529978598566581964771818,367529978598566581964640747,35420937552734740287980,35421207775309989286381,120960507810286,129756600832495,129757137703408,120959969890801,129756063437298,129756062913011,402469848453620,398071264547317,398071264023030,402469311058423,402469310534136,411265403556345,48110657940855061549563,48110946202017807438333,3855521139105272319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 790206504740487746650664236516476880402061155894288065030686433668891163745711512668604961095438109538332642254445748902077524977450965045736154945248344628605302125912199502745444264331795250713660165193443984202533644026882773043591997754621533623624722249733575696597785535818458310494676189018062460608629718580206653051405394594391137930897936296313287703405741974282776139090074117461360348341056111017235834163785628542228923800259854175694856316533308310684306379037773373033054116311707915370812010697844148307961379027057087478391510297975176857765653960135769710553563905499756913741130025379691052077249405799242492951850629249638576627586003037860052319128715507755467567682454778471702792558817724223801837109245260988594257865023344686667054875185801257190267360955748288326704088219375560495644991976965526320945106637785158407828082628423481620028659971046323382340090063350436474998788350588258225537238191541634138036592206463685512669702490673352613549647914010410946762746323287159266496187034742935013475912431561893517624461059402666484358694231283110776481951760361177926220403720723271010657384376641154155623297439410475754462438436364142941373301202292636843268197871886915783390434519894366239959832546026180775557575038135481742101538894770265457647920558079570777487289250651028485422712032922867491902695820386340292121090507071857094401653895808527460720138717917984087770453368788110240740830973682847685191695689085728445988107954574166386653655180996862126589706702137722873716403220520373531372804470767350548788639456651169904104812539125176980817247501690127398630834138257729218589524740595057728343256931367185241213954324827465886789244033123971128018704267771323366253897455106985793058069409251771586900267806286714266828004857458558446858916820258178774424664696837980832449785671981948006124701322896269491366124022910997954319288823047344627967960948460763544114204342236564792901521583797325515457117487332659138844951972475499261485789598366014215158646667014153250202487085825440077752597479177894852334168821618450323228122972326075588101942378855560570087446466915617135613252351093234307914147680930436307158885160015818374558611883454474095871006101343948034482122586643913008405014262397994268293954960976405712280777104928847938035904481730006805572543773108662972391672556446406134353600897729591971065324520131435743783327187601196941028910475181620212562555309642210280177910509475917450294652511364417865090565873804001713707195366747248236325451700899674205841728425791570834863623566621705853672046541910584590538874177840445372697756601922787960540342033544781282616775119648509473372321151643949331347185132510253538404301580989137948692160926147496984724036864981509688141931890464890838823989391475022593996111187232918459465884125549376592970481809949209046630669575031983118110037122509593193048213107339196599743047465398813761694825074638371062012061179538148219313948745401689673848021599309755331766386570290188321343941868190848483715614466475303805238097464481417824486964278239199856328292471177391378530373172679623293379483899288633537163745603099487922005690833351913527704512882600069541530890933925449833781942882163027343950776533868461777837400177515082901142616618047209442228475230524448974080664124573133938223971544033732182664843619247585991309215935301002914485829163002279312663383153788305032071749610611148092982252575731119278590051226220563922161507399851935281532750166284295375660654028440071025979738049765263604175015094879666722450864200641380255159538213595999328841583958216953307086386472393670493088770485877519346771436210589232134219560989308355365763918513902510705642790609196404812958473491752677266575451958396458355903801237084379883895681715441702172506662360777644647482819099646501907833654992295444084635886478532509288188278685151829941469067913680374924151948400536197841709839373637543563579198633418998939650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4143751515256984065,195732667798018,230917039886851,160547220001284,230921334985221,230917037920774,442057099481607,477242008506888,512426380595721,442057097515530,477242008441355,512426380530188,442056560644621,512430675628558,477242006475279,512426378564112,48701025817604971893266,48701314047981123605012,48701314078767449182742,3927587530309964312,4215817906461676058,204529834562075,169343313154588,239718501880349,239714204815902,450854266245663,486039175402016,486039175205409,521223547294242,450852653797923,521227842523684,486039173370405,49586865893890972717607,4323948278252311081,200133935993386,186939259064875,186939257492012,200133398598189,200133397025326,472847183614511,481643276636720,468448599708209,468448598135346,481643813507635,472846646219316,472846644646453,481642739241526,481642737668663,37487819673484642947640,37487819673483569205817,226526510551610,235322603573819,222127926121020,222127925072445,235323140444734,226525972632127,226525971583552,235322065654337,235322064605762,508035851194947,516831944217156,503637266764357,503637265715782,516832481088071,508035313275464,516831406297673,516831405249098,442483380261475680100225611,37488107939049464074828,37488107939049462239821,37488107939048388497998,110337102415,102284038737,10385831804612796554405292660101719,37783417923231691838041,295009779797257621170950747,37783417958417406104157,20852733812014747527075602329408098,252568005337581484426898824344882745960,424462765494890,20771653708129330985201923576828525,20771653708129330931158728048382575,20528274632323753114851868757234313,39994558975562005877388,110875611789,295005647204108173386060430,3296984612469412495,227304030166014491901694610,4558164018255499924,204721639496670498505683745761158369945,696978715322273213097510593123601095463581,4268572015819476077876124324518,19798008903380192885403207074452204,137392037979602913309452565247773716846504810681074,124238523243624787045550071064579196538841528406781,24989701502079217574279316853363457,1377627865365445133047878256378329244537608,33059466041336783442697,297428516934245598341305119,305890847827435921559163680,302266581756268718383764257,2436547708761781862111352918819,92451041059419967733132350920356373173820124730152,2476177510334501907366596383529,51629088962147487491163940665389892203613897569985602339640202,111413072779,101211870092,696978715322273232442242402471338898133904,95841588114,658863766345693713197981289656494737462166,305895130336658291125097367,389271950136216,3188915816285049753,2535598624693243963167122985886,416362875799690340673511153846458472878568899626847041267604296638,297430878387738208871060416,91546620866,27586236284704917776204965656269766,70000468035447106036289796210183462450595465963566096400610796889443277524413799346089915052840621045,416360264034951865881023633177035555421827715003352046764091544575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6353220936099934126421930873457501922708285674352776984516983353077218895046350097858272292321893669500311283335062767388757341796402475981286042102785469860404144596929430360261741565282197429509139288188119138101563113543824695550163944093733664175647769333219672314186222638739453636772918078798167997537523687416840148683631426398776440949261643022095134832566239968728052217087287780908528423917019186629281319451035412668797190205855287625867851899507262028737595964788568355754749633287467095717879982418653436238360058878306509714389480015857387125881076417543615709648065985559412888688079477697086659977589447486539436348907791830211558211920689714495458762930599828530924768228288745166461205507767945042456900923149779943785329368064129753364988700146010911650462616031390207727423825459930746747600448017095608899864126578491382513101023567053358225171047812570140380934479068285223379198485442807633474940722388605898265152098687600064826986294049085696466017838177233252895371934650987648403503177953550329821411885070806538843163461058478685076363637335213798867088719995815391637710245310140900745114476512731637912347972221326426460244954328548173733084993718021666804360769654824259249574109212812886610580800803727286409121957240638953565652156288734794905855173881227953736408557554786967403728459118079425497744912751203799331159589854533976341900098283547968213410424269638395562265751284916402441237778134755360514428927000536736570687687227222663473023552421168763160851046740319539879120485704149172841803299249361658422027231247890333257276761781096814500011513537350980536615077720520566022691253390330825707190433876160438577056581786885760452761498743091014840779054557980608377614055915636292378479271404605348617345137196705066092422323785264874200863282475134559420815660985220881973974576135631560685351410609415282472670114189188667178224633833852743521308743574364512759136493722086754846976535541217707087643177538070905658332217605752867448258780223093716314853629025459668477266036021458694128296197706551977425960816410377389236632233118867079815483505594312913708297349672774552954303248803621398211969267539503780296578800898674162745413571701745967902881484455507662279216175028874103520103722306502664398994649580583969201517175515419822908380485748010096239729489461813460187695202213263821919921331147467694679193973049726942091614547276730901802290362662355766431749529190492907826384436056962746112619684218740361983574011827794709180725746017572370539020312305128689521461958366202765114115143715555901276486590059456724894012496757465949723547818640451338246937671311252283736952664607360137334072021010240257166926882639641788928418435585421296113213662157190882288916942016300037543937729599508637130949654463796720769466659690298791845143416388461019109359557494085691779020217411533287061849755273287151819078079906450777164453451245671368196472115978395467999090762506590410445317119263625731602885382579948699056801722312701292615343387699785606919976574337062389615153073352571367092266496433378382979125049192550122100181235782834140459929733536802989602670396992982534726352169915083518396324031487840780851411499838524408785132846427433470650)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [225989287270827243716491022666669102173,6204290327424889378408448930043597588126394713382505583857,33060546916242468639986,112483800328,82955900169,77102688583550947931347103852014474510,416357049398646793542727091781360710289514849167570662664081904917,37044485240394988852510,3367337155682124784374502790438,1377623208929333279555868321333441400313254,275159607235239617199951386381386388906,19959802650673595657284596691277234,275159607076763946997125635692680582602,20771693320994135089341717264668149,766340221562929124965393416001378716656309394654270970,20771673515162432342874156474897919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 248124742833955882086313512011339749123444397376317087565808396210322978278378218010886489999191725644197322119205890488536739761121902237560031287503817868089203071507667160118312516473691600378356635042988996074002652488897663572545912627487784966753322236903622892626847378887050571765822589638432819481819856163965101004749224516051247708286740981444376676864197084690997179155751541725149283990294244489471049345981715884300291695730856866767092338358849683909272524093992365547501418574643558177463009443712352234167074612064753318545579704689463058833090487454361602497847945691382602927600770238168566178454037735450991152041795833097455830253887488828701719300850203230475107608235783841980801690376821129555786052298392072679036938459014931458374840388090707782293725576125864517435292094825301575555364284546185872092386167512420490773080997873304879079348527898410052369247365621396703544261742424247187172848994474617003425413947016456213811612845167683088137152759479491441793861185774890386826894099248687880694169200289587209041257265748385339846033821763045081808904344883304306168102337343097834458610879484898820714014355662969965428490253987898125038797036246240193544643223835983820972086593068133756867745625476264475467223363695938064819087475870137563681117929091660621037399222368373124319841147047986787010094767814967211999863884945783119732263916802308755819059352976300656739064325267455885056650046102033466295782394955689464467586660661886158016025539355355159698471336896802594803707072026644257213529626758112200556290284934630003666864311696664217177680769943145214110340222534642868640631404187129199912410255631225634754392939469671050530252408269185476175380784911175104481730105977010355234445064572273913762320024612477975697983443111310447783033013323311909919032508030292162505109430212508520998727131323189831618923045625123313027878836514911962375180464163866208358484060214702491153037499797499425321677522018720699672120419435467907817748375884361077899176631501529357322889840898058184499700892028575707159060686376114143212067299251368464271670845462458308170079771271136810217001118890742571500879524460355643251873927342989794492591510665085657044877351219357907651481550535870489426179057942098874421898379933612199663643543068461121377820148627358888164894731171666170427289793313602359534785971366077998556056974242662313657990609776089905976648257734447583430285734086431541145797727300761064474968825691795247439195741781868224931365326450271493206436845055960126325177504169398406213549775674135793951415647051963026277956530730596825081824018613240091539486558328599783401504132795883898158569410079330311879102979802182161134472683761395495237644829345965333737867819277599483337249319486961784568392850559133809283705183713365757)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535604669322342036312996517376,37340479534194119317116,2773248033166826051060082415229,295012141214655439283820158,1393964737909513035297347725332527956530976,3297006606999295778,28042366043830084114213,116242683686,30019174585553181907322048366581543,757357465831040841389607786757541773785764362399422354,113023031187,95841326996,11285505692343544169766191274552645283064911769,29370187000672422627866527957063579,240600571909508486167482597028780218268,4558164019866113950,110875744174,3464769508398864790694109896606015432106396888122642249078835499669503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 80492608117388422381443389072031199001211169809879665310454595500936552835727689505403928265531655389713078047446949917358975219481712979943234821890561898054573909060838486315828226881765753677925131812268602566692780583531572108129734292432753302163718036451863078202961073665804936818682446077974034231081931989195796902102271184152759163536950528711570001076892534688173007021156972593534122806515044527932783952517096280756565891824375328624212035719545925305145126076931104951445787415440666244715423350881181128552524124753954049371444838907424214670299291914222333264185027668254070766709534514137438605118976686105631692195666297936569406774604794576842354371693826150617319006785532293707760720663855393073063831528694840839020650350129476570250516416414397223012972983668579845978666650064669738621438831582085211371525722740147308166880988086742901051871197152193727269170877365628049285767600127149932336025091632082518601028433940478622564963323356125421918779152037444976534263481329611432572777078274612609979877071123455428227358081294343281040520925373771006675945780658957102591443089106594946451793544394972032458916610703363305508875769982506918375268668467171873445652029960808250040635838926344641821273840901287216121989485556271275479772081511572938309979980076534464580300556802383872400543316238528219601242273181264680371213007821924422164966467529989086312909860601570353138961611763914488446028495456994301468945730959886677811510387363493812549647762271459754445230195879097224584121275997320211401834851567527678516159283093476505939846817210615947030300962256859391577759884792972600188346345947283007487220832302841453192889052393093147465460225621787798459978572113041478992389726171598149779313859637969701425996914396806642339756150115555730525875404988306064226397888341949699346316763409736002507384235539101854722224504716966569398194281557934324866293617749866036214398652840324951629562309870618039916412172310744582923478069627696340672703336633804659061708306008188116604360914856928881418105659018099199584630926675989085373901260076168373157195397066342225780241267473296672040253923717027598707284661421968247877670769991794326829335153424695115983910773202111815976194656125824752684506089693345016717955141386454435722504308533348368210820077356910408458401785320932669276156433202950378073903930073407187990661764202779406586628036444043554013102432011838850602207344194992708735773182795911015355933939873673946060535455647563712826618518520748145369312858478482028364645093301768830679318456077099710670924703454704403090528094346265590228785842376627189455836786879736361919672339214941919070560692096023814613057026016379542607644841386056645862762059687772550520151950711833715154868589131757291983785958494690218170139164)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295010370147111172987033682,3733767409819642805337719969978,4060590835221856577763650640059,1377591307051736714975352331669245235468489,36159041524856930900238,3545613823508074340164679440656,3585227905355520340315736447277,4161768112786184519,114096838984,2337458098200963729383291525549,51629088932208625201571437353009112525141511046979511997340159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 443926520042373863609892198526875220305711809791776472843109954836032620564161960123641577200740067763348422354529183618782762314755987081825331099489032482061196679560035205435240382191269899842739124261767008994918849780370044229072560480121158559800697918485701747101389879392030719944162720598865055308688644191705300440172664952867502591452936622790793119785202250441954110572960492671496581056418966347370121375003184325202554807489054430711756849655213709793350489057163581177044699963845206354375024967960718995154573590928510859074094102160129173454821549511079033939527087483518677221537809469647714741743825588429486655352940719834810665227897731649096614701497172369553569871066972818335112656499675590243949466392769746871544498439983127955422197439535671404683120538370219311334375627100339206077081194407410566974132485770892601619837885580260283269004258906300464651628485430679945615036209889327570194539260229936917994722541871701092025713414474540559734839620460756649825466945292531812591746236103143253278816643316845886718889804475982302004484346552485340826991312236393702755745142228188013213801315979718218645371375149357392487289684134984466827072626921521027664993096490901989824068332926024981651178545577568934328866083055262928967448752334124779026064258645595220491762036253561272746812808955416026149414063034974412308375371379318789050635466551686658104744621148856755547793101097748666091444728989447696781904484843257807544607154299695448169568081633594226234307292442670340483676908122467409971347962902321307509880906094513308192779621865092547858853932468884658851197809636425430384038818712930017985877673307189480408202676436579940866782521310122853512924451505577140754503173552235349069667155688373841421141990754578586686312946529325718698111691313461220619157108512967980255610221057233216540212307252837171105244157797316632514343989411786793383257088943245786875057810023479846060760506466107765063746989210643743592094881970913619280752665158775548144808062315058304583397156499083723635177699736085252092900099672272884419268914761887056756325235650310990428779111777221129798074187842605954449402761147314484425416215410560890591013558813708748910517538054321982468840459676753600275582611601016154864846312129295236420282387784757648796939213424256600190446454763568676133363700197006109733196168226709418099598482070230871922229366637598168520544323602850697916697246379278097620607315977957979753508228346379742792110028537566664905253280471961147700413896964118151226442051699777818937774614808830937700671585158686755413435530559547022411222500454436742723182658823624199641555833706741587747939321808713761135128188288120381844325692048684880448428945693624786598015243949556699684325395816495306599521475161570443750202795595841447801607678662692439480724942443135572)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [168163001349088951365333292005362407942,372367600248352166950607369,3525793483219680904740856797707,105504938508,128152926073697919178840591,3723878398533872699523302988305,2436545287220325404174139562514,34093060229596624230933,3909592909584472598,2416744296976998177241022372378,295011403236843491831716379,245917078204851666774735741612851567132,37340479921271341324830,111947717151,101210298912,28485087901599113353761,305890702469599640033040930,309521759861241826231228963,25475914821028758782506226741484076,3109834747177866667601219721776,664309614093431890942956027648264696371761,309522350427382521453517363,37044539283590517299766,4090301396164705704361229621900,110874172045,84567300750,302264220284744117965888143,110337497744,97452399250,111410911891,84567366292,3080142315842685162934636976789,420059349457563,3837530919917460128,11419359156883187765929381842348514887225744035,1328619227943752234133832572466012485130928,2505894115906268958720464132792,20528145930087048698744510937176770,4125668937894861507,11419359156883430907192532044401090536088935192,1366699607012029895223985354997501077887776,295012141268731628753132321,2505867516882050368063757490981,34388856743289251207975,110876400424,3179184782133857213496648735530,295011402660312362194180907,111411239731,86178110284,696979375635865440794415236072799187311438,5665053592030575735405916436074539641817865039,4215499005671873360,280496766211043776005380946,766340220626406704354015941951791726104787798645840790,111413271447,11419359156883431154844625662393602254241176475,8544979005248864166095969115168188605691192898069184395323863508381383418899944872621512458148863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 202962424005445147893724421593060674729649790776009247065782798967286037997806625950584362928468834193663112331250227491568212824806079298047017662069705123196531754816999596955664176794403510712218767107649925963145152861445866779441565340861545611464530295050053723095158291602953799741856023862741516681535312798641596877334909613886887867912277396035140690195675645011552703620906688456507487144160286961071042734432880484533675673175824152015074191875424820276318960178982155579219081354325786370102751422754751582414738414682159885287222682652509894365115150643429783762752751336961170611905150078164364530599676890161496215119690527588546808034159569419377747615892579713568715965143273131289468331188787297260886081706982408967658795512328398509756786784956842243637007715074596042408672705509969710929577724304945013040956237227111875250823700396384750963309901891964837640255682823038161186429706580461460630387527057443711929178361508182863111169318565208667099097458405153919840759579974444319219183817660048189682293732851924969152850152237763964076218821080044815866286658945449916369247586859174051771658223592693089055020476791555854918598903775105813893776198580605329325414897616560193539074948450325642070245073781678037302648540302951696473429554894357026260300492727435478289659412396891583848448920395718314693784407951558374658951358979113500015220406033917410217593313244865870457536491425158931883610971015417660703750087080064642263892467978599053960355052869363561877371132520957213016702273830525157725323183983984803113835517978058120438198149940059098300340235897364626884540504562008276254958433758038958985026149014705524565518973663955798911860511088350524342483254363119169098747794830295137710267439153411050752368891419625895032696569556584125151518826066349462132427661373139027256895771425336894047790673700958124429357621143574700070119045932366918980230291124562634743842997161788213572211572083868969539335610774676507137010650075841111966632461483087910463692468948867114437222963287688957927420037047644607839773278070828013282312525953641515927874492331328431488511086459816175019142791321616660567588389759122856936321634643969110540057459823240150036881171516792767008765811530215259718727980029968717257048362727595475754530288423540923500059809898999525888185803810931661711797188188914436143750161810085216697431543791886923289662593049423367236207208805022025564740618524771852359554486086891913280432058664008765019715969526126682815678496097857425097655627017374663145426125116708714144146417877116192123427142095511920707896037570233144986904985401245038287461378632000930547617936217378377003826707296647207141369188814469156003290334476543017778291529722993144151531989346364155148999653401900608782531541832590944264134109838501983653169110998597754181785702937828391557793660501427491987338821122014293222458785512134391333956576240099479624073317870565841402378393364179676853388474868752517097425572099408536)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [278086737036176476679150605,93547390213184412152589836664037075940525854333969,35340365620217763253263473456444608397046527452349484998679820584140938290,4215817906461842505,14274132101703157327924381157029590517823741270,1713513347334207395030744603992,106040892761,79197347162,65288783381670811963170140,28485069856414278294877,3629329605849412578167668086668769649374067387904255237591,309522350535468912777797080,305894539031988820267146718,86177914335,3179183563614541591682309365219,111947914724,664309609712055054976368295504261634268645,10304078169458791172989369095233000,111950077417,102284434922,86177652204,4486062474623852013,3909597298772549102,2992907905719347003006123427869624881952932142129266898390112771907067,664560880781242044909442776807116315017854835383016959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21455985722505881802089302763662431262262387843571997247202766254198229287812701348503482343620914511491013561806649598074195813083365498815773764066013086288776065468869986268253021098644207004784376953451770273683532740775127739035423238223112377210922467258601740703235869052625453826687271396777078009230392043854013019221844401525335333324422633984796868399877627193567504727312859676886778698324458423143239707289997391035645959178746216302348851204483792721067714913037501868277510428094936798968633174973710121918659915858525331562662248197407779039092111283797071048684247179742337789907585694577886835184702362136156854238932943939842800148352052335856048251417605978749403301288361264532894500295296343001364379696618104623936291085470670538510549683322125263260218535184030891031239893835757150376876265545897042651069897746395597111079119271956710955733074466940026550859867689115529326503985017150312483024881208913579134484558802023478859681721175816462790896108037022016841352846412048165588412170730371886979174990093098878768157030244969268723252024582059111599928914462395894740104915574866731788383644508005322822655882731732652856439418822197039229448802317082468515172738995006990580316278612157829952855256673298954376756086601219313873751379912558954815269811211864960494459049950609119741401673558998735411730311961279807268306254453080165508980989386485748512864846185123663206674785810905416768607589726302288003682607647130106085706686380527872185467736112379810543362160173847055580241684105800934647404375790608680986374015860631714830407092471525105247103950152561265298298440086900529266777402528494901220337958163627710427399449023956444715736161329773047790847833886991874672174757366573593051948818867116091008597403425968504985000703056524812064622983322461811712726049066709292539802433027247586994995410935017826794337862763352765002015510010016666346944034691847843239555926585150407195617974880052688244697055481841538645530905679037925257056934783364273048009644857418465908040978102983400751411836232898805162694040359102113153639812252363049074404200192615790527672801954772758863913391046082621878355423632270716067302545463627341413378940454951490772391330292650534942217861662489838334725563566493815332749157334468117618432000959156172229990376984050984783626055359555786758613713215076799496079303826081676176930312642547955648172177549929198791659040705952688001678908305683676996569293961103679720057141319612441801220582839922420126207625124216791282697059011580052508248915310782364835080880025614281166059118303780580707417837271791789816011778208076036140572729501043975114324052351152824191907763085376334658761337223042572204964611204480015219139806437389820377475099964597041727324966247645737862846394041984498056955858328332920929798795601506930140924104)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [115708239370,15659902105347867922403093850660530,49587172167257499639503,168163001299568931942278851751048027856,3763491271455589190032745701074,37044539281387735949012,32322497081878637584112,691536856232068149970167837660586129235698,3060342538362460707106332810996,3783455472735853074806663487221,113023688438,101210693367,3179184781248341435960600043256,81881702138,443033399151539621358357831603041745538675035349360506,115168157563,309522350535433726526889852,3927268625224671101,30507289554499599320766981722611584,290175257182488413186957185,163514516813421121634368493584330203010,3873533337514745731,2476177510334664072136748507012,3873559716936425350,3367453216250228667708292603783,3477168184817033096,560802744475537,4486097646648500114,20771623995149945858724748496478100,3525936137647077123700678598549,3525936154175503944325675491222,305885979562621037255630746,543216461684635,3525793483219680904748104556446,3367337156862716405091914096543,168167626342667077481096016652961882016,102286270369,301050571450086497807179682,302266581756288516842921891,302266581756145547311456165,4269924863460908966,71514947220919547714713261525025194621431695543159138506907565,3297006606997462958,110336843695,1377629854744080450721018200301763551698873,25962742190879372964783418978082746,30505982130228837687531035611111355,81092481654303595578169957947029299134,103895572415,538817878302656,2476175090564401294441648299969,116241899458,1125518863953649527792207782608148443378821927966351302,115169992647,12007820384415085387845226450821073,3110008828216264576697094709204,3410750865505587039950969038393076568226414588850717313254496592371711]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 29400925468559525998411654756266700104305689009859113808105495046802841707940368663052205299769790457772019236265228236384990755061760920785515106131197907073164218405541705600934518194928967925208694182468725637134134220228109765480773169698285088809960374377278858807170638839379440263222131676153639373807774005726211419318674924420350473261309619562123175998153579036718458357392343835741411425900883816098812643921054514684640369301045348985745818252131883181321935373753741431413634203409355622514485792365519599473447961033450372134852825008911527355716051269942387973628691653592467477403961980844065975639802342362723154933794706513775247023060846592237131564312167431268399165289713067622940296361343239830770905415283258569848000973590120058956845958967845121239535871256303612798480444763033558333401244914874768990756762696961835099971688778947031514343027813709457849730665031183260261863518456014297957190918431463576946195226407498348193744367434864967730318876284687745746371315140315516208159879378693072631457897518290147962173676644772912741677670731329084128104673938954658446597320080812900796974641969758766880747907597138358215384629286998383836968073216880001296646413797147510194443065206072493161806574524144982479278605074917816707387394489089468100414048637753396102018492831208888134341432882734580270717322923129956116402546215304743474968303517570718195689886084751061318486142217626483685800483006984741686678728211426630870465535650499681884941544459103679932168410099792633363684132228050015488680523598855993271636969472487901347085149553710063662829449878970046172949217437198494959642286719219852598881341285857896810900386672977241495809424697888195632872651419639275942735120533718885587967451815079799644048875651796133995594481445880875764007521044978842652989172191120206287591178514624687735206354384801554524158776197164840945516981411857402782433180867592987681849189829703153009655239035392345083698346896227154922298510518211453559437327587121548222708078051854592834773888031260146428053851894518644999369175131998757275612317648430006081455208443582909073899649299150888919871833463724014905158521258013264828454770549826329000565163335610558497644536358583692516945775161818691669637155234450803007359292334884498004670726157813728504890784522477522340549183271692470770724001793929084339317827095318109226596934347198057736652624972314700916723743396140533930618258959186515683522427758362260368470396146733064995684645532148430889323720949836297014078343599994516977692106482481289165329312153990143267660574677026225620891665558481020920216584048436045014406800666801922239608554566994905237483115226494695365944402174406125195834643273728108240957158252618848741049532743905727207657105691209186229580000668759707883138731642226073741660999164083741111344534306872258325892499556471487018796635852186274364545275884186800226750942997372146322026253041572012751889719415508004713164426706056566130240376064363227382564)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3260977809441562631,301050571450086498612486152,3525959125095269033894309142578,525612465725491,4179591465837949819041046732852,525617834434615,372358007887384040822153304,114096775257,3110008828216264576695752532058,116242882666,3377247925271176428908278784108,3367456857047645353179303518416,54081225482365676435346414990605645795252718706909,3477161585599619294,309513495017344054816710882,1399409255779554689429230941960204286828776,3477168186423910633,170156843362579415745483772752447840494,4486062457980920047,302264220284761710151934192,4558128864218128626,4060585991253355815747913457907,3377247929994119442909709017334,112484327671,34978215694965711053048,848835325665529,25475914801686240834611530360070394,479409889452283,103974409429161972156932348,279293744178296237845061886,261159709220032413099565311,2505823989353159041005811114246,168166814798662282264961517011549692172,93547389886470136590913660865199551749629422772494,309522350535433719812595983,297423793991242611088367888,2416744297419774144188359221521,398071260979474,501409786798355,114094940436,3981525156077117717,2981114366697530317484437545238,15879981803174877145328848730622668100157972761,290176290326257328072139034,163514516882748181833598999623725949211,3109815400085126236027799642396,25151356648453666738968737533436189,309521760131561170316042527,19473411068359431344913098601668898,110874042659,86177980708,295012731672674566862414117,112484983078,3733781910583041524623105073447,696978715322273208258412699375977610354984,295012731618629172310712617,20528215248681076870153557364744495,84567040304,276875449492844469414928689,4060590826956706340654743363890,279289906678977981116522804,4486097662754627893,308312391139695820265955639,302266581756268709793833272,1377625206584855772932120388746023237394745,3525954288801622707424866738495,30830530399284500837718459096670528,30831807955823337711249182371520834,135413860265539705246785859,25151356648453666738968737533632836,57260711428554146193733,103772192046643550156294642226539609622873756803399,420058275717448,116925840445514799119525215883021491739610736828747,10385792149421420763507960182350160,6204119682489566324194076457598642033753073894434752045402,4107661106390147420,37340479868448875389278,15165884357547654417279522900866844684972597602,921984297389590965658848453672379918765898161067794790,1393964741073975029794921401603917187260779,1851306237761580915619839334568447720431984,1393964741073975029793888347902587675124081,1938418523693341200962715290763913313001845,309517922289964944664273271,20771099040865178006999031496319354,170156843303135321317427545036392407422,3367337155239348846026281329023,3367453216250156566133521129856,199404727513667443779312955407941640579,162184964378319173952458463128876818822,20528175640647991043404181798166930,2297850062753719676750562337172,127827432821270980159817353043450086186245600611125837608613441257322416574956865197318604,206039913683939478996937865434881106382,170826325673629719019530603120256786898,162185288936486913341763872886028018133,23041728543638316726492927288287703,1897366481680645010465217825522910248396244965957235451340456512331231851501462006,2436538037355279008066840502776,170161711675737259902396982686874739195,309522350427382513128514045,2535607094700252682696084529663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 120216236781882768037141575276082528647683443219355991824118086466775807768336555548688011710265180056517312150388516157094998010354454345237710780586280576313714452406588416194150575785114097788961993878514319396221771782482227076956046603048504658539563304430887569330106053605882319902757231633674247347282614373929988748412701524733053695191057915165272323097115659745444747841830954493072197348418754407192324964902562589431326442444189337806010644511899671141109234502260988968615852694188718209231896992843860342122614593179769126024313335221944568246424365706563045219288118467502393433391634715182628406377252473828043220410276249649357919385049576658088558450975324102871110877431472084479291928828798106099170015992843836432094070125126571982040161146457055715824465833319984879720422827516517810180974642571451899805387304947245201110179654540196127170863672012527715792422652068407359782046658612995029721556063458666750972654980784830804053670113293145275263136497476032924864039396808369714476267463337654931176121643002722770881380634661300183226132537328225288675362404351807797685881352592377364234403661190823722688093071622632712711228401276391662663610819519177748563734621569720384086654613327868130813304538690876459605492963502979869405928379884399564805242998928029820724158066020691098666600723417677024691970030591523689692471205348434403926922171474132235737046991810533100656015899091936582855381337633696624765956237350763494480769244213345511233419218495129431293862559210954104291556817288804397588184485062825951889438499951418135772643287177598129579293950964994642364603003581504384976366626228374204810075847993609521849137330176872332621879174549073995927133266975133211897027507207756050693209141256249594215372208549576208057371507341793250999754502113567636506312668939443328981216204337932228315903037481288358744131048874487735575700990366685666731361029277397489330496941711018311523720778106556283781167184784273128585648643722765462769141630599122721016366913363740104725875027084473964372099391006215125182956325205244628154239038586511106636217667157206126311884874013228508658796919429519053170869094307622293862254160999817384064860168586659517994668405457799865774235479114509158865170531839915208645281254414743177760917382169586594917266833383816789018730692143378412854698017392189506729335173514193656934858111445204739669184062903079192241873748593915271980541223355154920388394576497099954519145356765692054572922201358858327230984571714443027962918987319920236498072140863550137735894454634575709711307126499378639801831696165943667119855733968674712924977490547504045957665929321718396901001042626057449714237854222819392574668145743600976160298483856257403521556912550463308338054980315458170741956000165859217823457692019046532080342336554692390072537265343685335927222706170796280711152351698963106114772547809545561811812850200276886076731025893820407440112145976355405658704308350063283353780721419983595179867787182193221254742954262699696311356790520176420054336488111471979159973340468019284037611366654225799896804535192888457041784441915379095126933708630865853024928)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1938418523693341162266463522336540906889729,93547390294864148134019076853808666781500188598805,1393964740830447425366245739919893323850274,3327830674431451156700503220772,93547077975530376168445330182071354089264743391792,43191683262011316566827076461744087158483954164896814812242502,2436534410873004098166425592391,297428516916231213524132424,51428099094991915246905633595958079647207231613443545087287890,19797761285142696344666353101840983,6277862089297359057319807151159633806867601303221836653149,1393964742047550501437607606881671159095904,6277862089297359057319807151159632597646579698435533513313,2535609513881102505116381749865,309522350427380325113799275,691532202716999668798188919050690333287023,766340587072431525551734271381791088579862966095782512,231612120060319188224742514114226359470055924179595484862590259472158506427008,1904777175723238396310570552897382957086410110620780684793233925516919033930490544,757338828428902139183847223827959232635873276249907898,3377243089567825904003596886716,4110103592824771026743878427325,921985393516014994394794368348094252839152629855167167,43191192848470999697921615300288721662976238188297286618063561,112547045106935424120458296917491974223529373213386,3327738795773904433511942857419,3060334074553449714211733906124,80427868042682279378929997840485327568,295012731618629172311761617,168831915732862107413519435681663066837,1383075706306169596243650524668088471036639,106579600097,103978247090618604853338853,130810061572918474917373493479268696228747631600362,22464747553783083074962651694831483634942804551776245116745851369236639999639490274045,15543226217927843925699799840070039942608646495188449516967606345546211454391458865987,33798308702757936341828,3451289525422999131236698918461511447051128580173083474501551197037405,3451289532051618563805033805072095773200214380392138146584023377290094,231612119345776918485733596328264282811171064009375840112095721326807968818040,1897366487534134789937090185210202020712635816461611687375634811968550673065780090,62274930684199122406692082132881465196378369038602627652395926,3464769509201671750801783757998732406556478806336907796970597639136167,19797969280831141705294171406476200,93912765736872621962517377654150092937662607008686,57997752392816078758831,35421784280022890718129,16771559798554946729451851602696545087358542778,3664450022650534826020229948348,154185746513284351780328191703544924600563795829134311063148224408628120521221345579770841,93547434945363846906447504788401336618920149459942,113274985900993562106899486611341553083404794504175,3109933884407791416812907078641,9073301574363488154087465949195793174562712068643721716731,30020472107501782376681581764486143]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 230603836297319706047414396643852053371825387190198678145660043365560752777146314393710418434117320451179131986876040873960352887092236426359154461978667618683801182000219253862835397160857011554410272977321722122433250309774675458655365626571644705722339432752224015907205182621027128745547990092090676451611900600375452985291149610795922694150489975872266322564879567688975597432147710660579398142733047864970953968201487573029523399087663185589255473702426250186111017463230854843605025281979773608852394926061745108529255603686994128208759455753096817440336976495093364335771987379520499291820824104953464408007182148217739500722054937799064016073428575573244456911785188896860670282567742941963233026246918914035670271225928138434064466402930318046440487891697046240412665721913719639603298895127334283214272188489435287474906287401220436732048499763283912952654371545391866190617236867119854798992071936281918570901515568064220127135564387579352556584676673883862727523086511832937731761660602416526110338932770805332781071385761613149414324697225726672774722527009995995917373763973298696426270316470671869321962529657981989014761642854122336919421490476007420659642104282950289650144742922670267323659109405873747767430796502114743329636442902926592540717837909481549300094169912301734396437906356056138917216652396973546446432840121448225124369903685714457687617196928602207379293598884775542394369465652768215827364690657576162423758518309245870238052825041334390572254989235271250720156006595013812172968907316409190553474418515686254078671111535111320319443817741539831240180509302437587693027862069246163008428078217696879957997853813594137920274901984574022600790789915490283178568901740308622221068283639199679522209931386697749253459543755030866923424371392157066414882553569666373265894656099685934080845302928202508526782914661102402327426949499940764017713891769369595683269708126209435825080471181772568899669443505599486815263608635228954468404604033368930512703018961053961978452481386678164460849073997515264329194470498933809080407568281302344343595894290909663817423547174715081574488463443628250081952092454782692269446750545637663062087272529478718021414448952742468989795049574573068232007310485457944558084688387992608785950844259039293151399376637086254717799891798508461944829635404539849674204948152424321704540429761438609941562921862805436521196597351097500883733596016347589269686596743812543636767783766937939556593165126174304655938968867321790664330256153377715893436602126033227891068942920276259815574953571330998905875635523023206955200716964316695794548489457200702119715367955323421097571513735268225518385882057633261243174423042134136108256632083665215847092055479921470140186977939879244913265388415737291647550015279837077112395322906520644483338582356968126178487914276472277011293426933332059688556964418889009619671858174789165842567957)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [116242752512,2555188038011349669471792014337,272501556862100516019433422653258769412,334745744064786740644754538272071128458851754045865399686902347702735382651925,2535590162212542698353863959574,309522350427345136446743576,11419364617354472035496219675674420680334812191,16147149738279756835104208658858953865759237163,4880227568588776957511090839374247264021565921641328838239166704788526,24502240317810002353551150207411247,3080149578991026791500423832625,240610795382999844989780835923973219380,51428221544966088879426981806520215549768219494385879884276806,79795893108940175497634890,653698837713994273445478802508,472846642586701,28883300214535773545715035251450958,290176585600294088685790287,170161711675726379569894354636272182352,1393964740992845378080507012306969901540435,27941612548003927271440358263075456356202207014284987720036982452763534664,228897690114574520053295131813426503012338313294639546201625512208393730041281,70000468027298960612915679435609833486044139772237889537243606052293637657423925129596491638486738431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 96007460681770732366753255388823432850232677024102480338255214521550010804497860791827029252438560377995746184002877677267899209445448056343327933111306414459177381434960679396394129174022603484610120524615209637379909692672580125216594573420857441873404625851043636215193482653872204638648356523679030324781449464531356791133370997090162554588907512571117638279015379180264693657159778435448420859622418564028390351654439052385843715164530227349653430981984526828572022889485843278804555898734297415498641415520865893523957220576969153178976121344284806297919683116001434019412553402492910746562695699685150350974214963876095324113424770993050073322830346834284007538147229417102108505717444196077065201396058044218848651991937094001125877221434529737425231983763122668828747562898528422331313102215361399096900732479686442554683754838076072635711566902815032240252682149446401349277475241058310871423801451462115400195942888731259989237764572769367032128061616509995452681879040814085792709679646069460655054458645023961398853737463961291824297219354150161396873169322836752954239247770099715185344856183749236126476800091151919521128727977826913096304406318172489269994341249655947257816534597008705024323478628451846444856213421436993914772873528465225159840706512494249258471519232767660029374369134709952042804181411841717489379033765439050316964590015712429157162926529831725954751567402183460444013440624896161475291482769492781853469261023014108237176241858585480581697686696480038267535254415268598048691534814633132537899650428564290194365758758533535670730428267312082817169521634089434459400547654775336711482696206828174507137517703500024137128327665608447113308930474098284496237017333224183986775577754354125838174296393012728575642982480117996365349995762840065953649546175640105374775844089335256261276814815002572710273460681088647749163689503554252229273123136484350523715552575360902281560587473990034959747552330339268722129153049451441700474202316498891893039907099082035458963813251971902921824877406351236664047277214478801739869848918640029463124938990045484824901600839221141740557678385959862011953084997066414928411474136513308938089718208377284808431916776206578951257258527199677124984101836141224559329013303869926763929231077347389354927795925227095550465143017038827709774459768789879474102709867857502297646067235562326413564412252043378500428017998007039690725871034283972947574346745622483210736107426605372574267391082341216866286449457351489439359874116259835504291281943061153527101259882605063678838666786272850011272480946185582212491548142591720323132569272984361739485632164148834097601344764737767957825820566677390590550188161205123615537281936729863246407702215331548153074543110075462876809463959045531773494623705833414237656145942945374)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [416362472593759043367845846139347633640943290505771703676598265804,6204119696009437816632529445121540143384235453383600023540,674706687897079830318089903639048843523527276134983935731907569663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 801215136811444029022401773046524492816397474971536909738198428634921012535466337865472084448272937580616185954522949460233871460575704836142846607679130991368330737318324329226768938724178812543466975361272997362743640351099482216812004904253635745328737452214988966193482044147521137182629727924028969558058891927957843777970726021836694331829665709236640920311660829201910335384677272078429311289206596183814775447880757514368141948278586601216982869772796409734515990583076965998680297350575944219254638769686652457989331616708428613609057052704787429605248355922149928050041103100964021338481643589492285380360309048680681337914124374421949179476630438729244892033093226926006052776485454496457366041811349586446256198391866937405536796389499735331927577753514686532032400675502386330014718195797207738621876819253278710640197991267448146514463489689702161974529130411804428173616771329603891610334463373462094708963652827277211860400456226391297212379702487787924477285119231792912703192065264559772011812472542752359679342450733161049113423774276359648156807284640633475081669824523770955444933107572624809771144102866318559355776622906216066586522130277684621625541200460879035660113997598834316683928574992801893294112663435982760466708188209380985825763280149019833189143338314438092917015347122617152116689728729001477481984731714080350224772829054117209765385387705521931386302853095335603483759745578938190488247747423340777018391618169451090499699836317019229633658212347745061358764874089436483247904304905678047963809543175561883449523814867970838912983458782123850258073692937198147227100935892212457552892036648197990426087649682340756856856392528431809452803475391022952652516293437372585568336605796371230636439104608543951512608002378929458715766384871415282235710862215056340928168136071011171763605516023041497143951367221136862505443085262168287063863197481252817223692563582924538310261737826502455265873079018589534409129491816909416813482239452407157132017457034746081376149732096725506967253927483705907190775566838943599845115488370681408290279013745388130526375979435077481471922624945488067989002478348503286838119280409984846607322151848676950192614825025340459309814444052388388980917641834528761206704734218525209763297262918777782867748877422131842219385148803887459393303738473537253148008453971777841126103136563452535602085992943670281730307183379158153152225681505372998949771389098109735069366652731228837407899423588244192164584735631049873046713069870634851859003704346336587639253382989445976797860505822562441997546215783348645372786719903793695677786534133967513158642013412317883807543631844600834887251947065292401169913990040246544653664626457569475599313488520192415376429557500358670925765952152)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19798008897335121065679019956120009,538822172092874,3367348039703904180576147089868,30830530399284500837716260073417165,295012731618618168333969870,58588048203174784412112,3525793483072124966556937628113,2812750898414128418766790994387,3525793483219752968948070623700,862029465201109,30830530399284500837716260341852637,30830530399284500837716258462804446,3545613823950796195718042429920,3723869935315031414004725885410,6081397319850767033086422735641549532233257592787514468862,295005647204103766481152511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7930554924625786427462360805870823002626350496557744004391084977356920045665518608119263774592913448740131487769536023109247389268028740686985806490699335789947119033650227146625597608951114769420861063613806525753062589707232263520334937850583223753751338024225059859148644919446190520801935673250500845634649201687034533437254166827590485074950476785282714389259289016070689046061533635352245908808432436232710329468045919170373809387676196610782689380075258967287526700228073992262856488562516298937345948166482247891542795553629379272851117666896867477914341532420974309944293323171152599022788862849567039990361709212435762160957933829849561855783226643240517807658763366275285025846042312599293470658584952539472384804329619665436192926148413313479795594856326214962077158054715046539129733493373395504992229460224649965060838929155244126854788515481143375732350887693282975067307414373486002987916355035463879600593524245117258641946716047654452377456534212708446055084285269009440807848465228633328031959761756035406313075222616994071161151589189453783884124299358382458204481420497317037531590305903262585933407948272977344912111696453883480293037937442727922004538899917277302497966068205699534679534974160169717627805430219258123472917796854368860884267547009227206821654613133854761229877825116843325432664091139080970905560219010377316248578113528821785530153474352004944072752834579005182236148383912225564203931886786238109111997275718289444292222777458348934526806835699279609799070342342014104814678044855008926093403856476610390597020350340970268745374586919458478150594765088662406524762494348594554298606214419307444469193020463268102452232190696002972174486890165693143352619982765914915696267178974264444032234723440966611283979607628788101024584067398113379027371158191585092251970434331316046436773010340642960910499125870207470356960083151183561778034950691890098273349831685830890155862580196929195715570271552909749595882373044346556171173137571529474941752800102531617784749372627595936966125541523956119507812003318522042647844732134135176227208270048594846067617394828240168909217648523625591408894757013943824486195023602229819813854872428888837926871725038829964025571407050940344264977731397360567172014954692494811925444951536716539617882339636816953234614888201929200618488256963324732600784357145689582157209433533765021000228808765818560060159484570476295148680577290673196610787371091409391321702740141563930750118840261994657485119577679757945582264872004176439376563555073941801700528034574166282617339140161635008614273328086238098946734814814848153009767940794510096302196719558619305591333936340376287864164962686652162047259980721514534843158839763028306595911269487982879999253321701539505908489096868851129993052120258446915835240914285439359880)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [420060960074253,2535534551329656482635336067598,29371434983276348355459085185133158,92816639454424613038332756377514075104291562105451,245924866689755969453565925866291669614,345606332655089596603317927880769283679344419673596792372354527279487390067324,170826325673616417588599586671452367494,84415795478391527476176748752240159368,4060598090105047969220530219763,2535570819399428864287337065204,37931063907024174623478,101210368759,3733769820882015423174544665336,696978715322273226391857163640258417699578,4060598090105047969220530219789,20771406056040140319321290149997328,3723878398533908723922275445524,6228813249234230794434108704442303990462557040818164214568,1399409260080673523728956750871271148497709,13827104520067287532718729499757040777316936494,3545613823950796195721800624943,543216461097776,3424321342393799086553044433076761473399618470660816885904867544673276,3242655510092753917,3819116262396177406,4090308651047897095818109201407]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 106701280237068502694626728075268048700894571071045240872991598035279930628531729890055310652035719289956354062098704511084686377914260126821664520334868696922188988383035297128229618445967264289750061952061665999628168271768629893378703975478940847605297289184739819676710985394364086514578651881728847121181475818280989221488081496121907257666075772617371378209099015393372800630348146809073560380811304550274560930809421786645599202324038676930233632193411438418244883387697480835279701769835274113590077507487696646788530288641935865237627277410010841047591007857162810123006546538305312471932872624593124281602113770256125965917154426077179372898458981982470063503689675424603282019472491861227511075835209017186931919918543981883299076220330517197136384465792331830801451890788248207341328537151442651775974683931664704050291302962144682695642904347449510075845753336891870257488531590081481255531068469695577751753932412065930565598590775311837227123132047763153234289711548229695169643034178861459868257212447708566801179244585063328203359829353273001697036231813687081717475128945889427459577813540722513440691093370115317109124666030809662523945466336410496075374879689229163717961710985394226044553654950440026246800389443631642129314930243312051110312741771030890212394136033511047673944332837730752776040520108669139844459662081029235063363026921948445751687701571722436063312644161539100434094261884729811692661621649686936297906708005388918091681104214599841241108655857785446115241758510882639970347790771561168752895787578597579520329439596650112799641691706451695098570842620240939423292827985860112711124316324579989084546212302669644761126205656343324019385690859958088680463637057007482680795113501877763160958050640555197100593137797477048040029889092443752095676801980473503259657596787234774582571344441482733119973333902935624718225187498706404942053504417455213151581026389354205364759556793255170196909047923497195366671104329151394345032425348025883750140119298248503663300379461880637803627354217321654528915557752319290043965222305055348759540590279625587333288631834877799668018477235961620195195140863196397901008745028768079387533268734744616699384411227222734673969218086312357390082808214873393068894832136096069008333410732670392887081023204088936346878577508589145481200116438280325558458939356905601832951142952452948604318594988650017409141711734233612468952952935565840573757576152211352909500592784857568082270953272454068176128889702418387223901649433002834748878343513918538892930269921494681375490862453050377545484807077910979432257628665122606723945545122918546687898832204409292803681733854501927272681958861394667850098188523295431331077006292254769235166957442563942565223194781993738644174296156423470167248804155457344331632182666408057587004810762672732472261255784278668847103923635544038336506674251730362)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [418007976366430552557744681772065609545851864094337998767684037781,83493170371,20771703199131434919508350338870468,20771406056040140319319091126742216,231612230582587637506369606309952233145385218619168645271838076967236624362706,3451291182378338718648930121287164366729766412416690536653444996836574,670714441968863,51428246235525426899163070154634223716833705755976603717119214,1393964742534258987936692394651049270193398,3119739471842978618173023202551,110875225417,81092319711976897402439021695725088077,37045061771524626394452,229802868692913156836846363765648447749029049993132086248697208357561371110770,44581063546094586318978779299292859477747399699838,2416732202847744537838707060096,305895276901784771181030789,3451291182378338808445783149879597604844891181193237328694437269417352,229802868692899992398579666392264566171564309103275897802921135676062922190332,50825546362269809043652630586628996941895077050471828897803775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 326459948825491108836019160467358755156867179535846135340256826298534619587768623923959117591310106168815570776559451472754970342725560881279411298552875349706386545643239019509852597591863650969055875630568798070220704692828577821916140441552881762869105809016128893022101287286277701905327635107917709262248833903769398737862766867930693708419261149444775532848354769855680620402702709801494241038316469817131840162304728910982914117210750499011683284836357757539081648717147872931693720216682104778867764387000124659377041652237097883815882692564767707411251078565740253034520257832851596680030032825507040478164914342398507379943065483240665160753140885659222013926440091873774456651045607926383763456861791926638662592289261211509538655239812586849787735473400276509820564239027913186887081638613805095308843628075194986247820524685148701220735890055208826774637848127370539692557429713082414603758875023686789791629779171567065405444355589040535745294231939645776209872753950489722599347754364838300478949851372400396582395049876722620011663664491637519094668363473761566283537217042959589804571700922871145137601026364160764583842536291157502009245643710861635867475430747025872249222535059992053292011926084491348003063808924060192148846437615480842741115521872550897351105451054159615010285367579854974396653852207319643247505444725199799678094491826705766576626479169235704020333758875207777219479328181338017949603340910760464060427561634578621400287390596089671012995552848550027286797556853274889793513823499991696642128677221012117063246484004074989317862897548517538008324813235091920168009989730577352919424573425876082221690088963949490299861721506398406300508401793926269246765092248266649193568052066164401754939897381296307266772565522756816250095055491955453866416847806471654390198987462369070669452680106854106748122891472023202374794418708391069717500336967165090005588634970312090897902281234366881230328604895941589190321983150872222916498863525262033401320235261248409851175433637352284631025568330896669686389766870259135239529478994172331283389276706710369533902541571995008439429686434633856681726653108834227925171096694671541432211685001242703642679604441161910635388627567498350303135898795935340070674743136420466980168184736559481647694025917160009459321222990164856279294295694670603411098801256627704564328320141534864843247150247528937393225034790385069150434443541462902035128414039980670034039049190943878016676985100328264934765445123610992561071088713565502217130187155526784803068373698610319320325735883660961138890113800903994556174621452855282991476405127945001339067713121665986013528094739738827793860005762920433766544923727083199682735216218127229339785499742737382881095617062062411278771020241281206877074314381582520325176808229240788011041296436208929084186186489667197)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3424329589200651453180117288615086445081858140416567488341605981335152,664308280484059270060495355668404334898802,305895277316179710721011315,4090355797825615492788354887294,81092319840687598359182690191932010114,1377629854744080450721018200301763551866499,691530872190513668201787695560615925526153,82956430986,51428221700617475113655543526773302312445583823205627683843732,1709746776684021325295665059200259496783513,28052107994738567686867248985748541988447069982777874854659776720512200422,295012731618618159744036583,6277859095408667461440439802206069886967185997252199591708,11330156181407113200252971848566998670645571357,70000501422468747694199661807762567281101430243343668356991218224141086955723443223311983762140475320,111409934265,93547434945358528696301006714540791779944045490116,4161697735454437317,49818806787347532447726427981046218493250518150364449888350183,416362473599282662339858020934887270982964886109481653348005228528,9087519874057114649233279112327158,208709323048358613915910053792870543353,5581383640673864925803863355572563578002753302924593579279462062567423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1143528030396779420069607720645519515123696345070029020660728894118668823501571254694632715045083838616111331112283074019251153349965025047037087328834328410326148483154205001405742970756181297119493136425572668071718360221007605849639325159760788410460555287431771879982854219335086317837366391891176433799928092178776827033256908831341897185425343891235155026617243910486213201243292827159660646961578028494144648437918351304896320077966661903679113948766058154721420219240915008233563768243373019654996733649922512563203468622655130814860433634538626395424409033144654617686687351625464872919215042106580843007081899662777848384404245050969656371286997461394250184050143279578159353850670328202619634288915042605408243101439865591904827359209430781530291165004115239060428182805294558615705143196673752295089310574279209115506656900848946642894630326405749463137334985751703136679297356955573449675732871301654889771078779054583864897108922064563434702616127435353222439502271276774368755470764752351946846518901178208776336179074640879174303093707425971494001315844020939620177320440946537526479312474504969090443156545727960368368132833264803005780565257485752485108231226344084017988323826921035733060667399501528862831832061841937500189777681084673076480897674410263253702463133546067126894042658475406981881670648408323113210097611164258151544187290691298431893215146925126911713643083844694975628407742881683390357377749640790887737596308883325822699328140469346160269257253399648555599845717177837627816222276040611669787643415368816267032234980577031543310278913934326847600560152161053196851468137472043437226440185586886015269947171014123298666546077871563405648767249723106079296896868857888610536558173861806795811664353265458688141115687505219760584975014019939894063321729139336263645264778002430564921828550850486371050168060677250202406140796729606607365540320950585485595028554450849575326922000584508750693074427309940242165678692158099935149317745096569541073970024997838327123172117417248577167712112018914472897546627043818035710279653361960058528100002599441552605803670663739276967279646595106124707696403358490979037219842019588371256684552078669548283127860796711230884933753757837892438291270041924624008758404973289226424105883693949966201428532293048371363876551333699691970854368353809226215818273780841933687078497742438219002209213060658701757675057568981142430744443187707261058408505690558546911440868614877636947187310296786612762648771653823112174045634816846890213371331718422772694032796144064617538919555773488462426776275122671846035083722422319245784019734178512523083687833158100672359121129165374565967201731553455613372944417870486831668162690084426172757284419628966468199397838279826841724445438812951652143406519403961212681856448919003333456)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3424329589201485130754348332154033385864627908612456082424073860919550,309522350535418326652203264,3733774664850516185190281851138,6081397319850767196427277554547007447340896858252310720774,112486953249,3763604910925408868345191477538,31731876988162606313765,30830530399284500837716256315322663,4197788104585785640,6081397319850767033086422735641549532233653911755357401418,696981374102783335374034364892250561458517,2416744297419774144177620955478,33798272643169490907491,4017683700298625380,3733781919438559667069225152869,696981374102832885620882680437318565540201,3050435381234500951661737718122,742358071270845585093557462846868839383942577244582255,115708178800,295010370093067964573856113,297430878405752606573146482,4341991255739347315,525614076342644,658865096222726593342039800743729032376695,112486363512,31436801094388406169977,28485069869609223139706,3477185776999674235,102284243324,658863765939916729421681056273052638425471,525611391988096,2535607087173638932617983832463,295005647204097173703242128,1109316390876112628080234279317,757360024707813235801959280958502634783290119060107743,2535607095734369457853596119523,1860304875579317091266354421648057904705668192907969533442023424897523093807673855]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12707199627756232205500050954413481082839892922242811813457422864633638899565940401591278001690630900729686238950015054326370129425703304984318762868875466637142001758906083222659622358057465597760203773209046804960973156410018348097821934818157522939123650833748260354309282752236339835993709436417522815163932415209820079225918222753410235156972380199728060306329908193296269698114897320641836051177888540560442074565547765205641099498046339245730352146149181981046197459190601394934367142889754439372401372802837929348890597240873125986084946098065316053562257193052331387224928192181791748468092050738906614723799365708499985123628913186978598601766251560725838169249772554213328256573142091772800039647330120069387146745217094499233633249964496728537594032251504593394345055301809888344495131161034286908740361938095067141375260681499062446750596998585679747646492296034245901469918241294744514716262228150042767412521018503306363295978099466853143701749351267550440744636922839288608704118979476980296797624499464341587167122363830951205151341292374828876680757421442672891138923828359635926441111643352401337511542082860014658535856415222973480695498055893852491351474722825101292764476641711048781761589433086997654501699569198664471370759001722477364474328444353842716233174627507262438366678163089761611149561604155589948679068735824352482750496299166742796965930938245342451145311301012245664433370001456466340049088984815391983708124099215526943653531482049279545162941976196524928350327653123343641798453156219472069960927225609949347064856416495421798883908119422490114627220038634521737307041410136801609950184397093926027571944114376982173742266018248017309521355567814041703246528908788296357132672248073703959188864166467114224840475351614535059359114766208453339017179221346868040213318601804388635101462926876112355373369187653111283959424949810944592034482941579490150839033867397889485997210441462855877938049887842242983745881482693678204829999075780282293478198778753272911682229592290477358609585978479237245755043935137863425810111162063654847229291871744803537209132772404383087203941259508869217938296543999249612388260094136641517784504513131626181259783846100394539551262584675076756047948779940602772151156210388758321026111514362534249256132809101776792661076571231785615018974561960390944219041390588122310336518620795498242511712624978558499700635813180918897141574666424139594950203338731204535937487882577534411075749954872118994280981128021692806349195600273103599910673688915430753340550457691109124305177207148059432367952793191019272683018131615409701319386168486909302365282174235924608956647766012805822589965931809589446751302892568207157103521655755131434847483396396815654367699461700552487919990743512689452096761312166039395488685158916109172451298590148365345532668168160136173035300882319950861716007761238951657474796)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11285532880368669251582867900992022054613987902,309513052259448690256654911,280497946928769688545800768,297428516934245611226215038,309522350427276938000347776,163514516882745764719829533313758606061,35126762484450406380273,757337003157786814218355200294577333736367811262853956,113023497030,8361846455764887071318263856501498479228954665692682662745,302266581576071948140884826,393668919440219,309522645683396065987638109,261155133526670056931210078,20527660603183197319815554921050980,3109968933664217293932987331461,208709323365309940006852125174650549126,231612341010565389063628136258742000687153665669794655141054296948441493713867,6277865082452399980789496966426493615607623567235450057700,305890849899091750149600229,664311608097863135113612259754793737204710,2436546502197433750092363543527,297428516934113639766012904,664292329748109851069134687919590429307884,28072063234584859884795290085929965,227305210901715207918892016,2535609513438380640742494909426,6277859095045968789507599851638065464996145244411416753145,16771499883599547218895472658991283591298921471]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 156876332504336414524021550676866496614500160220410315753828541618067316550013705964191840594464333730870261550487114724305659423730967341374427909192457412998234697273502287846528890502212535593624663894582047018195341994454081429469286086107392583868553316064874397802948914346287460723544509373340709195700843284247945029325702676289714224395916293318414554774905785818167674931493426899654015443020776190565730527976839345988641658856543502882656087950717527911103041608780125749641010529587210657151394798356464554293754393510917844813982948783176769676442763438027769324078851746749976717270568241687501288242964890520966794722659473631602925425926810246832800509928657161716682878632487428621879596177677421797865868595766500840795524387303323844972749554873202183115013687569585028168398808933325020719870394238521469754045521567573635203606678801767565733202158129548286651740350571273771484737322349823402959291193545573051677190348658081525008187211014170908032833617785388866114328818731933666149250064452671795549370775459651426296622215650887857212968685169981486960286359727701009060130070085222267483640329419724582894203093477268132741235776536496474630795158509538094269760269888067358463621840940634307313011585900698385770091910625971367990633322986792158003462441255210909805964053199997917983577666316851550726141957303405987372578683659684343248829214964831120020206359232281778229388827184618917901269857233745584604045921242903500872051398176541679797732948891912611643873908699947593870280369963025171264373038603027823193450016477050068213469197164266153079799026279553544253952105412963888434751156088932069621561043162057953899776328769679212719436537563387102758973288807579300426686108218254944068309284608303298761223204125687778973810737324556348376281172180290223230556717177590395944409492878469686115943696528132260601409983547875027289320326009661266028535412005868709745601763823939438131492308281896719702013670007227866444507365542689432392407880241375302754473219170813246238838976192374072051283057329981254342384322264656396334768545972125130547677331123153542692124398388968051635867857316448499698544648359895833952665146959128358861219066172502535946049510491791336253324541589308012180413881686982817906890963765176655693564357226568830470847247242377849921551034046500039638756579043711965041415132221140616680096520206466660571817357817849625679763046067772800647870511519676159089343008592433277861938899318990658484613724667303089900980120456002012838553036776952371423434604501758634710806062669258623610489047624908270697488536027796933748112352793154425663072806651121309939330224205840496365150089309057434928075903511431376524416387218619180902040718623614586798004884054611667201664581914350631180479691073868075817184077135441766820233176674634896540178061803364098055019697270993188255439869)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [295005647204097169408275631,6253339143735984220025916811273247738218317608154532066481,208709323365309940006834097582001534167,32765309057829366871257,2198841458487731985228906575068,112484791526,222465965343991384744146151,50825546362252635997842705831008049691141669878561054628164982,15421809460114419812340567832266462427897300975506621045355932057253375768291632395657,309513494981306463583974795,3451289536470698206482499477719009846997686341546369185834944850474413,573444107652863982106744366755374885907138280426028948634982067019859907125253496098072954885317564741109,15543226267688883431734738744787519272379806702866667585605891081789449554271251903999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1750225180618778129314712593222731600213989330770583716328100712574977681067063222023987750455691313373264503383695286846824901082205515229246202359846915619086689223111737709597614284621222980508429296472113934960812429149705782966311429694226721911941422281440648373913443852385431139128197576570371241191205220153402752209958460917700892616509438924230545952182547194893279642026286538017402901748672418655743176937096048304985347983335449261859236937361269767002305129435772000237827292096422779700662300792350986528495350536873369986191733900906928026770988475167852707014022830841012743270374865579931805317105788222928709122495929328400742957839381935139120627530751773025798576086779122943261228606628474540382454634878390601113359721688391931648614262963637253792995869935999478648641123663369922400614707583830384622151473897351360991178717935882286392888666235090951664605620463367815727191423300249034215251987741524168817485144175859089778982844783277893862352945425181759351945520677573608975548840540790098764901356711184185510027505462205609549873257638231330477114568633795864263914235951756260097711995308519385396464058502327393989815745710110903675604537712311593403198372401770381302206297171247425133080356820598976903768871222702667842937982393376661929866005615332799630894423603444437052978102315182947858976378465865766628287155066261306745339829378714872713998630950791990777742217271693073072653722171253924204798959381422717148205967762216274766289638125276600363228353585591716965018430568628659401085533272974629721247857837694671565752461754386747487119073490470652558581384590095329289678715152114015492929778717031933799885908026461481503645691826389421815208425097255856608514310160406519911309296864350678259362628934493564261793845478415939809093493317773777489489756429912737510007439138190646004014639951287779639739597522974263492578537681649095922816905125471029916806633360702805252418467202647842449632565461329112929627281634046603681669933221971091515564769294059670582928739162112520954815456541214678661287236629169990717606967045844353216477375524636127641146637890036419706408413918621968587631891535765360049213794203189564397339519406106540776519619582387399802727323514404727305553043082283477022376572154849444756636076726189860431314030913259294913432520117839858553150092632184389850796462569844088705358014370424131449348018273094783415762302669655709616564151681526942628041267613766394752240960785463733900142212045147114907335693241035373514428387881213956660364994890894664493903474265613372941891129615475928930668242675212156011298828785756619129900565421327915994974231119769362810667104470995827373268267275752235034806442808286713513013206817653913276258975561776080597754990665384044219569478499937891802356131304964615343258515685893)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [327633950487478956175996461,261158971188027715060709189,30019174585553181871258062949005127,757338830213266662024601615109981045239923814683293639,4558172851124189128,297430878405752597983213513,2436553755013400604274502842315,114096977868,92448364643263918644596419526040548615142123681744,642530211922093228260602117121942337009621,25475914801686683592498096408278999,3332778084201674714,309513495017344050518046683,11419359166854263874518985607865131012538906591,3050387024349290319090062866400,83493566433,3080135061992547499192058263522,642530209001119204771914347996292895094755,4485992062123259877,6977693646845174722000938955683815,547623097022441,24989127028991774663890339074193388,15543226266784258004134760137920107844939245985608967059237903985415296524641710585855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 58466062055836748934875302925981089503700829657590920361627619186784096743270538332274193928945430011536669826202699344697280209165492782647137250319686861989422031649661202440945256592959240055555618293440443905660141985936723357740916779138983381768764345128476894286359290103379965922271972350459709944512291665858013051079413157740312783326991101850782358529251978231540625064293127429281637745679080515532450650573729381385745099244484802944894044838147912377947557395134016073238682726473804575058043923613365480482079435238822306399712857986804162674451933530727273399593877016795551023286620951830531514665436369627036284598335448201578499309305703800369238762527792910651950912895462744422598960090341658998240673385046004355670475706400423433505168721449138557143025023631393170994275174392629462307334204809409373908615798879762144461290978507515075329638236108550965858235190749491827384731611227511583841628634360511105525362503711864394240860058084637185506872456441589320430796039826462898306517330115534200933884489925260325830973368641161928364684916530777584232299826664239709279707425954220601058222417108169480995349558287181651998511235210432345154327909075777528962719986026892796831407092362195728538335999576878116045471349564808768674122398551286722491981446325946541914827479421915767565621281011615863492965512370958655979712217994669165510406720218529920220522475231303821103625215823600576381576668927417583068319209048805138395029160265179166445240093458145088410575983441188952753470203851254872368983458929193032858505297450083231922325993890431839451478736326473774037185460798009639132643929747712498049638526138107956967177335471328411758717637982526176039104392541581688090900780071744875009300442348416326838411400525535317768868609935347968114723002105817232459639283112614233466609897494346598771802579870842339688260225149931794861781928835415539994791614049181634642528389657034051498580936941579096170246178916686897309986231304503513729101205300244798217975042026183999793267588765593772816370172097769715344017331948741663438737517769631179049175481711255207352872014929494786885659918372624670752909690469042031268700036267770683034852157159170368462531318618322575561341745412015150995190891720327904503033952052043837492617159128707884321619416867182366769680889438779388513227463034514778147409098175239671823377213289106427756935934480408249597942982367255768951836150477450430810547518690400660683149912167966959323770657821149290284003635379876654129761260010792416277909976136342958993392385744315869407043070671528359555270319010508640692147503135135005462883110195297446857306753937231402322079394877913974042899145451887144675683228531331886930740532861238655144924697167533115497922354355540151148991043915484003271709474064164379630823368814039099511757215720490289234186692)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421299992220599980720785308693383710069722568793079259310614034445,1677079670756774241360132660506202139965456,20771693319788160748506170788788241,4485992089235240978,37340479547389869668372,37340479547388795664406,20771693319791703262242343965014041,112487020572,102820984861,1096897569751257887457897066038940233815283663061080617585946550996169085860755570,20528274632318586909554750015191155,20528274632318587540122470326777972,696978715322273208257969869420820796487798,766340217949963358952764709807711481251950868734589047,5553992573620624008503581538096527250562819919474913330338440088729751,3783299521305050705862248577177,3763492480381408776064148617371,25962752021863695313050303571736733,30019174585550968207919423057213599,208709323008734860515161859546731329699,696976717179873870962226688604103273822373,30019174585551263409874401182169254,3109834742898240070094595471527,279289906697023172663097512,29370187000672274981851935727335597,110339471542,102285621431,2436545286334863663240039086267,102284114110,1377629849714042919796782423552347694315716,551983294265542,302263924956694953518250199,11106756678936006862313336208602735004078749987,10466981253694809837531898367785254,6106004060973313773209519748823863540823863002185667098954,499230627412299,27451854034301254449484,3945617310974359901,409766996111284868817376215778290071142380974626981661496637831657,20203577804419337457391968167672302,1690945277986066960587557516884077486930591193112072507867964118431651590477737686642386188799]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2403244478323629189221924043898681297850403053457506327931196127326288895981441463576024170945599561445114939244049354969567636992185656500460822827497080596023603596262407323543762980446213672724894579328578324816306996025494610481303410028147498130699226229410584585180503083304737395119591520520616906304759988268224652243012805628075667115644646901789185511089020957252275590306583280886959665108707074054259942749549931176507639947600833238590017860182477748361321939038403673395423309609582473167580775030277799193383921767425387025405520255694444713593665832956244596698117669444875536569182921328780753250791106094915397358752608258620895672439389009376774735196443796292454978824317218199974467755481040173591906473678049393804153644844969032163857269432719721538129777650656422011315511950499235373267566549533696975680013848407042814199067729574960410085701232521826257217408376607007747525687398555422141755284365315829611973354228747929422353376218487578345602904191545333584737489385780436689993578660451420295005238512740723970147489947861656251761743277518002346775010175119081529814285818373387153340761008626864230911174290065104122131518738914963439064784603649850743167218289732496832132127878803231725040932135772467967180437470646883759612343496065895358614917702393177682167399018745316383316031319454072080032208145135532539401317601511495724865511935187262519607100666024048909392433771673615197559106377378057345288458731370002250468730402721682112952577437068388551297766173850062947861185518914579646238513493983766880059657770553280994314189954561419300872786432528891685555185059601660197020454700983513120015400251401438522178788678816786042379495123536411515120816182910900530489610513692620268454758946583721835913346231455008415538640794407789621405030995008041417547591157349484998546820005708308375268348494619053196824422318020600465704811133303951599874815358141889697035434243587244563364774643352647773044854644839504410418417325018173187113564894665641012951733425028598476057079021540605105481439150662836389973527225014502499980570963395320813297178363275845974575527661833828961068625749411598064470652594931454232408283711089909895817832152680343674736892144896258594205104982791193749529544473897156763937968041416801597638134365636108722545692957835444627913896787318476658731687553493483186181835691562700921603436284886027658825181923483483466471698363772455483127258965451982338182434157473134197554826214554290017320269284372963318836083993122777401026226468805705288427003933708442928053275359870641202230386761360321770112997620328843192930802074484862768961700072886779178409419874203897063057947696627317012813446010086700025345430057314684644681443895648485335933700927929695058946853185791147688443621201609669704183700637545562346376152926568248618560242047948714647009229525182861900887261952312604455318686340410677983919022917288498356729548577660442263809789969432)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [25962752021863695313052498299501082,170161711725262117242627418276472044060,1393964742534506615845005250788481444788766,20609404308220521720150790431390246,631625224633317973171789490580109069695536,113560763170,102822689572,18418359261338250560414974807030572,6106004060973001540986702701954543830836570724931453500207,84368759532295461943081303869704754854695530255634484360559422,67237148992857792702119665054833427756471882267459,30830530399284500837753645079903046,30830530401702795198825279295765320,2476175091154787176792901368675,268413411801764535808572261,3410834799697514456458499353307052527200777722066675552296681713089449,3525799529029460675010841689003,2786742909102284442350497100959258198679826033412643790838088995468904746915380187,4090308651047897095822404172765,19960179023132051111268490948590560,3120122804824844249415223480885852711744651088146962700854281358288316526595324927]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1090533533237151361733482222895352117907396932947206020869006663381357079979721512250067768959307393589743042131975777109193967134035303391688155242536409616877290071776187397793088024739428212552596700770997731659338389156454571021845986882615852036043887840816075838508907664572321190276524772640595787013953136966932136928189791002227545809718097571800437529505275125937362953849094520435165945153698057004349623360714731272525574130020980907496951235741833092328723873940752794929226408097066390321945760142051313042545831564055481051782147209374187713214446966019653896350444105977450704751511996837266545482474836714757641633426069111405220256327058567790877345871329844751550025507591828166762762234684662388837974203715615570243137663631562050346033266512921877574214176183490789060792384789600121149097879902399277354110710983495291450730938947688398842891126466410850639614302202214795623590283108378365933826716297379087026164464630777944784747781182580911180232601643950137120126618756769190569566680663175402672389871325203930623822855861850035646666623794465980639350924428870081036643068813158025659921006305306445335398289004932292609487291405504269921000124997050329076595831640863697129179146231059337207986679620279781589211819918983764353776716731826488806696634088559615634884384801328000338293064540382445892842019088891012007931042434963081204178596941807277845047002184300386832542939117818262560872349748184148055871238041639059417828426011925222520448005742949586187901783663258630247344986960443513654196518924303783778661036998666985009527112757702765419924913090130478919428288271194070306615313421819499534006409573681426170696222170958970885076699589332903763901308635778965187749479927570130395600849741761417806591913361868142326975220826178865036554343362440133001662124340862091031111279596443974999163744324855027978349941900324580184144915240481801799768960204420437325361731353674137995186564872883022383727975554688491235213949294300742621125372835705414282007700594153680668778167391518724101402709329871697219915630753676519150035613823487793907819508468332748741191748133417202895758470146863406562964240810368686465956416804592115910719113480176691017966943327029355583467291910825894426565819209526152961315357516010281823468627869456944325356982516540566259670772306599477872552974770274188322357512116997774650981759359965425391043893621172198861785988779233976133919938449403331511901387022608522548455066920132413822713324063444868022614817748343894247953844781166617207814897726027109742327830122288512976195285406631639604676759603285124308783626815358775092173418075318534278760458214396922962876059693266669755226385610065138783775312512498620345079118133246092521341820410674475881834204475316890191580456483078965668761189997268971864009377055010993542444201670398105543520667964285)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [401546302958522433121944799069246985678952615293133437075016563735,3801394362704346136,49016122558597675881158137838199177599207064392413041983929369,25962752021863695295038099790019610,4060598090104975858841344130076,16815458862395664036590736605380835039489113127,4060598090104975858841344130125,243560187592183853181293569973132094881888703837973150137129385081,102821117050,696982703330798930958198863463721223404668,5068713533812926921188707150817642297563786359333405109746402925132939,3119763660248140893113538165904,3723878398533872666537954622609,27941558702164927380176431438083519037802748953116756773227700287011994819,19148783571141401576415857472322758,416363076102945599602656048048357006910925033565385144014316715244,113643260151309757785408480922837869669361325784311,37783490022612003601656,2535534551182082391479542332668,93547390164183749611984846594976390946507698650368,3426731681347419504913536695553,93547390213184410448659448771976378062193573149954,295010370147111160102141187,36750238127716932402442,3119749143249679667988830240141,6277859094678139982360511506259738399481169382983320124910,3793177644583769981838912044527,84415389830200669419930597340799450610,4486062439456849396,301054553586581523403554293,1677077010678140386843460049427343667543544,25621273205664235343260948476034792700533447047544895075503992924816968456003677765119]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 128666212829658850182033677964672728400303621598400002860842209506520460222914941763902395769972379091351406081258379151293105208824163730221936163886591409407116011740923559865563445137402801468247181867902660179817815439800913569442020490768260238631998873201496333812543113060163187566773652478778512520506099964355977110861725724975123638612143093248995123805091420076747401755233827835458047677208341005693976448083076355793997315909426305397717796986772823368067493350609972462754997709182274789889671366278687583624675331946937136848727996957018329637807731881101193912927942809039598332403735561992915547997548798124596579814245870925579151531611887287208364858152117969799336100605308544061703479194920814001205427003675255840604251669799985127775056737827766118402660577614576574620558788204976732481763830224573775589417979647713651601327646112075115801680315653803112285426067191139435786254092972244901031054997460174484025068498101750798352619912060394362798729773156950615931478899043981937689379657871337210959870651744647206205197586502664807716329365731464135028033240287694250933189481492557937362462297869835313940560935627566830094255131695398332755164405267358545951316626435946273107970545898728472845333129404895647633155355005523691991209553877960047882411796495765129685081021845982074586142694847511666444425026895084777008351628618673507924042012973228890315053494177776057018946481562169143019485299384009275750521667498601270901646001606075938765006808459054461627852135300562579593438618071083921426426737444632724989685262322731026419297093349977848404343163955400586348100739334585004056298816353849046572716565737080525966333344760315951004736486705786039755200657744320287051728381512127137703093859399960131394847744200557717747721612432204258204911075458638503907206948629078678813052596783340368249477125239365201942714026260195957723746396201096833340751145674152452968452289552528130363995240397545531103192421199765945935660795366386226995333820682747835803931906069286698546861057791654187476256051392341754718638446827298980997087106081762817935922832026330407520239048522304889071061824844920687517820657079296613064788238638820147411115730520523874586038592659250912082128628093910566932574513922992689935287065355474392972499612099828337686328885419422712381074627571835168571364089911462439729191268710328182355335005984002877965764313453751124825059304673961795003833479790320940992910813623232740193786312411717825251404082116350850683428281983641083277440721431609170536665621548236188513643047017049558247444890416176134150023091754249059462178026262991127372769833023494010640741331732259304668713779559660725061208243984986129683154913008828566985405273222006178448418871656060798084396064674073291093216736237183681438283512073681883161491883381330230746600817548651769)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [36749823435862002286152,165508925644793752740051962456276352593,309521760131561170315001581,25151445780136495340391726604140272,29371434983276348355417291932221172,547623095975670,20528284603544798739956264507981562,24989077562165677968304131447340802,93547390322061475583401875280530084774766195949426,3451289536271081542143645762250163007517788448983459821278276682170341,408115665667832630333249416325997183965647944134421828139123392491,4060598090105047975817599991789,2436527157022848391426761080815,618759132439781916710779273487705216157492600479742341803054710777,4060598090104975858841344131067,3424329588800461961050756583361526995659035672654535716043452421816319]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 82795933514183895223160048042379526951630858116325193999498419546794624834485826592316790662798459953406240659715774679393967224849111714652411541113150242109113139155698107308475481918699247154144717986455423147489701054465072186089100578890714419124031006155984749743570479448515828679708174532521148464628006874599579220928868556722772696376499627860138496776045580216003846826954451854853296642039888012796073899099192656936354895032666940074744024491298308202830306313176680132114277797695052312852305225214578747558384797290658021813189334945777456955789769369802388360764570902271044521495594582082939723425785586704877983597482679968295081425259778040531516250454834913290985064384770976543544456161200490596353544144975122743928274941034642634148146360411322848464432213550294811775024952271719265801038979497013030810089849194306057262978177573905328624901054728141139850040012606158505784728670558335481979218286090801140566679112262796718624109343101164148256708677647398422262168145481753310982757563826531246699236482080758438997279482734431893760633028745962242009362699163018341064704412975840228110783373857023413802748308780220313271519882428450504171209920269332206744581469493110199418769625252928605443524681943223053821931275689024837371950795849969749576364296076869865457920389763777785904632792251003755164233408491211590763866895881044077738263898110246854825898086970390553026685947353467092882000612188413821098184317320243136300977512699617707766194352418557179004661405179912776444915145890588057714456781862632929583431536907160334514017440672910049276572554417564789580967773641477828180562403328339477759403384473108082289397016122363400097250421492091540359853418387124974086442169334785564835326180238565822353596750954773514220633050183381764027305506768729636425646045559246141278166080825284915639040990346889809859852753724161507966394910138297052109115160804196444513882917953244462892909951118381047561690647074462068327530172535656169492600707987969863205135465898999969699720968434688787265847568788981229986664094354455511877156582554000215432316449866171959327766680281847349998932396180137481272596347466895671808087210428794674021952763878598108784002170228282215745017061092313589983108373709245743702771727976936500107747225912323065017795355451183549067828521764340158253838458103344188452072246054009383130342888594053006406037487256520751800150937624563995791056046739737172300780916785330114706068925869114424423262474832874744776088173692988064177031987224177285384827656777642780389418676639580480708873325893460553928621652346258475259247252474180387814838849164529959085319256111532589858755109939756579698947698610637433362367599501986470534636339094837991559704024136944581768137091006808275053356554724926101396809586396633436)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4120019211990728155232030539901,51428221706615112457852239035482938947057197354780672599703724,980127543970987335345176583915797600911543,6204284322478609502324524942673433507732741444347311866068,757354903742618067291691351572899923320087735486267621,51428221706615112457830450330176032606068558149448557191414186,279293596153924303213871531,1227286143421690486892787795399968983762545515409719734,61873392563055205854045380184414129963434312545330014773494202,7552904365607324933355146514146095298311634612589788316091,516750706052193430579751030686229974342462400130400022480682959296,1227240102908333559870895243000821168861027929764282827,205386253494576263776583160699465155029,2282725275166010191910648013706044646781852797488056379716145674224315804926525951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 666337026257505875699226456113063655155240802603285689490254692280737444977410049397035900819792062956704417427025186226796802286113669418200499528451379982000364152344900413804336231015095546293542449510873796413224335697830637951202801113269302085211320744933423534582503939974868392671485741034664895184787017277037348946070042350916417387075556364626241628676145651790855942471022765326415402441697688959156214765156246759520098069600007490497892695953959272983046074735497388491203515306314909923650334086171555543928676921950396540235001709290929056624936296142575771031002735713691699620514129926478111225338576766724995380353950190533216410489238621780450154982475074739865796732956500545658354758190543636816946957520257275313063906031300088774260540575269940221361196004025226235932399334934285441228065535175002795126509863648040745062433771653648161473370562222272001731990087025990260614093820651554622433244695701865586086365675133348106004756985619374478422995357310457223762739826790341559664373213343126072891151411772077803545741505201226595743581214510044540421240927908947962637457665523248146449957934287181233011501816972933737733072329401166626613071890510326779516557263832898642409081570370454140722693453337258055948206278952454210810840504704208140109466300924153236595249758107996352259064290459401976291349730228701317463672567456551482787785552105055108103681233889562120083634176720760898468109742127198213310441951764201356373179766045591944464102025749641679043305944008756987489409459225058829610320563231004048433593158972470122837265821207286167562201968105919749076130443426610326495897950440738020736495499554577554095577008149577120864887149939364446261901199825997425875005621344065999150803507762495816834610288256399468229621657609947494468670203608405947258274731920788515794537228373188013233263151082691616366485095789656149433127726712524162168971657730003257116632643701614458727593201481571042263130649965642730596630358630520369933253185765742095920586569896895283018045234040751161702117076274235356331694947450483995987536544290195554341877990849665617675660874204200780097309462895974268086293189111715551195629029649687534379392431339709835750017864302426543040195614978607461574362937394708581893323120833358589046466607293657606547202177640798945687001601960762893265370059253669909859236527229973785095101923269046219532254544861273670670344143110998258563722362409883236186779039335323230367714928530957161557138784802313357698402907769526780644141075824949515352848174546091503327504054553118779054497419672038938539839962973252060254415498948191764889837423039345521885406833373665910308971253121546495099227249147113680808805348258783748759053611070574571242413149556749931669320092535505857)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2416744297272200191594118562558,4305958076245033727,170159926625591503810865530467783688967,10053928107006314725467270722342194435152665548436070646546,5527205429238695692088961930951281344806566951745543273916579116401536,3289467314639758363033182174516839999723721450681461282657883976024972,408127717801304150848574895180198746874151606503084213152309494669,93547390017162493296259979895918369384130616935362,3451289524820299296910372637251692327905255177556818855336053325087743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 225060387697968873938605789752510501988137413096557976077299594494891465247497607401419842159913284759611615604980833471668153466955168587248409475660363892886654382195776787319914021739874907735811166833406788425454943279567827873489574918991821110120775558845105490042018754447190828297690396153530547294422204404513328014380736786222129613459901479071413403693332382319023972101539021728350754297620937535771543172928019604692919695647494160570734676319674507677917994323442593036548127361748948667425617819466990150128924294950377334210679184016592631235827471941189124633897562865901208585397429013075813806951676220417940423621105391093393663639004471664473142916563449415157936993716651564950797246887076324278360456274636695958015423933905474526570117481692937115633615904699313092054528154280803115626546191978311096185453915882514435120197319408813342390179445499501396159506450524916007313661967569409482941986368830346296187456990788322517302412370633036467199019713551161255889025273199481008121613702833275338028236048087591528667549229448628508316956522286469084750757409046707848395466057716785950086926601942923174384259077816073281390434485883234518168945658927638207693859600925769443809749916734410695912473134965370767995856728201754122364596836364036694167338972633887816485219419619271846502491262076801031082462826326382637888436804353025261813515616826697996910779675512415772821234978829984679960139444585458768630511445908583735188529321710929817553382776773799853914576512314166704279834743220858176123345691679835568153758572841916518601208433891079687030133008750001532585853473716051534278456197407232763978572227252974216326135321766975120905170379870541397941515525013426444280053919075814893285345815958503106944954077980580607214090948953826570515561445334840300438644086214909065301819741674125740227550342447753737189496662434176597382527795171964003398589995781244291418980468300466091016638065936462467380307976841720590731336380166110191496744530248842438105601132095767845540112048379146278189980787668235213105232001068607040191320910129769141822833708517020735901547738694311155505087507505088569396081753763045219843759557539565254657123286183858982552310289044315429565595542127871754108319076179225352027359193083001128289530979612649880005503542187275654505871462381399573161090189474118645131486705093789469016449065535446104627068767390174575388148438523634681632643794818259684422875677480959788528589529115618843056529263008398701995919849286691026437110592040995933793451582547008989971081284828545825938139870749386717218423112281375647070026125312552883784571425132907688592874658293796241741353776417499567807469474533001826660158013528198210631819468346902648719580881729403304072971992887548599218703981116227674747635540)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3477185772704252932,37783490024808610940009,11419359132951485044956862653582282588714616087,6204119697105653247611500350678101381483072132387760424229,228897248888135086504942092493254119489629941984097675043536566293583696413990,416362875431789631525763258725805207486552719482141332139905303863,416358656336691052899270100120666740644400636672869502235729380678,757351983950814075534957380909070824630914314398516564,927968779390390574101867042496140187938026364039251332,280504883805369090887075240,510157238315891230200794876682523028151677822493687903587316549085,20528066658397891581307948357010912,50825546317357132843850873189966837220986740333196408125310461,4080532068092229527871816484351]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2712261021474258849732644340267005699539900556212357445846976974202796012204612105612556236000735039243004087286215604038086242052236297140365809752055735886956257879421441617346098421115785900553735486518220324400103235691500694239630134241153284349640433308704381293888604356231631428062397346051980233060830270215379956158819228424228411105437545397708948827143418140506019607726336709360691472640498818351331339076695260383218648278957416286963501942530031115960339212606326868493668369578229494272906180296778080685875417285590337134807675591316486332466447036186062967817756423293981409487285288694085735415424427642430649485895762342857719615421382332022969361908703307201873016595383943001666308603705120858519351066678294898793968354618914315554359200015409002880313555498386292332109609409177444593332443878404060572585478797381304914085391716907600925909490954214916354741767736747899451713060556455313521869518365437848565227257046789717311438077467943127542906537299457428420433168594767803042478709423927798711944653911669721217262875820368733316978693897031985674540967683783665372331232393011284040562926079342690394271222683160226081555191343660161336101729854744889319633108396622904756335518988547418422293729898373231705939206684954477028032342432175688585219493588072377793414450103395599182820563504501170225743054882935418677548862424236688237420326738397214887322602402089486579720796379342401254738394021335006144625503321979760837455583126582978701917035017181442820358149870535918802090477203600461778210412532689178217727264811171548809463173121193500371354549922062315370652323068635866083980123015805499333413442524663569812001862811193940334678563574322198364504432989108454408115041197754468752585230036890420295779842895387037818913698408625944874797598966280720343436291125528909100310979911670611872198431393359176167450146209796529032132094909017594894477894326388751208429524070522611145715651910100476447512149112143044537034857093427655493323534698738768438215385369265378681142054409262966981030730964903287422512466650510180763240618779769385089681384501882925259462991013685125616111414325885669516306160262626904564801416948125209528057785360731025764365147869644699200179767767981375127264637092128923090824282189118236757403899260385980405156315487028999676603006135533721807570743099971470436729111124654730374546774652882042222898441675326877872355428893160936504870174186117835793822875371052752683899666526965256886572402682814325002646707529793812164639500814503413571547127634186083418858203670563373929699724478412194340064443090326283616911829347259859532594736086097695287591514641442766376635669649262921621511673678050881375587347526010256138721271883018576717095298417987566846105662939085162931959408839241579502312)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [24989077562165530448401335712138823,92448587672496635431222596254152009808502007449181,3783299521305050677263940306529,757338830302491428867116485577158338680455246652557092,6204119697106411538298418173109770262687184833898406135662,46773717426399531758083310635612665977423030011761,1875120835468433854631100697276607223472395436955962515807615515744696264389740412,696982703249530651726395358991215746533250,305893359197098208205817732,50825031291099982043302605904555231235522231716962245083580312,38032005519372204610204623298603751867022109580140096317793817149920333903898655666630999603752811044169436645375]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 23829057694855094054213691822878348309540575253912396570266809120647739790610163253895227525039220423957006065348335888094104769594762782054464325596639010860473400908996329840221524111469776238824582087261419927965496773285045551196293910352538410784100602823291202997836803227323129390627797817999761983839351217265075766329125422275350811291731329215053880992547124718728716339675015990052877423872469057710864818169731601127918659642895784234262757966764062865222210863407369067030087081353091115217021625679436741109537230352551106499469479212142450409895247740917510506971319411073217303302272057477668490370037963402186309925115228665568135294228911959907302620138076315049303153939475761430888858120169598818357938978980069273240356781192431068310474144130677038541697991020791324301709584907596046217394212449055171930626967612558574189244856903681935148695131210431435763681820205667000032466074322832780442458162008254866326685679749247747098234602529254078116063285575074932786914726154949104815238925726491639828364576536789598270316960190926605655914089230411950773002992893186402314186659158615368653616481902243666882948379895294329067589276378698742829877573588947043767338643334368226431830959758838438653570554698169873595491658930562637896414498307917334876248322745362593121325657904357560366084283672822920410311067373549406827682860408192596060207028215142421744672766758139844082907226976404102411039983529069011739124882770780570537712375344236990891426482666364297326241886971408481175186973615411401717420551515422886765896460335875099690514870429025788624742123265514921031494032340301420545516487655640606051593416638948276923802042690251240710494648756796787911067436643822206071538941832134874514954643446701019492500736981705246186711168282324759880524974338703125329949679699747836041537814693076659834674893292646370416139502173897831890511202062180775748314401218047823138579432860561268854454682759431681972483221615621555603384073165999881658629023895479630128114756655707149283319218023784683731294874615740445654066693487136684644344600306860330917074820004005985802054000453028527285639130474292013766736914893038680404147080013139157128869145791458835214004464990489610165044926390287024475385379681233030152184282031018177264671681440437438023707363391136887478536036982326558035620918949800197260367341638108554436390419073834691544930531332862654497832383891344796626693158722777691230065640470149228376247932314859581511295957485695819208409552626292198438332350113339026881494436119670643202079780868305736271721796394651673979557837682707205357332809928166282258358467697269206366107546784900490592806058281059598122444734012281917836686523935138347774592216797911075005878354099759356538943249558637042598212)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696982703249500932698249352027352140663018,2198824531017067825437763913963,92448587672501952343205735917643625036743128828248,6204227452526853080739775551018581103534881290909391964555,20528175640647991043404181793950092,6204227452526853276756377657416561211057824151086966950294,127827432791670727692668316657831184805440833137687502480920613942804553392500131033434623]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 66867165818088817072415791264182898492564742526686935036439722551458048529879621144119288220408550526107097767356754599723146848972643613964960274364648168369670903146056747299157881235766539088191458641373744120262663286636739313260037727620665669190901424235083637486292731843331688378519072746883927744141688053721444151990914552210869717058309062564447512621204598107473971613269642790829777307437605934495705349780443807756059629179101934112149007730705984172254632676177704759228777178997127287323491654407464095104041950470889678997351486080804046668997215818731186738244523272323043966012311598452779852970902114357447637734491893257214801997447298517518692077136695633183138939615355612382271822548416782560120184507395805038060642801174150751108841351624223976544161505210275530685547979165267231977818717000036556141948220908354748695776809602954915646082899306260320394042485949784824000950266833934941369957922874220327468375482114383845039257842873930902804217143801468783451371021011137910400763565558804306826444176805547661360977274793604254729405191376865331836844913565081699489917402943164547598596701579465428046925678189818419187745627481742310601535733472884076155231355344979189310001732640901325750413483542896570632495604130136524847980992203317985872294162854666509339203246984390267879807768200605824865312420853457538030188687895437783759773334470899638753554288243896702632860275430462151591345374722880222280109389388791594210574767762324461890315064205158430908388990270184844182709813300480844814623019130935748734801176415957918441645397128674895076290762941702686398728788481887286134751751804417986988113170059841140948757891575234769020474651302342529101760637305020575705544263609632588939804431588993663270390465384773481443017307955865426757134966032469658182216484510187608650430418844472452178765684367180610141330844324111987248835156497683325266859555388679785107278095692247390931823148394413287880079860651275521921367232678966311953639540720710854552250256718377070745052962715687084493390822717896067990848882187785009870508513915641570008311005108993388320084121961789620614724237039748278698479614929293429364114733451047790484394684837249813801997174824075516860454104440500557450589616533782566326215551862816683978268972046494510729860515582895143400462312346955927208516254353900335650887185521982405952062230758866806630437249479974322749900983908629864648235399070588855817127141923238300685589577065050339754817013487125879997500812762531354750774670987869927373395533480427551603010379002149730019705352849753353796117198398160491059344778089963795812519143701398380805957244641940499168067923029069425831268042689042213085458249428810632634752567077978068791248251388446167177642236)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [11285227987364987215720433822063740271494875945,4060598090104975858841344133930,10884048717309465636845983480311356788608650100,255111390304730586752535441,757338829365669564426282564151074778239346145970015142,11285227974072707257871275093025669668691430347,51629088944179785112752837248988508913237032285259463662685144,311558790735262432802794335546314749948590896290137045456688802397796912527597235269131488671173106045085900027644901,6204233446145290896576787229972939148249609808629398948863]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 946597507688944499360045178111533763424832511294422639800011172077683056424446974267882018012573314525153161061320907118685234383196540798579500781271606238413922155829071877405491165577046139051037821005200150454822448100356197152190175051028430939299485388432620034972537599673137720316333524662201246950040672946368125219788480731119774853566263367120781484439364459188021997438305954156091165864211403159074843531223043736857165736617035294153534256485972915128764006947167274213847426377800994641482686562303911972124838276328658312576087141640509511288829028115373108982697142400689345158387221355267013657563237432817094329850963441852916408621747296867779078091828769200856578626753531154553508039018979675980496793660879264877782347527719065797479016476801351615437368407733791354791534030131349456887382240402503005543735621722790519146393008753225795192801736369215205276267809735019605017602431354122980603931746708735219060498935366244262870805718973005120561228953394122657878307096417620055514329741965120796940730374467956899515381988340442909608083565299748801511121624004354438038393106353160864851695071871339258820439989942473752020467311577726416065943942334253428918198376397140302421136009889249154728359249560110084024667558047593269482959947022609988308555441516171020421424903808224688949377073132895269245132414276346949961393852782936279890401126051587026049245766923124847377082880751043077046448474671006621192757211391676614354009170442254474946466645918120411184799139747506295866391514796092075159575523532849029795859674495068171468417128317558922610882364506437251964540801966185811147802350492384072998334439935306381190842983651416182721741523082918197572949763592405060250032965698546765412803009546261493971369612967693783068466088823161104545223426766843230142262718331934564181751703000419786447702071117551772418387777851663831324244218315513797593500195234113435523991752092062151088170007921299717693231405911088907099854486811971811758800904270310840989047087205036813437651550689404402172034258387793658946556798471004294964974874986891464987840844938262729028358445569354977831937244316264185623248848208174740877926629618064160708191765756497844170889190099482524328143532148297104172893721100314927835093072951947911170477877208896768340620400361826975490132724480115110765560294534603651758789730067043856442287641844113851918637237278622515259322430906256520182414746148546527857916343470559270108406111931122553088230083589330923834545343331577753729106194296257168220401520665833081347694547699479693595043845038213952794845922994288416916553860594667331008844114283832333067278224087424074888497920797738362237814153895469403242535348657307161044263529083636447756231609972820461852322344231044237299504841795766645534303789)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1377591303805996490574897986321497652644902,295012288680559031232384040,2476146073245245059220046990377,285334240503034159461452842,295009779833255616561433643,24989077512599129068293972283935788,3070215826380587320551079726126,4485992062660529200,24989166711986083212767897655888946,18287275372408392755012758042987357603516861497,2951400185471178791697150725179,303459124867285945358863424,267202713473161289217788996,3981659311526530117,3981454773641169992,4053725682061691978,3981632903651675212,4522100060757838925,538793986903119,223669134248026608568683604,310729355677684741332585560,223669134248026611790433373,228496573277049315358854242,4630186451814730851,4630221636186819684,4630252422512397413,228505427714204695943629930,309521907705524744099875947,309521907705456574378953836,309521907561374371651931245,309521907705489559727787118,309521317409670403855240303,37782823437078512815216,309521317409705596817263729,309521317193497621741456498,309521317409637418506407027,37783111678449780804724,309521317409705588227329141,309521316328595364502588536,223660869926533203548228733,23319405004415965121663,230928150518874904297458819,261155133346521670568660100,261151591571659518334749829,261155133526670053709991046,2436547708023749857408210193544,297428516826132819005361289,297427631382417280946883722,32765309020433084533899,297428516934219210062253196,393664624479373,464033369705614,464033369902223,538793986378897,538787543927954,93542706501292743366248050587002660820567303572629,309521022117447701052935320,309521907705524752689810585,37783183744840985627802,302267467199971058545216667,2416681425306701300229326785694,499230627220639,499206736465057,499205662723235,499222037286052,499206736530598,4197854075283459239,18418309811444052360123961214028975,295005647095979992025812144,19798008888871312018718887296781490,265995560072432523821075635,295010370038993982719675572,295009779743183624014023861,295009779743203415223323830,297431763849446150641568951,268413411711419864377478328,302264220284761723036847289,302264220104600132871081146,268414002007485336626482363,2900667821904907453,2864621438606462143,2864621430015544513,2864621438605479107,4053593750059633860,4053730089503509701,2864621454982073542,35420937519715296005321,24647768764706844888268,35422054412444897758415,230928298092827493973871828,35422054412444897627351,25238064575053739511002,4269788524017241307,4269858894374063324,3080809619251416287,2436495720376169349639012371681,199496669594856058086804708,3675247393647807717,246650385541165439238982886,246650385541165439238458599,3675383749735206120,3675383749734681833,4269845698623720682,3621327360335432939,3621327343691910380,3549265342749101294,3621327360334908655,29074536852686927875316,4269924872050855157,295012731618479604097109239,4630230413755829497,4630230414831406331,4341991236141731068,4341982445419252990,4341982440048577792,4341982445417286914,4341991242584182019,4341991242586017029,4341991242586213639,4341982445419318537,4341982440587414795,295012731510465797989485836,295012731618552189046377741,3008628865952402704,3008752011254713619,3008752024140074262,3008752024139615512,3008763034288737562,4197792503169240347,4305953661016821020,4197744124655586589,3188915817355169054,3008767426697645343,261155133526665655663480096,290177175409486957806538019,290177175409486956194090278,229723652944902799149255975,309512757039468324679863592,309513052187373504032689449,309513052259448694551629098,280497946928765282983103787,3909313615106952493,3603317359604124974,4305788717898091824,4341995635800755506,212689866983696452170703740038838635828,27747218096864454397237,297423793991231611942423862,297422908439403290253020471,295005056800169633320160568,15741011936716975845384022949907770,297423793991231607647456571,28042366006442390670652,222468326815498380091084093,252566706857274159915996392706610056511,551988126108993,267190906926366589356526914,3981632903651872068,464018068884806,4053725682061888840,4053725672934886730,4053730070981463372,3693398124621811022,4017560536474144079,295010370147080373776567632,3603181003517250897,4053593724558265683,3332927624226032982,4630116081994845527,4630120481115098456,4341859285082590554,3332804472480746844,3332804476238843231,3188895999033888098,538792911588708,538793985330534,3332927621542071655,538783247912297,538787542879595,3332804475701972334,3332927621004283249,3332782485469416820,2972595670350056822,3332927621004807543,3332804475702496634,3404994011135888765,3404862069740555648,28632319499235529215362,23319477062011076922756,4269685154086538629,4269863279802076551,4269685152475925898,2972595670350187917,2972734208815287695,3188895999034019217,4269645570057325972,4269863273359625622,4269828106435841431,4341859285082721689,2972595668202573211,3405110589701639580,2972490115086306719,3188689285479157154,285332469507516692287606179,551988126633381,4269685154088373672,4269863274972073386,4269863279804108204,302266286428166768788065709,287759176592791218691591598,4522135245129928111,4630195229383740849,4630195230459317683,4630177654647836084,19959654022902345883251368932363702,2720363305428078009,3332927621541678524,543190958165437,3332927624226491840,543181831359938,3332782482248191429,393639659982278,3332804476239760841,3332782485469941196,26270001170362353864144,393664624545233,2720497445846666707,2720497454437584341,543186126327255,3332804476239367641,420030623469019,2720497454436601309,3909562122722037214,3909478559836294623,538793987558881,538792913161699,36159041524852363840996,538792912637413,34977260665727725260262,4053716875229285864,4053716884894993898,4053716884894928364,4053716884892962286,4053716875766156784,4053716875768122866,2416744296533735757756079853044,393668919512565,3405128185646042614,464016995143159,464046254673400,464046254607865,464018068950523,464046254804476,4630243625345502717,543186127375870,547623097552383]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 524314343167838370043649228177854130472617477257799324818777165517822704820117914150403139284570826537371995061119442410950754884984419011467229280016574032196630085936838844756458635500553133732536286501547103073825057905417987550175744847734805921118623576970194243486563862660840060379162911835464369473140454243191792248221900850004068862805743863818834330940486155503891106253154449102065319475781040496970471417967272099576721214115406322683261534669792803509285904210819620771005824928803739247829858400950383054883449359299401133890791924543880255498418942993308049146768507430408585922724473757481804925010501155041954319528499147106245733456579640357257081755584502128754885224172691157968490897181596136048294571546778557996014428445676685411592105041998335541900352884275275702885883915962075767410667426551846642818521208377614526954235213072306697622831659766556454864195135246225512830870681879727304624134261472072524329047675688567909863010191848700672148509032684093447780790273689186111817750898342847907907134117738610129722618873598335154186651067698775036949120236344955817439289101278639515399784080712613495175828397065749230517610730936151597264480978561440540814084722192076328167425189340993064427587512589426038095318595078317936889755397702834838212167812903945354166794903017427497705429554373731095881617732864167420267171105681400298731381815855035986141356201409097156729249986743199359627839321042491991585112241259281234213941596987856502293341648665698946289300095175692120175089563257169201562807410079079872814480153284458276711655705156234253117860428452582140380101848882512350201335674029813486895997653903918236603640206309396888718473713010315135200640954580475262296352686755271043868208175588874364023150587525043345227315589066028717103728236504939383277226998506630322891102783772496647851333568368151374352598102399272622971147549089764701753792117625853184513904815361247015864635263055223543117390848053141445184205032708970797456425346657411899539017204496252682661111152278579270119021976088942409312438254123262243040192705273774133034537731413470857934917415081746133043979045505440295714312465507355567965519433243825729681560561964288074381082244249506604175957251681845263656461302587012587953589446864638636646023608509835784302708639526208342065183387935249342915075582923070680575582628041069968543493052955276196316328164300314779281513521323458836061301536758760128647524018943825559029762950873305672578629099513647323586111826635586527437026963425369084040528373899053184270982488506255266751681062822878308020701904722982373724040190522314967829345542345187915244493135321381458132703496649703487658167935229637700564194029673565676570107690424364085562300853137173310856746123960028468177606019850645703492906244772463519025835965368208911970951979959994611958464097855085760397034898680297129622217948497105251191137184180226961218221817353177329811858822288073295407971591945941669709408855675260923354326188373790511632881239794150220296496830529311157061651750215073654376034545185625050125591964125763047047678110093916117258579608875672580360420779997720587658237527425844847970294882941834586155042089140894282586469535103518214193752694973824648511661710021489787540146828733525292921460353588924146720684279981062424952954083812899316336108954290310588269963984310906433195218236874213308194016958063045627192967601151346313539008022703424771053133554808981995407702239976495272529435992175053430775054720611114212461249389260433503302108686653195596785771203596281839291890054505911684617771488334942844322373518169682409587645202987584428644352771887520829312661096872806231051535929037773624670966112791569474585730031433931088004541875123762212614722696229956868035940225182552599068505277437)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [543190959738368,543190959214081,2972734221700451843,33060582938434899660293,33059466045701002939911,42414362120,4341859310316310026,3909388382434512397,3909566512447049231,3909388382436478480,3909313615106952723,295009779490876475122011668,3621331733416988181,310729357425085795874426392,2468265076630244890,2972668251002392092,2972668238117490206,2972668238117621280,2972668251002785314,3657351735416802852,3693398148513091109,3693384954373361190,3693384954372836903,3585294140305002024,4197796888597253674,4197618762344844845,4197796883228544559,4197717728323456560,290176585041570624938757683,4197722126369967668,4197618762881715766,4630212847609859639,4197832090420268600,4197796888599219770,4197796888599285308,3333057393710485053,3405128181887946302,297429992853889096216694335,3909478556078198336,3188911411792465473,3621195377330114115,3909388381897641540,3332927617783057990,3909566512445017672,3909566512446983754,4630107283754339915,2476175089825666591841894125132,4197618762883681870,3332927621541154385,3332927624225508948,3332927624226426455,4630212839019925080,1366699607661314590548695884618792943898201,24499978430414692044380,309513052259184775252430430,229723062036479717364354657,34388766627288317185635,295011402660274974500736612,3525939765605271630919480004198,309521907561374354469703272,1938418522962619742026151081375017871756905,31141076592101200383596,309521021757150937992023663,2416744297419719823870529916530,2535530919975171037148501790328,443033400355823434173119275929279463846101032408698490,19473411058685072660197194968878717,20771406049994920781076272794881664,3909388382434512518,29074987313809031057031,22137642267475262983819,19798008888867769306870518056898190,23319386809697280741010,199403428320199063127691767111513951892,34978719988140865670805,20771406049994920456817099624205977,303472260102078099979128475,164169394184930181818572790192342716061,20365411186344999235549302654422687,805873060907520821937037935237622035041953,68698784434659886804091909662802195792894429679266,229723062540843293210857125,208704130068076176421358379604528156327,261155133526670056931217064,2436488465935465547409900457643,2476175087464483359207459606190,2436527156284636284518354669234,309521021180690185688600245,229710959819300719997767354,208707051695702983958129855255788048059,20771604179639160962177895318802109,34977260678922401599166,34977260678923475603135,2198824531017067818823512248000,3801394362704416449,280504145485138401050709699,32025709556336937324228,267202861029015902468361925,4365041225100563951261773813312204576720599822075369017032,49016122549613459004237533586571965710370968034569613499879114,29371276393953983971758818305953484,19148783571140663598300402392420047,10884048717306301521517017722195604377315331795,255111390304446878120169174,295012288680532628724141783,35421658194631855853273,208709160709772623125350478540314595037,2416744287382799546939723796193,2436495720376169354037059407590,154208622293269348842152407516241121009,490433462652658,525617834217203,3070233959825105641224507444981,3603242577510584054,126291589216062616503136240227219984120,265995560072326953523891961,3603317360409431802,2436561006207351190410150891260,138853628841654126432736118168084929226944191319811,30830530399284500837751455720820484,696982703574187846205413145491649254575881,102823284490,17710874126709763067665,281709234346018479101202194,102286085907,3763492480381408725489834446614,295012140674153098612199191,295009779274642124650598168,1339506269275241865133924959069085042954014,10385851606818608204597589185875745,297422908439403292668940067,18905345133458240514041733735796516,268413409549692043239640869,215212115278336835681144617,2436495720376169189110314716970,696978715322273204631635240529883814481709,24498825486919315246897,23465807840782350700338,44597827511739170470575663618161562138696626879814399265754941,116243091262,14274186590751499795348280106619195706655297345,302264220284638547669634885,163510459935306366953174599948062445423,272037384977107919432208279,3109852876785534289533557624752,25963356212765635972201867777986484,11463808146938831756415143297925949106460479451,696981374102476294813105832418840291364829,272039451066487353787437023,2139382853850444941251958296544,2139353837858769795998779461601,3763492480381300652298286813155,7847305094166175437166934367721691134232312930348850302951,3763492480381300652289695862760,2436534410724421066549924417514,4100204916478988746560422629355,3050435390384140055416129867756,295012141214655422101901293,2198774961369006577150989127663,18256367490791834109127906298646527]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 34351603268018204796754611087541583338902659580594549855363796013346161442205121576300684263517280838565618017024766965461584339517027603475592686433119651920459144494818030175892939801299737909453111455459147262134613919808450091793813080667127047517604362903224107558654042289171998346097177892856777885381363023919480502958682710253109434925448943440995386666293721950227511991982500076578888699223616494391252458702422190872294463038764977994209736656438377192988112436622899701498470317372901533940670957961381303035263068834497007374990673191156557143984515396823494646464663959832140132083979628157912261017709815374663437238041689599297547360798692940272044230536803913551118256372141888971500040782021401835559438810231818594425096058167620674876600198268716121083665018359786078299552608045157499076093396572412914043192236275012945578273823670549785103570425116166694178050843337086494575750385762377858240451336810887448921709588745007938695468417984735083814958890314336240162832304487608622675429381055124573151568814254534208720247920807195537722536383672634165919818038342137878344420907594119790005851386922559308033249136902309160051655586197678303869991464515870955865026162069134551618346622560564194987361008457374389103200591696086899417785902338092154124084106654675757178244417945348219329127304466156377687932367963222983840304034797754240813288383822288566681843000905427398935840500094474937132758084571596312255557303691455963768768837563904644727760529890918467243602860100324987706485925926166999409645423810788262921023642771066944049094123486038527311306422681707431465949794064790124956282077759299371576568556167652975271429245827108446104190549776644257780429741918068167762499093935896575546295506531096780563642428221982877616415691169813350695634185045654666959380018650436960655537320271311547476623860668961547640788661146538783711716605830606965761831315721964039890836818859672826472394956357494196885914843436464558504165296034074280340256411164213607140012683999038244113608274285145244459768366098379026620209834762718587275268118535135841884579686586764876722750391567769452390433097524048068815192377412736103087878965686824212336268799586220815645901091583459457054337491432674254624918053286881177678517565027581932172331782729857248066953729295301608837948355159419926243685065201451086559363120649114322602083352817757366554457438766978538697228966099671691973745496416492353499060362018726896703292065971046075334609830345579409981171041210903428367844181526895068820891510545950865770835681029223915038621498927216769258166729755611530069064642642476243926125212462021090857729848847070051662489880034971052808476141668733971614031354264553908692529674805613449652452777305186898334643735365658330801169846201626818506591925883281452635186118649096609610848878288555962967877223776380527963359026055300598586242366667731968461442003187411718748472000938521219260829399522839746464877677711849544336201247021539691484202548604501073358470064490679043760970469370909898871461297567763580699337585515735228724571930692366522795119221642057550871959917188001028137728671263797269404764112189243250670351806952716045590494386631224320334028718806297306478748731549755703092720085369328923059794226921608733911710799280457247998950261114739226798256130691308871598720317302175261462291756016368415427371656638056278740717206345796372671027237671957053505243913749345005951302504445)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3629332611063715566243209337766752991296172736919242428493,78433863403456934176259075675624460368,115168038993,31141526850896518729810,241814534634651770685182041,302263924560206647998697563,2436457025451485512928756682853,2198847505330727555587858124926,2426584941635658929392716566708,1197937503601701899850571788709811372970199,32470161110855148261593,3675383750540513504,2198847504445356001016184393955,17120235596810344966567393003065575,5395030879485501841834589426982537374007667871389346091266,295010370146974804017303817,455773889440793453876891920,3060342538067312797528396550419,2436561007091750057628170211604,302266286427966640489877816,921981742036880834194885165482206610022229408094966100,113277350068609194192571321369613307051237448634734,1399390642936869110890520422110095303692729,37782823236945384198624,59861433933177877938503104520613256460077342090579264932893158,84369764954119744194291130347036905927584823985301118979592685,5442024358654124405543910168389030275242578415,3060328028448395935792596406768,51428000925447193803067649128571675372939614699758773540803064,34677824932519848961728512118764466354102855117835805667175487927120482815]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 200090012103335537357359487532038136470142583455696286255522814594906772387542701295411904636522465916528071779905103475071623665750637551570389432270200224072692652400127951605205076283336257278815778870854209208659520913296709039450565992676016282830765390511510610237748134303838328662970174380843864568737032485945991979628588231827631085116181184346198006265299795504890596832405087567061065731865978773323863523737861829335923823026592692424514766143615800336004864111291350410687774646728807425346311641504097801851833254793328693781793544924644288758370053018575121583303022806342690335727706175904832217686458524742268549467365962328412930601476752745698958592501459975916454969014101548426819522074242858017393422214714945730396818043275945658769595724323156564428642933968184224408112455218729230387041819003871456904210086276831618080210648563865923285713296840334537591693249211872513902344474025299918003004975772018749760250016129026735551775752112340491276488699668387597364458470796438379817883161725073737683417521202797519951557210646707329416285806817364461582040685613355719926013963341951521325613099176245215803928563105004128601341585970913523551708220568081251164708660871836584105904915307132184404929351522711805480934259271525056334857805593513371722613699220811292568281147347301509520961268619520102990555648606354071111612240035950427068064636283382605228358304308152384234326022632996774033510918794707983040444189737663092179692664567061449084103567387578895836524965291891313155046062901036774985835752682625188513870025632148443982028514526555708962499313242810321262845309213052710199210714424973089819410705202466322257539663317313646273998895511779232097019172321720217776258374798252331716755332553017398557568081910577763619488697954088813689633768363272178365947950283690292616871059050931580251155456737967820209639919545846184302248392688863567127832464354511447286703689263112777495176409207211118355907865499655372049145517505239717961043355834800491269786316534919838437980530384095902697157833863719459964798134082463796594981418595516824930210669900780596584671821437101392652093809762514854326662386215784078752763255760800917910148325573765476109673386019729620367054420427718076832693720878394933673309218327973626276587353850812456240161410864261993999279020730681169774908190653319634643484261771502598975251188950593700727738131638844387859968685630797410887010124732303338167000150362561872089895982663305815017380669480830500244749666875306355143575424367851139985844374487650975128188022052181396734825190289117882862888614577240262654679636502798695612253356818502753861552393786973026546054946097466468701864466581176009489869080700487282699262538255369804991201255057655995420022098181121900307987973168667593186128995828347309564920999191382196984973565718850478240707980195024032073778413018581349832352270790967624)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3675370541366039050,37783021606457233396273,2476148492572659843178085307109,30992779772592809460152083490493209,1257207467468377116237448608086063056051099349292077861,37782823377703542739751,37783453952021460964137,298640689741153552856929066,19797969284462345914264404980552491,3535696996449567440354935984940,25962128096456232308585561372676917,2228558052694719202378707227469,939942498401482512090435634659134124133765826588103510,153467708060957206099578921648294887035357939815287,401540879542614068600569296276632923360567319652061479641709204344,28188912916191250207609,24015403058947364315243420790772603,3050507925786499611711741055887,24989077512599129068293972283937753,730412122262712134646990151221789053283202759379571677,153833083470289931829129842856473957790271922951167]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 56450759679866661005925039817921069604402282308181634774929544996422084098532287984656989570891284080421373584150977530730736272480906704614852918875610751950885510052727029665112107223495925215240721878545973816528039578336445020556456824480893136169898852171366675404293443169746184668303102121895391644679114585617076355119264672062275108534884686345374315486676481471243588626653002531869261258838365070819633841795363527772951303312957488885511455638858871209096584781948292621470892645744340781544015935065653789671158187899480731973508588925987952606138086321498606447932550938176029730142373713170151967385315922009415121946504982057009048427574775801116665591026958553776344713377641611691215635185175320971829777350557499043934505867863499364616024604378645213580085174977816791586963904366343365484356191734986170647751845533189418100122539522579607897646065900149632371845141399489125398580061866373779574198816790768991207463852543587438682241006241335907318206002892979009748832829475868434321757600058729751732403860331705788397924772763189832412504262791935729015613220439172019784753360508215178855682966971167335040934122706137285140288796381939858889357187902043385588060156950608971928920384699788240724710771676503311545704444527226269219023106976603171034937146696073268645752399332452044657571106388693686033311069095059173637957109880526900623005268760997161307737487480005217931772451853555333153222056082495835588056600746565419139972155247103614896378579539113471523924649493220303944864785489906717735912320121908112167337349866501428532865314587968231910793964230046916858565849100591649466512997186118427847336386288053061376376061737522537990576998269141771998197022686312731649058835773296362928188700144256274619948719912297828465530771338704401300322314528750800694856065976482948105285279143199625462100067061056178797771805297039475408689965889870741927832614469439545777269157954722415507383564360426908612634135978927965599771079839773486913167494767150705371894971703772578601300477682997994014457042414049185606742585627664043350463723480132663502608796609617383523180313755828382959876239734966694733834298951616745305331667841588590371461319248948452369137298372357646401503709466959803291928915482936698641782989126389744146313706677754150645090522403864928804181577875505729419517617947126375469459075499013952460870954449972361390241183949187403070559036642743060537025261531635388592928586665070394509809483381160488436395840406685751862792565746704826045419756217370601026755227381923495818456327599022920031321687021978190966037298347395988491674130858242818385715434939506302743810349570472352572721031010742529003344142231236683083189188008388185795973867769738625240640974342738564240488151537322578296084674776219211492738342827883419883505498353766979497010598978979232191732103999810160522355991635505605)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [33208156732683627123756,443033400355823434173200405568903439483602585432773803,272041074794264021135152349,5444070741179097957833943312763862565758865585914843682016,1328595298188538749766103072198950656955619,10304662507381364914655572567839974,33205760817673542587635,2416674169685748170642470753638,691534862308707095292104366694347869869433,25475914821029496706332161861309935,1225114894091758781068482661795042499155449,25557093998814604274114646987494911]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 3074346058519374345602556184646103226710013835103603393408357929881785527161879345898342026177797180481415748380819141722365924432141486865368241427029192368090247484222349697731830307415485295666416678857291966053056909564261659263815113586967874673002081167210374500438585392729374529620336981820454090609157530972124390368796632478164683968024372527315997399092880743555973458757376625549365760526585635220447859059306925206132153591907075970694057003964976805878527391092272600761069674821387905144288554746479920872216957368388051410629444151351349808045226421949723746412234359171364401219468428957205421595094513668708484785560198645685547538021165989478364104138377831724420479106088944451672095977352705535193026256322977393186465965411777049583072177490173033531640072723770039350940627946797706077527808543471707272739333304443590755626443602799916668319789244267264389406103338890198961383343273842936127185893030621845983409292638719913933771625023445855236043456533170444381140268369721531960555696987989908251632879881373282144559068265886621877759494032438061863617782465674407273748391668114914691126574218468041843961367920469655143993058348960476080270016135861949358720868798761171566998073777695721238639125712111913161432215854992342064891714437972804328796329236548830666679721746186673063296276719295429845483967874928872399152142481740481903900150168630022950173307792286030078947492122775359642450152593049073647181465513424690976020416084502468992611198615371711477079680305773913793307076029743977065267111694123480497909046098356748263858925301481300825081352610155110388900298078595850276928801150109769892315750363344340901389543645242763766225158234796727595853288126901941836270129740241449150451275788245775326326385829001588357095631672484357179088406181310084413821744793927137885780776543805331448174298111474864192343827992586312203811522101490534999470800903142188592210803973211624617144280603341148654594987410697022276559650965031990056156426010013219683754684396969310752949366964295790109564959350540253230827139458371539134010412828057494664024780113120003665011483797777866035164042725197563672506971443626911870440610969868869412500776927819953527735906441052096304641093609194527220420288213723737425477967295994189136835605564142331159259019830471587746356113476809049056236141466925728220382992448569126391365572245263621494892443694734555432710973481448620956936898942374999209917731512115910408984207030417229755302454006065706858881919260817524211878051223882940558583264406068179896678751277833808968243402114333678179913990948693494891763727926492445616371045011115246023040971759003966347151841030147768167351736821068910548971162514171200030478982276558080362555487481338803557534944719706559963711940700002759264421186448047151613082327691676864948675239935272530038186447142457083321332176910238885393155375338413918342621)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [4288371794185216311237523887655,691536853959913329755198855626804891014711,24989077562165678022353925388424760,1225114894091461665784105784697889456313991,204716446090554824335734508443698779784,2416744297419719823872677402249,3060342538067312797524101584530,3525804365470518820070296278678,297429992853818712708568727,17039108837282380971061574783131665621480363673,9367540713824520818099693546549743730491072566711944959642,3050435390384140055417203775169,309521316905196859664520898,459410555597603895490008814,131780146290430573385045747,17525982824084603248628556429547253,309516889110017669915694894,2436554958774456262798872369026,658573108171346344691575324174526254298072066079119247,1225114894091461665787352465706853958866834,10304702164986902995967419068766104,1225139486513432919279814546963824372537291,1822394030544766104357250586576,10036544120679259670310611086495248866423363555,1225114894091729070507539812668444920174587,5983413397168853355174276683611830384064379097709150132220,1822462948467096125061457401855]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 239941790260151501783460791210830215966284387773359650488874303125589858606800284429580058348073065379699839898842749533676162008288528193702851330362595209278554050996185392389157869477447018271054336115866768377876447812559925710697784978111214368660730400246160056223253205865477140534630057334147407109428786588921308848878998335674934053035493566533393297626384561020787946437511798138997397050664443094112675547233425877514877667820524536441924921150167138189745157657056250044568934864663461390929868955192604871133251699252161432776125914847321587169564718958503114559474754572113554247147205970254235819903352455004543673895334463203445769471285365240350266725336652341010811566117951983971827079250558072369839946212979766553499318334609065560683432501476916892856770747575682997700187606947677788199738879089859237552800610831959720242171062061528341568740506919055999961925379983812087881162049512099524709847058075760257506120815214551778016832352197577948417450991971661434430511194124662015866626737533352519024002850596078678029263876393418278295649123818419541064341388735092219390602939861188547670355380529740548952358390262785403153010993905241785433292429230290157432934405537325585102399182163069716442126243371055766022755137309562592141966871656239299023127243581109535465819628706710347468345295836452362980488454094227406811469603173758182906759749045068449498889471357788047533453924262673476815362820632614063807149376747351112268757278007622047318409263551712708450058541025808072928963198234878485755688277995548801717952792559014905255234845728303888108319070432311098829058644785228475094322333557163038561913736846426988103217562034107658462704111304304736961266014287638969927544622053150697274903912827886342391524660399900219163056765162258530067270763593610825531273156589971348722712798808848910922685466062654850680694899081331332794086707399433321898343014445517514887501602804947305803796880849534337430954594555336114494961822190381664421428869369950929839691941485070142505851078981496933542999525504744732720358942631079537485284549036714964453813174646109512045891751476254751498155441506557804063652626403813557964743551095155124051541126242862310294980758499938737577483418176195816173502152702986985433443919058754583389377664040582792143000707091207548357554131416686902534943638929618669421779925334762229445869524022424093113702485898890500769437376488805536656254869913810397811742988347333767823668778884023432722860112134992177638880965927673377181797890416218005483267010852254204035331917814083256034828177531119144394503782348042016161874137718935247622611036338765447668896030554797128378351425312086320379642654044602573706866526766095576541583038298625674044379541850644594059926179181335331892865775090072145323658113251070531220380116856090342410271001595748275968512237162078065490640865878753131228307429385164122789735947686467557)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [149550157970149129124036350664418187336,25962742190879372964781219954841673,4313894275340650286432076230145925538914153905532778677776020658772045,3050435385071477768792365127758,151278711404868149901330652497647455114883478149204,309521316905056104458377301,3629329615714905458409988432722269484589992297855080749143,5068772775994335607228149779103880888112116286532440659167428003944541,37782246776193080776800,243560187690344393588473363436248095613378613551627270771625089141,85080734143412217483360249268320098423,7181662174498517722099544754042216104969689209,12692512962977993611387,80754567174645346799333217848530765803281204566146,85080734143412213646149181190763698308,295012731510395413407619206,24647570445781389564039,19798008888870721614685798092396680,19797454213142905830286745475504276,229723062540966451398531222,222464192907110905883678872,4512109905709309614989163083567792450693569944684430547097,1531972415402120052390870447166861190172359855112877916023553961858163084546146541906560833700,2426592200061886076538619451558,45677368190949369993752153367073519962155180808363,123323126113655150592415916,2436534409839626010100528535735,295010368921859365391849657,2416724951358573878971525257402,691536856150700796844430114697521784608963,3773388737842498116879488211142,114094823634,84416120135572709342965149794418219226,54081225629372977804335849112608500102287059769577,437658513037546,295012731240249820347259127,696981373615856914605422396938591485221114,102285826300,3585227905798224174878352136456,5709671416650406979227041929918243225537239325,766301851658573802156978047497091632775473464316189083,372373503224470152516622748,285340734387447644272875966,443033400355856106599040739090049215730165074893920705,2357318323447854634689336400327,443033400355823434174741888508239594323175213999380972,1465822565728443731951062112752,1995246703465691265086874035542790343072367051379252612865482570881535]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 40669247604854942007985423250273687360238614320326652492459413163504716625629654757999692410198815196832505979296232342285173325215292489826504933348748520616031067554445643504244385560987901357140264697444586030472854163176747111411231071767754722993300069535221147851703573200907388833170016549371435282946988174476346697151333426760550206203236987269266244755634871035977039950429074394693645938434588887015608903710044464366943621420922086531217537138222466276009382435748783295940176546345304813562295552029486404428218093467213902683823802694620833084221206376391862849409514948270284321815306317867264481738879876356614277256625585854419887591248024649388703516339481961847818636096369910645680103117365365714274064102537930362832822295585309780229791997712456478420077163832763437811571068302390216398276483836010060580833342275209222961830563048336735921154389988203157771334041734133854760302425698502178733903883882113776325221174728577376830979258913646202345021244379780514627463861014963896112216367192765049665050791146213705080545284783716030832278434257251494054915681757476365467750645692636352411993416865309320048713291437913995693788513910526622859381758223987558593969657542454813644223589562258597479647491933372329294121644070645656979589626551291643264193344106111187934770057775287962229023944870292460333875483549384747643271768894937856712663822314184213983594934431508346703693392329649018733936078403930945066238564526576034527480902410856470148713225476791183520172409700727819048545445807240579127686127752425215241433120186848751177515174566041871409341342873722116698121892826215171283318340822330970207381002515500942513087860097521831750070934438191543564382583989626829855174283162851955379665210597430831687302034811403073630588978343915232159912725061851289085892150678476329689823025609521875545168513857462576528391525885037255130936130416972719858820447454507036854621182126629735867840800214694109721877090953579932967159027191431026267599421986125671366613651130798298130894222080303341676880516720981660023858701133954182534556171935243569847266737611501438504018186729134772036009800238152288629315312771765004658042187144666722514252361487143092492360950148705704561674931037769133370152656535507838437080275574286113519757735491669340476924399895184135298019347754128516913785871258604315263160279723050850581190440960405214222537254959493637738078656400821197933871042591873709817061914649479729594601538366516424451962464081733791551572925260726595406095707212750732595435648552434396061258605419070960358667723184001341392376926472567826627630063714368815446700696167889353346423601218503723596636893793246745702975278401189265020874567036905388075536537515318759856046520725590182262670830714978608803454140762732575635664118088442001908189009746483656131284258955697520526370325222307462356880197343159968677871199892960836146653439077606857653268399578975635707084021247077096210537786257299243018892190037144676649189274096188505642277004650039684447018)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [296214868171344270060182045,19960188939955419134294693774055975,3773381491076774974134491961896,85080734083956028188793194526219590239,805873060664131906693217890150255019612769,49017495779374420782250004404861829648403901349904853318425194,21842098019137737742955,309521021180690181393111730,24351954234409974258355,51628868163033424633290754620278397806082881585999047142857433,5665069905647390596446716718132534829086726897,280462237669906666272439560972351181515122610034639977375498217908576136780554,166173459780838647189238670690522651406,5581001893058112104619099731695341879591051884568510362301667885374236,127329927430045962176925011157163399415895114376327553959561061178106420662860082207185705,15543204033796509839484581480384402017845966714721007436873180376693370035120760478520,1897363773656800619540709275686823656172117959790370319175648807676733597252770648,6302064697439686552429423532805528842212556028151629536096,10385831797360127242582434807995237,20284747107692889311801239791917928,11358219383088156945232356736750617483780733507997829569670977752593610236760533962942067829320339120963505482856411701197106626113100672,5136281264445210597752152038677470094347512983411148902673912128002957,568753598343683309208015477544003496644825635372194752,93912185362078868182345147998584246112417253088196,7181700286123612867207453094774213199510035399,86602893115808471060405193359325645624039867079626,87698885539335455118148355025405458224268748708811,10705468509875137073919569938328633225226673100,85141569884439154440015888064961098974982099098573,9946992690741410136763929888733687555329809358,48212751625151299084269323670373292322702867016836207839468498,7181700286123612867207452651998248463009373141,49017495719494505823811685812330265732698075137245833782549462,443033399151539635980271750378111345091897562103602148,3525804364732721121328054295536,2254115479218439790570475933496335611878393,7601947213513026711734385109107109069079499916545805310973,1043086765628434831073295876714958196334426721471682328233804581735896891976058317241836166143]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 81237058870871480203848302365551460406681816734035704985807432662364270867172444407251454630857332213576398329655654411074949420040397968680097774822778610780553443493099223171740190876427119383106396753071686096368771024947496627361198848046740657409525720773660426220499590137405596538235146035351330870773696304940974042906308912287370200044378431833305818811877539834169663721397413081542060841602931762089651938643792817724139268800981422727709032261925853181070961995727003202006440968285148868697421450473739391714872183334000669360684583250552898288295276237815500260309862177066315462458850070907954764762284380421209529385211460205209614333895849596212543574506716970000146056249333477552193597685635074683588395786371774230191087309155378996749783605500798804465999370203094634202029769339188891616445270661683198653370114911909809701622802029128581039694386720473201164109432911174092497731724270639958838939881315762337380214032566447116664164995426593815582120764228402313468175883035647417248871463579433268369376617621136393120779874908209078319995645118777592640403299402060320981883535553080633098553203902093200824644387636070088826087765636671934048035886508572400821134213519578665231949308000431846460404778659519368879384461179066721898214194702579537113844879325517719950770141351816656243596513213580595523547759781662767046916624507530523391234602191405281192224140665017230569999063617764764835996922787239414601493477299086622439208008350603304432225163230213670128570262844813204105479418796912119186539397822695336818404360954989911604555522610278640381413332054347504119688226955210323257214096071856016706489979546237024813369913380364005484884929038550718192968088101976794735123869957878719898800483995768090105427348755280660252727309882822647575330749069927553841852934996978322645399502734013297458248414424277758862457838581185561890500252473913077736677735396702693062916492907059655534308350692455965644871809848558997326928424332527413817559301468533634875744790976642659861626552685651648870599634004959594253341803072045203088356017839545065980481389902128532605085721773966818312034177677747215499471189839242710195188136761562671547990208202432518744317421246758529647128951720106247692562640149796393974040802844842621464783404764406760758653923861593160792316686665039359334418983402303030359877480992074236360336289206197961382633720125853585535656032576379419312663282921703109611800657324418805894784876535652989024605610671178803165825701179020873221922497392087224168987221070657303585675549894502597464982614715735095965345111468794752452220126360162611393261598932285451458390205245878651573525518055063973985304723025283347638552457472536103673803709391924538624483753094294814712336006097629620751695536039277286664532040638945485894044065944288839305818755568401071817379626583007984271891060494804598121384373251206633823578601527817526592152)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [5983413397168853355180258209592862505492446229480411683940,6601712095015341381547294609741811295462415668,6601712112960568579628422661713797485605870901,6601712112960568579628422661713828271931448630,6601712112960568579628422661713823873884937527,6601712112960568579628422661713773296081493304,6601723005986509402466754526266202543763676473,805874390379172926819869710145433820388666,8252081596514804114782955420866386126881709371,8252081596514804114782955420866408117382864188,11463895259224763516661790217027415407166676285,8252081596514804114782955420866438903708441918,446454606191935,11463889814706893049051097941859709883364859204,28041753415712228662597,23319386932842583448902,37783183533708445113671,553787821577561870626816425457989774768336625629715784,553787821577561870626816425457989774984533597267877193,37782246776188785286474,37782823236932497726795,36159041238945516772684,454574999821000794426858829,5885441450033184562440077841623341871356143369883904564559,5885369595302419781856617595078697471533216248455066738004,9219936207615186360615021025795842380784649952386635193685,454574999821002981101985110,9219936207615186360615020295569675527438816467876756512087,461828554846783757162077528,921959449854574932912682622405665145087075165657816409,459410703171490512589708634,295012730393408147817815387,297419070489683290152426845,5885489346362077764034404780130494048212289451950838046047,309508622806799680625991008,33502674305455872433505,295012730969827117337173349,3070244840157482172887079804262,430396040454651061793348967,532835734104780616495734893110260093546121644494216552,3763492480381300652287548382569,3585227903141820966272092265834,3783298312083885018863823183211,3050435385071423718998961741164,1267804149599607110458292788589,6601712112960568579656228398322796333147938158,3585360887933835934052590148975,2248328834404449144540293815664,443033400534376403062571169447160823257278632099110257,3050406367162404153156858862962,3109834743340997956659300883827,9412097807730112050459514831002996,24341238808618049698204561414708597,20284846084862131555655709886143862,84416120105892372283584253660419349879,243560388606639792040046552977348761486057940147487172444271074680,84414659633743162039783881108589174137,170161143728649434052584973925286043006,24989077512598686292373216516955519,154873074428072942082504217645362666880,18466639575789568931152323799840187464849382785,85080896432395977319996721861504195970,112546599326177628046681643148717228979767884733827,1143498622293032326428185247381558152072130437067791748,805873058473552412321660773361099446607238,805873058473552412321660773343507260562824,6601712095015341361739045055374159652028603786,17039108837282381347396556389648739557519089035,870825558236556,60212190480347674467725,855432395447694,106578042255,106580204944,890616767536530,899412860558740,31878135707108065435030,280504144097781209816554906,9219936207249721748302829671521973092259558928776053054876,459410703171490503998758301,459410555597559907776650655,54081225629372977804345752632775101050529669340576,274453317326148218807147938,208704130097789155215846735460456553891,1715121502457880457894799247370191144672676,1267801729533547841065360973222,84415795349599824209423910645565054375,1137492942318312507212828920579891941184204489515523496,29731492749833958899989735709888224004603530490797030103768490,10385831779219156290539107523157420,75530600190078252661647628376416011456290317515503177642728879,618739445020985416395336286480037688045777978649423964749769399728,24297059160528525331071267484377199760310362299028651327880584426670710194,16345047472028263181831181882471027451685860345713347437918821001766690228,81122975665019422141223301183638908880708199964086,3595107238298109137855052176823,84416119996945185902975598298391829945,29731492749834324275350065780939185920367318319222786247024059,718430368650307335080420341617534763452936206632803772,295006827435302360934669757,1995245056956576959919391266300494395553299354783817535227308890807784,443033399151539622687829503536725133051213396967218682,17038460868533628148278428685675261225692257791]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 25031616976319538060790289264902068540074615779074574415300899968089185745092420430058718349639408174238254834405212524906192605168205527145618463346918897341908380028990225150745015708720954892594095349961700808682027660979177733066563940199149460147487029744083193046762837374534751160742462389847227048100562263639546551493382064063840756126478137849245419061683115358208415597650667414681556312199510345293411954668904274457743082088182046208219302561009295845264354809948111528511599408415841420527721825816680830050761397992573428446894712470889564395208137643035709203906276941207555123679604495251699479417818302706882646872380915633366892396186308336483628641769684817077352471917337946554017367248584994953328914615469974448728459946823397900617054797328648237140390219866215462153304830171643105515721295894883548955414749277601891462834644264423587506876721808072861569277287950296166307048561429591016837435507616059662451606371221842132513429802800927277190598053308633789491407701692385169862245928386810453026318532364203468936606878808219299636503123180140895363126413432358229095729529897438503468469868671970823246392398311626952945349509811326773927526647766733735319784385495758337850197842668693578327971389884787799293977278693226505048985097911744630091268155947549862983206542367768689837114533905241094750923565100831529773903180468079008076584355648670359475768602711730485243771269869344591587476877664318547892025127572180358040480079461212307601264643306596967361685829183810817056891919102104697904793828125543811612178214825741248524881352114097458871392099902778366598308391975711091039558012666592262276925729326100775498474354987649929129945569741514116681922811413610488802779844795153747924993496051783546180550058615858711368880019652757762305534869075345497491456509572459504411076512450621226926366502436011761891903404005011778709770064783206134102546199762311651104951122199390371934299872802767822170951395607666495011536130696782733823379306737259598126773203059347588506912123590496313341421286799012433228017766002639346043265784698730121811230307205769319649148961089988144797313933336481042694089753623860708171628680697367910522830732955584695946143807436021894955883940579568258212715239154640849676030487830258822281506270462610745689694129403968788347486474314251846475793080901965428521279728866190786851236855097616031810296099806216047871837695897171428584046272883138440040350898198765938726845669141938240775195851540492030136922962694476694407949297674766949029542366957399305041053646022389159876785607943734504035498406383927887768919321159219302047497490157351896694408900713070078450672578811498582892441264564599641158593378051294494195780370769788495538800354657261356542483689732720483833473772408077297815634545646329959832794459189453444547731605989571719919779464447411176424485787098624381489265143528079402210774622737909399780246918219941825886708203021719190499174185076224251422207569130738706659438329359991175720163993937706695691569153527975582372055254266790969788138935642709709236504180912202695932546135293170573682057029039783140067052313930850708353991787025161273796121883845828621712)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [19960268175372817058301346541952533,404842334931644431427774257109276785305127712213167538474685750807,5885273808484172445054773473985367137629311357292148350495,49017495839245568960824480682598182585719559298656854871039520,295012140457883555179683362,6601712095015341381547294609795854490990861919,61870744033585013636891621790124003834087285676972889670082145,7552581058786251833611292507885847243666334309824210820707,87700491497929276958577350659050137024929675009656,6601712095015341579620119189889843096267316871,2337504043875939576551383457472,394968504143197014937296191210668354894109587075625037339762286346,6601712095015341381547294609543652911858114424,6601712099003674623889224290620914987535490985,10348351645176682690087312938495332108443901917,344678735667948991187347228006993442142142612716099059395957442404813495754751]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 37278413456889706368856706357012420632741779249716927425073733451333630342783739984151850031612274323542994352853605820554472755356976829165231918979120717890402212256014860581099255480240366491505017070865850831034858358103567609122941969632225243740377083001604509413202106879273392169200694716275841397514559626634326470593646449739662249824492432512389676828110164791017303363437754181022676645981870981800187123961626009064185865865354949748425744167167222803595871798370997015308417014788225963535327624251886647003208215487642006512255861625663951993562959792539247067015829145943242190144829313077142695206267994991304373708385849703453848180348554956216138828708577567208576781532088845411195096763700959074767633900565577097411056733398147026255943739721075753438254711356776413056685087979452809235012908381825054628190452011888913887476098156164529833304680918398454789011059287265992647761920372940239421034118319397137901509035335421124773567080264339867913437668460111313222982294029575760615160815956639204737264510599746590869424644735300764607298906723397040722882024446528404015504510562300509873482147812447207752935527669662053833639442001810275885304767014263830359075962549070955002267980030311354431246512121889683964489659861033686810750906148272528794877026675287551908039591289138257605223187772619624413822940264113236297698620698573476530296072191512740714136176984345819314351951727931185334753872217664592373792554187478195977323732288335223456069570146390324671935627342212574625632627529329466247054184131664333295355947890018942524374889208037730343341782520481464338829305232033409756665637300917359713246873636148326680281615255878749586736827995820683732353545269145719060827397589422321237738005720147100138823283406928779857145627649233903433880227954064117086145122275124844146144162779128634501605281642902302078193699048144163319719784734708375051386434164693933786553710033010324426350944800927390965294233763853189892982986330546755765280159772497950435804691847072394618586215918771514681038275161027023019935002963811743245125401274079347161066972928962351855274895587499285300488834982344476031444784871532730084449106792234796650681889869757773010312056920194846337875478762133718724635998037152323830632010993909968891538715937746960991763179945272187226161559938703653169758284851263801513209700150974221887999783331836705216823375477753173620178839409606186626585831374338583404568226036792595900541459965163411288201274251396623680308290472737588701724090367949180457955643421217120369381422196101709267597210902332273904391192507991755466054857405943248576905206824262436116310840845891899976701126536908966932301441142427914817967868107459897438647681319382625129190028471300148157857997534731629361545095635093158806969996858817129626754811566128)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [5983581033967316428331328514162003252437208727326548746472,290176584987527429410316521,805873058473552414739659986516559193366824,166173297293813483037523524167744807214,166173297402752206494636988358867738931,295009779274642124652568885,375994821654145085757940022,85141569884439156062608656357094732890762201981286,642530211922093231887379575965829861138874,805873058473552414739659986547345518944754,6601712095015341381547294609777862082982502911]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1298318729827655439201140748137707168846985320765881289411781720993123243586663435008438590507073660871107427166658540103345557272434437313179475810851957002435286026471695615910016493188005203850585857913470812117024854149506268233696716970361839487883058236132101457617855476412288613466751600983783758240329346063388537059902917602273738176341083071549382254373636942774535917978603070209274097135829514483283668671623721447435590104636377245769351550530101544359432656392308477131536690598619886268230402590351621530372304019503556275570098989011458550457405342224986673516567358756185823292006566901358148658443555702222897552976325243758893547520263878380709810439390472462849094877433865738543266066189754860711943062643431949836555862340137077569498202041480720005964735170464231644599679356455580661549377279816484664722416808143269987383670229546556860494150999269466011599290767859841984328605227772326629011134495571338507794228310694248178468014444886032106230867609057155050217212553464829445533709441147140525233076383768704477491486162396430941106321463221999336820003654058814298182702128432255533763225294555794849924859196124949802920351317331084980957667423153141311643343508016871123283058900165255537894188895232081293225737418303696513337123218807652446594963395947063677484959153109764155007220473680691458222545823932914247918756723907380374321759395523322744746141936017458664872937845261458831804215795002662204704110221672857775533106538296714411637099895299012203436416455201479143546894535925599513455818120350558239368305061364093210693783498720197417082496253701497316149858368752189973522146970602136944716566419482306553249547826995184172292980408861741154470954073105916179110884862780189111929050832643433800233465313659770462295547579162248456437583251810269660420802506747476796930996440015066157805398209332740799904249481308755305894889737022268528855687579776226995935904524078236676023129794762153170390376614657941071896647654834730985827242588548830501898210450809180185536923869120264963417602465905919372956256578196406985133501842197297964146492888453173994280192852341059196029594312019547621856632839064902709771848192180213046175440291775511978927216415509656961239218321810831254310728111531822012534597989410737562236182404277314911275070251053028858199866360559780181271498862875786041533491628526241948168779336267878515978732042348417348151477791051660137747581607641122760745253493711930409609551648340613537488313424008297423093021610056662260018890196109396018315059412008553792515957047588101817783295600600914259021043567922855627485916424205916575243481741699361253042852578528761436595678325501541335715090854229427657880901941204684619007548557004487498258744862801199861779486954630855641602585039758791345973645606223742656)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [98373176083197316252399900694869369345,649568792881701719626309274715883866740324554121208366,309519249212351205114012228,54081225651151049287256100106120328054320474808958,4089547767405503157,7552581058787634523385695351768792995781231089951194407722,67601052438653263641544310319124277453642523403188,443033400534376407050904203812745462059322329984328689,4512109905709666573923627490888039910599027964717038494715,10176728314334629742816790312208592656186654065477922644991]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 9948576642549444992773171718774514322051833386788134590599166573688650059140770043292412676659416293584273425580112978584472263594233399358614245183200477294531756014142689888344627878912302319810145100975347438225510098910913123357180938171520126414876956814951611154024262231574650131390683161595604146188424755511390443141238172476336609776518294588418800948471501598631361902074138139442176775970121206135185604521552723941326897312761013494712890970248234878540546943487124039980380051157871407953375960463779919274558734685338048252765619034368940970876674667653171990294825088327535409823712690997834192885273999571042590168215444047737012618822871888186117021433687630335235670855295223336513904482350789301308002395070965467801859828756895182462057412203929786804446252688567242352759666684205108772525911985546668239432509364483073547181323679692005948872843861122656760037259641504823988667321264250964550132546908088082749843823275335032982435297206711034390029844060729605095193410484286973299042346691063985247281846883176630763076836893458429091532872222792391656883608095321065398543813578311852080579769643518946218221384104268542026579490896204511737625077271985019160269198375373536995707935069855705688824853965574767778467745262747728596344253215088890355859321514676394476486160567894732258396848758016799794997282560603150102180828010249649131499902045338220810899251327845653269480432462451404227528484994927591686402474468076481134602738570369727759293780149675484535075617795399229357896665646806100322735517420014135052912761507706754434285794738940897806724859331328031652247724538332690830568534525571932702991280460084340927982345052783646585376775993248470831775815593426630295461358321455068783141657231986914832438269707677761556297176430340633935755970796836240814150387065797636508351193276353346120003809619896583090604319113537575918763444946652398958378432025697990016019424428124981892301026731126143959977732051755213916892957650789267599664794852148538279192719754479752329891868839144883202209264173938809999810795856626950792036723201559159699290250087321572056056535321572933267564239437987831317468527660211418063838975994896292026921346712823558169177040893435113539773668150401034191816403099149132539832521010834844032424670541399517509889864121579716603821772682963229605507646592196665251843443013610288931447437422862467428248415544107395483365467534906636501091376300345278943975198927932097195507949134764383600659707533309579366533483364443209868990239557496946875647533524454972092153582927419145139629076267807919639049381021705112003173274326275371995847706140070804956682520872371009067414480494002850830317383577766202824924621588965306039349755872397968047476899532362161577312100733149146841026440422124572550102973596740401951008003047884871271584)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [7577100987441310339157840659227974013285803250097404699656,4512109905709666568479109620153024495185034245808747111539,6601712099003674623886805996187794555643290930,490931559159228958720889728179872533353128107115996471,404841732329850875444096488028747101692694238945431638239639168319,17038575204738384730593640109718324430634935621,6601712115619024571198254407485382809147598171,86602893115808471060345762562491561515478200280413,957863794311444066956056864382951624622500811434288479,236611995357473429665434152799663449440,25962752021863695295035905062266211,588079048767788022122385842673391271830909,222563543832123883429083384204053962038181769599953961059602246460707456345471,709431899946650261964292080110050185547138133318886833,6601712112960568579628422661677768688586909114,401543489934068892480156480655837453032314325599814915377433863613,295012731132145826366580159,3629332611063091188939112061904458475212285758676770153978,411413906003674207874066946024369746658113927812304664436755326463]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2255571788944196902037481843535434862576062240367847819703232748320799027476273581858944704799688852369931797335542668822498415214651306311404704835809096362511356616023011007366898292868196584675689075835711536056795547921398555660945189827106195538878330075689607111434012409798206374847514265397240792226033787853593797035914988434620738560237378389845373163233142605504210044494759363528330187496660818781856587627715000235385208226239794040192044376281410969427565687351469680019675696917283723961226982437136259607458218978162034199305033739186816470894204917468796004148380980395749297815123480484563356047424097323093859603170810751158056297564544132222030539052212144929346451200100658150691003940347605581227057578126614457701584030787140736704948125061469556417696002899936879269617658338203740254830284466960393478000271684260056927054602761167527054063526089632799217276924074810557280272466292534254169793172829228715257349939666135798333801134746910707979532770203761706815975989324889513467437368025273604032397709472129776864516431687303462849913432444294031473466555755575187582831292112855686707321973867576811351950729117105200768914627850921658046817939509190040389995903626796737587108211613914403413370553147057146015571684475968283195227673669833328022934980787186642379160162451075864312773968584894910075273395119713083181884251129203437879182948720254274534009747270366286896287783490703477219623453226909403266879418926077879095555951815106471018476511956380570396275027675858151901667438164375238975659488512395276388836653226774770126824539082664123014115272436424048830605408105952283229482229737030497545668281810761888680280082602835968831273143262576423045895161196138597967547236736583846009523969090343742491110519183397424733505850512244705751858980685958460916783627593249091484252513832378499584991352710937367237219709259150274782918269772408201187818844720398110713527283607321385237763554362222233138338785379507072280603344999644524268556553939520675148530127837018500832520632479757051063555234678040407482985503394267140663034565257005218909735310764499239290849013048219778213344207356680105243914189234084323334140624626790449806349389478884581447102461112575789764524443413722324584403565995841929747176724607065537127532449354469514527124795405895450613495720419613602729240086932212791863385610680207390150912530870060550013542274572406008598143953928874817438638010258170818454580159042135409510971129756031509702512083141138482894654511407094434328952774203331882338495691512835780694205456944265884804211108159895418491936764905341820498977485307865938346126120751724826033141768718454425026597189340340854711033557400950579764492998353475933465190989342363899553458989433821249764888954376078568613393754707830111066579343806565970907284615409513967317570398738745871308806701149009129692691197132)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3629329610599962096091576797257492100391679508093042878032,33507749037381269130146993613137628,16345060994789134376158011858357896145100339090875362298618044602517481182,805873058473552412321365553371937776789312,114734480242589504261616326865060226612459866089281,2535598632220308216141518104386,2436561009454086264556117321539,243560388606639792039377530620061667664896752168791528224859285317,2282714418221973107015398970292279806074364390069655172650028426183137639848142668,506859800345432523030697558035919285224893862462680888455300310862,14005673857735704934843368674656440213966874447,157523903352126603102205401011876390760,4040771699136195632191769470881,9318015922230603269328027042992077488618950923791664867237,5689066481094535336448396633710412333512671649071859951575,60265988325836499273035051104944811623987359322092478284097498,390014311553346756002122983684577638606353270765940624536086964190,47409503174618422899938899369866136706309532380487220896655328,124345623701883495684548385558428866978483794349628010333290332553430077171155822967711720,66719024503373922141644131966702723975390084252494643109276685483930355946846185735607684684722399231]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 42341052857186229411793965489952147084235614965315724149165787876984986706260474558683557639603562633531583902774096969903586097157483517716189985478674756082443839413031202301684087927344839332560169556252609632528022596705570031455967087643961566753370932093109684569953608357701530589953933216497445963119778238473833581520796160734475190370403518310556142972541819856464430124784912378339478846788861529134978178429513800347925810323686210061024081264211118947801772497033157420877215431347818480877867108139142047531445707061727470075742606806094546361664421472473876474742509563464323046408593282064449236335994154641607642296673771030239449283210468219268089307565196647177375615482279929621358603699160982530702471334778547490577895102642063411873866133191469600049798887082169550562481266276816082399336318261876935373713063744456089483589094276295795401231497974452149515968350996636065854841873592883521552357381766037290260575265568076473305172824768440150197675701941763973150308126403234628682347524690291433633955294266686272535807454116585996161375824368862812350977232873561579944471023464385139407776416635139422736039141656416357779993523227375287286486716712439690207725429421222859841850179565025026487550383841231620424636402802624732200722593560688195641766359934032033709843842010468305614998755174892369171523660021517814570514535522604726131085891834698856260687043524438102007517547590674139398514692316759422365386117962789732345102748508020659863449392387087072078293435591060895952462865293024440116355519115872923619748924194042020150975991261569022301983938345026556149455491321963554619719972956618523338956799177679560869427250784203815431634247100345005736071657767900081333167584900034088090290722725953426862086499082240763856676713225693820114743414711312635782841661605515559455277378181729424961676184304422463353739753471833325721092848035157094663476273901769060838322611599022101192166714795760023829184163881098460204644615758301962418209082649988132775145028079135150423642076371066982325517005348710397794161066344162681903260831742937541362764307141986517917141858014358791044640338019718087186996793751400140311260706495968256306113979475444224349945323646367019940594358502936977051224144700714766639608731674417868120899723160002288724531735434905298502394460764386074552513621598144820904621293147453285061751357370746631608645323967555932855245088787994710329312413457919374240763631220569360111116730071824418517999446878930266811705768220696894301034043662501823635578435815827907247591852274832459543659097352263413940489655749517319664261102525675572704941913987597230746641537710909709195386774975477907270814758037053724433697546676680757470966929391880763189511333256634676440514553652663708401657683034716206787938485780652980019678186589255882145935912416916)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3370398174925292509813340132848962429960413568012662240725250759125044,54081225645723812516598171693635084381111637174523,19960307789447874679248118713346311,163513866785838443879087453466461399306,309521022117658816412477707,1236264515272755527728561633610073194931435230557825335,51629039616945580501210182107917073041292778728304695552436552,295012139304887271432153445,49016220629321862102496402219998020617211610023776354246257028,694466123180501612755655737761512667092443485541689757,2416724942207871853121468295594,443033400489769468147638960364079228771621182894959042,766339125169326309967929612457602724077315084644182471,4090308651047897095818109217227,44396690501062046967060711913552986482388497386702782665255372,3181635758907802874851958195756370153675385257074611979237282280303055,1029098958465340392673394262027950882384337,47610566745231778904769590174245066232755380089944848055855574,1361286335492492625133608572733056108620251,2416686261895963800684104804828,413070660010172316154565484721114960506622509006679067923953510885,124345623701869019353746372221545756274012976772293761179297642462736509645715164602755583]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2036722567248266632357226672025833631805291276962119057954777465337160278643158862285671830384704459562449885350652077070539398431919717423507875628714807231202013386346121713204626360236181605326285460725553653539177389334841949260705852032326779803681245301402187843422555969439145510326832945509841010496971819077458088191848640356633686924062078385026804191610749040268198751769431661886369412587231139891835425877771790949760593240882643388569760177359739775891765239997493513640229484093224385587033344549769112475881918906403050280867536745816608441637718416148182197320940147041344006007006596961037679308242657218814580596278064566346221793176319046961640856128857587225852041199381838311738498625144401257204865393159492745985626176891546807836385035220970148320720330212076820023766368180887395122227130479996896910782044130994243204628814856973381365521596368334508342307136591932768793527145994074248835706309086646210176915015428609929279685048623556860208966392180243449398373476826067633633842262316379363684556270192432287026653178490186606049397885351152574153978763704661193176854153296121702680820304514057705880962029763204200043495726300123805503259646057490221052568821680802339530577053801683865850970218683047779852220918514092973394356891782046286827876337063416148702171141092440403771530143542573829789482562547220589632195328462225399165863237665388372879715793028537165965860726696673258069308709577373641208098813496779187186174222354629947809225210387761294210812725290248140024267844328103067948730730204276004782266147136627632116464513540697399037630333576912286005997047976441724047503605462935989169266462350586190516415180486272043313128281738270960828539362787793936508018452890224444383958369156687056744099135247105446451360567930446189519495529757565621198597932800474435999351669428280786591405011913072987107550857657349864856886290775342132055439085830565421983219288548028972665651695081450479740218229971229671101875991281656423332796072333166953397695306432337645653049990439936163887107996789226282619602319687426963735814264797131168605693491896246137571341109818884783261506275569871371265560316618776664662287524732444350790546171734922351607632426968276885425717018633066448450933786653403815557860263982585869807521308428922741330380818898639969214959698804982271346182386057094263640897450394597118822915543165993940535566410940850773307905065513264270059199412235923169507675785715008187165983995849851922387945059609000907818402201342754464404012128105339002768579556586141955964795416481266690971172021438954780499665303178170930225429591152440773136143836109951498894879242499889627934011044861474390175500864857844267873700213069729481738907263058507278094421942612715942340710313785278755806395382203998515495103818003625478846507473314396590764258964751198910502245841353)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6601712114956520023161753421486571650921982698,262354613280066509267200800,29731492749832131041617705272333223033680017335620320795487096,706438744593516369461580323938930194234545306321480658,585847233659496933342605393060090468107825989978156320855967067099,177062615121276284396931695784674063694445241831117175850070116377401244708939360855813119]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1049407807286548400572461300582986563202748867869687063599159097041019029527259576667875263844191890451772137848468961619671084373306762746846499039932879351202060691995350120119309960519270306088384167246692667260490480901611792370896194320270742851073449061449534550977406423893201279503905860084943373487783777367934632083303315578071275516334087447889061708691384015740992330738025952875455123847693730363188672742582045942950088101258070039173176127771226805269629172776477104872189322828113142516380343222276127560712646449900127487424904216155763136123249093199464326986699383463630050407987412340624869312826550032733239328393927860222884938702910134839917804421606218400837150613778697930760355337963352145359172272607631328275041000073626869576695987119243478815954327374602055787518297096586145974751658849319823678330986344236661573466321004315531833910936599566775434605844620989356441456065154461571838318648482607317211698340702873051738837981202389719835303584106283330490418206752426321451564870635755441651961774592091224987558957660278831547065462885893922341907368960594659290944685032789620736041617728830505704489759633504012450264430534156641646443788404452193343459731471139993154298529758857758260239046325287815361173926509988612489972365806736798117148233882578085623001852551245201688374166125008429409914465378057826654023618740398689280304597254684461034348851152446937463229665844665695148345877499515603511084054887056598806747064376127425934434202274183592577746110456301634737217770285870302465960071735445066982265734312523148526464903969086171276956419880810651459076304417943865880239520386843550467101247973222505149606774766826535100936878384435453008117915941947596312325483592979375389659683920928232307235753102270623455976803249859621957726632190622539583084878200714439334883034887151310178816161747349837747173482551071426014247389738627654736878844303653943989298160561921347270273442699604047683844256408615879706580265819422019332912557905270889860903217227645593741358587596790738819693218388126946313191152281297005951989998997408267630990429061851802913506925467569738106231522958553274875769468119133377640532645495671665600497534027115136352337776942496420525742953388440268865513707053990857307210110110864305779594338346358379451293185151892540484149954166764653208212372227138876681333339198879363713762805603464348502286125778918669822332700600549086571354432676612680834101817642761961601780673227713381295244342663487583467627622355716939068072878951655205237751971299563395250437752206764592147891119341116369475799416142828936578079333077648451415647007402636996128889385763259814491810990879599154303116282817895908572725578341015623360481457611588739578506228921391960963411031785447180665743529985751216053195910982067905254)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [54081225645723812029741111834554910282742189976677,6032453254477141732359091624094460967610142649730359651702,77103905656923706592079835640368360826,3629329610599962096091576797257492099948885592729975713213,243560388606597881652737766310380236425004780086691738802644250051,15178923964678446344992522940601700040658736241234273907718478132832851474839818399182,706438744593516369461580323938930194234494728517873146,26505901054486465227027258610048149001704052409971689969903043381564468735]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 35153530379132643014694992754833388647439003522740014262289039551764624368130399940067652559325399782146671177530947394894213751700348494350678505229365646136353234550502386458473205359987719080606564059564393052483864790655781254218325968416111335851952645813293972299072487470076382521031542986923731774425617440753732513251525533223307997039289554503029708565507893530817033363931481920600836407127141770032432178180104390709924984297882313452702143742420897953002506249368778042846831790292935956866973320497483155389195962996397358615934002827244983498955989707916932597545103383073935924070010286894672247883805972368837019617605879496358835119316481419873937116975338469797405344133310511554005174825135985230783411610646627285841512529975319828325978176705883223661573683552844213091837439508704691542320824000539968022889908361381008032980128211181197443948546152364284738264066033720579393685690413589264398079634314182268648369466761569477110936592254703668473226556296497879892993797604014911917597089820973054421421459731022908196626418341284563623735576748566093822485007684271017911694586835569565983272599615964606707893562684700885580441307005314531759204938320209546661862959846285047218108806427421220917393080728346359822314735747383023576417464177026130016869988063359930042015737890387666500285554007426622734085910112307878597079705594674081913735502812038844991417413448400395543245419995713759337557557411018160581189039315022227354021306092243421766686114666943836756306490041608624840887605199336197576153585819841149879572118025058686930150129212219389575487719050681372474569177563184150180046020877154947970401344323896439440509143885415777152503292678973567681381085559703322127249303757440284987197385689485584333506701313282627979485799961082518812863971835439829163278263134030988485052534084680193618505578973616027002122468020676622848659720805475589863777742787080559448011208040694433251864674039330688629067436644430336369513899173030136948599260630063759562137655412303298641276139951300766253357749183783514917699573256436253947474700864098917639615347598447859949666177864784012916339873185750525060055302099457676910585669279800746549130061988960957701763318979324424545570544112987422550743619546815763316448965375925572756236616074459742281636983371049823691971828030224943834298585332316036001604726827480762668093212957047217133711706297591410951179790391836442228413258458914094082252897874462887381551158229884569839739320546805041565852529906963758451897003837864947800700562099183280808114055785183101279867898547051735885312815080274381501426164661244162677424148120425022245839717655742922819497434051204594845109052426095750807548713261352296948034752909933493992737653746007170966186048834963574257536050854722752061305)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2436561009452933263878620212846,805873060907778323139862478208807331622779,18421221407046877717176781609214043898980003713,54081225651151049287483884700716772849521517326216,16993973714341323484310568673173027707622977418,6601712112295954581735964725225891546725805982,13782666405752913751929428636166625204940763043,54081225623928459933808807623646822269378569891750,766301851658568357639107312479257924294524957637930920,112907603195927869455805851581740366692016725094327,7577100987441488745119428904203199151644932513937774014411,89523576998630099694557431968597578859871103545307,27168104729696044272880283724805778786996185082321038665152833402612510695,231611125103329448102210919875429118320078361717610422568628862631046682701823]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 59404775947709714618293015830690533108152026079773819685855748246415178170539354231056569112044683414219440513431612304061733084778823828344283537489306814321384267633886498476498241400593605487647744777114715829515597507394767960649835076475604610232929246362530324925000307633440145682589115978042735820244745360345336070926671355320200726276294338063860230249229185565522326028974700091538889965413901144745739373477129345762234032662021345233677557799937767062830183221104564235123139949294158133494747868361576922753617567437858273133696461855645180309783699355997496971214086306333859397013982924759742880727253390755370493481690201492687515892102848213188796761539560529213790358413414359998435948711987007681023894565549605509617673240753292442073611556853803383793785746511436382619751640679986517169715713111654846683925961222814938164112780645999226702698727994789458389701662506318164282481942566631838041048227393622141869275051484838374244348773512530656318250769136598418942036751865436746591736441327787113050610723110307519726870157479190099974945974055000535411133470994429382700176050664898998106934472154081598531738598755616389780990127824007641689360784852997975483727811249911686174125997394769229709815425413206088140589737391919293536031456845779592654356236690544292425232198857269816450655343867063725573761079490599415237363661218309279411336021509543408533009416026493201882240381890210328040755987553835547123308665980034751648217542707510237291009826148660659615638897730904784786598696175115371958426862995403592464661824504168666507344747279436434745476793658772820612636937675208062145151569015806452616099046484194783034615581064717576859950504144212992049143002586775505679806385962084679060791467762742516301846513402208156598949198911272141979435716431942262638012354206862697012490947614271279320802368083262312883602344880688681564725271093243476362975899333119974721453254489604961550972641330421997707401512133706553458592057021242931952927819116440114589236355597261925318762002460116207854561850682934367459332988907932676048151905973911715984491836912045149669772612236711712412787202078547256672763225968036196739022827112068660781591010746862093939136211385082354047502318638489512081366618313713569620366224944680554176351060784133210617124328798864240165365426253475129701120338938959005939738290472571988657509980661352701782067212922683456927404871044852881693067756952686607594699477687186804227217280886292922845637221222654244807077509040974287357352113359554905739785716611830592111520148873252669191736350026828992591794278724991949234906920625414278065208780096625730848207293726092532246675254894565261525371552963202318924035362562772153583635309372234874822041841802240845697324147668499614311691613744633929305307465529766416605692283175447944135851335199347570131384)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [6601712115619024571198254702705371970817421368,6601712095015341361736625727851280512746188858,805873058473552412321365157030981043810363,805873060988650460351349451013833177886780,957863794311444066956056864384161140936064391709651007,7846820202999349796504017833035048066548527731659693289536,3629329617177477776534994761245316974536655471509127491650,75529717409788258837321324032964316868031814952650754730422340,138849257258551396821907983441877873133498672279621,7846871093947908077043326591422818694253718064257639051335,6601712112960568579628422661641715702043406410,3629329615714905572744863718157593208283860394929199804493,98373176340698519076942871880165945521,98373176083197319351452905078074044707,243560388606630803803638748969306725414698114218593259729957351717,29731492749832862773712732884178968747492796107521529819885864,443033400400424924570018243128481058768197341353537838,98373176380312600334075040676937920980,98373176310987958134093745282586964438,98373338669299990490287558852527190488,138849257258539433769945919199021756915140984238556,3629329617177611526561007237634010825190184700013525627391]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 6365418477982228498252479085432156940540831361581563955593750760508094794355640591956701227692694423857710494953205880760049942600172205500165516197959604614713755921032087055181390753311457627623831476477811294270727120242732216307783454479406927018603932418866679440822831109573287908873730085677554934895599831181171370223471141237460838378715783186936780038780424924515188933347971987545902043264063991384164746008598165374303709876400714441706936642305109529070913924814003111740405631732219944436082106832687969168640669626825758443553841624217120644835090115253409796512202764050440131625779104976973987347276109788981928966014347753887148329253039930056216124946513647114955823368441786566158965882868006699611824704228158687843279119246223761046782343647349788362020392830909326791006731951221854418782371619541844133807038100861429551014907103679695237337439940583103282571271706303293659941812309376691582930066303762594920301336857292556933473603579928341150825063246913646342921734975519600454661372626259286102906988065165683016742680526174158034907341370487903501918570904068878709598645231925998429231661140284622211617759084580446631014942005386751061167056100562918054852186506771162910090597881247492772816322834749207181621654431745972212539596491733564649044003310445098821867369855746034831107010588722363430479787457325520633764705933047631821656728291856561422662247060650049424241746385852939700147866652276873298752757896635357906764069552679773066993259619718173713979027446845368191947749726538303426954834037830390394804399515088237264106509580867516741280380835448286694606739173230284748829603853070904353255658343174685736883213560338707287438243709300486193731283817469449605930352515967058519267988163188694465144833960492840498931229757807730602349043431882538797447049689700428254365112485877147447374917075698224860041128454301798487918357983472192227864592180850526237608468884815761584379798158240223080480312173857207259110860151554203558669002009471256750600463007948367662389864976460650288800569274466257436867292136693085818348931505379306449546239279853366638558366031632832292077678818354517112933489933905521997902801737798472955530246572659808088120205492665734715821553480796512452258877502585887837342307956154647617328888274492252076415330506744804053859088535471989266653621231687393718340203991429568517956531895951944705998050224093731531857239392289923922745129090246186335352001299556117188266979327352438758512874120363735403652171946905756689456446773953626735162385532408808625437811986093969827289519963533014601970953085324395873925228890948896076861671595291857861061506870511408544989482266456934484204281636202613385211102218010688201326246888442131296681248695075663514405508021765973652601387187129386331181508071872094705525902430751376805876794635974214145464413824799082843980523125686620131913198316136614262872010607570020024698283627708022824990947728584492619655400827199617286017757974923051856)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [12008444346093422358056382879429342]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 223 s49 29184 (Replay.Compact.unpack 223 29184 959604858395328331651122303870656389940134485075204128563943995068801803386796371939598324223483125344169141635520211697776891011711938448077485971092686792634708970225752124686499417581972269726141159735889764389246330559029524714349104054137691160061169115461590539327635896520568267268927539537415616533335189574210004171503229125460675549394473042091807603047421230699103697990301871607223790331000431391760478776739118062182363646837202564865456564606509691391993665787431510621453679112467187718821989418289240510424806985791031703255075385865126105870100968663858194341804190978102402683245059878176456793494690592795074157340725340839712344426478270483058882204335938064659157285566628851802674630462452012506604499513027729892058408403381059426338186404787316122060069984341001969242438298768216391535137538998487686996536616983996962081312225426952436878743868207857032893632334586705292145399990395750575200964066380867403697664400628631834062901896287110408196074938143719521757065880762740656618541076333121535799904760649246422315884094107377235641859929114023522407048706801340154265109121977875087266875004302410785450832598775137063430960862020815287971712866697087552780391631005027861909254584764517190869967365195601)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356812093317673450618215110259244937888399360 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29406
  rw [show get s50 29406 = 356812093317673450618215110259244937888399360 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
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
  have bit3 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have choices : ∀ i : Nat, (356812093317673450618215110259244937888399360 : Nat).testBit i → i=29 ∨ i=30 ∨ i=59 ∨ i=62 ∨ i=86 ∨ i=94 ∨ i=127 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356812093317673450618215110259244937888399360 : Nat) < 2^k := lt_of_lt_of_le (show (356812093317673450618215110259244937888399360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356812093317673450618215110259244937888399360 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=59 ∨ i.val=62 ∨ i.val=86 ∨ i.val=94 ∨ i.val=127 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
