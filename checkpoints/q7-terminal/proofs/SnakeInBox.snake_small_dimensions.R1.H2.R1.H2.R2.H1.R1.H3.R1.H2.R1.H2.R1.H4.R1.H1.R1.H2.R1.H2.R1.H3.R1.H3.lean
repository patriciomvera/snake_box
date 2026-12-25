import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
def a0 : List Nat := [39464374273,52349276162,43759800323,52349734916,234555518615963271040208901,310099059052551,362875617185800,433244361363465,433245435105290,433251877556235,46981419020,249064399554955874580762637,59379265671182,59379802542095,182526178594832,340889143185425,393665701318674,68176969437203,208915531665428,138546787356693,208915531534358,208924121731095,354085430464536,354085430333465,420056665133082,490425409310747,349686310080540,420056128131101,420056128000030,490424872177695,490433462374432,94567933251617,94568470122530,367281180872739,376077273894948,393669459939365,499222576205862,376077810765863,389274097913896,420060960624681,525614076891178,384874977660971,420060423622700,525613539889197,420060423491630,525613539758127,525617834987568,182537454456881,437658516033586,446454609055795,464046795100212,446455145926709,464047331971126,499231704059959,499232777801784,55035859002,60404699195,64699666492,60404568125,64699535422,64700321855,213330760208449,494840100851778,494840100720707,565209381965892,494840098885701,494839563849798,565209381900359,494839562014792,565209381769289,494838488272970,565209379934283,248519427788876,283704336617549,530028768432206,530028768301135,565213677457488,530028766466129,530028231430226,565213677391955,530028229595220,565213677260885,530027155853398,565213675425879,31947657304,33021399129,31408623706,33021464667,31947067484,31946543197,31945494622,26577834079,26576785504,22281818209,3664450022650534889795930886242,66311589987,67385331812,65774129253,65773604966,65772556391,67385397352,66311000169,66310475882,66309427307,67384741996,67384217709,67383169134,60941766767,60940718192,56645750897,302267762492004626020765810,274910391472243,266113224183924,266113223659637,266113222611062,274909317206135,274909316681848,274909315633273,257312835670138,257312834621563,257308539654268,556419732115581,547622564827262,547622564302975,547622563254400,556418657849473,556418657325186,556418656276611,538822176313476,538822175264901,538817880297606,279308438048903,266113761120392,266113759547529,279307900653706,279307899080843,261711418069132,560817778692237,547623101763726,547623101239439,547623100190864,560817241297041,560817240772754,560817239724179,543220759761044,543220758712469,543216463745174,279309511921815,274910928015512,274910927491225,274910926442650,279308974526619,279308974002332,279308972953757,270508586012830,270508584964255,270504289996960,560818852565153,556420268658850,556420268134563,560818315169956,560818314645669,552017926656166,3723878398533908730531425292455,3723878398533908728332402036904,35421874411419402932396,295012731618624758158037167,19798008903380193011783305884504242,24989077518643758166367118157287603,19798008894916531484673210390745268,20690098151841286565428974116343989,2525695103050705262469591109820,2436495720376259463441191571645,33797930334414243958977,212695059805520153130821520931770077383,20528215268028465947680331072147663,295009779833293012843761873,20528215258356764188438848204869845,560802207338715,20852842766455126495980016861745381,27747218134252147839207,268413411801764570440962281,406217524098393871046938861,3723878398533872701722326700270,1377629194268783700511600540070574193873145,1339507599233503450331789311464524487627014,227305210955804590183977223,295005647204103766481146121,15741011936721846200185857597640973,4988175982062157408704630582631000396238168189358309815576285823013154,3098711854958350627,3525793483072124966550763606308,2476175090564401213044498731303,3525793483219698919154666082601,25477212356275247885551916492427567,3819169040028045616,305890850151293329282339121,37339525026180752970043,3525793483072124966552911384892,309521760167618547120083263,309522350535486500937535810,309522645683402679970107715,309521760167585557207355717,3060335283479269315645158265159,38075268793209763008841,3495149591802810699,3603213990211227981,3603249174583316815,3098819629112496465,3675280381415919955,3675315565788008789,46712951129,26861305980577678692698,31583672463447323906395,31584104822205691007324,27451601799733551108445,33059466045735098388830,33060024498686499098975,355439244338615427194229088,26861594246142497984865,33945143970446965805410,33945288098829181194595,27451890065298370400612,34535655966782998516069,35420937552734740287846,35421207775309989286247,35421207775309989155176,120960507810153,129756600832362,129757137703275,129756063437164,129756062912877,402469848453486,398071264547183,398071264022896,402469311058289,402469310534002,411265403556211,3855521139105272181,4143751515256983927,160547758838136,442057099481465,477242008506746,512426380595579,442057097515388,477242008441213,512426380530046,442056560644479,512430675628416,477242006475137,512426378563970,3927587530309964164,4215817906461675910,204529834561927,450854266245512,486039175401865,521223547490698,450854264410507,486039175205260,521223547294093,450852653797774,521227842523535,486039173370256,49586865893890972717458,4323948278252310932,200133935993237,200133398598038,200133397025175,472847183614360,481643276636569,468448599708058,468448598135195,481643813507484,472846646219165,472846644646302,481642739241375,481642737668512,33060583070399651058081,37487819673484642947490,226526510551459,235322603573668,235323140444581,235322065654182,508035851194791,516831944217000,503637266764201,503637265715626,516832481087915,508035313275308,508035312226733,516831406297518,516831405248943,37488107939049464074672,35422054577399292957105,37488107939049462239666,37488107939048388497843,110337102260,4630248007552471478,37930991539330003734968,102284038586,10385831804612796554405292660101568,37783417923231691837890,295009779797257621170950596,37783417958417406104006,20852733812014747527075602329407947,252568005337581484426898824344882745809,424462765494739,20771653708129330985201923576828374,20771653708129330931158728048382424,20771693327047029373729149726495195,2505892907717904720897030984158,110875611615,295005647204108173386060256,3296984612469412321,3297017597818245603,227304030166014491901694436,4558164018255499750,204721639496670498505683745761158369771,696978715322273213097510593123601095463407,1377609913728114161294613526773420278813174,4268572015819476077876124324344,3060342537476944929574579081721,15879529990613154025091476361712855299109491199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 70270902603233367216641805379740050309678072775972788940402863848771350836924161340281218516078366831423960058987882295435561868988147490478715691148451455882919875328337715623320045876629637516152607993770134788700868660663844651605299994492526032250466640592615237898533821850712146125128719660125157520170240415585444760102228840046546673741215687704190860204922841713841171507301169317916787118856068635317822690823603294293595416818441155621243331631011656497829095341751413749396110069125153682063714242260480183249279186461420555139282965683058406244507039730633144249041264495432998471561502776625283863297221855483851520420100816850452275994543440949913430343556127007068797394818700399333201464991640713856787249088950770566809015661853132246025169468936993314200881734684317786262645843961677066642170674101667621707183117316581688239444783405339457825172955494581512694517573112273781817013022570082580689620213951422001749621487034015417269917190342820553544230601469532492998650676542289142697743737695819768640067520445862994131769671212083955899695897426859343303212807218431486266861126525089497014650448467048881048413210365952162717542792287731307708925611794031047705335279378153249184940238908748086143676486742705035535148389856210992520091613365805390974760902896697494191839249580443698502599766435626279633746010362409580767697523866414308269693143812714760855977603705110007395165700923215524327840902236331654884463214345271973182957348172924797786773473543779985360008980601713580551533018773063264278329211106183766795985346364049902587960669727684607398251301064470195478878681662359529407955907115741286985086385009680713936635332480878978420954494876507306688245123252801441529529054549238927638784193635498311476721373594881361050383710566575107249211281953881843194497415346657923672295144279888306846765030645137973633028280328012453136334557428992592162893025462333987846143340166893259934300076645102288625700503390415765173430992948342958238086042976868445173738408993436924458557632526057662497840940961719593420156309994638154481365787414043964814877065169943405533983869487949859922041245680976419704344929602883069080328066018237757352730158150428303909675602843627129842082010708235316760091973101889921871993580919028618738978257410967255552892271978921892118777443153566073046853141473115584758561552653461867161838175142541303585998113640553753795300097981624827784132226979257645203346732036438539392014224344458604167085470234498300132083595753163587774371228549768245045498052230457314655933609773535704211844325530386683439283055331731023402375940065902332710316986545731080065382429326413302889088221316921438177786196234441114178348156989224940216506844139386514939792032225374795466074010545747701296317829373490493640586714629027325189279568697370301221433671116438477415984466407340582482882402273948729362476711548716660134687820230395531381402802057618609837974818049914494955209391699992184688446108450178388043318569593758035543930795210479047326823318079230083995267620649692958187537537679362288409409539461506792046694906173281528611090565889994319068387541468102674245511398017468735111687414235029900415371613357658053584725778790182760615777906486277158515801685037504140976759750613394862841543900471649853445997330069528677228034340244989232700202239014355104306202621516581839942386824020816118700138051987859567859732296179655903875658895119391738999849629090859528869187082525531895068632247177693203201407429347224809988560382577844377152539422011776921137032890160871681163449272837021780450239419470293202606522006089946899735375913734700225894074671248433501948870928880565811075718292014960182908868924621963090537840539324841865991367719782600986926597242047123341740143870360419320010594544650486794055413885025528576875916940892716479115074677347672960252737386095126656698674149817505860738740059086448310158973647604649112373010305992511330010679706999848963661970678167657209418258540109230510396026678334648811807014042308805170186011495637794665087349696032526256313165311572443138)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [19798008903380192885403207074452032,137392037979602913309452565247773716846504810680902,24989701502079217574279316853363274,1377627865365445133047878256378329244537425,33059466041336783442514,376077810602601,297428516934245598341304938,305890847827435921559163499,302266581756268718383764076,2436547708761781862111352918638,2476177510334501907366596383344,51629088962147487491163940665389892154043954415022689385091795,111413072596,696978715322273232442685178464663237694167,696978715322273232442242402471338898133721,95841587931,658863766345693713197981289656494737461983,29370137468563741377268976310457056,305895130336658291125097185,389271950136034,3188915816285049571,2535598624693243963167122985704,297430878387738208871060251,91546620701,3410844678551382029869903477192746286126245732247289189800370129245096,658863766345753137946644446753577419543465,164844231745512195350458477219698381740,225989287270827243716491022666669102002,257530865491579326502671283,3410844678551382029869903477192743627670254162415543382186249568556012,125837836318838559159706421847187601352428677022028846824510912845012593405017765173957631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10186391933647979257277699001299548592732424073746635861234908230726818321121549512020346959112122453558307765133234243547224178311326121062538951711970758673393384085550505265183594370505860893005644501379274458569678542267445415568141295269190748162346390655744698510389837444262054614175225016053349483385131224938665169040655188890296558376452976261327806006257702073616203923789032714048702085607409802484337719900867885125184714464570379519620686437128429587955093469954167763881127689627833471826693705599456704836651034646365470694273387008861455243816513879344393496729821932749106205842867157675088539811996920611006363907862421668208528643211591333373650967031142082214493426445916715503530447037127523828805744193494824759084478141834617826538262338063288529635174009059373830367903835803861935801951189639876005717175498939464201403888397777739068322767516896879762321999031798784545080935645953578068093604412705036219445460547866081355998756622423983785264608273121257616946694250727633818891298717666518234784430834083127508217835814284251755492509104984018375593355642219458799855143273986501608389666364208646980860144844919796276303251243537454778473257718691255566389517155546583199119515250411645191944528202713969673906080465869402079087714264809129317094592143924206187046372525309824006510318792048793624595124244322869162684329296631407754504131348385733106833781584593970617446183966909108436907396193365147593467247516463969260725157006361932795689823731284299640331152572346009352926216437439816346868432812266050235348206053831287080359797992497203057847705776916802662789815616558182943081116120115253596412830350654953255867882766986971968717599284052553776500158513438062803568273613372498800024885496816201060278351883676358000981575874676842382442895574926039051686956854621171437641105561289089207438869461345705778047693200502403026430421708747113597628773789354482218072924353334881171838603865786383565828841433891861163886512943640448624277457260991481612997381490611197008263313400719237345762934720849834812444658338634413467770494114970758411748536874666592769477767778024253375019964038017090619158747988493514409145321142099220817836804973852001012171653879848979223024220178050844994585463075690273842024926108203016306593421611574170551131787961137335504842691216037886636291471702891770718058924247513922981014535041021869021979074181290661357180857380951039001128076882933857636232703743639870604433126595282968631012180352283098511366995788848165776494443250622550165688760728798948001908280258737324422110965717687707672820836730880915150988815394869880186453480941593154913077191144552598029892717216318432089640960677124481288495109863508688727088440410597668155423517752056514283519810036616079626742847449847604167379208796437172375436912848012077805784458677304820996281366397589268)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [50825546362264693787922013634916745364957100035846562846250052,33060546916242468639813,112483800154,631625222361400860412625312357990850499677,77102688583550947931347103852014474336,37044485240394988852334,3367337155682124784374502790262,11285489327549098226121667237345100418568328437,275159607235239617199951386381386388729,80427949320897683857131535528916292859,19959802650673595657284596691277057,309521168916921917546140947,20771693320994135089341700620686657,2535604669322342036312996517196,90473403726,37340479534194119316867,2773248033166826051060082414980,295012141214655439283819909,93547390017165154592294039056920676643208573130204,127330109599730532728271481900530650233484539936600808340783017235646119518610770323478015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8333549733482962042719150735121543580728700185686228922230449183442712967907575293432877204527757110476345213194698697631196857276766153099425796871698134272879841165208660918660989318235770121802957912540494082426827311602066396889352195729277346683052233849409062046845812835335326222713799155422037832565714631836820238724288194790059224218296055969319148673201625239777315859293551065404387501791031712116949889075861949309750458671400344295595503327133745458406522655353507070240349034278051284873530061845087950908571609428079113188313597164214883275669075725204030961235651699515001482439169418153754814724990145320677894183122649656202060935833980196926360427724524112889505330451022058527683660100664375533929448660699736264807291597468961055052809478117675220921992766857347822096004878628748652143177336411733251710420051060781752673555544476270833441513794925146510312224853428013022818493296344049469677977666562212542432099900149596008677708273369271743807109108728226123475353953942144680900705606890604906905171544288168589229465259388719110461351854552987659348858860423351352645934461073694395795633639911074032890107994089120529648230121387292878259830947886345540454791368843583007614920885076521337297974238000978409132652045698401301202987353729797975606141413615286151265470618567080157176589919862599639573950432209072838692612028361773419303530014041817918200730159575598459027246015849190271432508250151823736709090292107905533695180498003632974276910477936217049281103756058235877287931488313722083222185433804031765952056467252383247150699446116417634208349042074392117196664836910255267414263466432349902401554730465066090080703134721904215069778015265853749115166886061484482366449707609576754846615113099794276444365486023762650284663147467236095236834743547496897710063978312359918053826015199731753236531082945518865755450587661731474103041194582107433413502252125555528772085093146180305629433601455500242538570569288439617711687411762838478019144473188381825614159231175440915018981487362529458755313803063043490451362009532240726273205683634843710741885748752450765227892397377072223254217475553161782795805235934051266976482522840501070979558028493279653592329916642205004993677384786500444174138386000623923928064474865487145950250938991320212305702099343619713405042683779066243971064325752406939501208644967568370897693524986236933868992715534708917876460162442064727412587044591069290698330845149104043758781106271802683206170927986892676171504379368956468219976282631198729802411625680349188050549749522928115043288794429581314821797280216631803507843997220541994216765687798224332251769617027326479758474633586869281979156497988461714960948843627311843857592200753661324184852750623340184286035731250122399293296899355163306376298987789448)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419359132954730785155866514905617487100810764,3297006606999295502,28042366043830084113937,116242683410,30019174585553181907322048366581267,113023030890,95841326699,11285505692343544169766191274552645283064911472,240600571909508486167482597028780217971,4558164019866113653,110875743877,1125515575128868954213404265464267478295057048871409381,2297893583935381533662893151985,37044485240394989377310,295010370147111172987033388,4060590835221856577763650639755,11285227987367827169078080250016005436153436057,20528254882109575451477268050909085,110339331998,92448587672517905919009477351403592564639221585885,36159041524856930899935,3545613823508074340164679440353,6204272349857152076667454827543029884938171858296694020092,85080409585228759550182895928864970749,3585227905355520340315736446974,696978715322273232443127900230072485058559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 315971194934903768755377682751170208135013899475690290519247412787177034102453482355853585032532397255601303537187009356309291669996803859256591182476448837552967273335589418018073476639960093451510649353115854547828112406454942963426167715767003109295717099260465913503968803362436349989039720033022701705452474262541069422073945828931996629804862827871846332477528461263021698061989774378804696667804491020672736570953502329287476396688293532152200157100197350597865876457343611185868705771346556738042737733715437783279920199457687702289184693751063737798233237239067883988879289989987593272266016793024482473095819251515696216541005564083316351826608572429868068018842678852054239980619890377955843132360857539787124172017193930286268635786055985264427000091512761122816988636221277302559164449590050374210781573191629188167745635126553154408891772660445523983460566979443943555094716960648730925881902195215665445683535520768246882365244121670917237038476541024009598733676155011240932785902134059340890783646692195206050702982573795783077818971773735734801112538608869365819014218904308005937410600736922934905253324057817833644219676635473005103051924479433363477065890098500013363212333053118449232117556944561611870842445196274908186904139538062410550749608013262080082110011645920268951969612292724182908401699932244485116641162018460643929492881342254721067975755466198303130476373770972217303136770714102412386385188954495203108116140392165050841209194914231801042017639897950463593648734642536744457453065310249120352534656920758116806493047598395098785042133172788257274218709661053541361911168832715279049025826714549606570349129653469608385123300224554572754169343412972470896938791690631325621290468224174433635570162780812116895434839788059069705376166432469078995632779028341795894995876960629305028568700465633639287122535037620095485794369801972114463742910816692331604052648479232085406980283254420107679362518926431413830888352439466085525880840474373155882170322971920676206152101249422095733997559406359342881973990800820510918982343973229424297357879546521210081872087840845074927403203242711645995378895427718676432995451798544833024834557236106602991756045075268743139425416308535568029618015820144720841272885326348067494519734296383127126186058292873650542008462384433124623609696237966751756685941192629993787632813102191446526664842235620577161853051752204538476401859858130515412648419634875628257802836294661313475290608333821018702549956954813284260463798857375850151879460787462944500109856929476259563724903417000217713204797438995570591608046758173390916891031412547497731822301321285323488274476957219644155427322555484933689050953551549641592088928546354233453765147754627239425023478527270141474921188004710556980143020868584635222382670024816329764474903423227874360564532864631256)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [168166570904559894440344553648928626693,4161768112786184214,114096838679,1328621886399743802755765945558942977005692,285334240503047360043423869,2337458098200963729383291525247,3525891407391679324835229603968,1377591307051736689578759309656396038838490,372367600248352166950607069,3724005351684450394136693709027,3525793483219680904740856797413,3723878398533872699523302988007,2436545287220325404174139562216,34093060229596624230635,3909592909584472300,2416744296976998177241022372080,295011403236843491831716081,245917078204851666774735741612851566834,37340479921271341324532,111947716853,101210298614,28485087901599113353463,25475914821028758782506226741483768,208698694213905068794435156147077814521,3109834747177866667601219721468,664309614093431890942956027648264696371453,309522350427382521453517055,4090301396164705704361229621570,110874171715,84567300420,309521907308831910357997898,37783526084392492177740,302264220284744117965887821,110337497422,97452398928,111410911569,84567365970,3080142315842685162934636976467,420059349457237,35422054577399292467542,631635194086427659470177095390065867757913,560817235499354,3837530919917459804,93547390213187074178493496052519033956160487987551,1328619227943752234133832572466012485130604,2505894115906268958720464132462,20528145930087048698744510937176440,4125668937894861177,51428221643749351170868357289459555430621736723384889263298947,1377629854744080485779866969126009618176405,295012141268731628753131928,2505867516882050368063757490588,34388856743289251207582,110876400031,3179184782133857213496648735137,295011402660312362194180514,2505867516881996362251624389033,111411239338,766340220626406716984359595956673901238574109183351235,86178109892,696979375635865440794415236072799187311046,691534862308419887157918266444672762976712,4215499005671872970,51428221643750082144874143815959144197103939384102305905023461,1808422782816830736222081914068739987292230209219520399368543566623666246811195903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 919086964409555067279581779731671289754601999580450285779954967664203162067688179680017049385866008122549476389677507803809192282482779237117569602124426010501773862018288409860062109615359935534031296438431077801473531535669302364706812940375387657096006985366081056045902403639038916826080102427911531188175401870225585695026072771466575992362435303757492309978289432859752852815385953892603049413485841363119866501340283957701244391197412003264706853306094977986489904284256596008210847394211976909941015456515737584622643902725235434608152625622610671133792534377053904359914089068457367137059194883821547732409459423439909671662796895728781908484073851738796812067233062551628898706254499823655171678035281708619883818891758343756685058935622959490058866017349869502282280116675483999333117960504460359141335683490514550481952467870894486272257040815499900714075888240939484611551815447156505971592874890071714884436542908796312335979012511526248562230467345148223496190911868924706437309673247591673831176409425391331586940427146327338693222208879538470538636303799977038174810809475704036964262769391203533908031688163107592830862014042780683331972992781405959130945873246009321234027062743058976844192304084961886494802539381105891838052269975246858213555025273822112219928322605952098120281402029537801550306738718876122255013597637348049259106524471371884175011931253850935000885918069996137692290643086611512044590308656238026263651794412529489195581734062234055080072488834705446148675280044462277620330043566283715244100571905415076925344387116131891313174921283070513989620700082193078005146496145160317283254921251436428714940534512397721950703191963987067633387794234992450186535312371793265452450967417046009438198261258549263491710468459570338660909336456142411318294529467903187369844108366700664818656940294758178271706156507835385823392524186346956007411382069945039898003064125958593417254866336782958817173835981838036988776541371631527010256245754835841664703948664993217327893119430042351282744566639131870297871547517376296443193173456123278178117436211830967428620053421098692307369563999100859143907701536472657553070622550842415078010855626231399482060889081017247434735687020510325696899655074307554403853372166733628743765360513288565298313115930127263764249249124636330470043480664591529148863149948046646523775102015302216998321284476339833266146933648104226743777795713318720009725864811506771620104294973445203993139541128270494669738708210627584909055444503155558278203001221833406117918920024987426291124544217506259323986950166166516909021821802371936200914632383047839733367848598464411439571334281129206381981784267993358506974251653739586937666304910741111226829510566070466669648404348390888879689386030940737113871030392797432646815181736733618184317187970595714604752212936363323089134687818484124549521189083161926621886686679186624736954529416927411643276272894606081617237621664550266061404676867396095482181774049156093)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [111413271064,25151445798270825302425736919587357,25151683493646522053589219925367326,278086737036176476679150228,93547390213184412152589829405316583510150988339864,28485069856414278294169,309522350535468912777796250,305894539031988820267145888,2416692307115412004495775013538,86177913507,111947913892,10304078169458791172989369095232168,111950076585,102284434090,86177651372,4486062474623851181,3909597298772548270,1377591306646068690465097335093052627131061,3763491271455589190032745700023,27009294301716199447224,32322497081878637583033,691536856232068149970167837660586129234619,3060342538362460707106332809917,113023687358,101210692287,3179184781248341435960600042176,115168156353,3927268625224669891,30507289554499599320766981722610374,3873533337514744519,3873559716936424137,560802744474322,4486097646648498899,20771623995149945858724748496476884,37339470982985224526550,543216461683415,3525793483219680904748104555224,168167626342667077481096016652961880793,30507289556917450959996240072022747,2535609513438380739713577196255,2535609513438380739717872163552,102286269153,4017560546137807588,302266581756145547311454951,4269924863460907752,4630256836665088745,168167706877939507701879634460953680621,25962742190879372928752422935861999,30505982130228837687531035611110128,103895571185,538817878301426,2476175090564401294441648298739,116241898228,115169991413,309521907741522755330185974,3110011273959380845404286163707,3260977809441561340,301050571450086498612484862,525612465724159,525617834433280,372358007887384040822151938,114096773891,25477212356275985773338061624384262,116242881287,3377247925271176428908278782729,309513495017344054816709390,3477168186423909135,170156843362579415745483772752447838996,302264220284761710151932693,4060585991253355815747913456406,112484326167,34978215694965711051544,25475914801686240834611530360068889,479409889450778,25475914766627096899847910121708315,279293744178296237845060381,261159709220032413099563806,400254717106975,3477185772706831138,168166814798662282264961517011549690664,93547389886470136103927839525702444805560415984426,309522350535433719812594475,297423793991242611088366380,2416744297419774144188359220013,398071260977966,114094938927,3981525156077116208,2416735828444918131146063747889,2981114366697530317484437543730,290176290326257328072137523,3109815400085126236027799640884,25151356648453666738968737533434677,309521760131561170316041015,19473411068359431344913098601667386,110874041147,86177979196,112484981565,3733781910583041524623105071934,696978715322273208258412699375977610353471,295012731618629172310711104,20528215248681076870153557364742982,84567038791,276875449492844469414927176,4060590826956706340654743362377,279289906678977981116521291,20690494341015613506645104844217174,4486097662754626391,308312833230977064569084760,308312833230972658197928793,308312391139695820265954139,302266581756268709793831772,302266286428096384206183261,1377625206584855772932120388746023237393246,3525954288801622707424866736996,30830530399284500837718459096669029,252574171982416469157416236519990926185,547623098325866,420058275715947,37340479868448875387763,2505823989353105002217188563837,309517922289964944664271743,20771099040865178006999031496317826,199404727513667443779312955407941639045,162184964378319173952458463128876817288,20528175640647991043404181798165396,170826325673629719019530603120256785304,23041728543638316726492927288286105,170161711675737259902396982686874737564,297428516916231213524130718,1350403945161003216425340221478259783310240,19797761285142696344666353101839269,2535609513881102505116381748141,309522350427380325113797551,96378526640,691532202716999668798188919050690333285299,3060334074553449714211733904308,1383075706306169596243650524668088471034818,33798308702757936339908,3927587530310130629,93912765736872621962517377654150092937662607006667,35421784280022890716109,93547434945363846906447504788401336618920149457882,116242750427,2535609513438380730917484174301,309522645737406291200908255,309522350427345136446741473,472846642584546,28883300214535773545715035251448803,290176585600294088685788132,3410734416888869638187995575203582226812020437418303137984498781953023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 141874558012265348756066025840725841228034181038040054259884206496355591620775510950077237374070530688823437322332536745014799186472351006021351034662832855373426883356051256126025280355628680442199179987317223124005868095866625463599916082010377290931374244851255918860254130228446223283713418975141927521474623635829703627227891194842722259897825431898416465094026312222256403477579852246058299262485356284680003810680945838598537267580256003531948392316555460389999773809139770525156676407657953745616314672837570329479322049788875584488653751745314184927252939517027128037573101903562685547064226776779319235860825992256294023110145916688704228481110707478124106054664265564335518035390533694524027168584847323842573072043239727021128351405587826180224531476377959978401488241771572475505379858988023225269172982899250711165983291536483868833847162952315808156122252994182982715050071782961980599397429251438386180071346031266265765055662762027124812043662101781626391764866213569464991141861544341470390257650452601968530302915839853389421666078596363651350823412763823407892528342148778059729982857995326815843212706524456721526202840385229013272990500292370944056963930761101946152500219838213096004282743821236939453334922502250496052360948439169682307814619830995288268741750810480575212609806453964608044722945691653789749199728887159891458390311647493307835967405040547799693124175667669686824339917330336425507567318986260691409501766057584083730210379904410756292276801897321300192607432983290991401239438795408592776259571738098252499766217310856251581947726264458407729620967778506711721306149224228273413933864365293033080202319951672913921547762182754146523431936770993507365960837826370080854775300183800120604918990296538550864581508159615415891331072719101746645309753682692026347954163987007728791054444217101188455249965643281998139291288032001743028712970207431260419266353449711393750243858379326932257801742640442852687896763858836893519710556128163766648530787692860903022766287986461439815179679757358676964810312247258697752829451775980553320185274045820807429163929516911719828136393166301773000292004497038997955732540533178350662243251500603950763925287037612539462283290195392357101464007789498135503772305240988490909676710431385095152055497881428031830499798439743974389965159202634374005482262678419027661889142190326194650592832752490623847624595773635587740388068134879920907202154833726939317635307527378224619317792555005101402674232506076757509587025617819794979148556538669829165071876728532854732809807474883111144321059735920934623199802659927185879738737773981443130344410794649896319904544818786961189141171683235666547871319384069508426433882771254911047787613505137901762857964301602573219233558030896245034604811775776809681302333363352089446435456664481010556667997206193735328600020978487449860581244899903228376496345445685552479405588482202940802143749034387040113737637482236026198006300352218389467726669421061438666539338186371014612150623483945202543821374877673955793104537925486345625927378195451206224263998128890941075957411952756282260276078379745943327163531530467029466869338184371826618430634324595264099370397617952896880392502166373975426277083241274581692114503245584492759485268140402521079687593594979786378734465088648038232402955444931370650617387655394963777144)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19798008897335121065679019956116559,83086161675905019919774934559399484496,309522645683363095672462417,24339961233939865276169993921371218,538822172089427,3367348039703904180576147086421,30830530399284500837716260073413718,295012731618618168333966423,1137492215671359142329040891407169522296062704140328052,162185288837445663945639202531988315256,19960307768900417011973302929464443,37783526016220892437630,2812750898414128418766790990976,2337507669620128715681066261641,37783526051405264526475,2109677131709927363330956434576,237952582958634023889197812457198099611,11419370059875660704585999731650038484687953059,643597830484987070364160520149445268010527231704702135,30830530399284500837716260341849284,30830530399284500837716258462801093,3545613823950796195718042426567,3723869935315031414004725882063,742358071270671355202997057643931641692421057038032194,295005647204103766481149251,3733767402735228284338795322692,29371434983276348355459085185129812,170826325673616417588599586671452364126,84415795478391527476176748752240156000,2505892902848324621792047930726,14006229260377033055490433442288382719963340142,37931063907024174620016,101210365297,696978715322273226391857163640258417696116,149813552919054237663275061709567453638979065519482,20771406056040140319321290149993853,3723878398533908723922275442046,3545613823950796195721800621439,543216461094272,6228804236150243171417872166473488917352877514922142703003,83493166493,20771703199131434919508350338866590,20771406056040140319319091126738338,1393964742534258987936692394651049270189482,3119739471842978618173023198635,658865096222746400382963514737704817696173,1393964740424858685848497631381590712786350,37045061771524626390448,44581063546094586318978779299292859477747399695804,2416732202847744537838707056062,92448052258606563863153528808018342372299724529090,664308280484059270060495355668404334894532,305895277316179710721007045,4090355797825615492788354883019,81092319840687598359182690191932005839,84415389671689935792714816596187160018,82956426707,51428246235524694765529404393028005039940506187995866632986078,3083170658654605627872134022762811979303704161697809812301619238339481249815731711]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 391882965978824486148454058240714819036988969249229112099734740153350971117748493773484959667625857898447851700312172831657360890123572504815925868230938555209016312028855863908782968849363942573756073316775344817920758130364878739354000865943100643772001352272324877139972068517744423266602337861369664207720836019923042917972571284689820557887228499136174084562973532438904475048406420701120423249336041251897146736597493202289540171357503464865527167891682066949460514341566319217055370034181614839401663588706100180018811690677776729935387181172809952383890464463496363064768116534406977606839160969334126188695152287821791240308503073805409593106839271524401647408573644875933717232922221469775319262482844086046379569907315805584752959314661159039661567818065057861149512453902514040572768065836174935359161317158550789631938383976944302596773773846137664127369128145831932137308258042921483627900673484906919926460292993709580630134214567359092393972700611780322490986859397665447600771312422033218904977356021454191158932665026460790844909011118959966814017603094664830900626660672861925968307530506161071502559994686646081974144218584314773277273437173429192762116483142513225993231689477156027650367896928269561730235988373373016376640808888722907094235423205356581089980106516579808187214348554991105933284822608462502344673400305503507307378978843357138983975285505495711581982926351840487822398300338039363455168029731740480533435202367176344208621650257985888089723367890434121446099918512593615565559079908142700043007444574811241831239806187858018502071532684593529049470937023512255796485344038667127146736089532406941850928958951708751616258396935515836771558895764964329363688878814012275053317880851091254530785562694085706082803538839934272048279627358095455129027415732333009487608471545934296834221444847386431383121028652317854827910268513676774121225138240555062966690649523922567459878026447234787902456291961865350565353122604392002313308746955837285976924607602747868308925323234072253840226995850942695794556009064254669763698909258346750501194890473396104471441917817241092939155808519610917176650751623421234523606762514677832226941681331274175957644971937633770899086651835920198736758316557822947936248190845491069894815201553460553114390625720142134394216854074360891088898490306547607539020183131011917588403910622016049311822837448341966337318812016744835119224157992277634370650282646046691261033439740707918057518553779388005563625334914838153692601337354778867178299884653955822648515013526043082552694761928623290684375179167261963747625100775810831260590236603323427779210595960304110702347161861417368470915618007836994728760805541152901435995191274437461037855898573024943868150638971028758025194469072032287293845986363529270683169706778916448739553360902171617545863427701623195849941376422255634813125432493125662304949595230927010490513096773055920524520239976885331820698449693658915908314252652016431582335177388124634774247704)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [295012731618618159744032281,111409929754,4161697735454432795,9087470332275108326302838331416094,9087519874057114649233279112322593,309522350535418326652198456,742358071270829252204559255689453313241644360752930425,112486948474,3763604910925408868345191472763,31731876988162606308990,30830530399284500837716256315317887,4197788104585780864,183769417094382208865246855,696981374102783335374034364892250561453715,2416744297419774144177620950676,33798272643169490902687,4017683700298620576,3733781919438559667069225148065,696981374102832885620882680437318565535397,3050435381234500951661737713318,37634835091749662826160,115708174001,3763488852275532119908618772187,3763488852275514107709133070046,308312391085650408263982822,4288364540335078647493603499782,1306836503757139109440037721794332248940295,75531973569517812292227938687337557046475387899985164933832475,3109852876490368350158043455323,297430878405752606573141868,4341991255739342701,525614076338030,658865096222726593342039800743729032372081,742371224964101860347965714355203441819261955186859913,112486358922,31436801094388406165387,28485069869609223135116,3477185776999669645,102284238746,11419370036612141893654733466631428335756812196,3733767402735228284338795847589,658863765939916729421681056273052638420903,309522645611279106643566505,90619881746908124414428351763175249230031867322333,10142403234178928956058096462995428,276871759855834542973263845,525611391983590,309522645611279106643828713,2535607087173638932617983827960,309522645737445866371555323,295005647204097173703237628,130084529509798905780240706636631190326265676996607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 221707864008822903914965799014622853278418877758392590663240982414818770937453343802883116132870951549001716618222311945084340676709086256454565151686356691034070519336879810609558650108153171690502113911906380051205972776032243829380877763127041478541679465344258962562292446144539751330749823557884699300505301431653947174906977105634794875724892234323282158465476895285711823769492826125318450555472801609012326687045664250118259911380272474533191035183913078214918326461298311374550631001006190929798452893612673280956209286664076940114189326761477234387273641629741898787441563396933982899245631814581678787973056953862800312216734292671655760302306108228398922328101396108269641226235304951764221350534720866797582249129561402603720748673752186008579485483987196186805576706947576941227558593256932120708738415530770385302667025154523022254875739518531187037713365823563560590238497137824252166902936190187134933655941249074761194568002696756369294441191130154625079984896226428319636595452529913742188185631977296705378935873752679069412929260215651406589728019122269583985857147833870237457520996926583654827637151744611051786668656329489083474212558969742902320941635921624964483272708429232057255591007452107927245613007850191643071152181608995007274160985809560081073676003391609040114016761750771983249762609283793727022556111777504731273121729363343644301459154457797171991926937983579548571484447610072345971233587009474667329869332450228954765826322257222405617916864064040264573001811097906165922208208555754353041186902979802854108729698412477572884873274374021155153493940505578910190493994692586521622280973606466600009338151287192528314337164631018990986978840020030229625958898337453795908840140428465561927211837131672462053621388773350363820604536703888154866811478144036449880501587650942656184295046290834257792709511217078258451551993087409770570372685368301416650822414905560892981121063018335923636227486156922986598878652525867858113995853044465332089650973988457707377311319936624117195837394188257270239999321765390479882717983787940629065806709490787241863652263223588037920522577785309592520917670076998701436047167589047234200185467770797420654510718574795127894592306154464156837274051398092219426875624736003363071252720101444498075673778699633224816840002336058231189943872056071149015281650531423143609869355834586675826669918744378928886221278506878486093706066822233262083510305603836200263402298620234275007138182514987109591743567035511440037644035120634000453765011025524364150334251998837061357018124447559482140481333283540178125475684392545573426841243572656125720457990170805294044988667404666611636621267124638131362369354088422655705778050316928036962770474090789059276598129057674336096815050578321603694604283798414563295853022010588551332902314848702932643014874280625740168483882268036263221862555639926874536692987157842785847083766413697330088820813370127100581228049405184748)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1109316390876112628080234274817,2535607095734369457853596115013,1377628525435628570749861227841963454013602,309513052259448690256650403,280497946928769688545796260,297428516934245611226210552,163514516882745764719829533313758601559,35126762484450406375771,6204104729868589582076765800823081037839832255498411745710,3242655510092751279,113023492528,280497946928769681029603773,302266581576071948140880359,393668919435765,309522645683396065987633655,261155133526670056931205624,421300394028601987029736539239064271371774918515693067710508212735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19303811868371079424575879764787975756031264073202629464786187996556478576498634995970445972765569501985697859832309127297008037528660060968988129722612839133872629412735263414902328713420703032741764855777932530739629296784964331727291673413474061633860757715316631145456537170775138437822772593308347370419748561397556966148658693329293900023023965262436736035057065606473259977532498865595723311241321892323204286246005022955908958346651353725739374906544249930680895276957618234633184235010785038824083053456097073997395467729109963971507106882377771802634315068425987240914561203783709763102853725363098908777373013263774184515562558038068205603732488897837158672645766409898920128601467742198248370249177176577658913352350488720570805474690249767472650266440374963051496550738971971014929974339490547860540839254794324220582446087940090333282046876354771223426002219601014880978524586876737166276230021764259359203341832036148845641354246898337816184224094391111913036486336023072364830899202469815356241911540564863980153202710702135474098708016466880454809919169436676244421040351500969594309038173629700137074731102213893544301185215824225838906880678521356761257803194688145171096622597718912056258921054812278993204691570933695246263479876071570139965234155084342345562366803338321791944148799774708800039397017561764424865055397431096807326623296451746025364429485567912283398431314782153650777160584597995653510256275869460108991372949091129468088904089267776352333494711685056094116464146997646205634241420590417505964883416080110660124241354961587719736636950455232269167292196281671917364292445128121801137651938060340818439259763286446505622639024871542913374481014158820184396966618880696815729153057857106546359841393656454766876896064030218686342640805180661270518231787123848407448863684428623035912834606755341998393496680015769408197727507868370418939333750651820141069647351261241525458066764719847790274917345819363959356152359575501685071849012335554092998821265416592557815659182369945815204566545282525977973836713000054442014837694135816778283866076099392692373525535063930585771401945383003762868271426116116696753859934890011127528935894462222695213893696851020259593272763697972801640562706525146285294471494318762491915885406276668115752246397326618576884339900675796672642082881484853065127803250903303648789255953976995195218856877657131035282200288318219761040482702110130778205337899465679307239038984283588844377992081013991993079499377993807661256173072185635194445016054293327625599264972248497701707295356996136650543031476804604466758631336487575284527351433180922012762395020345738758402668468369244751173829782370482416156881338600506326105533830618519296232321250564343889875869840728839031841197671560451122642161190463257547803187555986664143680575373002026615311365144776555644560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [208709323365309940006852125174650544667,305890849899091750149595676,2436546502197433750092363538973,297428516934113639766008350,664292329748109851069134687919590429303330,227305210901715207918887461,295005647204097169408270886,208709323365309940006834097582001529383,32765309057829366866473,2198841458487731985228906570284,112484786733,222465965343991384744141358,37044953682928104088112,642511599809138600658772494793726065517107,4090360634119189770460926124597,261158971188027715060703965,2416724951358646072914939257604,757338830213266662024601298187655597020790721430332277,309522645683396070820258679,4558172851124183930,297430878405752597983208315,2436553755013400604274502837117,114096972670,92448364643263918644279497200592329482048870720403,642530211922093228260602117121942337004440,25475914801686683592498096408273818,3332778084201669533,309513495017344050518041502,5397422868256738511929983410149545717218878368,11419359166854263874518985607865131012538901412,3050387024349290319090062861222,83493561255,3080135061992547499192058258344,642530209001119204771914347996292895089577,4485992062123254699,3525793483219680904741930705836,24989127028991774663890339074188208,3451289536271155042064673248816199352891177187072776799418183272276945,1677079670756774241360132660506202139960276,757359659243108338889282171459398216201203109340292085,20771693319788160748506170788783094,4485992089235235831,20771693319791703262242343965008890,27585077427752177807608356837041148,112487015421,102820979710,25151356598886822673028004585448447]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 274738979435323640865077753301195768957815782653239888054933599944449576291130005193443755248107945266669117360888464495356754985486259272092335713591351163749496167276295200527259586083300632091697637507946676222252113986768561585466376390195584718897267577490853585285856399787311211447227553647358196170701654346641197098007721514054928388175078179557363223241522434560747079905933925423084497814851532542767420706676738867571304075269184245093305105179711476065838047384049751353654934710936840053238813867530898313009906744203199353782434214014119375942653281149156943974455463564907561755738912044495057065969334465020360563619452978413391827980613955867903202019325091088913388437568085486331614380694699365087781295219327109643319599780494440980008588531753614763683683901960748446904440315310515937960149699138762985078060587564158827784829079723676618192094331086506768892988634785397198143105546867715493833795150082268266959039659392192565546883803055036758070443186001968368459834718148803198295340849580834221099612649599645135617687616028900520844030514668390540917545874094538036395589452793390802185565856638066588244786091052280174722919072787277243042818503418316515768533994016021754229088104337444172846539104157910428224211505635849440217582267555120804305089666721634872528071255346454740325034365868175736308379708890407695706197330023838092498876847205574354858740438107575511369767781293606721662708466793728251687820793927326523657551916660187641698188063607389051562241439106480378693348618154125316724791523283315297015732776257576948438354575978411579163947105239614371936269237108401185744178305272644225272955849356758305551210390508235984514894595763629695145148221151729001922630456366475200621260825177711822503004629444416360890898033406103752085891567863214074201822313261548703186944551161695973175510539442254396529894265905074306299045022228758387985917595066364381655070370817875831758595470917070444025814753088548877571959154994812027612094693273678336936329823029539049362447621041544773554181318360751806339384443912018678863937277058692594934546398012182117579844475510694705655632477224002074662558586778389999244325521031616725349441518596236568898855743758041621043238508185600640015454302482340082942677692661146200604757505387427935775290569461542600927922646214105071866431456535680390853737663364099614119121559872883510410542199479824660444527402817292446914626252575739989160923629173790533457097094118164539903354573286604234513908502747242295582892557785180422243463148867628091628732286212577671395825953116554408923888676654015456639611835829976801042208334452836615712973277309209593048990361584828257807007460533539561888388367500369663723214237862194229112868031238308313583821946389449908706186393979383737666167499358112280857053284983610697846085892311672437934420315666224279038906993863511273526260248926378968368778288097534229290350893238637580644411901656831404)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3114384168278190254402885721478867292465077780599874036740,696978715322273208257969869420820796482566,272501638120482277302895320938495058954,272501638150191628877184956336213763085,677977609084548829163079457213076712494753742026588298606849827901,3783299521305050705862248571967,3763492480381408776064148612161,25962752021863695313052502594987074,34536448719079703422020,30019174585550968207919423057208390,208709323008734861253301937428802118733,696976717179873870962226688604103273817167,30019174585551263409874401182164048,309521907741557939702277201,3109834742898240070094595466322,2476133982805592539511124599894,279289906697023172663092311,29370187000672274981851935727330396,110339466341,102285616230,102284108919,3070233960267827498993536672889,551983294260355,302263924956694953518245012,1355805258659180525183109569986854566929634,10466981253694809837531898367780069,308312390509119294735066342,499230627407116,27451854034301254444301,3945617310974354711,745361823849243352171228337365143716581007471053546895,547623097017744,170161711725262117242627418276472038801,1393964742534506615845005250788481444783507,6204290329252881718256249724844278690024630054045136332184,757360024708036498253449303335338807027509255558276509,631625224633317973171051116414002421966240,631625224633317973171051116414002422130081,125837897027245057286655506236710962956808277769404542809943858735065638948674346643531206,8444838317647392844122373382890587820377484586901192824452816542745863842180717162778227888694740,2466199026878494892778963314138,25962742176372263129407865928820188,168167626342669496218647338008834254306,3437809562736688012556095071285311666473458309658388653688883258500607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10255099144618843113587065449078031624868269105750726950772807966304519266028031113307014376861540546897861012974722435863691285484491354442699248593258404091500901782369454600101674398745474938606582721631798407099879668832806773737378102582312596925074270170414817738902844125610542951915423719792596998361932056648221694974621658476067130058256435927267530732215891109585029679751673466546377939650510998970560414556114919488456196235268425531409418006695059234913284537937105603260392244274426641964629571440840982142071923983657564089349893450509104319277791089403119863298003198339044572786239501970824851916601457214124125985408570521834934350694799920918749951764876250182812149062473174621901694812938757437202523925248700506964823876139118040519720880684088811171298283091205171202074468682535837213267223723849918863815050448620508431574213627888851187149313881127020635345943550751341358980473121668164584846429041993861344477527326019799643083423856117248722697240466273905713192501770186953362772026778004831131156494227738842335395036831047186636611339672361635588921208319627543624173544456413939674330727564470950719255040687896254634099290392234021388625168249588722827998765731670447198787538628431790041000936279756058709788530275392676249563877945896529295929328278425733447183869510555075564754969413482967352193940387355138739624845132379031066809873917177293710958398864526683101255619560425927428239773765456754494499507251870365313354478015411530951026921471126696705934538968860695828840256590151008168002649104249729251754993484997982154003625362485005205535671538845702227601354838557246729803389463251520583045752855160248964899852820967950576585247525546046471975103881686735846741571324767898751815556437345454025302525649938280376412856645282516039786747980450879565956561392202800894109760144603018722720722752710424479579248991768697814197026174664045018077058746392793593768419859054733515067098006370730472538372180705741365411217052262683276211096942885254207134259292564969294270768365686213078112784423549098169578721764829279920436264622709105476108155545320003602087521789623773229213457627381888029234041148849009661937848701436998576046991298305319227219871075302876064404964734935505507829525185004550533397763009326304985720378798388496210256102082930112763402044108725720606410941385932190328796780060544426940246262674892518340907865315866447625829425975113732973942306486433540543534626139747171599543579009661334988673443525322400760391830952174356735177627917945214338123798615897068392229278572854837563138285272211187728131050817171827150311071914824755061938117756285418809823749465896702240947334134438313026896319463172147001007833937270629582667030452318407831155342889414008128588861313305295392933690624917286989022353754674505261431809402749640980328880144046402684158208758884763757613079521444339257144220865096023434503710358060673733702988225115054247822808248199845087574057476770160446044)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37635916100797646775993,102822684347,18418359261338250560414974807025347,745361823849243352171228248197189128894425686283822790,2476175090564203125058901190368,30830530399284500837753645079897825,2476175091154787176792901363454,268413411801764535808567040,3525799529029460675010841683819,4090308651047897095822404167585,3289467313836215772134971793975271306681989728001220623664168783751129,3801394362704340954,401540076000032160818447465170527662902607791374154785565443008475,25962752021863695295038100595451868,18287972338495643736959500963883978350512383969,33264409611925756971076787517761508,102821111781,5709682287737026711562158594838956714828474344,5709682287737026711562158594838963311898241005,3119763651097492908273138935792,3723878398533872666537954617329,3080124181955390943497016485874,228895040167544434525888833832549441365809240251604953467004894695506307885055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 25843639819805496396780902394627567925681643830891937213907301898273710981251948773320883381402794158328345374863935700004102363408969594726315694420585835613516351635750717956677358270454784887417415047350444222776217890443778423062555290138774350651469092661158716296571075445861349646614255757622457635413709689161522143886538018098390247624959622981430709074666845451535812355853579073946618124535838822332783462114678251456948901061804595633455668132924119069197860324635723689687740861366086524423561947764036763856506250920944049444306003228864575313703898143884758496065265498141685545035158815007295942992249338647576157992475162429952312647595833050339830372826378259496129795904148340692295271486355165760513859256761370404210637727195933743524529175586863240024054409359152840321606002179002797859795559852649893440971995665717099081201989542192663331453500776508443362111810624158990829667134360213338394126825296852845148503926072379231329691489646114406280272108276000919422611320987509974652584850221312804107303122961940744865583801969777071238767292001465583105366253168548819418692607559212351697056308658837001114029487692477648681930883064674994573934685875566337057630167134517122498946273931499197841116754056477350083856233735398315032252615544920714845998143838570302775989310668760523731480354276883398128134189120873878197557845119178966717521495950345429197031490449846098946099149981099362944003204290885670253865253403413133571153811681725362690527721886677193557491917645254330343954682793563663601007963787083237310063278048135761276986761835628481795499453123348059847022844124481694163246457318316503155607915417807860538221389016369065232362401350003440428744142318517788112086256184812587138689486331983726880226110654441892784899737297929602628588020615982746641195566544720315787462804743922310412680129508297967841790216251677901562502384161923409392439619330928828015991216790816624377649259865059011345573975133190613462311966706653061070528278370429976618276279161906444776745341557067199654037655974841561950334271471710570550888849640562177798743377086685859496332873431657052644850858723158561920321392898846988811387050877593190875896906482435041454166981564262603053855105326801530902061852251058030912281693665463026360490481000918884082616892807991198510939644033224808271598456683990523329358504889824385788029841860559532817838381991534419685266528741632702749157646660892765450472060457145612073592089910138667330563596334096085983005173060820124281691547280764704755548066516131824318712861826973544808365004431756087270455666035973386626595705177642909681219798943627874967177431293801072023277400525039120655136082028874981638158404579052335850432608203384707154271985643838644899706281106686727495875307952702511400318234190604222577481672816415439349768865226728332548768592)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3410834802510367111837943290781672256856117773966122786556099550947366,19148783571141401576415857472317481,37783490022612003596330,309522645683371896060454955,3585207351550533532157883099181,93547390213184410448599985333702388448881391085615,295010370147111160102135856,37635915977627376756794,36750238127716932397116,3119749143249679667988830234800,6277859094678139982360508910032048327670409337045559191834,3793177644583769981838912039195,4486062439456844064,51428221706616939334681062793624769440694151746208756413671796,36749823435862002280821,4486062474087049590,51428221706616939334681066782039190939848936649920253688457700,125837957757880022020110057357556161529432786726407303462532774263216660487535911232252415]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 94002462566423130925026429069060514418385442884390392765499525688033982201047624936405611341386218323680949703455346219454582486005406091988810471253989603021218693436317814498772627052316166357247756147403137619160379129608506939126796317544622586853978964158582637100458999134438697968099880283223981413484819114652553863182108049063780163141001402678894052501071165796228994892105970548371216346597111749880810200357841469243846502725370486691095432002782094113674872428525570008939808377384443069217650189784133568452303045219261485313547302049851516176899156696703233174387641764304049359705167279312999331638488013157717689719010707518664384672729571093066394753929099407754863168749294923954438353652721950414905359314150379138814015807700325576872780959885398677867044272493591388150693874896908799367732041319706756606669598212327484426863806279417776458142429878872060141218008053604918190578209307245336500155600093062761493488432618433106812974672624947859042406964558344687492502938555425444492341181627733195329838614688584162469723062922191406677827683589449184364763124781652923589834504895693843029275652617696130490170051410054743420713917728890195186639209163168143899581341255419729887718664580133240536650112617189680238752536589860989132645930835898965869267612078423257761573209381139284133935818195242832954556798997396410449346206443103371674567944883033825679766667739435435307604678460684691842195645065912664165548798398434096313885692558463251602037475630046250928384519194329064255866038293165078564587664704171275327894926740381318488712363463967756019578841439325035310914413712194998997829877154678970612247941096958269818312403310038055924489567910596472145282158005504916110536607750715178308207403058981452925599445289601372459854924824793218686888605955501316793502086095262425211737423763868153984962727129828790323988447905296395858963348870748118649832473537069698022748335585823287844788009685422563680648729250215162798804487206148434226030367413730255571737185855285788909420148252995395161471117015478964210417717219453600379624757275085495182213487286039851774088908933769765759758355854746613881561613786137942544142221070009119371955544809333844310178910689064289471605894158448535484618325554383898281629636775957553358137229761513809955321228139834944918859000958393727084426919976622435741921751108470130095830182316094168109220763932316534340239277094235614352619429497863932614454086288562754279950412779917606730979409317284398582385807872315244425709992634500091596823709142653179605301958897533855652502784810854798336933555612625480989731663241842673569554629627316260638041533778055514855927697113055181485272671607058731762678893776514664653043921413971475398353648455645219790002415590898586810343999730526304300490547460458863809675904)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309521760131561170314996236,25151445780136052564490762046450191,29371434983276348355417291932215827,547623095970324,20528284603544798739956264507976216,93547390322061475583084952955081865641672942987912,2436534410577820164177168902793,3343283533150884880743177048027331999519647921314030853030038593252094,272502043798427224125561296271243717377,2436534410725430145565474990850,2436527157022848391426761075459,618759132439781916710779273487705216157492600479742341803054705421,276489727785781971301550859683860818806,51428221706615112457852239035482622024731749135647579346742190,272502043768674350336303799883520781231,5983569046729459629253305388208847816547843510651994483659,272502206117125179504339632535964134352,11285527439174273629283244699708242714399058912,16147677940264723268949244175608682832788073459,15361064001954889646339738989789551742368891799466529278406908118825097554978323475453,1393954104085566564223756614170684542462975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 44909935664015413698862045137446934190417270340252987519427682670438527489902810989852456248852328047394127540049068792598770252667503925824462400540939321190790589655991013965189237851665418616425083461833803646628289502328100971938049229718535801662323434877877237392111665975633081488790527024943580496094826784849995739864748007348325915611814198435695850712840288645020814306460590191684097109058045059274179880382022349353513426431385283277015621463046600970839142137113461995556462222451286547539006047297315784129754453830907707338044500976230878935890278167345266392037549352436174629826307642239507823666967010044064658749107159773037210422850053083503948599648524948561627540052611275281063158992610650654916465842656823030620813445553812363227519305478860190462390177571059695628013446152083531194994308010387362531634813576176452702495992756514609408016597643153378318552720953590022238619039578154679746088937941625187105308397383524076174900721056142293677646054853313511505794055587332855471029467570913193039310595255631290119091456870353203455006130497533799642205214750612113656011418603134933276565997154245917183886393940057934029483368327365584149198881590140539510947111699474268485175398847264980045891062164281891010930723050737732613800429924626085456256809159815928629547891222731176231628279417541665905324585371187410358358895030234916087856283458213060765178125045757007300747379442311572451458303262540517751494737684377771988484535421244664859608132802736559879576165861040281886620205266033739685516020592114355263511921399056316369435388953761427792720983208309150730099579157711112728162574542990403194205454869946119102343085289019166595086156116468740644922205102898558146453052814222709318801853045734021615063194812383680148447654061099118407985508929155342954038121131170658521521322789473492839267516535048082366258368486544482849150615035529616695210805056895682741229052011655688878125414827760021201127279611700783246720010741276533471429914617049243668676307921495217407492183449499104784431947972434729263107397860033546302996199780444272157757932030210187889258151422371706541798161743065563504972108005311063168448603863995731892225359622557453031820342318606247620609922937264210159013953538229441308550385068314746289864571613269345624773164263016168734118516337219114437161052110026272184373590583005373887436232736378769904776484885059462051170315641463737754900111580538585628295926335279625104840477045432793312560574840212841372196105603216754299541259634267757872685237996170774249159896659431703078849512993186431524249620340351131513821787320475045573210033755940641567158037838331478992817232405543765816742769484040358626895007095208564114882592797861289892731830199904068249983364511145621378208090370358760043127843467550057120361627425701992)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [279293596153924303213866158,25151445798269939858710198861114543,3109858921119466423303917186241,2416744297272200191594118556866,4305958076245028035,170159926625591503810865530467783683275,272512266846034571093358655375808572626,272501638011590706675635736508504124689,3343382264228283603748236136754343705782304410541766132538270171442480,93547390017162493295943057570470150251037363973479,3477185772704247161,93547390017138562892058928786335298971390033440211,37783490024808610934229,5397422847650377945174928785119995416990658007,93547390126058832236624398000178091760974453190111,3723869935610143290387059748321,28272963881133502971840354700346829145264356181565564420801672823427739135]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 66215687737478659602349597730309635914371888832638265266150591428913263321841228854865793319813518900388094866863318556824841069955974643677675719453834811489967167603509324593024115184616249877696274019227219409560728637913689556766849957216139942984394999047664614614931397668311906250777350997276194925954145497882647077923946220887907314486062872051501908071516840461950797603782790983159435599551644302581888771954308366502194527869211896203520418522118768676832688277914468897745207926759453621490244525936227064545854536047869044828339990756018264867511028849631157828213667707341573748130002545216469424086949221737858599758634934630842493750214895935305542721030577178623574200587334062661991220714618446624734103727354726025210751670089676114720400289358610578768528853771889774091237199034640709402099124003913156586190152553616645677295975847729111795589989839392114894726693989552028182135284888772974965844440183829160053705685714303357650470666501809756183081832670896750459713417614939567018741732382441763943499998666389949198943003156123035023619247380651493143521842062347661588447857708119243756143672044634442884455003262124745071400213663633418854346792027818874991389945925382043464594861309686380420008906137525938536393162999478117689274873426822028315321372249185164927789540289874695747443448766044430773752902397137000956457506185764097306772717015607346867721268107624810136862857201745987883663350681029792131868608721470462495591801860881533607897015110210535607951591200354683772252353727827746393001513877057335643666431932220180178397418330813632727720503281317193272601586940966497038451895428114121816810325117906370627542023632842557575598351975963900118802842359294229475958413697685211036372964753587693380060540811680743633067808838912901480298418423894171308654906161547807074124320042594710841226887234126668716350146211918499149359359947916643701954790075168731200868034294118550706600232103987936409590227684053845953953913330713174087916442575881502560214978992572203352678418576066039423050654928653974067010040733156487877133527303326800260406114051238681277536374232107136627335454216324724862435107534849580707998222433851503091441316826255415821565985077307733518589860906181069521921781071097645889788473369370316052047125229276216572480153174608732318744921575196667838338203945210250269923764373688681004532302232072737856537095752207993952727915025046614910896487099911484265508155012120190691565775477913615327027165772978872646425071887519061253393398482336703068779471221884696240605148331448580843726924487994579854890411669926681384874434942997417252078880191277377514211633843955420153230411672041346877595104557528091699642522658001925677806882383623079156044298406775517951047837632321802275185157822835242425437020143764837)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419359132951484728034537205363149495461654058,6204119697105653247604187892919454093719843233847923617336,757338830213070638110848428043307899627044837929168454,416358656336691052899270100120665929130129368300663833244354915925,757351983950814068887032500418137779635651085715025507,62274930720110779099865232168526451766098663347733506925964949,280504883805369090887069366,113277662121132341147684372643885778630513013993187,287758586387105641174183653,24989077562165530448401335712132938,6204290308789271430004509788612658119807917504113639599989,757338830302491428867116168654832890461322153399594965,36963989131971568118748114487677381255649305132902764023328737,162181069680249471591404924836478857186,416351425066452029038660271942837722433915869352124613398207836159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 207215176262619444328543542174437718042112242519089921993849897587923996068372811026991610696214278554352835104539834320578053908644553982535863107679232929802335596249914600895632088732540464468040658181274565688944942584756992443164798287149857925926378596039154157071122497134883383285025902761346358660878416647553434406881154637597165115595881985958209256026133955668958052022784490824095373720083026505034382101775274752392992907405397520820424581745005476667865589540263243468856136142638017591791971060519250536795758867403670728337573498897358385304796046197086843040159059020638723777860461710008201437728407811195792251167741394066397758960831347496428651011186255699476375357967418114129851877777146841266171615004227261655908578976451175904530226452469646150433699010106100282923911441412005387841963581837698192313578468447240714838996566899517413844183351990541196860509964978256448570271906732210234238623952516124413563380024124615013592953196206888094514613176785589181536195896167073669159955425371333188296705768334171650163005812977625712518454699100776071280895744076299299941232081417085267911464613686085348578922767853280276996025491445840501805544529782883238111881197476483777397837830099455537917991486307643939000204093113688796470745711552021478496735527046269065871546097677534292168147153966900130150507108842612757010055100561238086060938557825781610234778385135966108944500331071295970220900659428919589457416497781977779081228419392154329638239468854158918515741762544198277542734159451276067438895787304728978855566448284744741522094122618330566411446504139498483413559805828636268764212253748985166442897622390752476189814518093441233405182936201854138945797417996813396139927424680043709484068056149509129150063086880524259879176516522655528922141170722941190243895225344553174199002574444654174713620185908956588114436128313229866061971599755205143477000285155095525859277565973455917601740943416078977978469705904768167683248126091992643309846168833228123175351431055723386478618918388259556300938379639127760379400254415176057710905933467338826563702803145819290612261874863536561777093046084032484496576467658522848351269291708476873803315419353855466047879788994780521801404760691097753255667811412113985832173006302404694139023375022905052097030340002924790969613025772240012225446707002999893632478599171152733805269558979471348654031148885579101646889675645511243505310126257204807172962921954992586162122211712375855967061590765991019287282126690059002234926628498365970320425195686038737155061090175189842138994661128840214434776928085335373103130744803719056763661346313663944930184182447240093651052915424119513947158082558978473366231453542987365125063676579373746249971384516784649630107978724749562511837192256417622436350461)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5665031810635617127974494827954246337673801756,305893359197098208205811761,149815203054404914102776493461792854121911327568023,33798524811766496735384,696982703249500933906732395741013536125321,2198824531017067825437763907978,92448587672501952342888813592195405903649875866091,1875129881394121695312920292682563548307900326951674122624069023549780034902209023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21149545741443707016474717979069234865407999525356800827066921218062287762187889785947750365733137370119614801199447512217141002926946185344077404548393458770969186752781596835954123573919697165654705021366355182182942926166469630105522441866501523647049788410645956577881529557489681803812911082788590148591307100471028292412066872718031810696858426496168661361060731684051815273497911074027758362929604861741167145734493436597958661686698416734932636493535149477342001491171033404769151044522599122363509235097394755362304234143453685819137560478544911391783843134849509636982642745686444611213705018222119012668400619230462406482754282326166607168046354820458491411299043540831298351119997682910225210564971067126218347046729401854172043677693318033018874442865452147734621602232020257114047830718205369525274983637831522533952827151191513975416004547632833244800820660248472770567407707952129899543672326495405595979074722165224210622698738062134041751710315774564505534392999942241367380626689555676963771588789230057771404025331965081585144037488983151237929155696270055401744096676854784458972341603253033852341873704018970367996191186819913880454429798573357072904955286558333029677662713962198968152029102881780101522548722339490244478370487951648690501932087128098051266347152054285222648540650414224551100765131897280865257639433484642295624363906600536645543498051248181266013363999117331216192657121510586494292864763577587175721695151036515422635702884751226610119062201671422139221302575669455695210183149276242744080878083071334072365786261785076717025775831242839089614673521560128788186842673814952922543201493604436311317702318419396702609334563565754591666045289548893726782233989972420529229996734010916301294909134035584139911562335748360445507253730261224156192610178578822957662601176880936795917335138655272568942757575629781204568216662522220171101678308634215043676542622322836587122100141038713570498094823952948310357870687314847833160113359935096962916351772468484549193196203648153732832795891590172847049762524917194321481324089104212779291526646114657101535311378422908055742462507142990967498653531035477146433597153415357529787060872827213437007724143328638609178772165519338697802909144751438442516218150791314475780618868656539294765452579201861129580211293281871175432172983767436214368722138960973200811415326356477723556943478721586347243842382275412595833356183849369024032669245130833298402284391027269780819162008251820376347430371869155802719721825995202951712366477559895383116419974894527199376116271653462297586216821377334222066179881114441300530566578682771650692128156442601258962717421313811465133207820743599161158124959988869615850929362282889657709361507455526796006314363245253267374468737711957)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20528175640647991043404181793944075,18287972338494912748182892922052079125076554538,255111390304730586752529200,1377591303805679568249449767188404399682400,2129499888817248675023968482146,2476146073245245059220046984035,285334240503034159461446500,295009779833255616561427301,3367464096582533135183515366246,24989077512599129068293972283929447,3070215825937757376390993589096,4485992062660522858,92450996152975416740750260077004476864339741946731,20771653705707346338470061759673197,24989166711986083212767897655882607,33264360122129184241076088981140336,102285095793,270832001112411450280686452,267202713473161289217782648,270831999689199201240920956,3981659311526523773,4414013677215822718,3981454773641163649,4053725682061685635,3981632903651668869,4522100060757832582,538793986896776,270832001112411451891299211,223669134248026608568677264,223669134248022210522166165,310729355677684741332579225,228505427822304283287532446,223669134248026611790427043,228496573277049315358847912,23762252784846697706412,178939470208971165494162358,4630186451814724535,4630221636186813368,4630252422512391097,228505427714204695943623614,290177175409486957804696513,290177173986309891526407109,309521907705524744099869638,309521907705456574378947527,309521907705489559727780808,309521168826841096689234890,309521317409670403855233995,37782823437078512808908,309521317409705596817257421,309521317193497621741450190,309521317409637418506400719,37783111678449780798416,309521317409705588227322833,309521316328595364502582228,309521907309106805178381270,24647768764693959979993,223660869926533203548222430,23319405004415965115360,230928150518874904297452516,261155133346521670568653797,261151591571659518334743526,261155133526670053709984743,2436547708023749857408210187241,297428516826132819005354986,297427631382417280946877419,32765309020433084527596,297428516934219210062246893,393664624473070,295005647204031198442173423,464033369699312,464033369895921,538793986372595,538787543921652,93542706484957194208188268554269949578719292994551,309521022117447701052929018,309521907705524752689804283,37783183744840985621500,302267467199971058545210365,1328619227538074325454783323943061438084095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1855894003636351206783118537809506403742841644359045290787204152612407046390855522273758457389023718898504399652676506792288048991947877493708678181261794853970978416017496766671955359368078228877516959890239527577294989088554679030280805281880713352678678291930679024685827396722667259494805022700767381537934968810139591419784423738680604692456328859408410644845364496722526264628223008760737186165090517578547598269597515062358600413117256708770777727855028362177985036695578748242377126020015222197784814414593555622099853805538634601784198509282139806999581968902592179975496900272723769419112196519328905647533845569281727586388037218285937925973691844583077590498460074378014988821489812121068370872639434913327215847637345240254592906571302828481005790009155885650797428565448388160888876577542913061509385001042772719473889930935618071196902262285003624449840229159670735973663022931208724449084587905812738687631210796069768308795570557836504655000819787498017949380595525565698989214774158451449834185688500667259133675121524323116119369955157069075624555949045754865295874602422524253604674910891922637430154167371381433802971717609466324662049002532546768533485573851032006708889485368251072150357863442056235143849423863872231999666189769462330742186152880771235644738437243789491026043591229789378682510033858837498060916212035881107388201363693500933061662777118215800228371269530317759169633398875450110625215619362080501269162364543984593748643291098339475450947576859648510070463116954183336222332807136232806175374744286119736857826579569821017966503840271461779621796759660026934218935073653557399782811939929339629652806092092951175456879838205940222631411198564379494836859687743370441191993525163698680908827897817235026097151813158374924977746445189584150418002397634004908086542850996385017617383388003081570956389317941503941461640941397979768760582710662105549999850922445243582459361257498376435731418662171251610354945425650958311545958658311815114667947621996252704021841725271343310542056795164831190491811731649941474241500920705559889055279922688515316553302926615355630857455457778138551658098212977222525079333852494948032321048358396292842239286632959493898493556211580449034613703943540633507473531512797702335765730985802310118564330199119046040752740988098582156153003145295789046834793880842377203566785389545782515993058839140791881662047808419936508025928531867724492521693689407698636059317502907965897475304477877483964444969667267295984590813380745503728596916090764737470494165633895847650119152375807112944923594710134142416415720468807698818049793458412878484891247961858068934821416161839419706950165519689478997666851077901442802306648814585809705852288079605497246642041872352346560727776641218817830312730526061939093810910572181606085980642771176587010802151307906764088481629273029855000979170347334962119086901023954042433546334608813872660542871381736694885644735735861924355796199030312564146033013995033796411522507365331345324206501274665066821439692560348483209025746360797183297535043180948553733548)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1328619227538074325445190980894776087557120,499230627214337,499206736458755,499205662716933,499222037279750,499222037345287,499230627279880,499206736524298,499222037476363,4197854075283452940,4197854083873387533,295005647095979992025805838,19798008888871312018718887296775184,265995560072432523821069329,295010370038993982719669266,295009779743183624014017555,295009779743203415223317524,297431763849446150641562645,268413411711419864377472022,302264220284761723036840983,302264220104600132871074840,268414002007485336626476057,2900667821904901147,2864621438606455837,2864621430015538207,2864621438605472801,4053730089504814114,4053593750060938275,4053593750059627556,4053730089503503397,4017560546137945127,2864621454982067240,35420937519715295999019,24647768764706844881966,35422054412444897752113,230928298092827493973865526,35420937519720664708153,35422054412439528911931,35422054412444897621054,25238064575053739504705,4269788524017235010,4269858894374057027,3080809619251409990,3080820614367687752,4305887691393021001,2436495720376169349639012365387,309521907597407567254336588,4629977527157011534,4629977526081434703,543192570934352,4630230415368402002,4630230415368270932,4630230415366435926,4630195230994347096,543192569820250,4630195230996182108,4053730080645264478,551988664087648,4630252423049327713,4630195230996313187,2436418337020992345457514787956,551988663497846,551988662973560,4053730080645133434,37783435950801519588476,309521907741557948292215933,543192570344575,543192568771712,420047266460802,420047266788484,309521317301597208548684933,302267762383909433500447878,199496669594856058086798473,3675247393647801482,2540320472987251852,246650385541165439238976653,246650385541165439238452366,3675383749735199887,3675383749734675600,4269845698623714449,3621327360335426706,3621327343691904147,3549265342749095061,3621327360334902422,3549129003307250840,3693384928871462042,4269924872050848923,20852743715534617953216578630988959,295012731618479604097103009,4630230413755823267,4630230414831400101,4341991236141724838,4341982445419246760,4341982440048571562,4341982445417280684,4341991242584175789,4341991237752337583,4341991237754172593,4341991242586010803,4341991242586207413,4341982445419312311,4341982440587408569,295012731510465797989479610,295012731618552189046371515,3008628865952396478,3008752011254707393,3008752024140068036,3008752024139609286,3008763034288731336,3008763019256345802,3008763019255887052,4197792503169234125,4305953661016814798,4197744124655580367,3008767426697639120,261155133526665655663473873,290176585041610207896188116,285334240394947768404554965,290177175409486957806531800,290177175409486956194084059,229723652944902799149249756,309513052187373504032683229,309513052259448694551622878,280497946928765282983097567,280496766157000580476974304,3909313615106946274,290176585041610207894222053,3603317359604118758,4341995649760179432,4305940475467216105,4305788717898085611,4341995635800749293,4341995641169458415,4341995641169589489,4305962466773644530,4305718349153907957,4305953669606749430,4305878894226126071,4630226034770261240,4305788723266925819,4305788723266794750,4630226043360195839,4522139652303303936,212689866983696452170703740038838629634,27747218096864454391043,297423793991231611942417668,297422908439403290253014277,295005056800169633320154374,15741011936716975845384022949901576,37044485240390422312201,2436488465935591700976024433932,37044485240386127344909,297423793991231607647450382,28042366006442390664463,222468326815498380091077904,252566706857274159915996392706610050322,551988126102804,267190906926366589356520725,3981632903651865879,464018068878617,4053725682061882651,4053725672934880541,4053730070981457183,3693398124621804833,4017560536474137890,2545494895878692849612030162216,4017487968706704683,295010370147080373776561452,3603181003517244717,4053593724558259503,3332927624226026802,4630116081994839347,4630116075552388404,4630120481115092277,4630116079847355702,4341859285082584376,3332804472480740666,3332804476238837053,3188895999033881920,538792911582530,4413943299880662339,538793985324357,3332927621542065478,227305210361250248761029960,538783247906122,538787542873420,3332804475701966159,3332927621004277074,3332782485469410645,2972595670350050647,3332927621004801368,3332804475702490459,3404994011135882590,3404862069740549473,28632319499235529209187,23319477062011076916581,3405110591312246118,3188895993665172841,4269685154086532458,4269863279802070380,4269685152475919727,2972595670350181746,2972734208815281524,3188895999034013046,4269645570057319801,4269863273359619451,2972734221700183421,4341859285082715519,2972595668202567041,2972490115086300548,3188689285479150983,285332469507516692287600008,551988126627210,4269685154088367501,4269863274972067215,4269863279804102033,4269863274970232211,302266286428166768788059540,4522135245129921941,4630252435397293462,4630195229383734680,4630195230459311514,4630177654647829915,2720363305428071838,3332927621541672353,543190958159266,3332927624226485669,543181831353767,3332782482248185258,393639659976107,3332804476239754670,3332782485469935025,26270001170362353857973,393664624539062,2720497445846660536,2720497454437578170,543186126321084,3332804476239361470,420030623462848,297423793883118828311492033,2900650249314645442,2720497454436595140,4017688096197522885,3909562122722031046,3909478559836288455,538793987552713,4413943294511953354,538792913155532,36159041524852363834829,538792912631246,34977260665727725254095,4053716875229279697,4053716884894987731,4053716884894922197,4053716884892956119,4053716875766150617,4053716875768116699,2416744296533735757756079846877,393668919506398,3405114987748406751,3405128185646036448,464016995136993,464033369765346,464046254667235,464046254601700,1399404606646546504401513669888231539947001,464018068944379,464046254798332,4630243625345496573,543186127369726,547623097546239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 28072255996067930304388485922951110121212797495729546254265588429564604206527839580733596909038465818194641128332822952020922647540588805097514534890396504981052818046656905304013205265671698231670380974981619738651659293343707901573549092584855884739986630477887946210532974541617939482195049546829238663893033512729007763633365303211320843694364746407879722154683994740273690910404031440807662846723620881293647112443391211017602380351244976255870029702240646950889018990714719148484678287783049256976521121652932997937400356128523455724227108835110584162338996199458690505756643860768327030015608028427268953868860032121717061030350372638585300109198263038596153035626430807530686715902068469201005137732551769473152635537933486456625798387828764205917502116083202875963652306790425597863925272225769791746103849605546821506728174965986959766173258135444972005523837404707593486800593081145835451662828468364597938603268625967067595856567781219209017332954339601565493728875110188633492011205158401289360391174903161527864021478031791015452568252336783346076055867923989506852661106559857502033411223840553878196221307844921465599043768924649008287565676311327701094982386658522071194963588193297750116998858545417954127985078486792236372628927408363840373963021594577500254918443293591552811246325003739382898858927944404936916942606863584033853727333369081891408192077007002863249973229946332344858209543775851429137356904438516864802180509417433565567275198419263263960737262948991031154237914970561072452000883151528658144615874008779279068995195048326394704171674789556394680551299620058435418609897950200164565616627261211204787881586610374897027469633200950160780482443791932498994906449057409215949111685229779465881748577646377162358232563356223993731996740691066455116508720898309027530069278184755834460290587484089533186412569198581926802291491879843171938064040899046032345215415904981704486065015965925238183390390193860223068131760467251814161813192834648350977104793957535316917366724981691715751065199759887590878147279246195935400137536315891037656524504621726886029694861526494841330798858525319380389947950786289683548946755559227690944771889541037482207974891023166149591954459719383839921990641702526474202582119929060833430643745040609121150745075289133720673779896508117952689054168477009458384221694039717917793842261345354118600722622840329575754218213199250002235472264715255060435570079916017291380404557902781607961472438431956285070570435729658426447590840891537449567701871880685179651145824867085696338083353211673316725245618705847847000259936756589173983465304820734278868859626867589311072508207793390906559336976935536275282474052253705488491957254769833697562650519069527148379264766530300763543351236901762173145683944619655209411523006168359517777259916799157276157218994508143848258167880975835302690073064434880574371089669038145340312075577491856761732882614510430176567167464108563849250983662973240652339408512618662187981566565356709733585664097946688161871519501573831970312442342618698835256593188246105676031049318755314390629293833394205620354695772595336938385416262057582094715143624833940724600795646155083823904689995427825375871502104567829797124554501596764624946404890285657368636474438072969717533864460966881824975708953193940893211439399196416539965656390169040791187660534616373433112967746928588561432459949496949581038002271941306880832831261404672485963081125370535120552182640983166546468255493921052280266444319140666895411478494946200388794307752335087774775147069300176572957827336247444236905159939447966407220307835030523784526519805650410674476605061508009920863154517781411656978060062185984698827876557095973658547701972353067094615694289294304198295999691575460455797996522202352080581018555848598311431213445473724194109597653358139568055414727489365999900951549)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [543190959732224,543190959207937,2972734221700445699,2972734208815150597,4017688109082424838,4017648513778923015,33060582938434899654153,33059466045701002933771,42414355980,4341859310316303886,3909388382434506257,3909566503318205971,3909566512447043093,3909388382436472342,3909313615106946585,295009779490876475122005530,3621331733416982043,3909566503320172061,310729357425085795874420256,2468265076630238754,2972668251002385956,2972668238117484070,2972668238117615144,2972668251002779178,3657351735416796716,3693398148513084973,3693384954373355054,3693384954372830767,3585294140304995888,4197796888597247538,4197618762344838709,4197717728323450422,290176585041570624938751545,4197722126369961530,3724005347551064644141987935803,4197618762881709629,4630212847609853502,4197832090420262463,4197796888599213633,4197796888599279171,4197796883767375429,4197761716304754246,4197579179926238793,3333057393710478922,3405128181887940171,2297817413343613631101566400077,297429992853889096216688206,297430878297604634275165775,297430878405691025332057680,3909478556078192209,3188911411792459346,3621195377330107988,3909388381897635413,3909566502781335127,3332927617783051865,3909566512445011547,3909566512446977629,4630089687273322078,4630107283754333791,2476175089825666591841894119008,4197618762883675746,3332927621541148261,3332927624225502824,3332927624226420331,4630212839019918956,166833448200844065786312945534809814637,3332925425202247279,24499978430414692038258,309513052259184775252424308,229723062036479717364348535,30507289400954952147174474691393145,25477192395701778116195758050719354,3110008837365849637257032316539,34388766627288317179517,295011402660274974500730494,22138362821424872437377,309521907561374354469697155,149813552891791768873350216041335670065137022449284,11419342797402245934793596033161620715214255750,237952582909043873633280872766581814920,31141076592101200377483,309521021757150937992017550,2416686261008466443715965367954,2416744297419719823870529910421,252574170754291697272889155446339712663,2535530919975171037148501784221,2337458094067632117149362173601,54080957878867812100863040239127871063118012200611,19473411058685072660197194968872614,20771406049994920781076272794875561,2476177507677305785915333555885,29074987313809031050926,309521906732505308943038129,22137642267475262977717,22138362843415642257081,309521316436785116633446075,309513051142424025704904383,37782354875775055509186,37782354875779350476485,1306833180362531979692373342414268229400263,75531973569515985236720811792326989608534372482089246387910345,162185288837445656713812928911064577738,309521316436767524447401676,1862040758555222777031263139534,227304324917462142935250641,37782318842584285460180,19798008888867769306870518056892119,222464489172058329090504410,11419016083794624789559075175374240161029076700,19797721643255554416823441644861151,23319386809697280734947,19959713479089426750903495922759399,199403428320199063127691767111513945833,34978719988140865664746,20771406049994920456817099624199918,303472260102078099979122416,37045061771507175995121,297427630301395024597432051,17858592209894101432065,3801394362704541442,18287972338494912748182897054158782634474944259,20365411186344999235549302654416645,805871064712688375780014536581002279433991,27747218013295130457866,68698784434659886560415782654476780699031740266251,229723062540843293210851086,208704130097789157430266672238529427216,309521907741384206396110610,2476175087464789762311795193620,2476175087464483359207459600151,2436527156284636284518354663193,33502295992079172220700,287758586296978642708412190,309521906732505310017304353,309521021180690185688594212,229710959819300719997761321,208707051695702983958129855255788042026,25238154653643356682028,20771604179639160962177895318796078,37044953630142953633583,2198824531017067818823512241968,3801394362704410417,280504145485138401050703667,32025709556336937318196,267202861029015902468355893,297422908439403283810563895,532841946423370571170774126205679377952934398392186682,309521907741423790693758780,401540075926433456162713875141862157067537240355338211234465888062,33501935589760580106049,29371276393953983971758818305947459,19148783571140663598300402392414022,163514516952075234504828303810550347594,255111390304446878120163149,1990830049136235337057324250960,75731590045254261048006885298840604657801050715489230136325985,35421658194631855847267,516738853216627156323860811614203404699268108712892026436308514669,90256111991252292848905266222788136425848793118574,20771604154251719831275347082098544,2416744287382799546939723790196,2436495720376169354037059401593,154208622293269348842152407516241115012,490433462777733,490433462646662,525617834211207,525617834342280,3070244848421623517908958918538,460619480228125276593928078,3603242577510578063,126291589216062616503136240227219978129,268414002007379775994017682,265995560072326953523885971,3603317360409425812,2436561006207351190410150885270,138853628841654126432736118168084929226944191313821,30830530399284500837751455720814494,748369230270485459867223516515892434164279215033071523,37045061771489994061738,17710874126709763061681,281709234346018479101196210,102286079923,113022515124,696981374102783336587683127520878750480310,3763492480381408725489834440633,2416744280889203348413743511484,295012140674153098612193213,295009779274642124650592190,1339506269275241865133924959069085042948036,297422908439403292668934086,268413409549692043239634887,215212115278336835681138635,1339498958359005776103998986552193365784530,2436495720376169189110314710995,2436495719489068078540102842324,3525939765605271714498201565143,46773449817457148660468579454327747244654714468313,24498825486919315240925,297430878225529437313382366,23465807840782350694367,658847813743574397842858034550433634727905,44597827511739170470575663618161562138695298714241092178032619,31878676196247619713004,147562158191983912155955160835469096943,85080896432368170697511622321472714738,116243085299,25962752021863695295038100595455988,302264220284638547669628917,5444082709414623300058095732989744834320197785392501405695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11039390024575641958790192548896173317084262724716649872850378157727672072847549696501526341201174279199633862747178928730234074927709695724923490998005043203168995271968472666862260587259753832292424211471049989934729481549646061513457908866947793113284953648353934661035016369118687092141544916557285249551492697201518521742055897157365971224140811565113016142595850006534738791403659728046103549347130765773447178821516139824441151939920522599787894502267049563879778432212776175311326491619460609487492083487388437856741416228941750300910093811633268120632169189491339609784561936985896249183684684903648465411538675771806335445010206027674622989217834698798337770036144341896937410992329184875407301436321939164727772703298121107339230119597806681539483289539360719991851881404212050324366517560670698505877632843425385926501903176788641664450130188272057656780399731705113176382296766685119236246164091130666363059701428562003178460661521139750991501845873667068091128373612194665221477045036484688737676529041883958595112320943550666179629921231226138030077189084647913933800907964971242377001188577062878662279191074663458955276705422573423472488147003096377916013059729848543748664179217276691634797094183371376217999229297781945892617749704972708938750881951947880718620230211392902890850557827915186443773846628317530179834254520965903161519146220603547115807040683412584524818992411895434893648703955391635650092968881097880659807041423206527551902675987926931929670452759414388356269618627121777984122517454770588440546767015244289945067889634682328944392633403439031603298016198658096347017176886150587411593137312816351916257576919029789594990815086554295259535303505440464964689658526950716548538641445422637517190027344775542646596161778027473176272446794753416134553786346755601348407338368857865476516803249609673622404432356637416049320756185914804912235778522712257009153544866527004611179971767134131601806365074426554371955532062753239228559264308625652981979285931356680514384763334310929585722742806769837309194582993787756114870809368184197566401856051815887261777551206157852671040145781110494100849759710278790662369692727383354664296963733696419103716238434450163787880457524518230307477304594422070920020189516635974360982681033719309000649685844891864321804072064245763211360373061202998198631226012842985223957796078006689838171701137797221040737945786082053990125229079548974180348163083698167780172896532738975340811190513749812094452759577330410655747944653809876599403094512923090310893348376348039517066549358507522987209250805632829388817276411881304054267343739638068385990161862138598979063081320677436019852380456270544140692905767793215170427101595966026934944199796833854382340305666244977920658156007796290260146088465164754323651736308328421944288586485194374855697475055115461280528264963666859368482475784381923921357263896143580691005184527265740716337639953762375727183557070527605299817257769895177270329343926174339565565756705382772985877391261751011925062183216593279662696453492462436594663313273112345476976323950627810245096671787932883776072901512521685490103659253637810177975024044290021877061952927431313495908076110315069540159365364451107991877581123555499344837831327902451601580600786090529363180231282637821523918240290683929767197545565064013337487402548599980290838515928649913000095539713664820304143421297100293909846480592651373579994329689748922869872245073753796076021106672132310673875874685172908159428286409634077885840278898101557149426230620892455208743471149784441373094557590440509934669821)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15416453761714586006331533580056584,272037384977107919432202280,3109852876785534289533557618740,3169355006441117672391949957174,696981374102476294813105832418841096796269,2047243738793874511476020296772103154841747,2139382853850444941251958290580,2139353837858769795998779455637,3733781919438559598892255459518,11463808146936235528725071487147890969213319461,31878243771517479139653,769323143772988519879551801368797068248534863703882093,3763492480381300652298286807407,91714937419377320236682081964052944846032863213945,5709671415983358785121025303193279352867371394,25070326071839013749163142216169898,3763492480381300652289695857096,769323141855004650087582591632192464538504678951795146,2436534410725339961403142519243,2436534410724421066549924411852,3733781919438559667073520122322,736405743778259486780535860388033360075317884466510299,2436534406887480372791766530526,4100204916478988746560422623711,18012919142322848644386268525574624,769323141855004650087582591662416052768742575858170351,2992916134448808673220480033334676826513135615696131239485955158751735,55177396480658235569168308922721623362142786468351]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5587090975562313799141274070679647300714292608059913136262238559507577019893748047363519119146741665988401651873701397445190229945552835472031167127704308192537938202016686161177621837028664678105080235592871926708946647865816892808049523759538077301594398857458124244296250924581002758914030929288931646385613775675962181643914520948998845438105859621444184875312331773989777038790965673207522230460035627508769908699210982736663247040499749137257550099124245143030290430057042134972209942267310729332737570336494240136327649834379512758619267579164213873837940173527596794278961969163153067527632469168050361648360996138640341500047877497627556860695881006431247128991000045056244088137388352318724263533217631448303970914924347155876879711463991158130506522315527082528453592170999008004579068997088588620941071490152501868635071849149989361423245192363851727947469169126964964541524027667892270573851163784051164803757376051568324919303555418557999162927822255191470809477577971278971414113081077101350129052849909591151467079034893592091154224965681693190993880895384835368846077660871235996036146583065764841626830825211788834378773837884045232998131851633964573577548704101046374447134657448625132823055592867605574478586803757350484266662019945192545558041917629353309812118706378174939128566646864938768094520391201195774943146053040155029742177753103779701614002066450759211046489409641391282166902577375112944907267735976418387605769984462842385483013402677068241953294859588434833917400235976856385461068146845995632854429034422592099751821734667527034635546713070690453027040936226009147823605083137338711602331469630934451336459765232252788684798061278994732236865780189673615287085040838572997535133419374555557246720487129406146503514899448224086190180311590418100919405641641396012717781352302585721092961089955976069250545288594152998123078952572920746126002607079328700762096512611968335109558359176045301447539103708659445643490714035269480808259114639741680526011051276915177978155270845577712609011851717654579392023509502726844918105347409412489890932430024836563819444853794939321200845890614635198459032905138134520368532270146206973116260386654188220216942055178464032104211476842874411398921190485316765151964470251333079755269656566272168529017902349498186788299253078983932316436715896244787937985679385337768347490220821575068633275996153694059160186266263990143446084277902333281509309713299923937824045975683368560261008443697915221930305018483007316191444183366556733402906244063780937064038057540996634862310843669984214017984463501045493586308637558372951652097305819701651530537136987324789117831122528745025973579376548501619938869392919752644997512586254705362992767676257728542541293724267531018791901192822104680340672887071440891707816108319132619976455635408041714149114654060302959228466294255935997854212385714518507817881740196346957820218316204)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696982701139773766083240795614906877458981,78433863403456934176259075675624454696,287757699772188087848483370,31141526850896518724139,241814534634651770685176364,302263924560206647998691886,2436457025451485512928756677177,927968051762046518825544611312100973184228161343797820,927990700799749934873125081933705360225271003130870335,2198847505330727555587858119262,1197937503601701899850571788709811372964534,32470161110855148255928,3675383750540507839,2198847504445356001016184388290,17120235596810344966567393003059910,85080409585220290722954982036606335702,455773889440793453876886257,3060342538067312797528396544764,2436561007091750057628170205949,302266286427966640489872154,153468823522890191405473844596498964266445067336481,13738587661523051016015466404740540512679312163,1399390642936552188565072202977002050730839,6032575989194845407560981827958143213140768890578510199648,2535603468217977900343582735201,37782823236945384192866,691157114602432201291954673589766195628172268754392493755884026801,939895361583742079774142494009853846072929520977230779,3289506814182007098532567193520733140602857704239977414397288283814847,5885258834302968842547654582458194808366608611906887269323,691160931202886959663130194418403268061377993676001857663556041724,112545260867627853356591781190871831110491972058111]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 682486880846427617487362947856173816293105491960080897198206521031616056374714147870852115134551026232686997177655208104815190550968869231762459927507821039550430134266918607437024473886075096042309137719479634850946665497739850497558495217628150566514734426521160596494520622953419689531744127689848842418255452876798320620849409709251736512096729706805288850381052577418596351001339785203063314333755691232601117699890263689937043934208293079807321198712141426111713339524740730931613590956094460487478527142736242256634998727205635260124338930201472568439145275601600774065635479769592544187850003957191387674153985664609481365360339306400730325529060590928726432344621371389773662231626484903613984281627800254466411868243465198416647059581258901952330487073803526732958114216630443246490689320649332276170940898545731180663180875142127867277894370122220175077093068735652801684481626252411233163471708310177537348885105721967773867004121925014839491115391767090843569055297573794243071434877021622263451617000876592186997843537760297979800133797198467491103487318307714001943669169702665155584188300805661217818601393617392663019522442792942983424164629238715226034190591243490846349782320780593851941875447145983010277896033913800537840013930060899032665523097984321793059634966300100883710354109973290613502561009037032593048785204696824298750191309861686507035668363425792960846977696561814225277649410073503620060787416766577953026476752212499524755273741734183003390171250986366649582454083786620644164128906250637078841292003123752899541324185953831654831683950059919948721110629022369398446328230245145132300786175280085814352490669163797495185625463789891116575634803056823299596197115554506928920412154944649486547320887455601099530877710422089831715238893546582954543092522415193745674473245515536180125187624893416884130084749665794024903165390520873068925897903423192405242199728250973362969495969017714917303294418839314427783799432367546659635937667464163956478554987931448618716622630768518291582568943872267453637508718409451277099025164450827960010390875143346131061119752066229287331790649927678158547346141882795437422111615529362927118320306895747603770846570409107107983514168082959849193612022912725013844604727416638971681348071211831146770390535703608976802281835166819639608249977061988610868837801122298464008843761641109013839278970629871323155887903687969009087445898821348853205979248384997293864700476447651825328551489355267866605075270226539793463055514688093742514990156778717674211517142316560836982210526822571596850467530748622732820317491562124619355850360576682464507134064116405720001100428034361101227194523290913780574930239505332286678015320174089174802925401269415199494425186988589441307563283775737119038679039598903300557485753092007167401357977124082589111314827357603719216525563489816535483737182350736170079620074952475096)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [748371054382228825187600567983958966554759013287771173,73116221669571376234639780162105457706,5442024358654124405543910168389030275242572844,3675370541366033506,37783021606457233390725,2476148492572659843178085301503,2416744296533735676379334589764,30992779772592809460152083490487621,1257207467468377114907814716511390901500975645084007905,37782823377703542734307,37783453952021460958693,252563461612305571216774341843488751078,84414659633743161154322140174488387047,298640689741153552856923624,19797969284462345914264404980547049,11195779960727085505425501661586443849106898411,3535696996449567440354935979500,939944328178148790381181952506033172161932487520337407]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 312293256888908319925403017587043318802127199015406736578345597583304450358574900583677156864348236896884731828881488112728249430925845902271884443563314746468550959655756531590517431599214254801147269347944396941268420202021891930649201875209568954537937559931706137746389456904922727132308284355596227968484460484184471300351023767107672088540514986458549287886281533560442329071609226458877839075655603636304212922777793759826560275929790563146400209855056116187930795841514630162368565691514982936028903013932155700361472534894078004078798781420572920151075452919267487763508185007664077641544571162882453107319153489720472189830752046114379508505076633649351008502789200465830710749487000812909457532301015202082106873236041299383928619784826261242510426596702758340929518348943735450581278861411331651769368485107869526196001134558334536238327211378004449949093043415766297882051147667058155460421517175057522565473327762898528206602411646641053916386699309586436408185058272327318028038508554413238755461521922118812564941181257498006339855591612439183473898728637900516225663081019096887493862914226667441694008224693216923959769745635227238101947185538934554070055558651234297659410318823968820800436656474112256974124577946543304090990001191306434781629749960178872494862753818227812738443683178373261614468186774103562835601102058774421143562810194029339945107606369621570358540883013067648183757709092358030871883358479409667360345872920041544817106765599053984236340001356920221058216661680733897151493665773887643336185311574745240645286189059525745578462558419303919314716155649936883365108999134443142420283800965431790958542877714536590056587632033210975624063168135775257042055217472557165154335994657785734406693819962129145805655854045735260743251296253362883963414456202690229755108001919113052435968867763925784923660011454259402291961540517473036720778464240849326828097233210151529306603335839366751990558506802054195082870743273403453222237710832144390592478007961072741087114137942294398448975609047638335826255918565584900233685308058139866153854340754525276834479649717495048219839063004208802766859794616163568326348770311065263898237918708339932379289656558319295420488951426190501601160165558986678491011742105585884811728663349366833045099661545197351951874464225090978472211527880146663206572739312761404876881075599388399275506024226716435848647788058634783189405418570192271124073574504098453044610750675138204291226347731197651710744659136086637579663801601371006127056312429277412552608825903687968264504721458539978245617692491464756209173217475673170827140981899513409650830793964394558297901885123233914582918341593676970118296083613261734714770608267712561989561783210164731019322771498177128887587464014487961303166847788618592917102442904719551437908130588047976436849369023277573625873500)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [25962128096456232308585561372671502,939942498401482510096268874830418639813434381245005361,49016220647291756420929817388408294912754908095935089013079634,24015403058947364315243420790767189,24989760928043004819142583093247591,19960258273060838623463327134334569,24989077512599129068293972283932295,280458814902512232313536405071381354152467445838010687461037259514728286174859,730412122262674009729209320811844995700681570593455759,10036141210405521432185497600849640039679704754,2198835402051006174304541556463,2436553755899925141927996178171,691534196558607056895488270817692226699014,691534195585051395920208090474817745043259,272041074794264021135146833,3545662186444177354273383464788,10036141210403493102060808165354369569539407701,1328595298188538749766103072198950656950106,691534194773755014191992912700005749145437,33205760817673542582111,2228558065387196072780221923173,50222331310073963800209757977373883731816286173194724207148920,226183371904417674147710436651362821169902328228510562353874412074408841494411,9817587571283557922953987577659335,91353888708522057411236123054071840749471377833950,50222625779724755108459522441924976467652193048454461863673836,3370383363174442548006915251857110349848636355233314024679373265616895]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 76423593373234981761521827779978073659681651864816554832338151579053575816759481407196537079784884810583686465084741532388118750348708476228766709470768516797657941899591373944820971773016899670703973777971447169453635227060384102851540436508530792960542764827857902879635836316191395532305421824278163726742475188189571446341810854427550162335307513608299934539456574479921115295010179351818440528272669485989516194888324195091314276913639593525722695072402025328352636977502137162860315622943072367863084142277156068754619029250033543083595442620993127365960033631892090967230683702778942023592378414263078712413823754185752162152018644031325135770423986980348142688169867843383477018531860883526039748238298632618345637465117705139658019975757922462656169157596128711173115660237823219658229171591186742683272781267856264987494720314972991149775551801597221303443945515239143996870656870062233930723605340029997760991165302577773460780311766825177526465565158853212706174657505248989898512901228546816738768690505136825375196072394309605952322289875818826145095963779634412101629718485671965908436490799004803648057755404101637114552829022023146155488782897593437091006303751855271576300417232750864944820528671895898189363233555841236161086764688456928073734570061531252002358378203829938550878022213098249218463646274155196045596361776839807471296337318427977269669699037666946218431938242473798570077966979420269244178759073803303962693344997052003108506914638311656564606005858843043238800261987838658929029698353840305840398990980455048615059397155376019363883776730064973552123809984467579449836375729777984835520885833783629727186526734806260679668376753387407282544664479790534053424253846530824415168022337444183134094023720759971937128050263261508136540772525913311140551928192774022457516791093672728247679848043071500424112382676657812257135436232600946744600251439588848711805030497431325442209742541926021449438617521687722808205961654512596335804305358455149071278851536999887656841649531049580346739500116046822368669737718509410576888961201081605905576722360507135098925616082654289614578519365310387245770066483402725198314306356050236754420932338090595735350094274581448153249174314027234097570580003267429528549326959240782370410135723721155252115986655910322365081462753951282055000860374185361692992869541691174829506536692027866381688815258582639337719528818121699693271682201189691082229553580961011502660683725234202006989329354542822379585556637276257444712989396976541295685395858516856522004467873535927125544010120840171434347485590716143347724592373426840415627899672662635729053841446427795793816111856728476884624888549145167512146829452917162179999853694294748965459232305830436775706966815544600208435024007998818238799141904142946594058784692819500354912177149854860824782615542754369868405985660609080767097766339550427128354396447873015420188918422393596444833405086830352330076)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5665053592030575735405916436074568229120196634,25557093993970636277845957253546111,25475914821029496706332161861304518,1225114893848082654060157246701179809743058,4288371794185216311237523882262,1328605932012505041182344462561818174046507,2535569613867810075644411986244,7601824450659364223161681288755792346418548498794980229583,24989077562165678022353925388419536,3525891407391751389027144647151,10036141191128956758749309005356921110815228413,204716446090554824335734508443698774526,696981374102832883206425746529584380887551]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 31605234590667719549286226117300885928902329849006106814915939043682177288051153443057982058112237169055299007596600273571765070447812686368055682252611291415980599387831627894205902109936022639717748601574622218588674162415722562553388713623779433764641380469665691851939987651869594201807948546641756405838888961479217464742504284975296562181478340024629348430636889558494564986815146754838278152403179918715589444613872592117847627240136803720408355986258735994117803210250293591121814592059762326578468223956998309820490501595947228888352156922005975044866194465920080277929150326712183985116220145508498297826793466089159484399253164660819277975224178063557136258967348358609157717271700452722339321020586963884487118737867957699881247855835602735911279982296833382800630351031802379665486299281476609400945920175850315299155018965187255801006471239278837502961517625908362592352979560285202696893435828754042858392948547239890534894153231842780132487178635976676344266949846646157079718686515140119160581473965462744553527417200835594158137212690841838732986853859954238952599268972227201951703702431895641684862319542061786810051281917222603862894350212540253008292810522065334528034880454734924490538538627581106162133658436987148831742753198059602680143134946383060368273853142602610836534869841028811290217115875231326847291877061082989970758086149315130400815037997662105357761528776611479782809426254457876496841217530565589865461634656538619867026299094069622327867816385532571188255916319136849229425913428867011964292526607840291411190249704021967686124432254574977841447080747118497029073135976959223490901830396182691208880348697100566774278735674863065690192363272499714000597666582228561687004192190883710519280839802491443840865804848089829603163090739329196322190001915897299198683531523810263888797911950704583357444566595205490579823609283655189773529386744111062817437648574312907091297473770788727173910277268208185863295005245882243860731930053110151820506776794878799998531065332720108220727599165179587018875129923140302378842209208925277023500882392300635854777719853371055749852605598066263596394015139497685086244166136633532500589999637358834332556962438452230022683092778708190842495190308571780268615952682272662903541418322718815428988928723172834449370441117121149691631423194739020824850799964471695739333035007111996915641668227134547844698482909638425561391169680843167055227446570039079897362614489130416074376770772247823711172506094058192398585533070161005088833456936304771717585859175425811476873959086260500580136071461865414773174639448497098670508186166952277531029864704827726955954254472445333303064826569466210984775884389436522610128744515082085478790486611541844166961409108441254961591672523886267634701971178265189688354648182178866558995268081072957117474735184397)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2416739445923920648079997682180,37782931477288739357191,80427705803212490794168719457880064521,3060342538067312797524101579287,3525804365470518820070296273435,297429992853818712708563484,17039108837282380971061574783131665621480358430,153463247770352723202382241422094245039581254468135,30506398122813768730704140727698005,3050435381234500951661737722461,309521316905196859664515678,19797929663118384279347273222734475,459410555597603895490003596,30506398122813768730704140727698062,309516889110017669915689679,2436554958774456262798872363783,658573108171346344691575324174526254298072066079114004,10304702164986902995967419068760861,49016122549607246685587675256762082684525609712370801320051613,1822462948467096125061457396640,2377073388531435446395594916771,149550157653226803675817217571165225915,3169280052597579701017019171772,14273478836661114132557851266676126820638671806,3050435385071477768792365122495,696982701139773766083240795614906877461441,309521316905056104458372034,24990355139255811107475573187593158,696982701139773766083240795614906877461448,3773396000105323967916474647498,288955556824775949546177483,37782246776193080771532,3070244840600149985260215157709,44395292802270321312020939390932016558289597547683422160077777,13417653935409202098189353618712127593829520728056672138148185982189399770767165178857,3181596263383683815870646899079697021632248527314641488817693406446577,37782354875779351004146,12008424557189780535523573549646835,625321462980509113523641373535320662393052879900675690627414803447,231608917312926070545236566631441402138760737704943459871227392793487105508351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4370858141048690707230884017818642597930553976427116560667036822437705245257832822467412028271675290553347402670966295854328794494469826577367000219323376484821125422176613275286570471583052727067537709275875061513285978377969417524909968561543212792650760547092173565322683045869436930443277719003178147446739685478136522605891019446472615771768410512417924419975000335232890334890077954036982268238824303157775723900285973235267882531341025876118205767779516367047172548140309220414754531869409480680448597547038894237047874266152150790607444860014289746352748714604524836262622415788075256067398302144673110395865592352745823299428429039034792644353575293893179040209278096245766975434292895120248704906114545385842211498934561464334964651962962308483681301769366796627034693325034660022352136794187969382783458773264475578210376444619662539274772705941005539606119290242374833623254892077163527368669453032117312049983362024572804183821853363037042006767426560203494040366743618455630016908062991480028978530938504412304823928501369467492854217224823284482454496756115263521678870375984061527553750405347876943050856697051598209958212082235432699882031969311312348711347542818221133537479256500436287755086363801656895920527784004375574917761927962808771803007387868274368220046269562385638299754126725663917030319528492313907764876234908424595189856445278241534250654251219347389390053273611091359435969221632441387623214748117834485457300173303525860372097055473627038368065467523861536716178904409411326296307587247981565608478252514179542238921157384266443780367355499060196715507259792082798076022827853380222650120728817740006731515444298952167411852245944081157061793295529221654148987393926066975078659597957049939449189533025926714358067838378989290676103924591426338561211777121592593111607885541732301025005268960070389480815531060705559531227433030971314465839452927783804074878545468173957294455262489203447613382395762057905763032546230854456708765601064580968983203777413127957078140072104999433819395909496694685702738662158450015639465162681683418585965151301457326164364208254905940493918607513378837138427834411325847238395192906573763135195218525442003667835399367459079852912151634841930839618993955327847025026570959817051586260451152092694307957102950515022436667632142739935548740593221612865217320792380300879138052976182701954094498679965728639201521899132458632841363095512590691799777150427575685075510256402928594095843342235052280414389246280625054018473110505192995097906762908091314649690697756336683566771031568997122433318420196910374223512176018782151250571188625448443560637331314594186268397019239678989311228778416522748157958637524347740538224221257503347061197104446775994770416706732883475247144850529180628263544201315139474000057544071155608935604357469721211067991455847931041993521910091841129325587065870761309720594561961853605509477042606318611722811112283761637964293326659116433629954010002841431321978739765995473072190526971091362253001493013728786784352358)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535592586410618467304263205940,5575845126176641799126768984643506783912674360,5634872413822943222331341335627403482124399635865782433866516550796351,568745559995622014419821529720325346562650132387251274,3097896151555971306167112138118845267650602848058086302303763352015380159786828893,163513056143124121159614657041533781096,19798008888863045823490538482320489,16345060991499331127113815935204502687167062843192589385598454935231317104,661554934121471290835031274534406763714325513417704616,253227832181600997145790118565235377323,85080734143412217483360249268320093382,37782354875778276869367,31141076592100663510265,2047249720319806019946820199630506823402746,7181662174495921494409472942903916176752821500,422928219692535506538765223355387670007529337396734961999502296368,1399395300752046166931318995082447475590478,12692512962977993606507,3451175975965272672671575652324069003378348537655478471056861168584069,805870400098690483322078084677472139265418,85080734143412213646149181190763693452,661541414026944175814434257713441186726552640754206117,14929319335589664616330482062476717,19959772941321579456357981559211438,1881891328335020603547405010352,39315717586193324705816771368717365632358654762690365704910937297009952186,769332280611831998551412647743728927135714664342373821,20852614950425801941496534542271935,3629323625019738754878820489294029655696380245292983698885,295012731510395413407614406,24647570445781389559254,19798008888870721614685798092391895,421295772389705979240810467039599710925149198646973868487325009378,153189157134418591555603402604276714975047404218494629699731817468582771060718103828547071]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 605304766025945422416774929483206508959977492881149933336169880989134908509239042201510482453826933829685717764795322114756807789800338747097298789198091770695142015161524067928657176485390860036322505503105014967861839180371466683113103332858051486737551088127234298903053344196285732095911862579934679921051078220906744572105138051003939030556768782082625109474472176275692719875758982433712045425438910269627541067841636688719080824075696148814352481239297122059913524820959383406395276016201551898822461624524599244965465134360865699647810797914612500837610449742880640563850060794958420653832270566609362185382590664982696582848279002399406201488058211440180744004742287352865907065656341191543758226583435793086456387259195879220042031892964251978921186293950135511166708558419874847588758063981266315656533915533019592192824724461257066247416957408575242305803025577207974183005354699070391417288378343519918115573257346047928985206534346598914189782248157079737687031307364442317051262709003624724394374452712648539246500430266223371776547868735205503888689889564611278600276606668209379496782715206874138172892039406286767099777700581859900258610646104895961025997797913305522623368071283128063799308064476296962954807334684450798772659416942494555644120416055366378113606845995109813823297522740633246111211964384587315888360841104418495328815139351025067797063808141623365678242920785599850598958935907121767971494253305526686887809267770833615842124661799305482578733798391345019877555369345095452928260625745847207342849108233301486655796127835614562482302527707347164689980517890116483758514407813125530604229755423545781604530625249956467223446951380580242919223548032591586524537775431358320397528766854537851361849602094620006942919729305407017254396319806453650002385994750657371077712363474462550939496658198851284380563687327331252354861934937102642895483276977038260011255880090056528663320585668611700589368348317111315595827996782940879345806005222776408655774906799568597891003134531020769248480730762694442536511339561966008543686668305795032420752019450512340052793448864842213248030756451100732157655257289386563169375364016699171109947291304434971366416462065015045833450350462196752615986172771999345542834277324707663768170438690928852645019294358871110106016294409136165684407196361319520977440917672942423292176798808030771186750962716170413591117718969591678269136566029402023152999718234027403138968722772652300436778003940351058374722155610019744888020886695962106244540865130072238503858102617576077378469370285527670854068213072657138081497709002221026440841922682528402629758142688167929182158999944329417828292925680897368095124061722562289582103026479659391189796605576209401912723299857624664651702087980438450629900504948534364240829596421880872639228735132957578818710675529890591136326440795082284096568547846408749108422534744990113936867122412624218236016256453460428)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535530923518062862379751589505,3451254960184024069611338896648880067331330766438744148349746685068959,309513052097268525870040818,421286129878573316627444320563060032000178349366818337221684020984,28041375126547333859166,80754567141960958961722931849785301070100399310726,19797454213142905830286745475499918,229723062540966451398526864,222464192907110905883674514,2426592200061886076538619447188,421297580194921944716959700479177104185811760996466488462329792406,28883785507585421141353158126356376,1921510246181271465479504152473,939942135747167029781073443616701183258477543109871516,45677368190949369993752153367073519962155180803999,1995246703264725872961528685058965858889094232269814182206486002714568,243558981751108575637773099213661610513080376554818887109864900602,5665053590039167630880980827169731308585437183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1146900327439151859793589290861257191970565640125136815033360186832983689030678745695643131874249442121528216810619220320573620404928133177717999022306372581368181676697945609727285574113611369311941370020350431976265065956191471346498101365804832326299378458705583355027335403923958018174692354113090838831296196168321192908578879054932002549806586950196455522421435089590784910726838933420380342068621441181927993626589301399103982070935588936585264412857818312296176924101968391626863840408313976024909736000484952707906753764701197440025888444647486724218010883790748430432817263562540276126583248403091102968067351338456094509709073651464312793077696236755938797071780829025471094164213637664163329106710689076938466998978697527644233525036186828286682051376601838568709076868148508285767298899170665053931008322279787152824281804827006918897654866650634725778583975416210144252717209153828474110275316932393069344150798241625115791932781781545237622165630146463442100897258842228171819499257125776967313855096573953711017707931187412326320635107161276806132918208911738538902334821964509406741057780332700783672538863936726416440652570273526173798655393393465719797818038109498860315267549362593987858090707685722662724999774355874639085051277473701372537089034379060710329414396692801295222978862484961143656094801377540714589912207501379237498199023588430028035263418568816312211346781433555249199939779454442855207857971998914902294693092169643068275181634606842388881723867132072667836752496367853262994566077940682050855430612437855307860851992835508839507786066162652182589717517085940204935328635962197320748103648318794979885419839428956317168337972803399091196964587910087001445979278944222681298490695754682137675483580078395355088609750823751560632711145626649142779850929817642236482564124534311949311267847662381208085701809792880152650647513959286282119600318842580077515338202693818345514790620061571803097256535673634011983296111255260994934571908490924027092947138251744979375495118287236921283520720976323654637360187843547594640713435350587537334731554808918013024138897359356760312102260776084650094076619194698520580074649357768937465914286106768459604853455411150888676505402132868765863526599400716025822319280853939381642213492286296530659230510823595182141951597574544354012320298083739654314646423621339777342968241144900304604111054013716192998747979067495314150617409106103087337911803830383275222044604315373343677845044136232152168724923476134106712718208414141844700903194751356369839042286346701374165400844059279273914542909529091514030598520349294746695923160211005747636824497573404920535870785106159232677759310552170203814927470726835792870429212804537657526207257179141018184822055638033015583702322064224228004524573585978038084599998104333901423260565189417478260727513289986947501381085836086364)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2436534409839626010100528531462,295010368921859365391845403,3773388737842498116879488206931,309513050025372972871338179,114094819524,29370167193632089209687298455030022,443031206943685116730351185016928831139844955873135069,443033400355828878690989991137654249724102103731718635,91354780874484156827269689073189273003585742588399,137392305316247615877633214547828922823373548702197,766339122760246875732616433006147370590299430560516602,437658513033723,35568889702121206860287]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1341989087650274365293902251277310465720597929442813036900907929723285918321634252821795640401353603080265734533961950157284288306212767153363342263433213295897225988453876761695203734577527969136857359909298642707602159006916259354724026844642293626866043703472172605192141768991438258538982935692950014369699700635620707171002543030676461385946054061737190290096263801478838833320840765446973102364483312345900315267509362930810169399319335755819060901360139229248425460159912665541339459150460056013363622020521157180620791631093969755558689436177116884409197583043432162844020894893455817525973897481624558651936319679833281750297163562663919225638158286068618006730220192668299052297837510277623915971504766827041604802768933052182946433989057157528890815721146777651801064974613263018590419504537479534540853386258081231444233885524070811759386323020423812468775798903414435111476893060152304696813919597095967059510309642905953098684235536052895152443311088359320476312257975436056374238176703729308797613845189900206936581170677917682988543213452673067718043648883531142302867107818353702301913865058282129311381795761341696628274640684171984910188857386901195944838956345551370998174272625562746379816212859364785657909054353675267408500642133916199108240468931108251827188909381726989894140211006993443022058804648203768379680347302766239126850879054004339487410732050970264743972199080420368276037378884452762999538036128315413387066763616999631817947460188781547377423201483394397206593340501117863846789481250322627130893685427264389366737273843815114598232374270320215557664049512346067640754070373348579938477311373777002994062346532225440893195162216506621036720814321156918720382460988763005932492468713787404712899945008800448521291548650487071304716939410502882747931730637911819897724577592189625310897367150853371434718509350790721940720718493093484380250122153680247471728871499862502962841986333399309593942064257417076723622428404996135788696188621464519250258631499407462447936990035214530596087671225483423264841126256312066808823090262755471887806973187006341313081553499902627737192217989181209430257849291153293809869159681930370528531587439554336879868292602017941622086320883041827279378408277944932542095961241397382872224083181667971699803293838091637347204791518956232580838087971001041445364905198597395333261461696220439547757922146659264510421338360260004862415154706032708538336420280476763115217680662670187053201249651823874084848759312628024243908410691624297541413503843555300927139759578985978607838174048243311760878026413786790421115934342048865644656073765481249718973077588205173944182611832038314080473407460499131849342468671536830761191845440549820932610155500794061416331311765762700058081874010159083252121234920793156464244242259408618203501282936682125531235943182112210000957676774003587619232432127900403538336408)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [37782354875778008730132,50221473052707606506709027519795202450205086356430357204355664,295012731240249820347255415,2535562356475411121396685490833,102285822641,3595132635038597076284818213554,54080957878867812100872947389761820163519871371960,766301850231135531384931726577674165217605833290730178,3585227905798224174878352132804,696978715322273223973710376501420252351226,372373503224470152516619070,1951195415844949787589329242974,285340734387447644272872289,443033400355828878692612623521237009049673477320002472,296214868171344270060178345,3629311649109947056127583404437403788689054031082318384047,75530183351291502336739963260010720096397211829748293960649649,2476177510334213595597859081138,1995246703063858596475605926203062800523068537865049962269712140880823,29075293457424326544336,20771623987892996181564493293898705,29731321029508686283797163249151211836939107309147865603689438,29731492731867352960147751620667257451510686082203481268866038,14935927276275801595805483493381527864999567922700722746362417950887886167316202408959]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 159697584873327045369011465482540995713160090202721629902455241935329813199497925397728814640974122273620747430528380735791157909776318757890220608034531933556286234503944946259106686511176284566008661052002169669489725340102491936934068289485228970865634072800055726720221289336670715075632483456049287807249506081943843806894246525196673201855010653501539976351789568689970245789667557891856817342526454647920540657323403526851739891903644804938099650938565858079784236240064990259091240861007674969098645098352165717019844493633350068684141785690547288033734997058040591336672636659323493184623702268697082532029334467647316488087625206423571577397613133593394732285074172992341765945927867830287897828351196744219389206949443282576630163968206390407745470986520276261348865086417244233287676791338035761743717943132426605107995573353891514263421445436532892382030539142635894273191834752966647615431908342405540359397826117758116237174331719568372243824958383464764734822529652176409795174531025470515197682295964769299903388820238071743476995205455843963257496406860343498438427388766389732486750025564416178292624626742912729538716422271603720799462293693177787420957245329955035275793266540214891752476368361815009815716741649140673676422573081656424001978139742452681918286241774570944519526499005557416455061980147386215897013133969950805941467014656973906023155200369465056671380084105452946014700299097563760362910803538824327378672152602991731606331317179554308360717391214829024255021356983543590779430780569984449690042817072508146653277099392174036279279669928942573550555771932692371744865602292000442237429709928896730218309824842156825493592415478446359249218110323600364402695491689288905292647936362397661146753295075100422559535176671312586256695983495089694211146078750518047119117317632856849587772637762055711098962255095804734587496489758708309824371304756231377768389405730725475963977004290491369767301256916920635171528014007214881432964781516674203948802233896747684014762767085529616321327963970924185284050444849509063422313018516078077198265756091683666828014131023501810714662674226298121085477334264837260985930217955531436125633008703102109597838131783312021289926858982808140073904267720345523942296320042878696344929021839779362521040043963630926805978991572982684513494376423446704022512149983339323999101315035759883944443546051664569604332740800046243890643770622526681960401704329452237110840045571857672116356504860200742565416797995088140537609048528356378529253419597372301582391744507981264097892700698949689034638271877597356333619683869046669715944795232369979197588149728348987316549982036652712289444296414910466339806783894543054786000252416112805704146290555695701110897033768563089240682432992433782166118728320906746885861342750491795585639967749057495876934271797759102162006352550475725809235333381296478173372038364715635113750326)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3773381491076774974134491958289,85080734143406171230948717427214666772,19960129446289276675319046954208338,718437676738057440512814830068476555982865734734630004,696982703574227486886285674729599640456334,20284826350367532187106053782129809,85080734083956028188793194526219586732,696978715322273232443127900230069263682749,2337511298315580491887725399230,805869070870694698406205180870411858922691,49017495779374420782250004402265601988552432175112246933769417,21842098019137737739466,7601947213513026711734386975158158354252801976834230373597,38168407880757233832119989124039753000454675627254240210898191,309521021180690181393108264,24351954234409974254889,51628868163033424633290733351981408308892178735234075937656146,38168407880757233832228882804767841593444730139744227883273562,691536853716722482499812814089187341684066,2297546650991875411749329440806706920993032799216325255747356715159621877894008187,166173459780838647189238670690522647935,45719567507932053576389973995753777283925558251574974602189381280044338573,127329927430045962176925011157163399415895114420929044356460038277201404276705180741717403,127329927444861008605057693132813578651400201481947339932761399904987901660455013842734505,15603912418585829909495414741288915468117869060601959736049932346087700310023323176376,15543204033796510675277490386450979320015844548334453121738727361796300661090591624664,232515972492239450359483845716426501947613181391056512096582787216384084332018,10385831797360127242582434807991799,20284747107692889311801239791914490,49419328441999380237072165003879471266520348519977925110550015]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 596593807560666738329912372823805211094257676470487265216853693304828764179802956509693441906106170930673845929762725728719368783335742184746421316048829821083550929348102941879374115819016156052377020010217999331929966845889121868302701040916428580690934172498098590588997005807366993926102095736609323305202819259029704427422471438740831296243784315391996417732666922299549698563474299883616212949452156394251799649430879329264605889165194681600879454287251125277525104786499005558463079150362133247622853575619145496338895308266171524918453564078120867853377263655113515562513988629017040336971640253373458279129317300879375045867832033988746650572668921677292927501537364345402187446751650856526969309008344815582845434324750462199199009550560946972767126176984679762876446191029216944734970358908455690991215247586243908494369224954130701216988850300364959349746108754730270786023218332029954095007120922010857317697600470600401596405031550258284544777071505275243439340953318346285467311601627666736750659623045477544659970530805102389094159587232266912067194355807149113635142421795931515027689939218872069465298541815862374275176364728764555405416160591440244112511354383364788231371702111908473664464206758310717473112695012929139967477617474432112830951616105595780497012331816424440043562869853394419737369510536772665058212884500864983473666828893821203311714866606169366932503279402248472959234453630459880481496497610422541722417635895793419801855284682796902675746685084366889688695858899188213149111778850745292653727334749883673841938109060872726710782613297807804539832248236035228205890210239131107493257526120902692898937941463067153233165402744286677806224273467651639283739062314629698915827019219964339875062580380105540564035447892556632348166615106468898831767415207503381391964337996440812050617411390773715117722671324637220434669922855367001451960382465098594546611421006894897044658155447074494691511111171870672627111677443013346970083351126494202107400883746822617801625115568590104516676349585558443633675598056207763829769685623752976380429757855566805881467620165858561808691148102944825753130496287044237966781968243936637156954111568538427434758474195995795947111641389722458558402650749216367159565315503032592707773484529709088336344831482446361564296430943352698340805838168642850995001172554653704318205679867151815272456109832632752704058945735090311268787847429173865640877573279539260659466101051239128705225664519364563164431351628801396205499280545293587925583858505876971629995932080878172819248676611862967099349224022079677915829897392809595619492704402343573359872438749894199321067240168487527249361224489797876851887221670458496875459999521041990204766259948347145536298283223968997261555848789887807449797122476814626521317499372505028461916020424114098528560541704215512065361722654028606256263129)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [80757064972445116051681627206023077759229801451088,769328622486150088149852582042816308058721360137866836,7181700286121016639524634838931841842657807959,86602893115806475271250666757993352220798280978010,87698885539317510134477836004032487822651718291035,10705468509875136756997244490109500131973713500,2786637971638057039739475340762150663759215926297649717670470094813035437493112413,401551325669696851324202817322099461681865021216270807429125426782,81485764122553631921499752062670274252484637544031,48212751625151298950334180726572619131609012024922622043016803,5542090594148460661234842944796402474207755916473988468329,49017495719494505823675571535928167109519421874096636219543146,3525804363552057436403429166699,49016122549607246685636675917598697823264335655840975942504181,550805628423214031664145167405803391618280379261046531,6601537865124780976344360363619417960989118420,6601723004656956630626976664114732429367758805,6601723005986184626411892537018539489648103382,11463388904438680978910055079581645876633718743,8252081575246506927233492171696803223444410328,11463895259222167288977763182939382010816155609,8252081575246506927233492172093122190213304282,446454606188507,93912185362077538629840712943713346703097670324192,93912185362078867857836497859586250510157950668773,28041753415712228659174,27156814204506832850919,22138362966560944574440,23319386932842583445481,37783183533708445110250,553787821309811365460707294555942864464674772833062891,553787821309811365460707294555944635514237635095613420,553787821309811365460707294553525012825445514483650541,37782246776188785283054,37782823236932497723375,36159041238945516769264,454574999821000794426855409,5885441450033184562422132857952822849983172968266874146803,5885369595302419765508442312611213044513352828774056382456,3723878398533656423386828165113,411053227052551430178754554,461828554846783757162074107,921959449854536808659434660249764417526932510813900796,459410703171490512589705213,295012730393408147817811966,268413410792685548447944703]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 98303774316879668650400882042460459480209177367288252432470098665976221034567333521467773106758085186693405853260238559735860405725157201945362066722011761815672266818944727561049142264854845276142272716832691520372408080647577553033345151137467321794437929936172447589950227085523428297200241716518408000651630971252350219090995427593641304519188744927846794478026284117986628408715804843146939003907500808068754298965926113817705817888374380400149490829396309401674377519198934857827406659183907206565914932370971194448005484194515928621901772664890057261252463228857891734224828853865946361453010294684907512057057035702105158912741404920341817595836186735184831483849736914857112256722336429407991860615584114902440640877095083214309904185798472317361474977069612679736300806577633372806567875327667256224123053092576811569876010833872534847970944248079373327684156511782856718967415437500270855418263062559147595158550323314495698419952523459528732407986142517120174126013774027140332948966178168774198709667174398212667523522386578292576147377947388406515180527532906271372921505537137667885346772007488115208933315482752246315918393101970822532476407891740507792660454744357013656269065315166474993592248340444670232857577747086922710375541858921584149589967526123014737664337616608050376157878618643971719243291507863135708285795461194679213991736424590904174970577438308713342062794386707332853408754458749581834149855969719465387611797288931189776759398593258240791818957599035651122219879306960206060546419641925078461860904775280352613553266528205907811574000270079791886034018603064271199274906547950163098390409807406190065616183777323533788948540234859038275034090677495555946136064192713766163556244076156496522110898114093109982130058798896080746087078469443575046581658234011945394165191886400630132818958062349066834602325433559612534582712026474201482267031828433989994215557314774169560209238323901847728733698955460962676405288018401488838451077190356282471214669366653619722201185135002213555077025459551361070839652446638142127450351029207359475876256328006503877481516680578930742609148930880612332933072565913845918332330992387852421799328774358537292609666992444249246950783247436820834045909436751568527334756039429744222608866367472940384136005908564014707421195561879881574641799133887052580756190686632820187878516199994394659341389619297663011115369839783706538418495781256519490654545955028658582539039608069169754407681391645265967045982663194396206283322677189623207610904344708852764264193883430252854525514135180329788172095486274782432314252351259456980659263160735258959568293573094526446037598743104674377655042756683721064114019754538974972753130061527849618476085288243064471902606076021370926145937362951916490741667601980177966207617509695136990921102366111686499920130450039892068746207537659711549864233812773835909073094146975632557098478696597328254158983322191614258503602225189866479033236259303292734769251472445380153924)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [152339707363964456038322176,5885489346362077627920128378031901089900773665880027353090,33502674305455872430083,295012730969827117337169927,309512165698624911875788808,374785747035486605189795850,309512165698624911875788811,65043424535223191614204523661028755296007226314764,1257819624170995367112986546189,48213536340690260399562580686220233208089635572199844053962767,3763492480381300652287548379152,3585227903141820966272092262417,3783298312083885018863823179794,3050435385071423718998961737747,10385792165138046732327299279278100,443033400355828878692693733351401618191464705947389973,3585360887933835934052590145558,3050406367162404153156858859543,3050580461334937879327292575768,3109834743340997956659300880409,9412097807730112050459514830999578,24341238808618049698204561414705179,394967700502367773281589165025530401773807442049320146223210876959,20284846084862131555655709886140448,84416120105892372283584253660419346465,243560388459511239919173978875189858629221524237144183038962225186,84414659633743162039783881108589170723,170161143728649434052584973925286039592,696982701139773766083240795608309807697961,154873074428072942082504217645362663466,85080409585228760140478706284349247531,664309613363294855772438741512761229234220,91353665804502619612698183168443900652617800273965,13738544102721141316718670392890527277299355694,805851790176335154715468346087436912087088,805851790176335154715468201972248836231218,6601537865124537587429116691382472563833622580,17039108837282381347396556389648739557519085621,152339707363964452816572470,268413410630692301842305084,29731492731873930297416790926195219899428908017067076545859655,111410466888,116242305097,59768639823892195725387,37781165914486098055252,31878135707108065431638,26270433493932590256215,280504144097781209816551515,1125480493959813538492059295224701591946184726653358173,459410703171490503998754910,54081136426392848458318326076431624969913898029151,372364058473490014717530209,3629323629404243694095449934976260324683927094568317538403,769327526359905739803701776944466708140389594129420394,84415795359503344080913024281377493099,7700008933384983983714635192267377276021362778205101838444,25476578381077777736302817000902765,942898017500541464233979473214040418759081000117915759,443033400355894218888749634492734015347422522732630129,84415795062391690023323689557760495733,80427868042682279969279857994205810806,85080409565415668241176032075117285499,14005461508247277726594010900716997276995997822,3733781919437893022165328908415,380167636883377421312892628275657880418182471426560128,10142353739550932664294767337066627,430396040382586855653429381,3595107238298109137855052173446,680645826161727553104714243348733505753224,2476148492720341994321621110923,243560388484025174589259680378084633792409102343325243518409953421,302262449072818556007993487,718430368650307335078229791853063420470156188451786896,295006827435302360934666385,3367435082362934448275235426459,19960268175372817058301346541949086,3316468407760031182256326714239195425219616121970139982330258692952224,48212163039102340669888704298969257226246705139935810126008488,49017495839245568960824462737614512066698186328255237840621737,245441459721550810063753386,295012140457883555179679916,921945929537007682182582087241150010409030265196040366,7552581054767166932439712458659690219783392538449452912816,10385831767129455318485248510841022,921945928600327365238637938423651040835142261079167168,2337504043875939576551383453909,394968504143197014936983904551979711941254616286300917919852187865,805851790176364865276410816909466231689453,5149628053998388685902975789533287305725967106611631542517,5983581033967316428331325917934343400968033934720164090237,290176584987527429410312574,6601712095679955379436125325814859184028438967,3370338930331416888817545349703473549586415459440752339417776325054904,166173297293813483037523524167744803262,166173297402752206494636988358867734979,295009779274642124652564933,375994821654145085757936070,1361288994192081153044988557048164598043082,85080896432393561387143131044072837579,10385831804613682916967308915265996,696981374102783328121069743014836098224591,54081225487810194468340738670698856089028916072912,122354630691138054550312313685047584730929693974208829423504905666170610067931668526420479]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 5840462101319950470789520031557651932034014436018489509771125601775992676682510183257477687918783720602905325774750001929742232680086676815248572916599559760733018119373541751286633747839158867660629624482704000481757336513079283726581979135296679083411222107748597053542183762868289034755773463741644103951859557852160402845390620984503435506259172361451816694468623416773446738384000138300931605842092164421094087466140629784097936646696861773125553809205142977994935192882389154420790105704358671831651181304220240305618597882339862434988986990706517860972653402105826314799723256832666033163056922391934267978964559183953827606943601154631394847524174990575454908757571910025701165196927850079891488193245483446765330220660406494063701961208225498676731391867154306525859815264805268827046022942976515860812362991752037646487987572811823061426343019192300796816119372288825339545517890966353077880759590744300941001871575700654725609622510386802701568694161925851518601954790042554001109587845733875075032344139540687507235142233881730877595607865887530037015733792787198512646640433335619128272426696482054204267020271274214817811973073258088434597131406911715535626226099021446730996428090410638143163454075001786208143288355211256232813045066891482209537057719172817496311308736477074563783821877134519578858478062086930180920153320547774264718381467537263520225454120569607868331255553360123361249364676596112571240224929762261304334586150749012309465450961207529867301555023306413029362759387062189847309400062093686410792777953025242282603446877927003117468573132036912776422328597964963174735640936063635476011616493524688209359396779337281758671142911785231532045103689219625403000853334415012380387483784601035527192590942816039500673233350486782317224279167017112071988178155652171140089449996890451018750472484830769691622162621810331540375366520784125627529514155404707783229742463134555721720841260153949649861905703674039410291182894517433657890353150337535356839960444205095603126623566938259246813972906217895606175070917118230598608101723190603586137397835593442774470110226486638913777596869674660121701469036654632606094665882908687995028024659392496967797659803398444401060540792370808313488705392477543417771462707408392838042518705578888907606609317397514295953340921698309505128930363689719896667229448290610583401102387552362509311083551894130081995278216886104256642968218017540761280826681678105014745366868801074390839545104253597004636631461196894931437676516766784773711672053016944823111886832333880349692041272847222284703109818889850975859039273735039368091160379571305312490224368987378886473317355769086001275317735487122487221476087259247890592951646234153519767962073379316015561195168498570860245829912600414988562684050507635218817871069094920609775942141297122987516524950693918821005000152270041956582045717847701410985780446371371924846579610037740780009428794436589532540341584201991150183765566651602495633727701366918223724127420843292371347382404817639017915054926383192398856747633385085216340954828740814499257316237585581183442831793127061448977202432390736961793135883683109891699399840601804201862516192147305548639367159884658712922870226)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3109912123005168592740819751445,85141569884434501736303187981975347232043174908459,642530211922093231887379575965829861134954,98370579855513289218311867298518848189,116933958145472042867731659288510442183884883153611,649568792881701719626390404350671253223308686647022314,309519249212351205114008316,3629329617176451811564169531055711162059513901936857240364,2831225161895667699458141338702441374425878385082443908788910054293395486914040627,421292558538053573891561962032234439162145827797254229632052286285,4089547767405499227,4536629834362450218321059498496297345828781933670196761529,7552581058055545616434244024637791760801054260961211241403,4536629834363565282809559099839432296112838084074547368900,43391863824827100826509824464066244568109847489032589052662743,43391863824827099889851297552709886565446490205689794161202165,205413985857807565014025340479332898588225915112761320842131711266120278185922835346543615]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 398702118133875344647058584758984599653171398946294508126363368971768693576804459225272125961963511171257635177892218689973162640296781964829776004178391016664879568418998569591647648321960550177774456929206709139234309278177443956301673852825668177255787159228518093018473718028208781262545550386071841874429579719890645536219801190209033025792986241284449158621605883970685366237042113539922295012523147645656342455434600486678687703156458148002940766094678893055093572403933848406091091236776973041870025805743722383041603669048852074390435124490435517462669253210436536057938384277351111574816386864639125136367496555468413474625571118442425903943684972409178218982350575204011172041010169867693138221133915449758018943910186011233990003825804535276544150749516112519045641957252603198380019630627303283517477099545681120510182922988175540476166815357116402781165460312953232076407743898634829838658435120150813347662066831239145452880112829335492200306080415941444223907491311398712211738992334864030003187511931659736148903273895630487535481643206525512117590760438008149618333213520659744969021976149226793856126627907784084388386295493439750150268950214173436733683257541913754149782484055094790262711712532459833766891271871677810325307452541910846865612721083841745727083432238914812945694169764332268096591498735765589494617224514772561802854044004494585292778896304761395834816199981133759837182848602121897243963912473338524955865517794762523174399934701587689957805896780870985355327284798636580441367398976033226058666279561962731086135115166100080795043674253090164466726335266805589208048759607013975063936457002453421815800995810463938686187040921457987146167840385329235396143536104257525690873982721661432831427692462432841788153613437755723473530362639411873553489504252035272108682464432968016925596069496341423840856400823610011656762180946389287293669835003987654593554533875862859769729820312646496685461467369788440654211853336774766293209574632237706109611139280786299684719902840040192092286502836958391943637607250261439977051733951537032979900889566382811785735790907425565361929893429829191509851863498129126120235708688598414817704754080724322784551744135540257685976414645763863047059693818819379327143571084167488154931490792750189994338137391169776589375523568568930400587297650974006952519333378878430240728353595081105171896911260836644532854036214440551367957694624570814364622421349852681823739473443852721056482017260096748838400976865653559793977164489156614236330746717850812191199578500116891889394365787224170904609933915868347437897819290166917539657968412798169479547420946914097333073052160465827311048486301096822985415733504559517219595908177695543947809953648840022775594017975312000581030010765301123049693255965713007032376998532722641931434493641177457)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4512109904613361825625663052520848367012331695189099730146,54081225515038767132848892990986556937273248503167,3316463471246138371638038429931496257066561108960847487604757074204041,10618087030104005717689111415827050538953965968881645573516,139214632667884122064601813358019943979378233234836,6601712115619105700833041793986357150658516376,86602893115806474865513310360691328736521658226074,957863794311269837065334219713855128727994802019161500,25962752021863695295038104085517725,4928948693190697551757826233953098718877496750125955863988,588079048767788022122385842673391271826869,1823240551072758853051051083399610422392183499587953543082937197592446080998364599,5811666124362958951455998347577920730653255097490388997606,54081225629373642418284216714680425034347367552493,295012731132145826366576111,26505240450222865710526954248312032677486623306232491574083359652988245503]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1773801458166557798220072436765728165680799214864201249675397646743877269226679154824456918309898274979688365489732964092756237976468155756978951104755159210459477620692882193023934796292570582131086825459939799324164902283342147039105389971987913345758210588394111670463074545919076616542510873302286700260212422323722169141405717911950455912221807780088827610454534909583238812377787937091650158686723528745941301865462774622879525571592784520059536249618536980712508974144728117117279650909887790991073911894728370791516905252227851411213437820472796568274262348324512238325223597510338071298252212880308141154702341540645597890967757341298251852632013294320652820169310947413882240930773076545689304563963956734382781362425487544505006169994632452370306373041127107005603592762981807382160175010653803774669284670677379796910215907633656588344711114889892491482948798383365815131128984620264234529485089391092866505936728973879643499735341801128356941952009549812005592525269395740841434321954062421104385467468691830574671330045320931773562587573838852101952201301272990795600527361008199747420683452693513293119047096964506548853782564859256153850886635205561236062811644684580463528899362579638094177218387483496311669968475550029136140254914675886515369246200116300607806144257590704897020907522052881582515504702696167760969573349834394956199941262247184955822835126799001361820001364566204960409228845085530503219880398931985109385173735224440570623298009169341858535301909611227709455381040457738278105665382827530992310678534661634866028672439947166289591966237085777073869724976626508904945719935719068705224212570687597025299781834748986690029671729892377028369872224037621604849400019129277132463531891513131149885240935271914340812974855552580573008948558559659227587728150991746216494070462626535054365980250826898869738219468137144175298220164007875977474963484731379235283598430838160835264824502469696636971946187112053045700366401169056955009681167630144191669084288730744396757633930660636122041303088811992826008336648576684948011733936273419531553240468418533346114803895368867216634078128525851678607761326367913828077467951456326649749573073781672009658867897690710240555372261731512995479588968910419027439955773492175554352349047682598893711625698004767143589998528962554949000651201248970134506988966411553420553400061700576144617577742800132773326769820752324124670846716746262447271942530683138569084621391581092577976106765314253250139323598807261421247383420067296233485296160033839550518101288516704322480958743045075299699326832205868139721699483084606934871771578720107556939444115688703978061046127104003327318966629486659388765493783995581444560559688447271430727553953113827315132474877267101369253776904430832246518478329523261225939122947915117076052335577622476958919598676902264231098351891097196381)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [29730977753500687677826797439347509208644062751296383362192996,2535598632219443346883050493541,37781165881482762671787,3451278016533682485428952554298393722364414435045284165250882529580759,33507749037381269130146993613133528,6601712095679955329914896829366851710862939875,696981374102832885623539588053488385709796,16345060991499331127152728050922908865245350230603312691342365473765250799,285324204141051810653034274,2535592586409609551034958698276,85080734133486928239318026227102832421,443033764571550442487063493830519391726564363518007210,51428050028168436590318226222551921173646294178797838031312816,302263924812412622494980018,3316468408965234772323080678559521016625126830723689774405453769267126,51427829082411687203771637707960678917786927622723885706696638,2535598631775676614419128473537,965628664210989623152751657786372358531510183285264520322034936649474405826420609361581627391]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1466242025903321711185610661597868560435117196138025211285843388492556609382960281675717983131174483850931433876315407082679765279824134268617352881048981959097919629032331404850131216338992988848521059905114445281229623029066883271284958607389839459660304126649690317194276051872222280536921501368072574483553203510636619971668567186148141135266038614880890931688853011265088331740179304951258916585152928636246054989220213397661068728932283992536503217174321751394704282031148524436728692292827686285066061068902566797977871752411465514525917471751330992381199929924096780458824910215640919238742135747629347597737933457744672666057754558854303069181681080458741175712519257142032156059045280834097706475871133635995901866635563878195540426894559694519257398835700692286873853707586567800357255110364204360411689411085024307088197540629014245815013351260215714567880208592390379653568921901476594009347073581880186164594759570857740760537059443961055747446051799981054067260477644862343076831013414567035288804545986940038301934685639395431807862379610851303269718896246159527376486872430587413913500837337180620530682914836429969746865411533289360767647172430384111347539080142968255912954828145734270869213012362035315488304724602138120944199428718918595008475693144549445842659630388596047262423994513758492650019778517635856604266478246352962933681378746474830851099691852912371424043026929316697411071238815823117102025384694953973848692147170543751049841469191562604742064671144360385712025879031407757057859155036106945475723023690552629140883291467085333792537178448913688852407443124714368043860029269056468940489895150587775502669670107291224128408143207132214152756788914764193704264871331906808441288994998719333505122949102678329738463054947808014747015825698858720741090105901058306432884659245324796461961665193749747277831533946669267700170232672653398804103618665992853282847744635751218315384373734873707437174465845767387267587113478251379832187606823260716330985217250341818592033507722663327912854992380226632584275255982181092960029047456493633541165318303490932715041487595673311440732108533728453121512738162999203246116064514956705775971487761564677353346260746935768013740342066353446995166753089561071521908782478802804682208045017004066469245311533861379959252593710579362551262263277595536340259181108611475056398377840276375997517123819761975881644678690545336266790146338471401634244929471736319004100749556151886097572032680465762852940023193447137814342901235940258788298407547735009514451790648832636779845375963398258649586861268942077426218119739688305988844579586876799469230423952093417940302605112357059915805083486305276711158348321871344991854531594738764975805358251272493239145234686999741384147459187555706937699914734193180866534572007928259415798893896728470637729716)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [6277850114115240151653112960644892660143692751909021472788,170161468306607294717747093108501076032,20771663611648464424212892707149892,170161468306607293241917495219189536848,939904861924138762949096993289438410114477509812607105,54079798191098882444824719046724751870865674524902,83086161834400034854338091946545174759,2535598632220308216141518100787,1361287665045284356579710550381028131133768,2436561009454086264556117317981,54081136284829399940170268684923634232215584299386,54080021247569473409013191899010001814140285278719]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 35729368569688532111174798469576595795540861225644846265499525279018480031623908797612863749790129761217115983537828699050578168105139564123549923633014419113319787759448431320378904445837614475534825118231685856627841337097348362757460159921999306829132907505203849656276920079785265416804581483693077409302847646472294303206260462119218077253297854201428550594254403060945870420149889797868327528814311593986435523480880618023249773578056493721683073587846162176928559851685799331707791969649259365644692046643954965010619682130191794450212552567870754715707826512205425173724233415640795256496868720356830529646628991658123644575128441130829993327479697649437437073940225261965937419710300282632858827382807319180407261345763294832553060370566472457559923814300638929881664992768778703370224027918738896978157369440828483984880155442722915692465419836517423773077464825673698660196343433022828129127874988958216133674949525327343219339847414770404981040348617024464969723215844217266009740776561154412489295871260862964921651031642566527841149141627649006318828887587141916560698491565365314295202094469119313130077106968849752455896018310704378960594477610555669059330186072518536016336377358521536281441278076395385081951266372290451032176998871520174858620799265707262524695853098333966805478829376206588385302191874033294408347135391148607546447739596929400150175319935779540209440757860567024419187370472887965675945314623606138105697210895661021161978103464841387225555295291346646671869404690407921811932761739028873502373463018907012847118493175176925749114564520141688241335605880567071944315872726697886960305490844571187630974935023913085555693380773670287059458946959922386646560723327316190263588645286421141068277585320549838431226024480670893505831060499262601448701149582653663759347678192270021328048398834444170538981202398433625027012165359750349236134519463841833515484079649660209834382768033173092250124996087437993961497254741510037581125817542909077710212901844683229662205170668288287280474776167556929002674546575272871327820271483899459958090737575408943920417176065837077437719505749559895923484908613651312092667187048518566107909048584590647473309674175771816743021825577490596191366809806300668294758311339683141197765660212405590358923734309744542398909088822014608311630012480958930495324297069005882448343514446336115150438001287564116236740483152980039725852808875460072845335824579211908348445410331168311830847256074437233258482037893384659498486931011495423216072010011293292542476856440432169778540293142653290182652341196382429439620245602626385202723220703736143719192218963465255050240477558614305080747300272489599222440627719339884905520924234475857694164853182029250854845209812288252540871324742761862226572507879162676780187548533212)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [170161142599512709235038012847466797575,243560388459511234438542827979317275676769602762426737617563212307,163505510452893620888760570232463219220,443033035114360143398575785215811952850664778078542366,6601537865124375298440517461704329575355308603,421295772880020733737983029739231948548352998874095001092720876414,3629296684794682424995987917874448312655713313194775600069,54081136312057973010356326848113466343827224583125,54081136350169598105501434756011422376185264266208,766301851569267376187925339932833533263151204899150831,54081136328391526622561373094355447500552098733048,34677744031284670569567526357361799479884942922070136706017768292374993917,3763492480381156468933510487039]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 238334398551423919800726184135563033383462385451004568857032707546829296755018769610077945453994860910816577653615598800014387241716744527174430960767519315056408059005023847795895724734141938243068939528183383909515472796289217624896162668601941821308529235452890988087120817714629958592161048305444561326117097608742256514133762186150408184365194348932290837052885100599849040925117162207852436937401184661934846842432342958198585321541664219015516759063229623475668732124441309765138661055887647549729415410960064919641233306089363085020474380188525322248158687176449112057769762186928001227193325937139515183557872565263975591947078960244417157595677253824626475216511982739417966401418309869013880655682513522250088515547099789119138628029055520663983089467344457606484606667920861525347949232517505549254675458844410353813329994346868968786335188440267829092683589363562004170491761316558931977299629085627489183468949141086326270672769337953902189613678024916776651662849646083974985956458882666875654429429815607480911298144726517567834632766258816780349406421261150725494830251900145535494723639294476580339027210949486887250296738673768021365906404094868882840601332930454262341278404796359926514515015049107958026453866109201934391141619279264274945202796353385487842607606918413592176562960674373550020035240646622325874239995206823191215545339503726724853430126580556049141718683114929773208386454217466179700287286481479168147380155725231393914929652234479893621055834049402470666436430602050226281517903036255770878736609407492454935801878324879395292937734325115735127667819212386795160951607794151108174472817500565353713978227697932958702850124197403135757900710272061836532064716181317304970282217462312187532631197870236318049374297809959744787596834901282906127208265488266506376128107386904497991202266241531178374458902912668748056988369547939813025365025221213803357916009360821425097331886004074485047334649841053741387759722791993885030558794158110730829035407438410501354563307780792041734348398264935570573828486956047045252557737927899245409616080424758709264895936127721222263397559759998288752894909440771262866321643056307156259101669206913419799306159828971327120702104626951681632204600789373223511306191069344763521092122771770462777091254476267764969021715758017000610270654420988751524870503149812420072486130652550532067881874980056386706017749250958747031076003856273486533183429958997605936742009761986923806049140545747045705890242076280439872884692891390425332227844842194756618496224507976726061342775027175925417844035861718029607722331075454091763655869846618277195281931252033912941044307421896528392502677267674048817672226040261861531038727232480172678807941210019054859870643111738213989775973282411670982263267718426265911446383947554295668071722)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [6601701206644213859884066001379413894280174617,61872534221854555900172656710738674148405359929294328326708252,44396298182199565411703293717718905764430136528149203217472656,33507709420880832193175630598724800,4288423785964453173536956701978,114734480068344328714836825327932021328177047461170,6601565093697445484498680651536441186995592547,443031207523569846711739512146818277688270819400015218,6277808174131006578689448834306795982006920896321382440384,6277544766594115152479778523167308753162927997470576139735,10348351623908385453016621193039873517986700797,299847992139132918876659199]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 65391022719193809070364882957227078637374056056058768213449451462368023763273692950946457702378737003449026632251071982702541100700971002704348776538644781767739716291888637220218013343217817851629471487281653857417686495406468891152867647627848311962268436881041024396857840983357980679218434057345583282849116089169709059282012248613008197641786444041445020000230144449811770833173066646708884477690567996300532769233975671398544061576533116705081934880176886165666990730596017966923227900863818823109711020373847850559080730423627034914692094375083711273379309207517028988845459062198447381227502505124108911586204097455645882816095897016544452856569048638981868462065416338187588394857754258974019043449916420213729120798862381192047426700744076946295251434520069487388593324304515022744425729453490972128235835873144305299609383374702553307774607285714276337743487758127354055189959354425092363482525121127612227104193494836318406032463651624118159484094841703875345839339112538028187244381040653806173332944239360895902061025838721908761178932347590772623751894732131746836419442251201167820389619219914070449395229343688570158146741340021052431409166957413090101839872216649887858339486668049008212902741955285262285382366713230029070674749628500693638402725537138139389482659536676149264681637074858658845515580604752329642195048663202019841150789961858425204206419021877730947564196801909176685379936559277198641127168175454194002740656096484709775889199184820489936208690586856737993507243325070027434735886835248661609836425358776295807593443058696761867336874545767552019736880778084845516662133048148515021520144815656401275911043790395702310469238009352453512676516122021988432772837138585626861243198089607532870785674867708871326215346033240687930781828344247386816862784305952565389706445242475824847837060068907782402728982717538067626487240687120645593707243839414094676533717423037020364369118230938365475296735406210853381103623881664726528030466827002334518412362984317653318589617633616307387807281469078258737289876690063838231989470806521743468041372046388117118772270711454326659044786242423597634323204508529724431218844475135869891042322724070735649539214648277720970369641576292870643212015383989994761269724540732475927409734461780525319546376855723993061585351987769613606118898475336708230638148897316557453321881152599589733376953099300917133621850122065938327019322760042860146115856011998874360055277309033906164042928270796029580081678749608685758950215525194230531973055482260322574252484913572096966931671087465721751740767264421903257374283475731058895125281497695229882985625433998638730833203997757716808395474993418588142430451270516018503810742049126429971198623514129927896968628485005288576659502767008176704911350731112459008651989826301878790158824)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [805851790176315344047914531033779211787853,269615104894183317574475342,47609168893783650762372131419725831266224847663921287398350489,9318015922230514017340589584268418705914579500646209085251,5689066478901658421471534584517842266819168175689472860124,169108600323959430033526283532165171665538593599646322285873858117799894204988803884441592,3075652312055675775538483725335174133145220662789939376193217130875710465540808703]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 777451914692312446897051726521332360532601886642704369709530556188735509197535771912610420678970209042263521647413955618954945922841434516819741968310465202323153617870577070682276696240988895743674037945159483774935555149628216795089995601652524636259316915216071937622754311488828758083838278228836122628568087098628589129751374010379597138887352206492365941976422947133024323078789222650496040729519093945706166240181653841962875826508529579636928982694537114774358676562406138482723032604913940419738219801623087395447286745040177452474875714431882529540693051059181205913082228315966636094487648558184509627433730213429081572594700337821787172478623502945442999446772381047326010515115182396890511255831037847785332833478017880766824144840918489202028351639791035039198357420728118030663251652301398544624530508418872815961061980545965044663624761931124333713904637629014503469215758788091697438015787371120901593597019438970302600697911810171509506276113575857370336160989560755102064590012270623250974071176101312091017258603950662374547335135774625859177868320831289193799279550560453311857807556952346878603302004473075419312901281838636706729789160320220400529374922064831916144148729824390682294326404780223155769749474133062555190387412823958577219064417288798578580783553470669996890155311430149778941559542415968784909905731156314028743886618371368063176425251273641019729911694369090674980615635635786660197075950167529483156752062580918395769872374602220827091622248106817395810568384148395310920925391888074883654261607524620973263991542151620921580542914224367023211195916363016939738769623266348683623456969918895682938223875128264057258411908261437679713833400266018029193489756017822682189544725053962174444364279238132197375741392752275696508734777495316852800670550484341733729545152682359088053724636983420087567039460717197646804560799278555035352445902506367443542600611445323069846602037150437345947060904292676640541906578377802652427773060325307327828234013463623035945392713027365828365356074750032261590164334830104395719124606667193914883869218692176688154866822600544741901492008568824811551738862100086721326995886452536059590077212582438351871877335828681430742525505781775529479945866891082643715130564230499100360355878470476468375639757670087621355588340703475404638820057935907438224069568757930196663615659191020284385080385060650723452766042619372443502405787570015516504322463075514410639667296045954171939076582839630330698162712510223355865590111397456778933253786496267082980957045947074002136517989078772406661410772325307299210314419905839179260233422688051213257458327808324148679551824778537492311880295286261982925993917062560234494040644304307371827909543993051594280325784273176563884150876755204316456436951121568719695681588972849257089862540)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [388385682027835758933208356927653700229544242926807696514499928104,27168563096510223199604969836815814475879499270597501567678491959374045240,5689066480363784517782945255738204704540832955201800298621,60265988325835402076344055489911189535728707165980570510352520,6302211369726307006557412531176556553349646623771458461875,694466122912800100277286936586650667138146065114390803,443032304185059289120429424037319918445548712473059696,3370398174925292509813339999022699874608049385320878822882542508499323,2337409733493432992984701624722,47408301635257025320003620273125101759220778794991028169269715,89893234766348569117424519890879174741623840203232,124345745177978428647302262810048930366388644232075253837061439770999322074314746587177471]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 22879612161620516253970165514848614133582214140491503532544403554529199933620645026490250281963175747623194085668551373208028634909327550381395594500901227799220037036954445894580468677228606147945808684050443508771440618130627052801294407450688868861218426365870527701157328613898644380404176077031992389686394190288988978517904668125137909276150649139230331677592624041292056050603803143648170789622546278581389166214962997422934726869662335342959693330433006084064288560620468715331883389259661261525087839360421049073558895183860421889775306986055148040759999873619812471439937423367187280102099653487507989643366882553547027992776305986772155068201913599600757879503804292901870594203629583315739890757861273291708634012509339269708642957787591398354670242348650671302260524575480853018226565528139661679649068909239456711750569794138819930570586471499358576024385828268178095704286160272552300852584669259683961062961605125784376362001676730898526799900113327921424877250112542594863129650333960570301217715242145183892938723184792331618787919499792255391072275843406578871231346298015919222043795246197668117255719267459535101142505287053722794647202325227729625722056852091731851954828110776730155092759986335435515803465900670794551794324065084919299625522916603462873085134234921092522300307024641447506580909382356982092593833821999253071484471012633003443568215043734886987648729756186989386749379066116498026004222483308732500637828848807626122267086686192216551832871333382381740395194558358297374515058575987880515173094626644011872399140775525472622570280656588814553006994337904771946419690953224405890140966268759977590476692223673892335031122173831815867539904382814832727599504066370555075873411079121194014839548392968846050996625742262438998133259551538355486456769398165653492906304259409636786631999453940830388178964728025871361619040160826993185078069235957367158300828640446146494448465354830999942077283467521544341349712522596416422328270139551808503555800049450110257906387326105001742636024987556585918580230358172975856780537477394770836844295105396827250508381953385591763118688079255269658594929746395594074761451037187755787314514914500052982007065539241428507604830131191209672787137400012097687334362687969501036001520265720499882328843875147884969661900226987362929148823210862762334698819504534229128672082500796217346414808172045366806675691740071212902337249392940432925318856414395443459444341624600527617370303628299821158169789853116812742698764206993964384766719821146252954047954938080173548350970637253839995503487044092079083185781350539623550623041034529872237233471258894881540831686446233842444985971008751478870168903291158072663573838058073568614218205999500730681265093405173544629736450277497062625057584122349402167895874633555046398260)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [14814599423257145827851087317694500703399830723826931281003393364580140675369789973029,54081091819461257164233958781509847126478689329782,163513866785838443879087453466461397635,309521022117658816412476036,2416724942207871853121468293954,766339125169326309967929612457602724077315084644180852,363697688584691307095759833947831957527270686923811379323775935352,1029098958465340392673394262027950882382714,3195091048668682098998251378339149117098971040183238831592901652177791,1361286335492492625133608572733056108618628,2416686261895963800684104803205,27720702745012892581381738093332666462896280715033905027812471733811962768,54081091819457933363810352084956777410871530808302,46604832613127530182319751512886280704606006049696985060926460,2476146072505645784273724859391]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 29505932225448112815266508591514277607831114934426734033977389590413836400862263963540116374892715763044854167363045344292424880683927780963508780871241466330917221484417001586441929830843149870706247790138985176580563042936350152811922048878888028859028030642758319173485822970180713725797907519524491224558659253905305016643703644248534872574646940846942695830455125337609265792384706277402014519040028025562792808647460426469660057847664697748161516378891435843775220395576350316309276567423596607884717214228041627104217159102295920423665496109383277024670940054127471497437237341618503493366163163814273104651324033656756566862331164435303811972272994757203828775908801381654630621496755647024113611930999258625922990319500270946066428202726866218749229126816012479655884536322884395196632859452260718878688210442549940491716022748192219293518267546483015134159300803175955746863484326664279344351687763750144887466267450723176032214928214834258601821538221990776070441128488929985358194175638227505541536688908844057945881420880906420362327138900065843307915201969040651657033494709401982476857129291599236734956945134756385015084036419927768013089260146473756567876760050526546073312078811772171009570191672677400593196286631113021095644302632826530734305200472342601973815057520335205455716647246697510372960867158817504384521377785928566629816547107411886907400589720929295394380250701785599805364837174921908266006104381830580267554446049339485759072439716819569352611594096679662528297879603752687218795541115949678383701251406401962279201828343414038240944926535445911143389837325437343572420896640521881571118047666985887226508374289405188993171999650406343723763704301599259105927320250207926270562012383310742438971530599771930821283564969150167496590601292482376360290724125112594399478454851975631378882459594104238535256195266018393349641527422751979155740841319697943227282052320161782069187704013854215901989882255086398615986074770972808060994274886805499266540137233790827215680973368687165350088052769235471320206920440562844769137611491791279902056836481499186905674776378175822013633690294255761547649706036978778096793446402362705316482270924663185398839101272672719706524518726059364043701938205359893158960424049088512671202472663977321467702319214866310231568500884156400959104587731051458680146013624362988730292435144717581854624869215059344627071653090214494594692523298440696590966118884459438001637737360071788827137213653878847177488653155080684768087263896027479769805235873968706388239166130617596734446644612193699228788905061626745316856489840468849230394410403762046583902189672999758565174521857028288965894543223968783842705150805155795294162646933113539779310797937705164739530295138977716517476985994310636553419036106716267762972085242434710981998241441111294950347851748996)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6601695778742423506324505869475466797441279144,443033400489769468812253186037504541307430292232791247,585847233659496932246300737312283854704390256954667277821808665816,2307781378915409260107904345480,6032453254477141732337823326857392694011402265784006501797,77103905656923706592079835640368358825,29730977753500687677826797439347509205016694996642137132426700,243560388116181347450924410911361226786372442943477249022951876050,15178923964678446344992522940601667111565211701517006430963116653488963085894926919133,26063542164001402262635706313257454424711360394032917493387077711951455743]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 29119672506167345468501281792833186791136419571170273878646993360638155506768772219681291954326372835139930109388350440155387200731988358291928546621758490677311473466463938907630673124522936153579145242028423844995073006962223576824283128186374782310082812124693404836020089355005389837910355977336110899922985859215971588007881045178693312755190139846287489331547826610662066204965088012579298456704305355254069590317309930313820751621554396414505665458630842624694134934062855324653629688672907817625942144184860913817621326194421650198678220231080656409082040176171113559867378282993701098912544162150097382135223376580552257819162116805908014201460520367566851221754397574571972255814708133091133247037520156571229390383128590458659859888914548733614602738220992329527954732219888653495793291541162559233672509232334864172374114390653799879345298767116985755646959182560831913523431737433653416741969967203482262279289534475331686393759414899700093506099192630319431633635046732527435916235377336547661766678373394344156060174726677225452120843689752512526199768302087679516738094922978460743076576202036887775859734925770718255169802428212665882002556678001049345641492163807113363608858587465482983531657035405140790566707696009909621648729066788059963575219748850203093533277745236139323995981010679895198549180761585151291266797096215184762486103802014124564207001242032649467989164510400497667273314465820851023573776820036828168885926367516925847883159362430817144658231107500514180170068348978855030130854005407924412684752200636966716121347466336471382872346745112804354365698331022797063170074578067544502821808527981585529068526320100211632299897109468793432277820047493132549988963897747104454485460747647039563704049318761078926099242049504774399590072324285428134062878330562004142098086779667728704331363068584027400302680859172128436120882717507677834322902935911221062718973571682251758829260174379529903162741223578559094205798077380743937805542847488739233523409455893326192591275981940066752434037867588146903370171366759905973319457798388616331656896984013660183954430499457021648345544836749810416318561944098701499118518296933998890743979113444628680581804268535809885929056142932288583634332709722773918893162542046617655450882751313898431170348027240684996496048899781103913208075602645004727648558619891222943632905935489554529454480614884823356359738270517691430456333122914658362245302052403637326368160465368488090837738035046795330590594529638368535697098367847584677780861851883772498786036559793778121046883603704734042740489960333697811285122192327911358417885610130720495788729987561208470283978453780366046792435334173188011819716690041540013876841219219572683922821538380085859924051089963253761877149960666872170243730629649668577512338251186663350712955533405836001067847596414)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436561009452933263878620210814,37781093775510749341402,805871066741018494424378157877361988528006,921945929537007682182582087241150010409030265195882376,443033400534234840280938688769499496869033091475105685,10127173567442104803420252706736958813060034929881124890518,6601712112296035711370752111690810702938695579,13782666405752913761832945113418754308130662302,5122811154093703667508565885645871613125639275901037705487427849611171,10127173566711264781774005096871878118497619524103168485332,6277832119373787941372267566361381361959643410391863584767]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1855689684637574639566970896735439518071589549184507447705955333457549571493972748365197383371233235841356283825264576237665609341138441420922213605125479952676519896643631058311669644691919951869697975245108079725186542585242856738927364382875923088086627653136778309328106024644635759349778170574580516860730514857738743656724309334235074994056607615452116784702521516751260730319776700424052462292288451595899148163447806863909807791197265027620320424181398564632782198766931699605737285100737046717949521355761205503250200005844343320033779252664673063716845039358931475061332823534918155357712374535691705305182596355310938978887290429004935883171113403077230265264048472500741779044739457998610474267636711691038608305906901264830391627070623366816282534340796386499109343567809793798748491099543132058306030697851230608202297040758737492278835515162699854906833218111928940976130906681558276069127784889061178122477674435212119215095185804666055941216123850019132276099790931378728506337805937557508619457987906628678905383612711005515544122914939985707486307508642096655173821850881679249431155565138058383144183382216082849244593869504111457973953510213065086871625130603167576794809981524628382802168703928528385463144436061446660616824742996156112281838479135329891017005682307869769382164773691061208265511020545517847460366516043956829131971815503730519711733087459841997664647459379552133949599145116533235582507392379565410937563518095573274592022698700212386922187511135158159874336356458866283421710282759323771624212785718512278787647738900371725740452489842179691354007873912919804667203334417257159844190728924079222515925454306762340383653227617943992899532223872951107386207132161678667128341137175335010868201363782361030794013139473174038171023427560468596097339207101786009797333329841353783360979490326383886059130492619454530967300496117076219769316245373264493976247835686318574479281325051404934191391452288642623771845571953084539144246802006405177386604983690623290200117621708894316204580183915249164935231128935564536469931969919489943953554616722929088177553545450399810658202462964000820720781732432491830925470026947988786079222961948266069480429533601927864709174342278580221385214220803425718672596121010702676164212427195649756432871349853478351295460960451426737021702152674874951329784302153468907088122711133925928537294161900642876112115372418137036689148129392773474660329627359516788111148011998517923540913031297101381562915039257506860375090030600619411545487364953669493980461563559219113309284065428913605083015310924152645167944704078408378492350041719899789380037244304551332926270869486310885784134041029191856326823462347139573376237899975318687150873190085875251632501147734132149942063687891265270780465847914482499555339205378526734007570134052031666546455892027734324)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [49017299649859935587501484602401441946139748454847525443004427,876672398208131914003586528425286686402753,6601701206644213879694733555194467551980480707,805871729326686264611173529640644895500484,6601537865124375298433262873768973672572184773,921945929537007682182582087238731716047943237817231558,805873058554682051944898072676963525257415,98370579855512080292492252669344147656,805851790176354961756096948200632317044937,805851790176335154715468346087436912093386,805871729326686264611173529640644895500491,98370579855509662440853023410994735308,116926732704012431282389432326782695754544383453389,116926732704012431282369624076785444082559717664974,3629329617177477776535659375243209432473107375039536097487,14273282800120587470946730915417018261262231760,29731492722886059621795922508985569085666728990232035789072593,14273282800782767490526053603199917228318189778,54081270263531146703950499425840410612783106681043,1137453115506654547119106532046771539475887021246834900,116926732704012431282389432326782695754544383453397,6601712112960649709263210048142714233078868182,939904861255116403668161168544937275369099733534337239,443033400355828878690665462676848583267146906039314648,54081270263531146703950499425840464655978635127001,115099855651921565458249444995824026027731499018460,2436561006207351234392226949409,1267801729386496369806012999998,98372608185631933581933163658227935665,116926732704012431282369624076785570183349284039090,3451278012114063395355522970972165946880901895037228567530266648570320,6601537865126484698751067547035191867385768421,54081314859577025894709355089720092288773180549613,6130718549108385320859792320329931762690961012648211048946,327502112676127269152189386672041719597184721412532961060334708050837786257919]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 149640377098719650607124367390755863389044394768719427520056155275154525524033979003918404047958190459527419563470633884435604048710451096169911989561020212181159566203613770329835353999739705962198631174139196799756133334491195469839981833288903753448169741163711160192602231980536607180328591786850899771740610880977485701237078674297010666004857638988936123467510572461555709997800436464447208497638636840483066668598914963188835318317983722882447765475905895004702952109186892015697602214748481846646713918033039287697505653995648250992226052089094801587595700772192695043227448406146849769798657305402610428071012653869409406480911668596988329759981957938567388772307309599319788333206116000136685296682114082332566173195083631759424795324483464067793321526925820576936548496086290532983949976857109674109223286224727796659649872744029233366294885381488073688818987495997130360071348584628796725841489736357961409407814308297563934331220732055773934678639880486587408677846872352482942660898115808909468829335749877047078290700035283393410384083891003570503455093047985751596137993936521475227099919152028290428353496965716470692899141318378616074698361014067337531988033028930148594699957142290352601264098250742490312779761362343241630179241285950155320786301783339640018392200723188979181000729416713735574242456706805205210085573940131164979495480311273441413920507579807839668508763666695973228228481463048849602178756826398938099911936641200896704772971470863281300812794590010106298265203070504555967382556227894052284754866305032931458173018755709522850007114917880779561675980951104751355671636422253158767747916344212232489529960718054645857041511637325314846661901381988433007208305131950292140496608546052680480895849263844753396414174704635950378410175513045911061774981705088547031998073043663490226510056514001769034105489875846708347307500694126702459589583713604413079975093711965662399157751696559593416846124941500168730595510251407796861797844733227172609969133979802943984978326804158470583214800424791219473631652554548902817140744826351716855942237838009723655042175797172880849653439785359099648112266883178737132556659994071718312514053656667181592991653448603702251764040272857127533343975683258621089801674765350608033889151477139261843860318281302601311174834537124740252919755680690448921786532610080079886824104426624555509210038483896804773367490674600308414248677861986515855997002749890014998930978992882754229791254086591174962286272756740513368450914576572968616912366217065496134123108941055409195591841376993742131214607266109081333971911990662843117553326333986017464898646815333537075513514121608366077137822231494516415404897690543794376854130908811279965598033982001786552871460425276677979430753924646205798705242831920310262978645989797238176085676062774517363033404468283173236408459697171441133868632468313383168321019149210837337269131421685546034230781134655450535559084164165563755249405238491123544242116184821)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [50222797404247861435267632592064300255345733426737158923676214,18595867383332258736768,98370579855538676660523774511187684020,411425558658557907976568575671520376460674331430617916219751066297,69427929479888989849680493903100437707851190692538,6130658670654571816853242716116076717964100520905643322051,401550722920948367425929150658426613793526795850778826327311969101,112907603201352448257329299036812917450490568960863,805871064712688369734942662606891848231820,562767287592737785301225215618340192272601329305578383,265994673511588965505461136,22138362900599643270035,18595867383332259261335,449027384168939696269173397158569955309424666011790239,69062554070555599506092033514287643197477397392339,658548258896855838948621904815234516266786922951535589,1018640344497932571334197225559759896344221996540558061756074186236763851334188372314624551919,171899755337837334100633100065540091926083566868681595872147129483965464636415]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 44955941824321953366660654957769014056839367746599468493545174068037243654369397222470145744687327860869695226590870180173633393115377290121684199068838123567947396427970130212249491344513189845013557734237457622147729295134649870895640212956926734940538959681001538049243617612250035850087510470958684546252249389037228654984235844153383760674682316185699518723639671444473500609320263719945284427988389967384222207903317507697345812577338389404489676588121198533517903295995890997367980971857129520936742544955232871424023318521979115124913761243301270303150447961925220466523459956866191471439904130237993895928247006060908834509163173796532841634824810216065538900424499400446927753567184602701674543612017483323254841339670216973481934738753926831243427975933706262283680809456282947880311478681378149865302580389442921644775042421106220163454211316593928057305013628807163916130878365708582080822239160201352784440438990268690447304641203566819296199176115267405829348202930291539016720098863494860076738790410338025926537797777251588076095358902865794016014107437677690328329376444755946543813629331812109976019393662109072487692780714589935462116625278117506111770319807454116372505065762032420216183869966463754462026819415301612043150155618608575811937596427675307939523004641759763706933261385746011857115236549633000551193548361560945388511897496886294137436940904790879009065832682476717435187456673826404361662090330373883916266978526574776202542564837303976471582279124387820718706034877257742075229871578787923137680849213808505720879431954399562621877678513588713762813748186337225877642163381720555716595695795168903467659416456400490593210382073739620949950635843596915169290903386860153244206787631978018202683897234272111436572282145840171050769344204083009288103414198384624174531291426229792984416207299656666982604300744328835782826533317555163046583121831221487381787037476744416474359913679539350800567288774691429245013907617707142285221808993830493921922381493703193008033493137132249670372284411739465481267583771911798356028642762697419968698214692018900422890085227258044629853603701855787159058964883861326872336003120487214633959102412642384791018444439022599757145151694473410139666471055164472462447314363465832402639795203360379078882873217439685349632060511706846909198246398468667763399623229290145344715572107559882052663040349144659411738153629127781263942317436335419850742893728778606809902216474334438270523862459275886849594594531322056444883199196560174679003131028280953864501881895795475346239240864415318724578548886268075312296003040973555542590262104563358109008878947297002345454039366222308216216777663904160593752843262349018304519375840919855984063134864051149476174012317460398853104736843893286903233021229955117379590972553648532723075440881739774689177150052916573059259019278421542745892215331336574814520691184000)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [54081270258100586457595462886723491299280370461729,98372932704185592008659946814248512886,98372364796716689761888076291212504440,98373338352377665042068425759274233210,138849257149645088184401166060454712648371771731326,54081180946220130324432094024460181663848046980482,243560388582131835275917852477727857092008356111150604763890904575]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 52019945143829796596257922289501510199578914825604632918766342766424273928283922724951477401251140077445637167748954527363835014545820663666055889294589659914379105731962895811029302687816123841004432369294072995459689938639796737068880179329158483632905380401967122623039921276215332669964361085976339336449266694709474322951068375190690937169728991872270995112381714068250330463233166036622851231414236484387379816110546380194778244269119682512648876576360757753796308228425080235510303785350541542270115582524695186746005186940417886132519069185539586855490526140044420447491069207367345171093973391801002836648523632187347653434403487569575360394692521069577325967368665175243573303998276910229313894038818201516821035536797504819305181303654997278916517014631604486446800301880990497182014710750491505557187664802956348639918723567107372232673442735671036419391828828629155696195083794191838879192203098288762067828816810575899267319089818450794701527581626229401964696192962139575703484061566723751267459172442825081383735173883661750344175509026529218416948580314984601164194780965111121161081206789296787184364844260145604092232026751806289288938487324704760663046360302036076451900823868760642946727906846052918515063663974321487849436540197403384638210299258579725520285937691271513580723281995456262838031968693084319712266381822202863283159677622855803955010575798814715676645295637773714852960073909816511404882641482999330778951002423371141635707197950329300160678638506168270821831804384050250458777117012398989854588924831986688343461509234201987637250018915528695365715039741814352083318388160985698738499551842745326430995519454189091387055410523836464972750035231645269494491274823560878180202024866070742659362859310346734155767154341165626709935501156328332068541709929063447698310084747965405516778858867202894599752756909710490744828480204401453480027948133205306534102263411338839057175031862607962597980224700996009379517033673903355713404304058776301626556937236278667862521647162675935776125836656548877136543943923525218750598647918621084023005661196663496652217694974798539022665282696488848950780452173710439568834175525335892435993162890854369474102666392807716335813933385320454722617772587812837264859323254342349204673890382707262228897341403718339074503670464122207673176442714308567117815433198515438865482729241562843415364926108739063966918604322245798038687227570237129564317738617157069452041406435028803863672915484806540721054638776843715888139563475569783915174178725305990339840881995296640480363798048968416010844829227336520399098592770367887720532448724334429234471298364290569497300820852722718933010315666999716691304337061898798945156755871611937561564061995258748364509373176800075107743972781825820452861550795618195332446191604942019937409207292424)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [12008127423767974138923289626472229]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 294 s47 28160 (Replay.Compact.unpack 294 28160 2197450301450160844690753842809941352884774749908735943617329303758447399628439649131948731140449311179733441388265136538340570554761983590506464070660706129679187998153497769638219181227195004360576558904520583850605298957655321764230730525211962292050858585457262220713577542935946964881456228016093776176666085970456431589867332692770250460081099190243015966456313071211879522597419527671843288590297739476989483832217045650248460316567961777464682783555605610510853087864683086862383818793625119466620146757556549123694629620594263486889690810613732764692419805428988826722309680877523851716657381163008574816451998474414191678378706369522662227655047661606813308811618043569114607713591274762876054992355839560981019774743976783958694356040489986447567685071098647131992985659635927865571011252280096554755376779616385734610861984040182813376688722429802436670467761238009710738913563382458187813575437019141896754365178486961256931702469373572111234946491089230252234403637297924865299216734421362277494947599418798348130880677496124568270541960177846179210047443785564976488693824706671322874120038359029940257039745557298502684026033202784083113535070846278360409584591955523588579932661761961673935479343146888611137245069709064477018752912099668466287191477997700074423624534357142974537264178128978661148184026541100430711428400633336885337888824063199311824490511426768809707186490483637977216041344340459993246646695388283824459180489980204999203787172945061940290949464204257136303902118451770673136877491283872640286015889106867067439487317753977556615342863938586887165990299080740870588310284)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 356811923176490009956024002598397201369530368 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28453
  rw [show get s48 28453 = 356811923176490009956024002598397201369530368 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have bit3 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (356811923176490009956024002598397201369530368 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=56 ∨ i=59 ∨ i=86 ∨ i=95 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356811923176490009956024002598397201369530368 : Nat) < 2^k := lt_of_lt_of_le (show (356811923176490009956024002598397201369530368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356811923176490009956024002598397201369530368 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=56 ∨ i.val=59 ∨ i.val=86 ∨ i.val=95 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
