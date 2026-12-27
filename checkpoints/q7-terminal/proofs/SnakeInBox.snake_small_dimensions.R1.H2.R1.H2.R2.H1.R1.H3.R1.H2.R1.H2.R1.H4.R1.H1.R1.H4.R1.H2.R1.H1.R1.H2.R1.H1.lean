import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
def a0 : List Nat := [39464374273,43759341570,52349276163,43759800324,52349734917,52350259206,234555518615963271040208903,310099059052553,327691245096970,362875617185803,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,46981419026,59379802542100,332092513292309,340888606314518,393665164447767,464033908625432,340889143185433,393665701318682,464034445496347,464035519238172,68176969437213,354085430464542,354085430333471,420056665133088,490425409310753,349686310080546,420056128131107,490424872308772,420056128000037,490424872177702,490433462374439,94568470122536,367281180872745,376077273894954,393669459939371,499222576205868,376077810765869,393669996810286,499224186818607,103365637017648,389274098044977,389274097913906,420060960624691,525614076891188,384874977660981,420060423622710,525613539889207,420060423491640,525613539758137,525617834987578,164945268412475,182537454456892,182539065069629,437658516033598,446454609055807,464046795100224,499231167189057,446455145926722,464047331971139,499231704059972,499232777801797,3327718239459403756234183544902,55035859015,60404699208,64699666505,60404568138,64699535435,64700321868,290175256984305836835213389,283700041125966,494840100851791,494840100720720,565209381965905,494840098885714,494839563849811,565209381900372,494839562014805,565209381769302,494838488272983,565209379934296,283704336814169,283704336617562,530028768432219,565213677457500,530028766466141,530028231430238,565213677391967,530028229595232,565213677260897,530027155853410,565213675425891,31409672292,31408623717,26577834086,26576785511,22281818216,3664450022650534889795930886249,66311589994,67385331819,65774129260,65773604973,65772556398,67385397359,66311000176,66310475889,66309427314,67384742003,67384217716,67383169141,60941766774,60940718199,56645750904,302267762492004626020765817,274910391472250,266113224183931,266113223659644,266113222611069,274909317206142,274909316681855,274909315633280,257312835670145,257312834621570,257308539654275,556419732115588,547622564827269,547622564302982,547622563254407,556418657849480,556418657325193,556418656276618,538822176313483,538822175264908,538817880297613,560817778692238,547623101763727,547623101239440,547623100190865,543220759761042,543220758712467,543216463745172,560818852565141,556420268658838,556420268134551,556420267085976,560818313597081,552017926656154,552017925607579,552013630640284,3723878398533908730531425292445,3723878398533908728332402036894,35421874411419402932386,295012731618624758158037157,19798008903380193011783305884504232,372375571151522777557373101,24989077518643758166367118157287598,19798008894916531484673210390745263,3367464101452977980398979584177,33798524809561835737272,2436495720376259463441191571641,33797930334414243958973,20528215268028465947680331072147653,166173459780902727638303594306700218574,20528215258356764188438848204869842,268413411801764570440962260,30506011840789780536692814877724885,1377629194268783700511600540070574193873129,110876004586,664309614093530952748518178316784275427565,1339507599233503450331789311464524487627001,2436534410725430145576750649594,19797553283410212199752756032049408,162181556497696458340464649410822934788,22464747499504547002577532026141396294626932425735845528943243155074461883703175647555,3098711854958350660,3525793483072124966550763606341,2476175090564401213044498731336,51629088659796043473709803806264356969954630955787449072849323,3525793483219698919154666082733,25477212356284397488626874939511220,1377622547479747857947681376623301908238777,3819169040028045754,305890850151293329282339259,2476144861367694263810946142659,560802207470025,3525793483072124966552911385034,309521760167618547120083405,309522350535486500937535952,302259497341767517918794194,309521760167585557207355860,3060335283479269315645158265302,5442024358654124405543910168334980481301483994,38075268793209763008988,3495149591802810846,3026753237907804640,3603213990211228130,3603249174583316964,39551188485080512336358,3675280381415920104,3675315565788008938,46712951278,26861305980577678692847,31583672463447323906544,31584104822205691007473,27451601799733551108594,32173968282603196322291,32174472690159777059316,32174472685761461817845,33059466045735098388982,33060024498686499099127,26861594246142497985016,33945143970446965805561,33945288098829181194746,360275538129070279925764603,27451890065298370400764,34535439789602838221309,34535655966782998516222,35420937552734740287999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2521543967224267301589634858108064440556267997461929872054101236948954787995774382647539840464396522113535307727866570445493302917214664824758623539799903186685828547949008551845938309751671032711437546789021708302552710483239494934268189552765513065808563670333102734185278432332695462467655818927486912273490085680531253246026526968730121399200775311677733326995150356828477544762339269066235733829335130377755052038969765307366457839115763185490417339092608968444069551548885259219384373733756901654409258996950553152856472417160256598531335573260993826578300554619151420779803676536759498776251807831068632477810408247784788183169537193144006418124847929968225579634177074819019681343401252084840370818207082915833293556049063007479127310036052615454881079909793642684319082706731975003920702627949225222217309384124829373670195535076725183994768319654569730830082340948232152608234610656909192509524055860783569833579617884813196195285276667385872152446489655564852543728697442401189121514448462317029764009922244758820200820571752452784892994272930492187161275625206455755687610885122179459527053741299899160224499769889167604007233652927561049143679210610575835742869026933156200483947113359695717043088865113010100172221677128358748506550557341108037048502768540346084107849760676479281620323870908225241591512621092122994548710033913505143171204499244896417590911683514279785385074665658023575406538167179198527538229496590359880924969056993922661720899673562029241030257133111122862845589445928873047615832432011504411445409105560094360012551304067392477020611023282569659000837855288574574886475018351999990923977031877136120429132226646107695953969710597226616016992683436968599727694239806594711727295817970973328237281139467909414128176252638409251765681882250211707276271052520224308314089242480498619942111535672506175225843534025674542872063361365221219492892343140283698617734915638543888176478178614443516341452540250575930344812356351531125727367009310848652740217245994429421975199476428399529501908401792048641905053536689877080909703323689392440906794117637837204543872866155912388205685005537436544320696809296470956692024364134218589102646495286747565153055686204028561694849477604682053368428864993182005111142372090929884360724396887452097406050444338360050805830977559226443911047055355197399238576317876019943182771694125998371215711634978092975418673803915400085082203142269095351599116063546204089908159426401053255605744893308111659764751905885807703725461901626994297342222807006138817244674519185402880511950591792036289654805212337710256610228322847823596489657493724166042177472544494360458440660199683307503228983073267368638948547555621703195573304891756339952482520131425975303460246758478683236337794986224999901211340597300281789489676829598933515961202707106308755098627809803811473843187023983845641325050859230380892272980910777005289218302808394334042305971816846081690656597079843906219999570359893507265886620508808912550936120064320071681942418155323712578092223561758353205146192452295730061923030990247288767165511737227406025606908552160652319951964541565132136859270591700696537183282249658936480307882167581906861768241456590019136167144238296627908578860821007081884863288318142446990531202324401252044472713265267551099805514095880566808792277367552121728362711659525452112808277118265538287228748522708645533113860043021103464141074981161003663394082560602949893216510759769643387841298512791622752879630214849962689019604983628685924777722608932716905075286183597740498476329929296833506583751082277458258226705410997575251719435936597596502030443953602441245655151086620168902718894582586334317025504631193602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [35421207775309989286400,35421207775309989155329,120960507810306,129756600832515,129757137703428,120959970415109,120959969890822,129756063437319,129756062913032,402469848453641,411265941475850,398071264547339,398071264023052,411266478346765,402469311058446,402469310534159,411265404080656,411265403556369,3855521139105272339,4143751515256984085,195732667798038,442057099481623,477242008506904,512426380595737,442057097515546,477242008441371,512426380530204,442056560644637,512430675628574,477242006475295,512426378564128,3927587530309964322,4215817906461676068,4215848693055984166,169344925602343,450854266245672,486039175402025,521223547490858,486039175205419,521223547294252,450852653797933,521227842523694,486039173370415,521223545459248,49586865893890972717618,4323948278252311092,200133935993397,186939257492022,472847183614519,481643276636728,468448599708217,468448598135354,481643813507643,472846646219324,472846644646461,481642739241534,481642737668671,37487819673484642947648,37487819673483569205825,226526510551618,235322603573827,222127925072452,235323140444741,235322065654342,508035851194951,516831944217160,503637266764361,503637265715786,516832481088075,508035313275468,508035312226893,516831406297678,516831405249103,37488107939049464074832,37488107939049462239825,37488107939048388498002,110337102419,138853807111510748145712965403288394262888424837725,102284038751,10385831804612796554405292660101733,37783417923231691838055,424462765625961,37783417958417406104171,20852733812014747527075602329408112,459429742229202728121930357,252568005337581484426898824344882745979,424462765494909,35421730280835748467326,20771653708129330985201923576828544,20771653708129330931158728048382594,20771693327047029373729149726495365,2505892907717904720897030984328,766340221563206798700276598905369363137731407322452625,19959802656719111316161719268184728,20528274632323753132866267266716335,110875611825,101211935410,6302379023699644316686399450667194393735064635298018530029,3296984612469412590,227304030166014491901694705,4558164018255500019,204721639496670498505683745761158370040,111948763897,3733767407458171298338078069499,696978715322273213097510593123601095463676,1377609913728114161294613526773420278813443,115708039940,4268572015819476077876124324613,19798008903380192885403207074452267,137392037979602913309452565247773716846504810681137,24989741192331213057467363187364674,1377627865365445133047878256378329244537673,33059466041336783442762,376077810602865,297428516934245598341305202,4233794912984699763,305890847827435921559163764,302266581756268718383764341,2436547708761781862111352918903,2476177510334501907366596383609,422945496777912217527615001931541450685169039643922143023243105222,27941639613275743753008566938435196750138536788272426696265107230308471781,506865626501396518972882178362186132030674116883586569922048300021,4664630295792096187942520101912375976287560463816906145474519910454271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 236633597828345888859417670331262303778276598798077892660754431572627008659428333493613197188602556784392072754640294493352923229133097224676152911573961422993753532423553004662440291633635567914901923891891630242234930762752323109726874122095535026752907548828262490510435094278943613164673539083149271073161589260090168905727593155134871959837276753810157886132456681327713717880962015585687806634275359181057444411339540638740556051936646006013262949634084607549949023543122717902156068483750066558699050898302781318960004014954539104246972218052972595343297697001201728186351643231220560717299635962284169830880487743472484587847314807191057605197363409713256233449144255584832952666569144590206167450101667507734648975966120142530597250019648756617902407524142244513560994707335109065268096015950640101520630784563160618651275663625545204195817980268675705276723413097498922624957461764415666509423925732757110197231950432926370417654563051212678674437103665456270730161260949605813142821632156629454271099717045525851024861534800658899610881951778360959454632189565544024026201172694600244229255110903686534286048387898844643846315923725171443942974825914630937250915119484235756918737073048851394749427810164180252295778339862271999821086469765205500372968813391448823265493558691616925551332673436726627144426011165941574237419946984568541302314855198022321084445997455753690697045942647506151689607046853245351012369555819642571727565507512330410876718685257340906591845174755707065620224734799341892096154851583324013388304443091607574998208734725611943748121152170694507795464461716218404435533069567150363924836503534821014536780385808690512277752897443938484977048276526495760416299684875137305539715025379621489900957386311904265319008580392800423194864564224591878660123850825498174413054665649410757233840169336607589097185472884390466756613613141903169764769331131099595987255807959668098632343815193560154529898382318466077782066096259905665288270750581336769465756145292989768784790926306951189329883944031422490949036008443041289823440391208987899313058069937806569278376911867455703719952815725281315702453933205124268280786773878425224405651207258771976377460727115781335316238211554440023499463057758066073916904627480269201251793457732919343712431798026627885968617092598995634916546867267809132383197551368949606956762305067644294465064204850902726445622654049208102435219862563477119359540854697941081450228986597616531151381188026211752679722333319175888532398619443260100776258648554332134533058208143991776764967726359110475528821099757864624061900748831767160499180203959427104522136768440505974098219294170882487905221398139632597675139565979657258387323930470323701565439215081613227443718135079933425169730887605620147839625889449637668022673907749394127825097935115641131184805405930560392607193422104255307440411192671873235563933205247394589468008004286050666384979325853452061471968479954194266043619867093439524689746167149307260928508400848189273942478762858648265380309353746331646792748762637669155742338514713129731179906051858097508867332204673658365087828621466951661614044082415378410412167532669624764135106274275755116171731640326759321414244877693688848853971181253731546289672197898314)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111413072925,101211870238,696978715322273232442242402471338898134050,302259497341747723753034788,95841588262,658863766345693713197981289656494737462314,305895130336658291125097515,389271950136364,3188915816285049901,2535598624693243963167122986034,382673269658697,170160413096382637824875289554914743372,297430878387738208871060588,91546621038,3367337155829752786761340818543,658863766345753137946644446753577419543825,225989287270827243716491022666669102362,3410844678550916067415303255637245288175966286283136938525897987626416,33060546916242468640177,112483800516,3060299007143878265346250642886,631625222361400860412625312357990850500039,77102688583550947931347103852014474698,15360886124494570832993370740918968942427632780942705887483383283691178110834738599380,305894982618590513372829147,37044485240394988852701,20771693310113802712812263113201124,3367337155682124784374502790629,766340221295554296846518021893030309366704194060064245,311559692685668545233975134981538731334996376505582583572688410485425541021923881423589166508155474153404389145581055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 588157616424689545398420080803027572676618369513774754360280776618707425157881040747228203388927478855710617958021126443373286212427144761960108062869537869046894187390337921066422550773296369017698819238168346010184545829619282421151297041829048806505373636231695069850772464897855649397047413930002506107915302075087625955783451116829480910591231956199231988472356907304089521779471865876858685160496636252370688495737597606726193606141959967351277405994011570297151843267998212601070688225699796391661377877425042287816568287282973330548896193005291014419037499313296640760020512642926039074144314745277551031700375333547338296254185156084429797857927494089607656791252863362968736390395672006772445463028775990202759773927713044686120553438986611670157379077071224791321512085565750237389575484310226761523885429046888709707751302614115329221127968904915053771676562573667230677248282200789438043908305137464211694193558071132195875913193835925874510657788724429692298084027298451300186296054554661742407032297638694911527663428052752481262722755178540090950717245643970828808461369312048563398842128654678866552131042702210593453514181656641568350462724045360508591611293152059469925627151266188314084730149436760243782764283308833089910440966722203565484730729678935464841859273329735437791790768743734882917079595785350355171911755635395470695719710277244782119242499047310447175444089207829565776652424362679271746714272150028078321950020531396345682980461197843892836082603962278137356734472330572796386662418309988517045980775667406825066514368888565417932075082138381678550818754764245086339961476510944594720270978886120884666908354816569344646553808991034261074713558345334219578507600587222757312496026270433175185400685373516680998015084347143498082164378746149403692844742604329226204111703853952790963388044719550029667726180206503318135536498318359989509753412747968732278938036392838786993716619609127593849773224660844332570077087366171554248127722590726585245294177517605759075063579454942268915258240600613061402366526221533324140766927487266140565176662572371929576643764272119160772151405886797230519536367556355767855964311978950662920602656011961679023996687643403305528783273753000455604771190938557176137561852734758655967509603437745085732045037049751414808717999414843346976413071656599997127360075481552738366119918555152843765293520678935329435367081718652242398765578577289129349777033082715718792511732813810522669263963608100420661546359077688878352951765618858972244810272937174340393493167946547372200207861618972779650615286592254264118917560196285529794583479862844836461763582488133528510722781129837118486176630549320202790828094849736239367847257670297159534012681338836633690980976407370981821825212076127552329380288059040079687983814107912995620)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [92450728810796464406788692400584949464359819154993,757356368455943886179521749843167034680270882113230458,275159607235239617199951386381386389118,19959802650673595657284596691277444,275159607076763946997125635692680582812,2535604669322342036312996517594,47963552415404532176605,37340479534194119317332,2773248033166826051060082415445,295012141214655439283820374,766340219020616946417719800509874026402095899454904284,543207870633949,3297006606999295966,28042366043830084114401,116242683874,30019174585553181907322048366581731,166169159375224668127313021030262183921,4165728120941410566760249542873673531517800779464981775663827125016575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2093440331555878684346879774079289743587397473464642394287233049103097014313555238286048510618647301078799413581791670375355727562532441087543241290986577102187554082773653451353269754582377175802479632700244536066632569114504196233400945998043685398931737077322121895640712412807048483925185859711955463588205515043996217371329833927907901789422439336367980446478665455899917038698816710126172494412463777334120443212822040018403375711228594368115969224393787985357781061282279086041786132770716446980849163408271873337315135726537058266561390142444770568093610504034022942169856335205713845315596622990685333301069732860286874817269302550742263895480129931827949946599813134988051802986624380443843010931396788937030930492540238806475555855261867665826596029037925711050585675194030598139668459550145552106741346456959941569800851782449715857340494562686172570213486496955477650361582134812086176122695880786891502831982652411143282200203555376809607076169919513051243282489381370220596212109642640201955499085212955373453066893216974262525407529339320831135447003061871399244115369093118025360221183954218950630973785891425066398608890240084459862524162507773215391694369676712312320823954870393783212504043057916296931475557020554998884296809724753056689394725170312336465548831203991296576058262375906910911896906186747542846539011048019372487548835741359721998763375950986815051038129922412424455614030913449630580000761307919714099906057369968153971327404924057923767552681420708365428967242931902366959593209196325775694326063925084237189066158563965792172231632590649722155547383128211826362363624731092788874440140373945941272561491739992104417166750079225742709046912213504871078480264415610684816736436231920250192443556821270592938957197498047711334221419926960053720591362978567502534259478204315044566023860602611663626804275549767965844201586718691684086955720022722608191088272797081558098042591134400951211534716186875596099423317395964857673103503881890159486927778024433490809555119159667241211997592885832951406480410760113184781356423170372029283674789880271496369324831002140603132438759756763482982593441213464294796223318596319805724038937238450792163795234004860273555511136449173728876338843031863909461450309584172176530290678369003641400628601692755524499930252302299262722216014767472476329927173137849389061199938106930189121994080010946538957235951510073184300496716023337612317000672644642978354359496612056155737845521536712844894614296555001406043135111056110706380786768579355829560056326044516479636011916799513225164966102603100422047224842643396442334221239286673817173868158478230991853563406448148388267905290396343984592070495397964027050106334278448769979011098020692437589681612203631398641299885649608262732677009562199770676231325483712)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [113023031411,95841327220,11285505692343544169766191274552645283064911993,297427483808464691270555770,29370187000672422627866527957063803,240600571909508486167482597028780218492,4558164019866114174,92450549811386416341421457029446006696392339888268,110875744397,137392037979598261012378450374056088659063774943470,2476109802223687286435412809977,2297893583935381533662893152510,37044485240394989377833,3060342537476944929570284116267,295010370147111172987033913,4060590835221856577763650640300,757338830213261231465247428638329076262307432443582920,20528254882109575451477268050909644,110339332557,50825448129887097565148298637534048652957605788555416272017905,228897911711948308797499033158468064698527940868016564305717648215822742886911]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28896345972489172281787975769915589925076502818499945216083846486072987400027463008871329772162525259110879031710177638109946852256021639353854250929930145239663407977343862377394052439942380276820940493161310115933017358872465236479776036556688011701405777948959856875490450690496670299917458150598339807258637779405596164205307802982012294470250567068132339672803197104167420982406347130526822745473061292648771412429834209549720806778793438842881192780531140020201930074111656858744916268617646474397052358731714231476501157618901218564830090155283088895533578297094178073780671305410879200175838007507379921497260151254862459491638435661667273770497656404248819551149313958234646103034691837124111071776217917499342868938532823027766494332668562746101756400151706661766318094562738323185011114297887893398211226403506019746040260347883761552692674871787179219253750927765240103911533532147584053332661151969009558499958187691668904839969258111754266775250895283713930173513713971968680225428526379147031062073943759969183596848528724053551891166591227179628920113792403120970642984796149343727139663732681642115959305325099515808594137496489890043252065157845096745134395511024759909335521288029509277689618318623865365802052790214593358389687761942127017816321292677983560941045218957271323442050900920252357901043485215692588486515366486920868359206058787146917298906492607994904833675634974966681145270209582032526204775364719211329393927197270934287959947974097412017951542261109562773303789323033789998348997857161525415230260776347095796590799810125370089794963496471341669653240044158313230488697870613146479223892014777977308174240611326125686427782259794155806240164421374830075455575773216570927109642356560029228969575686444593001477864793176103116458932989215290815567231586299076818356046743956543579262323125358467208966683474700144215523203194021347997077817750952528748832906631988401006622562086062862445137912267391588840819104153990262814611458053945035699713696647763267558375147311428708810660098680058254453117702391132714359124352944606635552687437783792337850547147420438734524895577242585578184374553381439264489428736945302634168560631961465248932207462723603648392704316321310780576400813226970790650775688288372949147540037396930180017752745861120989890110231940864351107796723882787860082832989584634298360097508046031062293382660332478639570913117450918801056736777352156596842488458841379093647214500803922406126395444637752008673151750082490360644354327871702447354559119094923508371477780813055865798731031058392697137918379947073629522676075998924515162781127558295110904015756162163813199423708035601318064602602056071503891443209676084047572938894735512957843230264685733627799651099258246880212558785681758467742219475724364405174078796216329258390391805)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36159041524856930900498,3545613823508074340164679440922,3585227905355520340315736447542,20528145862373033989299871465904702,4161768112786184781,114096839246,4143687735260191417,34535655966782998682343,285334240503047360043424488,2337458098200963729383291525866,1125515575128841728958130602754941147455775091284810479,92448587672517238546286934719434592726338363104083,372367600248352166950607702,264782796933714012697697111,30507051840999017628772208966638426,3525793483219680904740856798044,284125610047548079492995934,30506011840789780536690616122514271,2436545287220325404174139562848,34093060229596624231267,3909592909584472932,33798524879930579917672,245917078204851666774735741612851567465,37340479921271341325163,111947717484,101210299245,28485087901599113354096,2505856634630960251151961496435,305892029842202923755150204,25475914821028758782506226741484433,25475914821033333575043103780150164,664309614093431890942956027648264696372117,295012731564508976067550103,309522350427382521453517721,37044539283590517300122,4090301396164705704361229622172,110874172317,84567301022,302264220284781517201021855,302264220284744117965888416,97452399522,111410912163,3080142315842685162934636977061,6204104724386620283034439950200159997787872055513246899114,19797929666749884663212764908788654,309522350157146744278916017,420059349457842,5442013463635558474194185435621590273326980021,20284727293401215450129747753409464,3837530919917460410,1393964740830467256583176512441716046502845,32912918909462147308478,6130700605525378461858385939013155690116698974886499195843,4125668937894861764,11419359156883430907199793568366261349191916500,11285543770063994364965852219971980152055405533,6277859087371836041373954988873198610507335569952998038502,1361292982525214582860863865667549520272360,33751187473845911129120646773087210,1361291652729232089999307235295945624722412,19797929666753426852461062468541422,2505867516882050368063757491186,34388856743289251208180,25962742186043669686324902279257077,34535403758604379986934,11151646761348331598317585911633837668342340602,110876400635,3179184782133857213496648735741,1361291652729232089999307199190156749511679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 418840652746496721165575241691041928909001174958391850955727481763950561230367400590083562044414080738088477021573003802175325364567993972929947739995257566396181145944199772052179277797604913694956045657685647888994856633388108087729056741842171637326448260854504727048815592576266859012674769892859186545827756355368292142868649994860258884532107536954064336467096450552345248961649704153033498258503193655945348918431444792077334652496820352186942477665282750821397299721866143360912022656610287131091393010574849108779266854604750295744885830136936075471915319401985283768453088421219922487887683843014259667718318558838475723034945264329575903688793231517464575864863120646553942658240565217428141653552238498567395098074071796540490896482255874898336305037509421315731678846848130953003533291788706201212077759774721240138443084569544659020230669419591315780617079789193576871443537380218106199181182695294172016793464557789936325005661947388792961328973262714997504129753837911540883674184882937480885557770416618183380488891112469355502514804261167006270852893658673906143839069965612660673429001072346830261466647616592742218230360481225527774158410332186082607033783837712201314449112124666849227043173821969029889801477435215795366566945503238184795580352275456618695439611534870849623437054718501123273786736510344858517404368089647936897526285786059330445776314250005631532791300497883559727710907380854953359024893759098437898417893055203715733544929956270636922509940993690117906845086330276050113882592988459971912949346504768518641109090399868176925410383236523174111201662593998113182573208203309722372942895753204705369002986974274506463539493701504563318008472898090989115393294683582553582212814180787103685159749949034401944542797195602785237574491816952793142501185791562269277412399929072763553831123302870150069089879218075902666083178171960504825351756838958695836301735653184650451420419954068248849291410941881576759970997100903392255139605919232300692932129791136367955185716425251829549060036176298110674100871490643356777723923398258942539930348146739419565157859248320716943703606980871559719369109132589888214839242672978898216957777378873945409763309367583521246983886470547845187493154086415612352156173351787893599910679750739984657830310280216579990506426582561205186303929778865406261650750649403376875960609677499419470173671183061049918578951287298656652757498774423356132368364097463608410337375346911841608643407736803234561361336979271478823856600958973246971269265972021774749467139759539071029844426766509253882160556783709769863571144049588923407206333214418824786495408953169925880135038229766793884206331899000881197873451835812876678473159159669831931890097125135555222642596927372534666940733677387785608802390820593495155635210344793067982652698855158452083314732360287483276944671011747465740897130617501524410821226043072764321266304330831928916075142765745407421749547741929988756206130687759509691379211518545986686871361416612540)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33798524879938096110702,111411240054,86178110608,696979375635865440794415236072799187311762,5665053592030575735405916436074539641817865363,4215499005671873684,273244834714931881091112139,111413271785,421299991705600671101969364994923739491897320224583391671615397197,3070273862641348312204681223507,278086737036176476679150943,51428221643747522331187308220226896848237486723736268820094318,37634726994360536997232,28485069856414278294897,309522350535468912777796978,302259497341767517918272883,27599103485792448585084,305894539031988820267146626,2416692307115412004495775014276,259946650843279549832830343,86177914248,111947914633,81092481654303595578169957945149955467,102284434829,86177652111,2535602259293131206185735331218,4486062474623851923,3909597298772549012,115708239253,234558618083362594858605974,92448587645293319964616072726491720324736625843607,3763491271455589190032745700761,37044539281387735948698,32322497081878637583771,20284737199339529108391023922519454,691536856232068149970167837660586129235360,102823140769,3060342538362460707106332810659,3783455472735853074806663486884,113023688101,101210693030,3179184781248341435960600042919,115168157097,36896965337597373914538,309522350535433726526889387,3927268625224670636,30507289554499599320766981722611119,3873533337514745264,3873559716936424882,2535534551182082530048075537846,4486097646648499646,20771623995149945858724748496477631,514598557031872,543216461684161,3525793483219680904748104555970,3367337156862716405091914096067,168167626342667077481096016652961881540,102286269893,302266581756145547311455689,4269924863460908490,170161387176995478397756489813611290059,110336843212,1377629854744139937125340879602703173033422,25962742190879372964783418978082255,103895571920,538817878302161,1393964742047372194545307803202066469101014,2476175090564401294441648299479,116241898968,1911605514727631531222955367914,115169992171,3369075193469050348,3109852876785534289533557612013,3098751450800823790,2535534551182082530048075472369,3260977809441562098,301050571450086498612485619,525612465724916,86177127925,525617834434038,372358007887384040822152696,36306561434251078344188,114096774653,116242882046,4288371794185216311234034212351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 97102885431543572678179239482140080409571738872957278193230837733460566023226726516376020686305803911199924396833527630524069677197356441409711440788146850797743337667217662050984580035620781141547681465773423116594062675790671725267505875050818704654786734073690944181552010690482959099987387100163860952190311343168685169066078625747106653351930150392800318678061878748503138932618851283981204431780843848819122021230122787585831797314945088919737244127423034693876224285589937792407924091495502241330516389581838124673497462031686134971267907737627380228146903189573016777196786380097555639215334089790933922768084696294143623537506008552594927977418705355845280530857618854462292948904404351982524105366920915704707223309185814667993600209761008591675284684175231388031940937174230361123518593272450107295024341581580094578271172905462264993508303496858716908009076090694822249674361460010423779658846798642533752104791988320870058649684468215256445900717118040478095852574919143746858078472704326871824322142326196996710415583091338929131203346586223697025591081155707037445908431329636156323763394479599849349973572817208206802672396262675059248991820533089333093344799980774563239476716803991521105794149199971234593539758009964361618104551060627055179096348192430929636892080283409453585179632005380550513379789184399131046523181656778791477297885748491842719191356739148289621801840586085345716274454143883601147894309457788095909364651836530267460099688678821769774112776528789419737673035977840819150924404726963761909667545750200967205696414007658766265726928400501203128680372822691065708062175719739347298850751782465606047029095901430723444254651401624454188550642468833470459853476151991263597430285869676488719080265986225344467648116936344359320162680671710081535912070855009489168070402768298360356473334405337036951098579371026204127182109447548264907359545682670979081397283449816471483071437599974866787711060680985064348743630430809453871001140257178753352042256127399374514622742065004733563339484856509679689590749655890296356918115667951773734871576976840683798075810137580130106245737762646705585265115810862651981920526242675711777493837993190112963018851935304431615691786645515800699904348412319367157989087450203171075672461857588694088118361015214189559398174307489086373084372193053690974479845736869606426231432696325784883671178485190346037167814120559907478675256043708324568720534275946456562236822044407397908390438538313568055878185525490713247225669596623856248736449496263108268963818392949474080780103705374333152509249734766569723754928849508586411493819039583942037193507549004613000492072097678034755286594806394235178551445120152986910888562062945901296430254205172522807624607345530616089815147934681514125889040821136195966180689108690730626141612962958413363630063173042715524883752605819877169675261273093738289572090241567924953046644505133366867368454415376449503738698309994927597713139088047546330437833911045670627613261428615370222325037398491903658342961930398512927852859864326029539471668821379080)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3377247925271176428908278783488,3367456857047645353179303517699,91547016708,36749283289817326231046,309513495017344054816710155,1399409255779554689429230941960204286828049,3477168186423909906,170156843362579415745483772752447839767,3098610698277527064,2535534551182082530048612277787,302264220284761710151933468,4060585991253355815747913457181,112485834270,3377247929994119442909709016608,112484326945,34978215694965711052322,3260942620773981731,25475914801686240834611530360069668,479409889451557,25475914766627096899847910121709094,556420263910951,95842639400,152214780576929233297872165124455013930,279293744178296237845061164,261159709220032413099564589,166171350162690550646343718591082864174,20771693258129254581605861172223537,51428221464134815236359060537575942430172610326736758111116851,556420262862388,3050362845242548135563302149685,2971262836539134603908104986166,309522350535433719812595255,36306507316255201631801,297423793991242611088367162,2416744297419774144188359220795,398071260978748,114094939709,3981525156077116990,2981114366697530317484437544515,170824946321165830320366159333484273220,15879981803174877145328848730622668100157972039,290176290326257328072138312,302264220284638547669556810,4558058453864947276,25151356648453666738968737533435469,309521760131561170316041807,19473411068359431344913098601668178,110874041939,86177979988,112484982357,696978715322273208258412699375977610354263,295012731618629172310711896,20528215248681076870153557364743774,84567039583,276875449492844469414927968,279289906678977981116522082,4486097662754627171,302266581756268709793832548,1377625206584855772932120388746023237394021,2416681425749801515345052081772,16949894941529164170733114105412970889039748730,16949965757480597804431524400061878429562084988,398071261109885,57260711428554146193022,23041411559657356126802582278905471,420058275716736,85080409585204574096986162697509412485,3098698659208011398,4107661106390146695,37340479868448875388553,424462761401994,309517922289964944664272524,20771099040865178006999031496318607,199404727513667443779312955407941639826,162184964378319173952458463128876818069,92451130262400761287717448157292766865372964527770,20528175640647991043404181798166177,305894539626554149828206244,170826325673629719019530603120256786111,23041728543638316726492927288286912,2436538037355279008066840501954,170161711675737259902396982686874738373,1938418523693341162266463522336540906888907,297428516916231213524131533,766337662775544839578062151176573165548823774724038354,19797761285142696344666353101872855,309522350427380325113798361,96378527450,691532202716999668798188919050690333286109,3060334074553449714211733905118,80427868042682279378929997840485326562,37488107939049462013667,168831915732862107413519435681663065830,1383075706306169596243650524668088471035632,21735802026009447979176904018893072293961801016431512558403759353180841866260342808310,33798308702757936340727,295005647258153567938289400,11463960657251325120805684117071213408402710268,35421784280022890716926,16771559798554946729451851602696545087358541575,93547434945363846906447504788401336618920149458708,116242751253,309522350427345136446742295,29045579300823467150449069700456216,3080149578991026791500423831322,20527739842227077573091998148370212,472846642585381,28883300214535773545715035251449638,408115665692349564735802693007711202339024939827965699281524137866,19798008897335121065679019956117390,538822172090255,28042438110221288939409,16949758826588878379705581992395969566388166546,3367348039703904180576147087252,16949894941529164170733114105412970888771313557,1137523270484680907589192322506408729671904277027233693,295012731618618168333967262,9318210499984561166271027779690501505897453066073119039410,15416493386690197004341560896561076,2327560624582138650465313660856,15416493386690196860138407595450297,162185288837445663945639202531988316093,2812750898414128418766790991807,29045609021056702072276827889770434,3525793483219752968948070621123,78563920677215563952787638020433305495111027269579,67237238206726293175827229297963489584349075611597,30830530399284500837716260341850062,30830530399284500837716258462801871,3773352469772257303688146198481,29045668445806545820994624224960466,24989840239634091834669517110910934,383169562584679498841203398722109850790496241550237670,30505942512520507714425988922515431,57123124856130537259470461377085268636566732589252306892737018131233603497060798846632003941291335268337552924671]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9813393746117912173788673046067729792746878158519925214290902597940780624381860263263891613185062618225708553527011441994567942506952271264812407303132336022681153808802070849575616285143480166585597092575708064094660585643303369004996330580741140059906921412418841172603836851332115462922416404053684620290816243003767325581195076984166990867292932576780953910048021586341847718979181787350954442353310562055098243580276991115730406080822136187169689479958808800627810810837333465150788039548489195720900442647853033503694761901230694155029432888118346261811192789898007438308787745247513423046899442477975420550573744076526840986011457736815929046197776318065831891681265158330402940316553774713659060574918224613758271401030723318431306390027015283936801693817092595307262048364629613273892867078044368617070841918126438177859198884941651683408700091555276241935672089560479129635075273384172689872754916530719066059765837336261079091987907876580747684211037765597570379591759592358153253126412242614987794630325795549897820804818512339430140379387225492602775382075828086129778614831635726680449523089795109240858148728481578386626351789085122007743346437420058009004480995027732854755804564103406973084071234397686954538338738169767252680556870017694507376274044160270981210032312413706548596690512243273768993887299376408113311488097083621580607382210808122341592875610021721440743111667337210561013611477263223074637004105301955918521016070982908495059015894234236725934210012472756703553146511940754945316120869060370559692283434039976150899931088016815997136274457904155796418055270632690695579494810769038610661705979533069671201802272912754281528913304303479807267683242411764744882695481653680389660212167848106151174593620691584914087731575523587870023749394126128239693724095492650805270070128934005112591635213758269114293422925147829978216445075181652760234862442409109148136179195284403077091281203733561445718510495115133976039606289873718109338518230062913324115247187289466594794429959271480853810039682232679197111334910659403462691598749858415155267401158975375854317357234476192710617567917151126639551945887639626700341669074185842017212269110560700836315353077925889075490857719036380459999306448497895861589969760106078191084232938782116244923474312667931960211403515082233624761925027398027112759152507795489053661298408929434957002443639124635196159720767128030430902413709046540271655329343075516788622663186911375621319646785169632695741387338671650983664670584894173272088918006517559821301717186891012354677916229525722764201780092203680362432430369479233301535825150318127071019266053070417231635815395099409554216604006720627604259080236912789830107033712343841041617050849151227747254911230792868447138846152553781873794236375570013355638650322050627329910310203650099610247144191772958582726285277679898994599054436112296278725260641171888012981097413162514389707198374672328093214631956275988749792127354785131983154257264128057940660575024755261161707676536276138704808648978567244571769269870117200986191002989633372760945978446087095816497152734854065739293899707888377339562886474086878499580220611462589622737866284812808552301624875428877373)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [189004565637748554730983525628019664357155762865140681820116133567893112070890477229711389,49818806847210640137313639856802234338041785408646988511354935,282916241343917505790713912,3733767402735228284338795323449,420060960071747,1377625206584826056320939964848114458828875,29371434983276348355459085185130574,264782796933714012693471311,3369068582705438806,124238924657035037933445530778989215924212600545373,1399409259918265692885807814021342661615718,92450862571773994210866135141348891605734812983407,691534197451449079293614622541557389369456,91354067310532817338011567221285623628526181326965,2505892902848324621792047931513,24989077511390203248679343109054590,4060598090105047969220530217087,37931063907024174620802,170161711170597271531782439770377953411,101210366085,696978715322273226391857163640258417696904,4060598090105047969220530217097,20771406056040140319321290149994636,3723878398533908723922275442829,170161711735139033661652505464700412050,29046688515652914812053868636315796,543216461095061,170160656485297881644686187541478514880,20284826341901952054494927677726913,20771703199131434919508350338867394,20771406056040140319319091126739142,1393964742534258987936692394651049270190286,3119739471842978618173023199439,99599294672,81092319711976897402439021695725084884,37045061771524626391254,44581063546094586318978779299292859477747399696610,2416732202847744537838707056868,664308280484059270060495355668404334895338,1377629854744407339435350540962693527806187,4090355797825615492788354883831,81092319840687598359182690191932006651,664308282836838591124717726966074468606208,3060318349957280364977865236738,3451284597145644881976825841198097236306989464227561648505783528857871,15543233682906164790610156259924816623520985916287734852169009763159476886667275444566,295012731618618159744033195,11330156181407113200252971848566998670645567916,309517922289964942516789677,111409930670,389273023881647,2535534551182082501458357330352,4161697735454433713,1897366487754734540372594634515104106206889714154444209959217696609366415191744971,9087470332275108326302838331417038,9087519874057114649233279112323537,309522350535418326652199403,408115665692349564735802693007711202339032196924676268006973350383,3114405128039840232777392211654902591283530934140759843325,112486949374,4149729772638447439439626904063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 117084174991555911837023815827100495599972601005240921202211137215537706341463339965608507700115272418716557707478590460560917895739182570380206251099533573021374960047166494219994021915955230909841672592756425174871534896664978715398232738732826547789226081432787257359711360988407111994766717075995174880687884751497954786878265067518857053148947702666015497397098425990629981192339026522027743890987450795137301087270894725360051181035746949326478965939018497692969662654036110135227892234322776725484033455220493403787934250665898668773906576637875235953221064258020534499200091450972822628395326928961181546297306965274030026230312230522166593097092019981778867262482101124573850398859289684764459604064596472844575313611957867040106236187668447641054193559783339761910155595940578437614995646310080951066936238960820276181499922620166928366667559029579204952051363162443946273933797677263343583346707225926598780010061761598722351088510098190612594040095354469369155082168784972174436461156966313674995751921110945903575614617912060404401401186339175661163487223867784710263457268963823488928972137480362495346976571212905316808237640463904386700811428956248558745762400370932219869535310709178178767074646053949726947970151151837752571053356411230971646645322596826394592968808893936463419866162743516318379327916790094042295434660789917924150106352190167392552191391704510813018557633673790349419456566366264520365924600118117021184590792175522183589142360514793693557941811783152969168944796640929896093888193298160532696499009198025846240468344897844372592698388649864808097594768845520828043036458686993018433807428095364619995161406585819794177840398823523501688135060281773703250258776575588746536944309779218465802363109627115564974619058504488588242080536492664389414732366402997182122274834160370307959780171005961500432835096296089086923062736980362912066827435508499829994112916658718605416432716316972602055987010237635278934685269304356781549509159212997061506688700759099312809215321957659149793885937293106974584156175683964292064948897774547619658683506962530084360719091161707454206105599648300490006455254340924335846770710772868824554431575067966800386917767807488481797779076842505990701353622339528568784438828516401307574027429148934991608709580751691554164606878001074997218093280502490967454884645887995890142325363586800438647367143587042070672736368435849487961438374530479901570712851204574283373315555597362747317763041706795946199076464997764962073808054589219989973364428237579700166192431602419603454322749914219346692260981380422193254030042274207405757779225802792796055445673332704874137841150161034940076130959728122756721345892755758748533515887919036929682681346266110008773795909416681895442147489844484062058108213782171428462523917226426417086002648367637216121102367827735372970965556561141410464014110537462279622649941753439936147817576933691988522766517029499985056507320793351666489359814105238544439713205834226634814286564)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3733781919438559667073521164800,3763604910925408868345191473665,31731876988162606309892,30830530399284500837716256315318793,696981374102783335374034364892250561454617,2416744297419774144177620951578,4017683700298621539,18986573848185814365757392111641188,696981374102832885620882680437318565536361,204716771243065565530794877637966471800,49818806847210640137313639856802234345298882119215713960567484,115708175037,3369068596664083135,30830500685095894941915049104417472,30830500685095894923902849350279874,25475914766627096899847910121513667,297430878405752606573142724,4341991255739343557,525614076338886,658865096222726593342039800743729032372937,112486359754,31436801094388406166219,28485069869609223135948,3477185776999670477,102284239566,3733767402735228284338795848399,5397422868256738511934819261056019812211532497,525611391984338,143572851294920413806687008161421501140,309522645737445866371556055,8311326904691163743700556498789552967184017375738497686660602106584115442633470833689439037727463,295005647204097173703238376,15879459168676624240752039384354393350372500204,1109316390876112628080234275565,2535607095734369457853596115785,9087519874057114649279467459519410,20771693327047029283534010799825847,92451085355980138590096492263665973577431047381951,309513052259448690256651200,280497946928769688545797057,757356368232914653464276606609402298563628587201504245,3451289535065706294592535877278229665444515836295702327397456473695231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 183889066027016682454202400673655747184383386656117052714971405803425654260752632672915837122240996707083306040108954187155911930742125104795336273035541645638709420101351849622488325194543097290515361546703343709303334395569278480478545662403011321880848535648331770409469300494799513037913276704279393928293651916189688172893857416312484669975613608290418735400394278800509382118576879115586345437448221653913322682068097415601160312401004110213631957212816977288066168506464798800755796138735147855942382641965853970024376338665200943125696695457219878274371028664282613072052735767036109587839345131853395764585513812194832199881930631943789236958601674344274203130986308496047980464129291386206880080742398699938292286457420730445966137056418458054905288188282125417987194786048458761830307893435655362457876830984136481299255880457024014352112394672932170080519462052576532176816631741597877527183768023977302150533863680581264411837560545258872878907368215710856267087222328644004356082650913792620287665029540580940884049362399208812181463602403790612305419178342970097413189773312177334640938046522106465432779852310519488370984255366687994103042774597184433918164882085956589015681709040394238614238969446012104693703059723504252485967811158955294051056580911606616338878841497388241441439428471395206119649587817841934910308909894179128795645261883248298183958182827176758182253205196399380547118797848298820127771874480188470690346259367425578143259304336961376250914381936099993748057506702876792243894904527830081010363767665386343452441926271668542135012235260302245593139264661872387364843129860665075443516336114854584005146449503335207398935961765011455569810349992999631307701716986035881655318225937644077355543667765877672679462895573045767572621687285276876261304735811640274372795123447473234501293986189948146827311628441315612982664564649956351745846405078093460860066264122169657545126827232159235380390892498941100768490759234204526421015431588341359903731207097323128809275480021294432246395537175146000361475025333443718395530212947493084031531631856160842909879584528817778224537820535052540879994470524038810324288345250937790390854782632854083130705710497381223979951023917070983433789122750753755161872351033224098023910681557012505298240450037705465233809194573488656466417983154967710877630560474068110748594489355397173213286606783123947744935623051572840460921707446667912854569904442381989469632396737596388100152616073663578320390044405315898299470647300896811967551938747405198894353138640711391446909823766185516532782887109471548991655303065223545956612616013542674704994379008012533999362402247999226887867136978864204941681685345845468479954207310576060091753628915570876478882872322524629717067262191935041194956454558484097341300647261119371243242265361086290266624021321434046139791375989447304028144348970317330129137362692500725686982273859677294090831274090172797)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547389989936579168813641719187755332907348304904,297428516934245611226211337,163514516882745764719829533313758602352,32765291012639431533682,28042438072833595483251,35126762484450406376565,231612119453636459646944646583214897999534250836198178815717595614193514357894,6204104729868589587521283671825530192531324620483429573832,113023493321,302266581576071948140881098,26861684331329453532363,393668919436492,1709746777008619101071976952247862382470350,305890849899091750149596367,2436546502197433750092363539664,297428516934113639766009041,2756530658900354260,309522350427276937195005142,20771663547568311732479262788134105,1709746777008619101071976934220269733455066,32765309057829366867164,2198841458487731985228906570975,11285467538842655356257430606776038338855576806,112484787431,309513494981306463583970537,642511599809138600658772494793726065517804,27940871156053402351675881125348550334975248886190100758193329023214331255,3410834803915824746688422710249715467309618123657399807772494861575568,5442040693537694842475675139881341223655581074,1279384430306190855219735389581933896710724614277496615761815296239854009567955812955963958688,261158971188027715060704673,23041728506161468258095874416715170,20284766925617393038301310037075363,20771693258129254527549463984940458,421299992073303808246286921318537948534650729923121203120697910713,3038668501996958415259803445876451264942307285533358172820206480483642333721437675,53515433225504905583292672323955173021034982880622036487099408632788957807234258582430336331426453910575068095999]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 970336401886987458270581241129404033410727997933605422325212073176464072414553014137798668356416521061750738706944853769875243385766965503820779857243607066742612756187366966934891985806716524805583047390470473116960069133250438361655802553406230084050411661090029601466574481550934072397309585506592978670194084274013458395584918143398378197089175217646505175749033201727932420895951663082471462360293478580111975923046774968644998207264314503207134112895153720446398896486248163072382136338402456272200075025187715268324298965205032022066698732636106284479130150222968183220765030437435862734180218710444888101254464091074900189822089884396329878574526919635720845632956596978175056492444412506451033380248611270411366099734287870204153356241613794429189011887609274161768259767005032702126877171315782027775199198742310623919639297957648508742848948597619338604100503083827735939094259516792192809178519443125265254712769252405263245310310851559885020762782880071803606649872584409652296542290067326571721711151264609018092529052609770552410501452607379227547258664765789929177209678323893682271316234231897722178586107996894038505061565362876818858481459989795403893405790627203419072049622104621950445369880212146090351171029323814366813721681245212704043613954809439722255372730334141036134068623257662795125823051565506685097741804876217578089925205263609535804774801018442964703829199261365524827061873654212835478529271493557444713699143116211374822422810354543895559754744446173131551867931874136229765445157130424232340408282827067585175871578561453455097589984954993612730648248598556280818323467868315729616527106520788277592495613829594734904795340618975547704725055310877738031089692688858292289811268638774179447090358572100116419148081287218856763556019296438066371478215506943876544895415130224429266243293460910893032789437138025643094440484600292700409195400947796611750477041683426541718126114932588038560237783909701951875087831113658071285587164697962848817113337379645744829993252745952693022993964340633588518378476454778969137250311683483628448067608770737648054259704136380425154309681820232798698707309719425577268199122632681483962415689358351791540543741461872788023063289101186427776361032947298575103881135543281816824952055215297940878763136391358094741582073165696138402700107267924958734712602902300758598565753717298678275688389717292408032285464661318335429019482379667585804668391960862496765324708318168127947343901578796549581805760903379649542308740487571975414260468875938294468543648171767957158350669290226032529456172195891860821420921072085076381309191226782253538444649055005263953318422339712129266295827639232207687390350737337586483717925186682538790732532064057580201182388282594938337947670902575334367252152217005213106983020923387851999997463117004739033919657278127042213859431318707457571066296970558121157098356)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20771693258129254581605860367640196,26861305980577678796428,163513056390783463904783859103946286734,50824148558701203462144444841929256117603986640925999525439213,4558172851124184814,297430878405752597983209199,2436553755013400604274502838001,114096973554,6204104729867251433917684786053109655590952102472367122166,5442024358653394139762975860643322149796226810,25475914801686683592498096408274684,3332778084201670399,309513495017344050518042368,29045609021056702000208238735566593,170161711735139033661652514264283621122,37487819673485448161028,3050387024349290319090062862096,24990394831933332597849496939833114,309513052259431098070607643,83493562140,3080135061992547499192058259229,642530209001119204771914347996292895090462,4485992062123255584,24339961183164980600140794237691681,20771376345479197524226893251716900,170159115022168004117679893565305268064,11285467536179980158020959978836072547340134245,3525793483219680904741930706790,24989127028991774663890339074189162,231612120114244010840832436259244527971570360882854004520846919206279058466698,1677079670756774241360132660506202139961229,50825546371232100496388259969723866591186073045090727936042923,20771693319788160748506170788784044,4485992089235236781,204721639615659040896094081534001751988,20771693319791703262242343965009847,112487016378,102820980667,353229238704094218724562339149592294649010920373397440,20528274632318734483507339691599809,20528274632318735114075060003186626,696978715322273208257969869420820796483524,2232333419483010623915315594710346764363719,421299990234192406416253423923822120387974020549838435886740187080,372722242708059641951578745880921461507202025129542341101460975906185456396276,30992789678531565876401089636411381,3763492480381408776064148613111,2476106173970254769057214932987,36896965337597374441469,25962752021863695313050303571732479]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 166014032905908629348163755373340395156995207732815609993736111653691026186200842581231699751293509538726547735750001555994235984250943816234800597862573382657733543176046929434405181937480342346502857979895026666183508647973192211859530585055005999168301844481445962649495709995952749237857587275677363408632513301646419747735561782119508540555869155068158841594314130520002807711983175744759634022597928459061610686616493011935082383572839944048127905725469375739505933002127430196188076314492842376584862810774936896897347141283444804431636591204157175865348056817440743556777228471526622012032395951167553363912467277035315509046218230457554456680189324423369461548356366633998349529525204703980094395884315197068217622729146977456981922874481416354851941700324313547736420071673989453225063226709093323954914407176155604820920311862017637709329567810422600453998207028182797932621404029864801361311513953495302557469440532221914829080410291581402594514454505362202649429393815565360010428403805524878873438905754176988334166019367541482366465614772667177191990101077407031530372094223717433842710437503475755903698170811175219614485195094463612542434661828221371884184643204514095042294410082945930449258035900963246442034064716508763574861927003134331611105829742055596766205261399489014677545468526462368559644057125007322160913200340550891800957044623945057293305210613445120510862190866470043003057411364584802283458254546494998429962673929419784449368636360333831238975478337368602095173639731285096966223143056970592949242083866530013000640873070086289294143792921321308602969459641176808330879933494212758999898603479413652286469206080723361707892454394410217198092063916987432052766285560823989467561466109006314197745481505895376440722015486307148479705796383973205225329037131463145756671350957629853015412594949721727714210604696342462418854471274030310481740758418788234357544965406001101495314964482372226785973339190352698570776218899021252763076855209340645489573807472023823763434254100249800564391562242381881788245651728959842827798719651651982804247425349466263893226795228756627244222043398602968489579749559943466885877469602215040596527289743211942852318385741142627898565839843909824916982520194134559287196681053127679746076727630811280199687352728877145371285582522378657235674893070277258157917642879576810624821643308205731547382374866429966038942404447463235990381850846866989632110779364618925102933466424294503972213775651256521725121083549488580662097542400141212461460441992793150611775990771361454696245070307745079338962918336777413548617532935395774283918182401477124609091608832407539210073749510934332036763017582007567313548002520101913773136437299116263804566383973764118943658748303998291621519769332579783835058215623453662776555369636168521885322691094850957758439646738449196746521594748455918998770814214695231033012677178207475338056674)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30019174585550968207919423057209345,25475914821029053948445597155895298,208709323008734860515161859546731325445,696976717179873870962226688604103273818119,30019174585551263409874401182165000,279289906697023172663093257,29370187000672274981851935727331342,110339467285,3693398148512557078,102285617175,2436545286334863663240039082011,102284109856,1377629849714102355425925567254838620858407,551983294261289,302263924956694953518245945,11106756678936006872216857408869929101372074133,30830500685095894941917244101142678,2466271570397493978259209201839,3945494161643088048,499230627408059,27451854034301254445244,3945617310974355650,2738375498203310407,20203577804419337457391968167668071,409766996111284868085911658930280875299819170074919991718271953361,302259202175828147773614547,20284687640629609219349619707816406,477228047837657,547623097018843,170161711725262117242627418276472039900,1393964742534506615845005250788481444784606,20609404308220521720150790431386081,631625224633317973171051116414002421967332,631625224633317973171051116414002422131173,168167139426166754440447988123472570856,1361280352830746221175589365693801833507311,165508845783011474052212215989414832624,37635916100797646776817,170161711735169264629589194559416740340,113560758773,228897911658028415463148800517716431889666081486603973562768683477353238768127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 21763944527933548378132814174092682745356722463602138206403676172483909369090719032409376601430963017989093745156517771980109396385152873423747010821547640867657176106075479837219557768524000650984188462632596591908978379529300709831063550433419919760597112176017199439136419135945330158497086483934017749168835945537257456616383140243098510975103242758573334826347084808677455536524267997451398549092622334329475888089666064140250523795920881920337060099161994159845865353503718311031306362133174244496071175394460398008902051933625645130687966368965419144342858149509145499333934619080498612122316460516879940254914078277412185092619836983049065575555488012746596791616713826147892166447736434300699145331380849904537564527703005569466688485256940877033002683826676673332926122668452347730821961012256259870568658463933712006964963244463022563254140096308973158789728733160508821432782050761151005188302978941042778476005997900901353164517191635137932540576321228455388590560654477379630483332887652691209303024958289932452782776625667205539227692458966660967856996753454904142920521708152680259654173119372225236849019245754187996501613073084260255081267460816996142023578056268403774516937867927278643367564052847102793765964803107972434652203795602141844283296179018921253448164224713715134849805825603621367519906646774212701957365481575469288056807865732865861930458176838401704172031002285274845897058754936638108162480040099069848745525962924554142537699534695588597541475197647488213574033163404396539935043831780125543300990848867440602409423208700509615121143681543483091788792776601473500394972858342477118758434170865743963011214884531634954464561694243096145512074952879385679917888103401202111705617342608807837707451468048882158158330170747976479643797206158611863057295122404332421161607065038581112888583117682626939925581165439242005652174595310694300045151474978220886938210149481613606849369622782471650002549637338595538762264446285874468472581670067772676362927104769338739531458778157946541374314374565760791438231235098680903973444762505957804003793965992659916436677034016096253879143512794836525447453226795552456861764285550802914066841760493581122626175855833873564680926127939838170813924002195923070951618676263786476381156291773958250350671871165362919747723719039213328763139153833315420861369483065194883668518993848162341340035757436275062107110320590024756309793339836990271872808078086324536185321039952859502268934834207684540865157783323511102799107132511067793262119945747212657572659586140825355755384531323665817331874661493760779720438217023997670168971506575148887966289421718851976684325344836219906613583092216612952480789800977406018332676720917242910861568666380380581374080377237285756295719188036941055261948368253690659689185103442362081670638834028396921475836937328445562469784225437318800994861077739313289340544553898278751172488575153939486690816901613107954086)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [102822685189,1236035166772289140252519437781795515836939,409766996111284868085911658928286708767754499661215859479264799568,2069037099725467519216229349429660660640593,46382216063398049901407592504821223427192784530652489762893772013062499163,4512208687874805991120133648256371246127183316426796477280,2476175090564203125058901191522,29370187000672274981851931969137508,566723779500562404487978239822757609662163190452667186209550656825961243314275190029594631694264931855218,3112712111113777337605233610145924653447769496571434031285393384188898198988696495,30830530399284500837753645079899056,30830530399284500837738251917110193,35340352038209888144024222204586445060404957255634890845625069290574883766,25499337614243511850399187606432801224176575239887797074351381656177885977456755518463]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2471396714721654470093786088313583861979472958834680243973719332248760284831358138700765512172525376635810534756190935155030751494567924202468061908993362146716711196890797478913481698957929880436704540611544854538450126255391266276326638695501536793161686723758963561767341744510062653717480689203812550623800821278977850430636480482374613317204966907329729508150142512202329171578776600060959263783986020500614571194599096312208761528299797781788510043434720070421606405112473688964854560268046374852779671263943686902538095150845043676421299782388425054111560971574076717810896350076925871376054451658291576675908947451698348989811239571162053641401288759678616230302108140674303285098389707757438613146828514059242906377765912016209459639121361027526700568900358160219120512049442662736068245419392103199889659094545436592906648301669605662785084557221256073908341959020909185830898838378276844180045190441036513262598847001232746113362419663768370622371525908114519537761732429768754932760867029080357805625933034327728212674088034262549547316569907501931891593308746021744651392452878191746601754283657663466655299303474752581957604769476386669078209204955777084072757614521523155484670884188736237043437663904676033192571913185834970160514342116214613718058372734457682530952754899273985295020073975743851338661368502173772295724164424221168207075971611504375100324400679444062987186289465921107990038009170332530418487535744476962778115306675957123362002718574363341726349788450198240779206917171410296044368666482460964990062609746191306320557354296864501616270300846359976751841242628951523973431514114614744650687850868246555018140637091473762566109729537177087059911348945830911945464124284476310762803992235573568053347756019329156683717860560428708107727375910496163528333015581652604743339594143767842064534819311948388169724846820494796741579212195948313726905483661342631976081390767531694766533164909257850729264225128303454244180273249979750152881822747356714178852647668121496596150812137178444369902220674864844943426229735804090659356933791579349048380115925121644945197343514194594052167447299287061092214602468518205204360305027638941372824025656602589513668778387867306918462420604805521150712835426514494234102131591691766567648424346378979764219981068486278176193604908583639342925433220807905580820478100993518852884367953797752204334563856375711290262551611078121525180804065948260010017204657094243861813668254407824815742726645344712565335199043937847001959794536668540192829750134337340564341943324036211951234246302249378346234105808251983933231385980589669543396469302816164413976725601229790131816565041558398839440397260356505228226965731068918858872258970867097860086992183388223147125310488195631628631070754102057279792563102054617300)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [379969740126178712513197624248693487667580862655497356035088126907534376086544,2476175091154787176792901364753,268413411801764535808568339,3525799529029460675010841685079,2416743088346128340199023389843,26947316234946279605329688936290024038725471364255280617929381569419455675,3801394362704342204,3289416302592263461424721679278457001109675496218344875863002055617725,305894244460654364786044096,3289416302592263461424721679278457001109675496218344875863002055617729,25962752021863695295038100595453122,4060598090105047969220530220227,4060598090105047969220530220228,102821113029,696982703330798930958198863463721223400647,696982703330798930958641621352487905668298,696982703330798930958641621352487905668301,3119763651097492908273138937040,20771693295606692859415713410723025,19148783571141401576415857472318676,37783490022612003597525,3451289530244303566798102418800579521207388506493624123324628607085785,51428221643747521439037717562694652007389015470880028542020832,93547167260164314977869343948278128226771839921377,664308284378747433824690901242211894176998,1377620548850095234133417353613191765339368,5554170313425227856811615791365874220582740550597688198930121349836018,62074259806624462267864543576413251637934017759519338472287486,36750238127716932398336,3451289536068963695413732333201611189500714060370685678376853928062282,28272963879476950592757451506627475773466848776022929619571188096782216575,29045668442178144994629058490051971,231612120114247309081290886458423301230488926031779101052444259662977397861793,3451289536070042671059954009729707416747969235031243893211768653000125,20771663547568311732479262788464063,28272963879487194945505986936164092879043503864233515025193498307353030106,10347230293499749226357078074565466982285298188867107896208682477780070164006304053320989757320703]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 54618701163880731166587411413154762049406732293945108386836079932539086403744683740287908081611622309755356170288424144730213604107619256011353414585456824589653575294519368892950538730649181292789416520794830020068750268382407592832025787377792727108582644169821620627890283802280086548201708318190010189942562053051655146415350535346530252620194582148478403407373181521512533334595776973954808725612854571937187331553759997583535253402665859796638240219364668745382013670435727983195268367658356354295252092215482344494916096347006830116756464760011463749346149563019276321919562370054525579338983422184879695424851076362771529168689536678459029305793177693561698166711733861195784482285805195537024898908858098175307924738328867817683306446960768977846671042026505483578730345175650221863238003660634142799507832408851929959948281538514501763254046768543990635465826629396339719815670096860654077848660176655513054799297672135908889445853544212123735014312843294747999444238225225435124915978105003789250214012181141025868444370291744913024227868796384165324596473913118390251866672139159691299846303445273660455122049442178033558228930197204678433019510151085453310085648480544283505492710901957202737499548331989895991501235861860724568270826101263369897201413576435252841960386069923457012250381275585693140225668540206818482139201549521517556281557651917144902133439709664328980729231702806368890284659741412631254279413514818930233948626890976777643789449648841406357186618596941167970663944062156067167719951239572855509276527284869091119372902458087595095839844229596878260481550533459933146286967247647246758103455009601099910725993203460431987534298990605185665161486293550286676921704261111976529051383997901104830321483106689265962514124623951742986766452169172061796970289861070381110599740413745632293623085425922722211138294059977114938798769351224924606736025563615778598157061056621370245052014163883328403013817275960339460546423324088774478665969130081296973834811867098146283119769089971296755667435221283772471404196926508171633794632585221497964857419276566814698786385191776585967897184791366808369983395037937405531609482208836278535511683142137397701761465300837164283771837558136256035728397217004748918730470543702667035370104191105240454100347877863507807040895865595529561321942939984086324803529036969267128941128091193372946168271778160685723293296802429212370384027999000048063615156958681032238425730745177752628443847165583606666820667305750943231525044086978032433681333412105549623600182331940439340242978942615481356971875468965011795168139090353550647994198703178324774212903465965544625061687604022546995214288107135119298944040164733518307460933799033708197173398652962322310909191054873984811371611539583737455930607913351811818799905077333534105200614242532391028466671893500450083887069215426276519176668637038077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [31073859871636914985455038510837330,691534861903187696137314873381043104263764,4486062439456845398,36749823435862002282155,309521760131561170314997499,25151356648453666793011933867192061,3367460469805146355487904247550,240610795382999845727920825841086803712,547623095971586,6106159686415128330886613129661315715243070654413194080114,6277859094678139770010357248227897671127694681464558759879,70000468035447105854068241307555562878265046280387637172246298649539431107747781254337908786095632383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 693989289126395582621738695307959527130403339696727401348898903610983984448632194806070289484516674297008822720507959425254754465287414078494130330567161691473778889339081332328253881444570937372217929075824678438307670635778419266889532041037730374446238964637489613856644449375597966051173233317737845423402930183193465547312361034099650524363078146958583282522114916626782295029711944748196708823592045144975501022352944227693480216895451445980636380383749414607619399347157373505058323914389457836688856865780145239435773089907671939139265417251317891157724831560999581721462656125523782255742000510528645781290941641385675916741598159233368447698361314834569747672282433773247259319398989598420598394544740846668678284919398298282705081013574203801093069325382952480471764387637073223295821543257144702054922739841780426260608857336804098537744821902071467642362185720858812155041271347191891817460783009459872141898205254158173319679402667036115570363788617332973158133144283035616739650926978010889125229458948228973863493760203074019246025778748972798436457466743200972873719354787590435964381631371789376813971969088646899794811705888041314722503848613610319406929509296007117162972587761269332571672097533698300283391267711581265625416006694958214871018166137920557793136162791335513457417498424771928280979519689774749977126953415286450811272987077905660332025579530634558201893341706970213687200400051525827732768425924083361307508568357089854004412719681094514229429133931807830338892250717688871898421563197647302504906424718373724660716335478756374277854160454237293308066475533792218620387953974693001008647718409643432392738635342686857597075216800886128867586817815787406497930237200378492709947372955378918599085500152025656527298797177619271634847965239190034704115087559884313705188829670002826576178308740927479501442058193188937499217923542729923953162905365660402672862410404766661951543430479507677645433134039702004816799044301862214315744852156514564190715339206322393175916193024329847529936990590702984120985536564327243851207419227281355491234068861689137859172292780328823126787549273652967767804644072843982112489923267742614907740414305392736010713712880794918414416957781266510902666046528781606370181780676324993482502191409405585725261536319783615735951398692446961826649177297661957794754654781472928739627945374468094892441547423076607097119113314887916153993869525999064726616927436919718423411055685979708487985314123081734195544378174362289368867791972516414335815568407832910475474805608797255952382558672168282444490018125671155174403732872174531492608588111608999569050640654929278115036849770025493489796656950993796504347870489642143438837837135520567255787639738370331588507165928733068323764453157266367038572092624212707994397672754889855400428048)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3343283533351752163223815575101971434260967995367047102678606094970944,4060598090105047969220530221121,2436527157022848391426761076803,4120019211990746222415688184008,3451289536271081482278711641533160244261046499867205346727719760474376,49017397630807733282843077740206831795566921967352343123964196,1377627861227328356532834381626203956031798,1328608593064991703392811674775628544553290,132281777686648613019242117853448964929533825397069,21156343298290737198638186700640918016882681491329826015732623585692094232766300514623775578505756372367480538990180282839551]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1128556897651572383990248223778511553233164677779200331550305364352602816688347417872167807128721508984037139510798320789322730110693607405480414744145326673382039517285597754296991297708519815778892559767797194749040699137696793580601958363304354241377210438741341296286410553562925286861255125064304441755300203280065231269092649585203176118296234969633734449969931990149402548319305360335191723969213388218515013150368263645681761553358068633311994188862127131312040484031370946993896608842730960863186305303146438044799606376086968616343431093215486838502671454886432922528400524593890919387706715441503693599342284047855813687313560517266814742476808016101573611978662608886042247140210960170383709073299559275333239083554892047866893590289472341304609885939464662868551846833489853808908647896164420422987958857108146693021158760653115320155222702696567917664120314685164456115769888522680858710959627294581712231046426811727866200870613372763378339529365113696125695109231029192304525024767105435785612732642692140925322709035720404392925343884910258756698350825513658301550628890143247014863697666173565508708696122454433043080513078174122636866440797599279771771724135821935389876829068715734234101799233391404529837543420933618214838224739576698474525210804698058675566413176248359028338069634986787113090876243957089149671535767434574251253400046741883540213196269548361489751544472926428350892418474644551992939778247343637377765753031213154793788902484362154534532431404846711964682296137033333089477505741936341160482548075182351444506677963640032490539573913388658996889190352841004963660652309872411355132608042187924770558438357396348524918775111528329796400338314224061241540491743667356601658285635737677527367977277984544353741730813509959707929020262024694320313761099926980251629180442375365960530665028259133529141515844541900383202783171578951028603065734525062373749405130497957830921328465027007783985979361218988358244969959730878001043054700972005123831359356826957129904336912134741664897215807242043782249809796473693714155568828127922384198446360769873785814901201420809894574674226743481959838484443194007228084974985549665070356794616632247025788716742224464333192413776539103347984445387076494844891739700579146682339992780305606256679114740611425113528490758577866781508127174110543033216351231452535279892704050379663404527652698365014724695750582833663157231415003658373426129762290681833284481773165466872577706452929083345070134039202492189886632383194515384641450978079222823250598450087383514819966584705557441404588118458945199036514642164777817519817184935584347493541582595088489816604949288390255536335804301928726355026278173251634837996412242316113022960286348977894241328191136439257667680106048079429371291055561520)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [279293596153924303213867535,278652987691123843716743085263720819792606207569707981544620405936405594681887,2416744297272200191594118558406,4305958076245029575,170159926625591503810865530467783684815,33265657573978829965505733417939670,45278866785818835793366291481398066250049902865524249043571490162301907719,8444834242580186699842961536369628598419875267335402331800156265396678060715421636481398566990679,220752414650604752977656453030030279253422086704251518244506107898759603991389,3343382264228308123680179574074557203784964863128130441878648946340702,6277859074216715433964142842159762370170824735774395511681,3477185772704248722,51428221535970543714447598777334215640544972346964459603801061,37783490024808610935783,28072063234584859884795290085995496,315254081723389683872034375834674999396058275500197549101235827531751584061865337734070521755426562952370892757939199]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2597573535044683849094722151635984398814823322423190180793897073440822151451436441717169885282312452250418988084336314777502597195894787757241932942551057618828572328798102050999368449964095139102998705519240657327480118412840879766755340258187507702655134313902580621739902344419693331202926518333007969334398038163386657870825389046165713840021031015605754985212157277376102480260201139317758431820584457726869392345506444866488402183545605081344638585666278720496164359253149849080518499364259944004559676077905500706247995151129790690401712421580895815590491047435363307133998659132531975426627305499014650377186012238435441687568529816802717252377246378694092809002550694176808529720992292521406475353538930393792585551052884981567578200411594643550146406325316962956206913410158337160354742821091075374921953080876498110844768684700551250279961753894747791823371638545803188944266568185926301419245458283478770155793560048373971429974648600286583917782274243957243637413110453774359979088511183463923758458419820833654929468625325000359586850392672008981004587945617523509266116668023158277954114683216902057549962087542225775298385567126027514402214688590273975649672014807805333916464828117884490755805013937565459272925126094715120269527188947823332420787019582300051841991106403676910541737369690509383418216106897044561376784647585005929823127946556141133170924103234557783122153045926918951243572611164458797838280659488268587450513365726020954854632655903506897724568551527644040332272295547363486314757009559565154881796442087625509247027911874235790919782428443026955141309369246128675183498623232375510724116157129138868006246305136681486596168726824188101567526833006135447758456584749211225705097165502502914468265120781281210784097664420296891787725813007937271392114236806902805673572877397912643034806181380442996423204742414497473587012184902076283894440624842280009067565639753616601031234237091858187661254028408351053444514987391017129778715930262568351943614659444650217216804231618159445882481197153203411656167120672559161596586638228328469353932187709840141953411581390753603904281372393639684209866714995471721991020725688715171198741373654873794690624725207963857883163696204643259506818009057563082217456755937007000750387611809594211030753389703463976990709064418095192695081559925182353885453784636037187637616060941431844683432779542786382408019624937869960405645613616267992227348573923610376885767826722427055613960873533364223602333862483704127653646865385951253031947976792450884753367468333335894535500185129756663939820001444033729995198915814586262721673046026583510780864836502801375893594937150849418675663604045593628838928631113131795127365052116852948019690160353399594622575485020610288182490570570994500378360480859295804080473684283433947046978552990654267901)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2476109802223759500195539104789,6277859074215154262017529147623805620183604312126996264275,163513299779702334502341846748961092949,51428221595849728278792036224161662375371960843756030049301983,3723869935610143290387059750369,6277859074216849238435334025898611584480460625943431394792,127330109599682581381763744283921754430731866748121002826286266700884103683413340349740543]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1872042292262055907777628156549057359585003499099264913185447182206806193116793172453258788491525687525267486268113432918056456929319858523026573757934152620481090297947587672847332752836591830707387692392978035288112223767209122188465286421084333380290782698782342866201434002476935710940965838618569856927967294831385844678552200303901760983652258650825357279638787160820096268681503930668925970449240201667829198712613310401289580851680083562839139347237204190853831453013494669290619270344687570184940801122599489191915525201365399656960098437497915812083732423968339328692683913112817868128815271277945807883124360444407709890574140054118973982931352220282305759414773462638805220500248268766815082966728904962827034989660694958891225154529616726752451954848389509875724016332485063143501877408065291423548423547488227692134820852430879879029926399651322961113313772243911740562510568024267793216892626114678953883305432909708969052480123441549409279742350624522938863290490681942182477413487676091408551290226940320350562320140272411588471226946049629057726858439686604397793499573583612881281801679606560275289534930178182872406662124332106876527908131760303133595671543668524748008964270642177043852229675924359927794729661610945855786876668295263022956441225461126794990794618499595241343847368382161756113173047967978132146225606959028821278748005563468197049802008029569912484350923935766726353154499907045072288094362542445262486303137998708387410732289013504944344497009230464268843341690346495603864905230636495805182018064524012766617751985154496697524368507802002973439601531126649069903759376358885291426432790684539964131870680402235974843165691640340934459052743999361218427581242038344018298029826326679302199147452089361567467839569124756271551232888589692448649264532636368459799544081624628016878580972540070600596078205787868567828028816088558447877535885289662029859376193182255109483525525748690363950060962060543113657609111529557502553454392236048987443560621127865347831919943658500568817527733209487038868073906763291365923109202269385972020526253559406234233166224195370201059449203160575305354545000645498029753909619883795720392955610690756984893473619136655698012923880388146786056735556722324772207186296790670717001260084091742685083668523216650637468055246253566192513069607592886735499704412804768326051322200906461220289803445943214926028098350840760986480322583812925729219980134427909749383315602671271213384624504592100838471516519771403126334214486146322411876733076171989336974075613634763825697640650309342022729468949928317874471652359620437210920659408361972143751321267525429883516592640722594277844684178981315220839527716406552409544563438822876688315137397240875377762912816742576692552)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766340219020404573000186663528296584495022706000836141,3410750873540890442059726388309155635263303718749913154932353998435898,228897911455751468307845606534367780663237098701824588046086411099339859342921,6204119684317380002156710439719288917526623196065632794188,302266581756215933235705424,2564384104481679704752365998181754850642927464523252569325384467059775944325510771,166173459780900311410013872328320661109,510156231576421083708177760232635458778993417671665164486337017504,27941639586944657483649517851518257890925890044154352790471207227378022111,280504883805369090887071456,280461907761207161703119556088297642996494113515861906469290468001216696432392,287758586387105641174185738,125836986275203750454930973507424698124184664127585263214593266630053218221445012440135459,50825031291099980482021743676004615326599777286382997356853123,24989077562165530448401335712135045,50824148558689511449034905259447410898000828224194966969038744,3410750873943507703488760077002192859596112551362012258916035759880103,26947316241528900509967836047506814739431407145898469965187165239504713649,3410750873943507703488760077002192859596112551362012312959231288326117,4143577767183824870,2592648347156310423702153407196231678637115574597063275469587708120621639528494380869703378540207850782469038416312842239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1183875368458985428522022048056625775187202656978352577840568078247887649637592995001380666889748216106331619350473722446708963544710514947877943826654972305686718358738311644404931921131537578570044425420082509176126166806568442033608396686763744409941937711594571107115909188670110790367992626648285531305460646811991008102692403739147151502789855500063019401129924028642264088895250819501442535394772851102365626946002798658055401100561760978146487953209695334925811642908028123626899169611386737641432705754804927927481234244246499355100637941381113475915205776803465654201095995692523201944456911855204023425291790126830961364477607852755657633701519766707761755685423536712006468099957305121830300855774955608360804213310362662734992740005792882326920543033863920385746838036036938560482812139476620143249956533388508061854042082058802835255903873592761291094823491301454707269316310126730201827262925876572106914627997199300843673385739489188644676278870943215590252351129822896923385958326357902047185269876258697362949541485882768771297790617976354090208849004012958298409570049810396434190080653015734536863914391283068758727265596703233305057263925561847517779792274371776137278074365907551542876233958449088068386251942883345555049164566206824394212348084333376077418928976540291192348802453096872667774079031681122285887737964109846567385188058395300827951522460392918029296463852644764711038789921655144350663800436453131805101446842765485915497542137460448729041299778234673182058663092205701170098250156196297235084194850591830612626330685752901499280149331312934206725391778476166575359834374403040749661259182030892666721684893379649673562809496303411654953542218236916913444244098179433399572938628798576571347094911115013408458809547319420168614565600447839286174040259084246472731118126357209522470106321783881903344994017117703588459278433318214309491328237137600856965421097773036452312043662730882390895385289368898958165810468735623324112709390517823147053376841454640534380311351213503195275171157906150204746155928941417075561852413490932626997272563821742323319750605684871019080098534603494301048091141541414981790426971333551573090981420120742194677007354092161866492670390026879239054946491411853441705500961454797062523753154340383354973639612652947691926219348633976605262518520979266407445502676825446279956273653238599181743995628709161859310682318068939300387209207372536986396828012063776906545321864656683596301606698155104262132363490774751866709304695503053949431528852462210168594732604418394305042960261649738709524003172302530050050866894652491747222663709629786086220980571176951136417630043479440912809390630870388056416242847276128918148476354258199758087163683582189689854816576075168511114513854131395676466742769733538309060364847060471783533330855516)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [416351425041932092711030282837181745556166082929933090894954543232,4269790716600924289,3410750873541307313780321009982440835577945502764156453755379929495743,44581063546064676173767590690349288446892356647106,305893359197098208205813972,27940871156050389514509343263731828494177920063544231176093652413666212226,370924477194721760204204749488329494601921860421559955833149415162665098819976,228895591983696615660415290112338524531510243148368118049362767479693007305123,67236212388796002448579178283106642069866266376615,27940871156050389514494376024482662703407491851718775564790887650266364388,416351424992880266070287508607540282287288093052169004774134299117,408115665692352558987282174695064872138333224852648979233078426097,27389418986195967467571795076205931150310214516718517603851086015320766975]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 24799271778374158593770935058759763039517663699395216022413617420295368966384446034507015347417607617784713513901917660389214782036589777235042983813540132733279789984690676334002239065490565769964258937002471459033085971441884570539359676885119724551246666108038248040833111732015963857753740941788414645662123685034522996164442915311457417197707617043624293573481395134575994921760582019496214103876780761178811861071110747655959820561456105525220442897782728292902201562097306232772740914834820393878313113951298897447480858278296476209967474808934091783616037703617852607708474686726526255579989340474493965101768565413990568544561420992014747679041206578441860758034133571807209375393000512258406813107853932322994675219572479732899740528964490653400675851516203707139746539928402147162618414683917890324916054572025165691097755599749757559069171603515199655016177213954603564761316585260408175140276963876078310011771589201287097464559556052131523709615090289511458164152613913034821848997844533761117119599737397428395564694628248494555508441824373861492469841753006711354575991758392246509403040690843364969446269247571535144796439150115118568324820703429886957164877937308728428283275263731278136104063037028076789991772856037463245313502132636931705044936354943745224801309118481422588925922622676230514854357512638391496633074246914939306805821483426608486902030210609440957680022313470743193393224210007236007008984207543777182195233761210877200322707018651363146500082832419498664097945045697962383754493574858049765990369757613792829812768422562173490682431514491890663002389855914927856248129895297082090592951391490092731722465878469316045583743386064379832898807199377007934310672780211633008436754810385017648110440114966745285479982988482091852633101649697919323356664907397288708087715392120272120039378824058276656486968959368338450763362383264797745580419320269842720115246787530056964331550689770651645001583181919676397123859663329506331253441699077958459651322110792320270765353314470630243939680739397096006364600386842597289558893123179305803338865440804506904307810943164442409397006504955139438119337907166568963007538052227873296064038137228927565520132021345969205558169128283453465278769665984772764594963508387141753800085390684407242500250696269102704950935462636234487555541749375471724971062273845375352564965130632571368053943446962264536742952510310928393635531779333761894102223064747188462693272626519144127301305054822241550396049355944822895806394737477616413444705948926750333895148471937851030306201267198764396199009550689489282741731416071462086880093729398441851244063715168088600237259624771635657166526050382460635861126083658266816807767439807782190708623079564657109349599617426041432740489653313180)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2198824531017067825437763910212,50824148558692434452309567065283818267666260790234278834125539,20528175640647991043404181793946391,50825031291099980482021743676004615326599777286382997356854162,3410750873540816816422519998479478967080035529108066604759430470745010,2505892903290992425369626033075,15361078825149244362965205954287325905458098364368252783697035373934623421570099362748,27941558642921741218349999961463526711679942122616007661320636257333590993,3410750873540816816422519998479478965214024131383949589683254558899163,8444817920926098084046878580051030289617125293610708270642519417941338044228912617242437866142719]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 23575370148924699389772368048852055122075277163077052911826452216138802160740536539176987927433546963551681752043184056176099141082138071955794877585169075900495274720531676801735012824597878415885129263032062433678088705421141638500541379317857985926620337372373457712107598068500577589961972118339558959097520537996657206646029403665106368021970844281944009169284245340837476513443098982721381322468038532236684962554929787119592982443392542721295091560040484056636497118236893795238475172875673190020491610268677664385916364521001733539428137523440968602987782519335306685042954675932333431641685802754450829123377398626811851907751266712737854709509134400529619990258073909819204327507673160062317509946787078340054133457463350558481236305059739299021158450793988692794682423324754167889565615869895721330593100235143323604961603056672644011754225051881926985458965413931156769952125066567087193257038303949554133500871816142414125191442987219923754553802665650651627463420606588564741935567374501384587886762361005383343889465212438222796006348508664750423033448204751628670626123208404653624714482491472087103502854375388011575377831587330321532616607079638700184182350832517673952710257712280648935578089629606318510904800536615461734607498653153638641919420324490516628385841712000765161277546740604058216279876404229816813364261364017999662781109401348873976356837978586465613710467098342036756453983196983501292646230264059587816005525926100773626427622779971815322967897439633560613112614055353389688106528014562389674753937175781154446129235934498160953834625577530952933721909708112169576635424738106093985481685622134524672548196311149819926900320356491627057199458075418782570002349388551680911086682422383679860224003773441838270367437574103683161895587974671342776755992966224004238797343391476020125478211136941680072337717979888470057490313503002342796306532028681694299729835143054721520984008429099553900781441660414041028273421931299717957179981597729544257571634038306401139323086666870911736879494493541365207034924897455979490992177090360854446075035609376863360362157065156829191859700555261707793532723134197337712542337936748533689880776038051833223498254084072857087908413988944903133402864576328490860001965797297506469970184166698340012793141850688625967887570197180968595721136056644270862161665818874027089872679780900832668899162569501684761391249397975602588123282006038273486971595182215146087853093320132557925441151723551431966866379612948028000627125059058686467591522138750739080282475623216431017872016239650912451107414751960225527454875137115978436350590169451047394254399274758626949790265486445836679849356368394845328777543322302060407700267050698655543178838236254199238965596334284927904650238)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [255111390304730586752531643,19797810805165366242174784928136415,757338828473498181739724416139204081356954054018645321,11330139849847424168029233195932877995197545809,34125644773327825432026437348375130121639822066366311236981195254596025730,27941558642920937871924520580243610710125052566802078449218528679904066960,27941558642920937871969419007649904059934562693080355210011053047067622858,18700063193127375758727385386183267854467077647143337388925580941396057384274264636895,921965297868501694482103432311872820800975696570170855,3289422885815843399009209143332723606089797030972726047416956708896235,5651747313579036624398649921560998217297056351374267346827933768009170541014834416541157484332458613930769904,1254939999015224775207328137166003382467542817056985612906963484625631349680919743140654267903]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7326982911383637306069624265667001410621187332808487905592909821009218264209969826518107491001852981379914664407320548640488218007677107688297926328964341662801793589396462596406218492414493305437399367118317376589068754346378447799041261909161772998962497719237531849321842197889972337782071383849505839294465130670743051304675758982653991944053662169903771244435800092247273734896899387734770099424361814220438086272240945521706305704178493650060691311549329219783961558744141785875139053253854639011911370165468301445145568109398481677256027931474410806773591629699675053584613243853416414723460640005406871537713307537027495836307398138680238320387140757640994771999232240596436221079988318060797478261699725234381631785482192668868531003083098467871302260965610457043864958094948362182051116658619614224297294464999866443745782944056236798266994295344351519454386343687318970550983438781289812844619535240040045999113465210510077211490576693756029607473288576013503812292086349018571045046134305690483106939542511355592348270062379429111361647842052284000844590454475781444111039893026951799733250134636238779731361272220510638918131938110270839740564835157342552373882692662946798841390979958069438245484951401746190531750771128428803538329267820663731534224837210593544613822653978841848147425449862889672110846750422891563945320863536767530046031240027345423967597976146920396117875875413969803831205240687780246174870173205310578953190168611075929906839334832994828385428241721987152200308142718135915001050556431778653125714454181227778347788757670525817045613900803269769577577872189591433548212535369591497176591421901037772912795577763220401968456100832557693730080107473955453263904050770415036750161360773831359602764519915426603995987278715635594693243405058970743561574901312805260544698041500226361132380267694159317767218175759269185764754699862123114263839918242899027867702984035718120966439797957005110758447270564943189082618779708711796069855609305573723811613534359563500586359623086811994826334762355488389154815328723622460499994399011640133202297988861964441786322035308557732972844199216257106512601079489340288477049744433265906606190487964665643562465069735070180784645401580082550679072830715644378057083319567279645103337253849189578389634558479906919225408187235341238749661473216000908068429732439161396250650605807967672936801826926195751834892999763241916145945124580593075643213839786975627627775518835155288883364366972474309247745462331520945715709661675124288436468158233646611975475010040927800757583943549548658717193867654692732465888663778765803474945610215947264064951468986678834588413985286966895663123902207983326934427771473932614030807915797555108240416958784817346805981749494510643039727293033106189185508004027849172859244199605658775404)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3410796948673420263627717035834915108691059473267747243049925588467323,50825399090022846296494681798164318796312461102271075701407414,2129499888817248675023968485058,295010370129103371549589190,2476146073245245059220046987049,26947316241529503185303198596482569243946135824701465447882077701174902570,20284539115630631654817051710472002,416361670007642930642482022035898835478525998045135927865911459760,285334240503034159461449649,5787337779943092292429278167093292489270271858551527751610,416361669884977431744057373549011085717017859463700346856853651436,4642601189637159412033073992050008273067326222162290229439921221813402677163432715001207534193804592588406783]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 160088509434091159672519426603148692197674363410853513085491777175035188096786053786546038486821495779207513882356186943764741220734492213735397310394837077510117058192689511340161882930411893869019886808877483467997238111417628657594243941051738015966538614393656588631870523148890216391591545371921065673040600485106044974839478879876392855140694693179512447635104316526569342880753191416278409165381530639820465100798120005518306578576515217285551827464129957995924370459418885966834852576400025155258006608231409652067948714141565003884272604093517164879330275482844141342790228588440451080807252496365889864098403888569069371868624070298423525371030363033175813903955299951310049616510196991582845504295701680616075365722001548146189714422479327417380853553847355055660405885806495785598827544887689623021250439634937291091860560221824491626389021534980044454455848794800751462082149521432989710788378069163570274972151185642092162913219653874989285233195208881010071537166165790217415991635484178588328294617465524914507205437208872473964324494456710062235749622204271540801454563661498189403671970305839474411340869896051592461081392978894334286373858917837438654937122793345268095753010296471029183892715707587652969587429324577654130467895827170423126892813724162531034328372072480968586540365019463770099719135867499747066126543605821239388884882751903063978503319372061876711565221817433811564041341707648161955850838474539208973387356337740598442631308610886115889860605272793087989577014680793750154398548629030967696935452394812967245549009683133590528174514784048195696874486007636923804601338725502355701205976410690359776582215643085296667473788298092899608476262432653856788715904423861701489884372729722742227264341745491188155998517183941220930049825924195632050736954359316075013098126178952714953135194594558939861883350543519583997713995010643557210369394110223461795414208773544321926861655964065015987540444408146697666903822696869642585054641517448677934695706135235963544722383135527874451617502432596417046908617366361023722439904326522472359221200451803035797354445609362583532528918976608271359138344293610413356216074280417369392430018010815182126689667243115001078511755853698559037347098217319784253973804652536079912256656707834523725020486204544284783372368496047073536860507295938209079596648883677191949807915051674018945917206035984773017822333586966639551337779395648722386375789450726107482955863472521759286078595248828755260575641229512233206457407501103272089752963094179707049847407365740524364434726388253770695032368639917209186498139038989995387867254385626589605167162914920967042070966248140526288861259608097429013217536888662017329316215042849900803953205567658077331699933506062344)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [297430878297534249156427809,757338829365647772397500257849882520289840465181589642,50825031312053894831844231540020395694461305901858625151746236,6204275343010765567302916641148291555788910791463399244014,29046688515652914812053868636324087,6228810256079591262602577222299411855252805479567363162432,757338828652023926044520317320739535565092896990216602,3525936145911362590516561887645,3367337155682124784364033819045,24989077542822274594695097619366311,4642601201668206626271737532637449379391545865466684336906308739483202727447944872934149153939324150980985343]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 9935592316416417018572287856960647336732188856094031671717651554017069186117063887372422581540129883284067570467352447792863564576761460786713805347575361547279447136264869134754094831412996858997739383816698328427533114143671188891508913312089714295867565598558064742758940870037080307731422441740051052230715092814563977484669766803087840833528685877729921850803515011418821461238804267780859314167092620388309573909519849541315130599733609643256082110551655370379650898919722007370483490575248805065404913669838991082617835350904341398289257076053570805586236965540494524962431103013494061243966265926990070937161851120825531161280895481445280737527875235328480640035045240077614323826070191784607071368769505214125521037713013239780005398573313603815261242355490180074439485370600766604073545826911233637796125586334038039525088839973035001201898919580283772177626977234720003986401510476408298022469707793016213791634244771310491179333046845588617701644123196689439771758317987735636325494703761569706315187163179045489884509458445191471755943657056936771526129320759405188158766432727719893993517972743760380273251024935867845620228018626824133362891204531052914185184945860119902899808620964718658014630356845803067570264051711791864644625610375888410072812850273686144417376779571111767630731379901276488987548383337050145348695033888904482727135511009075341876962549752754237931914169463472379491624329173921198409865036417766915364860216587524742308055979898737077090661541769478696547697275358385863486304099601096374253271520468861209042424506439317387505707073312760774123289538903428221557775483890362261502268857132099237230101702610082038665969673359887401134464171855054805717150066923347822745526840622195735017927780895497062628307491311676467691886370806281482247389802650297523513539682070295428075287729946549062874761580344462364686923185388499216159832836807590127661279466099097084456058253637867632602867093266639464007417686952536943078921365248522147436632838703242714049818104057875824785668232728179586377588903408354385262650318095668425945410089251695167855671639949184800152120711572005946364336035240444991241111610806995320206641120943804989086759681842850896437137733168068279614234569370049115874441030515583215285445126325422370614460320936484606013794379395582976808503427367470745567024972715674213260967914235731325506884529038576831972633675042199102919786364844307460936098112746317224300365968294136663567145685917654953594334701603194511783692751888270845628961035957823793673324797335802522005523274838607718534851827334052278686007475640183745035171338940523481582069289906513002550609240372019701653920737095102777445115868842447244661701088134904769036043699062465758205)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [50825399194800092757864214638074887586920763563100007096566440,50825399155881032943975575190524327716831451483915351399252987,411424353087363489535328742665000241034651668206842819310720402431]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 177626988571180328248192476700211063303436127483996162706577609303221631506473842793315540689194553424973197143612107159673767804119281066344422390453766175973559258088747498625197278675367889333726049879509055461288418440744625459136425844849637460885563988162872221103421030879160608453896507874095660845721802904482276784425483885291401118907817239706581256949243404094630532286208829391595621800948825014172642543688172315278127706282806345788554865743302245941370201522018034009595293259295117005906708802890919015387534533341598463946122770315764689225492698822739961121762372386917052265749483839241169508209684430381885770386482399589930055088541470124360827056693747556925525818663860040880351218008034098248809521089222622143545668072665105983940496975155520956316714507091995443161155251156345513509411833395259543616898453255267877827914421765166056981397967582310317951974624453596711458984891089902217927629586368625075538887775047191324827643293002334231722545436671575457444054904047678931245228034808733756908814154397415892969361426548764910378723813652875866412053569854626804379482808301441739418876580262398375564903712026679833825639537805049689813056497612571162790995477456101386678709196619571447899842997585679390774998451676849628624971200959272930941952231337658983959107761532189241889458601405899476663381664521922125284636712181051916831583382881879626407499179704648265364038682138629906976385951254470902361503244804507754390790164928393556867030860718201579052921958387991893369423697861701812385311888890949291880634208666363674967002418956293847116516820762835530689427060498424337991872767361812591344009018012947960863104573455635372866977397326333473380741964997228694916765183080696922229868112197825016354979240606531217855717018126815725065401371495532222696323582602559276512477072993033102168906221120537296001061877262138949810191249700446678445011136067762552779536811481851130803908312306175244645837104474313926743106153313239481671265955169958990255983647492159287977581313917452016399645140210456004652832049890119516815365635863184807165587425316699395789772366485514035909222987554035179550426167194066674548439380484255919754853005072252068542366281989757786968830828527826967108628994287596076095623126677140639273225183195342047033720578596085824061633114310365406226248754168720727483305463490540212482770699531788822811328061590987561057632506281397531333177038123783582779159841352882803529035931725282272216892223903354144065604445672749130796239150370323390452987037361697341462375434486917249715215287086121509404542538238706944330553598521897382864729521833382841545889802096723721909058048035410061724959641996655271047103178919243261520179146705950475509306796)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [92448587460143821013149953141992685653144909038619,24989077512599129068293972283933724,25151356648454109568912897619575837,23041718632864447039367595415979038,4485992062660527136,6204281327494595038910000091902501262217066187769332548641,20771693327047029139418804737721387,15361071409029656347620607541347574096740461459129653263993973361930060575593055831106,20771653705707346338470061759677508,24989166711986083212767897655886918,272501638120484695302162548182414771271,303459124867285945358861388,267202713473161289217786960,3981659311526528081,3981615318176515154,3981454773641167957,4269898481625089110,4630221644776752215,4053725682061689945,3981632903651673179,3981659298641626204,538793986901086,270832001112411451891303521,180151495297674999057138788,223669134248026608568681577,310729355677684741332583533,228505427822291087000519794,223669134248026611790431351,23762252784846697710715,3404994012746761342,393640733721727,3404862071351428226,551988125058179,302259497341730101502035077,420030623597702,3404994012746499207,302259202013680962824389768,393664624673929,4630186451814728842,4630221636186817675,4630252422512395404,228505427714204695943627921,199496669594750504970536084,309521907705524744099873941,309521907705456574378951830,309521907705489559727785111,309521317409670403855238296,37782823437078512813209,309521317409705596817261722,309521317193497621741454491,309521317409637418506405020,37783111678449780802717,309521317409705588227327134,309521316328595364502586529,223660869926533203548226726,23319405004415965119656,230928150518874904297456812,261155133526670053709989037,2436547708023749857408210191535,297428516826132819005359280,297427631382417280946881713,32765309020433084531890,297428516934219210062251187,393664624477364,2684468656881681590,2684468648290829496,2684468656880764090,464033369900219,2792555049549382844,20284588632025342583100157478126782,538793986376896,538787543925953,51425671265833154952397590194196483684159877611362031909127364,309521022117447701052933319,309521907705524752689808584,37783183744840985625801,302267467199971058545214666,33501971603150743553229,499230627218638,499206736463056,4089714909279241425,499205662721235,499222037284052,499222037349589,499230627284182,499206736528600,4089706112112346329,499222037480666,33501971603159333487837,4197854075283457246,4197854083873391839,18418309811444052360123961214026983,19798008888871312018718887296779497,297431763849446150641566954,268413411711419864377476331,302264220284761723036845292,302264220104600132871079149,268414002007485336626480366,33060546916242464490735,23319477062019666855153,2864630251074176242,2864630235773355252,3405097392878208245,32911783980348633695479,23319476941064797865210,2900667821904905468,2864621438606460158,2864621430015542528,4053593750060942593,4053593750059631874,4053730089503507715,35420937519715296003334,24647768764706844886281,35422054412444897756428,230928298092827493973869841,35420937519720664712468,35422054412444897625367,25238064575053739509018,25238064575066624869661,25238064575066624410912,4269801719767385377,4269858894374061346,3080695257157223715,3080820601482790181,3080809606366512422,3080809619251414313,3080809619251873067,3080820628326794541,3080829409655309615,3080820614368150833,2436495720376169349639012369715,2476109802222318075600459646260,302259497341747719458080053,302259497161586142177215798,199496669594856058086802745,3675247393647805754,19797553283410211893474991456011579,246650385541165439238980924,246650385541165439238456637,3675383749735204158,3675383749734679871,3621327334833538369,3621327360335430978,3549265342749099332,3621327360334906693,3549129003307255111,3909557724138587464,4269924872050853193,295012731618479604097107275,4630230413755827533,4630230414831404367,4341991236141729104,4341982445419251026,4341982440048575828,4341982445417284950,4341991242584180055,4341991242586015065,4341991242586211675,4341982445419316573,4341982440587412831,295012731510465797989483872,295012731618552189046375777,285340734657738405886182754,3008628865952400741,3008752011254711656,3008763006370989418,3333031001673385323,3008752024140072302,3008752024139613552,3008763034288735602,3008763019256350068,4197792503169238389,4197744124655584630,3188915817355167095,290176585041610207896192378,3603181003516724603,285334240503047353600984444,285334240394947768404559229,290177175409486957806536064,290177175409486956194088323,290177175409447373775488390,229723652944902799149254023,309512757039468324679861640,309513052187373504032687497,309513052259448694551627146,280497946928765282983101835,3909313615106950541,3603317359604123022,4305788717898089872,4341995635800753554,4305953669606753683,297423793991231611942421908,297422908439403290253018517,162181556497696453617683797966828357015,37044485240390422316440,297423793991231607647454617,28042366006442390668698,222468326815498380091082139,551988126107037,551978998252959,229723652836627264711312801,267190906926366589356524962,3981632903651870116,3981632894524868006,464018068882856,4053725682061886890,4053725672934884780,4053730070981461422,3693398124621809072,4017560536474142129,3603181003517248946,4053593724558263732,3332927624226031031,4630116081994843576,4630116079847359929,4341859285082588603,3332804472480744893,2535604668584400202544489121215,3332804476238841282,19797929626854150348697509834278342,3188895999033886153,3404862071351166412,538792911586766,538793985328592,3332927621542069713,538783247910355,2684330109825730006,538787542877656,3332804475701970395,3332927621004281310,3332782485469414881,2972595670350054883,3332927621004805604,3332804475702494695,3404994011135886826,3404862069740553709,3404848875601020400,3405084197127865841,28632319499235529213427,2684437870556104181,3333026603089937910,3405128177592976887,23319477062011076920825,4269685154086536698,4269863279802074620,4269685152475923967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 165548249285317090623695823167365009012759765450584317508380059701842973630145107587168052320320685576862942841156500427004044112362796278818367361773582983287214020062336494526446650545165205000655976867108099561245467938626767755860304350649723804320934571910435316293309232620093091623103142318245614573902398692449535465549861394526202646441085787026442398182319934633907626327734739440213707293962716938827423640898699813246771455146774708424431045632892956168292429377302069067701705103347002286735199012205978154764505675355414118630914790597511915989712951073646669785097687299726586315488946070026253338686132006032879565077998419824376167747276099126167537244311861939636681493457706192321347857965864576238612154776349644129894659160624393235869676079928701786952432311001985959309188896276316325844147689179318313147842387605734255139469343235024188515477913626045638767281650080855356673195323426802152204726425240603186697498006104444086122591158342531467804790804607307602753083345947554784438177630658426059777059707543169449805502527524431682882209764618387817783154324055130067512205849428309156961078603311664958067481974835511916959084365974055117788834683141850986465572611160095137907471018390397557704998743755728886605974590222084216719834585018025233543494815769234968839433210106779810051412602473860085588335342795732982377237714821910769949857939003510480434578964164899866309329555465212102238602582402194902835793480202239980026135397258891489046526483951073628056661806246324937567906485051355778760733608177277803956680304574582002063059263344867259689071828032748783346885855913909142796628651569969058681315981750186076638042923420421462473683994251281776613588737164415254580672108259359486236386885520213757051545087845773601911254544576979272855969263769430094983364137395541250375299692882018927435445598406611254155047615158278043456415738747436130695460222924596808528463328698121833545042838611957570258159656915379525480728806829484721660052356897393801024932214957799555755947542024865862534279592752622765390586058338062730216940502593351699039031308019717003867529111775371538315826454564741830888600586396406079441786214902435744642431918096640405894352149996034713093131974090467773437674567263657772642022017358171667004830792175626261012018438835522307231867842559880353201009074028304519031733242654491685402683421738700326701263899381395598600080681467244317240422921932842803449137008384453249169483612875270996181238242025637237195834951234459889265611988722505718834497483934873629521841732367515691871243663905937789707164929853053308753757893732270140753258083667715068430218022904054386883541381460133587404763845768135711657188701485371881668589672705205225649002881907021251292415578594429110816540726611627118922678982123914376010872918791441845737762169066470200187244751177245901267700053269773800084070191147732981000399062345279180017596887407522721442298605721194812066613064556879588070782083740724720814119649732723376411860935531736051129428331257682065659014953031707727410124326054526977357221920612703906720549832567886141628404500639822869209583510557161567811258957172241860786764301355284387335765396114462757746438711229573672700513731929337461136803670791465374452841082080184847398680907620352487467176816149301258064450141260036270901718709350760946946725396016905732617147627244334953694042299870946408261473033458279297122321010215860263580845506848434482009128014487968890975175131809374584623395539871186350724837256308472207095891449820211050039238943160637744303230387085570384925742191981568547303243790378406225788345502961204821115701657445220886892274847318924704742444315775421917755676604759533257735899960870353427683768645350472916386042218953)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2972595670350185986,229723652836662449083401733,2972734208815285767,4269801718156772872,3188924613448320521,3188895999034017291,1862074615119720486289987225103,4269645570057324050,4269863273359623700,4269828106435839509,2972734221700187671,3188911412866336280,4341859285082719770,2972595668202571292,2972490115086304799,3188689285479155234,285332469507516692287604259,551988126631461,4269685154088371752,4269863274972071466,4269863279804106284,551983293220398,302266286428166768788063791,287759176592791218691589680,4522135245129926193,4630252435397297714,4630195229383738932,4630195230459315766,4630177654647834167,4630243633935435320,2720363305428076091,3332927621541676606,543190958163519,3332927624226489922,543181831358020,3332782482248189511,393639659980360,3332804476239758923,3332782485469939278,26270001170362353862226,393664624543315,2720497445846664789,2720497454437582423,393640733787737,543186126325339,3332804476239365725,420030623467103,297423793883118828311496288,3441097576556480099,3332995816763442788,2900650252535875173,2720497454436599399,3909562122722035304,180151495297745374243898987,180151495297745367801316974,538793987556976,538792913159794,36159041524852363839091,538792912635508,34977260665727725258357,166173459780838644827983340874799662713,2684437861965252219,3224940212033046140,3405114983453443709,4053716875229283967,4053716884894992001,4053716884894926467,4053716884892960389,4053716875766154887,4053716875768120969,393668919510666,393668919641739,3405128185646040716,24989701502078774816392750805173901,3333057389415515790,464016995141263,464033369769616,464046254671505,464046254605970,464018068948628,4017674902057993877,3801475731665143446,464046254802583,4630243638230402712,4630243625345500825,543186127373978,543190959736476,543190959212189,2972734221700449951,2972734208815154849,2972734221700056739,4017648513778927268,33060582938434899658406,33059466045701002938024,4341859310316308138,3909388382434510509,3909566512447047343,3909388382436476592,3909313615106950835,3621331733416986292,4630120480041354933,310729357425085795874424504,2468265076630243002,2684437870555186876,2972668251002390206,2972668238117488320,2972668238117619394,2972668251002783428,3657351735416800966,3693398148513089223,3693384954373359304,3693384954372835017,3585294140305000138,3621331758382008011,4197796888597251789,4197618762344842960,4197854084410328785,4197717728323454674,290176585041570624938755797,4197722126369965782,4197618762881713880,4630212847609857753,4197832090420266714,4197796888599217884,4197796888599283422,3405128181887944415,2297817413343613631101566404321,297429992853889096216692450,287752387290181798286280419,297430878297604634275170020,2900645851268138725,3188915809838974694,3909388381897639655,3909478559299421928,3909531335857555177,3332927617783056107,3909566512445015789,3909566512446981871,3405110588628551408,3405128180814595825,4630107283754338034,3333052994590623475,2476175089825666591841894123252,4197618762883679990,3332927621541152505,3332927624225507068,3332927624226424575,4630212839019923200,1366699607661374076953018563919732565231361,273241440297825318705841924,19797929655872503819723293088958214,1238017419540891642218832250634,24499978430414692042509,200705153016839109544199952,1361292982525214571979941085162141840459538,1361291652729142953475165527324097362216726,309513052259184775252428568,229723062036479717364352795,302259497341694917129946909,33501971603159334405920,22138254743830445442852,309521907561374354469701414,3405114983453443879,36896262505542622791466,16949894935543094375345382219678689982805886764,16949600934240587187717700550112375668002965294,24989800474418070210788005243406128,15416493360085563678425631231199026,15416493360085563678317877480802101,31141076592101200381752,309521021757150937992021819,2416686261008466443715965372223,20284826277819141734241495777167171,2416744297419719823870529914694,16949965714275170511917559987081606966159525705,204716446090554823892958607479141091147,2535530919975171037148501788497,29932335470471902153096276170061744476946266376451435814176595,19473411058685072660197194968876886,20771406049994920781076272794879833,1137468463950213633782085540954064596126562461124839261,309517922199866557123807070,297429107121780425292924769,2476177507677305785915333560165,1137523270082946228244255096840793743196046201755158376,29074987313809031055209,29932335470471902153096276170061744476946266376451435814176619,22137642267475262981999,2476141237542020718676136314737,162185288837445656713812928911064582002,37782318842584285464437,19798008888867769306870518056896376,162184964378315537728825239904514787196,16949894935543094375345382219696704381315368830,23319386809697280739202,199403428320199063127691767111513950084,34978719988140865668997,20771406049994920456817099624204169,1366699609689634851620338191619468223760266,37045061771507175999371,29371276393953984314038998061631373,7360057233093721890795109461510318653159950224,3801394362704545681,20284608451149031329361088131975059,62074259797644260015892093118297193617762730231605436919990164,35339475775760291915776627724262608844573361352278869227583087258018563990,54446601055057868934478369280902531398070956902296,4610297381956282639123926610559026573201240889145376556953,229723062540843293210855324,208704130068076176421358379604528154526,143572851294895023707945573820360574881,2436488465935465547409900455844,166173459780896675629354792026816268199,163513056341202993319565113273650825130,2476175087464789762311795197868,2476175087464483359207459604399,1328608593064961979528224339439700778174385,2008726676799193025198245534324527883692392233216112596738250489251763,510136345105044344970193542868948718289128694784463981321594390453,2436527156284636284518354667447,309521021180690185688598458,229710959819300719997765567,2416712857377254680257644808131,1763032157831928708369808115656,5713523551659049642449746518930699668020058004034362755017,1709728167491198917120844117072540716681162,278652987246167888466034541524537247639223774973340952549369043447353164351435,25238154653643356686285,20771604179639160962177895318800335,309521021252756576087951312,2198824531017067818823512246225,3801394362704414674,163514516793612871341950770053024270292,32025709556336937322453,267202861029015902468360150,292932957954187061913312584285473296993680063458429150723239233497,302259202013696357060921307,163513299244845741739687085286634604511,3289416301989342875878107686150010201832565899326804513422573736740833,240609496219271039500607472125299050467,19148783571140663598300402392418278,36896550735918774503401,255111390304446878120167404,19797810801536521937337894925256686,295010369786550493846980593,3289422885212383309186812518090781506274845280273894172931595097262069,27156453775780901242877,35421658194631855851519]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 773270533371802265099705827300163579759515606955598594971869686573563511039281467804985644215005382577162434982898343606800857061458827323442661887127459993586379100967224162102682402790153601874979757473122323672254594615254828529441934211913035247474116491962504151890867742764928225613355431811424074874591818403694316494359377965085443723665942703323716182401307417956770413929877796936045270270712219072900968709142887536084146177598638957400074221947420148012525861773258976165922997727782884662506771554870513767050887256380729817575479573168026990482444975943706348099363498310455193468105548604126020966187171186515415844983923650783800152290951507004942450855449629692096538748026666318633134593693451666943192490409840020719080569630288349420563129132334195499633680383394525181937029707359847024817690655230110270077499978547320494399772104369438295526404183099616300737064308658384089966452505092182821874282415000790216121885448423409163557450627966655615245423874706246044989460252943919058810453307581516012545997114574630601512456273305315448721582392661810033959621005065119386257020166611590212656812142931886340864329996345736246689307438584511516937497669432782108348436944080028042822215701548389786455319131461307924527421681363606583098239458462666201541234065504089314112088604267441071986387759930667394396438034982013655220261539725997352099338353568773961917302379885680911194929507377747348910943426137857265437854828111510598823144038678206417976040308693931970053850680529464331443904367213613042388609168266119818163327597469203957437253904097511543596693663690140549478983683187516240162317199723950644854012664072185248115283343375115911442866099295360791897194046950456831676014804261730976398476884738290096403765536695569130258548775857611103129608468285909702339510319588941955188589231955572193230197724448725115359469725880848615499296472307294587448849430667428274830960623176596858686153949247448607890511093120074827107842093964109688249127105080814320015714436299750316675114122274864851004256363382646278544222984382484020825693355099512738181715763880255235169592854882785290666678502282598270551445129606430790191842434301585353944664410801512982491678135335059652358697490820529200020204025734116109443812276580359499620909974850289105867775631894028357218986213904868010740976905294881838781338686986776378901664031019123495497243885329689976581465296297965261023344350694850483113486557831703598109287270764937768025417785885944058899113967353320409447449823302318124652900291751475745154203206616599070294097716109828273698568353685416696964045089062161183090450081388556947819654338730014763432971050947179083080040288599907923333952201645632772951485882501017524129867033155661231911194845339410707988779308158691143074237221552613062289968459140042593429974680380080891043428768197491388417102814008444470490271084302594353678721035694645435011008797333825748018073137258614881355120209860821601194802178295210394959298863272456087532210508528356862163540776257259435260071726753840290660843269719658899988607694942960434954421256986257713064974457480762033947740233361543361633910916432415250941928923057665814259910352391659030086564143072663241831406144650824639462034066482890743696203212553739492605633168583518796112651678200760069461520491305941377976863189652173851987586753541379046671333681376800397429294239852560580507153349105845566360468038401972463639195743990754771872609228321172775029290438628466583382904064866840687636528563569665839945857775250855742626861978755180490021005816697735411673048479742989079300436015213096580167493540205671790169698866300304013486927231782367808170960518104560620696309199251785019233426673351562424396573060284797745961026319813118)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25476538760951300399604783624570883,6056985145155094736170912128775068054327827641886089070596,3370348800144909250457626891455601804042823582849966507911633802545304,231611788601162724614453108314035639999113942255476003853194601570111578884298,2416744287382799546939723794638,2436495720376169354037059406035,154208622293269348842152407516241119454,490433462782175,490433462651104,525617834215649,525617834346722,420060959852771,3733705746928078047307618732260,3070233959825105641224507443433,206045674017015098451378902074087131370,2074486931181404955251127621070061889603829,3603242577510582518,126291589216062616503136240227219982584,2198842667266157769249843267833,3603317360409430321,2476109800747425380368759015730,422939870017894281670666315898971693251318635011117491509668006316,422939870017894282401461752404324967402101432556039618453910243827,28383310932967516969731133547324303968771214591395252969379209487234025982,1904769038951184304134635496029771121786147162859079198001676784422258446689028607]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 521386097688659960466548217793937008706480847130141392474518074759575222691598509706921729530739761847772826637551991967224980217769487076820502066123720299867184170040799775088890858153592719035345513638559131324358228970025988255462857679569156874462825744944511904768790755232860088343186443068507970522049543923549394240881459746161586756664435893097115925878696769399538003885903501271839871548468232279401865692122534450810856421997179748620294561604031945627301415028751530177278318647695261891627430051250078613302539745662396104796144441714289487843450482102710309640276276437513395332031467474971233729784750879825745863147551918717426410352249806203016165377332994982051862565826476646489502378970965335230782480408978290486486478411211975917793335188919237590462435147309289426799892242632699626257107070486233718554086766564298690227126543440198849654535193495593677480786640397788250507825801590816919785099262468463650024634429466996986207969782531478572083353739809417306774331043575450405877572617262387619222086821329789621026959368922149418692859082604694655303652309237517196688229194865172929613086538206047365006723308098086490561701227330574059475708855050161353626374514498866909479613853236764892679287313405561557834049745798461002789201211815780081839404956584734913527739069081088596079542050079220969424703650928529979035977045591075569076326070656390469460376485373673063357921038960493503729864892949777698982818398461335991332831588670086807168692884642100121962451201753771042178619206163194210005469631367470807400799245919165712080164680632919154444588529706444311257125715902343611629057799381385006190021636877519991582249957021269145992006316186144101537532443727183903796739787250690269773346783705443218320797642165455802386891285951796183589395895103192384591806036031777803411298459367548790951537803469230757794454969860421723698500046993982949774760675959372972687190409938846660240992150308622487343752984783269299527824094908306530582020414926165011167852956476619668007967250605338753888977036804726696335439779002982485559762573750304839697593860914725407635579170330279602791703210779466853004579990400423930291426777551073196266304361600391694485322217232673404661092519276945784952730312726187815407786831535242847737770897572231654873671822892222605074229221498737460306121347360849276456525018644970599506321861456143380872030452429417408153517866048550769058780714327464240781428572818564693880209964623029039854916932520292210449271916884254245904516327618031331918275374270874763721971795582657389874752614136879442031091488127554179830591511942761056070078420976729162311279384097837639209905232385432821886134739814811257370992496005223648100707403171902134065195292079252895176911641502277311545818998077800242121461241261303281622651010)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2436561008569111050928561932814,2436561006207351190410150889999,163514840876295564154697851095248980497,15879459170005852236547834999230734155239541436,2416681425305836516741895047870,6302295178441618109800404023439203113362856755316124469968,696982703574227489302218528320417340246740,281709234346018479101201110,6302295178441618109801735198625540560162024828164421634785,3763492480381408725489834445540,2476167837747353129880640703205,170824945994332724951062966655589436137,20284766926823070213097807129496301,295012140674153098612198126,295009779274642124650597103,420029012855538,1339506269275241865133924959069085042952952,102822562553,85080896402685418295951342662157814523,297422908439403292668939005,18905345133458240514041733735795454,268413409549692043239639807,215212115278336835681143555,2436495720376169189110314715908,2436459448762604279900755610378,5709649635920062092342355890420814806212463437,24498825486919315245905,446026555753809287494824289489331664520394234101943142,23465807840782350699367,6302295178441618109800404023439176515814233612756869630824,365345403956967427824544131470440940092158087575437288412040285048,229722176664830570510568313,16949590038554649227127371417300995540748520314,6302295178441618126136618038826371722276909791949576129482,628622718139900872969466668088934191473161538338871318151739886542,302259201653357782492662737,3289422878181489912156106912488012922666968625326551864922821389732820,289496678582226827949948926530774786951602567513649674840613581632671769873370,31569154975626145684300067461002999683879885633085612765474174722668037628865104319981050623560365504703869284269653951663088,104449566801939320980950643428460382759584602837871336734821426668953298162172359973711488311866575871]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 78585329661961378287343968705715855266341732857593402278983862723998076462587420514578597021220556532385432862140377847219091147118348109116764946870618451025412502805784615622193388794326882922103874447769902987569510873505184333260498656290486379511718487454347685065544311922939227792335642646343233107736088292417585986833741300743534117564301897926478884130975896979417277785688736877319875681124852600893348372144964072418649393026429438414718523944009984950919111014188846343373747903144401215274608707560643941188011596220349222925753880594763899877333081981493160098706629797975129727087617311674149224798359072221688900616619639566682536101952580124382271574318719506657314373502792789083278085121152366705457687953675629508781401319332249971405814184134422069859616318198870524903394974656127130875393277284823536972063291970788268646419777630922471615986338188450629993740830817048027022692055786484273835995499000559658666133619160260264403598953963191486511675961453343040246533840303605313194086944226362239966010325554159732254994504429335186435250083414711988848799549670188989766266774356774356150838013366740448013520852668605967230936333030727490198842241167427322077619305009117264117285799204905410097732816119312712250248471453067714226248253043903112313382455129267819664269709426054291376146094307228898438759159188960316021190566202446913025110538040240906440904340674147034696581501894791683719235160201096543871017903256099489392666443236416965282074854556831781989589782286256583101994978488009688034385729877965459024521236074315429306493652378153251363878823439225787960696920286251215549408902929196385810441965712416331305500885042074008291437888356798696232801214479317296916294035814852444747155864493657834899156095606184516345049343019726008329829903976243613388797248628330510524522804288141836952313231314348609700768436637510659928396073658718439935149186806291822015667899073373641563752084947252677311031345216285546326898753258221439633255137478298320805724576340025632370879838012278890839107768578213364807558864865594746712619328840308693646401748700894411509149463865474475345463427177060346228226606036621108236424530414556984181523757886863924218413497357293531596327603498491817744055057669411229953660522716023332417547324973807926352055102050589076803354342347569391139116120932259430822182621845798818779287618583638004419441853895636202276479353018012114788733343499486873005025155499736259784000534521004676456717535506042366810595641487481097299033152945008090172075680221331861780567656228382343132121535425012910879775742891188534117246483842980800507591663338808261035592475119375672569472383899985748707769086414673662779279405454813997135175990724431156781986046092001097884351690117947086830689533738914739720066908053142660118947740337628023801231387343261818580621836085191972459498876788590526867622404762875072650474953482300331741172739883256)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [769323141899611585668994631767477601992031911304678483,302264220284638547669634132,163510459935306366953174599948062444630,3109852876785534289533557623895,2436534410724475250495827168344,25963356212765635972201868583291994,2014626477132469098090548464515938180680795,696981374102476294813105832418841096801373,4129922732009881355036944911455,4169536812676645655879899434081,30830530399284500837716267053763682,1125516303649335386193019708294745315771083357272362086,2436534410724421066549924416616,1125516306102482692245837074048659293416809646738066538,4100204916478988746560422628459,18012919142322848644386268525579372,3050435390384140055416129866861,5709682305686148469047982816484400684633967726,78433863403456934176259075675624459377,115168038002,5983569022977292408959065474598891323562458306596987096196,31141526850896518728837,241814534634651770685181062,1208826540154210778560333081161240189553807,46773717448180928258441075232640210412924987657366,302263924560206647998696600,927968051762046518825057803771052390244920232664190112,30830530399284500837703066202328225,31141527145600532696312,6302295178441618109802399812623433021492857785242214124812,19797810808792143773177408672910605,2198847505330727555587858124050,238180377613236547605024023,680643167705280382651999654324582872665451,2436495720376169389249349242220,3675383750540512621,2198847504445356001016184393072,166168915966497547089565319849223998838,268414001088504703246749049,811318243473660703065553964796643552185724,36159041533649530735998,10385792185695836269889766020140420,422939870017894282766837161737050696953022640735128387766402862591]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 555092762309786800873071090009589447640180723308700724794995566143126675620733367984061506399484782082428128129182083775328875601831384062352010346650107687271683877678554762057344235883638015300316125049056460349739478453918894413368039756485886754801430994601505385682264453925171393817447547106523126718727395967578936678461008138053907523976717012287554868826616832043475187652272161371436399969967685245152299018906785601552069677825865596882807807031505413514846529337883464611341005934388974920999573233430844638247054633209289500697106528922664935590578467297872169187413725385257664212030278302090904461717023469520767128834186336216900244667910461865384945537718796684977501930252915009753209436219703350838350512516948245254095845020479252601639200301787013421533655348361140700871579871532921482575553101506155057384030206437850025400139632513730752597944066902065106141851970489334796240902705090739830028788651572709257425145854111741162618282120129354122420103154611012654148335177854344563920640324157710667387970383412978665376635503063380741784820874544349838342316470226428920540877720995786333686392320831018969371170329341962386813303458890089816342185675742164352032720973507678313677068418614283434933426540685738264027366083445515559502862008544972605236692349072824863105611770712005183888796516276511796845947044879434285195601877214087104475479526692210117163922973780307696802817277355147997417083886342453316790815501349420698774117402370374841705114809001958743180442389329704954785960681650286828401548821661959555061551166123789510988890701706305777339799048356260158869657143685631929819778060162888310037363769768339447586633377563969520804039514382759442841011760396687182482166902519580959070112848497046000509049069521325034819767217200826312984648161991451760067748873500124874327585519665825493695694244172582628893713246996100763910135386952222635764145571620847290825093061182070013117182064296164449610422180583616313803899815766952712014734810856413443003476583226953370471399868553674165152201382309478303007022205845049572987290961483827868233995068015840221693900428345108363875190316544844898061533276793206434023145003235444322961859174291339471458357097862273592939456847954220650303232687524743291254555955666376238175500752112163224713094104561574914748166878006374273225092808529771584416868209675963229293962896582103299819716101031003660698525693156022184294458863313322708120435515389201946268025816809547882495183927700814679537772887287343471300884684487543362902378252674603156449096910215797831069214696922161109875133200157139498036494918144429414644276283327197600539518191212523977360990260876477123557859680727400921540756936093237300454009281154786842199708789936887092974101930715328100051426442230440164587432424868008090888548781967401821719754235396083352320236808139594287431157648479606560600370748361784945946620210994887034197971908)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [523473735339212687660436994,455773889440793453876891139,238181263110995281191947785,82582113374351973674560231767874371920240508325420,3060342538067312797528396549680,2436561007091750057628170210866,297413462048875367807864478,5444082702106981281688532550976675085758838453533749989045,302266286427966640489877185,3050483746679072898637832474329,921981742036880834194885165482206610022229408094965468,113277350068609194192482189686784759671444711689956,93911516345167429891234696260678418167937224331012,37782823236945384197895,642526224968401390395085898611340488691467,5442024358654124405543910168389030275242577677,3060328028448395935792596406030,421298183581263411634730241552952992198593556943796245467195821845,3675370541366038310,28883389355890008650011861385891623,37783021606457233395514,2476148492572659843178085306277,30992779768966032001308203751002061,253892851897085132424229946114814463950,691157114504151937594986204398421116356207389401471140314351587288,11151581428465219758204042371769728154790055899,37782823377703542738909,2535603459658580587915314548707,4044413297453125342622284252545113269250934355990944934311953161342955,2682881926086348862663103760027118295242706870381093429750280634440929520986804214,5122811166147553755556849061156247334493127171667442733159570436182015]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2908771714827473387494961029729758168753323853658913719467934320829189382352195655996672775557719698617845262082015805406690813339539765394815451530478316458677678378996909418254676872898697361754932310405290377225429583024987813471690416934977719514408849494547555928081201834988707693052074205200386528677326652482334580280125547578489989825725393059313662583137056003010959437732036540267974355982549881914041517995884077520792262442840778639324189080985822194752736567489974325961495627708288506059496876736463040919303815945854789503899320568634664032038795782496577661861372529621257814235607920866738968414122176562530452954817857262654580137675767363343310033527671577381638514827066715674610384872385602324802440882713330566423797120176772316929583031484650422552286559799106370673106653858027930519351499547570102030680939786332971380180646258791026645875405258140641238680078150532421558829741808832339407300298460866647129823738302826831210252860623666065954242138279226745998080852468842871674344582242907963367583013980384162416028495368242793872108947159884645969264108923534660490107415529604382278405057231177887480188546283001004346772739099649332026234045820066834758790443953877059587433733041949353440366061719647728697696132726056067852626229703862172837284241192949472089971983341904533551690162812248680674490920022960409539818362256128422281048529673962176630188061306707037749009167201742913487168958433669077413293052455566194285400240043457044961168631805975348616128166871330125369999541717430959014178685732017078587325453257361040253470697306072325618808957458604064809041520647899054236458157942435436912190208164529952778610604609186410491794104659882393727128929257912847085851632644514556201820776790829207991130202347932749112641044441709784427091049728209966488312887222309049898199284567126721567251427404009289033467236234124043910565238874031485263355098149061513371668772924702025385917863576574384622581107597050328455955624924887339907412564081198108765033924293661368384683255839423616087993447558201039812882123294892048257304672594073981152556588742694686697888501858574372050927163835291897442420638946686776388507950239435861175857954544208268209003431307099436810583479788904916418117993449705874110660487190867373548387959504462220105441612215114824862014981320121310133645391352281547237055619118625064170893188649854255607624632615937419362002385712393049415055908486222582059089085314104124183226733440876661690627852363412307199817470697978342182230906463711273107502456529753548828906888531740657885205404658301460643661759549447084517233487661917342051106363999565777965685313253737616659215602215152719263747776919207927959784040479303170442448490192439654698369116815151767789176160781697580693914803553027196611138379784367439262180221528182881351360358051850360318269536050476408623601571723103792377193802491962959035613991058975744784337384702637237467033859224988889421)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [37783453952021460963346,2476149697218546655119665877011,111412498528,1361242464558835671666606374814843142983785,2535530924108971320620139040874,298640689741153552856928459,19797969284462345914264404980551918,84369764954120109569700464404104140180201097338987396161524083,2198847501493588624271323517300,10299043549019856268735187248131349064859249750133779124597,35420937537307482050934,3535696996449567440354935984503,4313961742433595761540823538946448417956637706867960108103128396517765,3289483776515602808112822955963948831977439587625486572276386330759575,25962128096456232308585561372676505,3451274719897709859132244079040714744612825121533534395734028215701917,5871903016175310651819409358409947830029556122234454304539997994735911370347706967159651581775154870301053353,5661959083224098989254057056684450257417036090256785563514447623803366,940797241481752936804590189991326035851818843242332572770976702063588127282184028039038788686482303275519]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 68679309386041618517370303865819807441785533276818082783175217401711822970453420036814225266420814447789402262708006216260182174265152225599941029659979759456656643839637140600217099228455392377285188451834020086842668070860877012652727866430642418464907475584038035811391409673121415682424780306694322227690494508965518759966461678218427550413530293407362691980476306839006663223618971323090276052966506189591290651980846978047495753969801501262258159505208971416210563864410399611764529553429259382235394717468001377392706993309942792277757196928878457086909836627870473913198704822335394867328702646532857707241904112744348394061515616139908398702758683233067786042810732535148900962985469764788104039041321582780039550401411221305824046364848322312925679130167840165679293107146338633698223958753755554505239835108716356162795842826041724766426670183898439666285054382530789537413133848402739201391112061459983892767523964266975797480486356104839317623006746332871841585071428556275790142143949550578427521569923714766546120433200544517939931283645561644141536169889583273712452523447725255811265889015212778484266835083914966206785253876626589901079062692828352113017798508381154835882935082635813504135644716180214753204798472096856556393914373318514445459709035774541633384141442266300515451042949821890967288485982118625093312198906727278744486167108281673004421015164567566866378678945493698920015564936521061624704163900731969381811674113523139575575265397609055531641129503192988819106939584578532605341469000610332097173118179229195991110345994243484179991183671315778072518398009240743279691968123959012281859665432917303788477984455282969716096841549884778093589787894438775061338497001540940853314173488039116533238731821574593454535008979367002542987573894945534768021295105694580881166645358776069290658749061369653733964322085770566196372141367351088229706100049769597380470516048823156922782599362124870560010121796680547063275690468126665207637735425613103113101506593873747709740894339410053976369743106288122864626538785156260027872846972649127092848904209652701447464911737598162329101318519036901509819585895095542894218028602526289761535809649271088816082732282592996977060876508243535297724762894261698486857965919225505383594208730050456395180252233909220347578237654175487967519908828582719382459411487467021464755138219114397800611599642945783090286572506940494967625626863846195198189879366986265251044888068606093800685554027605401508493128524065000194324662598353205658969639581016994245137640930535265953114053895582719151317113070802551835698148040894416035298475447326610506443423223740697217365430172492926360150917280707080587610325241341954145047084017486630297170414672675597719943807727261006561948706793881079286745926381763338846971762531636929587927294643728366201825700494463150051140138084915507579840124944660068244220086355644)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2228558052694719202378707227173,516738853216630150575429507188004884893659158292601567550035120681,26946952275665669758722204611187842280869905731734485157263245250764132929,28188912916191250207303,24015403058947364315243420790772297,3050507925786499611711741055578,24989077512599129068293972283937387,49017127779872876357740126347572896127414577436332615686607471,673514401083135122577354946255935527329130151681119040,5517645488896870010455920565604248393059642635482397856729,2198835402051006174304541561819,3060342529211794655077980984284,49217995035405250231396741438492646962037851877893977637049316,33208156732683627123685,4090308651047897095818109211622,2436553755899925141927996183527,93546988837887114371673185309517460503672799548393,6154948118673252689231428697021044918202459885498331485165,231611125858209600286961641391632227950290159345196316597275602940953745085435,51428000937420180680716507396420971949727569112197904150320126,5709655062489217044915249779062748052810814463]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 747528200169033855668374596558378592011076739399392781842461628768929343457707015437297745262529851461999615510934181533263922519314878296636489755017343106584302994060674326990945152235569075273952147721822698630976264032588147555540932195086269741423871190522200849641416805606795343311808330149388536283808716049738051146466084085828686124716170936541012699786384625545406427316703100192528567854027987907948054971503469935974440754947579404129683639731805731831040961244516310102320257847492087228257559499525851432252888153883289901390922046657304019525736233276060277847107200465197546815686952338837456637003425042650039439192149385041994107947792048026745990855656697486197730531482639400051203000662718287411461047522871656101466477027140542932146332201360245091863971409294499087501744468497184929891374572002535841011082199072805216603725089138498559071141007910187556980020332547931966474007264420176763828336408518232188362695589759641475182356806382094645694070344346944507913847910830704101004739035735162565511808920815617087642417599848304592573656958630116491942695532300353829844744555682208868905211948531821708891898867413735924554246385922211733183520863856828075802276190717988690943453529674402955059662760213799936790343227997171830573096996510725301197932556070396344266103671225614074612588356252309191083432618578873973819631276196655316410173548754125829606678765525174908752445322582038118890720139100055540492425575269438412008214531336578229308967125557967792862945593511593855077586377249760189704196917635321817675274352458818283332767567234959167690407651363756146248863427465391902385170200320015498912306205567023569850519413126858637839169634624793432596418345469351608619798796524806190829093679762809902423896641322169808637519476969636872191484129978458466218932157574268750601573016973011387729029817182384054692461307192998046700604692503440255233755814780027098480233330761233084320185744182979836388659794891566919765849262311172240215604388847292562719793034926398794734292302466307650258758825379381808771842942549514230692189107808205289323096402204762991863358730453025870788413069353885380148353970144633863147177169881837210865342076154464633510321755096444993585339299293730805760936960324614786763302637795033078712582365448404790364354570877201287614491640321672132863422102047387999888413645531457828560419004026355974712564105950785213523797476671927241712582673671401743573699449791924774815742579570610428975530486833806747777343345229654179646768756936096343050244866891675833634612499145582932638399105702385227310451059673040960742572227204285233785895719278101039447059515050530309796957826560731313498077594752278454544474313607447401742972697646875024823324214059370234403184351916563720309461002296680765047994639641853028388041352768157772865540601)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [691534862308944814838938686420139102983217,370283123322859816460711517692076947762320578073029110051369833528,272041074794264021135152187,229722176736945350964368534,29046064631350700886231760695415961,673514401083135122577192449284943822678817020822082890,91354825508645648797527482381847883878072331457926,6130655677864638568555965301050521678297725377747778196953,44597827631465750466863297298637810069843516549735997120632282,691534197451231155907519304249878860584412,123323125933506767451084277,272021592672495233026250237,33205760817673542587902,124344470123582542412685603598505062921633239563205872103854082635104895483388334214764031]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2375626624280633860987861125618521887746945128466317218059391813007445257669148891026036267302756427552238896901430164592277319782187252053274094859006169197937837032340497311760693142171487422191642127166205486260985158482315478255927095383322022390328528086252436712127559874828725802170946380960930355243079429139490117164769244707196880337841789106033549648906957834860820113264767302098206783106088978781467644072364293525792317325989375459094939314448135556657720159871709272528883336144306163117019858221755957126850695674826706092086279222661071885886769001361811484009422697832817545833721065484266715466831339749440347626555319352238059571615733402817224249845700873165213904740768309092344177956004815258725349916951088862990150673292060481342923574837123424990812284362449265276117429743868960578164268571173175203715544434557135763373327222418417219108675859408911051362062038811569152193455481342545431555293700079149469445153695845604641530856771927189037979230848638108950498606752358078429135373392566604344644233309894326886761548033391131625322018276853390815313038342623293650105416092853199506753295548438902452803173580360057732200733386759558282375194340548175561872522937478453944323596182092772199863418473484025628898594979683710996744479771988993210058608536120896937730678442083846229191271432921506936333980261517527702809737154290773050908460980502735777132849464116262315048677471898153275878312173646518225584843787254419397094525600112444143345563421928307552048977847513540754469349991172477696906863817646506840175828021311519002836264456090624635893390642265106629827170490202884225914957622221976510681941299901738627307661100165778734872037102224535163101026697574095383511444193734464003557166129258105825127896003684861653140286603823436971879054857886800293380723994139619269657840260517365278293902018819624727656805393191042071827537869444730953550271130732332962452972359803946925436645252391857605963948045344458253457688235187405679220927470288334034160609276560345277931957103136168491893388120386589940256839797437273582580402340537498647231575604588044800705105451113159648780653636807115494534088904198080901902164628058517913715830323203587496413562263291228789265961041689780997094364684726693220666487456200314795708753623012045688618659300299567744630104285141351776648368570509113299672361707821978032294089518518166618438993260894843877424870971761710799598324577975307985378279127260812208035331951583039415781626479711203869605493938160516888943719582136091495809052196752447775760127771386679514618385197183027390568035753659060282207762101429686958979881732409468698735432724651575427237630433531180787673118093721484687732360795484645630117329979147414154450977223220044091403178821847079240708500049611280787239564754397952986454643468508045840925)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [691534862308419889575917533698303619585631,25475914821029496706332161861310149,82216113413468642892723687656853493933168024016593,4288371794185216311237523887835,5665069926253102126099289897568831985037530855,24989077562165678022353925388424936,15879459189946868638652610821632872143796197128,673514401083124230881047797105153511902148481807996725,24989800548163430650976128528602934,2416739445923920648079997687611,238182738796581351285217084,4659349211885359484967337528172241592420855679889196373831,3060342538067312797524101584712,696981374102783336584288512231770889934752,691536856232048321168874518512862598551457,673514401083124230881047797132959248475142721855477693,673514401083124232212222983469197121823600940977936348,11151597763348385081661284663284030592135256041,5517534742148799613064694618530184693096418665444773124088,3525804365470518820070296279034,24848295573476922535958048560007761470334806639674381759315836664330246143]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 13802345712003211198122615482084380923170249098459743065899795769442429876715105246793986544074394725322790246290647033195754771639034973025147556584316326739795142180976940781623781355053361337614315777925461285620288280632860593932650813661219911745626817328925440798816840827118370593235026005772931218633625786463904462237825563535395991293721596553355305478571208296103061567429124631578263975419737492555836801306643217186289644840446783618575458031982597254784232306327155710469935759921359490993920589729315070344337550554939163067420221454921432696694673046601602642656235210999010778275545670415302148725620704150980615648861746939787708264312315744343575919612386001053056554987718014526380070507114735488609199634252506702770394500422424835937215257141853449321730119688464557036215159036297027239304145384035746754196262645950102687258667795010459499549304881240975630559052709863036587821144667737888252143515951058773681462869942413644690065917415750529430964419918901154468102000451951189312309790417398601978543402965058023128825909132595356015553740472932305249733710836226018681323535284193338036502996029020380892362990777450259885782004277391675335933806620047452037717550955913102638192427416554980134296514119906953355054638251041443579402986986649416212087220734471025067315317589532164845234025156292579319238284820686801887374771388746930298558989535166793516705013353756559260865385214399399015072050014132687814745965733538457917881461698865509061821508355600625846325441147625491212985448442234186990449688804825932586251084746801076714945214742555273868257487218425219286129659998887951544676023628794405762738035933177147602208571928414403338241159990859387079828298401691976014346651818761708577522192498524311412060246767198132693721028127938698614418025737302904524050081794928502692888219871654934113360067425428210135028159183479693096339743185682744266945766139279143062589339440305194554634342877989213621579796451620266772918187143577823622507980601718172144873006167692007258887884528181324866740584375831114958052121497494316954617436368661584737699934208519503185109894358696614744482276415193444008494368373529309621604411333415249749930784502496825957656962057554420886470630696088960568190907716819195797964702981100637179812540181865807394140586932470559052496509417143301674858110975053994319714170954142268300936899872646474181939654232528867962533617255009937546205184201391478797638126935245940138581878167117085165799323112795894191566109038478427443907475200470761387998931321939356927697857449929196762502778691386629069457601851226732410497748422462234831564190317287475000264950151997375894318539041058641976870949214991123269432066348241576093541904243642152266056422528549038239622214903624449273665253550460246175274066185469392287214414109456456242003051150800677992802850122898611962020286326984204399764353713229)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [297429992853818712708569093,17039108837282380971061574783131665621480364039,82216113413467313339971654920062612450195893311583,23319477073014783137888,249908413422090393441964481579578087542,3585227905355520340315737512058,3050435390384140055417203775650,309521316905196859664521379,23319477068608146692518,2535528505667360333466458347943,37780084912019614620074,249908413422090393441964481580115909036,1951195414073269722978795084234,309516889110017669915695611,2436554958774456262798872369660,82216113413467313339971654923309365507958340770303]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 51866015936653740605560416603839777077438073872352445726440639103152873746700900912606980633134792181594264265633942549593874394621254792196208293287000410803294824426087367149233625340143781137892371440606349130731416917601862706636767233259923240148050584957421600211986929146806362282228664412162854506456294873644444923939221904846459340215082021455477876115755855252032080974824571001839899755158403948710345819977807139513815894064498629539448368092323643515808788499459398379264886630548403421547190287380469885285031582007922722789263571540829196160135976944154500956802550913104973479078839823967749435016346590552930136897677006745421624396124562570540093288303430242904872393928803242881376127570288919176097992626601675878502827179074767205710326363004999356166741698197678809898588728632018006079964183296784810598992640097801266055820359071432308516763951983509452414584041400287341609542260860585494684521609589055776338434037133540496635582700055543221842747897680919430500210919351415188437805461986867117060150213855420431715259061565567776380269293864780013123851510131799801690116274849266618030768059135009579651185653918498019417252428356958867027424405639526746439340478598838272434511149065482696780578985863735392763041655714800068245225025624422487235145922779932567967891528122427099439654905087792406527074929243284065914780035594411131119290629930145196114786250884160242300879646334388197832961322403834332172351017030951282678239941933528675389530665694815683979052306413532088506072993359580692490829271259555678324771279440631747893287560636054613686141747831918635983692484310740605654406400951842041902610520606687179140873022147600074057473226534612079915302629906830035487633542326770900079885538244132641049411290043612582245217444993593657935587074414385023751081920583452067049142325429341146165945512949861602783710944162817715428934583852209638325129984757723801998869303068833997904993911171306900325339121939067496675632916918616782699492611227125199539550982622209431082136137862666579644093497663553015486376588045916580870604540666714764215815870873571630968263430705652175806681067700053149256274481068985800517381457928814540846425720803065417329383487662923431365938733754329129465241740970030037087453668198163718103512484886518080152589337701483840506515995595504960763116996126060389725939099248673129722377986567895504738722222912879625650335781694640876447325346680394849897198452269521494262654219650722007066890464471682475234522591069011414650556499786609700294702050651320087016956372888081651109311107686257895170547134361046892025035082901320885876740098604336187990178978361184268629378863844754698910904788091683492982807853471428956047522772198132630100118771157156186722029721195819388504213102421737836600720546727809669167072719329581163812006632317067730181332)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [27303433163058736716290,691536856232097870205468686718410274167299,1822394030544766104357250587252,10036146656917396647945758657234155043558447839,25962742190879372964781219954842336,2476169040031660489190756145890,44196093150345709499121433168188525853360416764888432225376998,309521316905056104458377959,5709682305686148469047982816484400684633971432,696978715322273208257674667461449457392363,37782246776193080777454,2008725030290274897417465019692972306841065677267456082854242696485623,3097804774642049348971408768650872843783855754786733210988926315306925486800263932,16455475453074646572461717999636664933848887313530378380538918649417620232,2476167837745191388865363335945,85080734143412217483360249268320099083,481953190206966803022817796007389378467364521393314573,12692512962977993612047,19959772941321579456357981559216917,245205692247668601555749679202245126644389951194606338349990861595,295012731510395413407619868,24647570445781389564701,229723060883421873315273505,3525804365470518820072444058406,2416695930350087028162329762600,229723062540966451398531882,2426592200061886076538619452204,28272802012830311808000399948943053160134179201351837945827622998202145582,194659046629931421514095408,5419350259057536828792114341577060868526494626323522050870,166168915926854448217300275784241011513,1531972414430622552920863787437907980558646569823214728005777598489181920295973408289143577408,187006894295094312052682452096645863785477017048044432774287144592574968122754319680199549,3773388737842498116879488211938,29932335470471902153096276170061744481785364234128482450201577,2416681425305836529936034585579,2535530924109403459470811225070,309513050025372972871343088,114094824433,29370167193632089209687298455034868,29932335470471902153096276170061744481785363873838312700304378,11151712112845665248578934959330246086238166015]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 23773604613667376610988803821973510439279710522764594685085939227278353821940295334147761421177684001879944164564743827113321806776617840708025215751906802440604754253820334771803370758297455256793099205058059877439821737940798180283685760020105215367515304656626960946338364342662660571051127737260763307595644816471865539347984434556648412070831535692892527456666223944077829160997553622838253404003354631148871402991180514387937876341732304459978757695382935417218899341153023285604005708830028683536846205553544009559105084610478282230461383850022114984798329174777684944863426712468067795921563466392327687102210734946494150589843571495069376376736294580784709531730863536672711660857613453301334095573911795840581078090186745871046406974766608062250907339859052292308223015704653735802023157049785971588003769379405022053224527815530137371378006364692399843647828261622968482488115224472688907752317297200714427360323151191726338134158102486273212567657834017131563522914452700173705870362627449461868791229657425383314016170268452728529316509054276628729654917324591582568087004463980715178327477097132393791092964133176283919650844642397220448661523918439323815447826459643430231924769671496275107731235156362670886521798027396603668799418681694646139814701759655956317085340982779440740971171743213416253670416201498917771726324904075363044874797168540027996716320242855802990963227472299393572861227373232776067210762643395415055830372300645520001217146282591461520417931321398030941343124260800682005879075743112265028293187173420890222669109807208593031843719995852171561021893936240858249205504640017380071184543922582186822865786110535811522394458289704956369345028470189665147837455822321074167744730872701492804477093143272683114189629700148719275713299695529795221011488019608940642632536125767383761135405092487625811369537053683153444652598664408619376970220863005385837828833965821884376137927351447607022589607449474652843969978856489893385811677794057450940691218528579409697549654848825345782046685498750807503077904408372882552300452542024843463384383300246070126642813886250225037634586901484934835777930381525982545858428324358235647415004044675342040033572801110513285215974146577910881904641023352062952786903512352725223773001130370557687686814119027805363069432953702260944406527577616726867945150913544400230345202795179236887712219688824703842313574175513687138904900985885332994924692812998941773769264109214755217423081657406910107394106277205677840120536185362512051047660888778427441157170706116651762070353300621980545404827243275848229325397661136233832173812486292917866257920958104632754160797790887667275166766506977384787631969721586921751857370149505812161259804823469780727000818772220828605461607091503800814177175598285081895347383231056267744471833733878861694206221615336819233421567210749009889869176111420387972888051153665571082221770702320305898523453352722665851359005479677331778729886570490)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [138851130798820480591119992793402846063261771553839,691536856232097830307227218556720128121974,3653849544735339618297885274665740293186689926005653429398,437658513038498,2535530923518801615474279865515,29370187004301266122046660482096309,696978715322273223973710376501420252355826,309512757039222006694501650,1328608592577986060498491697774425881206062,51425671265832424156961084840192067093828115029025790492597670,372373503224470152516623783,285340733216375397418687921,245205692174105822438432346898294436997909196604602336775865425370,2008725030290274897415637785790828027886872138588444532067806001159679]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 59144332935582456686490265531200108111779268210612682982940945016150792435989176582081062045739510861117813761991467045639287606453639271690871603227905274150274948615005315077464986062269111072324568159236779281397931587751915470664862086662889204351907680981856216450449360022339403841091820537728694945548481029653802916183332052265608103775037614033861382145696324058444799049891430533374773139223481198880140383693238613335630241192804563652170486386949268358561486846842157868130789704061443044936963094981310474750276521017583549502193165083039393703167900608002696046655388324511759565879210452588314022253853510424369789184078091513651956705861735411505716103799591753449354504634624223199780219244504369129212574023478374979913174714082831482260759240251203624737579241179705521666125341065211368041304703703061182164076314506413112285791026848200007721748166015189705288761882887335070740184099163021773133075513405844013029347742039516420788023575844684371208814742295939184058041186162429884132645128557505135766146524037406025135272655406177249344615097566408101460466234158348679612961389949279940102333921339076295908825697943660973939175432936454280539690867097982187133467880972294938520944274002814847970423043455451584255197073118845134810640930755119662323926437051214019760315881594836189942050402455177902129251464106729404762783379830320998201099760199545995687633611678643467414251853701808082890472374315524039107720667317767534311883722589667698480361278082718833379834238497975840655794713711864240085381137423835637399526131846147373162542719345406534587848044649101758977974153276269080557238939149082200104463028258894436464391648950137473060468858555140375160189455765886103746900188474289912554847213339774831368256507062853418388560893640180626815236875557321108606367491294234995457855924998502870098446450159265721601825966936965563540533592550091983630356311172597207695380700981287633549004224201702395276915581087392441974469520479532704117041858803598722539001974535496139323005103792200188666766673729646192952331255193725349615382602522187311170844350280963553234613039122984553733797454067710730141385429074903035954877364327541278283436001536607656537600645905946500886593442974111540064490138167838914879290917736278733084025435302371284011244883779702618270408645538567831946981030452859395565936508999745557494431349058115907222887698644535886413902813688154750414581534854932154871117727395090165209262385102035816251922999264789880974500774740747842336697939712028408953822201431999554527221917215207054953731813987510878145784094258945285280205983047124897941150025294743090318736701712084434982227238388235434997434325005860573081322495006697184237831939357521687541795796465933047918899325961960712414491019370270284980167200215128378056634917021659800209671082832807801243509885442664)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [16949600934236530676082781609807455463519739403,296214868171344270060183155,246650828317073000866438772,19960188939955419134294693774057087,3773381491076774974134491963008,696981374102783336583550588416830080704186,54446601044168168579010445992138092056724233969513,5885372599784455326349360823569074323715179393643937980268,3080149578991026791500423847799,309521021180690181393112953,5575850591299655898834327603042719682144296832,166173459780838647189238670690522652571,70000367886604894121823473761960273272133918476861041771600070358540053934868121846882707609855385511,20284747107692889311801239791919032,6302340075771916931474265256024432766934175623951420415932,481955747834832132102924652455847075224940843149221823,5811821776480702343788017090799253091248523346562216026050,5885372582976205237029992646808332804137881406830340399043,718431830285498675395169047772148703857023384342683588,26947653303387394941270067587322042999334612396849096912218455382460129221,667554398655077547864635839558622993909163439101501383,5419514890640447816249504047110514218783459774508215230408,667531379736560861044755737780877556079850062804344777,5419514890640447799913290031772859584515789152393528008653,3235502991878082029598209417152262308706390148349463574562714686513105,421286934230462555161097839312058866144024717318378706358753877970,421286934230408678364739272906882205506351464261142110061489610707,481955747834832132102924652455846631962648919275266004,3289508453860138943070542630171905083566912976518038340277746808053717,3525804363552057436403429171158,1043086763442606239607838805617234240321221843509318524471254484582376050722831846471287758817,3525804364732721121328054296546,7601947213513026711734384541179833126204161961624383315941,127329927444861008715485679115308293646475767274962323502215492795187421315676923595907049,3289416301989342875878107819976260793727240595118643027995436218507242,231611346309723123289007469843396767721467601745739995387373325434374008528881,1366657072203190247192632777824196233420789,4697636209473400202250508303947787081114329295061245595891808146927621216166338542212462358834259038651080703]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 88055996913396059584275939693958185514791937969422805642327043764062977540324273773424913806386575544195726313630935663957988957456677146189906946655583995899407892774017683913196327197947049269639624438333853984160623800242191055325835576285120019122525495189150530402783845836761709867747381750160476313666041439462310428754156278769153402912161644330102345023354162868474880870679041903929380363985608902969884935925637695962860748950401870155770701686087542042570146344068907779455336059128692547094626257046387788085804462701166834899303619710733385154202194955891299685084857663117273771591584381007946103155291397616009745368833004849852994052139914034408058756862154249508266135397508316823470189640399291541929607632052133501553102325922401136283980765810154196034521632008690207060879633901622395127970043335488103011336224532593277195593658460908473711728780408480489721738069482703134172290567501676910418791937035644062676177160465208702662700887802071538077952797860602795992280357993269248860316644030916201394415929396155272643519384409298275486375827574999897595301454589136778758631225177216859594107512646496329087348075181328470924526447582790116715547054478726103592634063964361294332595883180203547726244246060470017075476207599223271148691346178600304728732039649611430491614602382178397317972835123188135436091066229955006321830720745543473145219667832721890620455068156421959840955235643340227485654896421993253962335948038922321597581514328531284782147955563875922971839361454671300840280592841448908792699128705979782071281478989513524893279802808030377488607626056104149759158736625126435674650226035808593369401041464392547913025390335412191504299684721804412711360016326777132873567225497733341995999622850594919376321249521019521593552914194615629123070834377443766570965519904945546118976168856317525298137019868996711127640727190107753009098101182946694974828423685999564852731615941880233388163473393801247637528770678567013968890116149024350564205653179229543079008088679556614382161543047817852900824535503645904851490188447693042457770788322031047974472219502698954777515661868186776649753729788642697715465978896689315595525061620277395410655105884217107454525763443534874808498853556150166067051952774859217207657230382539329990069313783630402616061434954492169717767452653039737130590659925702131091859986930016222814598717262883054415564599061096021251357459780451526213878026093191688170079697072761254199299131499180084979315920729772601492235295521274920360518011862846048357455393077719601755276628373038859550665629492325155247477555871549744880166063034554313867531904657352961757883955872534431939620939584981710604796785996182398901286109804108529712645370569320156217238687979189060869319397474282577536562151683500520325726442602613786759262336389726846912568460958605959840021039847455099962593154958266911061647671283764045058311200780906413090945913104547490163407682105944)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [446026555753825636999253573565176660781824503893123108,446026555753825636999253573565176661034026083025870885,446026555753825636999253573565176660997997286006906918,446026555753825636999253573565176660619692717747527719,446027286727673535168148655642977947146039980865806376,54446690274372216912802591076033625122395780997161,553788186952976663821801935611453900878688149987680298,553788186952976663821801935611453901238978319737610283,553788186952976663821801935611453901022805537623826476,769328987906160909280667446506808762452159699482501165,553788186952976663821801935611453901275007116756574254,446454606192687,769328622530751576555181522195006599403378939425382452,3080829397844287541,28041753415712228663350,24500140608380863209527,17710423676590830149688,23319386932842583449657,37783183533708445114426,37164096123033885461526171270664031108113217298333718230655035,37164096123033885461526171270664031108114988347896580493205564,51426627608901169164838016357031035525911145050957030672490557,37782246776188785287230,29961115688649226379327,37782823236932497727552,36159041238945516773441,27155156642330121101378,430393384069454642135097411,394965289850239778653066221150985146455026284281789097466498310213,394960467760888121166878780279640974898971725648511191799760347210,618739645912778838548551343589637205024838815858367240839971659851,3723878398533908730519077183564,411053227052551430178758733,63078473293045672677664734764160752550495502721205465892446286,506852567751054494869147432913190505579555163484770306695411720271,3763492480381408738689343709264,295005055845179983930515540,394968504118464564580254343214484654533905974127605878152345083990,309508622806799680625991767,295004169302566346658439256,302267466461288337593032794,295012730969827117337174110,295006827435313357928194143,430396040454651061793349728,506845335990407919561965521214912546804454029669631655456507846753,2297882708473485950775833813090,2535598632220398332131711672420,150883199068882951690981290919635378277,3050435385071423718998961741926,2357323171399789150555843485799,3653849544735339618297885274873714219638645526233751543912,2476095289357008547439649120361,29371276393953984314038998062194794,29932335479451733722201821364013177202557287934001631661449323,3050406367162404153156858863724,24341238808618049698204561414709357,20284846084862131555655709886144623,166173459711564787401826440767565619312,2008726676799193025198246515600874757632536312651699726056631261126769,170161143728649434052584973925286043766,24989077512598686292373216516956279,85080409585209414523171599816181047416,154873074428072942082504217645362667641,1938410543051345732513676664639452020662394,664309613363294855772438741512761229238395,696982703574227489302218528320417071816828,112546599326177628046681643148717228979767884734589,54446601044166172789826189490591556571148338520191,54446601044166172789826189490591412455960262664321,446026555753809287494256144306926031665036569139404931,17039108837282381347396556389648739557519089796,4139818997736120915357194608773,111410471046,31878135707108065435784,28041825482103433355401,27155408843908717109386,35758025334307268836524481927008564519719260988983526942498956,280504144097781209816555664,3763492480381408738680752758929,3763491271455589146045032358035,51628696340937581895370489380120460812853360200446115991969946,691534862308944814838938686417940079730843,25477192395710189867524365648486556,25476578377450705129560347193729181,7724223552519833671763068270411123462542219074055919558815,10385831804611468496931572916314273,5122812798393081978441078236881712849754030432011595575231180237103269,85080734143375940558267923141858320550,2008726676799193025198246515649879406153138800092529713058513226227879,83086323647979760018966177335441252520,5122791406833836805757512630999557654983084418107809565398828449718442,6646319050536228479513022211738819685811773611,236622380763379509920416237573817917613,5122791399802967940627716828129847045603756766525008344548184360411311,2008725030290201331641173174959256703610397870382703740786335596306608,353229238704094218724562339148382630797503756231303345,664559418431904173893679638186660559025987111374217395,430396040382586855653433575,20284846151353052409079450402709786,29451267103344781351539258407969051,691536856231959202783787229005224101732637,51425671265832424023025939901413634801530308083954923820867941,245205692174096834202738177628299416009965507623916199895991378368,70273440234750268155008220052797902343225383792008191956877328613651284112236126178850314330716299770,1860256021153642597353895395062198949100320595812094105343697386945850595353616895]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 14942383504527342959866831090016842216754533333464296583596418537060763990519395321879597878907653955930549709777584507444892526804151230793434914160178304054782162281712342281533160324224651268804894545238554374062297255788765171952149842970485759764237215761484982724371872183969872481909655031783631040667696268461489667680846828628237697121469844982285362990197471134652893166535211537863650405792740243765571974562235224952761057328432260783667285250337428215255081160702519718964387410823445531061747833344034050987865389021445129417091574330643706238629792978748223954982705732716494344672995404683937715790666120607414424016161518529907748789630453024732659576657341591881801383643514776773807194020571196799872484700212215322434155388087839729843614127384124200651087852558437820995415209744499029074619184976041204996656445575623819124457294996476748766332383116466218782582542816372171682769103201112331350609821878439497992777672983981884817856980359081804708744599639447655719876423954573060465193106653089177754159621453110829417870250826633757688408561119111945328923022173190722283494286816559519614526421965607376127161996247383069480884015976640367216864523643385339520971630056307319028848067896747293688107780609880877614025774646306581313323686791337685614966424025751177408945246348171336333064408640367933901801607647322146707198990584776352634384277681975010103965607892690950753882393985825563836626459328197003625492764617504986812030430271159711393397740794909352208722352009202577247303304271443746125388326171477433404229111812415077717338104022948406949309235674311739406132461352904550782421671839285188147423500604299422114261444347740635343628866851502604909393622109412249834771956412751141476526441079745908522866040185876319337971745045130180448076434913242775093819878932918865636913175262861679382925027508632705110681603792872696972056436396527033149058379603129919345907106964435100778730386821142492734913855359320262771100398266007192248159450696654215931911437370578462539640595644818437017312754366790747451651288552349634010424966805479081201138361011972932598633918988638319672465544871892271907560959749539326152968785293506217217481339883204993117863310626978915046221625537209243330805535451468810024963918937969627263654614926371918650851775972098950756257101729994618665930150661518045807684893208263619480857903746460938316096950643885870878760649469983770604261239831745558231732756838358728907632585355585190403976055007594931211308655962877472767620665630809415429014361998657607857318098014937429510896369070689649213775395678111824871104455532305452322122953438898448780490719005132586565058790414459516976189574034955395185700958646923638057339011156136994449786555204152036159125622314161068849385673811053409283487173500102239985532857141379555834943726312851931544250517398049008480323785437866177017497069346277290030179746767878227946941965232500955506332716733418128599656429158060732879096231271963677400479481337054387647865800263984303578885108699749597935126149383909286113461803549873938686515748631454303567250067431242008383623114508378770863467703896820218030647362664860132941558195292257956535568416782865286899700934677914083804024148408104194681)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [8211194334393971358529827861596068217635446739084497429031223948279944902442886797646180374962728,16455488936338989188858255145140372740157634594176005578622923155117630007,3653849544735205683152946496431524446589885866828251456101,48213045903223338552715862788961130382905876402914639400067736,295006827435302360934671029,297431763182829821968081705,446026555753809287494256164115175438242593626840163122,23071831436944970640952644903586653955199143202128419148476694323041577493568577233773,124239058483287623425694902891930217694114993562490,134805353069441812434687671878281283715701576708566978567774338027750106653618,2008725030290201265791024384830707594042424167533770732062490491511732,29932335470470804956388937698767018546232143188965994422658011,19960307724154369291468186652074974,67266103962910981592339292537497340478497513959298662836717154957960983034166217333846021000768676863]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 279757086484825709414561639804046093078208162360330566397158976843651208594064777662577542120001359008459738877963715014671651114470890849913745473219627702158342756476791924549231090233506474528572710058839258318338910931213362452062777407918356676223579849386491596543780118501976926833512489038038880496330971977592718404078062194580531250712704405048952147400166832847610824337225344470780815107777229931128146555260357990327167817764177086976153322996880903597763684869144705996674335576385362994171566997811692908910766777321111050915679698426929469184791498245135599092687023042316085581909280388762811889870792080923481273207128543593748033687729070631421468517796862099354174886746445523879020969465837543398908846056499804523904424656892604738684023325229178952568273244883423644906468037844060729301638023903060143093256986243682179637295061101746593628903788087787657440799443234101215713571053492763153537350021506605912773841322322357185723654953277713905621302978444534088183352401228401057391248912891319350936968268515856404622646731713974399926215838774818915317845504020484546561712370088227384587220531502458957807207296631663753715956901669467331239564498921051518576780838747194670925021963559833925189313684335288070299269862308413480933006446626963864825736301890093543841116452253734210693414261465929463722346145854943258888652661678861024251010271107573440591563981099818326495040986719370945158955690569722924916433298660005447374130215587646510488887666902617539935498820088422399051248664287656881138190591670311191073785523229795738402425155360698719145353782700627287730094904837472417223190400150044470687194043648876708651619079378971526184598018673698858427320536385285860818020198281592136064701462851676543925221827999849346929164536093213603627605102573600675097330942208366844601538438635023998381798833531749639503865465977010527925597835688604581100829412049656290210474798375436283124183173297022614405036867088535708042102666122725776058329879959367879571539092533150979656664204810396516784218171183636798641471076532034612416228208297870437686034275325576166486646737552803329650905781988165714892137746152194667711281076619231350419092620205406834582685359965956156769917307063091446489951755288843156717811501266013726875979477163287350578824589037518857220855524634609774006740234827904957208384557015148171548002914436523588468618593213026113969584313511353637245005248744444691741201844254094806041620304225436668912513819149051062650859426493030725056761259251408779855456828275470110670848501053313320629850263054406144401375771667450163693169897133420320907915471876385146520722571385352474339766944223858896679976888050534283876328474514577753284415668190706305480170754798002862859346461877215479762070848166479204306319931794239186460585829847866485)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [19960268175372817058301346541954187,27168509196370175445043828808422979934527683527770770247611022754494473357,394954039640846304153136230849463376543877626591847076898355995797,3289508461896496749994956777528236672549806928476806004658569189713075,170086086542756299357310889790159520517806535463110893181030357609043364308255,295012140457883555179685175,446026555753809287494256164115175880964451395869402445,61870768553515860814168478213484197241848721591847248571721040,4152076992433372625220961677515673958933530626058478199455634202486098,506845335990401931788686897164033007759807643542591112342271583666,446026555753809287494256164115176323686309164898641353,7552584051942854103277428405960838830688075509261191144910,29932335470470805224041450847393271200623516650125737904104946,6277547761942434573123283679569854417153637637229848094197,48213536340703416099907714510941249049634944263777978399122943]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 17732543123460843906614443221026710007818886440415232474749575785272368569163339093860971558961651259451903025194837881960359729244382143812668982731926137674134770761399352461694691181176335043681186996114864789293296468810270447450685938881630232746628457596226092482849194283648613113315806649192498120571548691182338987270614727440392904193018879843299149236543165807829739681216187738141693687700882465629033897426727306181025972945132905077009565037221733402623215187366366936335227473917387755854024640862848062528076222464969109996077659703900969611126716968115819372435687838277814917660485878364542242713396801827852516260625209902945202382675873852318239560995639118230020956105261895812000688152400290621589514074340672794584223318482396673751490808599219512378595461082511742024764434619494853931396437969576544044671070397832647793498806335564009694938937231692720372690761177329489595803927804642707255723639027310072806117580444412994903017145324079648229257932525971125094021642830152977449958051885941713249195904600150872233059473337896973885208818792838040801934894788939783583283263532553515660324785633992635533001857501413962564329063396910850860402717910752867258307786025605773843297094752038270453237509390244341464052582168904924179027652922944829922148189163089894831248121816801139581533451121849873017230127542829604275302685140416770611504338506290906742308724173730943769306111467361353042442858378461802848465311314317945767916051293954026976715358921364908799907751539801999434925451879371593587814102718557191839593342829676390420825157932980469855189484494924186338964020383921094397132944051651073011151370487470411626436309899277186942613594273732262810785831210365887745223894090758754617717389620700712604010573103503268360558873805522997391740274514338456039010473847868572530995873979634549646782004145368837841663366211293368865533066084897830061667697517535049794232278607688630434275215961101563925424879849018630104675737631508436446381963197999819504046566583536057488377211519314063560988207526855098702742222824899566391162895432154354515763839191486784178838586255056664943761066759990622488378231822817545300977072020106032009838693029468659511311469221426778981570111944941581414273814583148685524233944850794339793791494978216668361207144270854288498503091085612695445963463715597911336714109516703613268485759453429945135741210634567597823501181411285557481005984189562885330772876057286465635133818173652800261871774489408186203794951112260447163362927616359100136901638581692497252728533757173304302297320039785194481794586356523975545740560146378139657063285249731775740087935553039378507197131035383366959849801877276183787744023337131807209414581056361779573489703599414524270073485885866040039222249466881599566427714907551987401408)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2337504043875939576551383459393,54446601044166172789826191908590391448428104967914,42185777538283455173526159423675369854177970198621125604206322,446026555753809291482589406457106152175396443227350943,290176584987527429410318240,29932335470470805268642941244454517483697019392890502531442624,585829554741819821812571476402850795417606710586436938754983651270,245205692174096837126098383994004694490912935454115855281888880626,1047158847498630211613744812186727016741491366510149578129640382242169820473465567541445027839]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2075248691044322835851988307946227355003891708580377463139681502374187171898799404630655089708722094621366142464751979336751684401520910822661177782118916921323874720231833198259564890138953723222617013616876266858047447095149757820415281102076712810504815409594176799952101705427191556570493374511419923159197955420175988031284274668837075839481971874937156974999830977662741108420020988040461831179553574714374542644766423498129768208237995603494858221182375850612832626622068258529075750965898761961186843043308627441936279727617075647487326489321764093222572627083650563434035958189007993926536931082473302198667875970063571904946543426865618467510523934501999416152280945819876766252180897739151496749729595858516303700312535135594148720296273493548264293475140743874245480705876221114656546827472641408847468100633057858435804470508866786602189729226536916461228708170727362087892156640701122480293819121435578119310736533120215675612815196804592249672809326906307162917969985929331218923164946903420609478786356598815800411819353675100277665653099666520593295273939885920284510771833201542776576241072438889800285148468308257748480422347736008668767026037806923922034074655544312235942922810423400104620903744037352785400408278290712968150844115491509489740863451269705840898600732271514169454893396622023413225577750459226598382390115385515611017893117576621449463338765811288870983453852283111053530259269694814075691106680720645479191497667426727466751540050886678343819597440348101187502128764567687128749449555183442589348070096838250611390572444928963574459945829239398096845774081365359520206758339527723414289326103822072204826825104338333547359918638772471763899845132036137279997102828621358527582934797900193233059807550521546016748011986952870639390430631257531099232578690736426656751503632189650914768992612002477680506943246406300423097766051902385258676799737307813750700290332374265671087387250475402991937623386407532413574378865441893393346794961403485676179786924302920769450338033187607777334520065614201320202856217675148893812987008743487765013786812823060457228904050687896611035234578982572101803569509017263851289560086758775233574688710071086795660617166335543202690008331841407194353222551944125004536537249218142341492240291573703311020741863042791500207309958232470899205807348336281760466656912011292059795210669904955124339815791939438170207825088934887484046214423874189597842594977527446013881213959123558002655821589506815607977038856461515205678251620034210054563898222499658791177307795180246443843714149464050318484565315928223305008418460146748856362306768346424436960790896643495752169281415483618774857900215297785903072137739687915415988845473170131039368090125556677078790950788414697570825180482177466234802313092089253172)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [166173297402752206494636988358867740777,295009779274642124652570731,46773717464515146484861942164816174854882871961719,696982703330798946680285789107014528723071,5713754034486698460719423836122536371752103470116996311270,5442024358653394139766602638102166037320362262,6646313604024191014383080066966600518606973275,2436495720376169118737812449628,5321270544442253751774220361499667335814013239418852141434,43592731083352630142732015170262447938404356937688320987556222,309519249212351205114014084,3451177621670721787305981824478736681677306301533009643908573736921516,3653849545831510447786459524544971483837282610243726928306,3451228639543759397256368732105643871741692738454954234040038594636225,37164096123034981632372009349911359420314851064086169941633483,4089547767405504973,28382475018275201975781325091480621930010707144717546924747437884627151318,404841933295231044608812214578034553583261981788609539921344555482,2494040272403657329680697318680868523924167667968544624788693295491558,309521022117447692461959656,3451177621670721793293754835482945510743810041250844008389110798412269,994192928356870054802231723073011959211686656646798388580143765167493264832468995459437750776,121361441449813240768302756449185412608865998958257759467630367506893250447769163608812029,87330432512827135267730455766801578120494204479999]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2585714670595085338841804083730890450981330467411650911344804746743297517337612202110105545767897483917956342576305485132750692299265819959896144340589997214497761629933774261796408769681375195803406586560453606313073963872400237860402781207387165930911907218101188028104875489181898075168095382418202964811939858129411779265364507513379629533190281430338852781719761670300525065855542369217522790470627862470997303811242662133311144211768364753944778463214018397704439241100043550656447795085655729138299549996436123043981191344397099948923796031135835186934127852144962630944917109053470261627455102939322150196425795709603924357761459815062379502997822120768295205644772191696483704723454813234280359370344685414520764099611262008337027459440590996005951764943371101589681587629245795987776370649877708412829323028444450943658064430591134223289434144145317076469588713369199061845810582611458430642010464400590429876587354256804534817571093246552552536688818213552538887881375856866169506784802092710619400495860978720067892154802892591222657337760193075612573521698819706069447011151860477937387355389754181320781382174141970769521715872587795053958035081114070797599901737116938929068247884205983620258962665986350599116385699238612361376151953634999918088020496871679604436511155274695051306445542500247454572055190837269726377230385762848759532174539743069547109606184463754483221010457826016630409355140649071912667955791470861318929282077008311398766571167267461585109445107622616978592088963370677462723539741418772720343763392511905742072010717108239923378864974288091473636429446750130114320696651548267476025017657944037133298539148317460956727677196350870470290414930837015062299647058697042206277896219733166696940900965861782848803489513272631969368572712026873019153696200200552829887165592027415875915900873106199896444391259753943749399878650177292132858519512261988533046174522548445003854929402776275206279369149032613710562546077877097455955658951574014995594510459586319104341661875916914826337998829761774153067672299361491825105313969314081332779853047287080243721817131977039450149147095724279451174659225875687217767496122798543209678520232752686649831160197357157995538896021050278607822092446296484559956490534192439183416714396595249184576618470251167391102773033849437058376856902822486581587691425394776114866142076558822560239735012247288698586992070047378969622326085511124311420766804342519552057696652516933393803670329965093887937136096832973285780087474682616379798263641740410492440113205389102256192440835818946003316878923124932519254699199209970534320779023118986933918506034355976013409156749600333141120870032849979488335710451904842325053550856130624313341065086009756608079519864186021798411260741634383282276023948048672161798630512148186021322103812980225650764391112447871045685699307027173675617)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [4536632827518784830032189789771369870778986300720605489950,3653849544735339618301873607908079803834959877353266670446,3653849545831510447790447857807126499808717438818228038562,302802770882578370334838676236331296735571065786415728371283454895,31879288672606024264624,3653849544735205715825372417676798097135019886388219669451,19797969277205691258937131161512912,355458916716850976642251063048257962515102755231981763084831091711]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 35861355096127997926809319050996499655912931979281885375374941140220439109003276963646781264645834565483936664879222754515704439034396722135284985650094605018056227472952723488567536947529708170721896527712728140476821377368236691759981594558535117319384947019563494896007543235101870753302052412866062132368469137646397635699503808211421389510937202628938972452673852731825224301502936224158703771071884194469814538446195337865549249249263797151943050566668147488464242981023419994898978467626596290026632366732229171318581407486775388235101291140404972812469474151829264054601258131242406836477726330731644383477388963970092568839155635504069595193723400736247493047941971874424538218328845466657573973671556767168167583097856623707901074891515065708946571111389426335311663272527571107657965833883378019572884539044931275351757871756424185492325309867434070565160269677019586028621148456963449638375360241565519851543959003752265661982756268812655227850136394297219900328868675843843653554183754773046292400072328734345668863393663707332297782338372204483029313255025954678058945188163061625107630340711457088715850599408328415546293055683327588106783146181296024326499818500866365794049226250906210818982568227903832258648209864744492431810384373243674054261152913260423986596161455288254245856928856330957655985471834038339572385106284626213091839281876814289947727234267396899532313888830895147341012374543837308155663032109553705970062936916928859305305878621246778090667142278528208651223809832176911243836684314996829510620981837329503064452694784023273002225763888188658475014368949753380966376019313528525771559649888254051518379664311807521020387128724453842779103448422004940430522339234455310134214928401588467768868557559214366453969251588445069915710830464637824242227694255518889356948266515804934512757926739929131238998407922252028640134280817045941288019418110888151409590579693092677303347174422178219062183216950514067752248567685040829651827716271469335508505898434934351069947672186398175939013389071560362420086619471197329177545537740084108649339166781157121219328785405392075059284383777503569825054698364791335777339924423762244524210314695999162063497316834377683847653951542276240851254248163960935881874992886435472634039093667159544315568797479513349881501232746026876313034373881638051427044296091484599587408646998715267628595790963186018935850417552388909306915680944958527235286715744626253564542510304834604109398133698536279348837078238001698497618007199373886334359987647585200515789564431206201363027055443281462700660976256676464805056409104482285826103021198569906186508251998252674506625136202498650601863885665692764715887860970349401311473806210167794005137205119663929381144416474091935582474412176677397626508206224182756909936015539449786097885335356696547665769)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [446026555753809291482589406454687267518499057143049304,32945883756854035943627035699255348021018839787909694689832029,27168468756448365564978739472522148544517537524912636761780259173451099236,47410214192686277518092425283978244104098595239429210243787883,139580052678707247046216209798904054358193516506254,3653849545831510447786459524544971484870300278371461819585,5811821776480702343788017090739822294414169055008255831241,64281175622899328636198624781111297452191262799687134953270475,182566099571367946927140048,156866835044509382479182071457368698080,268411197021341888339995874,2436561009454392509322188582116,366991911599951147473055012866824288107980074527801750687836990785,14936023643333578394000720936406312762923881419579620956432571580410221142020023315798,29932335470470805313244431639730852292062299783466499020090731,25962752021863695295035905062268268,2709719845941803263356003411086528341525132477965081613112310642961792,5441969907490239834556837644368873598731054465,1823240551072772333024384658767400799536604847942391155598457375643615774366428547,47609193410717322118657341393766088928648226698139442548239795,446026555753825636999253573565176365633919324540300730,295012731132145826366582204,245205893163963991237153405995639691788502461300112517162177850860,309384789136392102623283245670755307114551361036983197977208090100,159654905620410751045139027488409626710039287694556654164724186091527697311368550829452799]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 66988860633709740344700317216244337024693210332315100420821415371981723634683823273944201553770334172303103884475200620222803503423374509096456779020621004468254554786862068007249793764182771516804767230541350968622287338687264334523832467076585618596530271316812628970219774319407812404494511180638460841657116305386439073325067799645821458043388462222119591885156665164486432151865937398508582261263242325599442527504278381017787515794520492271701458718323645400014289249309093274873974838406589565529542467664243990566952721001309555651306538919071517460037969378402612325007559148135543167233330372284270818438622351144667749792226285026086140695181576711118691919944030378265949529278380143861532264208035915956721146573516265779293216133174905208567348831958173203430729172899380258290212099855323660454657161479642749561237954492648760461120137585424506684893363878775922261594972400654627393516660497330094050117006194840594230177162499568081690076705216488423477644617745881171163555574416532830662485512810887223109262518225307425729894469741688013881158607159264461678657727847991020208602366467439128339551289854302882559500579929687745902891819273886958407416658902024741691310221707753228541764730020399468847363473041872887459819060767412231346875594574803653605956159820717299353499951618642216109204123723734994360288537163460513568351493371916496037881394957633559565043352338954350120937196949954774667704307108535084770185927164353124113230017628954427729372634841970784414529685514367542432837717890405604067969151716740338389758208695472338278563092750767748987042771324229340461825412211295681164481545211912409756941775452432340480880657732482579934441707743882747315340391323288458484562600911008903254579725599462335522011146026190125242655596648131597359224299598460019562645385879020893763055391162094310085680161441403798372324550542942056489833513280073363985382064896627765217430385773295757317552067992561332694798124352495736011718941385268953616955047861052731875923474238960617653477508635316011109147858245252575690668743379318511138028801861334223748691148910518754674154856633181978689762826813398820381148457746000960366243623015147880954852734537017476850665048105915273508340581020637348656398199972519573628003880815139872701243918596892103200091633578745926499482142213525459839879439976436964559656418947455971073810833765650675811966623039650829031864894951623561771248165246549102739012790351464968737765020431662821696614240726009848264714763892455834894225019429889846234667972353360528422570267263552907388994539485546820021920319783874268411185467576192297017326494523639037409506647677603936501502385366536686213344446096313047100868749752228496204932062730025416288325185923911200388140020722945419726988399965609457832397248263892853607682366477365428308710682310217046984243210641699128196495301679455546453640700187777679889946970533304)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2008725030290201304705332712744363989752787250623245816559798710103590,149922445516137997934718578,33507749037381269130146993613139684,54446601044166172789826189489705896682828166262546,7699703623865979433679830126433338034919765280304994905875,2535598632220308216141518106388,2436561009454086264556117323541,4110115682525761090597178863382,61870768553516957118813327014659305169798759116612701057380122,34014785408448985076499484814472112295085962034772095518549306494984056604,10571250206807008466938819991867674384555437879,625321664142063663813342049808441181462370113721457962508385972097,381786989633990273682106017417514728553010660835432751565579939742,9318018915385956523021192100551992203253040178172462559135,381786989633999253513675052183310448209897733125871184724861317028,2655799952406561168447602480115488559457381808651064025245058734157738,46604857133055453330335207204286465887818683985834611974270925,27610301773278112904939374079643011903502176242964236709403980417085665237,33131577463480455753651169081711578052936387189625587765224011634976944088,245205692223148673633047754891056440853135184408274469679809884151,3181597901053903249819590633543925996342523031592026698698760605593593,1852890564028420103238598125641887870809213450893505715972052472680356486109392895]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 69579869803296388639295450994258397435223742186325107213963985393672135855467891897790213729073308096082758052337106898055580310762024334164348220597077980812085321409236942716473077885226457123675943601565628983423919138704934983845505831384541479624035159204551014900652021118221277139262982134029324553958656880096359260194125604145883799143339315360372232546272950355001308383262183223119537255329557806091416013178229186788287616261183238466521929387332182821959077418330500174358413031254216836496609296314641940476989456158537440263355843271664931212458256208774162364092112028447250780579754479987568205190168514243581222744891228472722163061975737814336601836406369699960695163611141824607593501754769933737818470994838711897165183930244300685864706986714792326927139174588285540226412447664460257390026935981777347204253764649206270028535392438274946371535739113083217145897844062319849761348912511032851461429960198114138051425334649126623807794910475305053665721108094782518884069588078495746404635412350790020394428682601255764256257754485544046475403286281260319451734638127856702880677511039015112393066619880030688942274215707019496457939432235486951174472909094367222269151053963251795386351400084005229489005995723566675744830283233919429159875360571363174284393031347563740336792267807458664457406902324573155951617026594198381796386796237594899005053096179713765243919324680144558473412868728639154561647339687817977960333947713997513321900766938966685406751523928694453529808477217913350027767826692774514885928605135903917424239218110480902192353864775706312657615212593981768534331369351863048011208969203598083661097684669132648734468389591617780767726648554515582240170644180861479626433594125979314544437972278667682022616387200751328566347396529598017035896754269216475621161862860176880901229730212973403463561643795138052100306058172943195672967501713029057864892561302557992773283892190657016667707519087071980873856570195876888644607625049707245364778185262166457751790995462581243053819887944273821682539190100872219915840218342760637518920097556123102846400145360818001938993216971987947754863828646041570591577730873204470953615677042142816345176601417384866591032781107465418050510918171514427518599957506983460277588234045504610376289710480690340276453612897233931364041973846556859336798160307002680219851317266053454711972260904726771467955576771821503336353170078820532323673748957719699782706865612231640664851343135313618596420295666051103568742774832946197426371290923163117418654216576744326312914259778119595691161983861017418696133156941900814236656164816945282081238952833612327104404121807333902985574014306932149823403327673081294019028412803553632580232827076631725743654145269977423959503253753770455824657285105015564634484495687581152872252536107696930345216007044003477004067289319777500056451564024621)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [226183592746909665201306628289756895786943756481007201004877795236757094985808,11463846304426917838814874869052628059326541967,3653849545466135049358721408545388030720793302420343943485,245205893163963991237554775847751418000754606069657203431661269354,19960307789447874679248118713348461,309521022117658816412479854,127827250607144865523532428692086162255292124242731888808378607937420344524134276177785263,3464766198305080312789870660293500849166908751992230587799917762113969,295012139304887271432155597,3289422884007179775992569900648194389040164356070644472541035533103580,46604857133056184125766259398815403773509200570071857065030134,24407338721990508716096923000265671196690729249347292825261306903043961338,14389410856199194428739206490006239707085584669931125543655597124828780892583749415423]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 35756219134955141483155216757021511339055064928677545839502903167406380097169778939875215571851404002436245860748697716206222547961198204067717343111436918636252727723924306651093708808014323519304077007076097057632578891191976483910178382594292725392962720387940156693350507183150419866276581437811010885697598651032731710062661870747464099003394114337864617229659380207577602944941952370318955891358185830107248761225336431622065647930652443991967011287296758695787362876911755796656358247648980937368046895139340784086942742799111095694076145298113639772997418441874887312749597282662179268757909929868570326834985869548403651196200411876221140907959881260902123784531163157439861746610233777023121442128003137352160020074678319683622523504707399655951289165481645594875215600162899577105389829360111295668100510865112654148677157575784404703010906728412885205258154234580378558003096414840756839674623739924921450115250148668617445767066624652232845399017578376109639626420093839887361656017433480925042253026854518890421120184328735942823491521257958555549988450285060469111378064217627658015293205859515535241240291281537343172332936628793704443323871390627913127747582039594456121200583724590384903791402626219774512049976460159156549679089504307284306618271533923088221472381777845993225559778270085335122554403227964647912440415986377964304058992196586012484444704419570740798611664262435750331901032732807944850745242642638565794096048028530445640104403231083308610967296009810977324994344443081437307530716599669427831781978098093894477794944122375363097190145963241121978804672567135563246485893941916432861760207952659174970167949586933552440027586375350058111366422843719330159457009798496361841087264974690380030089657886678641478306499807174039350746121580815578180840596741229379037202186133618374754772720502398322108221543786783058501115178436225242441417993023469416256633759982976185096458242305929382805625341796366337166502877802407403684943911227204181112497575843225956223036962453688298531597003825524127519704567923914259153136088841335140458689062056892533853708479128690525392996960222746459606532452474567471097532959500535551032881014838893124992762009491986736184985462185177838311324681143116409330063114086149438710465185849170822752746872802861287892751679470180681088296057473088663856409769690428211167148391399767865240718173040066971770508302584123597607097440103882286995108621451833765237690263475895714852655084679585429946997199879597976363650201696227178247505738173192503342107997325574497250070965162468239753846434184472039162658125485898455580442033611911867074373482366212094175448250271830405532412393742657452538545100312671724306770511997885439485471321010859164600034378922602687514432995807797558926486317279041547578723782388211453995193105949201724)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4090308651047897095818109219402,8430378667748068645351391037693348114412958290,2416686261895963800684104807017,3653849545466135049358720921688300365313750370864841290422,3653849545466135049358720921688300365756472228633870529208,3653849545466135049358722706619602664427700435044426249182,220748990858603979638006332495996852935637878197690902358848909444431240688639]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 54947937269322947483128124620729613269921243321355815937400731903292372720777453313337381262056328219208292349509088352321924618371345321690023366208815461770181766784220010808057312726633966018277186880679838614184505106442525329871200080454295366490560308091627130622488975247036412366923419169455547271192832605766258160475136145048347707217554979935163150293564033458068422670619117710523173263340924345235459173178847582299341186811455631462571226487975743638684091777121850097198397176818916530866332830318552202598735635220755334013336435603453605699689110892606174715570787806788676320418739220329288562837268618944935627309040416239344506156514369024443955552977259848948037461844046487209325055952599062262295706159196523234549962421951497375019389832945491651414375397466062457666213611427691873852751355660630108703733100453564747922853763422181016956177034772156836856639609598521572565076080036269420761260256229494069891333709482773414418545979868739800514390208678643989079412651738893449302675033468248581179536470852374671847132790607681611912840377709025869483071980034162696588239002739423986771772901752350387005756621959974207199413344140326519646349363940810308549257975553472082784404251664844889709210565811120164461878734886370594930324679892243980556927527766387982025299110705720666385610024210994991370363842093557886975338553523796245811751238285876859270229763615491187453454675011578216298587222984340995335081449211236183239653473934464836563110101050331303098709692666783905671843661822211011621002123616254977154503876312595835389330950557866730123513253491454126710409028693365952479955424172447414026850412318316650480720666885160143311496855314774886899832434682154821123921097767442604499093202411760826529876961680415392491543599955000239493361913665819586716574282871262323307443110401247619892547867642536455768208645680013748006007954715562458593321331992597001509138040877135826304031575937437698979864719436963774671810785758307165576790819855313586709467135560634784818762848232838252420101993446192529311043782192729551052518628829989963861530355158740299421831160619032014170792347960501713617893670889969062632470864097769559467898893127561751309894353047398715850211658520513836908710948474278930856543136019593400855927402420384566212617993270692180256790119656225720859537098227742537098394061064681129354170647177357613897247953822525027866445546669403941930509173239638859535816385776278793294278283239036584815040263725304372419118470081141205185453808522436827872521029624991657865333957506921021945778569885964683805579821312452610961196869431264987175232635041891523821714896760157844804790038369952231698328289934513020358724409401885704659988895865009889207636289001194106648743671381230616539011285787947629238270386596802054708161540276744)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [446026555843034063642421987510778852917480098221716487,2547960165938899430575042777846892900079690322377701569088990822954132,3653849545466135049358720921688300365756688401415984313601,2547960165737958609268934152114895558502936600786891234167928830719241,4044237205764770066039370613892933630727013994526798863138085722322186,2476109802223597346412715406639,3653849545466135049358720921688328171640943434636765099425,3653849545466135049358720921688328171640853362644217689550,39315542328431602875361503833249914995672206139827123518038716839644558807,1897351098184208783894490248846968350262144633727316699043422258274386913237038587,134803254898107531187163818421123970110683139719154436560987085173818829764095]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 75900757760334237516878238361406529919351372154948595012594151229696211380173674450254057514537882693278443416216485364943068227218821983142985342864574756377308189545182773900265487521928724759111330476109317872483514636319408207450754342079783381117461236248922119450303557019973698895552626091190906410216975648983074769625782689448058786606814896198749966043691284862228537555221831543849647642211069957517304607769642191053491274506595791030315397248921572442982556111425930067422757763975907039566973166670279375357886660857641568355708389471483715279204164431468238265066085975177248379804380954698984715139255791908640372813101287056346907809997833963961095942939335222582859812329978410425037539152943965793288092509488980695747359670026039550748503471227482616632321543884433209713126124600164606113714439894744100053853291110801385682326553986109795187933263855230763255322178794789403574089740549420263507268347098347630393264768030977522866774840965189803245873133338352800731388834105317284828508798226433666591655865040692506037559776652232166098546275878847718281858500619222148227045793993106555461805191725361430936641309584252993845274820130142898659953391092161776253380163736993104621210106116513205807980796537473836597537622313001801235031537006997891905230884139491471223433807118172384526364053469057703871436850827503450541250507748173615126729119439239187145725998580624146135332527674477728308610559058128978416585404453050405836066254542011477118941053920513151234973102301258882181094776437045318784860844291388005208881852763119759882966296327978508769053742247845932702220574955505111698271980992571334871869522609289672837748690608772269459538131573404577484669446776387635726547970279924109740985396094720832843370443010118624152395263872780678656091378390988302236429057523073055722562629342096929227875674309000527218791621511185051711221804845131113419721628462553790428945952936847795275543195518644631059453095486154029376102329522031408400477391251135092999023163357584412172325611930180655031028804157514109863852023091887536153025982056892906104112261272992433469832012898727752610524283697837594675330590038339466033692334335543989602367639481299250206487461302779961929139219321890222979272246869635294895864799685178986897969590731523759679466740146582145644626091774348421891124858938305877250352518515533373720456746836690017517746809907119670610094841285307192837812254078926536630912530692214980684961888966131150741860766527289272973847494661515076904761746891158408094561448878347552478231700093569695528824349342972815843875315938094942582758020599268878174068167810135030232439762672013653765759097546786139093245733249724058052020795582286336317000132867071748180433192711573462414009871065759450554731288875032679547335533948060164)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [404831085041063895990986240765390658708402952686552380375743362698,77103905656923706592079835640368363150,2008725030290201304705332712744363989752787246995878061905552480335523,134803365366488999434906167744288844484699788129633541809676610473071830038192,27168468756448365564981733724090854998047404414950880029205720021651617661,5149739844811581718196200088221578725801372853975266650484875665012608,446026555843034063642421987510782247514706427987818463,3370375120383463970593735163074456906496462237621623815126414722529254,388385680384937682132698493342934021436786838897462110336010090485,6302370042771770920209994784531487866189148826995152222207]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 34892796077218161311412591316680435357584444481088476432988717129636555187345725700311384078027858138070419496463252566527507287891355445677551612576741858216317004156274035766987299366891886937867184380640519326676970760782078807708831929317779998144521178643740030146003968140911341272907283359294612725706961858079338791628160472316222214399380204480862269485531591465035932602908339204395601635192931528384580847988267502707961081419263919900314345287313505515531295000509184295597864473273350832490343662112265145807412799159093417073950310608858366666063367535498992526136426659716632192521297403016740669372639416826151046065519903468112348424804903080179963423913571228260172931589212798762428806585029895599682203017086338179815977566162893842201360403191391112920489806290981211251939466635739132521632715131327041598084668576228233035665083120489170938054586330924444929740044311503950102866813425383514987748069899386161097022280116074579556103391735111884449102805017313152411664448541474984830980397701465530941744541946506582061002519417273829794879394938484757711996608168967772227719304141848621869879622657773437618154823174811090312284214286386261783570792361470134726570684493030151906707008052514497222753599696295304127369992273357728741322136977112422304373727485688069708848000956828246130944828096608140252383232077460096989420610530242992602087716057902726617467787449149444499721670341217002493672187540328688870747036118419824844342450660014288675878839021060658987365329209970675713247035187140864596817807872037226557736982765734521262782937236644281527755064028347219992730843862101342762918421871459133261242755299096368593039323028013724282552632876727368353491419022166472192862394055189115778196871221382472872777884529559757025095785333554831915730186321969220751023800018511731253105636437657714511464420956371239428346593084831149136749999140254225426550192208602243052593712102353100192736030953364173154979726561800196854542213564101836640738570038085658218402138078842507759346791383486001064541017652316079373147728523731074149685302270485064427526351459487429596129859000812883614452444457853966430498941489342087975400072492835125598913703959808904378872315854934634148650098617535365777812445901757116086871987379832960135648042688562895243264376918222571890008642532874431667995410415324725723579806577980303517265966922823401770991803972996288966445133559484678606277988304361892176629090755569522776559426362874600313564619793792356563992595647878011413870609407015843069156978033853625564022033108794050486672610465475286479211629538274872189340293501961854465244664510373335749924592811632218321041067114567588313898455417526167476460187391212125326819147480778592927890547100452540901268106291326653245913347080495556819933714294186357789740327518347490695081)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [2436561009452933263878620215400,694466488555910946812722972017756160698917600617232587,309512165590534122772396261,47611253150575490789628650545746205393932481694091984434559222,467367689596544716044508133002822263243927848816689221428616788309,706439109968925703518647558167367951195939000009292231,390031385809514420548637905270752995716733305087945524200535423487]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 53490962361708432307703653538154636374290859986352639509923178857768988458725747601661714523220482751071223672316066614965845654614548340463003896999675586584633700421867022012245188720853982511606206835543284247198717089723056341200827070880422074568422099301295945071566657555610573278375535674451279273753469717129382188653642961566154728963574362260718583985127331253356048567265796265030544343206786037877857425415278167651767571767827041296396088039659192283294519814952068812396546247770943611232679224076217649212028734702595453744754888740537351496736553581318245777298668492626342431480956323629356830384139978149881647698089354628397341369235460299361231971106688294354228137742942309287567309753626661027402486601394388719955334156468904266301222433660009307643468779891143673147967858628224944020300190591448963613261674454336895980720409443739861680980599905399086868408351171045044769804928237084619791711078211865147153146426327034507342071468828129201682877398180346976863570170015534441032021700550576578053679103948868971672932969087770147753943571397616936868498644067522408108748035472730897492936975584084042300374450479952125155831646159936280928936339693855422552526803029055658583672972027100698037168915015460113572473126955826205244521491335827389511402926083518724756811995432764789765116651224891401057179673745298092130633787590405466817973546460935990700817404951194354756519073979882218927682463871324140651798578734949896903122800531136870356920434017267357487247597664113762357050778268705477558683516974392718192150609561999977391346730241383637428037733101475371051390290506416355095152439730553654928301547352435700282879452700663169447659064243921320186741698744379329267437485447775458707163489210790245298858817122221359526044455018465462834890733672682974600939339187519190142229152916383779360227040749204788444509014779115059981960070073252600380706284949959838308998589722387789540477631123924504162982994652036989502152619390637093104051901019956940170944883592847056826649362072232285697263819390738335449078041945601378919960946189828885937368927424040449683030996930438198302993053746017958571075030609848308218412917333339638495442997845734186821831752876236257096772738793824314845234742599547525787594721600188179809753848112404091600681074160331900083996334505786631680997767325215397962722831704636775379902732501138020167325751046306935619267340602005297256274672873511825136574267888393963248272577516183730955646406728104477173539113766413470088459611857340531704411765349410433998703188408505096046200607544925900347573251365638497172152425573069122894704799565604604411230629175164508020756030000597414011428230783184214049984095903434678376311705543013860105226504499338283936607898611464081833760364125903891880611779406948240790121)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [54446601055057869096975340272311871676435877788163,61870768553515860814168478213484197241848721591847248571562502,139214677269374521316665288590724983603279533374211,7577103980596842151276376010278558410490875774813944609547,14935823527468471062093027049725400028852235771997606264178535774985673514097715215134,766302217033988596683138526128688498139487989247441718,3289495295849698039393418923700801141327380028105495600775666946997049,3653849544735295016807488213399642926828755065363806223169,769328622530751578549104645510795015440785318851050306,446026555753809287494256144302090623678598419869268803,446026555753809287494256144302090328314520458402659140,446026555753809287494256144302090328152388672257063749,54446690274374210835925906864449662528775206665030,446026555887635552708308047429806974923416722039831367,54446601060502386805213384696021359197401385990984,446026555753809287494256144292417741165982707593706313,446026555887635552708308047429806975031503113096723274,54446601044166172789826189490591664657539395418955,7846823196154703202660964939100500178007509161267942062924,64281175622899328636198624781111297458237515337339556833721165,3653849545831510447797093997786051079911376453045654059854,7846823196154703202660964939100500177859935208678265650000,446026921352247866228160090917157879564855687898921809,4634712542134335543228349718149964777057254786299765652306,9367058772328200337838926392843817461798069306613650357075,9318018915385956523021192100551992203253040178172462562132,446026555753825636999253573565176956145902465359739733,7846823196154703202660964939100500178007509161267942062934,63075972086710103520775949121903454059836170580551967863307095,29932335479451733588386461137574756056520105116238343054490456,3653852539717614536490592462222616808950684559993935428441,3653849544735295016807488213627431147759756676309969730425,34239318913358515436411,89893234744567838773161697232283942940420135943110,575681117931097492623738014888901955373530536927780031151131329643881765166682751983354100672477573086207]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 848054247355634479684639258523267129051477691286917726040969912919632589292910459809426242180869086263601712208650233604141576081314878987047813327022304988513992662732485500982280975028617897562009109984631137871985519643999212285811530949411129062380302673841047456668541905812236666094331590628865182288035515671783470775586208469360078370639844461314960180561517475936201680081320862337681833864268347902175225971348215598325926726243283061043328196872082500634072592987420070794786665315800039987285102822420220075586520241879694377308739494276740421785304817028134533125849631342082386783740077728038472153232794024145146908096758496974207686038266517742020446881507673879509600110633871892703976526773969486020331684043571391532720054302838403151898503177043012041334118594412747843906947799395152097938142711272788224075926432029155994014332306360614944460394322593562846286878718753948177977582858805289129912234251428034729869138949843895344897716925929161906420086116923155308357006061231646323786167602465335578055712031441452094306427674381130679335084379436596401773899116947085260774692246890266518583172951609207693790915488597052853883979131368306454163724739063447091433876652480756797600557433353325128282356356767054390611128254422874967784999848439747780910512654848663390876525322061916119394814708789836442282118892887911166218804177597731888892473574241127626538860156227648429863620470224667359387545055219446910044801054451486572420815678933356771451854412646791198613890526372400086219465423524216796398469424911179284502668832888950807971051622642562699535963063738693918853537990099872166518717525107116179710281377022130552067654260155420083449654275802424877917107443731539600575704458491163374728618485010114627988717093894342198969398570875868177869533351894618169998739540294666448908047205437140736300905021763297227965639669025559144746593329493923416267582841291955207684266045111518313418178042930992690041354227017230659917824715967926335038390886444932162549595129478828199477781558186735131117121313350110279943942130356073006472274011402391774767192409313578332042899835439171298580946127395423278918154235373966141679595347740974720845535634396432838230466864388250587709512259144638081633303624743268478726061930588510095315439661190893197305036215965104111349430883395630926726167890098012036615755448151864827804970771612057027813525210920051410427085645338890351922373691082307824784507018085764210273547591794860653413280707603392974363014458239897873367883226100140483091115967460033675410361094953809863066419109128337723466956982340437222659544156960961429308630875833127689943316610116957206980573231938281083287141004872109218248210853186685387806648551174755081614085879088847254653637302723322633700779575499895319740749569915389630976515986691045020546732616121767107167498447864887443182951301596954855950527074912242527837433306197377238012008693551791666096533503181288205064243870044016347793056729)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [6646313604024353511354071476306878883527851078,6646313604024191014383083166019604901811649851,6646313605353743766415816562574077521818484182,6646313604024191242173721948660445106324569560,6646324496383327230124021199917225928821767642,6646313604024191014383079771656565752668814814,49015632064224991250203467601594108242913012540309774416149999,54446601044166173276683277155112921599985159437815,446026555753809287494256144303299401690073278744296952,1319238283956872592202073051702357390604233799861282316888780674676523524152032767]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 65057575563671313438848680794468288840622694721297456036404574816461746661050827825873661717588386700660639286119495569111197701339283962542426377138153997144020270376077375050327872296604556420153119116581519057599468431876152674220603766608564211257559159427022442577606615471123180679470618926717272306862456639791385804453830915283613496224907563087135678322951966243431734354580111264704250134781439176091489151991883162361338364196070005092726065238892363482627884536701832806798767333229412739485513401179007295300458180222132994759243791404584950609945732221477292883350144339025597819735468473324205935036509644906985011614072592705381050730243360262411450846932941319366139453444355874142909244307058428608511120663665588367549673502939423929506851134064196887462732941960816128420386500879599027186717040873701855894871262515299440004834411905957076700654100635277088882418957302897479676148774765057611057424538947355952582632545993511119653444374334011183593007937549324449869516201521159102191785963562015552243343654070962282905557913350461441074290851877024982747487218658323948997317275269959364798580795773348583094837375374579039849768520472834186783029678720767371174337904092067275140454302697155065643003447594191171303327206972281120340874704045878764851458973884713277398287811549107131350908010325026099700052037619757698342287016308345585413254216590715824310860694434985958496817534117750124019539038148308562717862297645613180045631433264483358809640292783685782487266350764778471211955018919147978257012654507724892430297884682364318195815624471406931091607957814773588700611155320150743569062291568686369169478578830188748634143877700511380349600067962148119330761617770029850517849482560508370197140053757526004749147094960647056375281977099365068146909057872247235486603485898114902674973647565618569741570739684194973785728348579216302222812459327870282288295662687733350207377611965582212111773645974781734015681321243111030448221323982214814278413891725472559527157735317222482184249794597743462029479060819725549594489829603210546643038260174115186911097413148773666103533086435608866051252353059623658670312918284831588522784266925033676733214630012469642142261162895431708369016768211512759372115705607259365078126811954048821498890532233483274341203251411068508227565561901003450049559842220655628142953890565410813266933812664665800924735153439671439905762955070789449142212989597108487770728799771652973075781536728389501540667593402832845827056255405065785026173284073108119948268664930034135021828409968496027160366484067602896038115372164656430358652328320460881189972027916417403358786747075862793756832770587623195623658041528929684662191029146378572911545943842929684190507663081846588950684192710686858597669408952045115694447160224758396022843743228027180229623752212074349816305208543974931317036)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [811317578616234254685434542392365867269805]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 174 s55 32256 (Replay.Compact.unpack 174 32256 17208224645440672367031727515000627148522352275872925906365431944262165373928088895795424411224996456895992816463820459776850866146014751700259344756988854295307798165937170158989119464018496577117049746577071435007389457607134258018730077566753661140893719854840905398597968649382736591966838125910112156998864748528277059423486564199525271710797669634528387850734866097453135350779326417413575540329672411781469383897199379216049281382479231299751297843380894552998679620113507946377706811777753039774912922557737507835312925439892002829573883136757742714024292051118871197228761772318545661587774149498021091086668788992459150270833086494757186688017411726909706893672101284922492976565657246558374319899105924212886333022863606481418026690640054660149654505840247214220840926748083238762395112991065939551009955771107973348326998642482391515968782556616140719786690708729902949205017401548261053723735086311068088984853900067376475649655619948507569595690077859610489386973)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert133445.Roots f) : Sat f 713624022143382402968679061886337981240836096 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32429
  rw [show get s56 32429 = 713624022143382402968679061886337981240836096 by decide +kernel] at h
  exact h
end Packed133445
open Q7.Orbit133445
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have choices : ∀ i : Nat, (713624022143382402968679061886337981240836096 : Nat).testBit i → i=29 ∨ i=31 ∨ i=32 ∨ i=62 ∨ i=86 ∨ i=94 ∨ i=118 ∨ i=122 ∨ i=127 ∨ i=149 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (713624022143382402968679061886337981240836096 : Nat) < 2^k := lt_of_lt_of_le (show (713624022143382402968679061886337981240836096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (713624022143382402968679061886337981240836096 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=62 ∨ i.val=86 ∨ i.val=94 ∨ i.val=118 ∨ i.val=122 ∨ i.val=127 ∨ i.val=149 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
